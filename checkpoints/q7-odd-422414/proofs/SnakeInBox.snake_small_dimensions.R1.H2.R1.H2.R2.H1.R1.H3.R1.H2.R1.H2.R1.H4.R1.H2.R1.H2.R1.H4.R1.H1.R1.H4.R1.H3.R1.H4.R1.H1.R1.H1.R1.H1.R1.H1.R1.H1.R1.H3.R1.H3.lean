import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2387273 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1548349) (lf 136905641074869) (lf 141838208024582)) (node (lf 5838659603) (lf 6241755211) (lf 3350935) (lf 5838659603)) (node (lf 1482921) (lf 1540279456911474710) (lf 2031736) (lf 1482921)) (node (lf 132503030849709) (lf 123709823844512) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 92919001325703) (lf 106115557171377) (lf 1711438234393477180) (lf 92919001325703)) (node (lf 48930482233367) (lf 1504246261309030414) (lf 3490135) (lf 48930482233367)) (node (lf 3288670247) (lf 53332287348809) (lf 131951865233436) (lf 3288670247)) (node (lf 12148170901) (lf 66528037642343) (lf 12148170901) (lf 12148170901))) (node (node (lf 1171471) (lf 56630687948871) (lf 3449251) (lf 1171471)) (node (lf 10478164998020239958028) (lf 132506252353737) (lf 3375473) (lf 10478164998020239958028)) (node (lf 11745468587) (lf 119311441666201) (lf 126458199326806) (lf 11745468587)) (node (lf 101167352037526) (lf 15906463915) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 12013723795) (lf 13490512009) (lf 3309861) (lf 12013723795)) (node (lf 4362346525) (lf 6241853525) (lf 3383707) (lf 4362346525)) (node (lf 25841409253391) (lf 794717) (lf 25841409253391) (lf 25841409253391)) (node (lf 136901614297269) (lf 13577380161132188991568) (lf 136901614297269) (lf 136901614297269)))) (node (node (node (lf 9799024774) (lf 499765) (lf 13872528070710125199416) (lf 9799024774)) (node (lf 100615582834835) (lf 14027432139) (lf 3547567) (lf 100615582834835)) (node (lf 30239724216359) (lf 119311441649815) (lf 113259898847256) (lf 30239724216359)) (node (lf 132504104607913) (lf 1859683) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 9597722763) (lf 869298094524989600) (lf 1056865) (lf 9597722763)) (node (lf 101715094462601) (lf 114363102478478) (lf 3440987) (lf 101715094462601)) (node (lf 15637749927) (lf 48934106505241) (lf 123157516910646) (lf 15637749927)) (node (lf 16443187381) (lf 132506789404873) (lf 16443187381) (lf 16443187381))) (node (node (lf 5301723143) (lf 118210990497927) (lf 3383707) (lf 5301723143)) (node (lf 8117288054694580748428) (lf 1080987069898670280) (lf 3391859) (lf 8117288054694580748428)) (node (lf 4094009387) (lf 136903762026649) (lf 131956428636256) (lf 4094009387)) (node (lf 35737953558569) (lf 129757540335786) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 1220629) (lf 15638143177) (lf 3506479) (lf 1220629)) (node (lf 6510092321) (lf 14832804051) (lf 3506559) (lf 6510092321)) (node (lf 97318524510375) (lf 6241820701) (lf 97318524510375) (lf 97318524510375)) (node (lf 136901614297257) (lf 132506789224625) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 11208302727) (lf 106115557073053) (lf 136905574121688) (lf 11208302727)) (node (lf 118209782161559) (lf 15906513101) (lf 3244363) (lf 118209782161559)) (node (lf 100616656707719) (lf 118761685926038) (lf 131951596797976) (lf 100616656707719)) (node (lf 3691405331) (lf 1612345848116068390) (lf 3691405331) (lf 3691405331))) (node (node (lf 11476787339) (lf 106115221553312) (lf 8657969249) (lf 11476787339)) (node (lf 6789122479188201341064) (lf 62128917192783) (lf 3375457) (lf 6789122479188201341064)) (node (lf 12416524425) (lf 66526426767385) (lf 113262583201856) (lf 12416524425)) (node (lf 1396146674501828630) (lf 136905372803241) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 95667109314694) (lf 127008023044231) (lf 3408159) (lf 95667109314694)) (node (lf 8117414157133615890572) (lf 712787) (lf 3424633) (lf 8117414157133615890572)) (node (lf 12684992683) (lf 136903761928345) (lf 136355548954736) (lf 12684992683)) (node (lf 66524816023605) (lf 1639371844329504812) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 117108525703317) (lf 5302231115) (lf 3408183) (lf 117108525703317)) (node (lf 123705863938201) (lf 16443449557) (lf 1425454) (lf 123705863938201)) (node (lf 96768768688270) (lf 121510263619740) (lf 96768768688270) (lf 96768768688270)) (node (lf 106115288604825) (lf 132506722107568) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 13355835527) (lf 35738222010401) (lf 8657805373) (lf 13355835527)) (node (lf 963853893275631750) (lf 1695823) (lf 3457359) (lf 963853893275631750)) (node (lf 127005875298439) (lf 1777753) (lf 113260167282716) (lf 127005875298439)) (node (lf 4094107701) (lf 127558852821158) (lf 4094107701) (lf 4094107701))) (node (node (lf 7453250302387237781643) (lf 1745101) (lf 3187075) (lf 7453250302387237781643)) (node (lf 7969822190145161576584) (lf 123709085573321) (lf 3539297) (lf 7969822190145161576584)) (node (lf 3154485291) (lf 123709622509769) (lf 123159127523406) (lf 3154485291)) (node (lf 100617327796375) (lf 1117024664621220008) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 1543675923) (lf 5973352521) (lf 3522847) (lf 1543675923)) (node (lf 157232310435854) (lf 117661972979858) (lf 3375485) (lf 157232310435854)) (node (lf 15906250925) (lf 23220420690) (lf 15906250925) (lf 15906250925)) (node (lf 66524816023577) (lf 1974385) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 3691192343) (lf 113813212455051) (lf 3359035) (lf 3691192343)) (node (lf 123156108116120) (lf 16443416725) (lf 1753174) (lf 123156108116120)) (node (lf 62126769446959) (lf 12987084341976316379168) (lf 62126769446959) (lf 62126769446959)) (node (lf 172627352502314) (lf 203416228479026) (lf 172627352502314) (lf 172627352502314))))) (node (node (node (node (lf 1138823) (lf 4362575925) (lf 16443408564) (lf 1138823)) (node (lf 3691175943) (lf 6241787981) (lf 3375425) (lf 3691175943)) (node (lf 1482925) (lf 1540279456911376406) (lf 85772107743256) (lf 1482925)) (node (lf 106114751783081) (lf 123709823778976) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 109962438189190) (lf 106115557171361) (lf 3129472) (lf 109962438189190)) (node (lf 101715094462613) (lf 114912858300559) (lf 3539287) (lf 101715094462613)) (node (lf 3825606697) (lf 66526963769431) (lf 136349911810076) (lf 3825606697)) (node (lf 16443154611) (lf 66528037642313) (lf 16443154611) (lf 16443154611))) (node (node (lf 3154239499) (lf 47834057990151) (lf 3482023) (lf 3154239499)) (node (lf 103914386186389) (lf 1008921229322191048) (lf 3457393) (lf 103914386186389)) (node (lf 11745452171) (lf 136903762043033) (lf 131955757547606) (lf 11745452171)) (node (lf 100617260679318) (lf 1859787) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 14161207443) (lf 14564335817) (lf 3326245) (lf 14161207443)) (node (lf 6509830173) (lf 7852499029) (lf 3408255) (lf 6509830173)) (node (lf 1360113478899417102) (lf 6510321693) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 106115288719529) (lf 13577380161132188991536) (lf 106115288719529) (lf 106115288719529)))) (node (node (node (lf 1105927) (lf 499741) (lf 13872528070710125068344) (lf 1105927)) (node (lf 118207768879251) (lf 14832738507) (lf 3178821) (lf 118207768879251)) (node (lf 30239724199943) (lf 118211661586583) (lf 117657945423896) (lf 30239724199943)) (node (lf 1080961229026328744) (lf 23757373539) (lf 1080961229026328744) (lf 1080961229026328744))) (node (node (lf 10403029131) (lf 106115490054320) (lf 1056833) (lf 10403029131)) (node (lf 119307280507017) (lf 114363102445710) (lf 3490139) (lf 119307280507017)) (node (lf 12416589993) (lf 66526426882073) (lf 126456051843126) (lf 12416589993)) (node (lf 12685058197) (lf 136904835915977) (lf 12685058197) (lf 12685058197))) (node (node (lf 5301985295) (lf 127008023109831) (lf 3490077) (lf 5301985295)) (node (lf 8117414157133615939732) (lf 1080987069898653896) (lf 3424627) (lf 8117414157133615939732)) (node (lf 4094042157) (lf 136904298930377) (lf 136354475212896) (lf 4094042157)) (node (lf 66524816023607) (lf 1941613) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 86321931657363) (lf 14564270217) (lf 3522863) (lf 86321931657363)) (node (lf 35736342732825) (lf 16443416787) (lf 3539327) (lf 35736342732825)) (node (lf 97318524510351) (lf 123709890928797) (lf 97318524510351) (lf 97318524510351)) (node (lf 136901614297241) (lf 132506990739664) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 13355786375) (lf 103915929829532) (lf 136905574121656) (lf 13355786375)) (node (lf 118209782145171) (lf 14027432077) (lf 3342667) (lf 118209782145171)) (node (lf 127005875314855) (lf 972895731106496662) (lf 136349643374616) (lf 127005875314855)) (node (lf 450611) (lf 128108608643239) (lf 450611) (lf 450611))) (node (node (lf 13624270987) (lf 178126521466952) (lf 8657969217) (lf 13624270987)) (node (lf 7969714099905612644488) (lf 62128917192781) (lf 3408225) (lf 7969714099905612644488)) (node (lf 15637881001) (lf 123709622509781) (lf 123158187999296) (lf 15637881001)) (node (lf 1396146674501730326) (lf 1117024664621465768) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 113259295359110) (lf 963883583378350214) (lf 3440927) (lf 113259295359110)) (node (lf 2214780943) (lf 5839151123) (lf 3449251) (lf 2214780943)) (node (lf 15906218155) (lf 8265118743802991411352) (lf 15906218155) (lf 15906218155)) (node (lf 66524279119897) (lf 16175177933) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 954862087250813074) (lf 5302214667) (lf 3424567) (lf 954862087250813074)) (node (lf 123708011454621) (lf 14564368533) (lf 1490998) (lf 123708011454621)) (node (lf 96768768655502) (lf 1843297) (lf 96768768655502) (lf 96768768655502)) (node (lf 136902151184553) (lf 7852417075) (lf 136902151184553) (lf 136902151184553)))) (node (node (node (lf 11208417415) (lf 11806492703664571351072) (lf 1711438234930479196) (lf 11208417415)) (node (lf 963870385950048390) (lf 44535523139599) (lf 3490127) (lf 963870385950048390)) (node (lf 819750800968704134) (lf 53332287348821) (lf 117658213859356) (lf 819750800968704134)) (node (lf 93091568025198314593337364) (lf 127558852591782) (lf 93091568025198314593337364) (lf 93091568025198314593337364))) (node (node (lf 95118293049483) (lf 14228750536) (lf 3227907) (lf 95118293049483)) (node (lf 7969822190145161560200) (lf 132505178595529) (lf 3342691) (lf 7969822190145161560200)) (node (lf 3154468875) (lf 136904298930391) (lf 126457662455886) (lf 3154468875)) (node (lf 828762948696850582) (lf 1941731) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 10134659219) (lf 14027399367) (lf 3178789) (lf 10134659219)) (node (lf 19193315342) (lf 14228807826) (lf 3391869) (lf 19193315342)) (node (lf 15906349229) (lf 23220420682) (lf 15906349229) (lf 15906349229)) (node (lf 66524279021593) (lf 62129722695761) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 5838675991) (lf 13893197963) (lf 3391803) (lf 5838675991)) (node (lf 123158188531864) (lf 1761367) (lf 1835104) (lf 123158188531864)) (node (lf 62126769446953) (lf 12987084341976047943712) (lf 62126769446953) (lf 62126769446953)) (node (lf 21072674866) (lf 2007157) (lf 21072674866) (lf 21072674866))))) (node (node (node (node (lf 1204359) (lf 4362575917) (lf 2039929) (lf 1204359)) (node (lf 5838659591) (lf 5436448781) (lf 3506497) (lf 5838659591)) (node (lf 12081004712) (lf 1540278906820018198) (lf 100065759117336) (lf 12081004712)) (node (lf 132504104607919) (lf 123709555343520) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 1006739467) (lf 106115557105825) (lf 1056889) (lf 1006739467)) (node (lf 119307280507029) (lf 114912858267791) (lf 3359067) (lf 119307280507029)) (node (lf 11879653543) (lf 53332287348761) (lf 113261912113206) (lf 11879653543)) (node (lf 12685090997) (lf 66528037642281) (lf 12685090997) (lf 12685090997))) (node (node (lf 5301723147) (lf 118211393167559) (lf 3514795) (lf 5301723147)) (node (lf 121508719730837) (lf 1080978823360118984) (lf 3482023) (lf 121508719730837)) (node (lf 95669055742090) (lf 136904298930389) (lf 136353804124246) (lf 95669055742090)) (node (lf 1515577) (lf 1859755) (lf 1515577) (lf 1515577))) (node (node (lf 12013756563) (lf 15638077641) (lf 3244331) (lf 12013756563)) (node (lf 4362346521) (lf 7852433429) (lf 3441023) (lf 4362346521)) (node (lf 1360113478899384334) (lf 761885) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 106115288719513) (lf 13577380161132188794928) (lf 106115288719513) (lf 106115288719513)))) (node (node (node (lf 1543626759) (lf 4362575925) (lf 13872528070709319761976) (lf 1543626759)) (node (lf 100615582834823) (lf 15906480331) (lf 3293509) (lf 100615582834823)) (node (lf 56628540203047) (lf 118761685926086) (lf 123155503644696) (lf 56628540203047)) (node (lf 1466419) (lf 1884387) (lf 1466419) (lf 1466419))) (node (node (lf 11476770955) (lf 106115490054304) (lf 8658034801) (lf 11476770955)) (node (lf 119309428007063) (lf 113813011087502) (lf 3539291) (lf 119309428007063)) (node (lf 11879653513) (lf 66526426865689) (lf 131953610063926) (lf 11879653513)) (node (lf 16443220149) (lf 136904835915945) (lf 16443220149) (lf 16443220149))) (node (node (lf 113811198697611) (lf 118211393151111) (lf 3522845) (lf 113811198697611)) (node (lf 8117414157133615939724) (lf 1728595) (lf 3252619) (lf 8117414157133615939724)) (node (lf 7315267629) (lf 123709622395033) (lf 131956831289446) (lf 7315267629)) (node (lf 66524279136297) (lf 7584194637) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 117108257235091) (lf 15638012041) (lf 3211569) (lf 117108257235091)) (node (lf 53330676293657) (lf 14295916693) (lf 1245208) (lf 53330676293657)) (node (lf 97318524477583) (lf 123709890863261) (lf 97318524477583) (lf 97318524477583)) (node (lf 106115288703129) (lf 132506990739632) (lf 106115288703129) (lf 106115288703129)))) (node (node (node (lf 10134610055) (lf 1581121) (lf 136905573990584) (lf 10134610055)) (node (lf 118209782145159) (lf 15906611405) (lf 3359055) (lf 118209782145159)) (node (lf 100617059360903) (lf 118761685827734) (lf 100066027552796) (lf 100617059360903)) (node (lf 100617462112403) (lf 128108608413863) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 11476885643) (lf 1679561) (lf 8657838145) (lf 11476885643)) (node (lf 7969822190145161576596) (lf 123709085573325) (lf 3490145) (lf 7969822190145161576596)) (node (lf 15637749897) (lf 136903762043093) (lf 131954281152576) (lf 15637749897)) (node (lf 1396146124410372118) (lf 1080992019110232232) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 113261375774858) (lf 1035941177416278150) (lf 3473695) (lf 113261375774858)) (node (lf 19193397270) (lf 679955) (lf 3187075) (lf 19193397270)) (node (lf 12685025453) (lf 9150593986187708924056) (lf 12685025453) (lf 12685025453)) (node (lf 35737953443865) (lf 16175177901) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 954862087519248530) (lf 1486230763086635018) (lf 3506487) (lf 954862087519248530)) (node (lf 123708011454617) (lf 16443482325) (lf 1572928) (lf 123708011454617)) (node (lf 96218677297294) (lf 12987084341976316444752) (lf 96218677297294) (lf 96218677297294)) (node (lf 136902151184537) (lf 203417436569682) (lf 136902151184537) (lf 136902151184537)))) (node (node (node (lf 13355901063) (lf 11806492703664571285536) (lf 1711438234930479164) (lf 13355901063)) (node (lf 1253401) (lf 43435743043599) (lf 3408215) (lf 1253401)) (node (lf 1035923583082487942) (lf 66526426882133) (lf 123155772080156) (lf 1035923583082487942)) (node (lf 12416622771) (lf 127008761233574) (lf 12416622771) (lf 12416622771))) (node (node (lf 112710479093899) (lf 1630279) (lf 3326211) (lf 112710479093899)) (node (lf 10403070090) (lf 132506252353743) (lf 3424615) (lf 10403070090)) (node (lf 1342097980676988938) (lf 123709622509721) (lf 136353267253326) (lf 1342097980676988938)) (node (lf 101167352135846) (lf 1941707) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 10403094675) (lf 14564270279) (lf 3195173) (lf 10403094675)) (node (lf 1318945) (lf 14363025554) (lf 3416479) (lf 1318945)) (node (lf 1433647) (lf 23220338762) (lf 1433647) (lf 1433647)) (node (lf 106115288719541) (lf 62129722695729) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 47832447000599) (lf 113263389532298) (lf 3506491) (lf 47832447000599)) (node (lf 160532187676712) (lf 48934106587159) (lf 1884262) (lf 160532187676712)) (node (lf 11216124826914795126824) (lf 123709622460577) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 21072674858) (lf 991349) (lf 21072674858) (lf 21072674858))))) (node (node (node (node (lf 1204363) (lf 532541) (lf 13872528070710125199448) (lf 1204363)) (node (lf 5838921751) (lf 7315628109) (lf 3522881) (lf 5838921751)) (node (lf 1368103) (lf 119311441748119) (lf 105563317338136) (lf 1368103)) (node (lf 132504104607917) (lf 1013430876934635680) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 2885804043) (lf 106115288670369) (lf 1056881) (lf 2885804043)) (node (lf 119307817394327) (lf 114363102478534) (lf 3391835) (lf 119307817394327)) (node (lf 12416524455) (lf 66526426882121) (lf 117659958689846) (lf 12416524455)) (node (lf 12416622741) (lf 136905372803303) (lf 12416622741) (lf 12416622741))) (node (node (lf 3154239495) (lf 127008023060679) (lf 3547567) (lf 3154239495)) (node (lf 6936696433977169445004) (lf 1080987069898670284) (lf 3506545) (lf 6936696433977169445004)) (node (lf 3288703019) (lf 123709622493337) (lf 126458870415456) (lf 3288703019)) (node (lf 66524279136309) (lf 1663147) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 14161436819) (lf 14027399305) (lf 3457327) (lf 14161436819)) (node (lf 6509830169) (lf 14564368595) (lf 3473791) (lf 6509830169)) (node (lf 1360112928808026126) (lf 6510321693) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 136902151184567) (lf 13577380161131920359472) (lf 136902151184567) (lf 136902151184567)))) (node (node (node (lf 9597689991) (lf 106115557138589) (lf 136904835801273) (lf 9597689991)) (node (lf 118207768879239) (lf 14832771277) (lf 3342661) (lf 118207768879239)) (node (lf 100617059377319) (lf 972895731106496662) (lf 126454038577176) (lf 100617059377319)) (node (lf 3691421747) (lf 1892455) (lf 3691421747) (lf 3691421747))) (node (node (lf 10403045515) (lf 106115489988768) (lf 8658034753) (lf 10403045515)) (node (lf 119309428007061) (lf 1712209) (lf 3318163) (lf 119309428007061)) (node (lf 15637815465) (lf 66526963769369) (lf 136351656640566) (lf 15637815465)) (node (lf 1396146674501828646) (lf 136905372803273) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 113811198697607) (lf 127007486173319) (lf 3359007) (lf 113811198697607)) (node (lf 8117414155484147122316) (lf 5839167571) (lf 3375481) (lf 8117414155484147122316)) (node (lf 11879686315) (lf 136904298930329) (lf 136354877866086) (lf 11879686315)) (node (lf 35737953542169) (lf 7584194605) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 99516339658901) (lf 1663051) (lf 3424565) (lf 99516339658901)) (node (lf 106113677893785) (lf 14832836821) (lf 1277980) (lf 106113677893785)) (node (lf 96768768688294) (lf 123160135106764) (lf 96768768688294) (lf 96768768688294)) (node (lf 136902151184565) (lf 132506990543024) (lf 136902151184565) (lf 136902151184565)))) (node (node (node (lf 11208351879) (lf 35738222010417) (lf 136904768684216) (lf 11208351879)) (node (lf 819738705199775878) (lf 8707854109071898132620) (lf 3440975) (lf 819738705199775878)) (node (lf 127005875364007) (lf 118211594469526) (lf 105563585773596) (lf 127005875364007)) (node (lf 12081062034) (lf 127558852821190) (lf 12081062034) (lf 12081062034))) (node (node (lf 13624500363) (lf 1745097) (lf 3162371) (lf 13624500363)) (node (lf 7969822186296669536392) (lf 132505178595533) (lf 3514795) (lf 7969822186296669536392)) (node (lf 1400875) (lf 119311441764505) (lf 117661569302606) (lf 1400875)) (node (lf 101717107859607) (lf 1117020816129196200) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 113261375774854) (lf 1035945575462789254) (lf 3490079) (lf 113261375774854)) (node (lf 19193397262) (lf 118211795902611) (lf 3219847) (lf 19193397262)) (node (lf 11879686285) (lf 190221686292554) (lf 11879686285) (lf 11879686285)) (node (lf 66524816023593) (lf 131957301805228) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 1237015) (lf 13893214411) (lf 3522871) (lf 1237015)) (node (lf 105563922071704) (lf 14832803989) (lf 1687630) (lf 105563922071704)) (node (lf 1450033) (lf 12987084341976316444704) (lf 1450033) (lf 1450033)) (node (lf 7084382990303170461848) (lf 203417436438578) (lf 7084382990303170461848) (lf 7084382990303170461848)))) (node (node (node (lf 13356032135) (lf 11806492703664302850080) (lf 1711438234930348092) (lf 13356032135)) (node (lf 48929945346069) (lf 1504246261309063182) (lf 3424599) (lf 48929945346069)) (node (lf 1035927981128999046) (lf 48934106603545) (lf 126454307012636) (lf 1035927981128999046)) (node (lf 12685058227) (lf 1908841) (lf 12685058227) (lf 12685058227))) (node (node (lf 112161729912970) (lf 47834058006599) (lf 3350935) (lf 112161729912970)) (node (lf 10478164998020239958036) (lf 132506252353741) (lf 3244397) (lf 10478164998020239958036)) (node (lf 96218878664843) (lf 136903762043081) (lf 123159664394326) (lf 96218878664843)) (node (lf 101167352135830) (lf 1941675) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 12013707411) (lf 15638012103) (lf 3227941) (lf 12013707411)) (node (lf 2214830105) (lf 5973385299) (lf 3359103) (lf 2214830105)) (node (lf 26941189349391) (lf 1810525) (lf 26941189349391) (lf 26941189349391)) (node (lf 101717107974297) (lf 62129454063665) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 3691175955) (lf 5436448843) (lf 3522875) (lf 3691175955)) (node (lf 1417385) (lf 1540279456911474758) (lf 1966192) (lf 1417385)) (node (lf 106114751783085) (lf 123709823844560) (lf 106114751783085) (lf 106114751783085)) (node (lf 21072592938) (lf 8121131061) (lf 21072592938) (lf 21072592938))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154e278817909e9 0x222aac2630475 0x13842274557811e 0x151c1d0854a889f) (w 0x156e27084828ab3 0x15442a4832f0a21 0x121e22384868abb 0x13422afc32f09d9)) (q (w 0x157c28044d189a6 0x158e13183548ac3 0x101a2b2c3410475 0x113c25845678742) (w 0x112426f84228ad3 0x137a2b5c4cf0893 0x108c2b6c4b109c2 0x11e22b8c37b0adf))) (q (q (w 0x15ac2b3447989c2 0x15d62b584088ae7 0x15522bbc1290771 0x15ee15585798512) (w 0x15f626f84e10981 0x102a22cc44708b1 0x13a4211456b8ad6 0x160622b84450aff)) (q (w 0x6fa2c1c23d0555 0x15ec156458580ee 0x3a607484fa8af7 0x161e27c824b09f9) (w 0xeda2c4c1cb035d 0xa9a2c5c25f072a 0x98c18a427984f2 0x11e4241458d84b6)))) (q (q (q (w 0x15e617385788b1f 0x12ca2c8c1ed0209 0xe12259c4db09ba 0x12dc25a4593857a) (w 0x1262242c4850b2b 0x6241184499898a 0x166616083848b2f 0x11ca24dc4b70935)) (q (w 0x15a41bc44738882 0x129627084a48b37 0x137423d459d8962 0x13622cfc45108f7) (w 0x10fc24744a5894a 0xa9a2d0c4630466 0x139421145a38496 0x16460f8859089cb))) (q (q (w 0x5ba2b2c3370ac9 0x110c23345a5822e 0x16a615a823a8b4f 0x127a2d5c44508e9) (w 0x16b6229849f89a6 0x139a2d7c47308a5 0x5942118467098a 0x11ae223846a898b)) (q (w 0x70a2d8c17f045d 0x137426d45b3822e 0x111622284568b6b 0x41222bc12f0825) (w 0x5fc08245b78306 0x16ee0f881048b73 0x10fe07e843f08c5 0x872231c1830b71))))) (q (q (q (q (w 0x6141154485890a 0x125627084948b73 0x1274270c4dd094d 0xaaa2dec359093b) (w 0x12f41c845bf8496 0x10942a544418882 0x4bc08245c18852 0x55420a8417035a)) (q (w 0x17160c3822e8b87 0x8b4118834f0b85 0x171e0f280f50b87 0x6ac17b80c500e9) (w 0x110c22a80d8818b 0xcc028446788ce 0x8ea2e4c2ab054e 0x172e1c182a70516))) (q (q (w 0x172a2e6c19f0379 0x16c06245cf856a 0x45c2e6846280b7 0x173608b839a818b) (w 0x137a2e8c11702e9 0x137e211821d0ab6 0x1d21c8c3a10721 0x119c0b2455b8342)) (q (w 0xb5e16b831088cf 0xfbc1f68265076d 0x17560d181968ba7 0x175e087818302e5) (w 0x362274c4b709d1 0x9a41f845d98b02 0xa2416545db84c6 0x177615582ad04c6)))) (q (q (q (w 0x1472221c4430985 0xa441eb44c386ca 0x8dc11c82ca87af 0x132e26984ca8bbf) (w 0x1324238c4dd08e1 0x178e0d282128bc3 0x4122f2c4cf0819 0x135421b414f829e)) (q (w 0x3f4000845b09ab 0x132626e84c88bcf 0x13c2f4c04d0011 0x9ae13580228bd7) (w 0x10de21c84370001 0xaaa21cc25b04ad 0xff41fb45ed803a 0xab421c82a88bdf))) (q (q (w 0x624109822a8873 0x17ce07f81010be3 0x11fa2fac2bb0475 0xff420f4447888e) (w 0x17de23c84d888ff 0x5c22fcc1250239 0x5c22fdc15102aa 0x64c0fd45fd824a)) (q (w 0x18060f1822a8bff 0xdfa1d4c3a907d5 0x5e427f4603857a 0x181e2a984fe8c0b) (w 0xc5c188825d04a9 0x12f626984bc8c13 0xab2305c197037d 0x7c18b460d8496)))))) (q (q (q (q (q (w 0xbbc11d460f8036 0x15e62bc83148c23 0x8ea309c2f10475 0xc5a30ac3330672) (w 0xd2c11d4617849a 0x11c623884a68c33 0x8ea30dc6150629 0x6a4201461d85d2)) (q (w 0x102a30fc411082e 0x4cc1da440b8656 0x105a310c411082a 0x50c0ba4623825e) (w 0x16a615c85a88c4b 0x8ba313c2bd054d 0x122a314c231034a 0x122e119800109aa))) (q (q (w 0x63e0c781910bcd 0xee01d8211018d 0xe020c8c2c10475 0x3f2160c385051e) (w 0x55411644d58b42 0x98c1c045a18462 0x974129462b8706 0x121624283768c5b)) (q (w 0x1052263c4b7098d 0x22317c4110266 0xdda318c093012a 0x1ec06a46338ad2) (w 0x18de0ee84628c6b 0x114231cc195037d 0xff42b5463b89ba 0x15be2b783768ad7)))) (q (q (q (w 0x6c231ec4e109c5 0xb440c9835908e2 0x9c4139848a88e3 0x18fe2cf81fc84e3) (w 0xfc2320c2c506fd 0x3bc1164643874e 0x129e31d84a68c8b 0x8ea31dc35b01aa)) (q (w 0x18621a6c34d068e 0xafc0c84619868a 0x191e09f81048323 0xc5a2b4c56906f5) (w 0xd841ad46498496 0x17f62fe81748c97 0x193615580170b91 0x193e1ac859d06ed))) (q (q (w 0x9d421e84810925 0x131c25a44938002 0x6c42d584a0896b 0x16ae2d781b0898f) (w 0x362328c1f30209 0x352329c3010b5a 0x13a425045698ad2 0x195618184e98846)) (q (w 0x15ba32bc4e30845 0x1374271465986c2 0x137621184db89b6 0x123c11944e38836) (w 0x196e0f18104891f 0x1082250c4b70941 0x13aa26dc42309b6 0x108c0ff865d888e))))) (q (q (q (q (w 0x11de244847683ff 0x197e21181b109d6 0x1986186801d0621 0x198e1548019054d) (w 0xab2332c20b03f5 0x3d41164667803a 0x19ae23b81b48cd3 0x19b633082550619)) (q (w 0x198e153866304ad 0xdfa337c33b0c41 0x6c08e46718676 0x352339c1bd037e) (w 0x15f42114675810e 0x19de08983988afb 0x15de1cb85770739 0xaaa33cc3a70821))) (q (q (w 0x9dc331467b802e 0x19f611d85a90cc7 0x8ca33fc1290769 0xcec3364233891a) (w 0x12ae25b84aa891b 0xb1232ec65d0845 0x19740fd46818472 0x1a0e0c381048cbb)) (q (w 0x15b6211856d06f1 0x18f6211863d06b1 0x1a161c182ef0709 0xc32343c0610011) (w 0xe9c1f546898496 0x190617486408d17 0x156a346c1e70829 0x854303455b80be)))) (q (q (q (w 0x159e21685668c0f 0x1212062c2210189 0x8d42e74221886a 0x10f621e8000890b) (w 0x3f2000c43b0001 0x117407e443b88b6 0x117622f80fc88b7 0x66a07ec46101f9)) (q (w 0x13ac211419b88de 0x108e273842288bf 0x112a0cdc4d30335 0x1224226444b896e) (w 0x116e26b845a889b 0x1172000c4cd0001 0x12bc119445d899a 0x10f6240843c8467))) (q (q (w 0x1962230c1290b15 0xc74119446f8852 0xa541f74233864e 0x122612c84d48903) (w 0x412257c4490905 0x13360c384b78312 0x122a269c0810879 0xb6226bc243047e)) (q (w 0x12bc10f44e780c6 0x7c40f6868289d7 0x6f22c5c22d045e 0x160431a45cf824a) (w 0x15fc22280d48d1f 0x129625283588d23 0x1942349c1c50459 0x12bc10d465183de))))))) (q (q (q (q (q (q (w 0x82c252841e895f 0x19941f98358894b 0x6342c243f3883e 0x90c11f82708b0b) (w 0xe241fd83f4847f 0xc0c02085828487 0x116c236817c8607 0x116e1b284a482fb)) (q (w 0x1352236c20f0209 0x62a1e6c3cf079a 0xf3e118822d02aa 0xfca252c2cd0621) (w 0xd941ac43f386ca 0x33402e807289ab 0x160e2dd823080bb 0xc54186806305b5))) (q (q (w 0xf4625f83d08b77 0x162a25fc0630011 0x8c40c4818708da 0x8f418a458b81de) (w 0x1a5e2c886448d2b 0xe6234cc55b016d 0xc5234dc39d04be 0x166c06a425184a2)) (q (w 0x1a7e0c883828d3b 0xbfa350c20709bd 0x1ec2ec46a38482 0x2e402d80ba8d4b) (w 0xccc1c0405b845a 0x96c2dd46a78d3e 0x91c2dd46a9846e 0x1dc25246ab846e)))) (q (q (q (w 0x63416683f6894b 0x1abe00a84be8d5b 0x8aa09ec4650279 0x12cc210446583ce) (w 0xe5c00f811a8843 0x6740cb411b8732 0x8ea259c1c30382 0x94219ac33f066a)) (q (w 0xd2411d4251812a 0x1ec2b4434986a2 0x19e417a861e86a3 0xa3c2aa46b1874e) (w 0xebc30f455585de 0xf4c1f546b3846e 0x1ade0fa84168d6b 0x87235cc2070435))) (q (q (w 0x99430f46bb840e 0x132c1fa46bd846e 0x6b420143f589ca 0xa2414586708d7f) (w 0xed408084028d83 0x1a8e16886a28d87 0x1a8a35ac1910d69 0x84423646a389d2)) (q (w 0x1052363c6450d8b 0x82c1f946c983d6 0x1b2e1e9823a87e7 0x8ea366c4010829) (w 0xe9c08e46cf85d6 0x9142dd46d18762 0xc41544245846e 0x1b560f3822c8da7))))) (q (q (q (q (w 0xfaa36bc28b0c21 0xadc1d385a3051a 0x1b6613b82a6851b 0x198a2fac2b70be9) (w 0x56c1174663846a 0x1b76145861c8db7 0x4f60a480010279 0x52608c824f0735)) (q (w 0x15da36fc2e705b5 0x87a370c39704d2 0x120c1bd840d07be 0x1394224859509a2) (w 0x12d41f3437b8afe 0x1036168830087bf 0x194a25ac2d105fd 0x7f2329c07b05a2))) (q (q (w 0xa541f546e3888e 0xad430c46e58476 0x1ba60f984168dcf 0x105411682f50d7d) (w 0x1bb60bb822a8dd7 0x100a210c42106ed 0x1bc620986ef85e2 0x1bce08081030315)) (q (w 0x1bd6134812f0771 0xc5225fc01b097d 0xe941e646f7849a 0x83410d43a38746) (w 0xdac11d420d83a2 0x1be61bf83a586da 0x73e10181cf0435 0xab237dc18102e1)))) (q (q (q (w 0xb9c16c46fd809a 0x17f408f81748dff 0x12d416885bc8e03 0xd1435a86188b7b) (w 0x1c0e1df83ee8d6b 0x8b2273c2e709cd 0x8b20f6c20f03da 0x4a408f4705841e)) (q (w 0x1c2602882a88e0f 0x1882385c10702c9 0x1c2a30fc61f0d86 0x12fc18a462188d6) (w 0x6042e944bf861a 0x1b7c18a46c381fe 0x15e62bc82aa8dbf 0xc52385c1170381))) (q (q (w 0x1c36126861705ce 0x182a387c24b0739 0x12cc08e8101024e 0x1c460c981ae8c17) (w 0x92c30685790c91 0x69411181f68af3 0x12ca0fbc4150c5e 0x1a52317c60b002e)) (q (w 0x641ce46958632 0xff42044019802e 0x4e409d85e68e27 0xe141b585a88e2b) (w 0x176c36547178702 0x97e12f82568d97 0xfaa12bc25d04ad 0x12c27b4719875e)))))) (q (q (q (q (q (w 0x1c7612082a08e37 0x13d238fc04b0bb1 0x110424b40e981d2 0x125e168864e8883) (w 0x116e16883fd08b5 0xb62129c69b04a5 0x5040ba42d985d2 0x1c861ea85d28c9f)) (q (w 0xfc2391c1dd0209 0x84408247258322 0xe0c14980d08e4f 0x78c391429386da) (w 0x1ca6095814e8e47 0x1cae11a823706e1 0x18aa261c3610985 0x7cc118462b8e56))) (q (q (w 0xd7c18c83808e5b 0x5400d81728e5f 0x1cce1c683c88e63 0x104c20a82690cfd) (w 0x8dc33f84168e6b 0x19fe39a840305e2 0x48c0cc82830911 0x107420d83e10296)) (q (w 0xb220a5c42707c6 0xb0a141c2c7046a 0xac41bc42c78472 0xf861d383ec8593) (w 0x16a21f1c19106fd 0x1412a448985d6 0x41239bc2db0b76 0x12fa39cc6c50b62)))) (q (q (q (w 0x79c20b44bf803e 0xc8c195850c8e77 0x144c192854a8e7b 0xcbc285473d8e7a) (w 0x19c0cb473f8a7e 0xfa40b847418346 0x1a023a1c265076a 0x1cfc2a24681846e)) (q (w 0x68c0de473d8e7a 0x1d163a081be8e7f 0x1d1e0f3868d0622 0x65a018c03102dd) (w 0x1d260e081bd00c2 0x5ca3a5c2670045 0xd342cc40318062 0xaf438d474d846a))) (q (q (w 0x104c17886ca8e9f 0x4a40b946cb882e 0x1d0c1554751825e 0x7d4334474384be) (w 0xc6420b873c8cd3 0x1d56200823a8ea7 0xcce1c183330b51 0x2ea3abc6150709)) (q (w 0x10c21e475980de 0xac01f475b891e 0x139a015c0cb01a2 0x3bc0f6403f860e) (w 0x139e21586ba83db 0x11fa15dc2bb0e31 0x98c35446bb884a 0x836212820c8d53))))) (q (q (q (q (w 0x1212164c4310591 0x3fc39044858472 0x15ce21685728e33 0x15a2b5c4250ad5) (w 0x91202ac0550006 0x10ac3504057867e 0x17f62fe8742848b 0x8aa390c1150965)) (q (w 0x1864346474383ba 0x1d7e39583e28ebb 0x5c23b0c099037d 0x8443914763878e) (w 0x472391c231045e 0x1d963a48197000a 0xc40294767833e 0x1dae12a83148ed3))) (q (q (w 0x56c0a885a50d85 0x45c08785d28d87 0x1dbe00a81c08edb 0x1dc634680a701f1) (w 0x7043b9c1170e69 0xe6434d83b88eeb 0xe7c11e85cc8733 0x8dc11c86408b9b)) (q (w 0x1a6e09287488c83 0x1dde20981a3037d 0xe723bcc20b0d75 0x103429f425384a6) (w 0x1df60a0816e8ef7 0x18023bfc2bd01f1 0x2440df46018312 0x1e0e1b686148f03)))) (q (q (q (w 0x148a3c2c2eb0805 0x7c155478786ca 0x1e2e00e81c08f13 0x223c6c3090131) (w 0x18423c7c0610e62 0x1846188831704ba 0x105a3b7c0170edd 0x262132c26504c6)) (q (w 0x5d23c8c33b069e 0x24c0df4793822a 0x1e5e08b81bc8f2b 0x1e6621284dd0d75) (w 0x1cea274c4e90819 0x1e761d8879b8de2 0x1bbe20986ef082d 0x16a3cfc1f3075a))) (q (q (w 0x3d41188381025a 0xe8c193840680b7 0x6c23d0c425079a 0x43429247a38326) (w 0x6540de453b8a76 0x46e1d3811a8f4b 0x142a30ec61d0cc1 0x12fa285c08700f2)) (q (w 0x1ec29344bf8006 0x13ea282c50b0a0a 0x111406b450b81ce 0x108e21384228a4f) (w 0x1ba23d3c1e70379 0x12843bd47a9875a 0x18142a985348ef7 0x154e1b6834c8a6b)))))))) (q (q (q (q (q (q (q (w 0x702302c1cb09d5 0x173415047ab811a 0x1eb61d384128b9b 0xf423d7c34f0829) (w 0x1dc2ec43d188ba 0x1b8e371845e88bb 0x4123d8c35f0c05 0x167c06d47b38c52)) (q (w 0x20c21b47b583fa 0xad615a834c886f 0x122a136c26d0045 0xb9402c800d04b2) (w 0xde420f8285004a 0x2fc06b80d506ee 0x11142ca84d90182 0x7ec23e84790896))) (q (q (w 0x96214820b06ce 0x16621483610d39 0x3060cf819d0b71 0x2d4058801104d5) (w 0x1c1a135c1a50356 0xebc3924285802e 0x1a7c1a2838085cb 0x34617980d0869b)) (q (w 0xfbc2ed82950475 0x73408481ae85e7 0x1fc04185e6835f 0x10de03f8436839b) (w 0x4ec0858109031d 0x18641c2410b8272 0xdac1b685a90897 0xe141b6861888f3)))) (q (q (q (w 0xbbc179447d8706 0x122e15e83f085e7 0x5c22f3c1f50f5d 0xc43c746478c8e) (w 0x1a7608b870b037a 0x1e3e39a81a30cfd 0x6f2099c1330ced 0xf4233bc19f034a)) (q (w 0x35a3dbc287029a 0x43c3a447b98096 0x40413581ba8f77 0x1b2c1f641bb833e) (w 0xe9c0c2867284d7 0xb442f746cb83ce 0x1ef60b984f08bdf 0x16ae04385ab0ce9))) (q (q (w 0x1efe0ad815507c1 0x13ca3e0c04f02e9 0xc8c28047c38cea 0x1f1e38f84f68f8b) (w 0x13fa3e4c3190add 0x125a3e5c4f70562 0xd4a24bc5010646 0x105420982ef04d2)) (q (w 0x1f3e2e884f08f9b 0xd6226fc17909bd 0xf9a17ec4ab05fa 0xa04249457d8afa) (w 0x9fc023875a8927 0xd6c06b82d505be 0x138412c845906b2 0x195c2b6845f0ade))))) (q (q (q (q (w 0xbf4348425986c6 0x13ca13fc56f0afe 0x86c16ac5010396 0xac41ef82c885bf) (w 0x1dc31081c08593 0xdda17ec5d908be 0x113c25883df86c2 0x44e08987488c43)) (q (w 0x1b8c222815f01ad 0x1d6e103857f048a 0x2f212cc2590a35 0x105205ec003000a) (w 0xd8c13f47558eaa 0x1f461d183e686c7 0x137a3adc42b0eb5 0x64c32e44338866))) (q (q (w 0x1f4e38d84f089bf 0x13ba3eac15b07d9 0x12dc2c147d781c6 0x24434c8780896f) (w 0x1a662c080d68b07 0x1c9a3ecc43109fd 0xd8c277472783da 0x1f6e03b869086c7)) (q (w 0x13b23eec6c70fad 0xcbc29e47df81ce 0x11643dc47e18a12 0x15841bb47b98972) (w 0x1f8e31a84ec8ac3 0x1a321b3c3670a45 0x1dfc1f747c98f92 0x1f9e3c781c08fcb)))) (q (q (q (w 0x1d223f4c1e30b2d 0x11fc2a247eb8cee 0xf2c13283a888ff 0xfec178841b06a6) (w 0xd4e1d387ad082e 0xea61b0863301a9 0xc0a20dc07b0f8d 0x1ec27285d9093e)) (q (w 0x39c2b8841b055e 0x138c1ed84068607 0xc0a1edc4e509a2 0x84428d4303864a) (w 0x4140c380250456 0xc5c00f86088837 0xcfc1da44e38382 0x18ce0f3868d0826))) (q (q (w 0x8441158157019d 0x15861b085608f8f 0xea201cc28b0071 0x1ee427b47e18fc2) (w 0x39c04e87b98ac2 0x119c10886ec8fdb 0x5741e7871b01f2 0x61c3ea822a88cf)) (q (w 0x8440ad87e48ddb 0xf7c19785008fcb 0x12e422c80d487bf 0xa9c29b43df87be) (w 0x150c3a982b1072a 0x12c4137835306ee 0x1144227863b0b6a 0x16406a8361055e)))))) (q (q (q (q (q (w 0xc641d442b186e6 0x1d0a1a9c3a70e76 0x62c07c83a9841e 0x4140c5c103079e) (w 0xdcc0ae835308ce 0x41c0f380e7013a 0xa3419a873a86a7 0xa3c3e3428d874e)) (q (w 0x177c07c810500e6 0xbc1e7818b0596 0x2413d85a30c1a 0x1e541a98057051a) (w 0x39c04e83730562 0x57433987a70606 0x1dc3d3801b03ce 0x79c3d6818a80e7))) (q (q (w 0x1c6c31080d8851b 0xa3431983e90b92 0x57427c80950612 0x79c209807706e6) (w 0x68c232868d0632 0x1cc0308197033e 0x1ce18180e7013a 0x1cc03b80e707bd)) (q (w 0xa362b5850080e7 0x67c3b383a70f35 0xbd420142b183ce 0x19c3e383170f9a) (w 0x65c1ca806500be 0x62c07c879b020a 0x7040df878f079e 0x1ddc3cd405f83ce)))) (q (q (q (w 0x1c6c262406583ce 0x11940bb83e90c9a 0x1400f8197033e 0x17c083815d0da2) (w 0x79c0df81c100ca 0x1b7a02fc37302ba 0x65427c86490496 0x19c324418b837e)) (q (w 0x6340c581970836 0x1c342fa418b837e 0x47400f864d09f2 0x17c0ae87ed0316) (w 0x70404e80e70606 0x1924161418b80e6 0x61c1ea85d307de 0x9741aa8239020a))) (q (q (w 0x70c03383170622 0x77427c83730966 0x274039805f0316 0x116406b418b8606) (w 0xc5417385f48473 0xb0e324824b0c9a 0x14307870d05b5 0x5743dc82c3023a)) (q (w 0x1cc02f84f90316 0x62e04e80e70606 0xd4e2a2873d0ad5 0xd4c18883190cb1) (w 0x7040e18067038a 0x1cc02f83730966 0x70e04e80e70606 0xd4e1b9873d08dd))))) (q (q (q (q (w 0x39c039805f0f71 0x158c2d14355813a 0xc5437082e70786 0xd4c1aa86490496) (w 0x39c039805f06e6 0x15ca1a9c18b013a 0x150c2a0835587fa 0x183a1efc5450e7a)) (q (w 0x1400f83df0dbe 0x5740e18353023a 0xc0c039805f06e6 0x147a02fc18b013a) (w 0x15da039c3fd0ace 0x27612586e10d56 0x12cc31787890c15 0x44e08081128317))) (q (q (w 0x19620e1c3fd0839 0x1cec28040e781ce 0x78c08087490252 0x17c073832f0632) (w 0x79c3f3867280bf 0x13fc1fe856681cf 0x133c094c50109fa 0x78c08943038892)) (q (w 0x78c080879c865f 0xf7e125831486a7 0x106e1d084490bc9 0x6f433981250455) (w 0x158e125857a88cf 0x15fc2ca83db06e9 0xf6e02f84ec86eb 0x15ce00e83090c59)))) (q (q (q (w 0x1b543eb872709d9 0x29c276457781ba 0x1e6c03281ad0daa 0x16561d387ad0e76) (w 0x6fc0c6802509dd 0x12e422c80d500ee 0xf3c07784c306ee 0xf6c012c37302ba)) (q (w 0x1656089805f0b2a 0x1e0403b84e90a35 0x554082819f037e 0x38c36a82310e4e) (w 0x44c1ed859501ba 0x165638d80d689d3 0x1654161849709f1 0x116406a80770382))) (q (q (w 0x1b1c26183770972 0x13a4089837302ba 0x13b43ee805f09da 0xdd21bbc11300be) (w 0x144c28883fd06c2 0x9602f802506eb 0x1c9c26187990a45 0x374071822d0402)) (q (w 0x13a41bb8375004a 0x96089805f06e6 0xf92071c0890c71 0xe9c39d43758fa2) (w 0x165416181c086ef 0x15fc12c84450122 0x1b1c3eb815d06c6 0x96602f84ed0226))))))) (q (q (q (q (q (q (w 0x13e2161c32309f1 0x6b423243638f8a 0x68405b44978de6 0x156a25cc1970046) (w 0x1e0418880b505da 0x1c6c22e44e98122 0x177c011864d016e 0x100c08c839505f2)) (q (w 0xdcc2bb84970e92 0x1cec1d5841502ba 0x9418c87a909da 0x12e212cc05f04b2) (w 0xc54188824700ce 0x13e4048878104a2 0xc6428084ed0646 0x17c01282590226))) (q (q (w 0x4140d187c8804b 0x130c1588465030e 0xd4c36386730aee 0x19fc3a4424786e6) (w 0xf3c053868c84a3 0x944080849701ce 0x17c0ae83db048e 0x19c30540e7804a)) (q (w 0xc5418881c1003e 0x13e4033c0910f02 0x14042b783190646 0x5742c587d70986) (w 0x9407383db06e6 0x96600f811c848f 0xac61e7869b0461 0x19621a9c0ef03da)))) (q (q (q (w 0x91c1ed83530fae 0x19c1b1424782ba 0xf6c0ae82470632 0x15f2012c02501ce) (w 0x1d9433940678742 0x940f284ec81cf 0xb0c181402580be 0x3fc2f8405f880a)) (q (w 0x14441928542848f 0x140c192851a8587 0x13b419284f88607 0x61c3ea822e864b) (w 0xd8e1cf810506a7 0x1d2a1b9c2110b89 0x57429a400f801e 0x10160f0877687b7))) (q (q (w 0x16a25cc1010f3d 0xec4365405b83e2 0x156e17386408a6b 0xb920d2c1a50375) (w 0x79c3cd41bb846e 0xdd6212837485cb 0xb22131c2630d79 0x10bc30242c98862)) (q (w 0xb1e11b82c6885f 0x15442a183fd0815 0xe8c20e440b8a22 0x13442da8369080e) (w 0x139432b879903a6 0xda61fe820b0ad6 0x1f8a1d1c02509f5 0x134627c845f08b2))))) (q (q (q (q (w 0x15be27c832b09d9 0x3741d180f509a1 0xf3c379869a8aef 0x1e64397856a8b17) (w 0x16d608983ce8b2b 0x1e1c2e2c2d10c79 0x8bc0ee86828bbf 0x15fa2f2c7e9045a)) (q (w 0x1cf4286807b0ef6 0x3441c045f18a7e 0xd9427740d186d6 0x1e62302c5010f32) (w 0xdd2305c54b0986 0xc741048385055e 0x13e42b585950632 0x7140bb840b0a02))) (q (q (w 0x17c42bb822d045e 0x112426784c1004a 0x196c0ae82b086eb 0x15dc302820f0422) (w 0x162a158c3750402 0x15dc0f2823102ba 0x37c29042b18562 0x13b406f84ee86eb)) (q (w 0x1fa436284d10817 0xac42f282b10aee 0xd1c34f44d18aee 0xd7c34f45218702) (w 0x8c05d83470f32 0x84c0d581a5011a 0x1fa411881550e9a 0x8b4100802509f6)))) (q (q (q (w 0x15dc15884d103ca 0x13440f2822d0d8a 0x14042bb82b10fd2 0x40409782e48563) (w 0x4bc0ae83ce825f 0xac42bb81e70462 0x6b429a8412868f 0x39a268c1e7033e)) (q (w 0xd1c26882e5074e 0x79c36a8231025e 0xac62bb815d0562 0xac408087bb09e1) (w 0x45c1cc42e583c6 0x15241aa8546868f 0x151e39e805f0a6b 0x17c29f845b0a39))) (q (q (w 0x14042a3864508b7 0x1cf40e2856a8a8f 0x151e280854703ca 0x1c2c03b80dd0bb1) (w 0x17440b78041044e 0x151c08b8399078a 0xe6617282b109e2 0x151e2a1832b0a21)) (q (w 0x15062a0832b0a1d 0x150c2bbc6350a21 0x13fc1aa84fc8b17 0x17963bc85028b2b) (w 0xcac28d820b08fd 0xabc1bf835f0bca 0x112426084d907ce 0x15042a383190742)))))) (q (q (q (q (q (w 0x133c389451b8b2a 0x15ac2a083a10892 0x5dc11581c509fe 0x1a3c289451b8a36) (w 0x37428d85418a8a 0x146e1cc80f501e6 0x6f43b780610131 0x17440b782270e16)) (q (w 0x13c408b8347078a 0xac41cc80f50a36 0xda428e439985ca 0x1cf402f85490a1a) (w 0x116e362845a80bf 0x116c36285df0a89 0x146e08b87ea88b7 0xb9415884f108b6))) (q (q (w 0x143a172c3990446 0x133c039835506d2 0x1442039c56f0892 0x150403985430d1e) (w 0x1cc34e84f080e7 0x89417280f301ea 0x37415883990446 0x7942dc84f085cb)) (q (w 0x1514352851286d3 0x54c0b880410ad6 0x7140ee85d3020a 0x37427885b9030a) (w 0xb941b4873d0c02 0xa9412943698562 0xf1400c83ef073a 0x5bc0b9810502a6)))) (q (q (q (w 0x16e408b818503ba 0xac4300836909e2 0x13640e1415385ca 0x10820e1c3cb0892) (w 0xf2c0e1854b06ce 0x89410085d301ba 0x54c11185f30e7a 0x1eec08241c385ca)) (q (w 0x146c0e1820f0422 0x54c11182b109e2 0xf2c26184da8387 0x70c07785f30ba6) (w 0x88c11284f10a36 0xb9415881530402 0x1df41ea876c82a7 0x6143008743020a))) (q (q (w 0x70e17282b109e2 0x189c3bf825f07e1 0xc41e0876f00a6 0x1d7a129c16f02e6) (w 0x97e1db82370bb6 0x1d82152c77f07e2 0xefc0b88053000e 0x3041298115054a)) (q (w 0x17cc2e9815b0426 0x6140e182230a36 0x54c07980f509e2 0x14020a9c2b105ca) (w 0x774116405f80be 0x60c08280c50387 0x1f5c27d422382fe 0x69403b869104a7))))) (q (q (q (q (w 0x17c0f2822d0426 0x17a152c17f0446 0x84c0f281510b4a 0xa94314822f0462) (w 0x18dc236822c80bf 0x1c8c0bf818300be 0x54c15884f100be 0xe041af86ba80bf)) (q (w 0x37c28f42a58632 0x1cc276837506aa 0x54c15884f10446 0x1cc26e82a480e7) (w 0x18dc116820100be 0x14040a982b109e2 0x60c31b822d0d8a 0x1ce0a982b109e2))) (q (q (w 0xa961c2874b0175 0x23415283190b29 0x60c10981ab034a 0x1c9c0f2822d02fe) (w 0x13c4111818300be 0x1cc0f2822d0562 0x1792039c50102a6 0xd7c26e847f0656)) (q (w 0x8042b583190702 0x111406f8634834b 0x151428985230afe 0x17c32d8211034a) (w 0x7940e2822f0c52 0x17e0a980730462 0x1fa427881850f65 0x8bc36184f080e7)))) (q (q (q (w 0x54c02f8073030e 0x8442d8405f8562 0xdac354823a82a7 0x69616083850702) (w 0x152c1fe85590ae9 0x4941e741ab8a92 0x1d2409280e68563 0x1ccc0b582a885cb)) (q (w 0x13bc27083f282d7 0x112426c845f088e 0x4043dd432b8cae 0x8440bf822a86ab) (w 0x133c2af812886cf 0xf340a541298892 0x76c0e98331065a 0x6ac286853507fa))) (q (q (w 0x110c1d084d90252 0x3bc21184fd0892 0x16dc172412981e6 0x8b41188211041e) (w 0x13c20a5c32b0252 0x6920e9c0250e72 0x74c2b581ab0632 0x71402f832b0252)) (q (w 0x13fc0a581e303ba 0x52e07984fa8253 0x18541b6805d0525 0x4a6094850080bb) (w 0x69628e820b0c15 0x1041be845d0629 0x2741e1860d054e 0x1a6204ec0dd0496))))))))) (q (q (q (q (q (q (q (q (w 0x27427881ab8e36 0x374094805f034a 0x1c2a04ec4f1004a 0x5bc020822708ba) (w 0x45c1a383c50ba2 0x4a419780dd013a 0x2742da8128813b 0x12140db861a83a7)) (q (w 0x6aa0dbc24b0736 0x18ac1dc81b70816 0x78c2788025034a 0x4a402f81d303ca) (w 0x5442f141ab813a 0x88c118822f02de 0x4a404e81ab022e 0x13c4012814b013b))) (q (q (w 0xb04355823a8357 0x8bc0ab80d100ba 0x79427d81050422 0x9419785b503ba) (w 0x4a404e81ab09e2 0x70c082405d80be 0x60c34e40d18d8a 0x12542e641ab83c6)) (q (w 0x1f2c3f084b10592 0x15a20dbc4fb0ac2 0x15242ae81c38f96 0xa4067835f036e) (w 0x18c40d0804d005e 0x1c2c0de874900ee 0x89406e80f301de 0x1040bb8223044e)))) (q (q (q (w 0x2741e285d102de 0x17c08b81ab068e 0x13a202ec05d0252 0x138a04ec1e5067a) (w 0x176403b81bf0d5a 0xff432b84c90e36 0x1dfc0ca818a819f 0x17cc33980cf01ce)) (q (w 0x15fc22280d500ee 0x412067c4f101ba 0x7740f182270e32 0x13ec07a80f3019e) (w 0x13c4012805f00ba 0x4a60ee8704819f 0x19ca0d5c37301a1 0x77411681b78ece))) (q (q (w 0x18ac1db8353020a 0x33c1d1805d0fd2 0x1fa406841d389e2 0x33c0e9805d06e6) (w 0x16fc38d40cf8a02 0x692068c0410e9e 0x1bb20d2c4f1004a 0xb341098317072a)) (q (w 0x63411583f7033e 0xbf40df81c102ee 0x176403b86570992 0x34406e869883a7) (w 0x7961b2877883b7 0x33c02f81db0349 0x940a584f100ba 0xd8c20441db89e2))))) (q (q (q (q (w 0xff40e981c503ba 0x3442058449099e 0x76c0d2809d065e 0x6ac02e805f019e) (w 0x17406781db065e 0x91a04ec4f10a02 0x6fa067c10103c6 0x3040ee804108ba)) (q (w 0x1c641df810502e2 0x2740c280cf0ba6 0xd52068c0dd00ba 0xea408241a583c6) (w 0x6942e980d107aa 0x34602e809d030a 0x174c06886db00e5 0x2740c2815d034a))) (q (q (w 0x64029407380ba 0x5cc01883c50e1e 0x614039811702de 0x6602f805d013a) (w 0x1432018c5cf0ce5 0x4dc0fc405d8a16 0x60c118405f8402 0xaa40ac83d680e7)) (q (w 0x9ec02681710e66 0xb9c3b5409d8286 0x1b4a068c2db046e 0x3443044037806e) (w 0x32e07d80ca81a3 0x185a076c0ed09d9 0x3ee002870d05b6 0xb120acc4630c8d)))) (q (q (q (w 0x7ac2c141ab84c6 0x44e099811283a7 0xa541e480370289 0x100c11d81030516) (w 0x3ac277403785ea 0x4ce124830e81d7 0xe020a2c6bf03ed 0x1a2433741db874a)) (q (w 0x7de19d82e905ea 0x13ba075c0eb09d9 0x129c1ac40e181c2 0x1f7c02e41f981aa) (w 0x145c06f850680bb 0x88e0c084f081bf 0x89611a823706dd 0x1cb2076c0ed09f5))) (q (q (w 0xa3c24042358312 0x91e21484fa846f 0x9260f986230e59 0x2ca039c1f100e5) (w 0x13c2125c06b0116 0x3b427a41438286 0x37e07580de81db 0x1462075c42b09e9)) (q (w 0x109c27f426389aa 0xa9e03c84ec8517 0xb2617482ef0cd9 0x13d2124c2490209) (w 0xb2439b40e181c2 0x17dc33242c98cda 0x1e0c35541e583ca 0x543c942e5874a)))))) (q (q (q (q (q (w 0xbf61d886e885cf 0xbf2187c1ef0d99 0x4041d881f30de2 0x3d40fa85c285fb) (w 0xcae2638300862f 0xcb6155801f0f15 0x47a197c0f306e5 0x68c0734331802e)) (q (w 0x79c1bb868d0ce6 0xc3c1ea810486a7 0xfc414887250c32 0xd8e1d384b907c2) (w 0x6b4381837d0829 0x16e411880f30426 0x5c17e811e86d3 0xda408fc16f02e2))) (q (q (w 0x5c21b4c3630ca2 0x5041f6816f050a 0xa161b1836907aa 0xa7c28c83650c75) (w 0x141406c84550932 0x1c6c205809701a2 0x9f40018007062e 0xabc15e82bf04de)) (q (w 0xf541f783e10e66 0x346197828509e2 0x98e29b82d104c5 0x9f603d836503f1) (w 0xbfc282831906a5 0x8e425142ff860a 0x57417e82d105fe 0x9f6168827c85ff)))) (q (q (q (w 0xbfc120850f0a3e 0x9f428442ff8e36 0x9f627c82ff0a32 0x14c00381970ec1) (w 0x16e414285fb0ede 0x9f42788185020a 0xbf407a80f301ba 0x8ec1e983ee84fb)) (q (w 0x6b4346834506fa 0x6142dc81bb050a 0xbd4301827c85ff 0xd4c20a82ff0806) (w 0x3cc06781e706ee 0xe5a18bc3a70d6a 0xc6411e86790486 0x132424f840d060a))) (q (q (w 0x141406a845108a6 0x3d417d83a7062e 0x147a121c2d101ba 0xbec131824109aa) (w 0x9bc1ab426385a2 0x98c301862706be 0x10341828319047a 0x114422984e1093e)) (q (w 0x3cc168824301aa 0x111c332424381ba 0x13540c68263895a 0x1ec0f38503037e) (w 0xb4412180770a0a 0x90e07a80f305f6 0x1d14346431789f2 0x16e4384432f83ce))))) (q (q (q (q (w 0x1400382c90dba 0xb6c0c883e3028a 0x105c20a83a705d6 0x51619d86b301ea) (w 0x8de1f1823706e1 0x12640b382a10a75 0x115406b41678b4e 0x34438d813702ce)) (q (w 0xabc142865109e2 0x8dc17486710c06 0x7bc11387850cf2 0xc4411e832f028a) (w 0x37418b833b062a 0x10641ac414581e6 0x114423d84e103fa 0x1944068813701aa))) (q (q (w 0x1a34208841507d2 0xb6c17482eb0ce2 0xb3401f806305ba 0xfe0a2807701ba) (w 0x41411383c501a1 0x19e408d84170352 0x1acc12a83a706ee 0x13e4330830d05fa)) (q (w 0xcec27c411b8486 0x90c0ae811b02cf 0x45c17f827c8237 0xa140f384650fd6) (w 0xcec18641a9830a 0x1fac08b82550352 0x6ec14281e708ca 0x46c27881850e62)))) (q (q (q (w 0x1a3208dc03f028a 0x614142823705ea 0x1c0c06841a98c06 0xc3c20a8105044e) (w 0xaa4360823b006e 0xd4c04b800700a2 0x3d433082fd0352 0x3cc395803f028a)) (q (w 0xaf430186b1071a 0x59c12184f90236 0x7dc2d440378486 0x1cfc20a403f8572) (w 0xbcc1c240d183c2 0x51619a87548237 0xf92049c09305ad 0x12c42608379050e))) (q (q (w 0x25437b41678566 0x10541d786ce812b 0x12c15041a9882e 0x4ae095835483ef) (w 0x7f60f0873f0f59 0x89e00180070131 0x2ea11bc3d507c1 0x36a121c0c90aaa)) (q (w 0x1cec00c42558b02 0xa160c985aa84fb 0xd72159c2d106b9 0x50437d42d7894e) (w 0x16b418042f3820a 0xc060c9832a85ff 0x18d2186c2d10609 0x1284182430f81ca))))))) (q (q (q (q (q (q (w 0x175c0878768862f 0x4a607981288657 0xd7406d829d0609 0x1d341d28520853b) (w 0x1d617b8074865f 0xcc60b8833102dd 0x136a197c0f1065d 0x97436b4353840e)) (q (w 0x92212ec2a90556 0x16840754249835a 0x19c419d82c886c7 0xda60d6877286cb) (w 0x13121b7c0eb0cad 0x19ac22f4375820e 0xe660c981fe872f 0xed21d0c59f0cc9))) (q (q (w 0x3ac34c43a984d2 0x80c21d43af842a 0x63c348843703f6 0x854075845f088e) (w 0x7240228049031f 0x87410f83af040a 0x85407584490906 0x87e03c86908393)) (q (w 0xebe19d87af0131 0x921dcc7cb09f5 0xf0627884fb0fb2 0x13fa186c2410619) (w 0xd2404c43cd8afa 0xdf42ee43d7866a 0x3ac2bf43e38556 0xb0e161854887cb)))) (q (q (q (w 0x13c21d7c3af0829 0x166c06c43a38746 0x189402680410f96 0x18d42cf81fa87e7) (w 0x9fa204c50d0a7e 0xd3c20b440d86c2 0x1e341f1441183d6 0x15c2fe4419814e)) (q (w 0x5b420c827d0c3e 0x108600c801b022e 0x17a2211c11709e1 0x1c2c3c74443802a) (w 0x640f381c1037e 0x5fc34e825088a3 0x40e00c81e70206 0x1b5422ac0dd0d21))) (q (q (w 0x43c3b98105035a 0x114403b801903ce 0x70c29c41038206 0xe741e282e70f22) (w 0x104c06e8269076a 0x68c36a83190ae6 0x60c231867701a2 0x1e9c030807703ce)) (q (w 0x1fac115410f8032 0x640f38103021e 0x6b4128410388a2 0x1a7411587eb0ee6) (w 0x15ea087c01903ce 0x70e2fe827d04ae 0x1b540e187950841 0x5b412881ad0802))))) (q (q (q (q (w 0x6e408b877302d2 0x5a600c81e70036 0x110c1f1801d0831 0x1d2403086d501a2) (w 0x79c0b487a70fd6 0x1144081810f0032 0xab414482aa8207 0x104c1ca83e2821f)) (q (w 0x5a600c81e70d1a 0x158c11e865509f1 0x1dc18c82f107c6 0x11141f3858a8387) (w 0x95e224857f0982 0xb2c17585c70d12 0xaac08782af0476 0x9f41cf83ab072a))) (q (q (w 0x1b5406e81690386 0xc4092810502aa 0x6e400c81e702ee 0x79c22a82308387) (w 0x70e0e180770032 0x52e07f814b0425 0x79c24b8169079d 0x40408e81010032)) (q (w 0x8c20b4c01b0386 0x119c2fc86730296 0x6c278802503ce 0x1224344414b8372) (w 0x1e441d782270b46 0x1c01984fb0b8e 0x70e00d81e700a2 0x119c39a81ad0295)))) (q (q (q (w 0x13c401281e70386 0x52e00c81690372 0x15ea0b4c3a101a9 0xebc1a2876f003a) (w 0x1d220e1c5d50d1a 0x640f384650de6 0x79c0e142278296 0x89a0e1c0610032)) (q (w 0x52c00c81e70fd6 0x6419d87468297 0x9f61588230844f 0xe542e482af04ad) (w 0x80432e4257873e 0x37412b81770456 0x89c2e3818d04fa 0x6fc3c780650232))) (q (q (w 0x640f3814b0382 0x13dc278802509f6 0xda433b40658206 0xa2c0324103879e) (w 0x1b5401b824680cb 0x1f920a5c0650cee 0x61c1b1822b014e 0x1754346814b020a)) (q (w 0x79c3d381c100c2 0x1094280406180ca 0x77433b822c8297 0x186030814a844f) (w 0x1e9c0e081c309f5 0x18400c802503ce 0x1eb41f4818a80c3 0x6e40ca81a3080a)))))) (q (q (q (q (q (w 0xc242e4418b83ce 0x29e2fa80a70132 0x1440cac3bd0551 0x17d434580a7000e) (w 0x6c1bb87ad0802 0x79c0c581bf0062 0x6b43d686728063 0x79c0188465033e)) (q (w 0x4143df81b68063 0x14634181e708ca 0xc436a84d10461 0xfaa018c1e700a2) (w 0xdc42e58295072a 0x17e408281290c56 0x1a141c1825d002e 0x1460c382bd0b26))) (q (q (w 0x29e0b2852708d1 0xfac05380410329 0x14406e864d08c2 0xaf408384f102ee) (w 0x14601880190b82 0x14424584610c99 0xc400c85c1057a 0xc603284f100c2)) (q (w 0x14608e82590cf5 0xbf4030c5c10031 0xc406787e901e6 0x1a0a018c4f700ca) (w 0x1fa436a823109a2 0x161432e40a783ce 0xf541f7411d8d22 0x7740f18105057a)))) (q (q (q (w 0x79c00c85c1030a 0x61e3b881be8253 0x62e06081ad041e 0x61409482310b72) (w 0xa8c399406180c2 0x5442fd815b07de 0x1a742dc8061020a 0x4a41aa81850252)) (q (w 0xf4c3ae825e80c3 0x6b415e83ef0916 0xfbc0ad80cf020a 0x1a7403082bd01e6) (w 0x13dc09485b90462 0xc60328031030a 0x14200cc14b0031 0xdc07540618222))) (q (q (w 0x1960ef80e2806f 0x3aa067c42b0d71 0x10c40b340e38ca2 0x59e1a181d28253) (w 0xdea033c42d00cd 0xe4c1e44195886a 0x1bec019873307da 0x6040a0816f07aa)) (q (w 0x854075821c8067 0x6de216841a8303 0xcaa0dcc42b06a5 0xe9c13541c38306) (w 0x776079838083a7 0x8c40aa81030209 0x40e00c86d503ce 0x40c0f3812f0461))))) (q (q (q (q (w 0x82c08e41038032 0x37407981e709de 0x40e00c828b0206 0x4be17383c50739) (w 0x4ba0aac1030781 0x1e5c3858687003a 0x4be00c81e7022e 0x68c06883a90825)) (q (w 0x4bc0f38251034a 0x69600c87a702aa 0x6fc36a80dd0fb5 0x9440d6828b0f1e) (w 0x79c09781a50e6a 0x13ea097c1550032 0x1d043ba41a58206 0xc414c81bf0c12))) (q (q (w 0x4bc001801903ce 0x16413f807709f2 0xc414c87cb06c2 0xa2c0d2802509e2) (w 0x4940d6815880b3 0xc39a85f902da 0x89c23183a2824b 0x37436a8231024a)) (q (w 0xa2c00c81e700b2 0x13ea02cc12f0206 0xa414b835f07e6 0xeec1e1862507ae) (w 0x34406e8573073a 0x31423186d50506 0x70403b81550d3a 0x640f380310532)))) (q (q (q (w 0x1c00181030516 0xe8a062c059025e 0xa2c02c80c5022e 0x10a401240598206) (w 0x110438e402589f6 0x59c27e84f90482 0xabc00782c701f2 0x5bc1f7839f020e)) (q (w 0x5440ad86ed0082 0xa6407f83670bf6 0x1a7411885b90062 0x79c01284f1030a) (w 0x61a007c0590032 0x16e410980c1035a 0x9427881850462 0x3c02c801903ce))) (q (q (w 0x83c0e18104818b 0xc414c876f018a 0x16401284f10b72 0x316007801903ce) (w 0x3142eb818b0209 0x61411885b9001e 0x79c02c802509e2 0x3040cb400f8032)) (q (w 0xafc0d4402580b2 0x1e4404c8365091a 0x14c0038025037e 0xa640c281bb0d3a) (w 0x3c2e380590062 0x9600c81e70ede 0x14e02c80a70031 0x37401880770e3d)))))))) (q (q (q (q (q (q (q (w 0x6142788019006e 0x26602c800f00a6 0x1c6c04c83750381 0xa640bb818509e2) (w 0x6401b81e70062 0xc602c800f00a6 0x54402c80250df5 0x26600c803108ca)) (q (w 0x2640f385f301cd 0x11940cf80f30426 0x3c02980310032 0x67c10987bf00b2) (w 0x3c02980f300b2 0x29e00c803108ca 0x16439d837d07e1 0x64018800f00a6))) (q (q (w 0x1a341be87028183 0x41401281ad02e2 0x16406083b10da2 0xc4232800f00a6) (w 0x29c0df81bd0036 0x19ca007c01903ce 0x74c00780ff0132 0x79c02c8031014e)) (q (w 0x15c427d400f8032 0xd6425380d68033 0x9607781528037 0x94a018c1cb019d) (w 0x6342d9405383da 0x1661c4838d07f2 0x1b9204cc3490d6d 0x792053c2ef0aaa)))) (q (q (q (w 0x7ac3d740c18326 0xd6424e8304818b 0x69c05940e785a2 0x3c27940f98172) (w 0x40e07284ec81ff 0x4961f082910c85 0x1aca097c2bd07b5 0x4d413641558696)) (q (w 0x5660f587aa826b 0x13d4072832f09d9 0x56e13d86fc81cb 0x3b20b3c00f09e9) (w 0x10c269416d801e 0xedc1348592830f 0x17bc280418b8766 0x67e00780e8832f))) (q (q (w 0x11f423c86e70701 0x6a630384ea834b 0x13c08a864f0209 0x81c1108408835b) (w 0x4ac0d641c38986 0x4ae027811502e6 0x19dc00787cd0195 0x2f40de81a10346)) (q (w 0x32e09581e1022a 0x70c20481690605 0x5dc0b380cb040e 0x70403b816d02e6) (w 0x4ac0f081bd031a 0x4540ac804f022a 0x105417c823a8197 0x43c1a480b704ca))))) (q (q (q (q (w 0x32c0f5808d00a2 0x7c0888119002e 0x6a2008c1590022 0x71400bc00f01d6) (w 0x43e1878510803f 0x8e2088c6350a19 0x4a42478691030e 0x117c18d83210586)) (q (w 0xabc196412b8892 0x1dbc00780eb0ae2 0x3c07582170256 0x13c427c81670016) (w 0x15da005c0110196 0x444005812b8866 0x4427c8167002e 0x32c27883e5088a))) (q (q (w 0x32c0b3801f001e 0x5e1d381488017 0x7e2a483510a21 0x3ee001863101f5) (w 0xf3200fc2c3003d 0x412088c39f0c0e 0x4643e0814101a2 0x1b9c0888149075a)) (q (w 0x59c0a4800f01d6 0x13e2068c2af002e 0x5e42be401f803e 0x4407684f1003e) (w 0x3ac15780d10196 0x59c0a4839f001e 0x1a8200fc01701f6 0x3b406584f102f2)))) (q (q (q (w 0x3ac07d81670022 0x1ec17f40d1801e 0xb0c288810f05a2 0x13e40b3801101a2) (w 0x3da00bc01701f6 0x1be4062c2f5018a 0x8ec30c868506fe 0xeac00f80170db2)) (q (w 0x5e007824f0292 0x17540f5808d037d 0x7e00281eb0f5e 0x199a068c0050e41) (w 0x4543e080d1078e 0x1ec40dc404f809e 0xfbc33e83cb068a 0x4ac0bb812f0376))) (q (q (w 0xf94222820709ce 0x3c075845f090e 0x7c0b384f9002e 0x37a027c04f09e2) (w 0x3c02780dd034a 0xcec04a401f803e 0x542f6401f803e 0x7a402884b2809f)) (q (w 0x7c0658005002e 0x1840e04051809e 0x32c00b804f00a2 0x1b6419a4017803e) (w 0x5e00b8095049a 0x5c15b83350129 0x6419284fa80a3 0xabc028801102da)))))) (q (q (q (q (q (w 0x7c00780eb002e 0x7c07d800a802f 0xd0c04a400b802e 0x7c005816d0022) (w 0x4600780e08017 0x5e1c182b50701 0xd5a00cc2d10601 0x27c182401f8b3a)) (q (w 0x12a4226849f017e 0xb442de8359095a 0x186100869280a3 0x27e1b981ed096d) (w 0xa7205fc11b0705 0x16ca065c2d30102 0xa3c0d540df833a 0x3ee214850c81ef))) (q (q (w 0x43e288807d0a59 0x11f2088c1f709ed 0x14b208cc36b0322 0x46e075800f084e) (w 0x3ac00784290a51 0x3c213810e8257 0x7141e7410f81d6 0x147c1318358825f)) (q (w 0x5541a683a506be 0xd7c1ac414185a2 0x11d4168834d0956 0x64c0a0810d036a) (w 0x14203ec4f900fa 0x39c10585bd0142 0x9041af81190a2a 0x1f4292852b069a)))) (q (q (q (w 0x146075800f09f2 0xe9c35a86b10699 0x164c331861880fb 0x14603e8051057a) (w 0x164c2cc82c90701 0x14603e80510676 0xe041c2803f01ed 0x4bc00c407d8676)) (q (w 0x11c200cc11b01d6 0xe04375835f038a 0x115a050c11b01d6 0x4040f9872d0806) (w 0x28418c83450032 0x14403e84f9021e 0x66276815d01d6 0x52c00c80370515))) (q (q (w 0xd3c12485e68033 0x52c0fa83630cd2 0x91c075801901ea 0x14602580da8033) (w 0x194403ec7bf0661 0x286118822f046a 0x6140a5800f023d 0x36e075801909e2)) (q (w 0x11cc0d981c503a5 0x3ec03c80d908a6 0x36c1d381250132 0x5bc083814b01ba) (w 0x13c40c281710082 0x26609580eb0032 0x8bc11a807d01c5 0x52c00780990462))))) (q (q (q (q (w 0x6427880eb030a 0x1f401b80a080fb 0x64278800f030a 0x1f6145814b01d6) (w 0x8c411781510ca1 0x3ac0c2807d0296 0x91a00cc01909e2 0x52c1458019006e)) (q (w 0x6402586988033 0x12e00c85d8806f 0xff41fa407d8082 0xd7204cc01905a2) (w 0x8fc14f40a184e6 0x64c0b0839681b3 0x101a06dc0190732 0x6420e40e38032))) (q (q (w 0x3ae00c837881cf 0x86a07bc019083d 0x6432f40fb8032 0x43e00c84488203) (w 0x139208cc01908bd 0x642bf411b8032 0x49600c81fe823f 0x1a8a095c0190d21)) (q (w 0x640e7412f8032 0x52600c83f48283 0x19720a5c0190ad9 0x6437141518032) (w 0x56600c84de82ab 0x17120b4c0190c79 0x64275416d8032 0x61e00c839882f3)))) (q (q (q (w 0xb7a0cec019043d 0x6412a41a18032 0x69600c840c8347 0x12ba08ec0190239) (w 0x6434c41a98032 0x6ae16a84f48033 0x6d20d6c55b05b5 0xa9a0dcc193010e)) (q (w 0x64c08040f581ea 0x3cc19981dc8377 0xdb415c8756837b 0x3ce07981bd074a) (w 0x5220dec0db0345 0x2c20a4c2cf05c6 0x89401140218042 0x41403787590192))) (q (q (w 0x3ea016c02d027e 0xc5c08f40fb8396 0x4760e2811c837f 0x7060e583230329) (w 0x1f200fc01f01d5 0x3c03b84f50206 0x35203ec2ad0122 0x9ec00441c385ae)) (q (w 0x40e08184f4839f 0xc1c04a81cf00f9 0xe040cf407d80c6 0x4ac37f82d901ba) (w 0x1f603b806300fa 0x12e02580410559 0x13e411e82cd037d 0x1f603e830b00ee))))))) (q (q (q (q (q (q (w 0x3aa04ac06305b9 0x3ae25884fb06c2 0xab4157826f003d 0xd8400a801d009e) (w 0xb3404b805d09f6 0x32200ec06300fa 0xabc075401f81de 0x57406a85c9089e)) (q (w 0x13c40ad8008809f 0xa400f404f809e 0x2413d82ad005e 0x23c02780e904a6) (w 0xbb40318077003a 0xc1c18585bb05d2 0x374095401d812a 0xab415c86dd0702))) (q (q (w 0xc1c03b86af0556 0x7e00e80950616 0xe0406e827b0095 0xb6a014c5a905d2) (w 0x1dc014837f05d2 0x74031801f0616 0xb200ec095060e 0xd409f859100e6)) (q (w 0xc00786890e02 0x134079801d01de 0xc2419b857a803f 0x7e026801f0053) (w 0x13cc08681930369 0xb608d847309fa 0x7c2788077001e 0x26c00e8689012e)))) (q (q (q (w 0x9e200fc00f0006 0x12e01e80ef0486 0x1594025802f0051 0xc2405280ad0156) (w 0xc04b809b003e 0x1c6c0d1401f801e 0x9f41cd802c8053 0x7b437a846309e2)) (q (w 0xd0c077800f0462 0xa601484f08097 0x1dc2b980ad0095 0x3c00180970136) (w 0x4b4118404b803e 0x13a031c0bb009f 0xc04b80a901de 0x25c05486c7001e))) (q (q (w 0x164203ec00f0006 0x3bc03e80bb0076 0x12c0078003012e 0xb6355802c8077) (w 0x33203ec0ef0b41 0x8ea01cc03d0072 0x58c09b8039005a 0x1dc007811908d6)) (q (w 0x13c402a871b01de 0x5dc03e81050306 0x7c077809b0452 0x1c403780a30096) (w 0x3c00180970076 0x1c6c03b81a2805b 0x3bc039803989e2 0x3c0018097003e))))) (q (q (q (q (w 0x18a016c02d0d8a 0x84436280c30b22 0x5fc34b403b81de 0x7c01d803902e2) (w 0x12c016802f006a 0x7e0078003012e 0xb607781f10b2d 0x25c077809f003d)) (q (w 0x155c001c00f0006 0xbe06c82a0803f 0x76344801d07bd 0x15e201ac63f01a9) (w 0x9c41ae403980ee 0xee1688327063a 0x1d2201ec11d0351 0x16bc06a404b8f4a))) (q (q (w 0xcf407440558362 0x92c09880b480c7 0x1be035833d01e2 0x8a204ac08b0c21) (w 0xba02fc16f00be 0xbe157811f0936 0x3c438b8553002d 0xe0038002802f)) (q (w 0x382003c2bd007d 0x68201fc0e901ca 0xe4204bc119090e 0x7f204dc1b70d2a) (w 0x54068409f822e 0x5dc1228166802b 0x40c08a801502e6 0x56068808d001e)))) (q (q (q (w 0x1c2a046c35f02d9 0x163c07d40a381be 0x4840be40a58bfe 0x10bc2c48203040a) (w 0x18408040a981f6 0x62a030c19302b2 0x29c36b81890b46 0x1a9c05f83390676)) (q (w 0x1ed2053c2bd0b26 0x5bc0b981370082 0x60c11881270402 0x19c27e40ab8d8a) (w 0x1d5c01582af05ca 0x7bc0d385010526 0x60c0c2810509fe 0x2ac117822d02ee))) (q (q (w 0x54c00784f300f2 0x17420584ed01ba 0x1c6c03c81a28057 0x13c4205805d01e6) (w 0x3c27984ed0056 0xe00180088057 0x92c0d6801f0625 0xcbc1d2825b04ce)) (q (w 0xcf41c0838501e6 0x13bc060850080bb 0xb0439582c5000e 0x17419e8381070a) (w 0x37400784f30056 0x16440198028800f 0x1844152800900ee 0x29c160861d012a)))))) (q (q (q (q (q (w 0xe140c882f705d2 0x3741c080070e9a 0x1e015833d00b6 0x6ca014c4370345) (w 0xce086809b00ee 0x4e408480290875 0x11ac0b181650276 0x22c00140298232)) (q (w 0xac00380528007 0x1644010810480a7 0xc0154021811e 0x13a001c00704a6) (w 0x98418a404f83e2 0x13c011405b8682 0xc01580dd00b6 0x7d418c828c8047))) (q (q (w 0x8c05880b3038a 0x8e01580dd0006 0x8440ab80bd018d 0x94c06e80530042) (w 0x8bc0158023000e 0x14c01180210422 0x1c01580dd04a6 0x8bc01686c48043)) (q (w 0x1c129802b01ba 0x4d2011c053099a 0x7c05c83150026 0x3741a181f50d6e) (w 0x94c015802100d6 0x23c0014013800e 0x1f408240038056 0xffc104819a803f)))) (q (q (q (w 0x94c029801e805b 0x36a00fc02b000e 0x71c016404f81a6 0x59408d80290216) (w 0x13c08c846b02c6 0x13cc118850102ee 0x840348013001e 0xac00f807309e2)) (q (w 0xee4088401f81ba 0x11dc25e80330b0e 0x47c08c811b0936 0x8f427f850105f6) (w 0x4c00784f3062a 0x8c05781c50006 0x7c4082802509e2 0x14c0158021003e))) (q (q (w 0x3a4001c00704a6 0x3741c280e8800f 0xc08140138006 0x4c0018062803f) (w 0x76a009c0030206 0x40c07480e1067a 0x4c133800301ba 0x5cc39481748043)) (q (w 0xe9416d81328047 0x2cc00280710702 0x37400f833d011e 0x1d41c040258042) (w 0xcf407c80b3004a 0x1406e801f011e 0x1600180e90042 0xe9200fc3190039))))) (q (q (q (q (w 0x8630a83810d52 0x22c125806f0e95 0x1619e800501ba 0x374012c2c10589) (w 0x6ea014c58d067a 0x1dc015c1590432 0x40c070832f0052 0xa600184f50006)) (q (w 0x13cc04882db0621 0x1419786810052 0xc08180e1067a 0x382002c00301d2) (w 0xc014c103002e 0xe0098007000a 0x5a2002c0210ead 0x33a003c12b094a))) (q (q (w 0x123c0a0843f03aa 0x7e422782810906 0x4e03d81c301aa 0x120c01a81470301) (w 0x354009844f040a 0x4e03d853301da 0xd1a010c2070079 0x21c095402d8226)) (q (w 0xc6404683868067 0x47c25080dd096a 0x28c011870a806b 0xa6c1ad4023822e) (w 0x104011403d8296 0x111409580d700ee 0x64c054404f823e 0x35c1b0803c80a7)))) (q (w 0x13ca01ec11f088a 0x10401183d900a6 0x140427a84f100ee 0x46401b848308ee) (w 0xfc087812b0032 0x47 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(1,1761313),(2,1013428127349866653),(3,118761684959264),(5,136903090692231),(7,1581239),(8,12282200097),(9,4543735166135783073067158997631001),(10,12282355847),(11,123708950945945),(12,262158),(13,50583038066702),(14,127008090284239),(15,127008023109721),(16,12281454624),(17,1117025214242750543),(18,72543851184603352083792032),(20,123708951232545),(21,35737819160598),(22,9150666051479267631279),(23,7711130882162963922958),(24,1441218405574565920),(25,5838921760),(26,1013424271206694945),(27,5301985312),(28,1040449725315268631),(29,104576547909599462217105414),(30,190222021812256),(31,16174809121),(37,101167352037523),(39,127005875363872),(40,157235464757270),(42,252231819058216982),(43,136903627759817),(44,13651613032277540520018),(47,777484682131209767372270600242),(48,106113609949206),(50,100617461899411),(73,972895731307700371),(75,1116992767508578336),(76,8120975447),(78,1080990368299081867),(79,9187564043223428407471),(80,190221015179275),(82,544971293066715168),(98,616562149795892952656491323548),(101,12766687287315572318227),(103,175926222979104),(112,12886179873),(113,1693419988130267224),(115,208914994790460),(116,15033958433),(122,1013416029835419671),(123,208914994659388),(126,222104838832168),(127,1581110),(128,30790016974870),(129,12886147105),(135,413),(140,432),(141,420),(143,428),(146,409642),(148,15200626076826045120544),(149,262166),(151,56630755123279),(154,15637487750),(158,2250709966216132378630),(161,11476754478),(162,9187446934790850674869),(164,53882311598165),(167,98967926169768),(168,491570),(170,491562),(172,491575),(179,1499200),(181,71335109796399563205386415),(182,753751),(188,35737886392352),(195,450602),(199,19647073908766208124076038),(202,36574175444400737622622240),(203,203426294849586),(206,3691249689),(210,6510272544),(212,35738154893344),(213,136352328237113),(215,11437526291494759424041),(220,170430141227046),(222,3691372566),(223,47834259308566),(224,36574175444400187866800160),(228,355820108381552672),(230,2029376059480614297610),(262,1441218405574549536),(273,132503030833198),(281,1824024375511933004),(283,1121528813869990061),(290,4362469408),(306,136903225057464),(322,47832514355232),(339,10200997911),(345,23220379722),(349,1121528814205788361),(352,123709555318944),(377,1085466477988216974),(390,1540287703248658454),(410,136903762043084),(420,136903761952921),(426,101167352111273),(439,3408064),(488,4132561606655254822952),(520,1121523865665069209),(529,127005875298350),(535,544971292731113504),(539,213858702778378),(540,8486466158039661658246),(541,213308745809960),(542,224851335921670),(546,3514655),(547,3547451),(549,1121520016233693344),(551,3383583),(556,3547423),(567,6510280736),(569,3449143),(574,1121520016233332893),(579,3547457),(585,3431445719713805582342),(592,3514711),(597,3514715),(607,118761685573767),(612,3416435),(613,3449203),(619,26297235985448724523532298),(691,13872496542763753201752),(700,1040449725315334286),(732,1085473625686343855),(745,9150670557827942449320),(752,3039543),(757,113811198722191),(766,576949579437753854169768378502),(769,1085491220020134095),(777,134704738697416),(780,136904298930380),(783,9187559539076260069576),(805,23220461642),(809,396364598112100366),(826,157236001693728),(857,136905372664009),(868,1121530462130856089),(887,136904768422068),(892,1013428677374443677),(899,1049465169229701254),(904,170428060852262),(906,1918673076490464280582),(936,128104850071694),(941,4362461216),(945,111612242813070),(960,968375087236792473),(972,8120926268),(976,7626485627525553365355790273511464),(977,170428060852246),(987,4132561616001103700008),(990,96768164479022),(993,157242377297952),(999,1040432130646196270),(1001,13825851407)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2387273,get4 s2387273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2387273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xe2029c2070149 0x124c15940398082 0x15e427c816d0102 0x1dc0208043008e) (w 0x47c09580190956 0x13c3ad84f0808f 0x13c202dc0230a62 0x8c023c04f008e)) (q (w 0x7c27c405b80b6 0x14f40188524803f 0xe400c40318a62 0x13e202ec12b0073) (w 0x121c018805d0f86 0x16c08f8119088a 0x1ec28340238046 0x8e01f80228063))) (q (q (w 0x80c013817b0399 0x72400c812b040a 0x15440c98151024a 0x8c27f405b8a5e) (w 0x47c255803c80bb 0x18e0bd818e807b 0x13e00c804f0fa5 0x8c02780530a59)) (q (w 0x10bc102806280cf 0x11402484f3012e 0x13c02d80670032 0x14c29240458046) (w 0x11602780450a7a 0x11e0228299008d 0x13ec0e0801f0329 0x17428081ab09e6)))) (q (q (q (w 0x15200fc047008a 0x13cc19e8193054e 0xa14279401d803a 0x1140d5801d09f2) (w 0x6fa00ec01f008e 0x1640a4807709ae 0xc27c802d0712 0x12ec1c58098803f)) (q (w 0x13c40288085087a 0x140406580a1003e 0x46422c838f09ee 0xa041b784c90942) (w 0xb4408f84ab06ba 0x8c00184f902da 0x21c015401f803a 0x7c279800309f2))) (q (q (w 0x3a400e401f803a 0x4400b81028047 0x4600e8023003e 0x6ac3d185e1032d) (w 0x13cc0c9800309f2 0x13e400884f3010e 0x4627a801d0006 0x5e08b804b0011)) (q (w 0x3dc07381d70f6d 0x81c0678245041a 0x1e0427c401d87fa 0x136400e8500803f) (w 0x761ec810f0906 0x38c0c68233003d 0x15341ee80fd03f6 0x7a011c14d040e))))) (q (q (q (q (w 0x7ec170818d0f42 0x13cc01183d10ace 0x48c08c8447099e 0x6a40e881cb038a) (w 0x39c0a68799050e 0xff4103810f09b2 0x76427682450a02 0x7428082070352)) (q (w 0x1a00ec4f50022 0x1e1b0846f0632 0x32c18680850075 0x12ac2508445025e) (w 0x3a400e401f823e 0xb84069802e8047 0xc34065812f006a 0x153c29e824102da))) (q (q (w 0x12ac250844509f2 0x13f2015c003023e 0xc27c801f0022 0x4400e80230056) (w 0x8c00e802909ee 0x1c0d284f88023 0xcfc359401d89f6 0x8e0f48354803f)) (q (w 0xae19e819d09d9 0xb0400282e906e1 0x1dc07a83110702 0x47c222802b01aa) (w 0xae01984f8800b 0xb600784f3000a 0xc641a1846f0a19 0x7d4003850c805f)))) (q (q (q (w 0xb341fb83fb082a 0x46c265802f0622 0xbe0c9807900ee 0x14e2019c03d09f5) (w 0x21c27c8033000e 0x1e07f802d0256 0x13e200cc0410031 0x4ac00380870072)) (q (w 0x374030400781fe 0x13cc00184f9010e 0x1e0078007005b 0x3c27980870379) (w 0x17a019c00309f2 0x41c01984f1030a 0x11cc22381c50372 0x37408d81190202))) (q (q (w 0x64c00184f9010e 0x4f2001c00f09e6 0x5640c3807f004e 0x111406b84f3001a) (w 0x3c0ae812b023e 0x9e0d7843a801b 0x154409482750c95 0xcc0d787148067)) (q (w 0x1c442488199005e 0x13e40b0815f0002 0x61c03f80830086 0x4ac06b867502b2) (w 0x43c2788193006e 0x11cc08f84ab088a 0x3fc27d800d0236 0x174a000c00f005a)))))) (q (q (q (q (q (w 0x1d442dc84bf081e 0x5541f682010e0e 0x5c40b98137077e 0x21c06b84f90082) (w 0x3c08f812b088a 0x3fc0008007030a 0x6640138500800f 0x35c21b81610e22)) (q (w 0x1114239813b0272 0x47c08d818702b2 0x21c27c802f0326 0x13cc095800709e2) (w 0x140008003001e 0xb400784f30056 0x1342784001801e 0x162f584f08007))) (q (q (w 0x13c2003c5fd09e1 0x274278400d82d6 0x9e3b184f0801f 0x13c2015c2f309e1) (w 0x54278402d813e 0x8e01184f0802b 0x4200bc01709e1 0x427a40118002)) (q (w 0xce00080e8805f 0x562014c0010051 0xfba01ac02f040e 0xf4c15b8277001a) (w 0x961328024801b 0x13ca01bc001007d 0x78400b4039806a 0x1f3c3de8143029e)))) (q (q (q (w 0x7201dc4230046 0x24c30f401d8066 0x4aa019c33b00ae 0x105c0e281790062) (w 0x18640bb80070822 0x10e413b8027078e 0x4004803309f2 0x4400e800f002a)) (q (w 0x7401480190072 0x120c22780d6801f 0xc00b81c5019e 0x59c008803b0082) (w 0x3e0078039002a 0x3c00ac0290039 0x5e00f8144801f 0x7c19a80930475))) (q (q (w 0x104c30984168033 0xf1c1de80070576 0xac0f080170872 0x12003c00d0016) (w 0x1601c800f0032 0x100c09a806d016d 0x1b2403280890dde 0x6a00bc1eb0692)) (q (w 0x1427c82d106c2 0x8c0038041001a 0x6600780390022 0x194c194831f0025) (w 0x5c27c850d05a2 0x400c8009000a 0xc020800d0016 0xe40088023000e))))) (q (q (w 0x31411d4003801e 0x112c35986030df2 0x3400182bd0c32 0xe400780010022) (w 0x41411182368007 0x3c008802d0046 0x1d6c00a80390006 0x13d2001c015005e)) (q (w 0x1601c80010042 0x11f41a781eb0049 0x407480e10206 0x13cc00880dd0006) (w 0x1401b8035000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h8 h31 h55 h59 h61 h72 h79 h95 h117 h123 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3897 u8 8) u72 72) u79 79)
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have u29 := (R (R (R Z3902 u8 8) u72 72) u93 93)
  have u45 := (R (R (R Z3908 u8 8) u72 72) u109 109)
  have u57 := (R (R (R Z3915 u8 8) u72 72) u121 121)
  have u62 := (R (R (R Z3917 u8 8) u72 72) u126 126)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2387273 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1500,Z3007,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u15 Z525 15),(R u34 Z1910 34),Z3613,(R u15 Z525 15)⟩,⟨(R u82 Z907 82),(R (R Z2193 u47 47) u59 59),(R (R Z3916 u8 8) u72 72),(R u82 Z907 82)⟩,⟨Z1212,(R (R Z2484 u111 111) u128 128),Z1212,Z1212⟩⟩,⟨⟨Z175,Z1643,(R u62 (R Z3201 u61 61) 62),Z175⟩,⟨Z572,(R (R Z1983 u47 47) u55 55),Z3722,Z572⟩,⟨(R u18 Z971 18),Z2228,Z3957,(R u18 Z971 18)⟩,⟨(R u82 Z1322 82),Z2652,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z300,Z1763,Z3333,Z300⟩,⟨(R Z695 u13 13),Z2054,Z3826,(R Z695 u13 13)⟩,⟨(R u117 Z1053 117),Z2258,Z4118,(R u117 Z1053 117)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u117 Z2736 117),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1829 98),Z3495,(R u65 Z446 65)⟩,⟨(R u15 Z780 15),(R u34 Z2128 34),Z3881,(R u15 Z780 15)⟩,⟨Z1141,(R u62 (R u45 Z2332 45) 62),Z1141,Z1141⟩,⟨Z1424,(R Z2880 u55 55),Z1424,Z1424⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u62 (R u29 Z1507 29) 62),(R Z3093 u59 59),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z541,(R u98 Z1932 98),Z3620,Z541⟩,⟨Z922,Z2205,Z3928,Z922⟩,⟨Z1226,Z2488,Z1226,Z1226⟩⟩,⟨⟨(R u65 Z221 65),(R Z1653 u95 95),(R u63 (R u62 Z3267 62) 63),(R u65 Z221 65)⟩,⟨Z599,(R (R Z2008 u111 111) u119 119),Z3737,Z599⟩,⟨(R u82 Z1000 82),Z2232,Z4041,(R u82 Z1000 82)⟩,⟨(R u82 Z1329 82),Z2679,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u15 Z318 15),Z1781,Z3341,(R u15 Z318 15)⟩,⟨Z719,(R Z2062 u72 72),Z3835,Z719⟩,⟨(R u18 Z1081 18),Z2265,Z4137,(R u18 Z1081 18)⟩,⟨Z1399,(R (R u117 Z2749 117) u119 119),Z1399,Z1399⟩⟩,⟨⟨Z459,(R u98 Z1839 98),Z3542,Z459⟩,⟨(R u15 Z787 15),(R u98 Z2148 98),Z3885,(R u15 Z787 15)⟩,⟨Z1156,(R u62 Z2348 62),Z1156,Z1156⟩,⟨Z1429,Z2904,Z1429,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1540,(R (R Z3118 u123 123) u128 128),(R u65 Z117 65)⟩,⟨Z548,(R u98 Z1943 98),Z3665,Z548⟩,⟨Z951,(R (R Z2219 u111 111) u123 123),Z3936,Z951⟩,⟨(R u29 Z1247 29),(R (R Z2619 u55 55) u59 59),(R u29 Z1247 29),(R u29 Z1247 29)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1657 u95 95) u128 128),(R u63 Z3272 63),(R u65 Z232 65)⟩,⟨Z612,Z2019,Z3758,Z612⟩,⟨(R u82 Z1010 82),Z2243,Z4067,(R u82 Z1010 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2691,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z1792,Z3462,(R (R Z347 u72 72) u79 79)⟩,⟨Z723,(R u57 (R u45 Z2076 45) 57),Z3860,Z723⟩,⟨(R u82 Z1107 82),Z2269,Z4163,(R u82 Z1107 82)⟩,⟨Z1407,(R (R Z2776 u50 50) u53 53),Z1407,Z1407⟩⟩,⟨⟨Z498,(R u45 Z1854 45),Z3574,Z498⟩,⟨Z816,(R u98 Z2157 98),(R (R Z3900 u8 8) u72 72),Z816⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2380 u109 109) u126 126),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1437,(R (R Z2910 u119 119) u128 128),Z1437,Z1437⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1618,(R u62 Z3193 62),(R u65 Z127 65)⟩,⟨(R Z560 u79 79),Z1958,Z3684,(R Z560 u79 79)⟩,⟨Z963,Z2223,Z3949,Z963⟩,⟨(R u18 Z1299 18),(R (R Z2642 u119 119) u123 123),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z244,(R u98 Z1739 98),Z3318,Z244⟩,⟨Z616,Z2042,Z3764,Z616⟩,⟨(R u29 Z1025 29),Z2254,Z4105,(R u29 Z1025 29)⟩,⟨Z1381,(R Z2699 u114 114),Z1381,Z1381⟩⟩,⟨⟨(R u1 Z408 1),(R u34 Z1810 34),Z3467,(R u1 Z408 1)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R (R Z2112 u97 97) u109 109),Z3873,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u82 Z1115 82),(R (R (R u45 (R Z2299 u13 13) 45) u47 47) u61 61),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1413,Z2859,Z1413,Z1413⟩⟩,⟨⟨(R u15 Z518 15),Z1882,Z3589,(R u15 Z518 15)⟩,⟨(R (R Z825 u72 72) u79 79),(R u98 Z2163 98),(R (R Z3907 u8 8) u72 72),(R (R Z825 u72 72) u79 79)⟩,⟨Z1191,(R Z2459 u47 47),Z1191,Z1191⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u29 Z1501 29),(R (R (R Z3016 u114 114) u121 121) u126 126),(R u65 Z24 65)⟩,⟨(R u15 Z529 15),(R u34 Z1916 34),Z3614,(R u15 Z529 15)⟩,⟨(R u82 Z910 82),(R (R Z2195 u47 47) u59 59),Z3918,(R u82 Z910 82)⟩,⟨Z1213,(R (R Z2485 u111 111) u128 128),Z1213,Z1213⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1644,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R (R Z190 u66 66) u72 72)⟩,⟨Z594,Z1988,Z3724,Z594⟩,⟨(R u18 Z981 18),Z2229,Z3959,(R u18 Z981 18)⟩,⟨(R u82 Z1323 82),Z2664,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u15 Z314 15),Z1764,Z3335,(R u15 Z314 15)⟩,⟨Z703,(R Z2059 u72 72),Z3829,Z703⟩,⟨(R u117 Z1065 117),Z2259,Z4120,(R u117 Z1065 117)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u125 (R u117 Z2743 117) 125),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1836 98),Z3496,(R u65 Z447 65)⟩,⟨(R u15 Z781 15),(R u34 Z2134 34),Z3882,(R u15 Z781 15)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u45 Z2333 45),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1425,(R Z2881 u55 55),Z1425,Z1425⟩⟩⟩,⟨⟨⟨Z88,(R u62 (R u29 Z1510 29) 62),(R Z3094 u59 59),Z88⟩,⟨Z542,(R u98 Z1936 98),Z3632,Z542⟩,⟨Z934,Z2211,Z3929,Z934⟩,⟨(R Z1231 u72 72),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R Z1231 u72 72),(R Z1231 u72 72)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1654 u95 95) u128 128),(R u63 (R u62 Z3268 62) 63),(R u65 Z225 65)⟩,⟨Z600,(R (R Z2009 u111 111) u119 119),Z3739,Z600⟩,⟨(R u82 Z1007 82),Z2233,Z4044,(R u82 Z1007 82)⟩,⟨(R u82 Z1331 82),Z2681,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u15 Z320 15),Z1789,Z3456,(R u15 Z320 15)⟩,⟨Z720,(R Z2063 u72 72),Z3837,Z720⟩,⟨(R u18 Z1087 18),Z2266,Z4139,(R u18 Z1087 18)⟩,⟨Z1401,Z2753,Z1401,Z1401⟩⟩,⟨⟨Z486,(R u98 Z1840 98),Z3543,Z486⟩,⟨Z789,(R u98 Z2151 98),Z3886,Z789⟩,⟨Z1158,Z2368,Z1158,Z1158⟩,⟨Z1430,(R (R Z2906 u119 119) u128 128),Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1551 u93 93) u126 126),(R (R Z3119 u123 123) u128 128),(R u65 Z118 65)⟩,⟨Z554,(R u98 Z1944 98),Z3670,Z554⟩,⟨Z952,(R Z2220 u123 123),Z3938,Z952⟩,⟨(R u57 (R u29 Z1248 29) 57),Z2624,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩⟩,⟨⟨(R u65 Z233 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3273 63),(R u65 Z233 65)⟩,⟨Z613,Z2025,Z3759,Z613⟩,⟨(R u82 Z1011 82),Z2250,Z4070,(R u82 Z1011 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z2695 u114 114),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R Z1794 u97 97),Z3463,(R (R Z348 u72 72) u79 79)⟩,⟨(R u15 Z729 15),(R u45 Z2077 45),Z3861,(R u15 Z729 15)⟩,⟨(R u82 Z1109 82),Z2271,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1410,(R u117 Z2782 117),Z1410,Z1410⟩⟩,⟨⟨(R Z509 u66 66),(R u45 Z1867 45),Z3575,(R Z509 u66 66)⟩,⟨Z819,(R u98 Z2158 98),(R (R Z3901 u8 8) u72 72),Z819⟩,⟨(R (R Z1180 u95 95) u119 119),Z2435,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1438,(R u57 Z2922 57),Z1438,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1629 u31 31),(R u62 (R Z3198 u61 61) 62),(R u65 Z128 65)⟩,⟨(R Z564 u79 79),Z1962,Z3686,(R Z564 u79 79)⟩,⟨(R Z964 u81 81),Z2224,Z3950,(R Z964 u81 81)⟩,⟨Z1311,(R (R Z2645 u119 119) u123 123),Z1311,Z1311⟩⟩,⟨⟨Z281,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3321,Z281⟩,⟨Z617,Z2043,Z3774,Z617⟩,⟨(R u29 Z1037 29),Z2255,Z4108,(R u29 Z1037 29)⟩,⟨(R Z1388 u95 95),(R u125 (R u117 Z2731 117) 125),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1826 98),Z3488,(R u65 Z434 65)⟩,⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3874,(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47)⟩,⟨(R u82 Z1120 82),(R (R (R u45 (R Z2300 u13 13) 45) u47 47) u61 61),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1414,Z2871,Z1414,Z1414⟩⟩,⟨⟨(R u15 Z519 15),(R u117 Z1894 117),Z3591,(R u15 Z519 15)⟩,⟨(R (R Z828 u72 72) u79 79),Z2170,(R (R Z3909 u8 8) u72 72),(R (R Z828 u72 72) u79 79)⟩,⟨Z1200,(R Z2460 u47 47),Z1200,Z1200⟩,⟨(R (R (R u29 (R Z1470 u13 13) 29) u31 31) u61 61),Z2965,(R (R (R u29 (R Z1470 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1470 u13 13) 29) u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u29 Z1502 29),Z3071,(R u65 Z25 65)⟩,⟨(R u15 Z530 15),(R u34 Z1918 34),Z3618,(R u15 Z530 15)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2196 u47 47) u59 59),Z3923,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1217,(R (R Z2486 u111 111) u128 128),Z1217,Z1217⟩⟩,⟨⟨(R u1 Z195 1),Z1646,(R u63 (R u62 Z3265 62) 63),(R u1 Z195 1)⟩,⟨Z595,Z1991,Z3733,Z595⟩,⟨(R u82 Z997 82),Z2230,Z4038,(R u82 Z997 82)⟩,⟨(R u82 Z1325 82),Z2665,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u15 Z315 15),Z1777,Z3337,(R u15 Z315 15)⟩,⟨Z716,(R Z2060 u72 72),Z3830,Z716⟩,⟨(R (R Z1070 u81 81) u93 93),Z2261,Z4122,(R (R Z1070 u81 81) u93 93)⟩,⟨Z1394,(R u125 (R u117 Z2744 117) 125),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1837 98),Z3521,(R u65 Z449 65)⟩,⟨(R u15 Z783 15),(R u34 Z2137 34),Z3883,(R u15 Z783 15)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u62 (R u45 Z2339 45) 62),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1426,(R Z2883 u55 55),Z1426,Z1426⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u62 Z1513 62),(R Z3096 u59 59),(R u1 Z99 1)⟩,⟨Z546,(R u98 Z1937 98),Z3639,Z546⟩,⟨Z935,(R (R Z2217 u111 111) u123 123),Z3931,Z935⟩,⟨Z1235,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z1235,Z1235⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1655 u95 95) u128 128),(R u63 Z3269 63),(R u65 Z226 65)⟩,⟨Z601,(R (R Z2010 u111 111) u119 119),Z3741,Z601⟩,⟨(R u82 Z1008 82),Z2239,Z4046,(R u82 Z1008 82)⟩,⟨(R u82 Z1332 82),Z2682,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z342,Z1790,Z3458,Z342⟩,⟨Z721,Z2064,Z3854,Z721⟩,⟨(R u18 Z1089 18),Z2267,Z4154,(R u18 Z1089 18)⟩,⟨Z1403,(R u62 Z2767 62),Z1403,Z1403⟩⟩,⟨⟨Z489,(R u98 Z1841 98),Z3546,Z489⟩,⟨Z796,(R u98 Z2152 98),(R (R Z3895 u8 8) u72 72),Z796⟩,⟨Z1161,Z2370,Z1161,Z1161⟩,⟨Z1432,(R (R Z2907 u119 119) u128 128),Z1432,Z1432⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1606,(R (R Z3120 u123 123) u128 128),(R u65 Z125 65)⟩,⟨Z558,(R u98 Z1948 98),Z3680,Z558⟩,⟨Z960,(R (R Z2221 u111 111) u123 123),Z3944,Z960⟩,⟨Z1264,Z2630,Z1264,Z1264⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1735 98),(R u63 Z3274 63),(R u65 Z237 65)⟩,⟨Z614,Z2039,Z3762,Z614⟩,⟨(R u82 Z1012 82),Z2252,Z4075,(R u82 Z1012 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2696 u114 114),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),(R Z1795 u97 97),Z3464,(R (R Z350 u72 72) u79 79)⟩,⟨(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47),(R u57 (R u45 Z2083 45) 57),Z3866,(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47)⟩,⟨(R u82 Z1113 82),Z2275,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1411,(R u117 Z2783 117),Z1411,Z1411⟩⟩,⟨⟨(R Z510 u66 66),(R (R Z1875 u33 33) u53 53),Z3578,(R Z510 u66 66)⟩,⟨Z822,(R u98 Z2160 98),(R (R Z3903 u8 8) u72 72),Z822⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2456 u47 47),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1439,(R (R (R u57 Z2933 57) u59 59) u61 61),Z1439,Z1439⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1630 u31 31),(R u62 (R Z3199 u61 61) 62),(R u65 Z129 65)⟩,⟨Z565,Z1971,Z3718,Z565⟩,⟨(R Z966 u81 81),Z2226,Z3952,(R Z966 u81 81)⟩,⟨(R u82 Z1316 82),(R (R Z2646 u119 119) u123 123),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z282,Z1746,Z3327,Z282⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),Z2045,Z3787,(R (R (R Z670 u79 79) u93 93) u109 109)⟩,⟨(R (R Z1046 u17 17) u53 53),Z2256,Z4112,(R (R Z1046 u17 17) u53 53)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u125 (R u117 Z2734 117) 125),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1827 98),Z3489,(R u65 Z437 65)⟩,⟨Z777,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3875,Z777⟩,⟨Z1129,(R (R (R u45 (R Z2302 u13 13) 45) u47 47) u61 61),Z1129,Z1129⟩,⟨Z1421,Z2872,Z1421,Z1421⟩⟩,⟨⟨Z522,(R (R Z1900 u97 97) u109 109),Z3595,Z522⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2174,(R (R Z3912 u8 8) u72 72),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1205 u8 8),Z2479,(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61),(R u62 (R u57 Z2966 57) 62),(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u62 (R u29 Z1504 29) 62),(R Z3092 u59 59),(R u65 Z28 65)⟩,⟨(R u15 Z531 15),(R u34 Z1922 34),Z3619,(R u15 Z531 15)⟩,⟨Z917,Z2200,Z3925,Z917⟩,⟨Z1223,(R Z2487 u128 128),Z1223,Z1223⟩⟩,⟨⟨(R u1 Z206 1),Z1649,(R u63 (R u62 Z3266 62) 63),(R u1 Z206 1)⟩,⟨Z598,(R (R Z2005 u111 111) u119 119),Z3735,Z598⟩,⟨(R u82 Z998 82),Z2231,Z4039,(R u82 Z998 82)⟩,⟨(R u82 Z1328 82),Z2678,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u15 Z317 15),Z1780,Z3339,(R u15 Z317 15)⟩,⟨Z718,(R Z2061 u72 72),Z3831,Z718⟩,⟨(R u18 Z1077 18),Z2262,Z4135,(R u18 Z1077 18)⟩,⟨Z1398,(R u125 (R u117 Z2746 117) 125),Z1398,Z1398⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1838 98),Z3540,(R u65 Z452 65)⟩,⟨(R u15 Z784 15),(R u98 Z2145 98),Z3884,(R u15 Z784 15)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u62 Z2345 62),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1427,(R Z2884 u55 55),Z1427,Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1538,Z3117,(R u65 Z115 65)⟩,⟨Z547,(R u98 Z1942 98),Z3641,Z547⟩,⟨Z948,(R Z2218 u111 111),Z3934,Z948⟩,⟨(R u29 Z1236 29),Z2594,(R u29 Z1236 29),(R u29 Z1236 29)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1656 u95 95) u128 128),(R u63 Z3271 63),(R u65 Z231 65)⟩,⟨Z607,Z2011,Z3756,Z607⟩,⟨(R u82 Z1009 82),Z2242,Z4048,(R u82 Z1009 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2690,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z345,Z1791,Z3460,Z345⟩,⟨Z722,(R u57 Z2067 57),Z3858,Z722⟩,⟨(R u82 Z1103 82),Z2268,Z4156,(R u82 Z1103 82)⟩,⟨Z1406,(R u62 Z2768 62),Z1406,Z1406⟩⟩,⟨⟨Z497,Z1852,Z3566,Z497⟩,⟨Z815,(R u98 Z2154 98),(R (R Z3896 u8 8) u72 72),Z815⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2376 u109 109) u126 126),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1433,(R (R Z2909 u119 119) u128 128),Z1433,Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1617,(R (R Z3122 u123 123) u128 128),(R u65 Z126 65)⟩,⟨(R Z559 u79 79),Z1955,Z3683,(R Z559 u79 79)⟩,⟨Z961,(R (R Z2222 u111 111) u123 123),Z3946,Z961⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R Z2641 u119 119) u123 123),(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R (R Z1286 u81 81) u93 93) u121 121)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1736 98),Z3317,(R u65 Z239 65)⟩,⟨Z615,Z2040,Z3763,Z615⟩,⟨Z1023,Z2253,Z4103,Z1023⟩,⟨Z1375,(R Z2697 u114 114),Z1375,Z1375⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),(R Z1796 u97 97),Z3465,(R (R Z351 u72 72) u79 79)⟩,⟨(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47),Z2094,Z3868,(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47)⟩,⟨(R u82 Z1114 82),(R (R (R u45 Z2297 45) u47 47) u61 61),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1412,(R (R Z2805 u114 114) u126 126),Z1412,Z1412⟩⟩,⟨⟨Z512,(R u117 Z1881 117),Z3579,Z512⟩,⟨(R (R Z824 u72 72) u79 79),(R u98 Z2161 98),(R (R Z3906 u8 8) u72 72),(R (R Z824 u72 72) u79 79)⟩,⟨Z1182,(R Z2458 u47 47),Z1182,Z1182⟩,⟨Z1441,(R (R (R u57 Z2935 57) u59 59) u61 61),Z1441,Z1441⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1631 u31 31),(R u62 (R Z3200 u61 61) 62),(R u65 Z130 65)⟩,⟨Z569,(R (R Z1982 u47 47) u55 55),Z3719,Z569⟩,⟨(R Z967 u81 81),Z2227,Z3955,(R Z967 u81 81)⟩,⟨(R u82 Z1319 82),Z2647,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1751,Z3328,(R (R Z296 u66 66) u72 72)⟩,⟨(R Z694 u13 13),Z2051,Z3813,(R Z694 u13 13)⟩,⟨Z1052,Z2257,Z4115,Z1052⟩,⟨(R (R Z1390 u95 95) u123 123),(R u125 (R u117 Z2735 117) 125),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1828 98),Z3491,(R u65 Z440 65)⟩,⟨(R u15 Z778 15),(R u34 Z2119 34),Z3880,(R u15 Z778 15)⟩,⟨Z1132,Z2329,Z1132,Z1132⟩,⟨Z1423,Z2878,Z1423,Z1423⟩⟩,⟨⟨(R u15 Z524 15),(R u34 Z1906 34),Z3596,(R u15 Z524 15)⟩,⟨(R u82 Z906 82),(R (R Z2191 u47 47) u59 59),(R (R Z3914 u8 8) u72 72),(R u82 Z906 82)⟩,⟨Z1210,(R (R Z2482 u111 111) u128 128),Z1210,Z1210⟩,⟨(R (R (R u29 (R Z1473 u13 13) 29) u31 31) u61 61),(R u62 Z2978 62),(R (R (R u29 (R Z1473 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1473 u13 13) 29) u31 31) u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
