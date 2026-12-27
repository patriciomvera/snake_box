import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2501643 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 123154966773776) (lf 141838208024582) (lf 141838208024582)) (lf 129205167038635) (lf 7315497035) (lf 1080994218401956012)) (node (node (lf 43433863553039) (lf 138550948364346) (lf 43433863553039) (lf 43433863553039)) (lf 132504104607913) (lf 679955) (lf 136905641238745)) (node (lf 118209782161559) (lf 66524816023593) (lf 123709622493337) (lf 3309861)) (node (lf 106113677893785) (lf 106115557105825) (lf 1013430876934635680) (lf 3375457))) (node (node (node (lf 10134610055) (lf 136349643374616) (lf 10134610055) (lf 10134610055)) (lf 7315365933) (lf 44535523106831) (lf 62129722695761)) (node (node (lf 44533509529617) (lf 123159664394326) (lf 44533509529617) (lf 44533509529617)) (lf 102816619602099) (lf 16443449557) (lf 139104664395965)) (node (lf 720660063086346376) (lf 103366643826858) (lf 6510321749) (lf 3408183)) (node (lf 1482925) (lf 47834057990151) (lf 1908841) (lf 3441003))) (node (node (node (lf 900812294115631238) (lf 1523770) (lf 900812294115631238) (lf 900812294115631238)) (lf 1360113478899417102) (lf 62127843434513) (lf 132507057660081)) (node (node (lf 10403094675) (lf 136355146301546) (lf 10403094675) (lf 10403094675)) (lf 12685058227) (lf 118761685926086) (lf 8658034753)) (node (lf 102265051635850) (lf 68723839311901) (lf 123709890863261) (lf 3440961)) (node (lf 100617059360903) (lf 5436416071) (lf 136904835670185) (lf 3277173))) (node (node (node (lf 13624369291) (lf 105565330604086) (lf 13624369291) (lf 13624369291)) (lf 62125695688721) (lf 132505178579089) (lf 68727597867061)) (node (lf 117108525703317) (lf 12282380438) (lf 66526426865689) (lf 3547567)) (node (lf 8117414155484147122316) (lf 139101174472861) (lf 53332555800609) (lf 3457359)) (node (lf 15637749897) (lf 8560262142083443769480) (lf 62129722712141) (lf 3359103)))) (node (node (node (node (lf 9799024774) (lf 136349106503696) (lf 9799024774) (lf 9799024774)) (lf 837765199746654346) (lf 14027432139) (lf 1974503)) (node (node (lf 96216999387275) (lf 126456722931776) (lf 96216999387275) (lf 96216999387275)) (lf 8855234388183685070992) (lf 14228807826) (lf 136905574121688)) (node (lf 963853893275631750) (lf 1531963) (lf 136904298930329) (lf 3244331)) (node (lf 123708011454621) (lf 106115489988768) (lf 1917155) (lf 3539297))) (node (node (node (lf 13355901063) (lf 102265050841116) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 12322848423588720590862) (lf 70926084153425)) (node (node (lf 7674566190327676371080) (lf 136353804124246) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 102266796671155) (lf 16443416725) (lf 139104597278908)) (node (lf 972865490711134344) (lf 102816283967642) (lf 8389369941) (lf 3522871)) (node (lf 56628003282983) (lf 12027736546106405347334) (lf 66527500755017) (lf 3342701))) (node (node (node (lf 5033287691) (lf 1835104) (lf 5033287691) (lf 5033287691)) (lf 11879702699) (lf 62127843385361) (lf 6644457523)) (node (node (lf 14161207443) (lf 138555109113976) (lf 14161207443) (lf 14161207443)) (lf 16443220149) (lf 118761685827734) (lf 3162371)) (node (lf 85837127663781805736280084) (lf 106115557187757) (lf 1008927826794610844) (lf 3547567)) (node (lf 1035923583082487942) (lf 7047094345) (lf 1925227) (lf 3408249))) (node (node (node (lf 42333143965709) (lf 128655075131446) (lf 42333143965709) (lf 42333143965709)) (lf 62126769446929) (lf 132506252353681) (lf 136905641074869)) (node (lf 1237015) (lf 31339772813337) (lf 66526426767385) (lf 3490065)) (node (lf 35736342732825) (lf 9298010295745849426076) (lf 106389051217826615441096736) (lf 3408215)) (node (lf 58827026571307) (lf 7181295691) (lf 68727060930637) (lf 3473791)))) (node (node (node (node (lf 4764852231) (lf 102264782405656) (lf 4764852231) (lf 4764852231)) (lf 1053944579064422538) (lf 14832771277) (lf 1925327)) (node (node (lf 113811198713999) (lf 138551351017536) (lf 113811198713999) (lf 113811198713999)) (lf 3691421747) (lf 6241853525) (lf 68727329366077)) (node (lf 48932092846101) (lf 1414163272303001626) (lf 9150562459341049888920) (lf 3440943)) (node (lf 123708011454609) (lf 1745097) (lf 1612345848116297798) (lf 3359079))) (node (node (node (lf 22541666230281) (lf 123155772080156) (lf 22541666230281) (lf 22541666230281)) (lf 15906218125) (lf 936862535504150670) (lf 13577380161132188991536)) (node (node (lf 7674638256168252833928) (lf 131956428636256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 48934106488855) (lf 1056863)) (node (lf 1946378259) (lf 35738222026781) (lf 68725987057741) (lf 3440955)) (node (lf 56628003266567) (lf 127008023060679) (lf 13282196222757367775272) (lf 3441009))) (node (node (node (lf 9597722763) (lf 2031736) (lf 9597722763) (lf 9597722763)) (lf 1450033) (lf 123709085573321) (lf 203416228479026)) (node (lf 7748434236364146507923) (lf 31339772796951) (lf 66526426882133) (lf 3260675)) (node (lf 121508719730843) (lf 139100906021045) (lf 794719) (lf 3293509)) (node (lf 3825606697) (lf 15638012103) (lf 1630362445917470794) (lf 3187075))) (node (node (node (lf 112710479093899) (lf 105565599039546) (lf 112710479093899) (lf 112710479093899)) (lf 97318524493969) (lf 8855446076609906933904) (lf 2039929)) (node (lf 47832446984211) (lf 66524816023607) (lf 119311441764505) (lf 3522845)) (node (lf 53330676293661) (lf 35738222010401) (lf 123709890961617) (lf 3539287)) (node (lf 58827026554891) (lf 113813212455051) (lf 139104396091627) (lf 85771570872336)))) (node (node (node (node (lf 79187223900077411688054791) (lf 123155503644696) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 7315234859) (lf 14832738445) (lf 1695919)) (node (node (lf 927837190414786694) (lf 128656685744206) (lf 927837190414786694) (lf 927837190414786694)) (lf 3959873587) (lf 14832804051) (lf 14020102025498824769596)) (node (lf 119307817394327) (lf 103916399648923) (lf 1558297154291384346) (lf 3162419)) (node (lf 1008911880453062800) (lf 47834058006599) (lf 15638257831) (lf 3539303))) (node (node (node (lf 92919001391241) (lf 136349911810076) (lf 92919001391241) (lf 92919001391241)) (lf 26941189349391) (lf 53331750412361) (lf 16175177905)) (node (node (lf 5570224147) (lf 131956831289446) (lf 5570224147) (lf 5570224147)) (lf 4094107701) (lf 12617996333166656798742) (lf 8658067553)) (node (lf 102814874558611) (lf 68723570860077) (lf 68725718491165) (lf 3277117)) (node (lf 100617059377319) (lf 963883583378350214) (lf 136904835915945) (lf 3539313))) (node (node (node (lf 10403045515) (lf 123156980039726) (lf 10403045515) (lf 10403045515)) (lf 35737416622121) (lf 123709085573265) (lf 8121131061)) (node (lf 10182981059645284720658) (lf 1396146124410372118) (lf 66526426882121) (lf 3416479)) (node (lf 6936696433977169445004) (lf 106115557138589) (lf 778319) (lf 3162443)) (node (lf 11342766217) (lf 14027399305) (lf 15906726059) (lf 3416479))) (node (node (node (lf 918828891648401546) (lf 126456320278586) (lf 918828891648401546) (lf 918828891648401546)) (lf 106114751766673) (lf 696403) (lf 13872528070710125199448)) (node (lf 100615582834835) (lf 35737953542169) (lf 136903762043081) (lf 3178789)) (node (lf 53330676293649) (lf 11806492703664571351088) (lf 123709823844560) (lf 3440987)) (node (lf 10994736881380184383498) (lf 128656686538890) (lf 139104396091565) (lf 102264245534736))))) (node (node (node (node (node (lf 1138823) (lf 126453501706256) (lf 1138823) (lf 1138823)) (lf 102816082649227) (lf 6241787981) (lf 1135037413930401964)) (node (node (lf 43433863536651) (lf 113262583201856) (lf 43433863536651) (lf 43433863536651)) (lf 132503030800529) (lf 118211795902611) (lf 136905574121688)) (node (lf 118209782145171) (lf 66524816023577) (lf 136903762026649) (lf 3326245)) (node (lf 123705863938201) (lf 106115489988768) (lf 7181492323) (lf 3408225))) (node (node (node (lf 11208351879) (lf 138548666662936) (lf 11208351879) (lf 11208351879)) (lf 11879686315) (lf 43435743043599) (lf 62129722695729)) (node (node (lf 82209907429036952849072140) (lf 126458199326806) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 100617462112403) (lf 14564368533) (lf 139104127525053)) (node (lf 7969714099905612644488) (lf 103366643826842) (lf 6510321741) (lf 3424567)) (node (lf 12081004712) (lf 56630151012359) (lf 66528037642343) (lf 3457387))) (node (node (node (lf 1138699) (lf 1572928) (lf 1138699) (lf 1138699)) (lf 1360113478899384334) (lf 62128917192781) (lf 1085497268139327664)) (node (node (lf 12013707411) (lf 138554169589866) (lf 12013707411) (lf 12013707411)) (lf 12148170901) (lf 972895731106496662) (lf 8657969249)) (node (lf 102264984453258) (lf 68723570745373) (lf 139103322218653) (lf 3473729)) (node (lf 127005875364007) (lf 5973286983) (lf 1080992019110232232) (lf 3342709))) (node (node (node (lf 7453250302387237781643) (lf 113261912113206) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62126769446957) (lf 132506252353737) (lf 13724936103172250435636)) (node (lf 954848893111279762) (lf 12282282134) (lf 66526963769417) (lf 3383707)) (node (lf 8117414157133615890572) (lf 139100905971869) (lf 53332555735073) (lf 3490127)) (node (lf 1044931881915957384) (lf 1663051) (lf 62129722712109) (lf 3383707)))) (node (node (node (node (lf 1105927) (lf 138548129792016) (lf 1105927) (lf 1105927)) (lf 1053944579064430763) (lf 14832738507) (lf 1974479)) (node (node (lf 113809185431691) (lf 128655746220096) (lf 113809185431691) (lf 113809185431691)) (lf 8855301943827497320592) (lf 14363025554) (lf 16712007896)) (node (lf 963870385950048390) (lf 33539064487979) (lf 136903761928345) (lf 3309867)) (node (lf 106113677861009) (lf 12953452704) (lf 1892455) (lf 3162467))) (node (node (node (lf 13356032135) (lf 105563585773596) (lf 13356032135) (lf 13356032135)) (lf 11879686285) (lf 12322848423038629232654) (lf 70926084153393)) (node (node (lf 7674638247921714299016) (lf 138552827412566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 100067639189650) (lf 9003002018649834406036) (lf 139104060407996)) (node (lf 972865490711117960) (lf 1548349) (lf 8389369885) (lf 3309881)) (node (lf 56628540153895) (lf 12027736550504451858438) (lf 66527500754985) (lf 3285391))) (node (node (node (lf 2885902347) (lf 1884262) (lf 2885902347) (lf 2885902347)) (lf 11879702695) (lf 62128917192721) (lf 203417436569682)) (node (lf 12013756563) (lf 1098981675319574676) (lf 118211594469526) (lf 3187075)) (node (lf 85837127663781805736280076) (lf 106115557187741) (lf 1135030266232471708) (lf 3178821)) (node (lf 1384489) (lf 7047159881) (lf 59930565173323) (lf 3424633))) (node (node (node (lf 86321394720907) (lf 131953610063926) (lf 86321394720907) (lf 86321394720907)) (lf 106114751783085) (lf 8855446076609906966728) (lf 138555110105268)) (node (lf 47830433718291) (lf 66524279136309) (lf 103972048106303450790821912) (lf 3391763)) (node (lf 53328528777241) (lf 9298023808193998979228) (lf 106390194929471084095537184) (lf 3424599)) (node (lf 58827831877675) (lf 5302214667) (lf 68727060930605) (lf 3506559)))) (node (node (node (node (lf 2617434119) (lf 105563317338136) (lf 2617434119) (lf 2617434119)) (lf 1417261) (lf 15906513101) (lf 1925295)) (node (node (lf 113811198697611) (lf 117661569302606) (lf 113811198697611) (lf 113811198697611)) (lf 3959857203) (lf 5973385237) (lf 68727329235005)) (node (lf 48932092911641) (lf 1414163272302936090) (lf 6241804315) (lf 3457327)) (node (lf 864779649611399312) (lf 1745101) (lf 1612345848116297766) (lf 3408231))) (node (node (node (lf 84122371432583) (lf 126454307012636) (lf 84122371432583) (lf 84122371432583)) (lf 8707709976289488486540) (lf 1712209) (lf 13577380161132188794928)) (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (lf 3825639475) (lf 47834326425623) (lf 25636634718)) (node (lf 3959660571) (lf 68723839311931) (lf 53332555702301) (lf 3473723)) (node (lf 56628540137479) (lf 127008023109831) (lf 13282196226605859799080) (lf 3457393))) (node (node (node (lf 10403029131) (lf 2064508) (lf 10403029131) (lf 10403029131)) (lf 35737416622125) (lf 132505178595529) (lf 2007157)) (node (lf 15944596496403) (lf 1396146674501828646) (lf 53332287348809) (lf 3293443)) (node (lf 103914386137229) (lf 103916399599773) (lf 6510338135) (lf 3342661)) (node (lf 7046832169) (lf 13490512009) (lf 1630362445917470762) (lf 3219847))) (node (node (node (lf 95118293082253) (lf 113262180548666) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783057) (lf 1728595) (lf 66528306077753)) (node (lf 47832446984199) (lf 31339772715033) (lf 123709622509769) (lf 3178785)) (node (lf 35736342700049) (lf 35738221944865) (lf 123709890961569) (lf 3211609)) (node (lf 58827831861259) (lf 129206375243915) (lf 139104127639757) (lf 1179664)))) (node (node (node (node (lf 10134560903) (lf 126454038577176) (lf 10134560903) (lf 10134560903)) (lf 4094042157) (lf 15906480269) (lf 1080992568866095278)) (node (node (lf 927837190347636870) (lf 131955220676686) (lf 927837190347636870) (lf 927837190347636870)) (lf 3691405331) (lf 16443416787) (lf 14020102025498287898684)) (node (lf 119307280507017) (lf 103916399583387) (lf 1558297154291318810) (lf 3326259)) (node (lf 160532187676712) (lf 56630151028807) (lf 128108608413863) (lf 3211625))) (node (node (node (lf 110511187435657) (lf 138548935098396) (lf 110511187435657) (lf 110511187435657)) (lf 26941189316623) (lf 62127843434569) (lf 16175145169)) (node (node (lf 5570453523) (lf 136354877866086) (lf 5570453523) (lf 5570453523)) (lf 3825639445) (lf 12617996332616565440534) (lf 8658067521)) (node (lf 102814874558603) (lf 68723570860061) (lf 139103322218709) (lf 3350935)) (node (lf 96218610196615) (lf 1035941177416278150) (lf 136905372803273) (lf 3359091))) (node (node (node (lf 11476787339) (lf 131953073193006) (lf 11476787339) (lf 11476787339)) (lf 26941189333009) (lf 132505178595473) (lf 8389566517)) (node (lf 86321931657363) (lf 100617327796375) (lf 66526426882073) (lf 3449251)) (node (lf 8117288054694580748428) (lf 139101174472885) (lf 6376054863) (lf 3359055)) (node (lf 15637749927) (lf 15638143177) (lf 1062978719843958954) (lf 3441021))) (node (node (node (lf 1171471) (lf 128655343566906) (lf 1171471) (lf 1171471)) (lf 132504104607917) (lf 5704933395) (lf 13872528070710125199416)) (node (lf 118207768879251) (lf 66524816023605) (lf 119311441666201) (lf 3195173)) (node (lf 10625612834976674545680) (lf 11806492703664571351072) (lf 123709823844512) (lf 3490139)) (node (lf 102816082665643) (lf 1679437) (lf 139104127393965) (lf 105562780467216))))) (node (node (node (node (node (lf 1204359) (lf 128652524994576) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 7315529805) (lf 1135039063399170220)) (node (node (lf 43433863536647) (lf 117660629778496) (lf 43433863536647) (lf 43433863536647)) (lf 132504104607889) (lf 14363033811) (lf 16712106216)) (node (lf 118209782145159) (lf 66524279021593) (lf 136904298930377) (lf 3162407)) (node (lf 106113677893777) (lf 12953551024) (lf 194620672491619) (lf 3490145))) (node (node (node (lf 13355835527) (lf 1277980) (lf 13355835527) (lf 13355835527)) (lf 12684992683) (lf 12322848423588720623686) (lf 70926084186193)) (node (node (lf 82209907429036952849072136) (lf 128657222615126) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 102816485367955) (lf 16443482325) (lf 139104597410012)) (node (lf 972865490711134356) (lf 103366643761306) (lf 8389402717) (lf 3473719)) (node (lf 1368103) (lf 56630687883271) (lf 62129454243913) (lf 3178861))) (node (node (node (lf 1812062219) (lf 1687630) (lf 1812062219) (lf 1812062219)) (lf 1360112928808026126) (lf 62127843418129) (lf 7852548179)) (node (node (lf 10403111059) (lf 136355548954736) (lf 10403111059) (lf 10403111059)) (lf 16443154611) (lf 118761685926038) (lf 8657969217)) (node (lf 1286173) (lf 95509714816837451367415836) (lf 139103053717661) (lf 3506497)) (node (lf 127005875298439) (lf 7047028807) (lf 1117020816129196200) (lf 3252619))) (node (node (node (lf 15944059559947) (lf 123157516910646) (lf 15944059559947) (lf 15944059559947)) (lf 62126769446953) (lf 123709085524113) (lf 139104933028053)) (node (lf 954862087250813074) (lf 100617260679318) (lf 53332287234073) (lf 3522823)) (node (lf 1318945) (lf 139100905906333) (lf 53332287299617) (lf 3539279)) (node (lf 1400875) (lf 5302231115) (lf 68726792478797) (lf 3408255)))) (node (node (node (node (lf 1543626759) (lf 85772107743256) (lf 1543626759) (lf 1543626759)) (lf 1053937981860438154) (lf 15906480331) (lf 1974447)) (node (node (lf 96216999387271) (lf 131954281152576) (lf 96216999387271) (lf 96216999387271)) (lf 8855301943827497287824) (lf 1744981) (lf 2072701)) (node (lf 1253401) (lf 32439015923739) (lf 9150593986187843240136) (lf 3359023)) (node (lf 123705863905425) (lf 178126521466952) (lf 57731273482311) (lf 3309923))) (node (node (node (lf 7305658333200028598407) (lf 113260167282716) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906250925) (lf 14027448519) (lf 62129454063665)) (node (node (lf 7674638256168252850316) (lf 126458870415456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 102266662445202) (lf 1761367) (lf 1139544861982818492)) (node (lf 1269787) (lf 35738222026805) (lf 68725987057749) (lf 3359035)) (node (lf 30239724199943) (lf 118211393167559) (lf 66528037642313) (lf 3375473))) (node (node (node (lf 5033385995) (lf 1917034) (lf 5033385995) (lf 5033385995)) (lf 11745452175) (lf 123709085573325) (lf 203417436569650)) (node (lf 14161240211) (lf 1499191) (lf 1777753) (lf 3195139)) (node (lf 121506840682651) (lf 139101174472891) (lf 1135030266232406172) (lf 3195205)) (node (lf 3288670247) (lf 14027399367) (lf 59930564976683) (lf 3449251))) (node (node (node (lf 112709673787531) (lf 136351656640566) (lf 112709673787531) (lf 112709673787531)) (lf 97318524526737) (lf 8855378520966094717072) (lf 136355885252788)) (node (lf 47830433718279) (lf 35737953558569) (lf 123709622509781) (lf 3277077)) (node (lf 35736342732817) (lf 1581121) (lf 106390194929471084095471648) (lf 3473751)) (node (lf 32438747488267) (lf 58829174300683) (lf 13429788191944845393964) (lf 3539327)))) (node (node (node (node (lf 4764917767) (lf 113259898847256) (lf 4764917767) (lf 4764917767)) (lf 3288703019) (lf 14027432077) (lf 1892559)) (node (node (lf 783705509597364358) (lf 123159127523406) (lf 783705509597364358) (lf 783705509597364358)) (lf 3557187603) (lf 7852499029) (lf 14020102025498824900700)) (node (lf 84122774184073) (lf 1414162721943142426) (lf 6241738779) (lf 3506479)) (node (lf 1008894837687255184) (lf 14228750536) (lf 1612345848116068390) (lf 3424615))) (node (node (node (lf 92919001325703) (lf 128653330300956) (lf 92919001325703) (lf 92919001325703)) (lf 1433647) (lf 53331750412365) (lf 13577380161131920359472)) (node (node (lf 5570207763) (lf 138553498501216) (lf 5570207763) (lf 5570207763)) (lf 4094074931) (lf 12617996333166656897094) (lf 8658067577)) (node (lf 3959644179) (lf 33539064504349) (lf 68725987057693) (lf 3506491)) (node (lf 10847144907794660253702) (lf 118211393151111) (lf 136905372803303) (lf 3482023))) (node (node (node (lf 11476770955) (lf 105564793733166) (lf 11476770955) (lf 11476770955)) (lf 26941189365777) (lf 114912858284177) (lf 8389599349)) (node (lf 29139004497941) (lf 1396146674501828630) (lf 66526963769431) (lf 3326211)) (node (lf 121506572181645) (lf 139100906021037) (lf 6510338127) (lf 3162439)) (node (lf 7046897705) (lf 14564335817) (lf 1630362445917274154) (lf 3375485))) (node (node (node (lf 112710479126669) (lf 117660227125306) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607919) (lf 5839167571) (lf 66528305946681)) (node (lf 10256632912558071889926) (lf 66524279136297) (lf 136904298930391) (lf 3244321)) (node (lf 53328528744465) (lf 35737953509409) (lf 123709890896033) (lf 3359067)) (node (lf 10994520702001000833034) (lf 113263389532298) (lf 139104127639725) (lf 95667175669776)))) (node (node (node (node (lf 11208302727) (lf 128653061865496) (lf 11208302727) (lf 11208302727)) (lf 3288702989) (lf 8707854109071898132620) (lf 1974385)) (node (node (lf 1187857) (lf 136353267253326) (lf 1187857) (lf 1187857)) (lf 3959840787) (lf 14295916693) (lf 139104664527069)) (node (lf 119307817394325) (lf 102816351084699) (lf 1558297153620230170) (lf 3391797)) (node (lf 1417385) (lf 56630687899719) (lf 15503777959) (lf 3342697))) (node (node (node (lf 110512261177481) (lf 1425454) (lf 110512261177481) (lf 110512261177481)) (lf 25841409253391) (lf 62128917192783) (lf 16175145137)) (node (node (lf 82814444134824463330082835) (lf 138553901154406) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7852204085) (lf 119311441748119) (lf 8658034801)) (node (lf 85772310036618) (lf 68723839311925) (lf 123709890928797) (lf 3375425)) (node (lf 100616656707719) (lf 1035945575462789254) (lf 136905372803241) (lf 3391859))) (node (node (node (lf 13624270987) (lf 136351119769646) (lf 13624270987) (lf 13624270987)) (lf 35737416622097) (lf 132506252353741) (lf 7852433461)) (node (lf 117108257235091) (lf 100617260679318) (lf 66526963769429) (lf 3482023)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 1843297) (lf 3408207)) (node (lf 11879653513) (lf 14564270217) (lf 1941613) (lf 3473789))) (node (node (node (lf 25839664226315) (lf 131953878499386) (lf 25839664226315) (lf 25839664226315)) (lf 132503030833297) (lf 712787) (lf 13872528070710125068344)) (node (lf 100615582834823) (lf 66524279119897) (lf 136903762043033) (lf 3227941)) (node (lf 10625756950164750401552) (lf 11806492703664571285536) (lf 123709823778976) (lf 3539291)) (node (lf 96218878664843) (lf 5436448843) (lf 1135039063399416012) (lf 113259361976336))))) (node (node (node (node (node (lf 1204363) (lf 131951059927056) (lf 1204363) (lf 1204363)) (lf 129205167022219) (lf 7315628109) (lf 1974507)) (node (node (lf 9961593089371192508422) (lf 123158187999296) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 8855301943827497320616) (lf 117661972979858) (lf 16712106200)) (node (lf 819738705199775878) (lf 94300641436780481642561560) (lf 123709622395033) (lf 3162411)) (node (lf 123705863938193) (lf 12953551008) (lf 1884387) (lf 3514795))) (node (node (node (lf 11208417415) (lf 100066027552796) (lf 11208417415) (lf 11208417415)) (lf 15906218155) (lf 12322848423588720623630) (lf 62129722499121)) (node (node (lf 6493974569610265067656) (lf 131955757547606) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 102816619585683) (lf 14832803989) (lf 139104597409980)) (node (lf 972861642219094152) (lf 846779546229620890) (lf 6510321693) (lf 3506487)) (node (lf 30239724216359) (lf 12027664488512367419398) (lf 62129454243881) (lf 3244397))) (node (node (node (lf 2885804043) (lf 1753174) (lf 2885804043) (lf 2885804043)) (lf 97318524510375) (lf 62128917192777) (lf 7852417075)) (node (node (lf 12013723795) (lf 138554572243056) (lf 12013723795) (lf 12013723795)) (lf 12685058197) (lf 972895731106496662) (lf 8657838145)) (node (lf 33537319477275) (lf 106115557187765) (lf 139103053652125) (lf 3522881)) (node (lf 819750800968704134) (lf 5973352521) (lf 1117024664621220008) (lf 3375481))) (node (node (node (lf 24740957921293) (lf 126456051843126) (lf 24740957921293) (lf 24740957921293)) (lf 62125695639569) (lf 132505178546321) (lf 139104933028021)) (node (lf 954862087519248530) (lf 35737953558581) (lf 66526963769369) (lf 3211535)) (node (lf 18143888220177) (lf 9298023808194401697964) (lf 106390194929471084095537232) (lf 3359063)) (node (lf 32438747504683) (lf 58829174317131) (lf 68726792478765) (lf 3441023)))) (node (node (node (node (lf 2617368583) (lf 1245208) (lf 2617368583) (lf 2617368583)) (lf 1053944578930204810) (lf 13758980237) (lf 1925351)) (node (node (lf 113809185431687) (lf 136352327729216) (lf 113809185431687) (lf 113809185431687)) (lf 1466419) (lf 7852433491) (lf 68727329366109)) (node (lf 48930482233367) (lf 1414163272303001642) (lf 8265118743802991411352) (lf 3408175)) (node (lf 123708011454617) (lf 1679561) (lf 57731273252903) (lf 3342691))) (node (node (node (lf 13745036271623) (lf 117658213859356) (lf 13745036271623) (lf 13745036271623)) (lf 15906349229) (lf 14027448463) (lf 13577380161132188991568)) (node (node (lf 7674638256168252850312) (lf 128657893703776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 102266796662930) (lf 48934106587159) (lf 1139544861982818492)) (node (lf 32437539397651) (lf 35738222026797) (lf 53332555767837) (lf 3391803)) (node (lf 56628540203047) (lf 113812943986823) (lf 66528037642281) (lf 3408241))) (node (node (node (lf 5033517067) (lf 1966192) (lf 5033517067) (lf 5033517067)) (lf 792729753094504590) (lf 114912858316945) (lf 203417436438578)) (node (lf 14161436819) (lf 31339772796967) (lf 53332287348821) (lf 3227907)) (node (lf 103914386186389) (lf 103916399665309) (lf 1135028616360984732) (lf 3227973)) (node (lf 3825541159) (lf 14564270279) (lf 58830516477995) (lf 3473785))) (node (node (node (lf 95118293049483) (lf 138550679928886) (lf 95118293049483) (lf 95118293049483)) (lf 106114751783081) (lf 8855446076609906966672) (lf 138554908508340)) (node (lf 47832447000599) (lf 35737953558553) (lf 136903762043093) (lf 3277079)) (node (lf 53328528777233) (lf 35738222010417) (lf 106390194929471083827036192) (lf 3490135)) (node (lf 58827831894059) (lf 12175328513094859710474) (lf 13429788193594314162220) (lf 83572547584016)))) (node (node (node (node (lf 4765048839) (lf 117657945423896) (lf 4765048839) (lf 4765048839)) (lf 4094009387) (lf 15906611405) (lf 1892527)) (node (node (lf 927837190414786698) (lf 126457662455886) (lf 927837190414786698) (lf 927837190414786698)) (lf 32439284424723) (lf 14564368595) (lf 14020102025498824900668)) (node (lf 119307280507029) (lf 103916399648939) (lf 1558297154291384394) (lf 3522863)) (node (lf 1008911880453062808) (lf 1630279) (lf 1612345298024710182) (lf 3457383))) (node (node (node (lf 110511187370119) (lf 131951865233436) (lf 110511187370119) (lf 110511187370119)) (lf 26941189349415) (lf 62127843434573) (lf 16175177937)) (node (node (lf 3422740499) (lf 128658296356966) (lf 3422740499) (lf 3422740499)) (lf 7852171315) (lf 12617996333166656897046) (lf 8658067569)) (node (lf 3959644171) (lf 33539064438813) (lf 68725718556701) (lf 3522875)) (node (lf 10847144912192706764806) (lf 127008023044231) (lf 136904835915977) (lf 3506545))) (node (node (node (lf 13624254603) (lf 113261375242286) (lf 13624254603) (lf 13624254603)) (lf 62125695688749) (lf 132506252353743) (lf 8121131093)) (node (lf 46731190542357) (lf 1396146674501730326) (lf 53332287348761) (lf 3350935)) (node (lf 121508719730837) (lf 139100906021021) (lf 778327) (lf 3211591)) (node (lf 11879653543) (lf 15638077641) (lf 1630361895557480490) (lf 3391869))) (node (node (node (lf 774704907479523466) (lf 123157785346106) (lf 774704907479523466) (lf 774704907479523466)) (lf 132503030849681) (lf 5839167571) (lf 66527500640313)) (node (lf 10256777027746147745798) (lf 66524279136281) (lf 123709622509721) (lf 3326241)) (node (lf 53330676293657) (lf 11806208974138999439392) (lf 123709622460577) (lf 3391835)) (node (lf 10994736874783114616842) (lf 128656552321162) (lf 139104396091597) (lf 100065222246416)))) (node (node (node (node (lf 13355786375) (lf 131951596797976) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 1695823) (lf 70926084186217)) (node (node (lf 44532435656719) (lf 138552290541646) (lf 44532435656719) (lf 44532435656719)) (lf 11289668611578937106450) (lf 14832836821) (lf 139104664527037)) (node (lf 119307280490633) (lf 846779546229620890) (lf 1810525) (lf 3359031)) (node (lf 1482921) (lf 56630687948871) (lf 1044962122311188646) (lf 3391851))) (node (node (node (lf 110512261243017) (lf 1490998) (lf 110512261243017) (lf 110512261243017)) (lf 1360113478899417126) (lf 53331750412305) (lf 16174948529)) (node (node (lf 10134659219) (lf 131957099724906) (lf 10134659219) (lf 10134659219)) (lf 93091568025198314593337364) (lf 119311441649815) (lf 8658034785)) (node (lf 102265051635858) (lf 68723839311917) (lf 139103322218701) (lf 3408193)) (node (lf 127005875314855) (lf 1646665) (lf 132506789159081) (lf 3424627))) (node (node (node (lf 11476885643) (lf 102266795671606) (lf 11476885643) (lf 11476885643)) (lf 62126769446959) (lf 123709085556881) (lf 68727597867093)) (node (lf 99516339658901) (lf 12282380454) (lf 53332287332377) (lf 3514795)) (node (lf 8117414157133615939724) (lf 139101174472877) (lf 53332555800657) (lf 3440975)) (node (lf 15637815465) (lf 15638012041) (lf 68727060930667) (lf 3539325))) (node (node (node (lf 25839664226311) (lf 136351925076026) (lf 25839664226311) (lf 25839664226311)) (lf 106114751733905) (lf 5839151123) (lf 13872528070709319761976)) (node (lf 118207768879239) (lf 35737953443865) (lf 136904298930389) (lf 3260709)) (node (lf 88521223381137) (lf 11806492703664302850080) (lf 123709555343520) (lf 3318163)) (node (lf 102815948431499) (lf 6241755211) (lf 1135039063399415980) (lf 117657408552976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x232e400826110b1 0x2156130826910a9 0x21543fa825f0ff5 0x10f42aa84248feb) (w 0x23361ea839490ab 0x1e42467c7f50c69 0x1f3438847918fc6 0x168c45948d18f2a)) (q (w 0x139c40d48d3915a 0x1cf246bc5a311ab 0x139c40f48d98fc6 0x25246dc8c51162) (w 0x1b843a348dd80b6 0x22ec46a88ac8e8f 0x1f2e3e687ca91ab 0x13ec1ca47418e82))) (q (q (w 0x23863f1870c91bf 0x1aca471c5a30cf1 0x1f1a472c6e30fc2 0x1f8c3c048e78fc6) (w 0x23ae3f187e091d3 0x15bc476c6b30f02 0x1cb63f1872c91df 0x23c645c844b1005)) (q (w 0x23ce427844b0fe5 0x165c3cbc6dd0f2d 0x23ae47587c691eb 0x236438648f78d66) (w 0x1c7e473871e8e1b 0x1eb2473c4091199 0x23ee3f088f98fc6 0xe5247ec6b30c6a)))) (q (q (q (w 0x1e9a47fc44f08aa 0x17b437e89018f8a 0x17b4480874e9207 0x1e1c3744901871a) (w 0x24160d7823e8dd3 0xdfa483c8e10f59 0x1fac359490984be 0x112c0ba856e9217)) (q (w 0x233e2d188ce921b 0x902487c5511091 0x20f4420891183de 0x245633b86349227) (w 0x1e043d6837f0ade 0x1f4438c49178e7a 0x246617882d28e33 0x132248dc33306f1))) (q (q (w 0x89c353491d8b3a 0x13f4345491f844a 0x248e22b857e9243 0x214a371c6e30fa9) (w 0x1e12492c84306c2 0x1d163a289278f0e 0x1fa43b0c7b50ec1 0xe2a494c6b30852)) (q (w 0x118c2bf492b8502 0x21243638842925b 0x1d8e3c38762925f 0x1b6c39149318e2a) (w 0x1f5c3ec873e8db7 0x1cfe3f187748e47 0xd840b147758f02 0x1b7c39a49338a86))))) (q (q (q (q (w 0x24d63ec872e8e6b 0x1f5239ac7350ef5 0x62449949378e7e 0x1bb43d586fe9267) (w 0xda206cc0d90336 0x1bb61c3838b0452 0x1c0c1c686d70ea5 0x14ec22883949273)) (q (w 0x24ee2bd857f0a7e 0x15f23f3c7e70d65 0x14041ca853f089a 0xe5249ec93b0a0e) (w 0x213249fc53f0a76 0x13c446f494183de 0x250e14c883e91bf 0x1c4a3a2c74506f9))) (q (q (w 0x1c09f49458dba 0x11341ca413f8282 0x251e2ac88448283 0x1daa36fc6df0e4d) (w 0x1f8c3b3476b8f9a 0x1a924a4c7c70ecf 0x252e1ca866d0826 0x1acc38987b50fd1)) (q (w 0x1c5a4a6c2430e27 0x1dac3af47178dc2 0x254621484b9129f 0xe224a5c94b0af9) (w 0x25561af895384d6 0x21424abc1c305c9 0xa6416c495989aa 0x25763b3878092b7)))) (q (q (q (w 0x1a1a4afc7d90fad 0xbc4459496189fa 0x68a4b1c865110e 0x9ac0d1496584de) (w 0x25a63a5838c92cf 0x1b5e0cd86d70e05 0x1b6636c87bd0c9d 0xc82381c26f12cd)) (q (w 0x259e1a483850446 0xc824b5c34d0645 0xc924b6c32300be 0x9d41c2496f869a) (w 0x240e481819a92e3 0x24fa4b9c2990621 0x1f643bb497588c6 0x214a4bcc76912ef))) (q (q (w 0x1b04428497b8d6a 0x11742bc497d9086 0x19942dd893f072a 0x14624bfc6870d16) (w 0x1ad4459498188fa 0x1afc42849838d72 0x1b0c45949859092 0x77c0d149878d7a)) (q (w 0x8a4343868b0592 0x262e13d83889313 0x14244c4498d86be 0x63c4c4c3870716) (w 0x129c0ab80e6931f 0xb0416f42c7858e 0xb1e05f82c69323 0x254642389511089)))))) (q (q (q (q (q (w 0x20ea4c9c557108d 0x1f824cac3330662 0x2366359837d11b2 0x168c2ca49978682) (w 0x266e2c1884c9333 0x39a4cec583115d 0x120c262499f8586 0xb1415649a189e2)) (q (w 0x1fae3c387ea9347 0x261c45886bf1189 0xd1c1508320930f 0x269e15382e0934b) (w 0x1b743d949a981f2 0x22d24d6c6351357 0xc4a4d7c8310a56 0xdfa4d8c33b03de))) (q (q (w 0x1f343df49b384ba 0x29a398c7310f7f 0x1eea4dac05500b6 0x195434c47e38fc6) (w 0x26e61da802c936f 0x26ee34c872306f5 0x1c82391c7230d31 0x1b8c3dd49bd8fb2)) (q (w 0x1eee3e3867e8dc7 0x1be44dfc7d10d91 0x7c44e0c19b0002 0x139c33e49c383d2) (w 0x271e32a8850938b 0x222a3dec7d90f79 0x214a4e4c8c105e2 0x1c341be49c7938e)))) (q (q (q (w 0x1b24000470d8482 0x88c1c246c98d96 0x272e10683490d97 0x257c3d742118422) (w 0x273632a864e8f5f 0x19fa4e7c299061d 0x1c3a38fc2d70e3e 0x1cbe39789d18fb2)) (q (w 0xe124e9c29905a9 0x67c14089d586d2 0x7bc42e49d7833a 0x1b8439b485d90fe) (w 0x1cde17b89c48dc3 0x1f524e2c1af0b2d 0x14d434a472d8e5a 0x112c130863493b3))) (q (q (w 0x27762d1867e93b7 0x1d0a3adc8f90eb5 0xdfc36ec7b30dba 0x194c19586a88e87) (w 0x23e622586348f67 0x17c435249df8b46 0x278e178884293c3 0x1aa24f2c4a10cd9)) (q (w 0x27a628f89e78ca6 0x1ccc3d1c7b50f45 0x1aac16486a48f6b 0x27b6162866c93d7) (w 0x1aac35282c90cd9 0x27c60f785d493df 0x1e7a3dac7b50625 0x190430049f38fb2))))) (q (q (q (q (w 0x27d62ee86aa8c83 0x9024fbc6e1061d 0x27443cf4907920e 0x274625286aa8f3f) (w 0x1d624fcc5a10b21 0x195444f47598fa2 0x27f622b857893f7 0x201a4ffc34d0d51)) (q (w 0x97c42dc85b04ba 0x1fd442d4a01846a 0x277635889dc90b7 0xe52501c5df0d35) (w 0x132c26283ad09da 0x13141e783ba940b 0xeb42644a078996 0x142444a0989e6))) (q (q (w 0x28362ef86329417 0x20aa3cac7cd0f29 0x127c1ca47cd8676 0x284606284c4941f) (w 0xfda509c4a10729 0x13cc1ca4a1580c2 0xed42654a1789da 0x286e28283949433)) (q (w 0xb923bbc9bd0eed 0x183c2c349bd851e 0x136c33e4a1d8bb6 0x6741454a1f8caa) (w 0x160c445428b851a 0x1684345428d9112 0x288e24c84889443 0x502512c1df0d15)))) (q (q (q (w 0x2514120414188a2 0x28a6128838a944f 0xe2a515c42d0981 0x28b60cf81a10512) (w 0xe3400089bf0e95 0x131424c857a8e97 0x28be0668488937f 0xe52518c4630729)) (q (w 0x125c2444a3387ae 0x28de26584c9146b 0x10442bd4a39804a 0x18043524a3b8afe) (w 0x15f4473857a947b 0x29061a48324947f 0xe1a49cc9390335 0x15ea521c38b0452))) (q (q (w 0x1a92522c57d07aa 0x18dc1ca8a478942 0x77c1444a4988ba 0x1ff412e88569497) (w 0x1a0a42bc85b0c16 0xf41ca485b8b82 0x29361e783b8807b 0x15323a2c7450ad5)) (q (w 0x15ba2a5c54b0726 0x1e1c3db454d8896 0x104420c80aa8f6f 0x293e15182e08833) (w 0x29460c8845f0af9 0x23ae35988eb0cf9 0x23b42b54a538caa 0x295e4bb87e494ab))))))) (q (q (q (q (q (q (w 0x149452cc6b30a2e 0xb5252dc5510d72 0x11f414c85190eee 0xf941f5874a8eef) (w 0xfae27a84c487cb 0x15e42bd818708d9 0x180a52ec3930722 0xc343284603882e)) (q (w 0x177c2e8430d8bae 0x12e44ae856e94bf 0x29860c0838692bb 0x11d623f84750e95) (w 0x11fe28385010729 0x28c250dc4ff1435 0xb241904a3188ba 0xecc2654a63858a))) (q (q (w 0x1e163db878494cb 0xb5436fc6df0edd 0x299e21e862e8f6f 0x15ba534c52714a9) (w 0x9fc1c54a6b8872 0x29be0eb81c894db 0x1dba538c361070d 0x1aca3f5c6b30fd6)) (q (w 0x14d452a4a738fca 0x29de0de82e294eb 0x298253cc52514a9 0x1f643f24a7b8696) (w 0x1a543ebc6b30fae 0x1d4e3a9838c8fcb 0x1a5a53ec36114c1 0x63c49e4a7f8faa)))) (q (q (q (w 0x1f8447485669503 0x1dbe3c3876e8fc3 0xc54474c6e10fd9 0x1d243944a838d66) (w 0x1acc16a87ed0e53 0x2a1e07782f7150b 0x2a2626080290989 0xe1a545c33b0621)) (q (w 0x1d6c3174a8d831e 0x13023adc43d10aa 0x1302547ca890776 0x10f43194a91899a) (w 0x2a5627a86869527 0x238a54bc4f50af1 0x9c0e44a9991ee 0x15e254dc2df05c2))) (q (q (w 0x2a761ca84170826 0x164247dc8fb0d65 0x3241704a9f8b46 0x1d3e3a7838c9543) (w 0x2a8e31787af0d29 0xe32552c1db0b85 0x87c48047518ea2 0x1f863f086b2954f)) (q (w 0x1aca3bdc7870ef5 0x384255478791d2 0x1e1e3c383108957 0x23a63598a570a31) (w 0x295e2be849f0afd 0x2152554c39f0849 0xecc2604855873e 0x2ab6177837e9557))))) (q (q (q (q (w 0x238a4cfc0c3133d 0x3ec4d048e38d7a 0x1cde35f87369343 0x29da42bc36d10ad) (w 0x1b0c4864a7781fa 0x1536361854c921b 0x1d6a52ec53d14b9 0x154c4ae475b8d86)) (q (w 0x29262b88a4892bb 0x29e23a2c6c70e89 0x1aec4cb4a798aa2 0x245e3608916932f) (w 0x24a8c94712a1 0x1b5400046d38da6 0x1b3636680008dab 0x2367c6cf0001))) (q (q (w 0x1b9400c40018da2 0x2f637580bc8033 0x66a368c6f90335 0x1bf40cd46e58df6) (w 0x1be637f819a8dd7 0xafa0cdc7010335 0x1d341c642bf8e3a 0x1bee3f686b2871b)) (q (w 0x2f2359c7e90d65 0x1f6415f40bd8fb2 0x1bc63a486f0857f 0x1e2a00cc7490031) (w 0x1f443aa46fd8fa2 0x1c063e887048dff 0x1b32382c7d10e0d 0x1f4c37246cd8fa6)))) (q (q (q (w 0xe363e9838c8dcb 0x1baa367c7c50d9d 0x1f143a746eb8f8a 0x63d580008e0f) (w 0x1b4a37cc7ab0df1 0x1dfc3a846d38efe 0x1bde39d86f68e3b 0x1b5238dc73b0e35)) (q (w 0x126c4f646d58e76 0x190620986408e77 0x233a3a4c6bb1235 0x118c524474d8d7a) (w 0x1d4635c8a788e9f 0x2aa23aac5570eed 0x4cc545477787d2 0x1a5c1b7867a8eff))) (q (q (w 0x26ac4af87c70c62 0x1e2e3598a7311ca 0xdea3d5c01d0391 0xf1c49c47c58662) (w 0x16a42d58938878f 0x1f4602f820c8b53 0xc8c3e9c05f0279 0xc8c112820c8fb3)) (q (w 0x89600380cd0652 0x18ca3f4c8e50e79 0x1b7431947ed91f6 0x19f44a484b6919f) (w 0x25264a7842a9237 0x253e354822f0c01 0x146a4f6c33f0dad 0x14ac099869b126e)))))) (q (q (q (q (q (w 0xd741c44a498676 0x2a2e3f4837e94f3 0x1e3a243c0c9090d 0x61c2be4aa98daa) (w 0x2ac62a0845f155f 0x1a5a467c8cf06f9 0x1cf41be47af8f5e 0x2ad6128837c9567)) (q (w 0x1d061bf87410cfd 0x1aaa55bc27b0345 0x177c3f64ab9869a 0x40c08280088fdb) (w 0x2af60eb82de9577 0x1a6255fc32b0711 0x24dc28c4ac18fae 0x246e077891a926f))) (q (q (w 0x1a62561c7e906f5 0x24de19d8133126e 0x1a52562c5df0fc9 0x257c28b864b0b96) (w 0x2b1e09988e88b97 0x1a643bf86470a31 0x1f5449a89771593 0x4cc19d88e514e6)) (q (w 0x2b3624d86a89597 0x12da567c3570d51 0xbdc48d4ad181de 0x2b4e329864a9237) (w 0x161256ac7bd0c95 0x14ac3914aa99552 0x17443d1876c8e47 0xfa41cf8583096a)))) (q (q (q (w 0x14ac49b476d88fa 0x17ac2f48938926f 0xe2c12886348bd7 0x8a41444ad78ce6) (w 0x19fa56cc38b070e 0x19e43d687c715ae 0xcac1c34ad78f8e 0x9ec1a4838895b7)) (q (w 0x24a61cf892895bb 0x18ba56fc8fb0c5d 0x253c3524ae18bbe 0x1a1a571c665129f) (w 0x2b9e34c8ae58ca6 0x2362565c52b1595 0x4cc5644ae98666 0x1b7431a4ac98a56))) (q (q (w 0x33c55046dd86fe 0x2bae16486aa9543 0x4b4576c28f0645 0x2bc63df877895df) (w 0x132a579c3970995 0xfa452c4af58912 0xeae00883aa94b3 0xe523f0c43d0fc1)) (q (w 0x1ea257bc5450a8e 0x127c5234af98dae 0xdea57dc9ef148f 0x177c34a4afd82ee) (w 0xe5c23984c095ff 0x2c0e06484889603 0xe22582c4c90982 0x2c261b08b07850a))))) (q (q (q (q (w 0xeae21383ab0849 0x1092585c1010991 0x1b52586c40307fe 0x10a42128049001a) (w 0xb46168829e961f 0x1612588c3630345 0xd640d1478d8f1a 0x2c56142838a9627)) (q (w 0x101c5534b17830a 0x2a9e2d1862f0c6a 0x2c6620383ff0ba1 0x2bfa58dc6d70f39) (w 0x3a425b4aff8caa 0xca41aa820c963b 0x2c8616082aa963f 0xdfa591c329064a))) (q (q (w 0x4ec1924b258e7a 0x15f2594c207164f 0xe7c25a4b2b9462 0x8960678224965b) (w 0x2cbe19182230fa1 0x17ac180826506f1 0x1a6c34c86610cbe 0x4a4163812a8cbf)) (q (w 0x80419242c7870e 0x13b42bd46618692 0xf345824b319656 0xec45824b338722) (w 0x11cc3274b358722 0x39a59cc28f166f 0x39e094812b017e 0x7de375870903ed)))) (q (q (q (w 0x10f4375c8ed0ad9 0x2cee2fb86a491db 0xe5259ec4cd0d0d 0xe52277c4f909de) (w 0x2332281c50b0a06 0x1a2a466c49f0822 0x19bc3434b3f8b76 0x2d0e199837a9683)) (q (w 0x2d16264859b05c5 0xdf25a3c1010d16 0xd843554b498666 0x199c3424b4b8bba) (w 0x17d41aa86aa969b 0x199c1a886a8969f 0xc9406582aa96a3 0x1c140fa4b538642))) (q (q (w 0x1efc3254b558da2 0x2d662c18b578fce 0x1a2a5adc2c90cdd 0xe40944b5d8b72) (w 0x170c0cf866e96bf 0x2d8e1f185da96c3 0x2d961b183650345 0x1fac596c47d1659)) (q (w 0x2d9e13e86428fd7 0x2b825b4c22f0d51 0x1cc0534ae1887a 0x2db62fc86a696d7) (w 0x2b225b7c3490709 0x160c2c84ac98676 0x2dce332868696e3 0x23c5bac08b0011)))))))) (q (q (q (q (q (q (q (w 0x25a43ac83ee811f 0x16f42da81c887df 0x2dde2fa86a68eb3 0xe52568c4d715a1) (w 0xa443264ae395c6 0x541d44b798cb6 0x27ba1d4c4b7096a 0x2df61ca8b7b8be6)) (q (w 0x2dfe1c883ad1609 0x1d5a068c0dd01a1 0xd6c0d140dd871a 0xe442a4475786be) (w 0x98c13286d69703 0x16ac0d585929707 0x2e16167867a8b57 0xe142d082510c61))) (q (q (w 0x6141c34b878d0a 0x2e2e2058a0e9713 0x14325c6c34d070d 0x15ba5c7c38f0726) (w 0x16425c8c62f0f0a 0x7cc2eb4b938792 0x3340628a6483e7 0xe4c2fb89ee94cb)) (q (w 0x2e5e21988ee972b 0xdfa5ccc3930c01 0x1cf42b7867f0c5a 0x1f9c47289270f96) (w 0x1e1431a467f9216 0x2e6e225854d0f0b 0x12d25cec47d096d 0x24fc5be4b9f88fa)))) (q (q (q (w 0x2e8614782de96fb 0x1c6e14f871b0ea5 0x199c3434ba3856e 0x15f4282893e974b) (w 0x2b543b44ba78afe 0x2ea6370831295ab 0x286a3aac0ef0ea9 0x8b43534bab889a)) (q (w 0xe1c2528b5a975b 0x9441c24baf8d0e 0x2ece250866e9763 0xd0c49c4bb58d0a) (w 0xf6c0ef85c68687 0x2ede09985188b8f 0x225dcc9630cf5 0x13225ddc0270192))) (q (q (w 0x1c140fc4bbd876a 0x80c1924bbf8da2 0xaec05a80d89783 0x74410e81110926) (w 0xdf40a581490a32 0x1d1c378873f06f6 0x2d619887890f02 0x3662d685af0bd5)) (q (w 0x44617d833d06f5 0x87612982590da1 0xaee2a0853d0729 0x124e19682f906f5) (w 0x1cfe12982590335 0x2f0e19282c10651 0x2ace47283311565 0x121a5e2c2c10d51))))) (q (q (q (q (w 0x25245964487892e 0x11642be4949873e 0x2f261ac8386978f 0x2f2e1ab813902b9) (w 0x1d025e6c35d1625 0x58a3a0c25f0b46 0x68a060c15f0182 0x2f461a48bcf868e)) (q (w 0x2f4e19280cb0641 0xbbc4b184fd1031 0x2f5e0b7882497ab 0xcec4d8872d1405) (w 0x2f661a088249363 0x1a1a5edc2990c99 0x1a225b0c68b16c2 0xb141554bdd8ca6))) (q (q (w 0x13045dd84c897bf 0x164c11b85d29777 0x26ac3cb87a30c62 0x1c5c1204be18d62) (w 0x28340f7890697c7 0x2f960638008920f 0xb4a5f3c2171381 0x1cbc1894be98532)) (q (w 0x2fae0f788ae8e5f 0x2fb6198816d06f9 0x13225eacbd510c9 0xed61da8a19092e) (w 0x17525f5cbeb10ed 0x2fbe120879f8f3e 0x7240cf82ad05c1 0x105c2a44bf185c6)))) (q (q (q (w 0x192a5f9c6a90d4e 0x9843fc4bf58b06 0x2fe614c864e97ef 0x168432987af0c61) (w 0x1b423d7c68b0d0e 0x3741d34bfb8e0a 0x2ff638b823e81bb 0x2dba556c25f1559)) (q (w 0xf442644bff84f6 0x8dc1874c0187b6 0x204121423785a6 0x2d6e3508b5a9807) (w 0x2d22602c6550cf5 0x2c7c1914c0784ba 0xc3c0d28ba0963f 0x2e8638b86e1047e))) (q (q (w 0x30262bf853d0281 0x2e9a605c5fb0d55 0x6944de4c0d9756 0x27e64fc8682937b) (w 0x2702607c2c10559 0x522033c06500ce 0x1932098c13101a6 0x2043f94c118b06)) (q (w 0x10a260ac8451827 0x110431a4c17873e 0x1b0c21e8b909833 0x306e29a856a9723) (w 0x2114424839f0eb5 0x1d6e423884f1096 0x299a60ec43d084d 0x27dc37d4a678d86)))))) (q (q (q (q (q (w 0x1c2a60fc33313ef 0x30860fa870b8da6 0x308e2ee851f1571 0x19b2612c2ab063d) (w 0x309e35586a7094a 0x2d4a49bc47d126d 0x27443364c2986aa 0xde01b812293a3)) (q (w 0x83420b860d0c01 0x30ae48f86a90d4e 0x89c300860d0419 0x30ac1c984a50d56) (w 0x167c30785889857 0xeec1c88488985b 0x27443354c2f8992 0x10fc225889a8cd7))) (q (q (w 0x1494293883a93a3 0x30be51a8c2e9863 0xb8a619c0cf0559 0xfa42124c358382) (w 0xb960e082e4986f 0x202a61cc4830729 0x31c6124c3b8caa 0x160c4334c3d863e)) (q (w 0x31061a38386987f 0x2522621c4170c01 0xe442a74c4587d2 0x30c44d7454f871e) (w 0x30c62a78a44935f 0x1aa2623c5df1099 0x41a621c6a71886 0x22624c4c51512)))) (q (q (q (w 0x31360468c4b8112 0x9c40dd808d049d 0x117c2328394989f 0x104449f854898a3) (w 0x2a92629c4a515ee 0x3156342868707b6 0x12841c88aa50d15 0xf1a250cc550cde)) (q (w 0x86c0e882b90806 0x18c434b86950c5e 0xe3c238421b8d6e 0x243c47243c788de) (w 0x10f42b6446f8e7a 0x315e2d1863088e3 0xa0c0d14c5984be 0xec0914c5b84fa))) (q (q (w 0xacc05b82d098bb 0x317e1a6838485a3 0x2782630c6ff0da1 0x190a575c5f115d6) (w 0x314c3554c638b76 0x11f44234c538d4e 0x25dc28b84730982 0x30541f484270eba)) (q (w 0x1834303883d109a 0x119c1e683d50866 0x114c4228463121e 0x31962fc86ab0a3e) (w 0x305412e81ef0e19 0x181c363883d109a 0x2094421816f0c1a 0xd541b2835f1082))))) (q (q (q (q (w 0x21242298c650656 0x114e23387f308c6 0x7bc231c6071099 0xcac42486c70e1a) (w 0x20940b683551082 0x1fcc12e8c1506ca 0x114c629835f1086 0x251c472470d8bf2)) (q (w 0x19944be8bed0e7a 0x1c3449f8a310d4a 0x1fcc1aa884104ba 0xd7c4218365104a) (w 0x1c362fc845318a6 0x1c345f6c60d1079 0x249c293856c8e1b 0x2d452a4c659216))) (q (q (w 0x2d629381330ada 0x115c48788490d8e 0x10cc3f9816d0e1a 0x21044218365104a) (w 0x114c629835f06aa 0x5c405a470d8bf2 0x11a448788490d8e 0x210441288430e1a)) (q (w 0x314c1aa836506be 0x2d62fc843308a6 0x114e32186090b89 0x171633383510d4d) (w 0x15742a4849f0d0d 0x24fc424470d828a 0x16ec57b88250e1a 0x2d4420b86670d0a)))) (q (q (q (w 0x1db4422470d8b8a 0x24fc282868a8edb 0x16f43454c678b7a 0x10fc36388ee98d3) (w 0x21143f9884302f2 0x190c3058c5b0502 0x133446686850d3a 0x212448785bd18d2)) (q (w 0x28c42bc4c6798ce 0x11be2ae846e98d7 0xdf41288b970c85 0xcac1ab882502e2) (w 0x1b1c2ae890f0d56 0x182c3b6884a972f 0x211c42684cd0c12 0x17c43b6c5f709de))) (q (q (w 0x11bc5cb4c6d8bba 0x157448784cd18da 0x11be2de8c670d8e 0x210c5cbc28118bd) (w 0x64c5d3446f88de 0x1aac55c8c5b06ae 0x142422e85f70c86 0x16f423788491436)) (q (w 0x68c2de868b18ce 0x11f4328445d8e1a 0x1c362f886a688df 0x31a66348ba50345) (w 0x31b650d893f1675 0x31be363817114a9 0xd6c41288430a4e 0x24e2638c6af06c6))))))) (q (q (q (q (q (q (w 0x16440f582ff073a 0x1cf43cb85d306f6 0x1acc52a840313e6 0x1b1c4778a7311ca) (w 0x266c412884302d2 0x1aa4195836306b6 0xe54423880f091a 0x17742fb84ef0a06)) (q (w 0xac42d084cd18e2 0x16ec6368849121e 0x212c34089e1109a 0x31bc42141eb8b6a) (w 0xe542fb86a706b6 0x147c57b849f104a 0x31b4487884903d6 0x16f42dd86810346))) (q (q (w 0x31a4266845d1082 0x2d3463381a283d7 0x17743b649e183d6 0x182c4a386070c86) (w 0xa6416f883e8edb 0x1c3c49a830f051e 0x1aac60a832b0482 0x94431c8c5b03ae)) (q (w 0x182c41e81ef0eda 0x2104303884d0c1a 0x311662288468edb 0x210c49281950715) (w 0x203c0ba88ef0d8e 0x1fcc60a8c4509fa 0x2124425839508c2 0x20f44228947109a)))) (q (q (q (w 0x18dc31f8c53148e 0x182c303874f0c12 0x1db421983d50c1a 0x133422e868d0346) (w 0x2d344f081eb18d2 0x266c42541eb83d6 0x18de1f4851a88bb 0x2b0231fc4670729)) (q (w 0x141dd476d8ca6 0x2b7a492c489160a 0x174a4f0c6b70bbe 0x24c41214adf83de) (w 0x246e26d891a9263 0x50a622c5b70729 0x1a2c4284c6780c2 0x31b626684d518d3))) (q (q (w 0x260c45a86bf1191 0x2bdc1b286ae9307 0x182c30a85c298df 0x160c47a86b298e3) (w 0x21fc26d881091eb 0x135426d881898e7 0x208426b88b298eb 0x139c40b4c7798ea)) (q (w 0x139c40748179142 0x31ee137838a98f3 0x11b2619c2c51865 0x22a263ec3910726) (w 0x230a63bcc77102e 0xb1416f4c7f87d2 0x320e3d6862e9903 0x2a3a371c6e30d2d))))) (q (q (q (q (w 0x2072642c4c107a2 0xe12643c8af09ae 0x322e1358c8986be 0xab2646c49b0911) (w 0x323e17182df018e 0xe4c29d86010d5d 0x2c06580851c9923 0x24b2649c101108d)) (q (w 0x2ada64ac38f08fe 0x11a460a4c978502 0xf443454c9988ae 0xe7c4ae4c9b8982) (w 0x13343458c7692bb 0xc941018be4993b 0xd2c1c34c9f8646 0x1fcc0bc88489943))) (q (q (w 0x147c4fa86329947 0x10f447287e10f5a 0x329613f81a293eb 0x13b40a04ca784f2) (w 0x285c2bf4ca98afa 0x32b606f812a9957 0x121a320c22d0c81 0x12945ad4487897a)) (q (w 0x288e0668a2296b7 0x2f22657cca31085 0x62c5364cb18302 0x205e63a88169967) (w 0x28325a4c6bb1691 0x1ad44db4a0d8d6e 0x280e35b8a02936f 0xb925cec5571739)))) (q (q (q (w 0x15643bb42e5820a 0x2cce1ea8b328eef 0x442596c5591659 0xdb45ea41118d6a) (w 0x2e462aa8b9097ab 0x3162238c6c308e1 0x1b1c57e4c598d7a 0x31d627c8c9a95fb)) (q (w 0x1faa570c6c315c1 0x1adc4d847eb8ab2 0x2a6635e8a989363 0x2a8a529c6b514a5) (w 0x1b0c3f04aa38d6e 0x26ee35d89ba8fc3 0x1e2a56bc6bd15ad 0x1adc3d7478b8d6a))) (q (q (w 0x27d62aa89f48f5f 0x25e04b80030131 0x2e7a04cc55315a1 0x13e45bf45578aae) (w 0x2e7e2aa8c1c95a3 0x2bfa238c55508e1 0x1aec6034aff8d7a 0x2ab63628aac980f)) (q (w 0x29623f0c5550fc1 0x156c4a44a598ab2 0x2ba635d8ae89293 0x1d0260ec6bb183d) (w 0x1adc48347418d8a 0x2a9e35e8aa6920f 0x18024fac6c313e9 0x2042144c1f844e)))))) (q (q (q (q (q (w 0x154e2a9839f087e 0x26da4ddc3411375 0x88449c4c9b8a56 0x32de2c18592996b) (w 0x202a65cc35b0709 0x165265dc89f087e 0x140e44cbd873e 0x2cb44234cbf855a)) (q (w 0x1e0c4af8a029983 0x330e0e18c548f07 0xb8c16f80c7181d 0x33160cf8c8e981f) (w 0x2124663c1910fe5 0x332e21e84411993 0x333645e85a31191 0xe4c24c846d0af1))) (q (q (w 0x149c4124ccf8722 0x334e32b875299a3 0x16c266ac1bf191d 0x75c64745b19636) (w 0x3366164868499af 0x336e40084411129 0x337634282c505c1 0x337e3c087671739)) (q (w 0x16842d1868510a1 0x338e19d89b699c3 0x1aa2672cb9d108d 0x339e1ad83870aea) (w 0x33a645b85a31181 0x1472675cb9d1141 0x19544554ced87d2 0x33c61f485d699df)))) (q (q (q (w 0x4f2679c49b0989 0xfdc2184cf5800a 0x2ed65da868a99ef 0xc8a67cc0c50645) (w 0xd1c0d089a50fa2 0x3140e482dc99f7 0x17c455c42dd800a 0x33fe140838499fb)) (q (w 0x203a680c10105c1 0x17e43554d039926 0x341e0c288249a0b 0x34262fc866b16d9) (w 0x68a685c191070d 0x9ac5b74d0d8542 0x344624d866e9a1f 0x20e2689c655118d))) (q (q (w 0x91c1c24d158a56 0x1ce268bc347134a 0x9bc1c247398df2 0xc94030813c9a33) (w 0x160c54f4d1b97a6 0x347e2528b609a3b 0x11c2690c5a30cf5 0xd1c65247838f06)) (q (w 0x348e1c3838b0692 0x210c0b2816f0fe6 0xd4c6864d2582e2 0x2872693c329064a) (w 0x9fc6864d2987c6 0x34341704d2b84f2 0x1d4a0dec027037a 0xfa44264d2d9706))))) (q (q (q (q (w 0x34c604680089a5f 0x1932699c3e914bd 0x14ac4124d359336 0x1cec51186a89a6f) (w 0x132c1e78a0e9a73 0x4ec00443cf898a 0x34f64128d3b8272 0x19b269fc4db1739)) (q (w 0x35066218c271732 0xb8a6a1c45d0c99 0x1a2a011c0230042 0x4221ebc3d707aa) (w 0x19ba6a2c4f50a12 0xa9c1904d478542 0x352e080880e9a93 0x35366a0822d184d))) (q (q (w 0x2e726a7c2610fe5 0x40c1704d518ede 0x355616e813c9aa7 0xb8417181bf1a19) (w 0x356618b83849aaf 0x35026adc18b1a45 0x1f5c4db4d5d8542 0x357e29587d78d6a)) (q (w 0x35864cd85a30b25 0x20926b1c5bd1769 0x2112692c34b1a4a 0x1f5c4284d65873e) (w 0x35a6308884c9acf 0x1a1a6b5c6b914a9 0x1ae46b584cd0eda 0x243c1958d251ace)))) (q (q (q (w 0xd3442988490a6a 0xb1a3b6c34b104a 0x63c1c5857b03ba 0x36426c86789a4b) (w 0xe2a6b3c6b50bd6 0x3bc38f4d6b831e 0x193238fc2f709b6 0xd4419146e38dc6)) (q (w 0x242c3b1842a9adb 0x35c60fd8bd29adf 0x35ce44b81af10c5 0x7aa6bac2a305bd) (w 0x24426bbc38504f6 0x7aa3cfc1ef0f3e 0x22526bbcd7706be 0x24fc2bd4d7987d2))) (q (q (w 0x35f61a683209af7 0x21a26bfc34d0d4d 0x13126c0c85f03de 0x1afc3754d8381d2) (w 0x361e35f88ee9b0b 0xe1a6c4c1331049 0x250411f4d8b86b6 0x36365fe86fa9283)) (q (w 0x2f9a6c7c6b70d65 0x2f9e121823f008e 0x1d0e12f874318b1 0xb626c8c25f06f9) (w 0x106c3024297852e 0x2fe623e8bf89b27 0x223259ec6531679 0xa1a500ca010fea))))))))) (q (q (q (q (q (q (q (q (w 0xa1e05680a903ba 0xe22545c2f11515 0x31c2624d9584e6 0x366613c83889b2f) (w 0x366e35b84410fd9 0x3676118822d0159 0x1c7247bc8f70cf5 0xc0c57e4d9f8a5a)) (q (w 0x368632a869695fb 0x2a624f6c33d13d9 0x11c0fc4da38caa 0x9b413881a29b4b) (w 0x14c429687529b4f 0x8fc6d282429b53 0x29ae2718a6a9b4b 0xb8a6cfc5311b3d))) (q (q (w 0x36820e2c1c501fa 0x3c0db4da18bbe 0x6d20dbc23f0482 0xbac36b41b58026) (w 0x4e400442f585ea 0x18c433986969b57 0x36be03581589b5b 0xc8a6d8c6910c99)) (q (w 0x1a443184db38272 0x1c040db4db58cf6 0xc042f541b78da2 0x101e20389009b6f) (w 0x174a480cd75191d 0x14942b64d758f46 0x36ee2da86849b73 0x1bea6dec5090d0d)))) (q (q (q (w 0x11642bf4ba99752 0x15ec29e8c509b7f 0x3706558847f0afe 0x146a6e1c2691831) (w 0x68a6e2c69b0b9a 0x277c3ff4dc786ba 0x277e0c0838a8fff 0x277e4ef8cb10e05)) (q (w 0x36e26e4c1a5049d 0x15fa6dcc6b70896 0x113423f4dcb98a2 0x34b62218d2c9b9b) (w 0x286a6e7c1410af1 0x123c3314dd18bee 0x1c0638086d08cc7 0x15ea59bc653166d))) (q (q (w 0x58a6e9cb2b09fe 0x14046284dd58946 0x1e1a6ebc57b0afa 0x1af46904dd98532) (w 0x377622586ea9bb7 0x16ca6efc25f15d1 0x37862c98597078a 0x1a626f1c5df0c61)) (q (w 0x7bc4fb4de58a4a 0x50450d857e93ef 0x286a6f3c53d0a82 0x37a62be857f0a82) (w 0x198e32686630ca1 0x1b5c37e87c30b0a 0x4d436946fd8da2 0x79c11f4deb826e))))) (q (q (q (q (w 0x2abe2348aae9bdb 0x15e26f7c191178d 0x1dcc2754df1899a 0x118431f438d871a) (w 0x18fe0f7830e89d7 0x1dce62a82c50941 0x1baa6f9c5830ca1 0xf6c3434df58a3e)) (q (w 0x37de5a686670b86 0x1aa23f4c7e91211 0x17ba6fcc32b0a3e 0x10042f74af995f2) (w 0x37f612f88d89bf7 0x23626ffc3e30861 0x168c47e4e018656 0x29cc4f985d69c07))) (q (q (w 0x6e46474e058b06 0x1b5c3ce8de09c0f 0x133451086349c13 0x10f447289f50f5a) (w 0x382e0d08c8e93eb 0x323a4f8c3e913e1 0x286c2bd4e0d834a 0x3846232893e9c1f)) (q (w 0x37a26ebc18d1bad 0x2442709c53d1462 0x2a6a397c1ef0e5e 0x1d5a70ac5b504ea) (w 0x385e1c3838b04fe 0x214a70cc47d1399 0xd4c0d14e1b8a4a 0x11f43274e1d869e)))) (q (q (q (w 0x38863a888529c3f 0x2e72593c203164d 0x4ec6934e2381d2 0x380670083229c4b) (w 0xd1255acab50155 0xe7c4e243458e72 0x389e01c81268e73 0x102714c5c10d15)) (q (w 0x10f440343df87be 0x213a3fec9d10ffa 0x16e40d149d19bba 0x38ae2528d469bbb) (w 0x26ca716cb5b0d0d 0x22c24d9c8e50e7a 0xf6c2874e2f8d6e 0x38c63438685093e))) (q (q (w 0x203a560c5251581 0x29a44124e3381de 0x38de2e083949c6b 0x253271cc44b11f9) (w 0x279c327494d835e 0x135453449e78a3e 0x6bc1cf88f49c77 0x38fe21e88ee9c7b)) (q (w 0x2ff43c44e41909e 0xbc45614bfd834a 0x390e53182aa9587 0x210a549c25f1525) (w 0x1e142384e4584be 0x12a44cf4785887a 0x392602c813c9c8f 0x14be299852f0ea5)))))) (q (q (q (q (q (w 0x392e1928bd30279 0x2b0e41f8ac310a1 0x24c60d78931182d 0x39364b9873117f1) (w 0xb8a682c3651a09 0x39461218e4f834a 0x2a6a729c5b50d15 0x1cc0af4e559a1a)) (q (w 0x33d60018cf49caf 0x39660d18d0d1ad9 0x4aa72dc2c50345 0x140a14e479c8e) (w 0x1d40ad4e5d8006 0x395e1b28e569cbf 0x319a730c5030255 0x56a060c41d0182))) (q (q (w 0x37c0904c6781c2 0x39960ed8c8e9cc7 0x2302733c1d905c5 0x1c4c122485d90ba) (w 0x1b0412f8a8a9cd3 0x36ce1538db29cd7 0x2bda736c0d90c69 0x39be092812107ba)) (q (w 0x37f2738c06b0151 0x3040af4dfd8d8a 0x35e66bc88ae8183 0x21e04386cd0dcd) (w 0x1b360b881790fe1 0x32f2373c1af1095 0x149445e4cbd835e 0x22642ef889a9ce7)))) (q (q (q (w 0x39de14c846e9ceb 0x1eaa73cc1711059 0x149446141d983b2 0x29c03580088f57) (w 0x8de14c82369cf7 0x29a73ec9f11099 0x1b608d850300da 0xc8a733ce670251)) (q (w 0x1ec2184e7f819a 0x3a0e11181a29d03 0x1cc632887310629 0x213a742c1af196d) (w 0xd7c6844e878d86 0x33c2745c1a31d13 0x1ae44294e8d8b06 0x35dc4604e8f9092))) (q (q (w 0x68a748c8c3117e 0x310a4c5c7571316 0x213a749c1a106b6 0x1c5c1218d4f9a9e) (w 0x3a5e0c583889d2b 0x3a6636186b9118d 0x3a6e43e81ef117d 0xa2274ecd8b0345)) (q (w 0x2c5274fc19f0342 0x2f5c3f94ea18316 0x3a8e506885297af 0xe125fbcbf710f9) (w 0x8a40d14ea58eda 0x214426a8b9a9d4f 0x353c42787f3108e 0x371e6588dc69d53))))) (q (q (q (q (w 0x2982755c44b11dd 0x77c5da4ead979a 0x3ac613d83849d5f 0x1fca759c177101d) (w 0x5ac4124eab9d56 0xa140ca416b901e 0x227275ac387070a 0x1fba75bc81509ce)) (q (w 0x3adc21f880909ce 0x232275bc56b0ada 0x32ea75cc82309ce 0x32ee2b7856b0a4a) (w 0x3ade75b85251d71 0x3aee41184d71155 0xe2a65dceb71975 0x3af613f8eb7830a))) (q (q (w 0x1dca757c19f1d5d 0x5d44074ebf9aae 0x1a62760c7f302eb 0x3b0e45588a919de) (w 0x5640af84a701c9 0x3b160c28d98894f 0x1f2c3f286210cf1 0xd845c446218fce)) (q (w 0x3a260d08e889713 0x3502763cd2b1535 0x3b261a68d0d19f6 0x2bac1c3814d1d69) (w 0x343419181a319f6 0x2bae1a68d771d12 0xb8c265802b140d 0xe1413f81949d13)))) (q (q (q (w 0x6740cf8369070e 0x3b2e20580629d6b 0x3ad2762c35d1d89 0xe1a75ac27f1d6e) (w 0x3b140c28eb79626 0x6541ac83849d9b 0x3b3e0d08ad90512 0x363266eccdd1769)) (q (w 0x294c4634ed183de 0x22040f788c29da7 0xb8c0158bf09dab 0x67c66a4ed79542) (w 0x3b665ff8e5499ab 0x2dba67dc2a119f5 0x231276dcd0d1a56 0xf6c5a04edd9da6))) (q (q (w 0xa845da85c30722 0x238a76fca9b1683 0x202447888071876 0x3b860cf8d629877) (w 0x2c12771c59b1609 0x3b961d98aab0936 0x3ac2773c3b30991 0x23943dd4eb186be)) (q (w 0x2bae5cb8aea8f77 0x2dda5cbcbad1885 0x168c3dd4b7786be 0x2a6c0eb8384975b) (w 0x19ac5bb4ee985be 0xab2335c35f0bea 0x76c0e48a9b000a 0x1a2c3438667191e))))))) (q (q (q (q (q (q (w 0x2794679866c96ef 0x10341af860099e7 0x27942188afb0d52 0x9fc7634eeb897e) (w 0x2d3c0a686609d8f 0x2a6c6958d0d032a 0xe141c3868b03be 0x75c6864661869a)) (q (w 0x3bb662f82e105c6 0x14d43f98b171049 0x214c4778a55087e 0x39064228e41108a) (w 0x3bbe1c38ebd1799 0x1f84472868f1905 0x320e21e85a31532 0x5ac0ba8eef0fe5))) (q (q (w 0x4347208ef182ca 0x2a6c6198a8e9c83 0x3bce2de85bb0b6a 0x1a1c77988ed109d) (w 0x211c27388510d16 0x8d472084cd09ae 0x61477748ed908a 0x3bd46a788fc9deb)) (q (w 0x214c4768535104a 0x3bcc427843d0b42 0x139c428868b0d0e 0x390426684d7108e) (w 0x4347788845046a 0x23f6772868691db 0x16846a78e390fe5 0x1334305884f0d16)))) (q (q (q (w 0x4344768ef11c42 0x170c6198c749c73 0x23f471c8eb51536 0x1a2c34388470c16) (w 0x3bc471084cd09ae 0x23b4086855d046a 0x21442738e2091db 0x2c5c3f948fd91da)) (q (w 0x43447e816b02ea 0x1a5c19c819a82eb 0x14b43ea8d9f0bd6 0x239418282fd088e) (w 0x271c5298d8714aa 0x213c42884e710a6 0x249c310856691fb 0x17ac31946219216))) (q (q (w 0x944310852d0ac6 0x19e45e685ad0706 0xbf43d687c719aa 0x271c52988e5060a) (w 0x213c42884e710a6 0x5d447e816502d6 0x14b6086884111da 0x14b442589c71531)) (q (w 0x21442738175109e 0x3054489417591da 0x323a296c2351a9e 0x1fcc767890d17fa) (w 0x4342ae82351a9e 0x2e2471a4621909e 0x7bc6bb8ef10c42 0x3354420860f109a))))) (q (q (q (q (w 0x323a476c10d02ea 0x211c33386651dc6 0x133426b868b0d0e 0x3342476c17511da) (w 0x112c3f988fd9712 0x2ddc26688ef14aa 0x35dc778884f11da 0x23b60ba810d046a)) (q (w 0x24360b28a7102d5 0x295430488fd0c41 0x214442081ef09ce 0x5d4307884d11da) (w 0x5d4086890d19aa 0x68c1ad86aa8c43 0x399432148fd9d62 0x177447e819f0502))) (q (q (w 0x181c426899b15be 0x2e8247ec84b1082 0x20940f38257066e 0xc1438e8b890336) (w 0x1eec32b86590fe6 0x168c54c854d088e 0x147c20188fd109e 0x5d46c38a550866)) (q (w 0x23943c086fb09ce 0x212c4208a7313e6 0x243447688510c42 0x1a520bac175021a) (w 0x95e32988531c36 0x26ac5708ee51089 0x213c2ef82570fba 0x1a2c34385a10b6a)))) (q (q (q (w 0x135c273884710a2 0x183c4268e21099a 0x32840b5425790a6 0x43412b833782ca) (w 0x3b8476c425782ea 0x3b7c0ef8ea48c43 0x139c428868b0c42 0x1d423eec55d099a)) (q (w 0x8d412b87dd066e 0x95e4298175021a 0xcde42289f51a99 0x944307861519f6) (w 0x2bac427834d18be 0x1574086817504ae 0x8b465247dd846a 0x112c55c8b510fe6))) (q (q (w 0x317c52a88ef0a3e 0x213c1a6838702ca 0x3552476c55d15d6 0x3b246be8323040e) (w 0x2e2413c827f1db6 0x21442d18b9b0fe6 0x59462f825111da 0x2bac427834d070e)) (q (w 0x1574086817504ae 0x23b63ee884b046a 0x2d5c638847318e9 0x266c30d81df0ca6) (w 0x2144330868b0d0e 0x133426b84e7108e 0x2bac3ee884b11da 0x4342ae823518be)))))) (q (q (q (q (q (w 0x29320bac25702ea 0xa2212bc029097e 0xda41c14661845a 0x7bc5d086fa8fbb) (w 0x23f607c8a4e91db 0x2872486ce6d0c65 0xb241c249f58bba 0x12744cf4a4d9d3e)) (q (w 0x40468084c5024a 0x98447d8c18933f 0x3ab40ef838a949f 0x2bae6588bb50302) (w 0x276a5cdc4a1191d 0x33c5f849db8b46 0x132426282e30056 0x7225fec1011a02))) (q (q (w 0x9fc3ee402b8056 0x323a3eec19f033a 0x315a619ca9b197e 0x202c40288070bbe) (w 0x13545fe88469943 0x344c6084ca5899a 0x368445b4cbf917e 0x203a668c8b9117a)) (q (w 0x355666a81751d5a 0x2b22710c4fd168d 0x38e63ea877b0dc2 0x35544128acb10a5) (w 0x325c1c54acb9082 0x2a626aac1811962 0x271c6aa884f194a 0x203c11a8aeb10a2)))) (q (q (q (w 0x2bae565884b02ea 0x2f5c75087dd0b85 0x1334285856b02ca 0x214432986870d0a) (w 0x14d419d87d70d32 0x1e043ea8aeb104a 0x21044298acb11ca 0x203a285c175101e)) (q (w 0x142c0ba836114c2 0x2b2e0ba880e8fbb 0x1dec2938d891301 0x2b2c71088471216) (w 0x26063ee88251082 0x133426a899f108d 0x14b421e818b1b0e 0x182430a884f108a))) (q (q (w 0x260442886fb0e2e 0x1f74565860f109a 0x2ddc2668a689303 0x211c2668bfc933f) (w 0x8d421f85531b0e 0x182c42245539096 0x3a843f9855314d3 0x267c428890b0ec6)) (q (w 0x2b2c3ee88251302 0x385a2a9c2350a16 0x276c4284aeb8316 0x213c472899f0f5a) (w 0x2f5c4c085531096 0x2b2c4128aeb0fe6 0x142e11a850b0fba 0x1f4a2a9c8f11419))))) (q (q (q (q (w 0x34346be832305ba 0x314a3e9c34d17fe 0xa0472a47dd87ae 0x8d43b68609070a) (w 0x27442858bff0aba 0x29ec5eb88250a6a 0x142c0ba880f10a6 0xa043e949818fe6)) (q (w 0xcda4cfcc5f0c12 0x9441a6860f0c2a 0x267c4278c5f1d3e 0x203c6ad898114f6) (w 0xcde11a850b02ea 0x2f5c3308df51571 0x27463f9884f0896 0xe1c34581191dd9))) (q (q (w 0x4047764acb869a 0x2b2c42885a31d52 0x212c4e8819d03be 0x2f5c4cf884f066e) (w 0x356c4c08c5f14f6 0x8d40ba850b101e 0x207c26b88a682eb 0x1fc42258836866f)) (q (w 0x1fc664388a48a17 0x26065da8a4d0d09 0x17fc2fe84131b39 0x267e2058a148bfb) (w 0x2802118c2311b25 0x156c60b49d1846a 0x28562ac8c369403 0x19aa5bbc6c51b85)))) (q (q (q (w 0x31c67c466b8342 0x2426362890897fb 0x27622aac55514d5 0x16f470a49d98d72) (w 0x305e35e8c5694d7 0x3b8261bc5511b71 0x1af44ed4c579aee 0x321e0d08d0893b7)) (q (w 0xb7224bc497199d 0x5fc6e042dd8196 0x1d0e3628742994b 0x38f2560c6b91581) (w 0x15646b7455b8ab6 0x243635a890c999f 0x155232fc6c50cbd 0x1ae46f245558d7e))) (q (q (w 0x15662ac863699f3 0x2a4a31bc6c30f09 0x1b0454547858d8a 0x1fb635b87ec8d83) (w 0x1b22a8c5511581 0x88c520406d8232 0x32fc45c4a8b96de 0x112c61d4a93918a)) (q (w 0x23bc293850a9583 0x3a7c1c2450b94aa 0x83265fc35b1877 0x177c4574d098446) (w 0x25dc3de85ca9adf 0x19e42c6864a8b97 0x1d9c3f187cb0aae 0x163623e87d50fb6)))))))) (q (q (q (q (q (q (q (w 0x1c7445785e30335 0xbf418286570c22 0x19e444a84450892 0x18c460c86350f76) (w 0x1acc4d587e70f96 0x10cc2d086428ecf 0x2444500859104a2 0x21226c9c081073e)) (q (w 0x14dc1a14d9d82ea 0x2bfc17e86970a72 0x203c42988250bbe 0x75442785ad109a) (w 0x1f544e388eb0cf2 0x212a1a1c8e50f8e 0x213c54c85398c1e 0xd0e4288343138e))) (q (q (w 0x211c6dcc4db101d 0xd0e42883431b83 0x266c6e1c47d16ad 0x271c30386091096) (w 0x63c6f2c8470686 0x212a6facd9d0312 0x35444854d659aca 0x35f4147846e9aa3)) (q (w 0x18ca237c5d303ca 0x353c42788451996 0x266c42586090c2a 0x33ec61385dd08de) (w 0x21340c88235069a 0x182c6c9884488df 0x334a6c9c7f31a9e 0x11f42ab8b57073a)))) (q (q (q (w 0x364c120807d0daa 0x381456f85dd0802 0x203c26d87f31336 0x242c3b78763108e) (w 0x1e8c3cb86fb0e2e 0x1f642681ef0d66 0x212c30486150a59 0x644237884100fa)) (q (w 0x1bec38b88e50f5a 0x1f9c3df86b30f46 0x354407680eb109a 0x203c6fa885109b6) (w 0x211c0ba8849031e 0x309c2ee8c1680fb 0x8d465f8d4f109e 0x181c47d834d10a2))) (q (q (w 0x21240c8860f1096 0x184442240ed82ea 0x212c2d18c19073b 0x23940d187ad19aa) (w 0x181c65f8d4f109e 0x8d403e866b01da 0x21240c887f31bea 0x35a203ec85102ea)) (q (w 0x306431888450bbe 0x3b642987f31a9e 0x168435989ab109e 0x64411a86211302) (w 0x2092237cd9d00fa 0x239442988411c72 0x11bc310c90b0df6 0x378a237cd9d0312))))) (q (q (q (q (w 0x26046a7884f0b42 0x2c72669c853046a 0x394c6ab847d099a 0x26ac4268cd317fe) (w 0x183c485876f0d66 0x11bc6ce807d0322 0x211c6ce81890c42 0x2e5c3298dc288df)) (q (w 0x24a2310c34d1336 0x18444228c151996 0x6444278c5f0c42 0x90c3088c148c43) (w 0x1acc0f78945109a 0x323c42081a51b1a 0x211c4258d4f0c42 0x35dc11a8191197e))) (q (q (w 0x18862378d9d00fa 0x1d845f185cd084d 0x1acc37d87ad0c66 0x213442288e51996) (w 0x18541288c15109e 0x35dc6ce819118be 0x11bc03e86210c1e 0x213476888409253)) (q (w 0x24a464781a51a9e 0x35dc65f86210c1e 0x11bc6ce819100fa 0x353c476407d846a) (w 0x305a237c84d1082 0x68a310c5df11f6 0x23b64958add1882 0x18844af8c9b1069)))) (q (q (q (w 0x188632a88e30f92 0x20dc295858d136d 0xc7a2c6c6550c42 0x144218fc12d051e) (w 0xfd2310c57f14ae 0x20323e4ca1d0c22 0x195426d8c73126e 0x2f346af882e91f7)) (q (w 0x22a619588ab1152 0x2b1a494c52b1051 0x232468a887f08fa 0x294c66649379072) (w 0x37542bd4a578f76 0x1f41c34ac78a7a 0x31ce69b87d6963b 0x326e58e834b0685))) (q (q (w 0x22cc45a89af0fad 0x33441cb859e99a7 0x162473a858d0852 0x305412081e5143a) (w 0x251432a86971b9a 0x1f5426686b30ec2 0x1404473843311ca 0x1624295882e8b13)) (q (w 0x147c34b857d0bba 0x23943ea87d70caa 0x77c0eb885110a6 0xe2c1288ad91a4a) (w 0xcac1a5823519a6 0x5d403e8c9b070e 0x2b622c4cc9b1ab6 0xd6411a838b19ae)))))) (q (q (q (q (q (w 0x2c7403e85890686 0xf141f2882c8687 0x1e1c28e80b7002a 0x11f45ce85570a56) (w 0x15ec288848d1b12 0x116433c851f1252 0x188447d87d70caa 0x23943e38c3110a6)) (q (w 0x29cc4bb87e70ed6 0x24da288cbcd0656 0x29b44548511179a 0x162403e8b1d0686) (w 0x335a1a1c1751092 0xe2c11a8ad91d3e 0x11fa288c58900fa 0x1f5c28f857b14a2))) (q (q (w 0x375c28f8bb68b1b 0x11f42c688811076 0x29cc4bb8dc70656 0x163465289368b1b) (w 0x21242888a6d1152 0x16241a1807d070e 0x11fc2bf434382ea 0x24ac5e68de48a23)) (q (w 0x1f41c3834300fa 0x15ec2808b2a8b13 0x214c3eb851f0b1b 0xe1c0ba88490656) (w 0x214403e83430b12 0xd1c75781a28687 0x3b341b445898452 0x2a6c2cc86848b3f)))) (q (q (q (w 0x167c16082c91322 0x1624114823515b2 0x1f41c58eaf070e 0x29ac342459f8686) (w 0x30ca310c2c10592 0x167c3108bb50b6a 0xe1c1c585891d5e 0xd0e03e82350686)) (q (w 0xe2c2cfccd70345 0x22a649f894a905f 0xe1c1a6835f105d 0x1f603e83431b16) (w 0xd0e2bd89e50d51 0x20be6c5892b1315 0x26c2473c441120d 0x234c3dd48fb8266))) (q (q (w 0x185c41e4817902e 0x24a6309883c920f 0x3b4a49bc2a70011 0x368c456494b94ae) (w 0x21da4c5c8b51162 0x214a43ac87509aa 0x213c4258a990caa 0x295e10d867a9363)) (q (w 0x20f2535cbd71091 0x9d41c5407d80fa 0x6144194b1d907a 0x29d64778a7511e2) (w 0x22b2224c4490e39 0x1c760b288bd14ea 0x29d645a84d51155 0x3b24a9c35d12a5))))) (q (q (q (q (w 0x234c47b40ed8f5a 0x37247bc8b50caa 0x3b200bc593002e 0x212c42888e50b46) (w 0x21240c880dd909e 0x348c06e40ed82ea 0x125c24440dd81da 0x22c447b88b281db)) (q (w 0x23de5e88388892f 0x1b8a06ec0dd1079 0x1b8e2ef86550b06 0x6944278d611095) (w 0x1e5438182a105be 0x1b8c4264bd78fce 0x1ef416f828f1526 0x1f541958cd114e6))) (q (q (w 0x6e40d146e391ca 0x2f5c1c283470dc6 0x37442988511a1e 0x20f206ec0dd0c26) (w 0x75c61946e39b3a 0x235438e4bd7991e 0x33c57985948e3b 0x323c15681a505b6)) (q (w 0x7bc5d04af38582 0x66c22284489743 0x139c22587ee888b 0x1c760c4871c8893) (w 0x2f5a3f7c0dd1081 0x25dc5644c9b9d3e 0x1f5437d86e1104a 0x214c3f78a7311ca)))) (q (q (q (w 0x33460cf8e068fdf 0x334e1ae826b0709 0x94431a84491581 0x334c0d18359070a) (w 0x168c0ba883d19a2 0x86a224c8e50f8e 0x13a42708ac18bd6 0x262c32a830505fa)) (q (w 0x1f5422484971032 0x1c7447289ab0b46 0x6240c281811b1e 0xd644b28bd6892f) (w 0x13861c3838b06ba 0x213c06e87ef092e 0x60422488b4892f 0x23943d68189030a))) (q (q (w 0x125c27088bd118e 0x37642887ef01ba 0x22bc32a89af1589 0x2112224c1750c1e) (w 0x21346a787f31b36 0x183c30a84490322 0x213c429883d01ba 0x1bea224c0dd0c2e)) (q (w 0x98447344979d2a 0x209429588fa89c3 0x214a274c841109a 0xe1c38ec32b18e6) (w 0x285c4df44498892 0x366a22fc45f18a2 0x225445888011196 0x20f40ba88b5115e))))))) (q (q (q (q (q (q (w 0x18541c38189030a 0x112406e860f0696 0x11240c488488fdf 0xe1a473c83d02ea) (w 0x112406e8cd5179a 0x372224c8e70fde 0x37642884490c2e 0xa3c54d871d19fd)) (q (w 0x212c4e3899b0c9a 0x3743038a730f7a 0x11240c486e28893 0x1fbe06e88ed0e3b) (w 0x1fbc1c383591865 0x37438e892b0892 0x112606e860910a2 0x112238ec52b19c5))) (q (q (w 0x4f206ec0dd0c1a 0x35345b742dd85ba 0x11261a68cfb1a82 0x1fbe0ca8b290011) (w 0x1fcc4228ce1149d 0x19b441e884f1096 0x34e450b8a8f0722 0x17cc3f78d7d12de)) (q (w 0x3b1c65f8c270bb2 0x3bb408081050206 0x1124308866b069a 0x37462f80dd00fa) (w 0x1f606e834d070e 0x33ec67e814d0fa5 0x68c6868d8b1ada 0x1f41a68cff190e)))) (q (q (q (w 0x9244d2407d81ba 0x212a0a6c34d1a9a 0x1f4e42788511532 0x1f4309814d18bd) (w 0x1f603e860d01ba 0x326c0a6c1911091 0x21323f7c83d02ea 0x23ee60a88e79226)) (q (w 0x3743f78d8b17ad 0x10b42bc47ef80fa 0x19b424d853b0982 0x2dfc49f491393ca) (w 0x186c48986a90ae6 0x26963f783849317 0x22b445788d3196d 0x64423749bf9162))) (q (q (w 0x1f9c0d28795137e 0x5d44d2832b181e 0x1fbc1c5807d107a 0x64460a849688df) (w 0x5d460781a51092 0x1f441e846f0c22 0x2f5c1c5446f934a 0x3744d2835b08de)) (q (w 0x2af454d446f80fa 0x20940b387f2892f 0x178c2224167901e 0xc1431a8657088b) (w 0x20044698a99182e 0x22cc4578819102e 0x1acc4d58eab115a 0xe14128884f18ee))))) (q (q (q (q (w 0x68c158819506c2 0x59406e8c8b19a2 0xe12182c07d08de 0xc141ad87ef84e6) (w 0x3746458cd10346 0x1112182c07d08de 0x305c31a8657039e 0x26ac4698a99175a)) (q (w 0x22c445988ad0d66 0x142c45789bf1002 0xac41ad838504a2 0x33443f387950346) (w 0x1f423780dd1916 0x13543ff88a2888b 0x212442884d5114e 0x68c1ad838504a2))) (q (q (w 0xc140c58181088a 0x334435989ab02ca 0x1f423780dd1916 0x194c1c08b96860b) (w 0xe143f387cb11c6 0x212c4278cd10eae 0xc140c788511b82 0x184c03e846f01ba)) (q (w 0x1354458430588de 0x21fa222c8c5114e 0x31ec0d1450b90ea 0x11bc40bc9550fff) (w 0xc1606e83051b16 0x1ffe4aa8d8b0ffd 0x24e24aacc8b0345 0x20e24d2c6590cae)))) (q (q (q (w 0x153440481850a4e 0x249c0b288b314aa 0x6944df4abd9216 0x20044698766937f) (w 0x9cc1288eab1032 0x334455e89551972 0x374237816500fa 0xb8c75589be8ecf)) (q (w 0x32e413987670202 0x1e5403e8cd112aa 0x11bc18281650fce 0x11bc309884f01ba) (w 0x1d9e06e846f0ffe 0xb8c1cb81a51331 0x133440781010992 0x25563f3879509ce))) (q (q (w 0x6044788c651065 0x1d9c4aa88d50316 0x20ce424830502ca 0xe5c32889bd0b2d) (w 0x23c626284c908e6 0x1562419c83310a1 0x4cc29384710eea 0xe5c0d288f48eeb)) (q (w 0x236c08084c905c6 0x255626688b9117e 0x1d9c4aa88330ffd 0x37423783050c26) (w 0x168c4cd85908ecf 0xe5c2b98b049067 0x305c2ee88330d5e 0xd6c65c8c9104a2)))))) (q (q (q (q (q (w 0x26ac3298c8b0346 0x1f9c3598a990f2a 0x212c06e861319a2 0x1f423783050ece) (w 0x1f4420483390a2 0xfa45808a9e92ab 0x21344cd88451b12 0x1f9c3bd87950c32)) (q (w 0x1d9c0c489551216 0xc143098833099a 0x1ffc425885108de 0xc1642780dd08de) (w 0xcd417e80d5057d 0x100457c86590526 0x96c0f78adf0bae 0x203c3f9899b04aa))) (q (q (w 0x30544738825109a 0x20f430e868d0c16 0x181c0c8818f0312 0x2104425885113e6) (w 0x37437d8a730e2e 0x20bc371807d060a 0xc14306830501ba 0xd346a6838880fb)) (q (w 0x183c22440d59b16 0x14b212ac0dd00fa 0x96e426883d0e26 0x64403e860f0c2a) (w 0xd0a12ac2550dc6 0x366215fc54306c2 0x68c12d82fd86be 0x3546c58cd50c2a)))) (q (q (q (w 0x37403e860f04aa 0xe2432086aa81ab 0x3762a183610afa 0x182403e861701a9) (w 0xa9c6a9407d80fa 0x4240628c9e81ab 0xb7c123832084ab 0x168c47c8ca084b7)) (q (w 0x22f42a988b6860b 0x160c4784305860a 0x1f1c2d18c04866b 0x239446a8eb911b6) (w 0x10f450043439296 0x14b6181874088df 0x65a2a9ceb31085 0x65e05780ab00d6))) (q (q (w 0x8fa320cda31121 0x190444646e39c8a 0x368c40d46419112 0x1904181881f1046) (w 0x21c40bb88108c83 0x1574320834282ef 0x1e2c15c8db68c83 0x204c32a8dfd0686)) (q (w 0x138c75c88db11ae 0x20f432084e709ba 0x86a389c55d00fa 0x3ae446d881d0bbe) (w 0x19dc33a84e709ba 0xd0c32087ad0faa 0x1c4a10dc55d11ca 0x1f410d86130aa6))))) (q (q (q (q (w 0xd0e5ce88848437 0x4042628b3905c1 0x224444286550c83 0xc0465a86308ceb) (w 0x242415c84430cee 0x19d412f8dfd122e 0x138c26e84d5099a 0x23943d6873d107a)) (q (w 0x1d4a389ca730f7a 0x16bc2f487d713da 0x97c31a8633199a 0x135426686748e83) (w 0x15842b287408ceb 0x20f427184dd0e26 0x1ef433a88e50f5a 0x1112389c07d14e6))) (q (q (w 0x1ef43898d130c82 0x133410d855d14e6 0x177c52b47139362 0x224444585a30caa) (w 0x177c3c547419112 0x190445188a50b46 0x1ef426a84cd0caa 0x40419a464194e6)) (q (w 0x190445e8a751186 0x1f42ae86130e82 0x1f1c3d684dd099a 0x29cc3de88e50faa) (w 0x2d6219ac7e70f2a 0x40426288bf08e6 0x22e468984450c26 0x26c42668713066a)))) (q (q (q (w 0x154210dc21b0aba 0x380c42543358666 0x190612f8565088b 0x1c4e19283551cb1) (w 0xd5c5938db30011 0x1c4c0ff8e588e83 0x2ca40ff8d408e27 0xc8c15382a10012)) (q (w 0x210a3b3c357064a 0x1774356478b80fa 0xcac417cc590fff 0x23643d686530a3e) (w 0x97c4728a9914aa 0x206c18187e89067 0x1e2c10d883d1066 0x1fa603e855318f2))) (q (q (w 0x357246acd51108d 0xc94191820703fe 0xcac6fe48d78436 0x20f43c588d711b7) (w 0x241538e0091af 0xc8a473c83d04be 0x235c47348f9926e 0x147c41748d78f16)) (q (w 0x2a6452a87ad0ca6 0x212c46d883d11ca 0x20be3c5821b107a 0x6667338e270331) (w 0x12740cc81c905c5 0x324c42384c50912 0x157403e80070276 0x2406a88468333)))))))))) (q (q (q (q (q (w 0x133426a88d70332 0x20920ccc7e9105e 0x6640b8821b0ece 0x6640b88d3d0f16) (w 0x23520ccc84f0f16 0xbec65a449d89aa 0x242462c84430602 0x37f439e87ad122e)) (q (w 0x138c3b3c25f11ca 0x395a3f4c83309ba 0x2a4143803b15ee 0x210c3f4884a905f) (w 0x1fa610d883d00fa 0x113c57b8c670729 0x1ac045882f08aa 0x211421e8444905f))) (q (q (w 0x154c6578825105e 0x1574421825f02e2 0x1f43f48165107a 0x2c440ae44458436) (w 0xe401d8af71cae 0x137432b8a98905f 0x97c70184470ece 0x36c0bf81208ecf)) (q (w 0x212c3b3883c9067 0x36c41747678f16 0x209407c88d59066 0x15740048553195e) (w 0x1e2c3b3817102ca 0x111610d807d088a 0x13543b3c4c5108d 0x190441e478b899a)))) (q (q (q (w 0x146424783ee8c83 0x2ea40f681ef0a36 0x10f422184470ef6 0x380c48583710ac6) (w 0x212c42087d3175a 0x20f412f812d0c82 0x66422288430fd2 0x305a0ccc84f00fa)) (q (w 0x2e0c36b88d90442 0xc0417d84950ea6 0x23943d68bad1532 0x295422184471096) (w 0x393c4cc43ef9b0e 0x352c26483971096 0x133426a84e7108e 0x210c3f3879507de))) (q (q (w 0x35400443ef80fa 0x210c0b888248887 0x1112320c741088b 0xb0416181651b5e) (w 0x3a424e4741855a 0x32bc3a082e1093b 0xb823e9c8470aba 0x19043e981010e82)) (q (w 0x242ae8caf0aa6 0x1d061ab88f88c83 0x32ba3e9c82f1065 0x3e4222855d11aa) (w 0x190403e81650aa6 0xfbc0cc821b00fa 0x1fa609d84448c83 0x58a24ec49d108d))))) (q (q (q (q (w 0xab416082c31cde 0x154c003816505c2 0x220a156c49d088a 0x210224ec88b19da) (w 0x11cc24e83710f0e 0xe5c26586190c26 0xb8c14781a50b2a 0x12762a981011a02)) (q (w 0xe5c1288dc90b29 0x13342b284c90c6a 0xab4080849d175a 0x1f9c3d6877b0f2a) (w 0x154c2d188e51216 0x16402f87e91096 0x1112156c12d00a6 0x314170449d9b56))) (q (q (w 0xab400485658196 0x66410d807d0c82 0xcbc2d4419987de 0xc0c57e84930f76) (w 0x213a10dc8e50e7a 0x360a0ccc8510332 0x12a40b042ad899a 0x1906336805507df)) (q (w 0x13543f4c7eb14d1 0x664417c84b108e 0x23c4303899a91ab 0x1334273880f0202) (w 0x1f9c52a87950f7e 0x23c246bc84b0332 0x67c32048db9a96 0xd5c38983250d52)))) (q (q (q (w 0x147c2938e1b104a 0x20aa320c8d511ae 0x1c6a46bc8851c76 0x1f943268481080a) (w 0x29d4677833d0b96 0x1f9c3df8a731d86 0x204a2e5c8e50faa 0x172a33ac4e70cea)) (q (w 0x138c45188a50b06 0x295437584d509ba 0xa9c58f855d135e 0xc2416688d70012) (w 0x224433a875091af 0xf0432c871a8ceb 0x12d40598b570ca2 0x22f4004858308fa))) (q (w 0x148429187ab1156 0x1dbc52a8d870ea2 0x1c6e3f387bf1216 0x14942c185cb0dd5) (w 0x138c53a88a3114a 0x19d438d84d509ba 0x1efc2ae807d059a 0x5cb8fce))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(11,59485062437019035034756677438475403335),(12,130868802688602808906743815),(17,12282093703),(21,1035937327380496551),(27,65289410570967669760229511),(30,954875282531164297),(51,15717511525130361974661126),(54,616559730283776518244101374091),(62,1116998822741934174),(67,2877773149089082458118),(71,113809252556943),(75,113261375783055),(76,12618009843415447429145),(90,139104395862189),(94,126033542186047456325828627),(96,4787193422950786419182440184782988),(104,64383048328715367900954771),(106,118210050842771),(108,37783396483989687744757812),(110,9335106467317849260189),(115,65289816489413132611166344),(118,8855450581309045489808),(136,11806479223652350337056),(152,85837127663781805736271891),(159,12483526811),(160,123709286916303),(166,106113677795424),(179,85772108693537),(181,85772108308513),(186,7121267441558950232111),(187,7084387477404552478753),(203,4543774792309250173201555955736712),(204,614090803521052000414520320094),(205,222104838832168),(218,10847144907794660253719),(219,6125540256393235927987932551790632),(222,842273747176317063),(226,127005875183751),(236,126455515504777),(245,139104932995244),(249,13355924648406880313355),(251,32038452888361113923944458),(264,1053948427355119754),(269,1427412406487327687496275171505458112532578329),(270,1747432393037717551),(274,1053958323832209555),(280,138554573168781),(283,777520038636113978410867761199),(298,64684468167423723425685638),(299,119310837670039),(301,6936818045462370459823),(323,4868293345967603203088656224075916),(325,1080969475564880016),(326,1053968769527603264),(331,11437247068317056942099),(342,118211593576471),(349,123709890822301),(351,76473708689101886349115549),(355,8154433764212744593544),(360,1378133375638200343),(366,69519986919890859850948746),(370,968374537145409671),(378,1842038771873669164),(382,1139516820207960209),(386,500937519657846373401418218439640974368816),(390,916185040805901156987932467227),(399,846779545691775003),(410,563013731605815355),(411,8855401009271242760281),(417,12618536822296612962326),(418,37478951172067865624117276),(454,36271058496239748084465688),(462,1925198),(468,6937391252185562137352696987500616),(469,6775131975356348764950071230414920),(474,968391031765778567),(483,1080987069898670224),(487,995413729243398294),(491,16711819465),(495,1049431081818857606),(498,3099408829990284967942),(501,1121520016703504534),(503,74054823978158554413744268),(515,37480722275694266527842348),(524,8154384215269987958920),(545,968376736503906438),(546,105563586043937),(548,626472622134709629916601049262),(553,74962293209714411527602344),(558,15705358435),(559,8302003221998886633617),(561,1974378),(567,100949475365906288218857486),(568,12987016787981905813536),(570,3210107309380807507974),(575,123709622419609),(579,14564352151),(585,96718788228419618550841369),(587,1035928531555983534),(590,58035339121919585296326689),(592,9298280541413661114535),(595,465519862336850895076083253388),(597,73752592536779443454320793),(624,309519165923708230582120095758),(628,8633913981797057568815),(629,132505379938449),(631,136903762043084),(641,136903761952921),(645,9150593984536695742522),(648,1013424279059169433),(662,299615645461891771488432029721),(663,1837521980522823709),(668,1925222),(677,138553499295900),(678,106389641527148872540094481),(679,138553297805468),(680,68727262158908),(681,105563317608481),(682,12987052816778052313120),(683,188022394642502),(684,1558304301116940314),(685,38689574294818503111663663),(690,12282192019),(708,9298280515572386455729),(710,1085491220019675289),(719,837770148085899436),(724,36573880323514957748928556),(725,13208413748962376736809),(728,36271648864101102147436584),(738,1139547610761617589),(739,1117024664621359281),(741,188591443139861330679755469833280581751526146508800032),(757,37783101318056363772248104),(766,76171182140358783877128334),(769,1135037413930541228),(784,75264524470952838343073969),(795,34155991763780352463994912),(799,11585037196439035723823),(800,2765605495469780996694239371693978500712874016),(815,7708107968796173888456230609363004),(816,8855504605810728960144),(817,112443752373287389384572978),(821,1139547060938743981),(831,2596448044912654372142095438118944),(857,28455207006),(864,4464535439940503601184),(868,213856219643910),(869,106115489964203),(870,702640713217089569),(871,218254266155014),(872,213308745809960),(873,222652312666118),(874,224851335921670),(875,224853617901608),(876,229255959691314),(877,3449143),(878,316946806048744554688024018976),(879,2810167),(880,3547451),(881,11142698173774585741350),(882,216057524879400),(883,126447528566823),(884,3514641),(885,4722803383716721328160),(886,9298028310144358809756),(888,3547421),(891,3350817),(892,220455571390504),(893,28992077918),(894,7504798598752546588746912274677800),(895,3187015),(896,162181455118376),(897,106114953126063),(898,3186987),(899,218258695880776),(901,164378196393990),(902,1139544862318485692),(905,9334894775043940892811),(907,3547439),(908,3186995),(910,1711436585998180381),(911,38690090808156164995727385),(913,11843386224801097416733),(916,3547447),(918,3121467),(919,32340979549718945017839630),(920,3615931166055465304090),(922,2842939),(923,13872496542762679066649),(924,108202661326189092844003375),(925,136355885244595),(927,1819489987075645487),(928,76471457997153916479946886),(929,299615645646426766220542205984),(930,240188780772721979183956623392),(931,3547457),(932,11806479192865622130736),(933,3099395317538511470598),(934,911181903773496907051444265040),(935,1139543211977154769),(936,68725987016736),(937,224306009833544),(938,27808503850348464511860761),(939,139101174472872),(940,9187564044322335940742),(941,594280740356715601728207913034),(944,3481935),(945,3514703),(947,118761349890134),(949,3449175),(950,123158255870139),(951,3514711),(953,9298280541413661106343),(954,34156102444237646553415709),(955,12322906983028797079631),(957,3514715),(959,1414199006430904349),(961,309519165923789313519502458912),(962,111225344855148633803726895),(963,4722789854223926706202),(965,945838393240854617),(966,222108463186019),(968,3383655),(970,3449191),(971,3481959),(975,32644945066125572801159182),(977,3481963),(981,1135035756072149085),(983,75263601827462591728287792),(985,139102985822269),(986,1634839654044090394),(987,1544765462205054998),(989,4722911475605470642232),(990,3416435),(991,3449203),(994,96718788228419618752167965),(996,1062978718367301770),(997,3449209),(998,7084252354570109820987),(1000,1053937981860438171),(1001,5131845817992464645128736237314193),(1003,563016480183779388),(1004,6936818042713121456274),(1006,1139547610761797820),(1008,508960090381549647),(1009,3383667),(1010,4722929496601989464156),(1011,28186771550),(1012,1085437885853401175),(1013,576517383058546767),(1014,4612194984015461744688),(1015,106115489980561),(1016,8634085150470546735193),(1018,864786795631353905),(1022,1080977169931051089),(1023,1139544860908814445),(1035,1139516820677845152),(1047,8892366589098634190945),(1049,5792966772361025167496),(1066,100949475365906288218857546),(1067,783705505234690097),(1069,1121530462131003561),(1070,9150639005139001606187),(1082,8265105217604838694970),(1108,76473708689112333051920544),(1125,8264925050529462878257),(1126,14832836817),(1127,316946806196318507277968867360),(1128,2941231),(1129,9150621011627119288416),(1130,5030607098807969001331737391538270),(1131,102033034698419467428119828739481073558950246231134847293517971488),(1132,4722789856972772868128),(1133,916183835901998727111126040600),(1134,783720353071489158),(1135,119311441690777),(1136,3383599),(1137,13872496542763753201752),(1138,27717009502),(1140,576512435524616218),(1141,4722911482202540408888),(1142,132504104689824),(1143,4722803383716452892704),(1145,131951059804241),(1146,4722848424660931493926),(1147,869297544232239264),(1148,6936818045460759527558),(1149,747786513489713465411993206831),(1150,100617461899411),(1151,116562259992721),(1152,102266863665299),(1153,37480722275684918531293224),(1154,11142297321521979711530),(1155,1892398),(1156,11806425149669892284448),(1157,28723642462),(1158,911161652310523858267926855728),(1159,1835103),(1160,11142315338119512449038),(1161,76473708779191473431765172),(1162,911162559004888571988586995760),(1163,8356652372349728772538716756770848),(1164,11437526296992653131814),(1165,316949224343168704206558650393),(1166,1040450275608158358),(1167,139104596893867),(1168,136904768675993),(1169,1085491219751624864),(1170,69521204589671502350762184),(1171,3514721),(1172,1925166),(1173,132504104542368),(1174,1085491219751575712),(1175,15033958529),(1176,2089320948200596116642836349575182),(1177,9335065917326600863884),(1178,3416379),(1179,842273747645841542),(1180,3099395317540793450536),(1181,1139534415280070816),(1182,1139534414675706009),(1183,139103322218696),(1184,11142887295272188502054),(1185,12214296627),(1186,3481903),(1187,1687647),(1188,3800425643785434251278),(1190,38689426680315922522431502),(1191,9335151511563212128460),(1192,64685131804301781553561614),(1193,869290946961080477),(1195,1040432131183337622),(1196,136345952133207),(1197,1396148323769171990),(1198,2596403474235204747070761100115990),(1199,3416445),(1200,136905573982361),(1201,9150593972441799458873),(1202,869293696008708268),(1203,106115422896301),(1204,213310893555784),(1205,1139516821147631770),(1206,103366643826827),(1207,1139516821147566234),(1208,132504104698031),(1209,1414163272303042586),(1210,1139543211977187537),(1211,3416411),(1212,2842967),(1213,16912490617),(1214,16644571265),(1215,1139547611097473240),(1216,76171514195261812234371216),(1217,138555109933185),(1218,16644833409),(1219,136355549806721),(1220,1121520015226699929),(1221,344406966260216787753318211507444121976993),(1222,1139543209829310624),(1223,136904298733721),(1224,103916131229862),(1225,1753183),(1226,1134992872366907451),(1227,4612109392529710120989),(1228,13208413754460270542886),(1229,15704318051),(1230,1053965465020031072),(1231,128657693171867),(1232,118211795427475),(1233,134702658117778),(1234,4464639028780387893288),(1235,102816619348115),(1236,102816619372691),(1237,3481969),(1238,15680308985534809243696),(1239,138553498763357),(1241,38689094508318756245340177),(1242,6494024117452704669832),(1243,1711436585998450748),(1244,64987400504012844940984455),(1245,37783211921949165929889821),(1248,1918659564040838266886),(1249,32340684347767820887670790),(1250,13208332681418425950255),(1251,16913465461),(1252,9150639008432972570679),(1253,8633945524040168202378),(1254,1666400589724663858),(1255,1414163272303042602),(1256,1080969473349263407),(1257,1396148323836420118),(1258,76169447916702588443394204),(1259,9298244486775166017692),(1260,14020088509751603503133),(1261,111225640025575111036100625),(1262,113643491664804369251631160),(1263,106114617417881),(1264,4612194984016132948048),(1265,105561236906039),(1266,136355885293748),(1267,13651730128611127738418),(1268,139100838338653),(1269,139104060407989),(1270,1842040971433844776),(1271,1139547061006074068),(1272,13355929156954645553199),(1273,3416427),(1274,129206173646957),(1275,38689574254271261716135983),(1276,108208048433055081740124230),(1277,1135020363916157006),(1278,1085491220020134095),(1279,1139544860908855483),(1280,12322888959833724805134),(1281,14020088508102268911676),(1282,8302003222551797006486),(1283,8486470663288824971398),(1284,1013428127551529110),(1285,14228807815),(1286,13577366650333239574576),(1287,121510599164104),(1288,972895731106144403),(1289,134704738697416),(1290,1504261104783188038),(1291,123709622509772),(1292,968389382498336903),(1293,136904298930380),(1294,129758144315562),(1295,113643749973274491781316633),(1296,16711876713),(1297,14832787611),(1298,136903694622889),(1299,1914056233065988110),(1300,12953321521),(1301,972895731106586831),(1302,8855306449626147848336),(1303,14228807835),(1304,132506252378321),(1305,128107333427404),(1306,14564352146),(1307,118210788769938),(1308,968356393055805575),(1309,123709555318944),(1310,76473561182725833756344492),(1311,1013430876666159264),(1312,869297544030929050),(1313,12953428128),(1314,123709823721632),(1315,139104060383445),(1316,38690238400127002747559965),(1317,8855486591412219510928),(1318,9039985566143269421200),(1319,38689795660254835544285201),(1320,1013430876196315281),(1321,563016480183746616),(1322,4722803383716721393696),(1324,576519582350196815),(1325,68725986967626),(1326,8855450584058294812829),(1327,13356005721448725102666),(1328,106115489833113),(1329,134702725243050),(1330,1040449725315375251),(1331,13577312604388730871887),(1332,1974350),(1333,123155772473377),(1334,106114214789265),(1335,1035925232752582790),(1336,139101174235293),(1337,27918336094),(1339,100616656593031),(1340,869291496716894365),(1341,106115422724249),(1342,139101174210713),(1343,15200693646216236204092),(1344,1139534414675976345),(1345,4722789853673566847002),(1346,4722789852024635015190),(1347,38690090763120168722120729),(1348,118761685926023),(1349,106115422855322),(1350,123708011675801),(1351,8486475169637500305608),(1352,118211594469465),(1353,916151800548483178192161341490),(1354,136905574064343),(1355,1121520017039089872),(1356,4464634545523806421080),(1357,1035928531555958952),(1358,1067476821242183880),(1359,13208413754460270772294),(1360,14161469587),(1361,37783212016548400826384464),(1362,1080992019110232231),(1363,61147003124512628533347499552801423432),(1364,3911169165215450349574),(1365,1040450275608510671),(1366,96718234826095207838384153),(1367,1085491220019650705),(1368,123708816728209),(1369,38689094508320405579890717),(1370,53173338931639727888657963057032953888),(1371,1085473625149415592),(1372,1139540462862344379),(1373,118209782145162),(1375,106114684551229),(1376,4237642504136466491769222900821201007961079848),(1377,74960116007462272821067808),(1378,38690238436166247341867100),(1379,8301994203254759858316),(1380,940939013525417482114633785373),(1381,626472924070831977511016300697),(1382,1139531666299707580),(1383,1139544860908806301),(1384,136903627759817),(1385,203426093613138),(1386,188574029594706),(1387,1020120928945452853645913292880),(1388,8855306445777454497936),(1389,12953321533),(1390,1085473625619144864),(1391,13355929156955920621615),(1392,111225787599529900205940815),(1393,76473745650166570851860680),(1394,16711876725),(1395,114857140314786375599358012),(1396,4612109392530448449568),(1397,139101174177937),(1398,103366643630131),(1399,103366642786331),(1400,3039579),(1401,886430054864843593156142104679),(1402,968390481405984914),(1403,139103053611165),(1404,37480832969660159670714408),(1405,1139547061006074073),(1407,14020088512500718198876),(1409,14228807831),(1410,118761685942470),(1411,1085473625686147217),(1412,9335137974920840192145),(1413,972895730301067417),(1414,12322848430735546228806),(1415,1012735900909727103666564030482),(1417,869298643475431581),(1418,132504104468625),(1419,132504104444049),(1420,1630361895557636173),(1421,198465338834984),(1422,132504104468526),(1424,103916064104594),(1425,842273197286178962),(1426,15200693613226860347424),(1427,846779546028187787),(1428,1058449279075721355),(1429,1085491220020101280),(1430,1540287703315832911),(1431,70729097265498520244568235),(1432,1085491220020125856),(1433,14430118089),(1434,127008090284233),(1435,203426094538802),(1437,1139544862318362829),(1438,16711065689),(1439,136905372664009),(1440,623997044287575755326783643816),(1441,96718788498638895130804256),(1442,8597223188624259342486),(1443,9187518998982964994201),(1444,11806479192865622065184),(1445,1139531664957087853),(1446,139104932921525),(1447,1139539913106481325),(1448,1139547609687875765),(1449,846779546498138282),(1450,17531343052985563827470346),(1451,576524530555273298),(1453,16443482301),(1454,136904701575337),(1455,7969754636150751019153),(1456,76171514195260714266558664),(1457,1062978719843696715),(1458,139100905865373),(1459,8892393620597372199057),(1460,1139544862049927341),(1461,53199119357155448965939336),(1462,1139544862318100653),(1463,106115422879917),(1464,1612347497450889286),(1465,139104932790485),(1466,932325396946477190),(1467,13577312602188029632529),(1468,1666400588180938805),(1469,9335169523212002951373),(1470,9335169523212338495688),(1471,118761685901513),(1472,1008927826257715356),(1473,1842034374364004401),(1474,930969599633468175430514532391),(1475,911199133549191299052908453996),(1476,139101174210705),(1477,121510599155912),(1478,139101174456480),(1479,1117015867454570701),(1480,34156139369260888915304480),(1481,13208332681419164295238),(1482,1139547061341618381),(1483,9335151511563211866289),(1484,1080994218402029740),(1485,76171514195260712253055156),(1486,188022394642454),(1487,12322934001327489499150),(1488,130872971963532735295127599),(1489,289703359439220281805547921426),(1490,139104932790453),(1491,1139547610023592096),(1492,4722789854223926640666),(1493,1121520016837714127),(1494,38690090848697360352739384),(1495,9298280530967361233056),(1496,12953550897),(1497,138554908549300),(1498,138555177107636),(1499,12765570287955020832797),(1500,62478746394127924395127306217507848288),(1501,972895730300936330),(1502,972895730904776839),(1503,32038674276311596202786826),(1504,846779546028163211),(1505,102816485294234),(1506,1139544860908757171),(1507,1013430876330262673),(1508,106115020095645),(1509,76472675500278829288685715),(1510,106115557032093),(1511,869298644482097320),(1512,106115557187752),(1513,103366643761299),(1514,67707852753721205614714937),(1516,85770296107069),(1517,1666395640378646583),(1518,136904768684149),(1519,134702389682322),(1520,8620303888645783627377463232553007),(1521,1950085030084952078),(1522,98416425255046),(1523,6125438744705404038538038238920710),(1524,1396148323836420134),(1525,8634085135073625366571),(1526,1974318),(1527,32644945066119525420056590),(1528,69520097640890996886749318),(1529,9335151502765642449052),(1530,1666395640982986834),(1531,8855274904080005603375),(1532,1666395639640449079),(1533,164380478373928),(1534,103366643605651),(1535,132504104689837),(1536,128107534688406),(1537,11142189231282564939793),(1539,96718677547955175890878481),(1540,8302030247448095752349),(1541,1139531665762648237),(1542,9335174021313870815392),(1543,103916332572838),(1544,1666395640982986802),(1545,79170139185167),(1546,113259361722383),(1547,13577348635934797389872),(1548,111225898279992691517685777),(1549,871548477895258300936769241117),(1550,4612109392530448465962),(1551,1080994218401956011),(1552,17531121683048928624328710),(1553,1139516821147066461),(1554,56826413423925238221193362),(1555,1139547061005811892),(1556,9334894774494990540970),(1557,9335106460720444039306),(1558,127558852591782),(1559,69521167678165653793161350),(1560,1135030814645682332),(1561,8486340044054479618216),(1562,100617059221639),(1563,12987070839973862440977),(1564,968389932053233811),(1565,8855306453474908422288),(1566,56826413423925238221193367),(1567,1035927977034801206),(1568,106115422920864),(1569,9335151511563211866284),(1570,1121524415823773900),(1571,128651249983597),(1572,7969961829223346929810),(1573,788210208870621318),(1574,96217066512527),(1575,788223404620783751),(1576,123709286916241),(1577,1139540462124204220),(1578,1121530463741853863),(1579,136905372475561),(1581,132503232192657),(1582,65289410570967669760229521),(1583,139101174456496),(1584,179773641162792),(1585,9187564045973885362352),(1586,4722803383715915628573),(1588,15571026040),(1589,1085491220020134100),(1590,127549859110999),(1591,9335151509361906786461),(1592,128106997809320),(1594,136903627784393),(1595,1117015867252736089),(1596,83571004678233),(1597,106114617516192),(1598,1080981022584717456),(1599,1135035757279961163),(1600,134702456807590),(1601,2596457950851410630761258081255503),(1602,8597218685024632193230),(1603,1139547061341356205),(1604,139101174366381),(1605,139101174358189),(1606,16443400338),(1607,102266863780006),(1608,626471413208890032881357258924),(1610,1085491218744606873),(1611,132504104632497),(1612,1085491219280551951),(1614,1044958273214808153),(1615,6936818041062713122950),(1617,123154966519841),(1618,123705595469969),(1619,106114953126033),(1620,8302025744398761451680),(1621,1013428127618662560),(1622,7969808679346547925128),(1623,123158188392481),(1624,106115020071065),(1625,106114214731921),(1627,1612347497450889254),(1628,139101174407344),(1629,58491143595836943402431902241421770784),(1630,108202698242195238399959087),(1631,9335133471322622247056),(1632,1540348727217815631),(1633,9187577558970112794791),(1634,102266863689894),(1635,123708011454480),(1636,106113677393936),(1637,869283246352506959),(1639,576504187979350030),(1640,102266863739049),(1642,127006076756137),(1643,837770148085899433),(1644,136904768463029),(1645,8265069165717538734161),(1646,1135044010865778838),(1647,194069708595222),(1650,188030850367510),(1651,9335151503315196977333),(1652,9150639029324163661929),(1653,12618581870388051640342),(1656,1630361895557521450),(1657,1117027412192166038),(1658,10470252679),(1659,70729835225347756234227850),(1660,1711436585662947388),(1661,8633945524040772264110),(1663,132504104698025),(1664,118209782366361),(1665,100615448084504),(1666,1139543211641249949),(1667,106113677795356),(1668,1053939631262097546),(1669,123708011675793),(1670,842273747646120104),(1671,106115422871725),(1672,138554908500148),(1673,1135039055613829232),(1675,7121285486199667286183),(1676,106115489980585),(1677,914334090999971996),(1678,13208413754460539248710),(1679,623997044472088255702203302088),(1680,113643749955257346237980728),(1681,106115422748817),(1683,6899906535768945041562),(1684,129758144053323),(1685,7121285486199533084817),(1686,279803768429039432424491483185),(1687,15704121419),(1688,788210208870621322),(1689,13356005721448725102671),(1690,1666460512773005362),(1693,102814874558598),(1695,1540297598852866070),(1696,76473708756678421285077164),(1697,1666460520423522354),(1698,9187491977930661314694),(1699,9298262511619103187123),(1700,846779546565165203),(1701,118209782145048),(1703,131951059410991),(1705,118209782366355),(1706,132504104444057),(1708,869297544433631403),(1713,1135044011469734057),(1714,126457662332999),(1715,62476251402708055010567876863376916520),(1717,123708011577497),(1718,1139513522210095258),(1719,8634085101539662078048),(1720,846779546028318867),(1721,8486430115490425069607),(1722,1914089222441812010),(1723,139104932995265),(1724,1053965471932219467),(1725,1139534415280013472),(1726,1139516821147631786),(1727,1139544861982597307),(1728,8633913996085943459883),(1730,4464548966684787605536),(1731,4464548966684519170080),(1732,10469466139),(1733,139101174407328),(1734,4722789847626051567654),(1736,96718788444595699669393440),(1738,869298093920878737),(1739,972895731106341011),(1741,37783101309054662545375249),(1743,1824026575072108616),(1744,114852675792889122701271100),(1746,747805852612901954708832616486),(1747,98967926202513),(1748,1837537373954220104),(1750,63145794043468081231188187460934246448),(1752,13651153624428450390066),(1754,62481180045575623294736281731837919280),(1756,83571004612695),(1757,136905574195431),(1758,136905574064281),(1759,1013428677307007121),(1762,63145347830456800377844449368525332506),(1765,1013428677642551441),(1766,1013429227197423769),(1767,1013430876934668495),(1768,9335174030111306162393),(1769,1121528813467697312),(1771,123709823328401),(1772,4722789854223926747162),(1773,13872496542763753201720),(1774,1121524415823511724),(1775,37783101250491923128770592),(1776,891425031574052344718489354278),(1779,9187491980133442781341),(1780,1121520016233332893),(1781,222655064268806),(1782,11142099159290017587238),(1783,1013430876330533009),(1784,123709823778905),(1785,1666390692912054322),(1787,9335174029561080225960),(1788,139104596238397),(1789,13429788193594314154028),(1790,4169387534761486311456),(1791,936862535235256395),(1793,38690090848697360352673840),(1796,7261399777570449922909246547361830),(1797,102266863722662),(1798,102266863779879),(1799,1121520017038999712),(1800,1139534415615631505),(1801,9187564039927443488925),(1803,139101174235281),(1804,1666400589724704818),(1805,16912228445),(1806,103916399558813),(1807,203417436479538),(1809,188026622509143),(1810,6899906535768945041547),(1812,136903694819497),(1813,9298262516566905512115),(1814,136904030486717),(1815,1080987064529297504),(1816,9187577550176570228888),(1817,83568722632727),(1818,5755960665082306428960),(1819,1121524414548639913),(1823,38689795628729638756933664),(1825,9039746869315570581650),(1826,105560699969583),(1827,74054676251068184176828552),(1828,85772310036623),(1829,846779545692635274),(1830,4280036471257505914906),(1832,11142657661718971670542),(1833,136905372786904),(1837,134702188298408),(1838,12483518599),(1839,66498483964537087903039633),(1840,9187397371002539376776),(1841,6678442016945168629896),(1844,4722789847075960176654),(1845,36574175430877293685628960),(1848,62870046285209169762017416),(1849,1135033556780458077),(1851,1666385744035799095),(1852,7600761173241754034209),(1853,435803256654173686345998860422),(1854,13356496611057450049583),(1855,950362888019001491),(1856,936862535504150543),(1857,98967926169768),(1858,13208350699117684908079),(1859,16107184225),(1860,8486470663288825241750),(1861,9335169526508725633192),(1862,1630361895893065770),(1863,16913268865),(1864,8633945489401927565418),(1865,9335151511563211907253),(1866,15975961310911032246286),(1867,869298093987930257),(1868,138554572284001),(1869,8855491099955487432747),(1870,1139516820140916896),(1871,1080963428250927248),(1872,132504104411281),(1873,13577938607485915627568),(1874,123158255853744),(1875,103915929870504),(1878,106114147655833),(1879,138555176657065),(1880,139104395731117),(1881,83569393803297),(1883,869289297358094493),(1885,9298122867041077305433),(1886,106114214764689),(1887,5111783786802234149630074586194070),(1888,83572548182049),(1890,106114483200145),(1893,66800715464475091397607563),(1898,9298212957725321977899),(1899,69521020050158875686846614),(1902,76171477301707687473119288),(1903,623997044287575755326783602856),(1907,1040450275608486038),(1908,8486371572000851640494),(1909,23112760259409476817010394328369023616067493355662),(1910,9334921798841735151766),(1911,106113610784913),(1912,106113073422369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2501643,get4 s2501643 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2501643 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x172a33ac47d1be5 0x110c18488d70e82 0x664303864100fa 0x2fc2221c1990c1a) (w 0x2cb442245cb9c46 0x1dbc00385ca8c83 0x110c42384d51216 0x203c10d88408e37)) (q (w 0x148c29081011086 0x1f40038bf114aa 0x352c5f8421b9096 0x1c38d821b09ce) (w 0x30bc503471b8886 0x1c6c30681988e83 0x2d5c1e08ba28e37 0x1dbc23e85570ca2))) (q (q (w 0x228e3f387bf1216 0x40c550860b140d 0x148c451884711af 0xb342b5856f0a42) (w 0x160c05988e50f02 0x228e0cc887910f6 0x133427388db0a15 0x1efc3ca855d1146)) (q (w 0x21ec2c180090fce 0x182c320450b90f2 0x664485876f108e 0x4dc1f6851c8c83) (w 0x25a437f86c90752 0x2e742ab80150782 0x2423e88b70166 0x1dec3b788470c82)))) (q (q (q (w 0x15bc38d850b1216 0x1e042b585230a42 0x221d4c44311ca 0x66438d83a911ae) (w 0x132476b878a8753 0x135427388471a96 0x181c22183a9099a 0xea60cc860d0332)) (q (w 0x23e2221c6071115 0xb145e2450b9782 0x16fc01e83e08aaf 0x19063058740807b) (w 0x4ec71a471b9a06 0x38d23c5c3a90012 0x1e2e1d4878b0272 0x13540cc871b108d))) (q (q (w 0x1d9a451c78b09ce 0xea445180c5019a 0x1d9e3c584d5099a 0x664423860d0b95) (w 0x172e3b3890b0ede 0x50c0cc860d0435 0x86e2e587670752 0x135442384e70e35)) (q (w 0xb8210dc1990436 0x159410d45cb8196 0x18345f8421b8752 0x21342ac88448753) (w 0x21044e383348acb 0x190219ac84310a6 0x1f4a320c5530202 0x35419a80db0202))))) (q (q (q (q (w 0x32bc22288d50c82 0x6642ae807d0aa6 0x127219ac21b02ca 0xea424ec4450276) (w 0x4042e585530202 0x1f419a8553105e 0x220a10dc21b0332 0x5bc3fd43359d1a)) (q (w 0x3720b7c6cd1056 0x27ec60840dd8312 0x142448a188753 0x4144a383b5876a) (w 0x1451c45cb9326 0x1b3627488528c83 0x1b762d183030db9 0x20f4487818909d1))) (q (q (w 0x1b7635886dc89d3 0x21046a78d890e5d 0x210a38dc83d109a 0x59438d89330a5a) (w 0x24fc354857d0656 0x1c6e41e884f121e 0x243c3b3c93f0af1 0xc0c2ef87428f17)) (q (w 0x18645f847d39086 0x2bcc5d08798905f 0xcac42688411a9e 0x20f417089a70d52) (w 0x37bc30c8cbf1226 0x251c0818a09127e 0x21442d1890f1326 0x1d0a451c84b109e)))) (q (q (q (w 0x22a42ee830302ca 0x13dc2768afb101e 0xb8455082a3098a 0x24fc4258619107a) (w 0x243c4a381031412 0x30e450242a390a2 0xa8c42147439412 0x2a5c4c9884f1146)) (q (w 0x282449f8743089a 0x243c4a380090206 0x2a42151c9930b96 0x2fd433c839708e6) (w 0x1e443f187cb153e 0x160c35887d50fb6 0x13a43e946798b46 0x594425883d134e))) (q (q (w 0x15e427b880f0c32 0x40c3a1844d0afa 0x264c429890f128e 0x269c36647d3909e) (w 0x15044278619107a 0x243c3a1884d0fa6 0xa8c4c98103128e 0x2d82366c5cb0012)) (q (w 0xe4c366885109ea 0x240818a090e86 0x172c48782a3128e 0x18444a342a39326) (w 0x2bfa151c2a30d9b 0x11cc5fa46798cf2 0x19e632a86788e87 0x25bc65f89e50e35)))))) (q (q (q (q (q (w 0x133442880e30326 0x243c4a38141101e 0x20bc1058eeb00f6 0x6242248cbf027e) (w 0x59429688431bde 0x5042fd841b0afa 0x13cc50b8afb101e 0x172c26684f709da)) (q (w 0x213c42582a3000e 0x264c4a38619107a 0x28f2224c851121e 0x32fc4c5891306be) (w 0x2b3238dc90f0c32 0x4041be8a050656 0x1b743dc880f0e8e 0x1c6c42187f50e9a))) (q (q (w 0x10cc22c844d0282 0x112449d857902ca 0x1864427884b0d62 0x21444878993128e) (w 0x1b762798b7e8893 0x251c36e893f0891 0x1072224c90f1326 0x16c0288a410bfe)) (q (w 0x257c6d0405180b2 0x26641c287930656 0x12fc17181a514de 0x13a40288431072e) (w 0x20f40b2852d1086 0x5041f886190afa 0x13dc2768a17101e 0x172c48786b1099a)))) (q (q (q (w 0x251c42582a31326 0x214c428884d109e 0x1d0c26040518892 0x1f8c4a3842d0caa) (w 0x15e4219862f0f5a 0x177c2d1890f0d62 0x212c428899300a2 0x2134427844910a6)) (q (w 0x214c28f867880a3 0x264c428844900a2 0x146426884f1096 0x243c5b981410f15) (w 0x126c5158a968547 0x2a541518b61094a 0x251c36e805109ea 0x251c308890f1326))) (q (q (w 0xa8e0f7884080a3 0x2702224c3d708d9 0x6a60d881a90902 0x1464a3860b00a1) (w 0x1420d8c3d10775 0x97c31840518c2a 0x146028894689d3 0x210a296c1911085)) (q (w 0x14441f45cb831e 0x1c6e305894680a3 0x2f843a1c6191079 0x19544a388e30f9e) (w 0x160c42785a30bbe 0x1c6c30a8df11096 0x21344288947121e 0x164c5c28c108e9b))))) (q (q (q (q (w 0x1ec43c887e30f96 0x168c2c1862f0f5a 0x213c30a85df1096 0x21343a6843308ae) (w 0x1444a3890f0d62 0x214c36688510caa 0xbc42e5880e8d9b 0x172e028890f05ee)) (q (w 0x504343849b1455 0x251c487899309ea 0x264c48786cd152e 0x164c0d787428d9b) (w 0x27742d187c70f22 0x212c2c1860b109e 0x15f426685cb0c2a 0x243c02889470af2))) (q (q (w 0x243c54b8851109a 0x126c26045cb9326 0x50450b842d129e 0x264c2e58457089a) (w 0x184448786cd128e 0x7bc2eb444d928e 0x172e719884688af 0x212a296c25f0a59)) (q (w 0x1c6c42786150cf2 0x214c428851f109a 0x264c4a386dd127e 0x251c308890f089a) (w 0x1b361d6893e8cf3 0x1a1a36ec2051079 0x14b46a7471b9a3e 0x14448781af0486)))) (q (q (q (w 0x28842ca452d909e 0x14b403d8431072e 0x1f5420587170f22 0x6bc34a83950fbe) (w 0x20f42ef8653094a 0x186442786871096 0x1ac4426860b0c2a 0x15fc02889470a3e)) (q (w 0x214c33c899309ea 0x1844487844d127e 0x13d44a38b7f128e 0x1464c9890f0cf2) (w 0x1440a084a50d0d 0x264c4a3867909ea 0x1382028c90f089a 0xd04501444d8102))) (q (q (w 0x14b615d857a89c3 0x239233cc3cd0981 0x1ad4463469580a2 0x8426446b18d7a) (w 0x1adc462474d804a 0x2964426478b8d6a 0x5cc4074791908a 0x1e4e760884882e7)) (q (w 0x1ec602881af1cd1 0x37a23dccc47109d 0x28941c547cb8312 0x1ac635888c88f9f) (w 0x27c23e9cd6f1161 0x11942bf47db8bbe 0x11940c6857e8fbf 0x111622288488fc7))))))) (q (q (q (q (q (q (w 0x20be06d80fb0245 0x213a451c38f1701 0xde2454c845087a 0x1af444d48d584be) (w 0x1af445f48d7913a 0x1afc44e48db9182 0x1af442748e5912a 0x1afc45748e790a2)) (q (w 0xc2441e81ef10ba 0x1f7e0c887de91e3 0x243e45d86bd1171 0x3652489cd890621) (w 0x13cc49f4933830a 0x252e73c8882928f 0x1f844468171106d 0x1f860288a551296))) (q (q (w 0x252e40781691049 0x210a4aacbd910a5 0x1e2c358494b9296 0x200c0d787f68d63) (w 0x1fde6cb8c488f17 0x227a401c4f70afd 0x213a4c5c8950d72 0x264e429884d1a66)) (q (w 0x18da4d8c7d31169 0x127c54749bd84be 0x305412049bf8932 0x22e40d7886a93bb) (w 0x3a6471788b493e3 0x20940b687f293f7 0x310c5cb8b6e940b 0x1f646be4a19869a)))) (q (q (q (w 0x14447447d9869a 0x2a3c4df892491d3 0x1c74396877e944b 0x12d602884b48e3b) (w 0x15aa2b7c0510add 0x14428d456b80a2 0x146602885188a37 0x15b228bc0510a2d)) (q (w 0x1442b4456d80a2 0x159e02885668ad3 0x12ea25cc0510971 0x14425b44bb80a2) (w 0x1476028851c896f 0x109a396c051122d 0x144214442780a2 0x109602884248853))) (q (q (w 0x265a215c0510855 0x14452a477f80a2 0x1d160288744922f 0x294a2a6c0510a99) (w 0x144542499780a2 0x28f60288a869473 0x1bea475c05111d5 0x1443f346fb80a2)) (q (w 0x294e0288a728fcf 0x1aca485c0511215 0x1441d546b380a2 0x246e028891a8757) (w 0x2a0a52ac051161d 0x1445644a5780a2 0x29260288a4894e7 0x2ba253ac0511619))))) (q (q (q (q (w 0x1444774a8380a2 0x2a160288c1c91df 0x2782543c051176d 0x14447a49e180a2) (w 0x2a460288b5691eb 0x1baa559c0511565 0x14454c46eb80a2 0x1f9602887e49533)) (q (w 0x1e1a3ebc0510fad 0x144360478780a2 0x2af60288d9a8d83 0x3612564c0511b0d) (w 0x1446e24acd80a2 0x27de02889f695d3 0x377a3f6c0510fd9 0x14446c4af380a2))) (q (q (w 0x2bf60288c6491b3 0x2b0a57fc0511b19 0x1444a64ac380a2 0x24c60288930929b) (w 0x39aa580c0511751 0x1446fe4b0d80a2 0x2c460288dd8961f 0x2eb20bac05102e9)) (q (w 0x14476e4b1f80a2 0x2b160288ac49673 0x293a5abc0511905 0x14460d4a4f80a2) (w 0x2dfe0288cba96b3 0x1f23ddc0510f75 0x14410d407d80a2 0x26ce02889b28437)))) (q (q (q (w 0x38fa0ccc0510331 0x14433f4b8180a2 0x1460288e028cff 0x1cba5c2c77b1215) (w 0x3744321472f8266 0x12e25d0ca3118d6 0x172c41f4ba38ede 0x1ede3db84b68b97)) (q (w 0x2ea642986bb1085 0x15e25d6c47d0975 0xe9436a4bb79c5a 0xf0c72987531096) (w 0x3a425b84bb099a 0x35c147883f05c2 0xc444b9806500d2 0x1dac0a581310292))) (q (q (w 0x1df43bc86f10dc2 0x3624295833b150e 0x214c407884108fa 0x5946bb87f3104a) (w 0x35e0c8818f0312 0x182c5124131908e 0x16d424d8c6b0293 0x13d459f868b0d0e)) (q (w 0x4c609884f5098a 0x126c54b863b0d05 0x32424584890932 0xeea098c131090e) (w 0x2a242608b3f0c12 0x211a0a5c0d7108e 0x4c406b814b09ea 0xd1c5fe40d78c16)))))) (q (q (q (q (q (w 0xb7c0de81090346 0x2ffc62b8d0d05c2 0x181c1068a628263 0x68c1c2863d0d0a) (w 0x1c06b8bff18ae 0x52c4b680088297 0x33d4191414b81ae 0x52e06b81890296)) (q (w 0x68c162863d0d09 0x35c5ff83850296 0x35c62b8bd118ae 0x1adc42740d78c1a) (w 0x6946f0414b90a6 0x16d61cf8bac890f 0x190231dc6b710a5 0x7ec119463d8042))) (q (q (w 0x1bc6035815a8c83 0x137e26f84e50ea5 0x16223bccc810d0d 0x4145de477d869a) (w 0xd4c039864092db 0x2ef660085c28c83 0x4225e0cc811b75 0x8fa5e2c003000e)) (q (w 0x2a845034bd7839e 0x2d242f64bd9800a 0x7542d845ed83de 0x2f5e5eb81b68b63) (w 0xb8a5f0c7171ca1 0x132434583d1154a 0xb9c19683789803 0x79c0f686d30336)))) (q (q (q (w 0x90c12081a7035a 0x4aa602c7470e2e 0x2c260dc15b119a 0x1a2c03e4c1d919a) (w 0x30e62098a1c985f 0x1a543a387d50cbd 0x197e35d83330df6 0x294a623c08b1ce1)) (q (w 0x47c0584c4992be 0x1bea62cc07502b6 0x4740724c658e8e 0x5840af84a30586) (w 0x1c192832300aa 0x7bc52b4c678276 0x149c12f874498d7 0x1d1668d8a1c8a4f))) (q (q (w 0x267a639c3e9084d 0x15d44cfc4310c22 0x320e23e88e89903 0x213a649c47d0a39) (w 0x214264dc8430d8a 0x102c1fa4ca183d6 0x32d6121883c87eb 0x2a1a65dc60b1935)) (q (w 0x37fa666cbf915e2 0xa6443e4cd380f6 0x338e27f897c99c3 0x2ea2523ca471655) (w 0x2182595c92f0e9e 0x24ba676c81301de 0x286c4be4ce399c6 0xbbc1bb4cef925e))))) (q (q (q (q (w 0x222440d886706ef 0x20741bb886899fb 0x125c67e85830886 0x1ef4325864f051e) (w 0x9443b887690e8e 0x3bc171886286ef 0x3a40d1881503ae 0x3bc17188668887)) (q (w 0x2cb40d1881b03ae 0xddc5ce80e90886 0x211c3068cbb08fa 0x5941958ba10452) (w 0x27ac35586530d02 0x14fc2fb8b3b174e 0x13345d48cef0c12 0x142427a8ce31656))) (q (q (w 0xdde303892f12fa 0x326a221c2990f6d 0x2b5425a437786ee 0x150c0c3857a8ed3) (w 0x206e5788bf88f6f 0x35ea341cc850d05 0x249424249eb925a 0x2cfa492c665090b)) (q (w 0x2b5664d897d06ee 0xddc49f80b50af1 0x2b5464d8ba9125e 0xdde23e88a4816b) (w 0x25f45d480b503d5 0x1a5459240b59936 0x146623e8518925f 0xdea4bec1a103d5)))) (q (q (q (w 0x1efc3f34ad598ca 0x24bc4214af18c9a 0x18d434a87ac964b 0x2cb613486329657) (w 0x1acc49789ab1229 0x242c3b78d3e922b 0x2ea61aa8c0a9743 0x24ba605c0b51215)) (q (w 0x279c3c84c6584be 0x211c529847d0f7a 0x15641bb49e7816a 0x294a1bbc8e912ee) (w 0x23a623e86d98db2 0x30b264dc1891791 0xd2c4994cbb872e 0x338e3b086b29267))) (q (q (w 0x280a677c32b0fad 0xcc0574cfd9892 0x150472f4d03811a 0x325415d858c9a2b) (w 0x347e01081229a37 0x349603a84610161 0x56a69bc60d0135 0x1d45194d3981b6)) (q (w 0x245a519c0a703c6 0x1dd44264d3d899a 0x21144208849109e 0x1e8c3594775904a) (w 0x1adc34a8a7e9a9b 0x33c1554a7f8bbe 0x355e225856c9aa3 0x24fc3f1c5070fc5)))))))) (q (q (q (q (q (q (q (w 0x1b146324d5b9bae 0x357621e856e98cb 0x15e435486650281 0x33c4324851c9abf) (w 0x355c61186328c93 0x2bb416c4c238896 0x34640d14aed825a 0x6843338c429ac3)) (q (w 0x35be2e58a389ad3 0x35ee1a88a630d4d 0x1acc3d183e90ba9 0x346e0c18d1a9b07) (w 0x37826c2c6950f8d 0xbdc4754d87859e 0x36ec5d98e529b1b 0x364e0408c729b1f))) (q (q (w 0x1f4619187d10641 0x21426cbc4eb0c85 0xfa428e497b92f6 0x3666422884d08fa) (w 0x1f5a6cdcc490d35 0x134c3a94d9d8682 0x338c3bb44cf899e 0x10ec21b87528eef)) (q (w 0x135c66f856e886f 0x1ae429a86ea99bf 0x24fc2b983e09b43 0x2e8c48543e18aea) (w 0x1f5a6d1c39f1747 0xccc6cd4dab8676 0x1f9632a87e49b37 0x28926d7ca430169)))) (q (q (q (w 0x16426d9ca9709ea 0x368c3ca84cd1442 0x36de1cf85830fce 0x175a6e0c0b514a5) (w 0xbc44384d4d9a9a 0x2d45924dc390fe 0x371638b86fa964b 0x37260d28dc78486)) (q (w 0x180a4aac95511b1 0x295a301c22f0d46 0x97c11f4a578532 0x1c5c6a782409ba3) (w 0xe1c2c4838a9bab 0x376635b890a8b13 0xc922e1c3db0b85 0x5fc62e49cb9396))) (q (q (w 0x377e52e846a98bb 0x37862a181830af9 0x283a6f1c0cb1c91 0xf76090812507ba) (w 0x2df2507c13902b1 0xfd2280c5010a0e 0x2d3c1198a1d00ae 0x2c26f2c2010bea)) (q (w 0x2e7c44f4df18316 0x36f40844df3916a 0x2e444244df589ea 0x32bc3dc88451723) (w 0x13340108df51896 0x37d462581949bfb 0x37f463d834b0232 0x213c30985a11766))))) (q (q (q (q (w 0x76c17180210b7a 0x15e43b64c4b976a 0x37f6044861918fa 0x42404b842f152d) (w 0x1db4010818f0322 0x1c6c5b08be51bfa 0x77c2e08c5f070a 0xa9c62b8b5d0f9e)) (q (w 0x2122217c68b0042 0x27ec41e8dfd82ea 0x3b7c5558109151a 0x25c02c896f1a22) (w 0x2ffc1118d2b012a 0x68c5b78d0f0692 0xa841538687085e 0x164520442f8042))) (q (q (w 0x343c1118d2b012a 0x8415081a316de 0x25402c896e9bff 0x25662f8d2b11ba) (w 0x2ecc1c28df50ed9 0x37fc15080951d5e 0x2561538021085e 0x317c42986191895)) (q (w 0x37fc04a826f1a32 0x25615082a7085e 0x18642858c4b10a5 0xa8401082a700b2) (w 0x2d8463e8bb6885f 0x2ed42e0842f0a16 0x22402c80210542 0x1d6a010c60d0c32)))) (q (q (q (w 0x1ee4426884507d2 0x214c2d08d11190a 0x18341508bb50d0e 0x210a3adc6130126) (w 0x10bc3ad48dd91b2 0x18345a0442f8c2e 0x10be217875b8c2e 0x10bc3ad86170041)) (q (w 0x10be2c18af08043 0x213c3adc6c31091 0x37f641e8dfd1897 0x1dac6724dff9aee) (w 0x375437d4e018fce 0x1ef46a14e03982a 0x36dc4264d439b82 0x381605a88471096))) (q (q (w 0x1fca4eec9d113b9 0x224a703c84f1832 0x385644c88970cea 0x38866e087bd1c0a) (w 0x2122711cd2b0715 0x1e4c71185538aa6 0x194c6a14e2382ca 0xe4c2878e278d0e)) (q (w 0x26764ce88ac9c5b 0x214a6ffcdff13f5 0x2134422884f15c2 0x38be702884495c3) (w 0x2212506c25f1419 0x18d412f881319be 0x15bc64e83370b42 0xe3c7164337816a)))))) (q (q (q (q (q (w 0xcdc219843107ee 0x26ac7028e150c16 0x249c3f387bf0d66 0xcda409c0b51216) (w 0x204c30386111152 0x1acc48589ab124e 0x337c4234337816a 0x182430a88a9101e)) (q (w 0x3f471180b5066e 0x24dc01181050052 0xcde424828f01d2 0x204e4508db7115d) (w 0x1aac75d89e10f55 0x1774128824f062e 0x32742d0862f0c6a 0x10f42388b810a3e))) (q (q (w 0x1efc4938e151026 0x1acc3f3890b1356 0x186430b884f1096 0xcdc41e86130c1a) (w 0x3a414780b51c46 0x41407e802305b6 0x35641274337926e 0x3a1c0ba47038e06)) (q (w 0x4140988dfc993b 0x8c19b870301fa 0xcde15082db126e 0x3a0c35581df07c1) (w 0xf864b789cb0bb2 0x214c5ce876f1bb1 0x272e2668847109e 0x209429587b91545)))) (q (q (q (w 0x1844551c84f10a6 0x2edc329843318fa 0xd2c4e5868716c2 0x16e42d085c10322) (w 0xe141c581a3176a 0x4c40748b6f18be 0xcdc15080fd020a 0x2a2c0d14131926e)) (q (w 0x62409e83e11d5e 0x1c0c098877d070e 0x8c16d82a1054e 0xcdc49b80290036) (w 0x2ac40c38e0e8263 0x1ee431843e18576 0x38ba3bec84f10a6 0x20f430c89cb8c2e))) (q (q (w 0x1ee44d5863104be 0x213c42188530d66 0x4c405a810501d2 0xa845da85a1126e) (w 0x3036606893a9ab3 0x36de0a08bab16e5 0xd0a1fbc53f07ed 0x68c0f1825111b2)) (q (w 0x1dac19583550d02 0x10343f386ab0d4a 0xfdc2bc84cd1436 0x30340b28db70862) (w 0x2b8a1a1c0b50c36 0x16dc0d1893f1752 0x2ea21fbcc2d0b72 0x18647174ae38a7e))))) (q (q (q (q (w 0xa846ac83f70686 0x41401182db01d2 0x4c419b80290036 0x80450e4029926e) (w 0x15e40d1869d07ea 0x2dcc1ca83d70b82 0xd0e50d86870d16 0x103c4218ab50325)) (q (w 0x28744a58409147e 0xcac18b83570e8e 0x14fc2f986ab0df6 0xd0e05a83430726) (w 0x2d44e88e071089 0x8c42078a1c87ef 0x2ae05583f68463 0x2ac1fbc4091871))) (q (q (w 0x97c42740ab8462 0xf844a5884312aa 0x26ac05581e513ba 0x2d437d86b30e2e) (w 0x17040ef85a1107a 0x18441a18bb51682 0x4c401486130c1e 0x24dc01180fd0036)) (q (w 0x213a055c2a1066e 0xa4309883d1c8a 0x2cac42742318262 0x1c6c2bc84330462) (w 0x16842e080ab1436 0x18441a18bb51682 0x8c15080290c1e 0x2d419b801b01fa)))) (q (q (q (w 0x388200dc9370262 0xa841478d8f0c16 0x24dc098810501d2 0x64a014c01b0c0e) (w 0x68c1ab86430506 0x2b8c5d386ab0d02 0x1d3c49f85f71676 0xa44bf85051436)) (q (w 0x3f419b81310036 0x6a200dc2a1126e 0x193432885930cb6 0x1ef43cb86071336) (w 0x2d441e8dc10d66 0x68c1098bff0c1a 0x214c2d085bd1096 0xa841478bb51b1e))) (q (q (w 0x350a014c01b0086 0x1a9c0308653143a 0xd540ff87130c12 0x35dc0f5819d0bf2) (w 0xa600d828f0052 0x2ae27785030211 0x351a098cc111069 0x13a20c9ce2b07de)) (q (w 0x2d444388b11362 0x8c65c088488353 0x23644414337816a 0x77c34584cd066e) (w 0x213c19582290346 0xa8438180b50052 0x6c101824f04a2 0x8c4422433785b6))))))) (q (q (q (q (q (q (w 0x2d40ef868b099a 0x212426687e08463 0x147c51188a3151e 0x68c5a0822d0d56) (w 0xcdc64f8b270462 0x1c0c30b824f016a 0x213c00182db0542 0x8c6014801b0406)) (q (w 0x2124412843d15f9 0x2d42858357108a 0x8c402c80950042 0xa4427801b0006) (w 0x6c00181091c46 0x185c6424231854e 0x13d4343868b191a 0x6c00181090462))) (q (q (w 0x20f2118c83d054e 0xb6c15080950e06 0x40407489ca866f 0xcdc41e86130462) (w 0x93c0ef8b408463 0xa845da80210c2e 0x6c101802905b6 0xa2c6f289e68043)) (q (w 0x4ec4a58d5b0202 0xa8414781a30e26 0xa411882350036 0x39a145c165070e) (w 0x1424332868b03c2 0xcde0b2894b1b7a 0x57c192841b183d 0x2ca42a1813b0d56)))) (q (q (q (w 0x6c150828b066e 0xa2e0b283870052 0x1ac05584490b01 0x4ec15d815f00e2) (w 0x142472343438006 0x7841a1894b1b7a 0x15ea1f7c1650b82 0x36f428484099c56)) (q (w 0x2d042db83431296 0xa9c1458bb507de 0xe1c014801b0542 0x194c70f428b82ca) (w 0x45c6e086870f7a 0x4ec423806b02b2 0x388c2228caf0202 0xa3c0b283870516))) (q (q (w 0x38a457b428b8036 0x5640af84a7022e 0xfbe5ae861a8687 0x2ac207c54718cd) (w 0x2ca409d871307de 0x81c50e43ef8006 0x2fcc3408c2d0c36 0x106e1c9840b082e)) (q (w 0x1a042f98c2d0c35 0x95c20d86a90d56 0x350a20dc0030156 0x129e5ae81df18be) (w 0xa8414785fb0346 0x13a634586870ca6 0x8b42db8b6f1a85 0xa3c2748601072a))))) (q (q (q (q (w 0x1a2c34386650ca6 0x8c411a83ef0836 0xa9c16d801b0052 0x17cc71b81a289d3) (w 0x1a2c35584e9169e 0xfbc20d86870cca 0xa411882350542 0x13a615382db0036)) (q (w 0x1a2a285c2070e89 0x129e3438653094e 0x211442786371091 0x129c0d1823304a2) (w 0xa2c147832500a6 0x142c28f868b0b42 0xb6c20d86870d3a 0x8c411a83ef09d2))) (q (q (w 0x6c15382a10052 0x106405a8e02894f 0x17040f08c5f072a 0x16c18e871303be) (w 0x199427484a703ca 0xfbc20d86870d16 0x8d400d82db054e 0x1a1a1f7c0290462)) (q (w 0x106e4fd88491a7a 0x106a253c1ff0465 0xa4145851f1c56 0x128c072441b87de) (w 0x5840af8687023a 0x39615082a70326 0x8c411a85b90c35 0xfbc1508bb50052)))) (q (q (q (w 0x21244548aa2823b 0x22a437541618ca6 0x13a64fd8849135e 0x13a409d806f01c9) (w 0xa8420d811d0346 0xfbc14580290036 0x13345c8884e80df 0x18141c98b61108a)) (q (w 0x183c5a0819d0b82 0xc940308a1d0bba 0x2ed42d0806f040e 0xa400d82a107de) (w 0x2ecc6fa406f8516 0x4242248a9681cb 0x263c1c28d2b023b 0x351c1c98e2b0052))) (q (q (w 0xc03780e50d0e 0xa2e15382a10036 0x1ebc2ee850b0f71 0x2094429834104be) (w 0xa4118884f1086 0x6c001806f01ca 0x297414582a70542 0xa9c07286871a8e)) (q (w 0xa400d80030542 0x18c4427428b80de 0x2d42d086950f5a 0x356c4c7868b13a2) (w 0x31d454e43ef8a12 0x32341f7810909ea 0x1aa435586650bba 0x8c400d8003054e)))))) (q (q (q (q (q (w 0xfbe145806f0052 0x1a742db850b0c35 0x24fc28286870d16 0x1bc14583ef0a86) (w 0x8c411a80290036 0x1c4c712854a80df 0x105c50e861b0b72 0x1a140558df50816)) (q (w 0xa2e0018b5b0d0e 0xfbe51a8c8d0d0d 0xa434585a102c1 0x3a941b541618d0e) (w 0x183c5a0819d03be 0xa84014806f02c2 0xfcc50e41618d16 0x170430d839506d7))) (q (q (w 0x199434f83f396ba 0xa400d81610e26 0xc6418b8231046a 0x586345868700de) (w 0x211442489bd1085 0x26bc222840b909e 0x2ed42d080290462 0x105e037876d0542)) (q (w 0x212442185271049 0x105c1a68445109e 0x1bc1958161099a 0x102a0b0c0290462) (w 0x11aa205c8491c36 0x1ac058861b07ee 0x77c2058165195e 0x17042d085b903c2)))) (q (q (q (w 0xd2c1ab8d27176a 0xc5c18c82a102c2 0xa4118823500de 0x5942bd41618036) (w 0x1bc18b83190516 0x3940148231046a 0xa8400d800302c2 0x1c8c6c843f7854e)) (q (w 0x213c421882510a6 0xc07286870ca6 0xc0728a5d016a 0x1a1c6a3832b07ee) (w 0x584150800301ca 0xa9c00d80290462 0x64408e43f780de 0xe4c1fb898f0b12))) (q (q (w 0xa8407286871a8e 0xc5c18c828b0006 0xa4118823500de 0x4760b082a70036) (w 0x1a1a145c4ff16e5 0xfcc34543f79bea 0xa2c1fb869f1a8a 0xc640b0811d0e26)) (q (w 0x8c411a806f062e 0xa400d8003054e 0x47670d884880df 0x1114657813b0de1) (w 0x77c053416182ca 0x4ec693806b03c2 0x8c60b28445195e 0xfce3fe8cdb1161))))) (q (q (q (q (w 0x102e0b280a7195d 0x6a43d58b711ce5 0x1a543f387ad0f2a 0x4743754417872e) (w 0x22c4e888dc8837 0xfdc6a284088893 0x7840ef840b0813 0x59400182a7176a)) (q (w 0x7fc0d1805500b6 0x1112274c2a10036 0x13a41a18337866e 0xc740ff80550346) (w 0xe1c00d82a1054e 0x3034222405582ca 0xd0e0b283250276 0x6c00182a70811))) (q (q (w 0x56408b86868813 0x32bc09d806b0326 0xd0c2048e23088a 0x1bc00d838700aa) (w 0x22c118405582ca 0xa845da8409195e 0xc5c0b2806f0036 0xcdc389419380aa)) (q (w 0x6c150819306ae 0x16220c9c0550632 0xc5c18c819312de 0x42202ac16500aa) (w 0x263c5db8d111456 0xc3b683f71a8a 0xa84153801b00de 0x77c30a8b408327)))) (q (q (q (w 0xa45da8193070a 0x1a2a0c9c2a100de 0x1aac08c88a318e2 0x3a0c7128661032a) (w 0x8c61a6838718be 0x2b2c055840f0329 0x8c40ce81df0d16 0xd341c38c5f0006)) (q (w 0x424568893e8463 0x8c46a2898f1abe 0x64c1a68c5f1a56 0xa8415380950e06) (w 0xa400d800305b6 0x267c389409580de 0x64e1eb85c107a2 0x1854308828f1c4d))) (q (q (w 0xef2118c06f012a 0x104c6294337897e 0xe3c1f883370862 0xc30a82310156) (w 0x8c6153801b00de 0xcdc03184150861 0xc055838f07e2 0xc6430886151c4e)) (q (w 0x2541478231062e 0x8c6153801b00de 0xc9441e832b0891 0x8c402c805b0126) (w 0x15403780290036 0x1df2049c095016a 0x8c64e886950f5a 0x168405a801b0116))))))))) (q (q (q (q (q (q (q (q (w 0x25441e82a1176a 0x24c010806f0c22 0x2ac38d408b8052 0x113c0cb43178832) (w 0x2ae00180e50156 0x6a2072c579032d 0x10cc22c84170ada 0x40405584c101ca)) (q (w 0x302c4938bb50b42 0xfbc05a86950f5a 0x4240368e268157 0x8c400183170156) (w 0x2d040ef85c103c2 0x15400d82a7051e 0xa845da85a1016a 0x1bc3088095107a))) (q (q (w 0x22c01480930042 0xb8a00dc06f0c2a 0xa840d18d631d7e 0x320c45040218036) (w 0x15667f81a28053 0x26ac3df83051525 0xe2a036c6b30fce 0x22e0b2806f84f2)) (q (w 0x35dc424898502e9 0x1afc43b4093907a 0x262a04ac85d11e2 0x213a055c8e51aee) (w 0x10a2072c7471212 0xf242d841978882 0x8c6139838a8353 0xd342c443058322)))) (q (q (q (w 0x286c3454317870e 0x343c0dc8d0c866f 0x32021a1c2e305c2 0x29bc0158ab90046) (w 0xc5c30a8a411dbe 0x2e6a1decb6f033a 0x186442243c98592 0x10260a6838a87e3)) (q (w 0x22bc207c1ef15fd 0x20f443b88b11196 0x105c27a8e00882f 0x76c61784cd0812) (w 0x184430a8a6f1536 0x3a441e817500fa 0x102616d8027034a 0x332420bcc0f070d))) (q (q (w 0x323a20cc175013a 0x102420c83851d3e 0x10262048c0f107a 0x1c3c49a863f1099) (w 0x18543b944199282 0x102403e82e105c6 0x10666a784188893 0x2502274c18914e1)) (q (w 0xcac1c282511b8a 0xa3c0d2883d0832 0x102620482e305c2 0x2b62293c1911c2d) (w 0x21022a5c38b03ae 0x184422485270812 0x103e0d2840e8813 0xe2c53682c11d4d))))) (q (q (q (q (w 0x10244244449870e 0xfc4422883d02ea 0x1626096815a8813 0x1adc44a8527113d) (w 0x125a2dcc89b0d86 0xc140c8838b0c2a 0x128c05f80e28bf7 0x199c1ad8ba50596)) (q (w 0x20f464e8cc8817f 0xe141af81a30372 0x385c0c580bf194e 0x16e42fd89fb1712) (w 0x27420482df05c2 0x261c29386b0817f 0xd7c13c838481c7 0x213c3618cc884f3))) (q (q (w 0x27407180bf0892 0x106442040bf8812 0xb8414781a5107a 0xe14195839d05c6) (w 0x2fc17181b903ae 0x21344cd8456873b 0x106638789f31096 0xf8c20c8d4f1281)) (q (w 0x210403b8a1b083a 0x67427a8577178a 0x211430881950232 0xd84350869f0232) (w 0x152c1c28c550d16 0x75c0df81db107a 0xe7405f81a50372 0xda203bc19f191e)))) (q (q (q (w 0x75c2a583850312 0x33140ce819f0372 0x2fc03b840913f6 0x102203bc40911ce) (w 0x1854619411991ce 0x1dc05f8845197e 0xe763338e92817f 0x112664584198346)) (q (w 0x46403b80bf0c26 0x102442786b710a6 0x2fe4c8838680ef 0x1f208cc97b00f9) (w 0x1e7c42644099306 0x2114305807688af 0xe2c3108ab680ef 0x125a251c92b070e))) (q (q (w 0x32e41508cfb0c1e 0x1f468c84488a97 0x184c30c88950d86 0x112603b834d109e) (w 0xa3c329899d15e1 0x18543088497172e 0xd340ba8385112a 0x16e6224883d00ee)) (q (w 0x8c55c87dd133d 0xac0e4822d1516 0x6c1718eed03ae 0x22542fdc615092e) (w 0x181603b834d070a 0x181436185fb1135 0x11242dc8987070a 0x2d02224c077069a)))))) (q (q (q (q (q (w 0x16e61c28ee91d5e 0xd2401084a105bd 0x102430a8cfb0b72 0x20f40ba88950c22) (w 0x17ee03b844913f6 0xb7c0dc8d170345 0x10242fd8d0f0042 0x2d82224c0770892)) (q (w 0x35141f7810918ea 0x199c33482471a92 0x70c0d18347070a 0xb7c0dc8cc30382) (w 0x263c68783430036 0x1f430c88d68213 0x91e22480770212 0x2a921a1c8e700f9))) (q (q (w 0x6c171459b8b36 0x166466e45fb85be 0xef442246058ee6 0x3bb462f822d0446) (w 0x1124123801b0c0a 0xef603b83430bf6 0x33ec3e8834d0941 0x259c42286110c2a)) (q (w 0xd0c2fd8247077a 0x25c467d424780ee 0x315c0d183470c0e 0xef6123807717fe) (w 0x17c4b886110421 0x33fc6868d7d0646 0x2ac204834d1d62 0xef403e824700ee)))) (q (q (q (w 0x343416e8d6c8157 0x17c467f81a30a16 0x462108cbff069a 0x62410882dd877a) (w 0x91c30480770156 0x33fc68687d08157 0x2ffc05582dd069a 0x91c306824700ee)) (q (w 0x1de123807711da 0x2a6a055c0e51085 0x3960ce88450c2a 0x222c44486751109) (w 0x22fc33a88b88423 0x222c2178888848f 0x68461442dd816a 0x10be26a856a877b))) (q (q (w 0x97445f8d971009 0x97c74d444984be 0x188613f83828c0b 0x2d231bca051085) (w 0x38c05a40d781ae 0x18860c5862081c7 0x2d0a334c6b916b1 0x1b146c8469d8d76)) (q (w 0x1b163618d568d53 0x3572381c1871a29 0x1afc10d47138d86 0x1c8e35a8a1e8437) (w 0x26fa20bc317082d 0x142428047458722 0x1d3e35b8ac48a03 0xf2028c6bd00a1))))) (q (q (q (q (w 0x5fc62c403d8722 0x1eae1c88dde8f3f 0x19fa3d7c6c316ad 0x62415f467f8d8e) (w 0x17b610c85ec857f 0x1122285cb290a15 0x1af46da444984a2 0x1f7634089248d8f)) (q (w 0xdf2036c6bf00d9 0x86a1bec36d016a 0x1af458f421b8ce2 0x1f9635a87e48fc3) (w 0x2e0235dc6bb1b35 0x119c01e48058d86 0x21760818bd8807b 0x1b23d5c3930f55))) (q (q (w 0x1fc44ae406d8ce2 0x1c7a3f8c899116e 0x20fa38fc1af0b46 0x6ec004488593c6) (w 0x304c3ef884891bb 0x24960c4857a91cb 0x23c409987b519e1 0x68c43b883119a2)) (q (w 0xcac1ad834d06c2 0x24a3dac8af00ee 0x181c4ce87b512e2 0x1824204807d1d62) (w 0x24e03e89870d7e 0x362a204c34d190d 0x21423daccbf029a 0x16fc32140938126)))) (q (q (q (w 0x202435e880691e3 0x27cc3248314900f 0x1d943ae86e112ee 0xfa404081ef084e) (w 0x133450b8cc08c93 0x10cc3d085790ed6 0x2e544cd864919e2 0x20f40f785c912f6)) (q (w 0x1f404981330c1a 0x192630480771096 0x68c3e882751971 0xd342048cff1a1a) (w 0x25ec2e486491082 0x1574664846300fa 0x10260498189104a 0x33ec1f484571081))) (q (q (w 0x1dc2ee85f1109a 0xb1424b4457907a 0x25ec30484570d4e 0x325c1c0825100fa) (w 0x1dc13a883d0102 0x115e049855d1992 0x24fc32185bf1d15 0x25ec22b85751972)) (q (w 0x118e049840900fa 0x118c35185f900a9 0x1f44bd84571972 0x335442540558812) (w 0x15602a83428813 0xd0e40586b51011 0x38e02a8b1501c5 0x2c740408e9d0685))))))) (q (q (q (q (q (q (w 0x15449580e300ee 0xd0c0408bec88af 0x15403b8457131a 0x205c41e434381c6) (w 0x201c35880811b16 0x15403b80e30686 0x212c6b2899881c7 0xd0e4238851109e)) (q (w 0x2202071c0e300f9 0x46222bc87f0d6a 0x372208cc055131a 0xda41c580bf04a2) (w 0x15408c8b1d01c6 0xe1a071c055070e 0x24ac0718bd100aa 0x24ac74e897b00aa))) (q (q (w 0x68a071c0550232 0x24ac04980e31936 0x214202ac11900aa 0x1af441b40939c32) (w 0x1af443f40e39072 0x154473411990fa 0x6942fd405580fa 0x20f412882431866)) (q (w 0x1541af8c8b070a 0x1c5c429819d0342 0x17ec647407d8d6e 0x18a42ca81a508c7) (w 0x1f43b287991402 0x68403b839f0b16 0x332c03b407d80aa 0x75c12a82888aeb)))) (q (q (q (w 0x317c1a68eed037a 0x68a12ac0550bf6 0x16fe2c580551bee 0x90a314c19f19ad) (w 0x6e42ca883d0c56 0x16fc0cf8c8f034a 0x1d7c38b879504aa 0x6442ba8a010eca)) (q (w 0xe7c2568055131e 0x92c144457580ee 0x1542fd8c5f03ae 0x1b0c2ba88488b7f) (w 0x167e6c5859e8aeb 0x192618b862b8716 0x1f431d80550aea 0x15d60dc883c80fb))) (q (q (w 0x102612a84090345 0x1a8e45685bf19a9 0x1a8a35ac4ad0811 0x1b0c02a86b5131e) (w 0x317c66a46a38346 0x1a8c0c8827f115a 0x1aba351c6c30346 0x38c4287860f1732)) (q (w 0x143e02a81910316 0x16dc2878617197d 0x2d345d2835b1bee 0x154351819f0cce) (w 0x15431d8649095a 0x33d4537407d80fa 0x17ec31dc96f0a1f 0x3662324c0551866))))) (q (q (q (q (w 0x332c21383e3143a 0x1c3c38a89770ec6 0x25bc0d2812d0486 0x15403b841f0bf6) (w 0x183c6bc84268d47 0x1b0c03b841f19b6 0xa4c32e864e8d6b 0x1a436a80670ea6)) (q (w 0xa7405e406780ca 0x19c075812f01a6 0xc4034806508ea 0x29405183a10732) (w 0x203c6658cc90852 0x1d8c35a898f1082 0x1c3c38a87bd0dd2 0x1a8c64781a50486))) (q (q (w 0x198412882230c92 0xd7c6458385107a 0x1b0c0a2807704f2 0x36bc0b2819d0342) (w 0x1adc429805500fa 0x1a2c2db850e8063 0x88c50d839512de 0x322c62f8ae30516)) (q (w 0x1542fd88ab04aa 0x19e1e8859a80cb 0xb6c0ff8d7d10a5 0x19c2648bbb0346) (w 0x1a1c3458a4d03b6 0x65403284f50212 0x1542fd86b7013a 0x166400d8c0080d3)))) (q (q (q (w 0x13d42df868b12ce 0x17ec0c880651016 0x152c0d1406580aa 0x317c13c827f04e6) (w 0x1a403289fb1002 0x2ef2032c6b70d86 0x248427e81d7123a 0x27ec4508c5f0202)) (q (w 0x19402a85fb131e 0x19c58240658d86 0x13d43458ba5191e 0x19442380550516) (w 0x1963ad81450062 0x214a033ccb9191d 0x1a1a032c6b700ca 0x22ac37684f50592))) (q (q (w 0x1541c38317116a 0xc5c1c58daf0b3e 0x51402a803100ca 0x20f2018c6b70d86) (w 0x1dc64582791826 0x19c60a857480cb 0x18a403b841f0322 0x1f630b8df680d3)) (q (w 0x1a460a81a3107a 0x15403b841f0322 0x1a642980651092 0x1a46d7862b10a5) (w 0x152a034c6b70d86 0x75c68681a304b6 0x214c62f834d00ca 0x1adc01880690bf6)))))) (q (q (q (q (q (w 0x20da018c84f00aa 0x326c032c83b0d6e 0x75c31581a313f6 0x15418b838b1b5e) (w 0x62441240698062 0x1b0c42480690062 0x17ec7054069909e 0x118c02a40a380aa)) (q (w 0x2f66ff8054814b 0x1f602a819f00f9 0x17ec4fd80bd191e 0x209205ec05500d2) (w 0x34e05e803109d2 0x34c0328c9b191d 0x1a42fd80bd0062 0x11d425b403180aa))) (q (q (w 0x1acc21089ac80cb 0x94401888471746 0xb8407480770b42 0x336427a84cd0582) (w 0x8a40d182c90d0e 0x371c02a83870716 0x6941648cc3107a 0xe1c11481a3017e)) (q (w 0xc402a838b04a2 0x1dbc0f6806480d3 0x242c57f83a10732 0xe5445383fb1746) (w 0x13fc41e806910fa 0xf6c07484cd09ea 0x69417086871986 0x2fc16082c919b2)))) (q (q (q (w 0xc5c01880770346 0xe1c1c5822904a2 0x1541c58eaf00aa 0x212c6d1884680cb) (w 0x24d44bb8a7280d3 0xc434a8a530faa 0x1944298189104a 0x331c03240bd9082)) (q (w 0x17ec0e18980817f 0x306442740d380aa 0xc412188e10f5a 0x34c2d080bf034a) (w 0x17ec0e1883d182a 0x1940c88055017a 0xe12032c077083e 0x19205fcb6f179e))) (q (q (w 0x17ec0df80bf04a2 0x16e2032c055017a 0x19405e80550212 0x34c1a384a081a7) (w 0x15405e85fb00ca 0x10244a4884680cb 0x2f1410485db07c6 0x3054266869f0b0e)) (q (w 0x13d441e8191131e 0x31540ed868b0c36 0xe141af81a30372 0x317c1c580671972) (w 0x1dc20f805500ca 0xa3c6c4878680cf 0xcac420806705c2 0x13a4018838518be))))) (q (q (q (q (w 0x322c619406780ca 0x1543148df70346 0x3a0c645863a817b 0x31540eb86670346) (w 0x13a403380bd0bf6 0x1a2a033c05500ca 0x198435585730b32 0xd340eb81c30322)) (q (w 0x19402a85fb062e 0x30546e340d380ce 0x944018841f0322 0x2b62075c077107a) (w 0x18a40d280eb1c2e 0xa22075c06501a6 0x18a407580a30a4e 0x68a051c06501a6))) (q (q (w 0x28c03ecc8b00fa 0x28e03280d30c52 0x317c1af8cd50345 0x19c05183851972) (w 0x232c601406580ca 0x1acc4a2814d1002 0x2940ba81a51162 0x1941c58031107a)) (q (w 0x68c66880771972 0xe1465c8c5f06be 0x19c314807c80cf 0x20f40ba87b480fb) (w 0x22ba051c03100fa 0x28c30780a5081e 0x1f441e817510ee 0x9440328031017a)))) (q (q (q (w 0x5d4014407d80ce 0x2ae428f812d0062 0x3a0c4b781a3045a 0x75c032824b0a96) (w 0x1f403380550bf6 0x288c2ce84cb107a 0x25bc0d1822d1572 0x152c7418d7d0036)) (q (w 0x19c2fd81d70496 0xfd2014c07d00aa 0xa430d8a1d0a16 0x3a0c0d1822d1572) (w 0xd340eb824b0a96 0x107c033807d0bf6 0x1282014c05500ee 0x1946fe4067833e))) (q (q (w 0x1de42e1868480fb 0xa45cd8cd1058a 0x17ec16f807d0c2e 0x1fc445240a380aa) (w 0x2f63f68852814b 0x29620f87fd014a 0x213c05288131159 0x9cc0048d5311fa)) (q (w 0xe14074816504a2 0x1dcc16482e1070e 0x1dc01480310942 0x154032861718aa) (w 0x28e03e80a30382 0x28a052ce1b0dd5 0x2122051c07d0c26 0xc4052406580ca)))))))) (q (q (q (q (q (q (w 0x107c03287fd0052 0x19c0e4406580ee 0x17ec05180030052 0x9cc05f406780aa) (w 0x1542fd80670372 0xf2462a406780ca 0x9cc1c280670052 0xda2052c06500aa)) (q (w 0x2944c8824f03fa 0x2241c2838b030a 0x194051802904e6 0x332420b40a580ce) (w 0x275205fc09d00aa 0x29bc0cf819d1d7a 0x20f40ba80bf0392 0xc40328067014a))) (q (q (w 0xa605180030052 0x105c001824b14dd 0x15401481650716 0x185c03e40298146) (w 0x35dc42940298052 0x2ed2032c0550052 0x1ae40ba406799b2 0x125a032c0651092)) (q (w 0x2fb203ec0290c12 0xa2032c02900ca 0x64458a40a38c1a 0xa42518054814b) (w 0xa413a807c817f 0x133427a806880fb 0x3a416d8bc10ef2 0x68c02a80d700ee)))) (q (q (q (w 0x19405f828104f6 0xb8a034c07d0052 0x20f460a80691b92 0x1dc20f825104ea) (w 0x2fc02a80d7014a 0x82034c02900ca 0x1540148d7717fe 0x28c4eb8c328043)) (q (w 0x35dc16081890042 0x2fc0348055070a 0xa4304802900ca 0xa46bb80668043) (w 0x19602a8069070a 0xa4032860d0eb1 0x8417082df004e 0x5dc43b402180aa))) (q (q (w 0x1562ab81a28053 0x1960b2815d1295 0x50c09f805302c5 0x4940c5804080cf) (w 0x2da43524069824e 0x1f60eb82e280ef 0xfe2051c0590285 0x31fc6f940bf80ba)) (q (w 0x1112069c89f118e 0x2ee2075c16502be 0x261c45888b311a6 0x49e44288508213) (w 0x2312097cdc310bd 0x4fe435888d05e2 0x50e4258d2110a1 0xbc434e414d9b0a))))) (q (q (q (q (w 0x213c13487f282eb 0x20ca0cac84302ef 0x237c41741b981f6 0x76e20d88488393) (w 0x265441483411101 0x19e033815c83fb 0x267a0aec39f0969 0x1b3426042099bc6)) (q (w 0x9566588a6a8497 0x1b7c25d425b8f26 0xfc073426985b2 0x221c0b68800807f) (w 0x220a073c16f1062 0x12d20b7c88d087a 0x10e46d442799aca 0x7da18bc56b0ade))) (q (q (w 0xc44187804b042a 0x203c181885086d3 0x244a1d0cd010733 0x252a1e4c8250662) (w 0x18021fac34d06ae 0x150c355860d1562 0x184c6ca85531296 0x1e421fcc16507ea)) (q (w 0x2bc423847d0122 0x147c2a388cd11be 0x36c5fe8bcb0246 0x28ca1fdc3570c26) (w 0x313c0dd8d031856 0x184c1fd8009011a 0x2d42228357164e 0xfe46ad80391b4e)))) (q (q (q (w 0x369c62f8165033a 0x368c30b884a8377 0x4ac0748847099a 0x2d401c88330372) (w 0x59463d844501b6 0x11aa048c091108a 0x2bc053841507aa 0xe406d80910256)) (q (w 0x2460b28c7b088a 0x11ac0a983d50255 0x313405780a7082a 0xe430686190122) (w 0x5946d38c7b088a 0x127412683248123 0x59463d8849011a 0x28cc06d88dc849b))) (q (q (w 0x11ac1c883d50256 0x1054035860d0c32 0x24412680af014e 0x369c63d8039088a) (w 0x3124270409182ca 0x213c426851f104a 0x18343098dd7194a 0x210c05a81bb10a6)) (q (w 0x246048816518f6 0x6ee42689c714fd 0x14f46288cab1add 0x20fc032870305de) (w 0xc8c47c828f0186 0x210c05a8007101e 0x5946ca894b0272 0xe242a94065800a)))))) (q (q (q (q (q (w 0x154c1a5816a8187 0x6ec429424d9092 0x27cc4cd8d328377 0x2114425884d14a6) (w 0x183430c8617109e 0xfee32a8a7e87f3 0x211c2e584db1b45 0x2d430983f88813)) (q (w 0xfd4429824d060a 0x37a423283e0849b 0x213c08787e0860b 0x20fc23482f705ae) (w 0x69400e81c1015e 0x211200ec08d02ca 0x18640f287b91b06 0x1b6c00e824f0c1a))) (q (q (w 0xc14428897b0fce 0x5940328009011a 0x2c9c425884d101e 0x214200ec853049a) (w 0x7406140658fc2 0x1eda00ec24d02ca 0x214418188eb099a 0x150c56783050ca6)) (q (w 0x365405a88430aa6 0x9344078165003a 0x194425401d8c2e 0x28e40878617060a) (w 0xa3c150883f05de 0x2d413b884f101e 0x369c13985531086 0xc82032c165003a)))) (q (q (q (w 0x93400e80650492 0x36544a5401d8c26 0x760b2824d003a 0x1961398c7b11ed) (w 0x14ac67e860d109d 0x30e309884d0682 0x43e485877b1b31 0x2d40618d5b10a5)) (q (w 0x111441280651086 0x30e0b2801d00ca 0x24600e819f0121 0x1fb450185631091) (w 0x49c1ba83710a12 0x32b409080e905aa 0x1f9c019895f0db6 0xa9441f800914a6))) (q (q (w 0x2d40b2828f0542 0xfc2124c0df1086 0xc840f2884d1b06 0x2d442787b90492) (w 0x2134429816500ca 0x24470e8b270c26 0x926306801d0186 0x35c43068d310bf9)) (q (w 0x68c0fd80730466 0x59459382491b4e 0x30c0488e1d0c26 0x92606d8a0e8467) (w 0x133407e812711d5 0xb2c09581210ca6 0x34ec0198851016a 0x35a406f82c51ada))))) (q (q (q (q (w 0x68462180650c26 0x19670e860d0c26 0x236046803316d5 0x369c0d18d710012) (w 0x38741198b2700ca 0x59400e80910186 0x196204880e803b 0x24662884690f55)) (q (w 0x150c3db8a451425 0x285c22c80908187 0x3702048cab11956 0x4045a2423392be) (w 0x846ce8842849b 0xcac5c3884284ef 0x1eb43ea8a0309c2 0x1d3c34a8653138e))) (q (q (w 0x209428f884d0f72 0x214c42786b70576 0x1cd44b942cb927e 0xf8619d8d89150e) (w 0x1c721f8c5091b7d 0x183c16543f98532 0x214428f87d68597 0x203c0c788ec8813)) (q (w 0x214441f812705ee 0x105e23e891a881f 0x3052165c6090595 0x20f44a6841b8c16) (w 0x52221cc25104ea 0xe22231c2cb0ae6 0x10e2235c85119de 0x147c231846b050a)))) (q (q (q (w 0x211c42982cb1096 0x25ec4e3880f082e 0x105e41f8851127e 0x2094421894b1375) (w 0x105c0a6884e8873 0x147c40782f70872 0x214416588530576 0x20fc49f89c712f6)) (q (w 0xd045468842829b 0x147c0a687d70656 0x214415d882510a6 0x147c4288277127e) (w 0xaec412893f10a6 0x194c6248698829b 0x210c1a080b50a3e 0x24fc42982bb104a))) (w 0x4ef 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(11,59485062437019035034756677438475403335),(12,130868802688602808906743815),(13,1121499123834839191),(14,102816082436129),(16,1581239),(17,12282093703),(20,8265006138415116664865),(21,1035937327380496551),(24,131954348843137),(27,65289410570967669760229511),(30,72845750544066088493457553),(31,534854177456125712586318774425),(40,544997684231667760),(42,1139531664017686696),(50,64684246648843011349078095),(51,66497856892333821558685842),(52,534850550383464911527149207686),(54,5111761502069724527681245322559536),(55,106114483224721),(59,139104597278893),(62,100617193595030),(67,2877773149089082458118),(69,106114483101729),(70,435807790716356108556700885127),(71,113809252556943),(72,1013428124397052049),(73,1666468209958248498),(74,74962034901242087692312619),(75,113261375783055),(76,12618009843415447429145),(81,102264984453263),(82,132506252222609),(85,15975961337299915366432),(90,1572993),(94,1134969235685638192),(95,128656686538895),(96,4787193422950786419182440184782988),(97,76473598008643490063556753),(104,64383048328715367900954771),(105,827020117424760866123138695182),(106,118210050842771),(107,1121528813467213953),(108,37783396483989687744757812),(110,1139539363686260893),(113,1117024659453255708),(114,824256600022032462),(115,1008911880117420065),(117,67707963330606158870315041),(118,8855450581309045489808),(132,7626800101776549316084055187292256),(135,1053955571093004314),(136,11806479223652350337056),(140,1117024661466521658),(142,16913268829),(147,136352328237113),(151,9150449853955188408377),(152,111834272093205015187308572),(159,9150666030035837517881),(160,123709286916303),(161,113648177664733993184927800),(164,8892366592952831238344),(165,16913399937),(166,136354543149256),(174,12618036865563303231567),(176,67707963330605608711839777),(179,85772108693537),(181,85772108308513),(183,8855365002463449587776),(185,83567246057489),(186,96718677800160054364004384),(187,131951059542065),(201,42041886263636132842896750369305641099),(202,131954281414705),(203,12322933991431280402446),(204,74962256289190918019350625),(205,222104838832168),(212,36271648864106050285371436),(216,1049465170840576134),(218,10847144907794660253719),(219,6125540256393235927987932551790632),(220,7932807100959110078600),(221,1135043461243609148),(222,842273747176317063),(226,127005875183751),(228,64987289796530653948436616),(236,126455515504777),(237,1135030259990265888),(245,139104932995244),(249,13355924648406880313355),(251,32038452888361113923944458),(254,1135009371148263485),(260,66800826311596911606595739),(264,111834272426525269655289906),(269,1035928528602734689),(270,1747432393037717551),(274,1053958323832209555),(280,106114617442449),(281,3121344),(283,777520038636113978410867761199),(291,111834493805477343403892786),(292,56826413324833400894414988),(293,76472860120872743933198543),(294,8597223188624259342489),(298,8265010639266032779297),(299,119310837670039),(301,1008912431550955553),(308,26297162157928486757777430),(315,1103505618596593856),(316,12618608887587232473170),(323,4868293345967603203088656224075916),(325,139104932864213),(326,1053968769527603264),(331,11437247068317056942099),(337,102261762416683),(342,118211593576471),(349,123709890822301),(351,9335169517712632610973),(355,8154433764212744593544),(357,127008694313160),(360,1378133375638200343),(366,8634112159971266789426),(370,968374537145409671),(378,1842038771873669164),(382,1139516820207960209),(386,1121520013012082833),(390,916185040805901156987932467227),(395,1010265462251925877840346210336),(399,846779545691775003),(410,109415387598432267886133290),(411,136904768757964),(417,108208011521560239842902054),(418,37478951172067865624117276),(436,6368939076971017257972522568499240),(437,1062978718434410635),(443,126039150734892282709401626),(446,1441187618913386528),(454,36271058496239748084465688),(460,136349642924089),(462,9335174029561348759733),(464,9150553435097082110009),(468,916151798998420677817390448690),(469,827042477460455760500823244872),(474,118211392749703),(478,1139513522277163178),(483,1080987069898670224),(484,1414216049263861810),(487,995413729243398294),(491,16711819465),(494,8154379702874804502676),(495,1049431081818857606),(496,47152719065365214856142877),(498,3099408829990284967942),(501,1121520016703504534),(503,16711835794),(504,9187491972433707212945),(505,1080987069696835665),(506,1139514622124163105),(507,9187577550721627865222),(508,563016477834666013),(509,563016481458970684),(515,37480722275694266527842348),(516,136354273927228),(517,67706930240855147390500897),(519,9150670551777742864441),(524,76473745650166569039659176),(525,132500815208463),(530,1504246261309063238),(531,1504246261309063182),(532,1504246261309030414),(533,1504245711217672206),(535,106390195037559124419862560),(539,1837530776011939919),(545,26599578134318276101464086),(546,123158188490785),(548,584378429263391017159820189743),(550,37783101309046414865981457),(553,74962293209714411527602344),(555,1135043458022514746),(558,15705358435),(559,8302003221998886633617),(567,100949475365906288218857486),(568,12987016787981905813536),(570,3210107309380807507974),(575,123709622419609),(578,8486475167988299972808),(579,891425033308082321392344514600),(585,96718788228419618550841369),(590,7084391982655930638369),(595,71333560175304735051579531),(597,73752592536779443454320793),(603,1540279456911474710),(604,1540279456911376406),(615,1837521980254511180),(623,1837521980254421017),(624,114852565058373786924490781),(629,132505379938449),(631,136903762043084),(640,1139539913442271385),(641,136903761952921),(645,1062978717293699211),(648,1013424279059169433),(651,190221686292554),(652,190221686333466),(653,190221686226970),(654,190221015138330),(662,1013428676837245085),(663,1837521980522823709),(668,1925222),(678,12987016787981636993041),(679,138553297805468),(680,68727262158908),(681,123158188458017),(682,12987052816778052313120),(684,1558304301116940314),(685,38689574294818503111663663),(690,1558374127755821082),(691,12987084341976316444752),(692,12986944727638820388896),(694,12987084341976316379168),(695,12987084341976047943712),(698,100616656707630),(708,8117288054694178029595),(710,1085491220019675289),(724,36573880323514957748928556),(725,13208413748962376736809),(728,36271648864101102483046444),(730,1540287703248658454),(738,1139547610761617589),(739,1117024664621359281),(741,117659959230487),(757,37783101318056363772248104),(758,60486364449180741304786930597185806368),(765,136901748514982),(769,130307833176253),(770,72544183090809514660061227),(784,869298093518168209),(795,105563586428961),(798,14429577351),(799,11585037196439035723823),(800,71333523232276441975726225),(815,37783396483980339681173563),(816,8855504605810728960144),(817,112443752373287389384572978),(820,12987070831177165439005),(821,1139547060938743981),(826,1666390692912095282),(828,972895731106586825),(831,36574175444400737622622240),(833,75264635318065312367788238),(842,3383424),(846,11806479192865622130720),(852,11806425149670160719904),(856,138555110064257),(857,3473536),(861,563009333223759931),(864,544971292731113504),(866,12987016787981905428497),(867,7627097172625338603273428251639856),(868,213856219643910),(869,106115489964203),(871,218254266155014),(872,213308745809960),(873,222652312666118),(875,224853617901608),(876,70376529477682),(877,3449143),(878,129205167022126),(880,3547451),(881,11142698173774585741350),(882,216057524879400),(883,126447528566823),(885,576514084792041504),(888,66496823744058005491163275),(891,3350817),(892,220455571390504),(893,3539072),(894,7504798598752546588746912274677800),(895,3187015),(896,162181455118376),(898,3186987),(899,218258695880776),(901,164378196393990),(902,1139544862318485692),(905,12987016787981637378080),(907,3547439),(908,3186995),(909,76171514195260714602135752),(911,316949224232528772159135670297),(913,13872514559909296537625),(916,3547447),(918,1020099166546597742856454406176),(919,32340979549718945017864206),(920,3615931166055465304090),(923,13872496542762679066649),(924,108202661326189092844003375),(925,136355885244595),(927,1819489987075645487),(928,8486470661086043586694),(929,1695790),(930,1035949424760234190),(931,3547457),(932,11806479192865622130736),(933,3099395317538511470598),(934,118761685377159),(935,563013732679901276),(936,68725987016736),(937,224306009833544),(938,27808503850348464511860761),(939,139101174472872),(944,3481935),(945,3514703),(947,1139534415280079048),(948,4280086026248449048646),(949,3449175),(950,123158255870139),(951,3514711),(953,9298280541413661106343),(954,72544183262023825264705568),(955,4722848424660461813839),(957,3514715),(958,111230473644551595707138096),(959,562985690770702365),(961,309519165923789313519502458912),(962,111225344855148633803726895),(963,576493741612089370),(965,8486322008206566809616),(966,222108463186019),(968,1053955571093045330),(969,123155504037921),(970,3449191),(971,3481959),(975,4462667441652123926058495919726737),(977,3481963),(983,37783396483986388673036367),(984,4722830383870988599310),(985,139102985822269),(987,1139534415279661201),(988,131957099831405),(989,576527279736946744),(990,3416435),(991,3449203),(994,96718788228419618752167965),(996,1062978718367301770),(997,1121520016233603229),(998,7084252354570109820987),(999,1121515067424448672),(1000,8633923006042299809964),(1001,8855491120847081283680),(1003,68727597662268),(1004,9334921798841399476370),(1005,109412398870107954765848623),(1006,626472924550627491053938786504),(1007,1013428676904624273),(1008,544997684231733304),(1009,123708548259985),(1010,68727597793372),(1011,3440768),(1012,1085437885853401175),(1013,576517383058546767),(1014,563012083009585200),(1015,106115489980561),(1018,864786795631353905),(1019,7969961829223347151000),(1023,1139544860908814445),(1025,1013428127618302105),(1026,508960090113040416),(1037,1562812848210927671),(1047,65289927079803932852248712),(1049,5792966772361025167496),(1066,100949475365906288218857546),(1067,783705505234690097),(1069,1121530462131003561),(1070,1035946125621125267),(1082,8265105217604838694970),(1090,105565331071033),(1105,123160135016604),(1108,131955220553809),(1126,14832836817),(1127,316946806196318507277968867360),(1128,2941231),(1130,96718788444595699669467183),(1131,1117024662808698958),(1132,576496490458251296),(1133,1117024664687747178),(1135,119311441690777),(1137,13872496542763753201752),(1138,65289410719555116616507407),(1139,16644964481),(1140,70376529518642),(1141,576527280542253112),(1142,132504104689824),(1143,576514084523606048),(1144,8892393607402762928297),(1145,131951059804241),(1146,576519583088295974),(1149,747786513489713465411993206831),(1151,116562259992721),(1152,102266863665299),(1153,37480722275684918531293224),(1154,11142297321521979711530),(1155,1892398),(1156,11806425149669892284448),(1157,3506304),(1158,911161652310523858267926855728),(1159,1117024664419311718),(1160,11142315338119512449038),(1161,1414216048928317490),(1162,316949224232465717916732882976),(1163,576514084792107040),(1164,11437526296992653131814),(1167,139104596893867),(1168,136904768675993),(1169,1085491219751624864),(1170,1013430876934512797),(1171,3514721),(1172,1925166),(1173,132504104542368),(1174,1085491219751575712),(1175,576496490189815840),(1176,255041945181199821217651351566),(1177,869297544165040273),(1178,3416379),(1180,3099395317540793450536),(1181,1139534415280070816),(1182,1139534414675706009),(1183,139103322218696),(1185,12214296627),(1186,3481903),(1187,1139534415615697111),(1189,105563586494497),(1190,4722830383871055749134),(1191,9335151511563212128460),(1192,64685131804301781553561614),(1193,869290946961080477),(1195,1040432131183337622),(1196,136345952133207),(1197,1396148323769171990),(1199,3416445),(1200,136905573982361),(1201,9150593972441799458873),(1202,869293696008708268),(1204,213310893555784),(1205,1139516821147631770),(1206,972895730905047175),(1207,1139516821147566234),(1209,1414163272303042586),(1210,1139543211977187537),(1211,3416411),(1212,2842967),(1213,16913465473),(1214,139104932995253),(1217,138555109933185),(1218,16644833409),(1219,136355549806721),(1220,1121520015226699929),(1222,1139543209829310624),(1223,136904298733721),(1225,13356577748428912345167),(1227,68727597629496),(1228,13208413754460270542886),(1229,15704318051),(1232,118211795427475),(1233,134702658117778),(1234,4464639028780387893288),(1235,102816619348115),(1236,102816619372691),(1237,3481969),(1240,9298240005718076661856),(1241,4722659247634904252433),(1242,6494024117452704669832),(1243,1711436585998450748),(1244,64987400504012844940984455),(1248,1918659564040838266886),(1249,32340684347767820887670790),(1250,13208332681418425950255),(1251,16913465461),(1252,9150639008432972570679),(1254,1666400589724663858),(1255,1414163272303042602),(1257,1396148323836420118),(1260,14020088509751603503133),(1261,111225640025575111036100625),(1263,106114617417881),(1264,563012083009781840),(1266,136355885293748),(1267,76473192130735374211711026),(1268,139100838338653),(1269,1139543211977146528),(1270,1842040971433844776),(1271,1139547061006074068),(1272,8855473083357954695207),(1273,3416427),(1274,129206173646957),(1275,4722848401019082522671),(1276,108208048433055081740124230),(1277,138554573062273),(1278,1085491220020134095),(1279,1139544860908855483),(1281,14020088508102268911676),(1282,85771571175457),(1283,8486470663288824971398),(1284,1013428127551529110),(1285,14228807815),(1286,111225787599529898595065903),(1288,972895731106144403),(1290,1504261104783188038),(1291,123709622509772),(1292,9335151511563211907259),(1293,136904298930380),(1294,129758144315562),(1296,16711876713),(1298,8486497688185728516296),(1299,1914056233065988110),(1300,12953321521),(1302,8855306449626147848336),(1303,14228807835),(1304,132506252378321),(1306,14564352146),(1307,118210788769938),(1308,576491542320398358),(1309,123709555318944),(1310,4722911466257004249113),(1313,12953428128),(1314,123709823721632),(1315,76473450484242045187334304),(1316,4722929492201660964893),(1317,8855486591412219510928),(1319,4722875446807444709393),(1320,1013430876196315281),(1321,3408000),(1322,123624987840968476690931730),(1323,576493191587774490),(1324,576519582350196815),(1325,68725986967626),(1327,13356005721448725102666),(1328,106115489833113),(1329,134702725243050),(1330,1040449725315375251),(1331,13577312604388730871887),(1332,1974350),(1333,123155772473377),(1334,106114214789265),(1335,1035925232752582790),(1336,139101174235293),(1337,114860719424489438734409757),(1338,1504253408134668358),(1339,100616656593031),(1340,869291496716894365),(1341,106115422724249),(1342,139101174210713),(1343,563013732679901244),(1344,1139534414675976345),(1345,562985691509030944),(1346,562985691509047338),(1347,1558296054108479517),(1348,118761685926023),(1350,123708011675801),(1351,8486475169637500305608),(1352,70376529608786),(1353,916151800548483178192161341490),(1354,136905574064343),(1355,1121520017039089872),(1356,544999334170386520),(1357,1035928531555958952),(1359,13208413754460270772294),(1360,14161469587),(1362,1080992019110232231),(1363,61147003124512628533347499552801423432),(1364,3911169165215450349574),(1365,1040450275608510671),(1366,96718234826095207838384153),(1367,1085491220019650705),(1368,123708816728209),(1369,4722659249284238802973),(1372,1139540462862344379),(1373,118209782145162),(1374,4612194984014454849553),(1375,106114684551229),(1376,4237642504136466491769222900821201007961079848),(1377,9150404786065225777184),(1379,8301994203254759858316),(1380,544988887132012576),(1382,544988887400448032),(1383,1139544860908806301),(1384,136903627759817),(1385,203426093613138),(1386,576496490458316832),(1387,1020120928945452853645913292880),(1389,12953321533),(1390,1085473625619144864),(1391,13355929156955920621615),(1392,111230473644551600941629537),(1393,1139534414541709485),(1394,16711876725),(1395,114857140314786375599358012),(1396,7708172342585058639872488351555610),(1397,139101174177937),(1398,93698687838108845269540886),(1399,103366642786331),(1401,4612194960923368480800),(1402,968390481405984914),(1403,139103053611165),(1404,37480832969660159670714408),(1405,1139547061006074073),(1406,576514083986341917),(1407,576487143736950822),(1408,576493741612023834),(1409,14228807831),(1410,118761685942470),(1411,1085473625686147217),(1412,9335137974920840192145),(1413,972895730301067417),(1414,4464621008333423632416),(1415,508942496047685664),(1416,576493741612130330),(1417,869298643475431581),(1418,132504104468625),(1419,132504104444049),(1420,1630361895557636173),(1421,198465338834984),(1424,103916064104594),(1425,842273197286178962),(1426,105556874756128),(1429,576522881690370096),(1430,111225898279994890608189457),(1431,70729097265498520244568235),(1432,1085491220020125856),(1433,14430118089),(1434,127008090284233),(1435,203426094538802),(1436,9298276037806114144312),(1438,16711065689),(1439,136905372664009),(1443,9187518998982964994201),(1444,11806479192865622065184),(1445,1139531664957087853),(1447,1139539913106481325),(1448,1139547609687875765),(1449,846779546498138282),(1450,17531343052985563827470346),(1453,16443482301),(1454,136904701575337),(1455,7969754636150751019153),(1457,1062978719843696715),(1458,139100905865373),(1459,8892393620597372199057),(1462,1139544862318100653),(1465,139104932790485),(1466,932325396946477190),(1467,13577312602188029632529),(1468,1666400588180938805),(1469,9335169523212002951373),(1470,9335169523212338495688),(1471,7140032177226189380179675566579744),(1473,1842034374364004401),(1474,2842752),(1477,121510599155912),(1478,139101174456480),(1479,1117015867454570701),(1481,13208332681419164295238),(1483,9335151511563211866289),(1486,188022394642454),(1487,12322934001327489499150),(1488,576527278595579926),(1490,139104932790453),(1491,1139547610023592096),(1493,1121520016837714127),(1494,188022327394326),(1495,9298280530967361233056),(1496,12953550897),(1503,32038674276311596202786826),(1505,102816485294234),(1507,1013430876330262673),(1508,106115020095645),(1510,106115557032093),(1512,106115557187752),(1513,103366643761299),(1514,67707852753721205614714937),(1515,6125540257300004097690147737665578),(1517,1666395640378646583),(1518,136904768684149),(1519,134702389682322),(1520,15975704609030874193934),(1521,1950085030084952078),(1522,98416425255046),(1523,6125438744705404038538038238920710),(1524,1396148323836420134),(1525,8634085135073625366571),(1526,1974318),(1527,32644945066119525420056590),(1528,69520097640890996886749318),(1530,1666395640982986834),(1531,8855274904080005603375),(1532,1666395639640449079),(1533,164380478373928),(1535,132504104689837),(1538,8782600290678451883182326737420302),(1539,96718677547955175890878481),(1540,8302030247448095752349),(1541,3506368),(1542,1139547610023583904),(1543,103916332572838),(1545,79170139185167),(1546,113259361722383),(1547,13577348635934797389872),(1549,517507299247044817684809220232),(1550,66801158213357756927279240),(1552,17531121683048928624328710),(1553,500954135271363485617536906121851770765329),(1554,56826413423925238221193362),(1555,1139547061005811892),(1558,127558852591782),(1560,1135030814645682332),(1561,8486340044054479618216),(1562,100617059221639),(1563,12987070839973862440977),(1565,8855306453474908422288),(1566,56826413423925238221193367),(1567,1035927977034801206),(1568,106115422920864),(1569,9335151511563211866284),(1570,1121524415823773900),(1571,62871780292669494613074056),(1573,16107962497),(1574,96217066512527),(1576,123709286916241),(1578,1121530463741853863),(1581,132503232192657),(1582,65289410557456870878118033),(1583,139101174456496),(1584,179773641162792),(1585,9187564045973885362352),(1586,508942495779250208),(1588,15571026040),(1589,4722848400468722704410),(1590,127549859110999),(1591,9335151509361906786461),(1592,128106997809320),(1593,1504261104783187982),(1594,136903627784393),(1595,1117015867252736089),(1596,83571004678233),(1597,106114617516192),(1598,1080981022584717456),(1601,70374918905882),(1602,8597218685024632193230),(1603,1139547061341356205),(1604,139101174366381),(1605,139101174358189),(1606,16443400338),(1607,102266863780006),(1608,626471413208890032881357258924),(1609,190221350682650),(1610,1085491218744606873),(1611,132504104632497),(1612,1085491219280551951),(1616,139104395559032),(1617,123154966519841),(1619,106114953126033),(1620,8302025744398761451680),(1621,1013428127618662560),(1622,7969808679346547925128),(1623,123158188392481),(1624,106115020071065),(1625,106114214731921),(1626,1360182748199043086),(1627,1612347497450889254),(1629,127558852329543),(1630,108202698242195238399959087),(1636,106113677393936),(1637,869283246352506959),(1638,35062243361592060141821981),(1639,576504187979350030),(1641,936862535234707471),(1642,127006076756137),(1644,136904768463029),(1647,38689205287875583437643798),(1648,1080966172666945587),(1649,2744448),(1650,188030850367510),(1651,9335151503315196977333),(1652,9150639029324163661929),(1653,12618581870388051640342),(1654,7084369463005371957271),(1656,1630361895557521450),(1657,1117027412192166038),(1659,70729835225347756234227850),(1660,1711436585662947388),(1664,118209782366361),(1666,1139543211641249949),(1667,106113677795356),(1668,1053939631262097546),(1669,123708011675793),(1670,842273747646120104),(1673,1135039055613829232),(1676,106115489980585),(1677,132506251927705),(1678,13208413754460539248710),(1679,65287897906425678936473735),(1681,106115422748817),(1682,72845344589573134576918664),(1684,129758144053323),(1686,279803768429039432424491483185),(1687,15704121419),(1689,13356005721448725102671),(1690,1666460512773005362),(1691,1085480769491648646),(1692,66496823744058005826723980),(1695,1540297598852866070),(1696,76473708756678421285077164),(1697,1053968769527742514),(1701,118209782145048),(1702,576519582752784426),(1703,131951059410991),(1704,116010692018355),(1706,132504104444057),(1709,139103321661585),(1711,76473745582604879591497916),(1712,869298094256545964),(1714,126457662332999),(1715,62476251402708055010567876863376916520),(1716,9335174029561348718773),(1717,123708011577497),(1720,846779546028318867),(1721,8486430115490425069607),(1722,1914089222441812010),(1723,139104932995265),(1725,1139540460647653546),(1726,1139516821147631786),(1727,1139544861982597307),(1728,8633913996085943459883),(1729,576520133112619050),(1731,59822521210098784730594229708680224808),(1732,10469466139),(1734,4722911482202137485337),(1737,12322906970383876218897),(1738,869298093920878737),(1740,1558374127755780122),(1743,1824026575072108616),(1744,563003285104230429),(1745,4722830402015615115286),(1746,747805852612901954708832616486),(1747,98967926202513),(1748,1837537373954220104),(1749,563016480049291293),(1750,63145794043468081231188187460934246448),(1752,13651153624428450390066),(1753,75264118786712700137881800),(1756,83571004612695),(1757,136905574195431),(1758,136905574064281),(1760,3408064),(1765,1013428677642551441),(1766,1013429227197423769),(1767,1013430876934668495),(1768,11142342363015744405542),(1769,1121528813467697312),(1770,15975961310911032279054),(1771,123709823328401),(1772,28723617905),(1773,13872496542763753201720),(1774,1121524415823511724),(1776,1139534414742790297),(1779,9187491980133442781341),(1780,1121520016233332893),(1781,222655064268806),(1782,11142099159290017587238),(1783,1013430876330533009),(1784,62871263855890825760309384),(1787,9335174029561080225960),(1788,139104596238397),(1789,13429788193594314154028),(1795,111230030490289986723242032),(1796,7261399777570449922909246547361830),(1798,102266863779879),(1800,1139534415615631505),(1801,9187564039927443488925),(1805,16912228445),(1810,6899906535768945041547),(1816,9187577550176570228888),(1817,83568722632727),(1825,9039746869315570581650),(1829,846779545692635274),(1830,4280036471257505914906),(1837,134702188298408),(1838,12483518599),(1839,66498483964537087903039633),(1840,9187397371002539376776),(1841,6678442016945168629896),(1851,1666385744035799095),(1853,435803256654173686345998860422),(1854,13356496611057450049583),(1855,950362888019001491),(1856,936862535504150543),(1858,13208350699117684908079),(1860,8486470663288825241750),(1862,1630361895893065770),(1863,16913268865),(1864,8633945489401927565418),(1865,9335151511563211907253),(1866,15975961310911032246286),(1867,869298093987930257),(1869,8855491099955487432747),(1870,1139516820140916896),(1871,1080963428250927248),(1872,132504104411281),(1873,13577938607485915627568),(1874,123158255853744),(1878,106114147655833),(1880,139104395731117),(1881,83569393803297),(1883,869289297358094493),(1890,106114483200145),(1893,66800715464475091397607563),(1898,9298212957725321977899),(1907,1040450275608486038),(1911,106113610784913),(1912,106113073422369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2501643 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133427a87e9108d 0x105e0a682cb1096 0x53413bc2770d0e 0x213221cc021016a) (w 0x11ae41e84638c26 0x252c3ea8b0f1406 0x213c38d85090d2a 0x2d442183410872)) (q (w 0x24fc429851f0042 0x53416582bb104a 0x145c0f28d288873 0x20f423e825f120a) (w 0x177454a8613108e 0x1a6434d884d0ca6 0x1dec38b834109c2 0x1bec34a87d51bb2))) (q (q (w 0x125e425884f0d6e 0x128634384cd04f1 0x2a54423847d0c22 0x280c34c884d0ca6) (w 0x1a543ea8dd90ede 0x320a251c84f0d6e 0x20fc42385cb15da 0x13d43088a24896b)) (q (w 0x184c41e81af096a 0x128c1958a8d0e52 0x10e441f84971086 0x29cc420851f029a) (w 0x1a543ea8dd90ef6 0x213c35b86fb0dc2 0xb2c425893f10a6 0x19d224bc2bb104a)))) (q (q (q (w 0x2a544238c83063e 0x1d3c2e9865303ca 0x125c42687b91336 0x29cc42084a30656) (w 0x1f5437089f30f7a 0x1a5437d8a530ef6 0x147c42786b71bb2 0xaec412893f10a6)) (q (w 0xc7e0a682cb1096 0x211c23e860b0f21 0x105c165851f0292 0x52618f8607063e) (w 0x105e27a89231449 0x11f41f088ed1081 0x52406b8417108e 0x209449f88530a3e))) (q (q (w 0x20fc0a682cb0576 0x9da0a4c31f0872 0x53418f8149016a 0x5361148c868293) (w 0x67c23f803f127d 0xfe29f853b0a86 0x24c213bcb331955 0x212a165c08104c2)) (q (w 0x8b4355431f80a2 0x14ec62243e18452 0x1a9a20bc3e10a7e 0x10e623e8a910ca6) (w 0x36240f789430e61 0x9ac41e83bd1082 0x8b421c80b50062 0xc623e82230452))))) (q (q (q (q (w 0xc421cc5831095 0x24fc2dd83e10a86 0xc642683e1082e 0xf440188b05108d) (w 0xc61f0853b127e 0x20b4431847d1999 0x239405a441790e6 0x1e5c38b86b30486)) (q (w 0x15740d78cbd0f32 0x21e440d851688ff 0x105c41f847f08fa 0x142c6198847107a) (w 0x184c3e48611160a 0x194c49f85b707a2 0xc450e86a707c6 0x6740d082510b42))) (q (q (w 0x14ec2a1851f0446 0xf84114822d0a7e 0x2e142ac40318d16 0xf861cf8d1c8447) (w 0x30b220bcc83108d 0x1ecc5fc447f834a 0x125e3de893512e6 0x122a251cc7d16f9)) (q (w 0x35945d6448b8192 0xe44336894e896b 0x3664423438f871e 0x138647488928977) (w 0xfa435987a30ba1 0x2cb2274c0b51116 0x25dc25d44ff8882 0x143e20f80211b82)))) (q (q (q (w 0x143c2708a1b1abd 0xfac010828f016a 0x1dc3298ae3191a 0xc940968bd3169e) (w 0x1aac11383210036 0x91c453450f86aa 0x149e12f8632848f 0x116442b8633048d)) (q (w 0x2d416e861b083e 0x18544f3453d8866 0x26ac6e087bd0a7a 0x350a29ec0b50d66) (w 0x194c010853d0c2e 0x89c190828f0bba 0xd5435585f9169e 0x1dc28789e50af2))) (q (q (w 0xc0c055453d8342 0x1bec42188511a96 0x185c41e8021016a 0x2a24260842d0776) (w 0x15ec0b2853d19e6 0x1cec4f2838f0af2 0x2d3c03b81a10a1e 0x1aac11383210bf2)) (q (w 0x2d420b40ab86aa 0xc94096851f0042 0xe3e055822706aa 0xf3c12584bf0411) (w 0x14ec2448ae3071e 0xd545e983250642 0x5040558543044e 0x33da104c0ab0a76)))))) (q (q (q (q (q (w 0x1a2c63883d10326 0x20f412f8be100f6 0x1efc16e82470c32 0x39437d87e7051e) (w 0x6744d38c8d0496 0x14ec3298141083e 0x286c01080b50156 0x82461386a70c32)) (q (w 0x2b8c30a83550342 0x64c00d80e48327 0x6841048c270c32 0x6e308841f06aa) (w 0x17d4100850b0f91 0x129a072c35515c6 0x2b8c0298a1b0062 0x7ec192813d06aa))) (q (q (w 0x684613861b1ae2 0x394055854306aa 0xddc6e040538036 0x186c12782db1d12) (w 0x4b4190851f016a 0x1224725832500b2 0x8b4113853b17a6 0x150c072801b00a6)) (q (w 0x211401083550156 0x285c59a40538036 0xa3c32984e0827b 0x4b41928323123e) (w 0x24fc09e88931906 0x64e28f835515c6 0x11f46418aef0db1 0x2d428f83550413)))) (q (q (q (w 0x211c05586530042 0x2d411188a4844f 0xc940968c830042 0x147c1aa8227123e) (w 0x6c07280530326 0x6e0558021016a 0x14c00d813d127d 0x318a00dc0ab15c6)) (q (w 0xc429d893f1462 0x6c64385f91436 0x6e1aa8ae30156 0x3252029cdb910a1) (w 0x5c2c840ab831e 0xe940d98596802f 0x2e744bc8a8681cb 0x356c459413d88fa))) (q (q (w 0x5b40b888211012 0x37b4368416d82d2 0x64e17382ed043a 0x6ce0f680830f61) (w 0x1742111c0f1052d 0x164a113c3fd080a 0x21e2116c1d5039e 0x21a2123c87b0b06)) (q (w 0x1354477424b987e 0xb6e0f78904852f 0x33c402583a30e95 0x89c1e0848108f2) (w 0x29642c185590856 0x1e8c3b083e918e6 0xdde485877b0d66 0xf7a1c7c5a31d09))))) (q (q (q (q (w 0x24c42941e183c2 0xf064e381428127 0xf3e6f38bab0af5 0xf7e23e845d0ca1) (w 0x294c3de83fd908e 0x105e30a8021016a 0xa3c170802705bd 0x1fca013c611082e)) (q (w 0x14943f2417382e6 0x214412f831e85c3 0x1a74429431f909e 0x10ae3b784b6882f) (w 0x9c0018abb0769 0xebe1d7850c876b 0x2d435f86b91d21 0xae01584c8885b))) (q (q (w 0x18dc0b2845f0afd 0x1176222894b09ee 0x117e010894b0202 0x129e12f89151591) (w 0xbec18086771581 0x13861d98c2c897f 0x142e2be8dcd0af5 0x14361a68e7f0fb1)) (q (w 0x213a221c47d0885 0x15fa287c85313c2 0x19e4547453d89ea 0x2460c380908a97) (w 0x30c56380731921 0x150c2be8ab118a2 0x15ec5288a1a8187 0x96417f892e8aaf)))) (q (q (q (w 0x15ae273867e85ff 0x36822ccc4051205 0x814531459b887a 0x16760c7850a840b) (w 0x167e0fd801b0779 0x2b520b8c17115f9 0x2e0c4f68a7f057a 0x7040e1821a857b)) (q (w 0x14460c785108387 0x1c1c14a847b0ca1 0x2be43d287a70d92 0x87c0e986230bde) (w 0x2bfc1e280490022 0x1bec38b8cb7048a 0x294c3de86b30f2e 0xa562c18d4d0802))) (q (q (w 0x15ea23dcce31429 0xccc57345b78a86 0x16fe2c18d328b73 0x170e2088b3308d9) (w 0x1b622edc0210b95 0xa643eb8b110a26 0x158c28d45ef8caa 0x148c4b4451b884a)) (q (w 0x3acc40c45238a42 0x18a60d7895a8bfb 0x1a543d687811845 0xd343098c428c57) (w 0x2b24424463b84ea 0x239c087464990a2 0x199c1028275108e 0x18ec1628323025a))))))) (q (q (q (q (q (q (w 0x18641a6826f0346 0xef2087c34d070a 0x43e010810f03f6 0xd3401086cb0779) (w 0x21246258916840b 0x35dc34584cd0ae6 0x68c62f81df0a3e 0xd341c38165040a)) (q (w 0x38c231dc6670647 0x317c1c386610322 0x35fc0878323033e 0xc8e6bb834d0c76) (w 0x2ae408785d90fa1 0x2d441a6802116a6 0x225231dc2050646 0x219440088b10596))) (q (q (w 0x193e1f98859115a 0x2f7c00385d90419 0x2ae45a88b530c76 0xd34010832313fe) (w 0x212a191c205021e 0x213c42888e70e3e 0x211c41e880f107e 0x18ee0108323021e)) (q (w 0x1dbc25c860b1ac9 0x136c0d782d70e4e 0x20fc650884b081e 0x211c41e85cb101e) (w 0x841918205021e 0x7945a9440f8c76 0x2114305863a8cbb 0xb5c17b8ca08ccf)))) (q (q (q (w 0xe7c25c87710e52 0x814333884b035e 0xc8c63b863b107a 0x176c0878847081e) (w 0x8441f440f901e 0x15ba207c40f0973 0x1824207456f8d7e 0x21444738ba0881f)) (q (w 0xc8c42385cb101e 0x33aa191c40f0042 0x2d4a207c81901de 0xe1c0c58e9f0042) (w 0xc8c62f810f069a 0x1e2463685688bb7 0x30543278be30a3e 0x17643088ab907e6))) (q (q (w 0x79402f8d090c1e 0x211c14481df0bb6 0x9440878021107a 0x62c0c7816518be) (w 0xc8c1a68205070e 0x1f4418e8d7a80bf 0xa0430386390346 0x317c02f8569869a)) (q (w 0x18aa02fc10f040a 0x213c42485d98d86 0x1a22edc2510fe6 0x1524451810b093e) (w 0x1c342fb8d090006 0xb1415282c31afe 0x176c1408c9700aa 0x62c02f896f12d6))))) (q (q (q (q (w 0x317c1c38165031e 0x43c102832314f6 0x2faa02ac021069a 0x2546bb8e9b0d86) (w 0x1b0c216405f907a 0x27ac4a38b3080d3 0xd346b48b52812b 0x3b52102c021021f)) (q (w 0x2d402f88770d72 0x17e42681ef046a 0x2d45c682a31099 0xb0e62080b48547) (w 0x2d2191c92b0345 0x2d41c5814b192e 0x10b605a8c410546 0x68a2a4c92b0169))) (q (q (w 0xb0e05a8add0586 0xb0a2edcbaf0169 0x182451242c38a92 0x21cc26689228a93) (w 0x1e5c3b78739173a 0x1e62315c7250e4e 0xbc07283a50032 0x2944e187f900fe)) (q (w 0xb6417482f30536 0x2d4077862b05ae 0x24c200cc1af03de 0x21cc2c080810866) (w 0x94449185db0ff2 0x20441c585091d42 0x21e422b80b50032 0x182c2a4401983de)))) (q (q (q (w 0x211c27a8b31125a 0x21f430482470032 0x360476a84570d6e 0x2d401082a3085a) (w 0x261a00cc84d03de 0x17c16189fb021e 0x79405a80210032 0xbe10280b48033)) (q (w 0x52a02fcc3b0169 0x21b2017c1e5005e 0x2d4010886b0d7a 0x35f45e98e4280ff) (w 0xbc3588a19069a 0x21040f280b50042 0x22f2017c84d03de 0x317a052c8ad0d72))) (q (q (w 0x25ec4b78bff0ad2 0xbc05a80d71082 0x79442681ef0032 0x3964c28019846a) (w 0xbc0728d771d1d 0x22ba00cc019016a 0x2344742402f80d2 0x1ae44374069920a)) (q (w 0x39605a802110ca 0x39403485a10d09 0x68c1628dbb014a 0x9ec14082511306) (w 0x35dc4c240a5816a 0xbc05280b501cb 0x285c264402f8032 0xbdc16a80e90b96)))))) (q (q (q (q (q (w 0x20fc428880f0db6 0x8420d82410e22 0x63c6bb828504a2 0xec43b340a5816a) (w 0x6bc2e5884b142e 0x20fc0c782d305aa 0xaba087c0b50042 0x305442583b300aa)) (q (w 0x1c944a28241120a 0x214440782f7021e 0x35dc1478021107e 0xc52102c0b5031e) (w 0x21043908d89126a 0x29410282a5021e 0x624128828519ce 0x21440c7880f05ee))) (q (q (w 0x84147883f1aee 0x29605a8c97016a 0x43e29f85f70d5d 0x6408780a5070d) (w 0xa0413d8e5b005e 0x35c4bd40a5816a 0xbc0528387021f 0x2960a5802f816a)) (q (w 0x841548d0b1d3d 0x8160178235016a 0x13d4151cd510fed 0x2e5c16288e7151a) (w 0x2d4010820500aa 0x3422102c0a5005e 0x35a45a98bdf000e 0xabe05a8021172e)))) (q (q (q (w 0x261c1578d690551 0x8d405a8021040a 0x2d2017c0a5005e 0xbe01780a5870a) (w 0x84102c34d0551 0x52c157c2c1016a 0x7c1dc42c3805e 0xabc01741e383c6)) (q (w 0xaa44958bd0855f 0xb0405a802101ae 0x8144bd82c3005e 0xbc16080b50042) (w 0xbc1578e8e805f 0x8163058862805f 0x3a3c087838b0169 0x1c3c49a89ce8553))) (q (q (w 0xb06304884a855f 0x8416081af107d 0xfa410242c3816a 0x84434824b0bae) (w 0x33641c34205816a 0x1a42d081a3016a 0x27cc102884d0582 0x1824161823f0e1e)) (q (w 0x944087827b0502 0x6405a82a91d1e 0x2d4072806992f6 0x43e1a687d081cb) (w 0x1f42102c7570169 0x1f44420423f9d62 0x1c3c4f98e7c8497 0x107c00c8c150482))))) (q (q (q (q (w 0xa1412885dd14d2 0x2fba13dc0b5014a 0x21ec3fc83e90102 0x94414287d104f6) (w 0x2d42ee85f9014a 0x1a40178019046a 0x3ac4125427b94d2 0x1a405a802f046a)) (q (w 0x2d40c88b068497 0xb066c485648553 0x3054120870f12ee 0x37428f838504a2) (w 0x29a420f80190d56 0x2d403480e50552 0x1a43ab827b0496 0x28c4478424b816a))) (q (q (w 0x39429d8603127e 0x2d4034824b0502 0x3264664857c84f7 0xaa62ae80b50102) (w 0x24d44208d890625 0x1b9c41f42c38e1e 0x182415482c3048a 0x39453480190042)) (q (w 0x1a41b0834d0656 0xa041c2827b016a 0x2842034c0b50496 0x1544b587d90a1a) (w 0x92e0348c4a81cb 0xc5213dcb2f1af9 0x3740108d891286 0x1c3c49a8841016a)))) (q (q (q (w 0x9ec00c82510482 0x92c11a802f014a 0x1a40a5402f816a 0x1754312884e814b) (w 0xbc05240dd884e 0x9ee53681a2805f 0x15ea06ec3e901b9 0x63c6de85090d42)) (q (w 0x2d401780a50496 0x35ac128872e8503 0x261c46d811901c6 0xd3419580690502) (w 0x2d401780a506c2 0x9440f18c2c8503 0x78e1228241034a 0xc3c14c8133104d))) (q (q (w 0xaa605a80210626 0x217c40880ef1739 0x1c4449a876b0552 0x141442381e30e1e) (w 0x845ae84cd09ea 0xd841a6832b0032 0xa0405a802f014a 0xd7c0d1824b0c2a)) (q (w 0x2d401780a506b6 0x1e2c13089f083c7 0x2d401082450482 0x3a12140c0690032) (w 0x91c43c85d30c3e 0xaa443e887b10be 0x1c4449a89f30f2a 0x1a846f782810e1e)))))))) (q (q (q (q (q (q (q (w 0x840f1861b0d0a 0xcac0348019046a 0xbc0528361069a 0xa020f1c24b016a) (w 0x77c1c581910586 0xd3419580190346 0x2941ad835f06c2 0x78c12580b5005e)) (q (w 0xd6c1af81e31bba 0x78e05a802f014a 0x235a125c06911cd 0x6bc487861501ba) (w 0x25143b087a3048a 0x38c09983130e66 0x78c03f88db0232 0xcac052834d06c2))) (q (q (w 0x1a400c80b5005e 0x11f44cd8768805f 0x18042068431072e 0x15cc42386ab1096) (w 0x194c26684f50aee 0x3054621868b0c2a 0xe140c880a503be 0xbc03d8069070e)) (q (w 0x52a03fc24b016a 0x9fc052cc15181a 0x2d401780690702 0xabc48240dd8496) (w 0x984420884b107e 0xd343f980b50042 0x64460a86150296 0xcac06e838b109e)))) (q (q (q (w 0x1a400c80b500fe 0x10640a54019805e 0x641258069016a 0x2d417e80a48033) (w 0x52c64480b480ff 0x1aaa06ec0690032 0x37433080310ae6 0x52c1af807f0322)) (q (w 0x8d405a8019033a 0x312c125802f00d2 0x38442ab401980d2 0x9a2017c191174e) (w 0x1a6077839f08fa 0x172c0528d6512a1 0x8426684f5108e 0x2d401780190c1e))) (q (q (w 0x52c5d38433181a 0x1fc3e781a280ff 0x8d40a5802f145a 0x181c05a8a43016a) (w 0x183c00c407f8032 0x17c15180e4814b 0x8402a834d09ea 0x2d40c48191046a)) (q (w 0x2a3a02fc07f01ae 0x77c19b40dd98ea 0x17d42f983850512 0x6411a80b50d56) (w 0x1a2c0188a4a81c7 0x8d40718573070a 0x1fc0c880d70296 0x1a843434031816a))))) (q (q (q (q (w 0x1a442240e38ae6 0x210414c884b035e 0x64308805f108e 0x35c40780a50296) (w 0x12142a5405f80fe 0x2a5c27a83d700d3 0xa2c071805f01cb 0x52c00c86110062)) (q (w 0x20fc03f80d7014a 0x239a018c0b50042 0xc601880190c0e 0x15ea02fc51f092d) (w 0xe0a01fc03f0a02 0x1ac410280b5031e 0x1fc335828880ff 0xc46ad8235016a))) (q (q (w 0x1ac401f80190d62 0x6405a8031031e 0x24fc52389ea807f 0xc40c785f1192a) (w 0x6600c803f016a 0x25ea01fc18f0b19 0x2d4018898f0032 0x2d46bb8e8f0033)) (q (w 0x644c280191896 0xc64738bed0033 0x1fe26684f519c9 0x20f2052cd771895) (w 0x35e05a80191916 0x35dc68c8d690345 0x2d400c883d0062 0x358441e403181ae)))) (q (q (q (w 0x4662778ba481af 0x6441e86130061 0x78e00c89288063 0xd7c00c89651079) (w 0x81605a803106b6 0xd841958d891c99 0x1092125c0b50062 0x21143b08ccb1aca)) (q (w 0xcac4b98733109e 0x211a130c0b50062 0x185c329824b01ca 0xe2c01880e30c32) (w 0xa2c00c883d040a 0x34bc42240e3816a 0x185c1b08d8904c2 0xc46bb81e30c32))) (q (q (w 0x38c34384f5108e 0x6441e82050716 0x183447340e3816a 0x38e00c883d01c6) (w 0x38c05240e5930a 0x8441f80b501ca 0xc41a68841016a 0x20f4306814b016a)) (q (w 0x110416540198032 0x29643478a908063 0xfa435987a30ba2 0x2e4c23d40a58032) (w 0x308438483a30e0e 0x1e541f48d4d03ea 0x223205ac0190fce 0x38e448888b07f6)))))) (q (q (q (q (q (w 0x39642181771649 0xdd43dd414b824e 0x1eb42d6843b0c6a 0x36b20bbc0190d2a) (w 0xde417d83010bd6 0x5246eb41e38032 0x33b2125cc95040b 0x2102130c0ef0bfa)) (q (w 0x9a642188530e92 0x242a140c01911a9 0x6459542898032 0xaa667488be8547) (w 0x74414c82e706d1 0xabe6538c1483a3 0xb0e3c580811ae5 0x20fc14c8adb0f0d))) (q (q (w 0x640108c411082 0x31044208bc91b12 0x21240b28afc8597 0x21144278ccb0322) (w 0xba600c8185104a 0x171402a85f30231 0xba41654119873a 0x245a174cc15050a)) (q (w 0x642738d8d13d2 0xbf663c885085e7 0xde218ac01906fd 0x6433e43378032) (w 0xde600c867a86b7 0x18ba1bfc0190c65 0x6434d43818032 0xece00c8630873b)))) (q (q (q (w 0x15b21dcc0190d2d 0x642b3440d8032 0x106e00c86988833 0x18d21bdc01906f5) (w 0x6448b44258032 0x10ee00c8a38885b 0x1a5222bc0191479 0x6447544978032)) (q (w 0x141600c86fa89cf 0x294a286c0190fcd 0x64359453b8032 0x159e00c8a728a93) (w 0x1faa2b4c0191491 0x64249456d8032 0x15ce00c88ee8927 0x2a422bbc01911e9))) (q (q (w 0x64559458d8032 0x171600c86ea8b5b 0x2ba22edc019199d 0x644fb45eb8032) (w 0x17d600c88d88be3 0x2bfa2fec01915f9 0x6456146018032 0x187e00c894c8c07)) (q (w 0x156a312c0191601 0x64588455b8032 0x18be00c8a4e8c57 0x1eea318c01916fd) (w 0x644d946338032 0x66600c81988c6b 0x1e4231dc0190f61 0x64641464f8032))))) (q (q (q (q (w 0x199e00c892e8cc3 0x295a335c0191809 0x643e246778032 0x19ee00c8cde8cf3) (w 0x353233ec0191b45 0x646c146858032 0x1a5600c87768d1f 0x381a217c019085d)) (q (w 0x643be46978032 0x1a6e00c86d88d33 0x19234fc01915a9 0x6446740658032) (w 0x13fe00c84fe8d43 0x50a351c01918d5 0x646c641438032 0xc5e00c83168d4b))) (q (q (w 0x8220edc01903b5 0x640d942098032 0xbfe00c82fe8367 0x129a1bbc01906ed) (w 0x6447444a78032 0xf0600c83c08d63 0x5c2293c0190a4d 0x6415e41718032)) (q (w 0xa5e00c8296857b 0x11ea14ac0190529 0x646d6447b8032 0x16e600c85b88d67) (w 0x32d200cc0190bdd 0x1b6c28645ef8fea 0xcd619a88888d6b 0xde235bc5250b89)))) (q (q (q (w 0x133434446b98caa 0xcec2f583128d7b 0x2fa2189c1330a56 0xa6421d45eb8d6a) (w 0x15242c18d748d6b 0x1b0e44b88990d7f 0x21e2365c7170a09 0x2b7a366c87b0aee)) (q (w 0x1b56425884d1336 0xeca36cc5a3196d 0x37da0d4c37f0352 0x1dbc144419f833e) (w 0x1b9e14c83de8dbf 0x21ec43c8e8510bd 0x14343df86e68dd3 0x111c69646e7908e))) (q (q (w 0x15cc216832d0a42 0xb72290c6670d3e 0x2182375c8610532 0x1f0433146ed9d0a) (w 0x1c0e0cf8c8e8df7 0x1bb644486ed1115 0x2e3a384c2990d45 0x14d46d5470d8a7e)) (q (w 0x1c4619585f48e1f 0x2e72249c4931705 0x47c05446df8dbe 0xcdc24b873c8e2b) (w 0xd9e11483668e3b 0x249238fc7610a91 0x32aa390c1891952 0x1c8415d854108a2))))))) (q (q (q (q (q (q (w 0x30242bd44518312 0x6241e787ca8e43 0x378420986aa879f 0x20430f472586ae) (w 0x119e2338b668e4f 0xa6443f887509cd 0x494074872f8876 0x31dc13084428e63)) (q (w 0x211c0b287310052 0xd944514029859a 0x27ac4c6802884c3 0x9844f7402982ca) (w 0x9861c885f9190e 0x39c230827d08a5 0x684336839518de 0x5944c685f9033a))) (q (q (w 0x223c0b6883881cf 0x12bc14c869a82db 0x5b4273872f10ea 0x98407384a918de) (w 0x263442385f90052 0x1112014c16513d6 0x27ac4c685f918de 0x984014865302ca)) (q (w 0x321a014c16513d6 0x53432140e786ca 0x127c386839507b6 0x279403b85f9119a) (w 0x309a014c1a10052 0xa403bc1a106aa 0xd9422240298bf2 0x321c0b2809506be)))) (q (q (q (w 0x5944c681270052 0x25d45d34029859a 0x111204ac1651ba6 0x119a0a6c0291aee) (w 0x2bdc682416d8b76 0x32bc0b6c5f902da 0x2540148d77029a 0x150c35540958052)) (q (w 0x2bda0a6c3650bf2 0x103a130cd05167e 0x211c286842d0ed6 0x98426684ef0a06) (w 0x534682851f0a8e 0x10cc23d414d812a 0x39e0a680e684c3 0x53609983310c55))) (q (q (w 0x18021afce8d1095 0x361c3314365835e 0x1be436b87c10f3a 0xdda1edc2e705da) (w 0x21cc41e8cf10472 0x1aac28f860b0c1a 0xf6c333869f0656 0x84c346861d10f6)) (q (w 0x1efc3ca80950bf2 0x103e2a487a30a1a 0x6bc221c2591c11 0x1874333860d107a) (w 0xf6c28687950426 0x1a9c329864d0522 0x1a3430e840f06aa 0x1e5404a85f90426))))) (q (q (q (q (w 0x3212207c50d0f7e 0x11242dd86810fba 0x8240f288470c02 0x6bc534841f077a) (w 0x147c3298665107a 0xd5435586a70c1a 0xb342078583048e 0x82630386710bf2)) (q (w 0x29a4445865d19e1 0x21c444583550b06 0x68416686070412 0x82675885490f46) (w 0x4bc195869f10e1 0x1de2fc8c8700ee 0xb3403b82091095 0x53403bceb1012a))) (q (q (w 0x1a9c32986ea825f 0x4cc315832b0c0e 0x3ac42fc82cd025e 0x160c41a412f80ee) (w 0x194c3038130829b 0xf6a098c5f90d4e 0x1a7c30382f1029a 0x4bc41581310656)) (q (w 0x14343ca87bf1096 0x1a3430e80770532 0x3ac407380950426 0x6d416940778c12) (w 0x96c657409585aa 0x133407486de81cf 0x6e46568833108e 0x32bc57b803b02ca)))) (q (q (q (w 0x1cc058412f8aa6 0x34dc057413184fa 0x4bc09881a30506 0x2bdc275803b0c16) (w 0x140b28caf0aa6 0xf72097c545000e 0x1e406d8159018a 0x20fc0148b090f26)) (q (w 0x4bc0108d7706c2 0xa600381650a8e 0x111403ccb1514d5 0x1e2014c1650052) (w 0x1e4a03cc44502ca 0x59403c8361160e 0x212c2b68844818b 0x211c304860b025f))) (q (q (w 0xe542a984cd09f6 0x4c603c85450a8e 0x23c6268d1f0135 0x2c4057815500d6) (w 0x23c6568c5a811f 0x154c275803b0262 0xe540148165195e 0xa603c85450a8e)) (q (w 0x3141c18cb1192d 0x1e40b2802906c2 0xd840b283868053 0x23e26a87e080f3) (w 0x562062c6151089 0x1e42a94131825a 0x6d64a5814d8a86 0x3bc3aa81130279)))))) (q (q (q (q (q (w 0x211c02a88410266 0x59c41284651956 0x59429f8149101e 0x8441f814d0a3e) (w 0x5ac4244113836a 0x44e0a681130267 0x44c0b283d9058d 0x144453585710c6e)) (q (w 0x29ac29f8637127e 0x1f8c0a4413d8226 0x5ae09e8113029b 0x4f40b58aeb0889) (w 0xd409041138226 0x6fc2fd8cd4806b 0x6d6178837a827b 0x106a0dfc0e3111d))) (q (q (w 0x1f3444842098faa 0x1a4c34d425b83fa 0xa6423e862b0cc2 0xb1e4af853a84fb) (w 0x177c35f42d59406 0xf7610c81f887b7 0x1fa207c1051869 0x2dd4657407f8b96)) (q (w 0xfde1fb83988893 0x6541fb80211649 0x27f42bc845902e6 0x210c581849b0932) (w 0x12f44b681010042 0x15aa1fbc0c90916 0x213c34388510732 0x154c4248d4b1086)))) (q (q (q (w 0xfdc24d81010042 0x1224305848b097a 0x15fc2a943f78192 0x21f4632887088a7) (w 0x15c030815a88c3 0x11960bf86f080af 0x7f612d81fd10e1 0x214212dc18102b5)) (q (w 0x3a1436c85a10d12 0x323430c883d035e 0x213425e80c9109e 0x20fc425850d0f2a) (w 0x182c308848b07ee 0x15c22243f78c2a 0x49c632405782ca 0x210a233c84f1086))) (q (q (w 0x29ec083448b8c06 0xfdc260449f8006 0x20fc31488408953 0x12be28686db1096) (w 0x1a2c43e899910fd 0x165416c85a10532 0x1b6c425883f035e 0x127c010850d0f2a)) (q (w 0x18641cb883d01d2 0xc08583f71556 0x42c254860b0042 0x12ba24fc0210006) (w 0x5641a584bd8c2a 0x1c441e81810042 0x13bc09d84bc89df 0x20f424f811711be))))) (q (q (q (q (w 0x41c08580e90c32 0x19a24fc0210006 0x29c208827f1626 0x1640388ec50152) (w 0xd742ff40598276 0xd86033841d06c2 0x10643e987e51165 0xd8428f8af710a6)) (q (w 0x249c257883d0c26 0xfcc1e380210512 0x75c30b81c686c3 0x5441c185c7185a) (w 0x21020e3c0030042 0x71c033832b0c56 0x1334010883f06c2 0x4ec030812d00e2))) (q (q (w 0x13dc27e818100b2 0x375202cc8df09f6 0x3054031850503ca 0x2e2c63d883d012e) (w 0xd740d1825b09f6 0x1c40c0815906b2 0x9fc6f8406191be 0xd641ae81a300c2)) (q (w 0x1c402c81591836 0x95c08b811b11be 0x41c0c0810b01d2 0x16624f80210006) (w 0x4ac030c1dd0715 0x41c0c08060838f 0x41c75680210006 0x60409580210006)))) (q (q (q (w 0x1640108003020e 0x77659a84ae8257 0x30f212bc1811485 0x3b2c0af425b8042) (w 0x7741ca407180e2 0x9040f2825b00e2 0x3a401085050e2e 0x20f404b8c150302)) (q (w 0x95c0d1862104de 0x604085838304a2 0x38406f8059093e 0x8400181070256) (w 0x212c6a7861e80e3 0x1d8c21388448217 0x82c03183e30512 0xfcc41e8c15012e))) (q (q (w 0x15ec41f810b0c1e 0x604010883d182a 0x60463d834b06ba 0xc0838059093e) (w 0x54c0ab8bcd0042 0x2f34659812b00e2 0x84001810700e2 0x2f340a781c680c7)) (q (w 0x1640318a610302 0x1660108003020e 0x162031c5bd1241 0x8400181071aaa) (w 0x14141618be280b3 0x9b432040718c02 0x203c2e58d3e812f 0x41e144876f059a))))))))) (q (q (q (q (q (q (q (q (w 0x42e421819506f9 0x203c42385cb0cf5 0x41e08388468257 0x214a0a7c76d0fdd) (w 0x9ac55e81a30232 0x213c4268ea504a2 0x1db468c860d0c26 0x1864422814f0fe6)) (q (w 0x1fb4231414f9082 0x17620a9c84f10a6 0x68c3f9815301ce 0x9cc135884f11e6) (w 0x2104128827504de 0x7465141539092 0x2aac1fb8ee682af 0x1a740e88b48838f))) (q (q (w 0x1e5c2a441d18666 0x82e10b8bbe83bb 0xe2a12dc4cd0b71 0x346c236426d8316) (w 0x356c49e87250afa 0x1b7a13ac543148a 0x131a161c69b167a 0x1644328839708e6)) (q (w 0x8040de800886b3 0x2440b941bd840e 0x3421b0c5531296 0x5cc42140d18906) (w 0xe0e0ca869682e7 0x87c12f825915f1 0x5a60b48678843f 0x21604280830d91)))) (q (q (q (w 0x14740228a750e95 0x13441f285db0a2e 0x15ba1e3c47d09b2 0xa5c42843e589aa) (w 0x148c1e1847a852f 0x60c09243f38abe 0x2ce220cc0db09ee 0x160c45f4463827e)) (q (w 0x142c28382ba88db 0x15f223dc1830e42 0x16a224fccab0a7e 0x1c02c44af867e) (w 0x12f67098dd280b3 0x1fb211fc34d047d 0x5d446044ef8866 0x230c434888b10f6))) (q (q (w 0x212c4ed885082eb 0x3a8a281c84f0fe6 0x213c4268d4f11e6 0x34e38f80d28a17) (w 0x144612e80810481 0x133a0eec1dd196d 0x3c42588a5514ea 0xa24323842a899f)) (q (w 0xbdc07786a50876 0x10ae02987e081df 0x199c19f83010da1 0x125c39e81110bea) (w 0x148e4e386b08a2f 0x7ca25ac4b5108d 0x12c18841f387da 0xccc4214311861e))))) (q (q (q (q (w 0x274c1b8830e87db 0x143428286db0dc2 0xa5435f453f8532 0x151e07485b48a8b) (w 0x176a2afc5610cc1 0x3384435456b873e 0x15be08083988adb 0x31a22b8c921101d)) (q (w 0xa8c39684cd0b42 0x16c22dac497100a 0xc5438982b90796 0x16c639e878106fa) (w 0x17122dcc8a90b69 0x1d8c21a842707fe 0x8842d843ff8512 0x4a22ddc42506fe))) (q (q (w 0xfe441245bd8066 0x8c60b2823087f3 0x59c1c38c7b1799 0x2122118c1650462) (w 0x29422e3c0911de2 0x13ce2798a170292 0x13cc2bd87df0291 0x171c099816509e7)) (q (w 0xaec2a082768267 0x4cc3c9816702ca 0xe5c23f884a84ef 0x21140cb87e10486) (w 0x1c5c3f9884f1a9e 0xa2428285a10ec6 0x214417b8c150c66 0x15ec59884cd09ea)))) (q (q (q (w 0x59c3c9845104ee 0x203c118883d0266 0x4ce010883f02ca 0x3fc02cc0590011) (w 0x20bc07684c70463 0x346c15d83cd07b2 0x13dc2bd857f08a2 0x5ac2a7814884ef)) (q (w 0x4cc13b84f70af6 0x5ae0b284f302ca 0xdac069811d0fad 0x104c31e8009136a) (w 0x29c058807b089e 0xe446f80751a4a 0x11fe0b28a6c81a7 0x11fc5e68e970265))) (q (q (w 0x5945e48ca688ff 0x6bc2f5447f88fe 0x265c15689d2898f 0x22c0b2827a855b) (w 0x9ee38788508117 0x258432984970411 0x4cc19d853504f6 0x214a104c16b1092)) (q (w 0x2094420820915d6 0x22c620847f0266 0x5ac12a808b82ca 0xd40d142098266) (w 0x3ec02c403581fe 0x5ac0458a6b0266 0x13ec07f803680b3 0x13ec1e984c8806f)))))) (q (q (q (q (q (w 0x954030804084ab 0x164045813302ca 0x4cc0b280590242 0x56453d8e5c8083) (w 0x82401a835d0456 0x5ac0458a6b02ca 0xd741c481330082 0x29ac1048041006a)) (q (w 0x5ac045813302ca 0x8240b28322806b 0x82464b816514f2 0x1060b5808b14d6) (w 0x4a4264801f03c1 0x59427e868b0462 0x29ac099803501b6 0x68a00fc16b0116))) (q (q (w 0x22c535820904ae 0x140a01ac13302d6 0x14e202ccc1509c2 0x212428580590c3e) (w 0x77c0eb84970f5a 0x20f41c5868d04a2 0x8441f816518f6 0x5ac045801f0082)) (q (w 0x384244401f806a 0x1e45354035898a 0x5ac045801f10a6 0x437780f6803f) (w 0x2bc20a80a68083 0xcc3a680a880b3 0x15fc657406182ca 0x114c00f816500c2)))) (q (q (q (w 0x114a030c01f02ca 0xda045c01f02ca 0xde2c082bb02aa 0x3fc01b85bd195d) (w 0x7c0b280610116 0xdc2bf8444806f 0x2a201bc01f02ca 0x1d40b280330c7a)) (q (w 0x7c657844511be 0x5ca01bc03709ee 0x154c030c94b0122 0xde00f80370117) (w 0x32bc31b84f70a59 0xf6400f816502e6 0x2444a540a7806e 0xcc07bc553015f))) (q (q (w 0x213a053c01f014e 0x7c03041338782 0x3fc27b812880c3 0x186053816500c2) (w 0x20f40aac31f1085 0x3845058a8882d7 0x154c05380ff0246 0x1840b2801f088a)) (q (w 0x68c138816a8247 0x154c0b2812101be 0x1641148caf088a 0x10cc0b28025076e) (w 0x237c27e80ff014e 0x154c09184f109d6 0x7c01b8061195e 0x154c07f84ca804b))))) (q (q (q (q (w 0x221a02cc01f00c2 0x1ebc3f082a306ea 0x28d402c40a78b46 0x960918005004a) (w 0x29c42583b715e9 0x10cc00286ab10a6 0x13f442884cd01fe 0x2114275884f0826)) (q (w 0x9465784f111fe 0x48c01b88df119a 0x9600f80610aa6 0x11940af80df06cd) (w 0x13340e3403780d6 0x15ec59982ba80b3 0x5942bf4061942e 0x2be00f80ae814f))) (q (q (w 0x210407fcd890c55 0x2440fe845f107e 0x2be00f80af1ab6 0x48631583710d69) (w 0x13dc0b285c30af5 0x2bc0b986371a36 0x34e424440af803e 0x48e1c98411082a)) (q (w 0x5ae1cb82611089 0xeec0b5860f1099 0x48a0b5c3cd004a 0x5942658123945e) (w 0x154c46f84f1088a 0x94420541d7803e 0xbc419580a30e3a 0x45c41f806702b6)))) (q (q (q (w 0x75c08d810101f6 0x21440b5844502ca 0x237c20a88cd09fa 0x45e00f80af0aa6) (w 0x3a424c85890241 0x46e0b284c90982 0x2c120ebc24f1079 0x46a0efc16b022e)) (q (w 0x2403581df01c2 0x21046578445004a 0x5ac08b8b0b107e 0x46e00f80af0aa6) (w 0xec24181230729 0x46c07d882f0986 0x154c0b2816b022e 0x7c0578caf088a))) (q (q (w 0x210a01dc01f1086 0xfdc09240af803e 0x194c4298af70956 0x15842718ddb0cbe) (w 0x168c24b86330f8e 0x5944288199024e 0x213c222855301c2 0x2b942a841179096)) (q (w 0x45c5b988530666 0x212400f81c7004a 0x115447f88df015e 0x32bc420844f08b6) (w 0x45e01d801f0aa6 0x11640b9847b0c6d 0xee00f803b022e 0x45e50483ad0951))))))) (q (q (q (q (q (q (w 0x5940b98803195d 0xec053411b803e 0x48e6808962814f 0x59407d80db0249) (w 0x77e10d884882d7 0x20fc0d2810105c5 0x1e542d18e850db2 0x1434426883d109e)) (q (w 0x212c30886190c16 0x7c08d80f710a2 0x7c04540f78076 0xec0b288028237) (w 0x21745f841e18236 0x210c178883f0202 0x376c00f80250c26 0x212c24b87c70236))) (q (q (w 0x826428865501ee 0xb841dc8333110d 0x181c42742298caa 0x82642982090457) (w 0x16a42a8812306f1 0x11e414782930616 0x179c74680a50c9a 0x27cc42685830bca)) (q (w 0x214432a8dc10f7a 0x1f541148209003e 0x125c3e3885310a2 0x210407b88451096) (w 0x48e08d81e1003e 0xa642d589a50c99 0xe5c1cd8b0b107e 0x160c2f085e3153e)))) (q (q (q (w 0xfa42e8850d0f2a 0x78442442098b06 0x8c421e81548463 0x3dc4228613107a) (w 0x2144104884d003e 0x212c6e087bd13e6 0x46c00f8841108a 0x2fb20aac84f01ee)) (q (w 0x181c4268e8d03de 0x21144258dc113e6 0x2fc6d380ac8413 0x20f4060841d06c6) (w 0x3a342e881ef0bba 0x594426858307d2 0x32bc03a88451082 0x237c57b8b7b088a))) (q (q (w 0x8240aa84f109f6 0x212c6e089f30246 0x7c0f084451082 0x2fe08d80f70076) (w 0x369c03d861f1079 0x45405880a904a2 0x1c6a060c06b01be 0x11145688af70c16)) (q (w 0x59429e855309fa 0x6c434540f7803e 0x9407b8745160a 0x59429e855309fa) (w 0x321449040f7803e 0x121208dc4fd07de 0x36c4d08a0718ba 0x1114012811b01f6))))) (q (q (q (q (w 0x7c2a984fd195e 0xe540668e5e8237 0x3ec06d89a1098a 0x32341cb89f88247) (w 0xd9a0aac4c50992 0x258403382c916ca 0x14343ca8155022a 0x2b442680390b06)) (q (w 0x11240358611188e 0x46c56881230012 0x212c6578445004a 0x14f407b855309fa) (w 0xec05f801f02ca 0x2a4051803680cf 0x1f5a056c06b0162 0x13f442880b187da))) (q (q (w 0x2bdc420885302d6 0x317205fc51f003e 0x17dc14340f789f6 0x255c114809b10a6) (w 0x18ac6e0883f12be 0x940b285dd045e 0x212204dc01f0656 0xa243b1877b0a36)) (q (w 0xe5c04d841d07c6 0x210442884cb108a 0x4b406680cb14ca 0x56c0b184f709fa) (w 0xe5405f80750246 0x1c01d816501ee 0x36c03389a101f6 0x26c20c8cae8137)))) (q (q (q (w 0x3ec22e80fb003e 0x9940fb409b803e 0x2a1410c865b04be 0x1aec2a882d50546) (w 0x1684126883f0532 0x22a4199851f0d16 0x1f5c4288609109e 0x10c42083331092)) (q (w 0x147c012809b0012 0x71c59a8af710a6 0x7c053844500ce 0x58a05fc01f1086) (w 0x48419580e9006a 0x131201ac1650c56 0x2d9424480ad022a 0x4b4232815f01c2))) (q (q (w 0x2d1c41f80af006a 0x210401d816516ba 0x9404d800900d6 0x29c05f8caf088a) (w 0x102056c067003e 0x24644e981350026 0x2bc14c82f1006a 0x210408684ad107e)) (q (w 0x26c004806b0086 0x2fc6578445004a 0x7c05385050e52 0x12240708124806b) (w 0x11140b28101098a 0x10600f809b014e 0x104056803510a1 0x58c0518714806b)))))) (q (q (q (q (q (w 0x32bc222816501d6 0x214c28f80b08083 0x13ec01d804115ee 0x1ac27e88511082) (w 0x1114012809b0012 0x7c01a84f7195e 0x2bdc4db88528083 0x39f2053c4450a3e)) (q (w 0x1e7c01b85dd0be6 0x27cc4af80a7083a 0x1ac42081651b82 0xde41e8caf088a) (w 0x17404480a3108a 0x13ec1ca803b0892 0x2427e885109e2 0x13dc65780250136))) (q (q (w 0x104195801f006a 0x1774119822880bb 0x15c20e4089803e 0x15e657844500d6) (w 0x2e2c0a88617006d 0x2d94429808900ae 0x2a44228039023e 0x104195805d0c2a)) (q (w 0x241ca885100d6 0x13f42228caf1082 0xd427b84f109f6 0x9400f81650136) (w 0x7c04580670076 0x37c1a78158806b 0x7fc7128c24806f 0xd4c12480090276)))) (q (q (q (w 0x5940d0819d00e6 0x11142a98035004a 0x307201dc01f195e 0x30940808b5f00fa) (w 0x59401a803702be 0x1f406940418072 0xcac65781650202 0x2144222803506ae)) (q (w 0x15e00f855309fa 0x221a02ec2831a49 0x1334170899717aa 0xfec426836b0bba) (w 0x214402b805d109e 0x1c0b284fd11be 0x154c01d81a30072 0xd5c429832b195e))) (q (q (w 0x15e00f8445006a 0xdac2ee82c70771 0x19e32a83fb109a 0x213c033868710a1) (w 0x68c2a9803900ba 0x5942228caf0076 0x4045af405d803e 0xe4c337805c80cf)) (q (w 0x3840b0405d90a6 0xd5c2a98b5b0cde 0x39842044073888a 0x154c01c816502c2) (w 0x3044254089995e 0x20fc1e683b116be 0x19c04480e1072a 0xd5c02b805d10a6))))) (q (q (q (q (w 0xec0d180410656 0x4ec01b8caf000e 0x59401a8553088a 0x1494084408b803e) (w 0x19c432a87d7166a 0x216c428409b803e 0xf424b87c70136 0x22407083950116)) (q (w 0x15c033805d00e6 0x104195835710a6 0xdc0d18007195e 0x7c2a984450276) (w 0xf601d8165006a 0x18040d78b351095 0x5941ea8067107e 0x10600f8caf0aa6))) (q (q (w 0x104407583570179 0x213c0708041072a 0x94414184331836 0x26d441e884d0152) (w 0x794101820700b6 0xdc0d18039007a 0x154c01a81650276 0xec00f8caf088a)) (q (w 0x68c01c81b8807b 0xf40048139006e 0x154c01a802502ca 0xec00f8caf088a) (w 0x68c15280d0806f 0x36c62e8039072a 0x237c0e4813901f6 0xdc03580750012)))) (q (q (q (w 0x154c2228caf0076 0xd4012801f02ca 0xd66ad8636804b 0x13dc2bd814d0c6d) (w 0x59400f80af06c2 0x15fc51d8061004a 0x7c0b2836109ee 0x207a00fc0af004a)) (q (w 0x13345ea8815100a 0x9600f868b1242 0xde42087091099 0x64c0f382cf061d) (w 0xdc433580850da2 0x1c5c1ba82ed05ce 0x3c00885768077 0x12c0268684801f))) (q (q (w 0xf60fd883c8023 0xdf2020c32f17ad 0x4bc423404b865e 0x16e2118a5e80af) (w 0x2144093867f109d 0x111c2b9405d9086 0x2144093808e80c3 0x1ce10e851680cf)) (q (w 0x214c426847d0149 0x74203ac8471336 0x14ec49a84970e7a 0x2263808094810b) (w 0x22e12286050485 0x1d4a047c30302d1 0x164423409589ba 0x150c0c38bc680b3)))))))) (q (q (q (q (q (q (w 0x10f42d884248137 0x10d4298840c8147 0x1b5c26f8316814b 0x28a053c0a505f2) (w 0x99404440a38f5a 0x28a044c32f065a 0x1fea025c73d0096 0x2240da40a99ab6)) (q (w 0x11ec5e381728113 0x1a3c36140ad82ca 0x2c6207821a815f 0x103c5038aa10e81) (w 0x155426e8aa6817b 0x2fe21e880508e2 0xe9a058c0b11079 0x2c3404440c198c2))) (q (q (w 0x219c14c86c105e2 0x1b6c24b873d1172 0x37ec34240898a1a 0x1f0c331830b0ba6) (w 0xcb419786d70f52 0x772066c50d0f7e 0x199c06681d3039a 0x1662068c5830d3e)) (q (w 0x305c21280d38442 0x168c17d830106de 0x30e0c380c281b7 0x38611385e10701) (w 0x12fa075c1050435 0x5da07bc4d909a2 0x3ee00f884709b2 0x10cc3f083750849)))) (q (q (q (w 0x150c2db857d099a 0xc52082c5a302ca 0x2cfa084c2ed04ca 0x214461411589f2) (w 0x47e54288bc8237 0x125c3d685bb0be9 0x1a1c2398ad28247 0x39c0d14125951e)) (q (w 0xe2c137827304d6 0x168465d40e782ca 0x138c030412f834a 0x4e61ed854480c3) (w 0xa4409c83a51385 0xb6436685a70536 0x217c43c81af0dd2 0x14343ca86db10f6))) (q (q (w 0x21047778d888273 0x3cc5548e768277 0x214c30487b8829b 0xde01b874282a3) (w 0x36c209dc6110276 0x55642586d50b06 0x249c216842f00b1 0x2b6c31540598512)) (q (w 0x209428f8b4a82b3 0x353c2fe85c506fe 0x125c3d688f3109e 0x57e14a89c482b7) (w 0x212c36a8583035e 0x14ec4f9850d0f2a 0x194c3ff416183de 0x144c28a869b0baa))))) (q (q (q (q (w 0x58e29d89f30a3e 0x1644798d7710a1 0x1a340b081630b8a 0xa6431f832b03de) (w 0x16642085050dc2 0x30dc0aa8609109d 0x1d0c31f805910a6 0xa24493829902b2)) (q (w 0x14343df85050dc2 0x2124420853b13e6 0x4ec308884d0fe6 0x39dc6f5878c80b3) (w 0x16602c84b88277 0xdfc10c83cb080d 0xcac128830f0546 0x1b8434683870716))) (q (q (w 0x20142e284910a0a 0x20946aa880e82b3 0x21444e3870f0e6e 0x58e42984970f8e) (w 0xa64454815903b5 0x21044248845109e 0x16424b87ad0b92 0x22a414b41598c0e)) (q (w 0x22a408e85c482d3 0x1e3c17a82ac82d7 0xce423988470b0a 0x644e686b10c9a) (w 0x1ca414c858b0caa 0x6628687bf0a0a 0x1d4c32c85e30dad 0x2c64326849114ce)))) (q (q (q (w 0x11c42d180610b56 0x214414c899b100a 0x2104422884b109e 0x125c3d68289124e) (w 0x27cc28687bf0f2a 0xea444e41778a76 0x3c23a41b1912e 0x1a0c423846f09a6)) (q (w 0x1934328865308e6 0x266c26681f31632 0x213c14c880508e2 0x1d8c42088451096) (w 0x14343df8289124e 0x2b7a0dcc53b13e6 0x6e40bb415f82be 0xfcc37f83aa82ef))) (q (q (w 0x72614487631a5e 0x11c470d8a710ee9 0xa244938845109e 0x166424815900b2) (w 0x58c346816117d9 0x58e42688411092 0x183441e81550c7d 0x35dc42088530532)) (q (w 0x1b843df89f302c6 0x2134282850d0a76 0x16602c81590c12 0xa642f8815502c1) (w 0x14ec4f9850d0f7e 0x3a720acc60902ab 0x16441f41639256 0x168c00b40598042)))))) (q (q (q (q (w 0x211c0e3884b1336 0xf942488533099a 0x23cc41286c50a9a 0x107c0c581810fe6) (w 0x14343ca8289124e 0x212a00bc84f00c2 0xbf417b87e10c2a 0x213c4288017101e)) (q (w 0x6146c48036802f 0x194c69a40379082 0x1efc0e386871096 0x604095818b8a1a) (w 0x15342fe84cd104a 0x8401b87f311e6 0x249c4208299109e 0x184442480170512))) (q (q (w 0x341c0ad401780b2 0x22a4309883d0bfa 0x5c424805902d6 0x1640c08774806f) (w 0x72202cc017006e 0x16440784d709ca 0x213c40281770b16 0x212445485c5108a)) (q (w 0x5e01b884d002e 0xcec07f40378c0e 0x56441e4059904a 0x210442680170c1a) (w 0x5545f64017806e 0xbdc31940379082 0x2a0449d880f099a 0x94455f89128257)))) (q (q (q (w 0x356c28086970b6e 0x556428884f0b46 0x6ac1288abf06d1 0x2fa434b8659035e) (w 0x19417b84f30286 0x1ca43708155101e 0x125c28287ad0f8e 0x172442080210532)) (q (w 0x212c2d1812b108a 0x2a1a095c851109e 0x191441280ff1bf2 0x3a40a183590ca6) (w 0x1e543df84cd108e 0x115c21d87c70ef6 0x125c144850d0fc2 0x212c2d188410532))) (q (q (w 0x203c42882f7109e 0x4ae095818f0312 0x2b5c2f183c31271 0x211c24f84330702) (w 0x19341ef86570cb2 0xa640d58a9f01c2 0x168c42086d91336 0x1e5424b87ad109a)) (q (w 0x14ec4f9850d0f7e 0x3a41ac40e19096 0x1ca44cd829913a6 0x14343df87950a0a) (w 0x133402988470287 0x63c40782f70fc2 0x21442d1812b01c2 0x386420884f1096))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(7,58830784421895),(8,58830448975883),(11,1008912431885770784),(12,8522958778534801662007),(13,1139534413333717165),(14,102816082436129),(15,1761313),(16,1581239),(17,12282093703),(18,41377089721582268952375402156777742360),(19,117661637206151),(20,1139543211910078497),(21,69521204589650608743833750),(23,1139547610023469201),(24,34155954825249060334985233),(26,9335065916776777981985),(27,8892384612297128894519),(29,71950834144088291674063033848939421714),(30,102815948431406),(31,1085491220019945625),(32,411078048215947592297046454630857218318378),(37,68457675951880885720917222854052151328),(40,544997684231667760),(41,136349643120727),(42,139102583791803),(43,126458200178776),(44,85770296057911),(45,896306371543924375888534757391),(46,74962256118053579940102176),(47,126039851166208986557374490),(48,544997683828957216),(49,1121528812796190873),(50,7896026202250874249295),(51,74960485185548574801010775),(52,69521204589671502216544456),(54,5111761502069724527681245322559536),(55,106114483224721),(56,69520835506133846121111594),(57,117270416733608749864181792),(58,1135035763319955535),(59,139104395567159),(60,139101174210593),(62,100617193595030),(63,103372345069028729326846104),(66,37782842865467203197976608),(67,2877773149089082458118),(68,594280738806770207593769426976),(69,747788327911460495553596801038),(70,435807790716356108556700885127),(71,11806461178467112427545),(72,123709487816849),(73,1666470417235894322),(74,15053088153034193207368),(75,8707705472140105195665),(76,12618009843415447429145),(77,1139534414675681425),(81,68457675951880885720917222853313921056),(82,12987070831176561827872),(83,58488567355921001171205125268318715929),(84,9335065916776575926288),(85,1085491218744877209),(86,8302025738899659399201),(87,8634112167667311665194),(88,8486470648439713308718),(90,145657968840491532117740717651911742996490),(94,8486470661088258416790),(95,61151627521332319459823603763085172768),(96,212949263467218823329530314758),(97,76473413581746696365514897),(98,1892430),(102,60150082125197759355514934805075025960),(104,60150082125197759355537452803077636128),(105,37480722275687667914407976),(106,118210050842771),(107,869298094256521262),(108,37783396483989687744757812),(109,7464233779847732975262144062267449),(110,9187514495383337844942),(112,626472622134691633110680289335),(113,76171182126824892632924220),(114,1080969473349320736),(115,123158255755297),(117,8486470648441726771297),(118,8855450581309045489808),(119,544983939262373913),(123,63145794036039231885188840001720819769),(125,4464621016031213133857),(127,85765933981751),(130,7464553199811563294391407538085921),(131,117657945710647),(132,11806425149669825126432),(133,11806997176647462387744),(135,76473192036149335736828076),(136,11806479223652350337056),(137,139103053250593),(138,136905372655817),(139,1013428677844263113),(140,9335174029558597247157),(141,623992505871281624397367328800),(142,16913268829),(143,76170812597398444479758378),(144,2398342472199041138710),(145,2434168957718266375670546225823776),(146,916150893189927583728709206114),(147,136352328237113),(151,127000640020519),(152,6936696433976766726171),(153,13873086586891230036024),(156,4746653355894327890007787840069654),(157,916107669368928827742095630342),(158,136904701305001),(159,9150666030035837517881),(160,123709286916303),(161,579421228312385541313386709047),(164,15101305032),(165,9150666030035837780000),(166,7504754027470264956863247135424522),(167,1121519465471008826),(168,138554170466413),(169,1008912431282774074),(171,1008909132612771873),(174,12618036865563303231567),(175,492788352769614011234948763533201547542566),(176,70730646508234894739955759),(177,1139543209829302432),(179,85772108693537),(180,9150666037726714454048),(181,9298240000219310465056),(182,9335174030107010637969),(183,8855365002463449587776),(184,53331683188765),(185,105563317993505),(186,6490995069910369124448569723273248),(197,9187532509781847302194),(201,960732746783178471124440047654),(202,131954281414705),(203,12322933991431280402446),(204,9150666050926625734753),(205,222104838832168),(207,1139547611030405301),(212,7464223873909382567510261274902572),(216,916151800548438126794470178866),(217,3800385095994014294027),(218,11806461178467179749408),(219,6125540256393235927987932551790632),(220,41377089726535842166114838651278385184),(221,1135043461243609148),(222,8670811988390598467730),(223,76171477301774764258885692),(225,824254950284402785),(226,127005875183751),(235,792727004046802990),(236,126455515504777),(237,138553498140704),(239,1035951071879544953),(241,517290348698313165347014244998052143661104),(245,139104932995244),(254,1135012671697158205),(258,123708481151121),(261,32038784983802034270830602),(264,111834272426525269655289906),(269,1035928528602734689),(271,37480722140570882396266543),(273,11437373171306787553299),(274,1053958323832209555),(275,1630361895557537869),(277,1925232),(278,1612345298024603689),(283,777520038636113978410867761199),(287,76473450475217251531636910),(291,1053968769124950074),(293,1085491215993086097),(301,114857139904939015883202619),(308,11807051219845809373232),(310,106114684493969),(314,9335065914028267380889),(315,68010010322557285734490256),(316,12618608887587232473170),(318,562997786136993818),(320,11806425149670160793647),(324,428),(325,139104932864213),(326,1053968769527603264),(337,62129386946608),(340,9150666053128802877545),(343,7600927852064342925327),(350,1012672735236750103585097056288),(351,9335169517712632610973),(352,12766200854579981811771),(353,1121444141474398230),(357,12953493664),(360,1378133375638200343),(365,91277847448039477437923375),(366,8634112159971266789426),(370,968374537145409671),(372,7600927852614098739215),(377,76471494611385895008600089),(382,136349643186265),(383,292759817054060569),(386,1121520013012082833),(390,916185040805901156987932467227),(392,1414163272303001611),(393,114860719424487788259008541),(399,9150666050919712956463),(410,109416273105244930240413738),(411,1441187618913452080),(417,108208011521560239842902054),(418,37478951172067865624117276),(429,1693419988130136120),(431,1630429516126609450),(434,463901001410535466),(443,481941791152136206),(444,1693419988130267192),(445,1441187618913452064),(447,1657386792527724592),(449,13577884607723579703375),(454,36271058496239748084465688),(455,108203325476540737525309487),(460,136349642924089),(462,1711436585126035516),(464,9150553435097082110009),(471,614085967338297850456077557895),(473,1657386792527921200),(474,13893034119),(478,1139513522277163178),(483,7018540703383010556353637383290886),(484,1414216049263861810),(487,1121520016166494365),(491,16711819465),(493,563012083009773610),(494,10994750418568285085706),(495,1666460520423284786),(496,108203325476540737525571663),(498,12987052816778589241376),(501,1121520016703504534),(504,9187491972433707212945),(505,14315155339691296497743),(506,1139514622124163105),(508,702630269467189303),(509,563016481458970684),(510,1666460520424325170),(511,436892599731879950),(518,1585320401323032608),(523,11807051150018298183712),(525,1711436585662906428),(530,1657386792259289136),(531,1504246261309063182),(532,1504246261309030414),(533,74959009171303100767199288),(534,53332488683552),(539,1837530776011939919),(540,15435915363),(545,487304290122605574295806762269036482232358),(546,123158188490785),(548,67707483715237151939543073),(550,37783101309046414865981457),(552,1013428127551463581),(555,544983387359035417),(560,72542633564303475236790304),(561,76171477301751673844007000),(563,9150666030035836985376),(565,868398),(566,1080992560946405475),(568,12987016787981905813536),(573,123708950945945),(579,891425033308082321392344514600),(581,1116998272918454304),(585,1012731670370267162274479472665),(587,413),(590,7084391982655930638369),(591,1139534415212970144),(592,103372345154604268534816850),(593,5132063720527578325892227462135952),(595,36574175444396339576037408),(599,2535600813684069037527286506037300),(602,1540357530760888342),(603,1540279456911474710),(605,1558374128293625882),(606,1121528813467205789),(611,463903200970727471),(615,6774564996098088503714114320130071),(627,66528238829624),(628,8633940977004730507328),(631,941321049181347888),(633,1013428126611669137),(639,13577312604387052888081),(640,1139539913442271385),(642,432),(646,420),(647,1135039054674198608),(648,11142189240628413808657),(652,190221686333466),(654,190221015138330),(656,34155733468816079134851104),(657,138555108810802),(659,13577312604387119996975),(663,1837521980522823709),(669,416),(671,2398342472199645175830),(674,37480648475195075696345126),(675,1540314092601532495),(676,424),(677,8486475169637500330190),(681,123158188458017),(682,12987052816778052313120),(683,9187491979582747443345),(684,1558304301116940314),(685,3948067150369521066031),(687,436898097961115674),(690,1558374127755821082),(691,14021083914122044071965),(692,563009332015751197),(693,463918595677175822),(694,1080966177365033011),(695,9150553435095270170681),(696,136904768675864),(697,53332220182560),(698,100616656707630),(699,58830784872486),(710,7785431122),(717,4612194978516896579613),(718,1013430876330533017),(719,1139534413333651629),(724,36573880323514957748928556),(725,13208413748962376736809),(726,292766414593589277),(730,34155733432794979099869216),(731,1139534415279685789),(732,594273482706093738611362365472),(735,13356005721448725143631),(738,53332488618016),(741,117659959230487),(749,43435675926542),(758,60486364449180741304786930597185806368),(759,91280983714334314741415950),(760,481918149437308975),(762,35738154827808),(765,136901748514982),(768,26391433527334),(783,463901001410535438),(786,32989308600346),(791,508963937799495697),(792,871585959134056320822714048544),(793,66527433523256),(794,292764765259038737),(795,105563586428961),(797,463901001343385614),(798,14429577351),(804,1117015858796429344),(807,128656685629522),(816,6174728218),(819,35737886392352),(820,12987070831177165439005),(826,1666390692912095282),(827,32439284351002),(830,463919145969901590),(833,75264635318065312367788238),(834,58830449360938),(839,59380809195562),(842,481941790816600143),(843,13577884581332616077360),(844,13577938677313427013680),(845,7785300018),(846,11806479192865622130720),(847,35738154893344),(848,34156139261156903793066016),(849,481917599077490714),(852,11806425149670160719904),(856,7785340978),(857,7708226811039945284971416212938800),(859,68725986951200),(860,1693422187489067064),(861,563009333223759931),(862,136905574121561),(863,59380809392170),(864,544971292731113504),(867,7627097172625338603273428251639856),(868,213856219643910),(869,303),(871,218254266155014),(872,213308745809960),(873,222652312666118),(874,13356496678129605500975),(875,224853617901608),(877,3449143),(878,129205167022126),(880,3547451),(881,11142698173774585741350),(882,216057524879400),(883,1053968771003670583),(884,886435798775119776134115835951),(885,70730646814520904912470075),(886,886435798775146797731880108079),(891,3350817),(892,220455571390504),(893,120906233110589793607516210),(894,7504798598752546588746912274677800),(897,76473745650164369546731686),(898,3186987),(899,218258695880776),(900,481917599413035034),(901,164378196393990),(904,103908211294240),(907,3547439),(908,3186995),(910,35738154893360),(913,13872514559909296537625),(915,3800385093794521276433),(916,3547447),(927,1819489987075645487),(928,8486470661086043586694),(929,1695790),(931,3547457),(932,11806479192865622130736),(936,68725987016736),(937,224306009833544),(944,3481935),(945,3514703),(949,3449175),(950,123158255870139),(951,3514711),(953,9298280541413661106343),(957,3514715),(959,562985690770702365),(961,309519165923789313519502458912),(962,111225344855148633803726895),(969,123155504037921),(970,3449191),(971,3481959),(977,3481963),(987,1139534415279661201),(988,131957099831405),(990,3416435),(991,3449203),(1000,8633923006042299809964),(1003,68727597662268),(1005,109412398870107954765848623),(1008,544997684231733304),(1009,123708548259985),(1010,68727597793372),(1026,508960090113040416),(1049,5792966772361025167496),(1066,100949475365906288218857546),(1090,105565331071033),(1108,131955220553809),(1137,13872496542763753201752),(1145,131951059804241),(1149,747786513489713465411993206831),(1152,102266863665299),(1154,11142297321521979711530),(1155,1892398),(1156,11806425149669892284448),(1158,911161652310523858267926855728),(1160,11142315338119512449038),(1164,11437526296992653131814),(1171,3514721),(1172,1925166),(1177,869297544165040273),(1180,3099395317540793450536),(1181,1139534415280070816),(1182,1139534414675706009),(1186,3481903),(1189,105563586494497),(1193,869290946961080477),(1196,136345952133207),(1199,3416445),(1205,1139516821147631770),(1207,1139516821147566234),(1211,3416411),(1214,139104932995253),(1220,1121520015226699929),(1225,13356577748428912345167),(1227,68727597629496),(1229,15704318051),(1233,134702658117778),(1236,102816619372691),(1237,3481969),(1240,9298240005718076661856),(1244,64987400504012844940984455),(1248,1918659564040838266886),(1249,32340684347767820887670790),(1250,13208332681418425950255),(1251,16913465461),(1252,9150639008432972570679),(1260,14020088509751603503133),(1263,106114617417881),(1272,8855473083357954695207),(1273,3416427),(1274,129206173646957),(1282,85771571175457),(1283,8486470663288824971398),(1286,111225787599529898595065903),(1290,1504261104783188038),(1293,136904298930380),(1296,16711876713),(1299,1914056233065988110),(1300,12953321521),(1307,118210788769938),(1309,123709555318944),(1325,68725986967626),(1327,13356005721448725102666),(1332,1974350),(1333,123155772473377),(1334,106114214789265),(1335,1035925232752582790),(1339,100616656593031),(1341,106115422724249),(1342,139101174210713),(1344,1139534414675976345),(1345,562985691509030944),(1346,562985691509047338),(1353,916151800548483178192161341490),(1354,136905574064343),(1355,1121520017039089872),(1356,544999334170386520),(1357,1035928531555958952),(1359,13208413754460270772294),(1362,1080992019110232231),(1366,96718234826095207838384153),(1367,1085491220019650705),(1368,123708816728209),(1374,4612194984014454849553),(1382,544988887400448032),(1383,1139544860908806301),(1391,13355929156955920621615),(1392,111230473644551600941629537),(1397,139101174177937),(1401,4612194960923368480800),(1404,37480832969660159670714408),(1405,1139547061006074073),(1410,118761685942470),(1414,4464621008333423632416),(1415,508942496047685664),(1419,132504104444049),(1420,1630361895557636173),(1421,198465338834984),(1424,103916064104594),(1425,842273197286178962),(1433,14430118089),(1435,203426094538802),(1438,16711065689),(1447,1139539913106481325),(1449,846779546498138282),(1450,17531343052985563827470346),(1457,1062978719843696715),(1462,1139544862318100653),(1465,139104932790485),(1467,13577312602188029632529),(1468,1666400588180938805),(1486,188022394642454),(1487,12322934001327489499150),(1490,139104932790453),(1491,1139547610023592096),(1496,12953550897),(1505,102816485294234),(1513,103366643761299),(1517,1666395640378646583),(1518,136904768684149),(1519,134702389682322),(1522,98416425255046),(1523,6125438744705404038538038238920710),(1524,1396148323836420134),(1526,1974318),(1528,69520097640890996886749318),(1530,1666395640982986834),(1531,8855274904080005603375),(1532,1666395639640449079),(1533,164380478373928),(1539,96718677547955175890878481),(1541,3506368),(1542,1139547610023583904),(1543,103916332572838),(1545,79170139185167),(1546,113259361722383),(1552,17531121683048928624328710),(1554,56826413423925238221193362),(1555,1139547061005811892),(1560,1135030814645682332),(1561,8486340044054479618216),(1569,9335151511563211866284),(1574,96217066512527),(1576,123709286916241),(1578,1121530463741853863),(1581,132503232192657),(1583,139101174456496),(1586,508942495779250208),(1593,1504261104783187982),(1597,106114617516192),(1598,1080981022584717456),(1602,8597218685024632193230),(1603,1139547061341356205),(1607,102266863780006),(1609,190221350682650),(1612,1085491219280551951),(1616,139104395559032),(1623,123158188392481),(1624,106115020071065),(1627,1612347497450889254),(1636,106113677393936),(1637,869283246352506959),(1641,936862535234707471),(1654,7084369463005371957271),(1660,1711436585662947388),(1664,118209782366361),(1668,1053939631262097546),(1670,842273747646120104),(1673,1135039055613829232),(1677,132506251927705),(1681,106115422748817),(1687,15704121419),(1696,76473708756678421285077164),(1697,1053968769527742514),(1701,118209782145048),(1703,131951059410991),(1704,116010692018355),(1709,139103321661585),(1714,126457662332999),(1715,62476251402708055010567876863376916520),(1716,9335174029561348718773),(1723,139104932995265),(1725,1139540460647653546),(1726,1139516821147631786),(1732,10469466139),(1737,12322906970383876218897),(1738,869298093920878737),(1740,1558374127755780122),(1743,1824026575072108616),(1744,563003285104230429),(1746,747805852612901954708832616486),(1747,98967926202513),(1748,1837537373954220104),(1753,75264118786712700137881800),(1758,136905574064281),(1760,3408064),(1765,1013428677642551441),(1767,1013430876934668495),(1768,11142342363015744405542),(1769,1121528813467697312),(1771,123709823328401),(1772,28723617905),(1776,1139534414742790297),(1779,9187491980133442781341),(1780,1121520016233332893),(1781,222655064268806),(1796,7261399777570449922909246547361830),(1798,102266863779879),(1817,83568722632727),(1841,6678442016945168629896),(1851,1666385744035799095),(1853,435803256654173686345998860422),(1856,936862535504150543),(1858,13208350699117684908079),(1862,1630361895893065770),(1865,9335151511563211907253),(1866,15975961310911032246286),(1880,139104395731117),(1883,869289297358094493),(1911,106113610784913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2501643 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a077c4db01dd 0x305430f412b81c2 0x56649481559a9e 0x56e017884b181a) (w 0x45c5b981491b9d 0x17c330411789ea 0x5620bbc84700bf 0x6246c48177022e)) (q (w 0x212c017853b02b6 0x266c73b415b9082 0x212c4208117108e 0x45e0ad850d0f7e) (w 0x132426080c901d9 0x2854423839709ea 0x45c42284410d2a 0x212c426802f0fe6))) (q (q (w 0x56c1448763109e 0x45e00b812b0193 0x211c407809104ed 0x4cc0c48bf905ee) (w 0x214c42083f9138e 0x1efc24b87c710a2 0x45c00b812b8a1a 0x266c4e38bda82b7)) (q (w 0x1920bbc8411096 0x1fcc0a484f30a0e 0x332c220857d0afe 0x21142d1850f0866) (w 0x213c4258851109a 0xf3c02c40658042 0x209418281588357 0x6ac429884b0ace)))) (q (q (q (w 0x214c6ec877b1082 0x125c3ea85050dc2 0x62402c4159909e 0x210442981590357) (w 0x1fe45fb872682b3 0x17745b141c790e6 0x73618988248393 0x28a455e41d1879e)) (q (w 0x776422884f0fe6 0xc142ab851f0581 0x214c42681d103ba 0x7440c481cc83a3) (w 0x1dec4208853109a 0x1f5428286e10512 0x56c0acc159092e 0x213208bc017022e))) (q (q (w 0xde08b8607006e 0x45e28687bf02ed 0x374c0adcc310291 0x1644204177897a) (w 0x35dc0bb818910a6 0x13cc59984a28313 0x16dc6c441cd893e 0x211c083805f0a02)) (q (w 0x2104308853b039a 0x6442941cd90a2 0x17244288841039a 0x776307803683a3) (w 0x78641e8d4f11f5 0x41c2768141093d 0x41a0a0ca811276 0xc4c412847b08a2))))) (q (q (q (q (w 0x241a083c14110a6 0x13cc2198c731826 0xa243b1884d093e 0x32c415f4141908a) (w 0x366422b8d89101e 0xa243bd88510532 0x1f540838141108e 0x1dec28286e1092e)) (q (w 0x2104428884d0512 0x214c3ed89068283 0x210408388450282 0x1dec4268851109e) (w 0x1f5428286e10512 0x50629d89f3092e 0x18540f9c61703c1 0x141438b81410322))) (q (q (w 0xdc00b81dd03ef 0x7060e0883c83bb 0x186a0fdc2350419 0x8d411241ff846a) (w 0x81e11a8bf08407 0x2a6a104c2e51079 0x8d4619420d846a 0x8864a9883c843b)) (q (w 0x762112c23514dd 0x365441e41d9846a 0x8be499883c8453 0x3422118c2350fa1) (w 0x7441e4233846a 0x926626883c803b 0x20f2046c08d1079 0x8d4015424d9b4e)))) (q (q (q (w 0x93e2cf883c8057 0x43a11fc235047d 0x8d42f7410f846a 0x70e0e1883c84ab) (w 0x20f204bc0971079 0x53c41e425793be 0x54e0a9883c829f 0x20f20abc1571079)) (q (w 0x39c41e40bd817a 0x98663d883c81cf 0x211a0f0c23503c1 0x18441a14235803e) (w 0x14343ca80e7035e 0x181c00b884b003e 0x9be4e38bf884d7 0x27e050809f0485))) (q (q (w 0x8d402f80791b11 0x112c212405f8a76 0xc1c0bd85a704ce 0x37ac367872b0dea) (w 0x6bc5f482d901e6 0x4d432d880f04ae 0x9f45fc8099026e 0x8d41b6829908fa)) (q (w 0x17c4298059028a 0x19c44258841109e 0x141439484970f5a 0x212428687bf0ed6) (w 0x17e303826b002e 0x1c5c0738a2905b5 0x212c02f884d0a0a 0x17e00b81651082)))))) (q (q (q (q (q (w 0x5a04cc47d0585 0x183c02f40a181ce 0x209403c826e81cf 0xa6438485f1028e) (w 0x8d428687bf109a 0x5c07380a11082 0x362453e8e3280f3 0x8d414c87090132)) (q (w 0x39c0508841109a 0x31200bc079002e 0x7bc00b81510d1e 0x17c42080e7109a) (w 0x5e010883f0142 0x73202fc615006d 0x59400b8c0d0c16 0xf3c412407980be))) (q (q (w 0x1b843df856704de 0x141428687d50ef6 0x1e442984970512 0x17c11a80171082) (w 0x182c0a080e080f3 0x214204cc017181a 0xc4c0838825079e 0x2104426809910a6)) (q (w 0x1dec24b87d502ca 0x1e428286e10512 0x38202fc05f002e 0x74203cc0170c0e) (w 0x181c00b81dd02ca 0x181c095407980f2 0x1e44298019002e 0x6642085c910a2)))) (q (q (q (w 0x5c6bb860f0191 0x13d403f40798032 0x37a41eb81490af6 0x2104010898900b2) (w 0x1e442982890ede 0x214c0d58019002e 0x66420801700f2 0x58a02cc0e1002d)) (q (w 0xdc0b2805900ee 0xdc00c8116806f 0x1660fb8016806f 0xda03cc4411b25) (w 0xda02cc01900b2 0x78201bc0590c12 0x241c02f80190d96 0xdc00b802f0192))) (q (q (w 0x9841108eb6805f 0x209418287f3089a 0x213c4268d2f0ad2 0x241a02cc8530f72) (w 0x214c02c8cc9089a 0x21044268845109e 0x56400c805f0aba 0x62401b8017005e)) (q (w 0x8441f8037002e 0x666f5819a802f 0x2092017c2230075 0x39419884cd0f6e) (w 0x210c427869f0fc2 0x16dc089857a806f 0x131c494405982ca 0xb34420884b024e))))) (q (q (q (q (w 0x2cdc642405f802e 0x210a03fc68b0d0e 0x3cc5f34099802e 0x2860d782d90446) (w 0x11c10540c98616 0x38643c861f120a 0xa6419780a10df9 0x42463282b901c2)) (q (w 0x125c39e825f161e 0x1efc28287290e2e 0x1fc42340a18a1a 0x11c416c84cd099e) (w 0x5bc14c81af100a 0x2224443888d1106 0x125c3c0801710e2 0xa243b185050e52))) (q (q (w 0xeca072c50d0f7e 0x942d082a301a6 0x125c3d6868d059a 0x211a012c2b904be) (w 0x42463280250142 0x1a343388aad161e 0x9607284970e7a 0x1b22069c4fd00fd)) (q (w 0x211c11180e781e6 0x6cc177881f01a6 0x15b45f482d90326 0x22e443e89f11136) (w 0x1c5c16680e5004a 0x14343df85050e52 0x17c49485c90c22 0x7e405b870a804b)))) (q (q (q (w 0xb5c023800d042e 0x187c4828be905a6 0x69c37e40b7835e 0xa641978be9065a) (w 0x97c14080b710f2 0xc3c0f386fc81a7 0x97c05b828081cb 0x1e140e48854816f)) (q (w 0x1b42083c87710e6 0x88c0f382d901ce 0xbb417381070532 0x241402381e5016e) (w 0x161c2e481af0c3e 0xb9c07240e784be 0xa64069837105da 0x19c42e480e710f2))) (q (q (w 0x39611a868d00be 0x27c444d802f17d1 0x264072887d005f 0x125c3d6873d059a) (w 0x141437087290e2e 0x14343df82890ec6 0x184401282351252 0x60c284857a804b)) (q (w 0xcc4412880f0a86 0x5cc558894a81cb 0x16602c85091436 0x211c27a861100fd) (w 0x1a3433885c90142 0x213c02f850d0f7e 0x5c42082991086 0x382073c929004a))))))) (q (q (q (q (q (q (w 0x97c587810905ce 0x5c438887d08c2 0x141438b84970e7a 0x1fe27a807e81c3) (w 0x211c01880a919d9 0x220c0d782d900fe 0x1ca41668889111a 0xa6428687bf0a0a)) (q (w 0x1fe1458c508063 0x21e46068ba7038e 0x59402f8929004a 0x3436440a981ce) (w 0x6bc30f822305b2 0xc3c0f386fd0da2 0xdc417682e70622 0xa6411a825f01a6))) (q (q (w 0x3034018802f001b 0x39c0b282350152 0x19c42e482cd002e 0x125c39e80250d1a) (w 0x141437087290e2e 0x17c494850d0f7e 0x1a6c2d08bdc804b 0x13141cb84730b2a)) (q (w 0x1ca416c80e90992 0xbe28687950a0a 0x172404c808510a5 0x214a018c841004a) (w 0x264042c84f15e6 0xc42e480e1004a 0xbe27e802e8063 0x208c054c1af108e)))) (q (q (q (w 0x2bcc55688bd0142 0xa6424b873d0ce2 0x1aec0f281c881a7 0x212408e8a8514b6) (w 0x214c11a847d1086 0x9400b88410532 0xc12070c0310b0e 0x379c05640e7830e)) (q (w 0xccc07f80ad82ca 0x3fe420801710a6 0x88c07983110d91 0x12d2083c19305b2) (w 0x1c74422803b01e2 0x3412f80ff0666 0x5c42788411086 0x38401286710b92))) (q (q (w 0x1ca438b84970e7a 0xa243b785050dc2 0x17c494850d0f7e 0x960188235003e) (w 0x212200cc1ad0031 0x181c012403182d6 0x149412d8750804b 0x32201dc4970faa)) (q (w 0x199c48282b905da 0x141439487170bea 0x212426a805c80bf 0x17442440c990a2) (w 0x96307802480bb 0x1ca437082370e91 0xb62070c3330e8e 0xeca07fc0f3035a))))) (q (q (q (q (w 0x214420412b84be 0x90c0978428826b 0x13342d18142825f 0x32402e884f108e) (w 0x21444258841024e 0x17601282cd002e 0x9442481b91099 0xbbc40740c980ba)) (q (w 0x62c26684fd0a42 0x210c42783df108e 0xa6402e80171092 0x9428687bf1082) (w 0x160c73b405d8192 0x8d4426884b1082 0x14343df805d0193 0x2fc45b405d804a))) (q (q (w 0x22bc45f88c11132 0x2fe24b87ad0f02 0x22e2044c0891175 0xccc085413788da) (w 0x2a54423410b90a6 0x50632686750ca6 0x147c31387110d5d 0x440238559084e)) (q (w 0x123c2408653016a 0x1dec3b186510c9a 0x3a3428687bf0512 0x17442f085e30bba) (w 0x4629d89f307d2 0xf2205ac0251099 0xb3400b814b0136 0x212c05a85830282)))) (q (q (q (w 0x1efc28286e10132 0x210414c805d0a1a 0x50432a888e816b 0x2244445828d0dd6) (w 0x50e28687bf1112 0x160c3268141138d 0x46c28687bf1096 0xb3402e82990286)) (q (w 0x9405a811b802e 0x13d434140b59082 0x19641cd89388283 0x5044478a9f0b56) (w 0x178c2f08473091e 0x13a410886510ca6 0x220c445828d0dd6 0x1e541668889111a))) (q (q (w 0x50e28687bf0532 0x5c4288127006d 0xde1668089059a 0x194c01b81410dcd) (w 0x10e4328864d08e6 0x14343df8299109a 0x17442080b50286 0x30a01bc017004a)) (q (w 0x16fc445405d8656 0x2224448888d1106 0x9401b811a8113 0x1efc06440379082) (w 0x8d205ac0250a1a 0x2d401b40c987be 0x1be414d86fa806f 0x85c00780b59386)))))) (q (q (q (q (q (w 0x1aa4173808b1ba2 0x11840d785a30b4e 0x1ba443d887110fa 0xb3400b8879048e) (w 0x141438b84970e7a 0x9428687bf0f2a 0x188c56f411b806e 0x222c14686ed05b6)) (q (w 0x5061668889111a 0x22dc40e80a10151 0x46c0a08299117e 0x1e5429d89f3006e) (w 0x9428287170a1a 0x2ab44608671002e 0x125c39e88bf161a 0x27cc01b811b0282))) (q (q (w 0x1c5c28687950a76 0x28600b80250a0a 0x6bc16d836f17d1 0x3742054c2990be2) (w 0x2a445c81090032 0x1c242f8832d065e 0xa640a080a103de 0x125c39e80170236)) (q (w 0x1e5428287290e2e 0x9429d89f30a1a 0x21c200cc68d006e 0x141438b80170282) (w 0x14ec4f9850d0f2a 0x1632050c037004a 0x12cc4e18651056e 0x169c07980f11ba2)))) (q (q (q (w 0x21f409c81af138a 0x21e412386e910f6 0x1e542828717059a 0xdc012850d0f7e) (w 0xbc405b411b8142 0x1cf445f88b7001a 0x1b843948717092e 0x9428687bf0a0a)) (q (w 0x46c34680a1006e 0x212a006c019046a 0x8d408d800d0152 0x141439487170032) (w 0x21ca006c0a1006e 0x108c219807b0862 0x2834045839707c6 0x22040d789c514be))) (q (q (w 0x21e4123887b10fa 0x141438b84970f5a 0x14ec4f9850d0f2a 0x340508037004a) (w 0x22fc06981748033 0x125c39e82cd002e 0x340508037004a 0x2a408f408b8032)) (q (w 0x8d2069c29903de 0x38419981af020e 0x34c46188b70116 0x28400680190532) (w 0x1c5c39486e1006e 0x241c006c0250a0a 0x3c42e7814c8033 0x19dc0908c93009e))))) (q (q (q (q (w 0x8d473b82890ef6 0x36a201bc50d0f7e 0x5c233404f8796 0x28630a800c8117) (w 0x284424804b1089 0x26424b858b04be 0x3400c808b0ce2 0x12e4278841059a)) (q (w 0x1cf45878aad01c9 0x22c420884f092e 0x6404c804b059a 0x12e00c8099026a) (w 0x22e2ef833f0351 0xcbc07881a71381 0x11429f8dd1065a 0x1efc09d8036808b))) (q (q (w 0x244201bc2350a1a 0x7bc38485f1008a 0x3fc38b825f006e 0x8d428287290532) (w 0x162c04c8841109e 0x360258019001a 0xb9c19f87ad0351 0x97c6328b0f092e)) (q (w 0x17342134019961a 0x144427f80810882 0x11624a85a8806f 0x8d442480671095) (w 0x2fb4006404b909e 0x1a34304816080cf 0x94006884d1082 0x2c6c2d940a180ce)))) (q (q (q (w 0x7a4129890481cb 0x1de03b8ca081ff 0xa340f781af02bd 0x27cc3ca888b1112) (w 0xc42083c50d0a76 0x88c02f86c906de 0x64c017884701e6 0x6bc05482d9103a)) (q (w 0x141437087290e2e 0x45a017c2ef0532 0x105a02fc0250142 0x110a054c4970e7a) (w 0x1cf41bd8667067a 0x3ce2868795092e 0x3cc17382ed1c11 0x21e444081af01fe))) (q (q (w 0x5c43d8871048e 0x141438b800d0c3a 0x94050850d0f2a 0x17c43488ade81e7) (w 0x222c16e828d020e 0x41e14c853b13e6 0x230c45b802f01c1 0x19c079810701a6)) (q (w 0x1c5c394805f0ce2 0x9405080170a0a 0x9428687bf0192 0x3430488410532) (w 0x324a012c83f001b 0x1efc144877b061a 0x11f429d89f30a1a 0x6540828698805f)))))))) (q (q (q (q (q (q (q (w 0x213c2d188430c6e 0x19e1da81de80bf 0xb4094848d075d 0x3f44dc817f0ea6) (w 0x66447980610066 0x17846f0807b1092 0x209436b81a51222 0x1eb438b812b0866)) (q (w 0xcbc1cc83010c02 0x168c02885ad065a 0x2140f784970a0a 0x212c12f8b0f18ca) (w 0x2144420884d1086 0x18443a18017109e 0x24f44a5402d804a 0x19c2d18699020a))) (q (q (w 0x2144421884b04be 0x125c3d68165109e 0x1d0c3088025005a 0x17b2016c60b002e) (w 0x19cc09582a3080a 0x1e3c3d485850c9a 0x1efc0db86d70616 0xc0439e87ad0e2e)) (q (w 0x1414286832d065e 0x97c5878c65092e 0xb630a802c80c3 0x319438b832d0081) (w 0x10612f8505161e 0x24f40b9809b1295 0x14a46b3406782ca 0xae404540858fae)))) (q (q (q (w 0x7bc1ed884e8117 0x1d0c3088841109a 0x94425870310a6 0x21340f78601034a) (w 0x97c308802d1082 0x1d0c00b8843109e 0x214a016c60b0c2a 0x179c49c403b8076)) (q (w 0x28612f85b48137 0x213c4248845087a 0x32601689290132 0x5a448380b1108d) (w 0x1d4a058c02d10a2 0x4941df838d0926 0x213c425899b1632 0x1cf42568671109a))) (q (q (w 0x241c24884cd092e 0x17142da89f30f7a 0x10f400b8dc1100a 0x2c4427802d108a) (w 0x9404c88491082 0x38342bb40d38192 0x2e94483884b1aca 0x34c4238805099a)) (q (w 0x2c4426884f108a 0x94064802d1092 0x143c15e804e8163 0x994429843d100a) (w 0xccc3c186a1109e 0x210405888530f72 0x2124422843d109a 0xb40648099109e))))) (q (q (q (q (w 0x213c424843d0142 0x13e0168099108a 0x28612f8a210545 0x18602081ef00c1) (w 0xf1c6ad829d0125 0x15c009839f00a6 0x2f425a88470686 0x37043de8977009e)) (q (w 0x1dbc2a487970ec2 0x2ddc3f980250512 0x1eb442288510b46 0xb4420884b092e) (w 0x4e00b8843109e 0x352c04780911049 0x1fcc00980e9096a 0x1cf43d6876f16ee))) (q (q (w 0x213c24b82890b46 0x21444208843108a 0x5c016804f1096 0x15dc4264013804a) (w 0xe5c0d28929011f 0x9427a84c905c6 0x214a049c04f0026 0x2c642088250ace)) (q (w 0x2c404880ed01b9 0x246016804f09ea 0x147c2a182c11081 0x2dcc244854b152e) (w 0x24c08180911252 0xa243ea86e10ef6 0xb401284970a0a 0x212c027801309ea)))) (q (q (q (w 0x15dc0cf8e0c8123 0x5c426810b1aca 0x24e01685050e8e 0x39c6c489291b31) (w 0xa243bd8847009e 0x2c6009802d0122 0x2c442189290125 0x211c01280171082)) (q (w 0x4e42580130122 0x9642883990855 0x1fcc048c7e30409 0x319431783990127) (w 0x210c422884f0b46 0xb400b88511096 0x65a058c013009e 0x1fcc34b82550b1e))) (q (q (w 0xcc441280e7182a 0x2114427825f161e 0x1d8404c88411096 0x2c42a489ab128a) (w 0x4c016804f002e 0x7f403f8ba68027 0x1fe0738017161e 0x182058c9070025)) (q (w 0x214442088430b16 0x2c40098017001a 0x6344064061909e 0x90c60a80e700fe) (w 0x251401682ff039e 0x1bf4632825f0a92 0xcc419781ef0616 0x2c3c5418041065a)))))) (q (q (q (q (q (w 0x3404c825f1082 0x19c4009858b009e 0x2c4030850d0f7e 0x83c0eb4013909e) (w 0x9340e1808d1252 0x398c00280030492 0x3441f80fd0066 0x22a40cc831f02ca)) (q (w 0x21242a98445195e 0x210c009800d107e 0xe00b8851005a 0x210c11a80910049) (w 0xc00980171096 0xc3d683828007 0x168c0168845092e 0xe00b88511096))) (q (q (w 0x6dc17d832d0e39 0x7bc15185e30b5e 0x2514483825f0f0a 0x183c42685491356) (w 0x214400688491152 0x5c42288431082 0x106001858b005a 0x9a2027c60f0005)) (q (w 0x252c1cc833700ba 0x4c24b873d1086 0xccc359405d802e 0x356c42982690f72) (w 0x1cf4483825f00ba 0x14ec24b89ab12be 0x2144020804f0a92 0xc00b88431082)))) (q (q (q (w 0x15244a281f28083 0xb40018041009e 0x1af433e4003909e 0x24042d080e91346) (w 0x6942c882e305be 0x24a442685770b06 0x15243cb8845073e 0xc01682351096)) (q (w 0x1060068013107e 0x13e07e81c105c5 0x3441f8547040d 0xa243b7802d108a) (w 0x87202ec2351096 0x3f40198a771cc6 0x3441f81650067 0x3e40ec883280c3))) (q (q (w 0x1114030805d1202 0x3441f80170aa6 0x372a020c0410026 0x14246de8dd7094a) (w 0x10402ec3051296 0x4c0018165002e 0xf5c51d83948083 0x5cc6f4850918fa)) (q (w 0xb400b8caf0c6e 0x186009800302ca 0x1fe03089070081 0x236030860f0081) (w 0xa3c03581310d45 0xb7c48080df0012 0x1b8c0d28c0f191e 0x714046884d03de))))) (q (q (q (q (w 0x1114030804102ca 0x3441f85531082 0x213c2a4894500fe 0x18402e80170026) (w 0x4c0018165002e 0x34019883e8007 0x3441f821b17da 0x21440018d1b1092)) (q (w 0x4e30480028013 0x150c05440098012 0x210c4208003155e 0x10d40224033802e) (w 0x139c3198253065a 0x199c34f8649085a 0x1065f6884910a2 0x212c019884905fa))) (q (q (w 0xb442288410006 0x5c42180090732 0x212a004c0030c12 0x211442080030082) (w 0xbf44218399005a 0x5fc00b81871092 0xa004c0130012 0x137449c403397da)) (q (w 0xbec180832f09c6 0x18d41ff85f50c92 0x212421f825d10a2 0xb43f98c15108a) (w 0x10600b88431082 0x10468d83990c69 0x1fcc42180030066 0x92a004c0170012)))) (q (q (q (w 0x10d404a4041831a 0x15542978acd085a 0x1fcc36b80411092 0xbec180825d04a6) (w 0x302c34f85f5124e 0x210c19888510006 0xb400b88451082 0xe6434f4045904a)) (q (w 0xcc4019804500bb 0x210c4208009104a 0x1343124009802e 0x20c120856b06e6) (w 0x3d4377800103da 0x1dbc38b815d0172 0x5c60585050cfa 0x13540058235001a))) (q (q (w 0x20fc42888490436 0x21144218841001a 0xcc0048235005a 0x608680171096) (w 0x468d80411409 0x2400b88430006 0x402980568003 0xb4004801f046a)) (q (w 0xb8a000c0030c12 0x2627e80630056 0xf9c2f882b315f1 0x34411685d7019a) (w 0x21344cd86d503de 0x1a340f586070426 0x210433880030c3a 0x27cc42588451086))))))) (q (q (q (q (q (q (w 0x15243cb80171b82 0x352c004402b805a 0x94c0534009901e 0x214a020ca830d3a) (w 0x249c39e80410056 0x2104605849705fe 0xb442280171086 0x3441f80330012)) (q (w 0x2642480030002 0x301c6d984690fe5 0xac39e8853022a 0x210c4208003092e) (w 0xcc004802d002e 0x34bc01740098002 0x2104494884d1336 0xea006c02d108a))) (q (q (w 0x5c42188410056 0x211c4258001001a 0x159c41240098012 0x214c60387f301ce) (w 0x1cf442188410056 0x141437084970faa 0x400b8dc112ee 0x4c01980091092)) (q (w 0x360b681ea8013 0x7c02b8b3d19f1 0x212401684970faa 0x5c42188410666) (w 0x1114657800d10a6 0x400480170006 0x3402c8176801b 0x5940008003002e)))) (q (q (q (w 0x600186090012 0x2001c2fb043d 0x54c62f40098612 0x310a006c0010012) (w 0xf6c464401397be 0x272435c40179176 0x21a446088c30552 0x214a015c4970f8e)) (q (w 0x166c44b402d87b6 0x213c016802f917a 0x5e00b88c48067 0xee45689b10d7d) (w 0x125c3d685a315c1 0x137404d402f805e 0x19a42d5829113b2 0x2a4c68980a50aaa))) (q (q (w 0x226c45c88c7026e 0x1f543c0802f10d6 0x1efc2a48797092e 0x6d4437402f8a1a) (w 0x35a020c3fb01c6 0x1160008119069a 0x22ba026c001077a 0xa84000403b8076)) (q (w 0x18e1a3800080c3 0x2035c3510001 0x1b74000407f8402 0x23618e80008107) (w 0x204ac3190001 0xc8400040998696 0x29619280008137 0x2053c3270001))))) (q (q (q (q (w 0xca400040a986ae 0x2f6004829e8163 0x2064c00903e9 0xd34000403d807a) (w 0x3461a48000819b 0x2069c2a70001 0xc6c00040d786aa 0x37e4d4800081bb)) (q (w 0x2070c2030001 0x2f4c00040e3969e 0x3b64b7800081d3 0x2079c0091841) (w 0x309400040f598be 0x3f600482d081f3 0x2081cd0d0001 0x245aa410594f6))) (q (q (w 0x42e0048da4820f 0x208ac76d0001 0x241a241179afa 0x47e69180008237) (w 0x206ac0d50001 0x2d4c0004121893a 0x4a66bd8000824b 0x2095c22f0001)) (q (w 0x17ec00041318462 0x4e65918000826b 0x209dc3bd0001 0x6c000401d803a) (w 0x5061fa80008037 0x20a1cacf0001 0x154000414792d6 0x52e127800080ab)))) (q (q (q (w 0x20a6c23f0001 0x46400041519786 0x43e08780008233 0x20a9c00907b9) (w 0x240a74097812e 0x55e0ab8000829f 0x20acc2750001 0x240084001837a)) (q (w 0xdfc2fa816e8013 0x1eb42f18215042e 0x11c0794011892e 0x5762ba813481e7) (w 0x9e20afc7730269 0x21320b0c84712b2 0xd7c422416397ea 0x5b60f28169909a))) (q (q (w 0x1d0c49485490f46 0x2a4222848a82df 0x340b780a50656 0x1040da886a82eb) (w 0x137411384ae8083 0x231c35b829106f2 0x4fc5498463026e 0x1f1c45c886b1a26)) (q (w 0x1efc2a487a3092e 0x1d1c01580410a1a 0x3a3445e41378a0a 0x2a4c0d8868f0bbe) (w 0x14343df85490f46 0x6040c28630827f 0x414095863082ef 0x125c3c08033104a)))))) (q (q (q (q (q (w 0x58623e81608257 0x4ac0bdc01f046a 0xec144876f109a 0x42408d412b9252) (w 0xad42ef85e310de 0xcc0208137027e 0x1e8c04485050e8e 0xac05780170a92)) (q (w 0x1d0c095804b002f 0x5d449481e50076 0xa3c128806c8067 0x5dc05383890452) (w 0x1e0401788250132 0x5ec4288929092e 0xa243b7884d1092 0x292017c7431252))) (q (q (w 0x1d1c020803b8656 0x1e8c04488510a0a 0x12c494802b0a92 0x5d40198743005e) (w 0xbe195848a8057 0x363a1800d02d5 0xce4338e8d10c5 0x2b34329851f0d59)) (q (w 0x1f1c311862706f2 0x226a020c5dd092e 0x102025c8b91d1a 0x2272020c6c105e2) (w 0x12c02088bb1d1a 0x2fc05783350066 0x37400680170d1a 0x1e8c01581e50106)))) (q (q (q (w 0x210a00bc7430a92 0x26a015c83f0d82 0xbc009c0e90026 0x3449480170276) (w 0x582006c74302d6 0x8d400bc2890ede 0x21243a1800d003e 0x3b401e8044801b)) (q (w 0x11c00880c8805f 0x1e8c746870518e6 0xa242a483f30ec6 0x22a442685730b8a) (w 0xbc42788451096 0x4600687431252 0x3c05d85e301e5 0x14742e886850012))) (q (q (w 0x2134421899b173e 0x2114697884b029e 0x1d8c3bd87a3109e 0x1d0c49482890a92) (w 0x460068011025a 0x46008874302d5 0xbe0ab814f1085 0x2fb4424800d0022)) (q (w 0x460758a36801b 0x24423828f0411 0x21144cd884307c2 0x1a3405f884b10a2) (w 0x6642a487970042 0x2142004c16b109e 0x2134425884507c2 0x1e5c4278009046a))))) (q (q (q (q (w 0x24a40068bed0a92 0x25a004c8490e86 0x17440ca88250bba 0x34bc2da81a302e2) (w 0x2114454899b1086 0x152423587a31096 0x67c42789290042 0x243a1816b02ba)) (q (w 0xbc4248bed001a 0x221409940098012 0x212c016884c801b 0x2c841c2402d909e) (w 0x15243d18168805f 0xae01588508067 0x36032800d10a1 0x4c19580cd0915))) (q (q (w 0x24a40b780090296 0x125c3e38009001a 0x365f687431252 0x10600f805500cd) (w 0x212c4e3847d02c5 0x10411a850d0f7e 0x12e004800d1252 0x245f6805500c9)) (q (w 0x24a4025800d003e 0x24a4025803280cb 0x2a401a81408067 0x240a58bed0026) (w 0x7940328929001a 0xbc4099400d8066 0x125c3e3883f0112 0x24a400685490f46)))) (q (q (q (w 0x1945f688510096 0x2a40618172801b 0x17a019c16502b2 0x764258851003a) (w 0xb201acd770089 0xd601e803517da 0x11642580751089 0x212c422899b1325)) (q (w 0x12e2a487a30e86 0x340f280830069 0x24a4026804a806b 0xd65f6800d006a) (w 0x5b2025cb3300d1 0xd44948dc113e6 0xfac1fe404d8e86 0xa3c06380cf00bf))) (q (q (w 0x3402681390162 0x24a46e087bd0012 0x126c54a404d806a 0x12e27a854b0096) (w 0xe4434583d11609 0x12e27a804b1b66 0x12c25d4065808a 0x25dc026812d0e86)) (q (w 0x3400489291b82 0x3404407400d806a 0xcac0df869f0606 0x210a01ac021014e) (w 0xcac010810100ba 0x18f40eb404b803e 0x15d4025874100fa 0x98c08381688097))))))))) (q (q (q (q (q (q (q (q (w 0x1e8c34f85f505f6 0x22026c32b0a92 0x344948021003a 0x8c0218be480bb) (w 0x9440eb804d05c6 0x12c108805d0bea 0x34c08181cb0aea 0x294058832b051e)) (q (w 0x213c01080090036 0x1efc24b87ad10a2 0x1d0c006816f0a1a 0x4043a040239252) (w 0x10e181880f009e 0x34c021803b0d3d 0x224428801f006a 0x11401085490f46))) (q (q (w 0x24a43a1816f0046 0x67c0164023801a 0x24a40f2803d0346 0x2c201ac00d02ba) (w 0xd4032801b0206 0x34004802302ba 0x8e5f689290e86 0xee03080951a81)) (q (w 0xdec6cc83a1108d 0xa243bd80211086 0x1d0c02e85050e8e 0x1eb401d809b0656) (w 0x5bc011812d092e 0x24006801b1252 0xdec1d080448047 0x26a01dc5050e8e)))) (q (q (q (w 0x2240b7803b0656 0x15243d180230e86 0x7400680211252 0x125c3d680210012) (w 0x350a00ec929001a 0x74147803b938e 0x8c494800d0042 0x26c03581a2803b)) (q (w 0x2fb400e40238036 0x8a01ac035003b 0x7401a806502ba 0x1d0c494800d0012) (w 0x1d0c00d80648047 0x2449480230206 0x2fb4006801d02ba 0x3619581ba8013))) (q (q (w 0x7609d81510345 0x1592011c523108d 0xd642988250a56 0x1c2004c9070011) (w 0x8cc07a403d9a9e 0x140038a070c22 0x1541558d51018e 0x452021c009028e)) (q (w 0x9fc53683850322 0x1fc0d18611007a 0x10c01681e50012 0x281c011403d83ca) (w 0x141478d51018e 0x3b409c80b10c22 0x340924023807a 0x1efc076828f1526))))) (q (q (q (q (w 0xf405880230a1a 0x11f432984a0801b 0x211c144876f0d62 0xa3c6a880c7140e) (w 0x4e40588611000a 0x14343df805e800b 0x38414780c7022a 0x1409281390162)) (q (w 0x16004803d001a 0x212a006c27f0709 0x15244a2825f120a 0x213c0048843107e) (w 0x214444280b68047 0x251436d88431096 0x125c2a4850d0e7a 0x214201ec83f0012))) (q (q (w 0x213c01e884b071e 0x2441f85490f2e 0xa3c053403d800a 0x11600288428087) (w 0x12e07c80b317cd 0x85c026cbfb0215 0x6bc4828109009f 0x1cf42e4884b107e)) (q (w 0x319415c8549128a 0x125c022825f161e 0x3c025405d8012 0x241430f810903ca) (w 0x212c41f884d035e 0x97c19582b900ba 0x25140228b0f18ca 0x2424b85490e7a)))) (q (q (q (w 0x8645fd8152808b 0x116022884e8097 0xb4a02ece811089 0x20ca02fc29105ce) (w 0x29c07c8039018e 0x210c6e881e5003a 0x32bc2a48945109e 0x6bc22280a90aa6)) (q (w 0x7641f80591096 0x158c3f980911091 0x12c293839d013e 0xdc41768047101e) (w 0x17c6e8824305de 0x210c0d780b704be 0x20fc2e4884b10a6 0x1cf46e0895f109e))) (q (q (w 0x15244a284970f5a 0xe6004850d0db6 0xe5c6b2843319a5 0x283412f8a5f0486) (w 0x210c4cd81af0aee 0xe4425884d10a6 0x27cc3d68945003a 0x246e084970a92)) (q (w 0x114427883f046a 0x7ea002c03d000a 0x3ac41558607000e 0x12003c0ed028e) (w 0xc1bd401d8c0e 0x1004613832b0bea 0x1a3435f86850bba 0x10a001c4970e7a)))))) (q (q (q (q (q (w 0xc169832b03ca 0x2214245899b035e 0x212c41f8851109a 0x7428686db1086) (w 0x1e0048005000e 0x1c3388077107d 0xbac1694007800a 0x1244e040398522)) (q (w 0x1afc342800f0bce 0xe8c534403d8c76 0xe414d803d1386 0x6bc2d589c50c9a) (w 0x214442688531336 0x15243cb884b138e 0x2428687bf0db6 0x1400e883f007b))) (q (q (w 0x32640ed4043800e 0x74c0f480e4808b 0x190a024c61f0c76 0x10842e885dd008a) (w 0x30544228c5b0846 0xf145bc80490c16 0x266c74289c50b42 0x1efc425884d10a6)) (q (w 0x152428687970f46 0x1c30e8009003a 0x20fc00280430ce2 0x270c4cb8544800f) (w 0x221416b80f10962 0x15243cb80390b56 0x15dc1d2850d0db6 0x156c534401d835e)))) (q (q (q (w 0x20fc4258607109a 0x140048007046a 0x212c5d88904800b 0x14031815103ca) (w 0x1e0048549128a 0x374201cc1e502a1 0x2c3c48482ed009e 0x210c0d7804384be)) (q (w 0xac4003884b109e 0x251424b873d000a 0x20fc2e480090a92 0x43c1628e92800f) (w 0xe448240458342 0x12e031838504a2 0xa6c16c80b90ca1 0x374430f800f1386))) (q (q (w 0x169c025884304be 0x21344cd81af1d0a 0x2514158884b109e 0x1efc36d85490f2e) (w 0x24003883f0a1a 0x289c2a44007800a 0xe601c83648097 0xe12027c607000d)) (q (w 0x196142805980c6 0x19e33382ef0ae1 0x359403288471086 0x15dc2d0860b182a) (w 0x1430f884d1d0a 0x212c0d785490f2e 0x1c027803d0012 0x9641298e0880cb))))) (q (q (q (q (w 0x94402c899b1086 0xac401e867100ca 0x1e5c003861d000a 0x212c0d7804f0a92) (w 0x25f4093403d8012 0x3b4053828f05a6 0x143436d836503ca 0x270a032c06b035e)) (q (w 0xb5c2a2829b002a 0x328409385771232 0x25f44218259109a 0x1a34032825100b2) (w 0x68442581af007a 0x1b6c00380050562 0x20fc004804f0a1a 0x2401c884a800f))) (q (q (w 0xb2a01cc005107e 0x74221403d82ca 0x266c42181af01fe 0x1e5c01e884b109a) (w 0xe43038549128a 0x8d400282b10012 0x7630e8007107e 0xa601485430225)) (q (w 0x5440f282cb0045 0x740038165000a 0x187c30882e8800b 0x20fc031838504a2) (w 0x353a003c0091096 0x1fc1b281a3001a 0x7642581e501ba 0x68c0aa819114d9)))) (q (q (q (w 0x49406881150c22 0x1c425883f003a 0x1e00280090c0e 0x97c084833f0099) (w 0x213c0d7805f0d52 0x172442588531086 0x251424b873d000e 0x181c28686db0a92)) (q (w 0x45a003c83f0012 0x91412881e5005e 0x794074401d8486 0x3340d7863b003a) (w 0x212466484f2803b 0x38c0d14023813a 0x214428f8119001a 0x213c01182f308e2))) (q (q (w 0x2114575880f0c0e 0x251400e8611182a 0x212c1448549124e 0x1c06680550012) (w 0x17c021822a800f 0x143439e89450db6 0x210c2e484970a92 0x2442581af000e)) (q (w 0xa6c4e14007907e 0x19542d5864d001b 0x1efc5bc863b0092 0x6bc2bb83c50a1a) (w 0x762a487971d0a 0x172c1d2800d05b1 0x360d78577108e 0x340118d9f0819))))))) (q (q (q (q (q (q (w 0x3a54128862d04da 0xa2449385050c3e 0x6bc2bb83c50db6 0x2de401681e90336) (w 0x14343df88531336 0x2134742884f0b4e 0x212c00385490f2e 0x13bc218400d8012)) (q (w 0xf8c006807b0472 0x182c427802d14be 0x214c4cd85490f46 0x1c4268577072e) (w 0xb6004884b035e 0x8c58b8da11049 0x187400e8c130842 0x240d785770746))) (q (q (w 0x213c02d800c8073 0x21146b288470072 0x266c2a487a3005a 0x1c426857710a6) (w 0x36004884b035e 0x74442801505ad 0x1efc5bc86db0092 0x6bc2bb83c50a1a)) (q (w 0x762a487971d0a 0x175c11c80670055 0x21146b28423108e 0x1e8c30e801d0c16) (w 0x3a142d088531336 0x21342bb85490f2e 0x76421884b035e 0xf8c211843300b9)))) (q (q (q (w 0x97c52f8a0d0c3e 0x34421801d109e 0x214c0d78577072e 0x1eb4425884d1336) (w 0x1c2a487a3092e 0x18e4094400d8012 0x32c04682ab005e 0x15142bb401d829a)) (q (w 0x199c0ea80b48057 0x1efc00782390d82 0x7a428687951d0a 0x1ca40d7805f0056) (w 0x54369402d8a0a 0xbc448c82d70536 0x90c12f873f0092 0x1ca438b805f005a))) (q (q (w 0xf1401581f10a0a 0x15dc28687951d0a 0x4ec0094015835e 0x54421801d019a) (w 0x266c0d7802b03ca 0x34346884b109a 0x20fc0038009000a 0x356c0518848800f)) (q (w 0x203c12087f303d2 0x2ab412f8b0d006e 0x363d6873d0012 0x3341c38ccb18e5) (w 0x1c2c5800d1086 0x1d8c2828717092e 0x314427884d0512 0x360038609000e))))) (q (q (q (q (w 0x2122009c609000d 0x97c4078d5b0b72 0x125c39e8843155a 0x21140048c15109e) (w 0x11415780f4802b 0x4c0068009002a 0x3641f80070c2a 0x32009c8a907c9)) (q (w 0x47a006c0070c1e 0x183c00340158322 0xfc0558148803b 0xbe00a8848805b) (w 0x1e45cf80230fe5 0x8e42680091a5e 0x213c3f98d4f1579 0xa243b180228073))) (q (q (w 0x155a011c845109e 0x11f40c8864f0a3e 0x214c42280390062 0x8c4238009109a) (w 0x4c017403d801a 0xf44288023108e 0x1ee400c88430072 0x249c003858b109e)) (q (w 0x7442680090512 0x1824422800d10a6 0x15740184013800e 0x8c664811e8047) (w 0x213c3dc80191086 0x214c00e80070b16 0x4c0408c15001a 0x1c3048009108a)))) (q (q (q (w 0x167423d815a801b 0x18540064013831e 0x2a92003c83f000e 0x3634581350b82) (w 0x14426680a110a1 0x183c4258845100a 0x84421884f04be 0x664548009000e)) (q (w 0x3426684f500ad 0x36c428819f0346 0x125c6328b0f0f5a 0x1724004868d0036) (w 0x213c00380211086 0x64424860f1096 0x69460a8254801b 0x84004813501ce))) (q (q (w 0x10cc266857e803b 0xe6402888e30306 0x1f1c00e8851138e 0x125c63288250e2e) (w 0x34429877f0a0a 0x213c12f80191092 0x84307884b1086 0x3502006c009000e)) (q (w 0x22a00cc13100c2 0x125c6328b0f0f5a 0x22a425381228047 0x210c12f88451092) (w 0x2442780070042 0x1ac6b4402f8b16 0x214a018c01b0346 0x19c409e80310046)))))) (q (q (q (q (q (w 0x210c12f800d109a 0x162c004884f0042 0x24a011c02f000e 0x1d8c3d68399006e) (w 0xa2424b8c650e2e 0x211401780230a0a 0x84421800d109a 0x7fc004884f000e)) (q (w 0x121a006c009001a 0x8e37281350f36 0x199c19f833d045a 0x14343ca86710bea) (w 0x8e411d802a805f 0xc6304800c8057 0x194c6a1828f0419 0x7ac0ce80d716da))) (q (q (w 0xdda01bc6070042 0xf642688450a26 0xd41bb80e70239 0x1dec426858d007a) (w 0xbc12e87f30512 0x212c4cd803710a6 0x187430388450062 0x844218009001a)) (q (w 0x196c0114035800e 0x94c28687950ce2 0x5a2011c02f04b2 0xbc01180350472) (w 0x14ec4f9803710a6 0x3430e86071336 0x2400380211086 0x32011c0311096)))) (q (q (q (w 0x15e4424402f8c0e 0x177457d80d50022 0x147c2198397108e 0x31cc2ed856b0ba2) (w 0x21440038d2f06ee 0x1d8c4cd884d0046 0xbc29d89f30512 0x46018884b108a)) (q (w 0xc339823d196d 0x4c414780611a86 0x17d4333832b190e 0x3442980110056) (w 0x214400380211086 0x1e544cd884d0046 0x212c004802f0a1a 0x1c6403940038062))) (q (q (w 0xec2c680bb017a 0xc34686550222 0xbc282899b0e8e 0xc4425802310a2) (w 0x8416680091086 0x315409a4003800e 0x4600d8018801b 0xa00cc6110005)) (q (w 0x3c060401b8c2a 0x374412185a503d2 0x3e12f85930b2e 0x69409a856f05c5) (w 0x8442184ad001e 0x44424400f845a 0x194c0068199138e 0x211c013847d0c96))))) (q (q (q (q (w 0x2c3c15c832b001e 0x210c20f884f18ca 0x141438b899b0042 0x212c28687bf0f2a) (w 0x2400c884d0036 0xc30580070006 0x29ac03781a28007 0x183c019400782ca)) (q (w 0x74427400d8042 0x252c1f88636801f 0x1aaa008c165015a 0x193c429851f0152) (w 0x11f4222860f0f72 0x125c3d687850bba 0x21140048003046a 0x6642788491086))) (q (q (w 0x7c096855f00ad 0x2a40af401b846a 0x213400080a50162 0x4d406f81a50aee) (w 0x62000c0051096 0x418f40198c2a 0x8d44548d650036 0x154c22288491086)) (q (w 0x600c80090006 0x21c2b080f11739 0x484023800b0a32 0x1430f8365025a) (w 0x97c4248179107e 0xa243bd876f1086 0xc11a8009109e 0x420f80191096)))) (q (q (q (w 0x8942248e7a8017 0x59409a80df03b2 0xed42a98445195e 0x400583b50332) (w 0x212400180090032 0x194c01481428003 0x1f1c4cb835b10a6 0x1824000400b892e)) (q (w 0x181c0d2808e8033 0x6c0028017026a 0x4424801f1aca 0xc11a80191096) (w 0x18da000c0010c16 0x4ba002c94b0122 0x37a460a86970866 0x40b2800501ce))) (q (q (w 0xa243b1884304be 0x125c3d685050e2e 0x21140018009109e 0x106c29b81e2802f) (w 0x356c42989c70682 0x44a58637104a 0x14143a3884304be 0x2424b87d50f5a)) (q (w 0x243200cc8510006 0x13442d786d7086e 0x265c19e86c7067e 0xa04407815910a6) (w 0x59441f812701de 0x14143a3825f0002 0x6424b87c70f5a 0x24421885101f6)))))))) (q (q (q (q (q (w 0x1c8a00dc003046a 0x76428880f0732 0x1c1c21b85e906fd 0x12da011c6f70dea) (w 0x11dc4cb869b01fa 0x1bcc38c802309a2 0x125c3d682890ede 0x11040978b768047)) (q (w 0x434011817d0102 0x3442989c7003a 0x3ec00c81450036 0x1574422801710a2) (w 0x1d8c421825f0002 0x1eb428287170512 0x2442784970f8e 0x1f92006c003046a))) (q (q (w 0x1b5c3a9890d0806 0x136426885af01b2 0x265c1bc833d067e 0x1aca00bc25f0502) (w 0xbec1808371010a 0x214c4e38851002e 0x400680410022 0x14143a3884304be)) (q (w 0x125c3ea87c70f5a 0xc11a8009109e 0x3c0aa883e801b 0x3e004800501ce) (w 0x214c4e3802302f9 0x18bc00c8d5b028a 0x168c07d810d0d2e 0x21140078851004a)))) (q (q (q (w 0x210c12f80010aba 0x125c3d685050e2e 0xc11a8009109e 0x2a62007c00d1096) (w 0x271c099885101ee 0x3c020801110a6 0x1f1c3ea800d1096 0x8d442784970f5a)) (q (w 0x3600088430006 0x21441cc80530015 0x3400284bd1a36 0x8d40b288430002) (w 0x29b400340018006 0x160b282cb14d6 0x1477781050f25 0x5242ab400582ca))) (q (q (w 0x1544c481671862 0x5940008005003e 0x2641c340078006 0x40018165000e) (w 0x7941f189f4800f 0x12c213884d06fe 0x211460a80390882 0x125c3d682890ec6)) (q (w 0x4c6a787f3109e 0x8d4077880f002a 0x1544298021107e 0x240018005003e) (w 0x2600388510002 0xc000802d0009 0x3bc40740058012 0x20fc0038851000a))))) (q (w 0xc11a80010042 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h55 h57 h59 h61 h79 h92 h95 h97 h109 h119 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2501643 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3909,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1058,(R u34 Z1911 34),(R Z2802 u114 114)⟩,⟨⟨Z310,Z4064,Z310,Z310⟩,Z1226,(R u57 (R u45 Z2083 45) 57),Z3111⟩,⟨Z548,Z1412,Z2262,Z3495⟩,⟨Z815,Z1646,(R Z2487 u128 128),Z3758⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3938,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1094 18),Z1965,Z2871⟩,⟨⟨Z373,Z4115,Z373,Z373⟩,Z1262,(R u98 Z2157 98),Z3222⟩,⟨(R Z612 u92 92),(R (R Z1495 u95 95) u125 125),(R u45 Z2330 45),Z3574⟩,⟨(R u82 Z910 82),Z1764,Z2647,Z3805⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z3965 u15 15) u79 79),(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1153 u31 31) u55 55),Z2021,Z2901⟩,⟨⟨(R u65 Z437 65),Z4160,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1319 82),(R (R Z2217 u111 111) u123 123),(R u63 Z3271 63)⟩,⟨(R (R Z668 u79 79) u109 109),Z1516,Z2370,Z3616⟩,⟨Z960,(R u34 Z1800 34),Z2693,Z3847⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4035,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1192,Z2053,Z2978⟩,⟨Z498,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2239,Z3339⟩,⟨Z722,Z1542,Z2448,Z3684⟩,⟨(R u82 Z1012 82),Z1850,Z2756,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3916,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1070 u81 81),(R u98 Z1932 98),(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨Z329,Z4073,Z329,Z329⟩,Z1231,(R (R (R Z2115 u97 97) u109 109) u121 121),(R (R Z3121 u92 92) u123 123)⟩,⟨(R Z560 u79 79),Z1447,Z2268,Z3521⟩,⟨Z819,(R (R Z1656 u95 95) u128 128),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3945,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1113 82),(R Z1983 u55 55),Z2876⟩,⟨⟨Z401,Z4122,Z401,Z401⟩,(R (R Z1283 u81 81) u121 121),(R u98 Z2163 98),(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z616 u92 92),(R (R Z1499 u95 95) u125 125),(R u45 Z2335 45),Z3579⟩,⟨Z924,(R Z1769 u33 33),Z2655,Z3817⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z3972 u15 15) u79 79),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u119 Z1159 119),Z2030,(R u57 Z2932 57)⟩,⟨⟨(R u65 Z447 65),Z4167,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1332 82),(R (R Z2221 u111 111) u123 123),Z3317⟩,⟨Z694,Z1528,(R Z2377 u109 109),Z3620⟩,⟨(R Z966 u81 81),(R u34 Z1811 34),Z2700,Z3859⟩⟩,⟨⟨⟨Z262,Z4045,Z262,Z262⟩,Z1202,Z2057,Z3007⟩,⟨Z512,Z1397,Z2243,Z3397⟩,⟨Z789,Z1551,Z2457,Z3718⟩,⟨Z1027,(R u45 Z1866 45),Z2767,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3924,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1075 u81 81),(R u98 Z1942 98),(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z336,Z4078,Z336,Z336⟩,(R u57 Z1239 57),(R u34 Z2128 34),Z3195⟩,⟨Z581,(R (R Z1470 u31 31) u61 61),Z2273,Z3539⟩,⟨Z823,(R u98 Z1736 98),(R (R Z2615 u55 55) u59 59),Z3784⟩⟩,⟨⟨⟨Z158,Z3952,Z158,Z158⟩,(R u82 Z1121 82),(R Z2006 u111 111),(R Z2881 u55 55)⟩,⟨⟨Z405,Z4137,Z405,Z405⟩,Z1288,Z2179,(R u63 Z3235 63)⟩,⟨(R u45 Z625 45),Z1503,Z2343,Z3593⟩,⟨Z936,Z1780,(R Z2671 u50 50),Z3828⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z3979 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1182,Z2042,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨Z455,Z1344,Z2226,Z3323⟩,⟨Z707,Z1533,(R u63 (R u45 Z2385 45) 63),Z3639⟩,⟨(R u18 Z981 18),(R u98 Z1828 98),(R (R Z2721 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨Z282,Z4050,Z282,Z282⟩,Z1214,Z2062,Z3071⟩,⟨Z528,Z1401,Z2253,Z3458⟩,⟨Z793,Z1618,Z2472,Z3724⟩,⟨Z1039,Z1882,Z2781,Z3896⟩⟩⟩,⟨⟨⟨⟨Z113,Z3931,Z113,Z113⟩,(R u18 Z1083 18),(R u98 Z1949 98),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨(R Z351 u79 79),Z4109,(R Z351 u79 79),(R Z351 u79 79)⟩,(R u57 Z1248 57),(R u98 Z2148 98),(R Z3200 u61 61)⟩,⟨Z598,Z1479,(R (R u45 Z2299 45) u61 61),Z3553⟩,⟨(R Z827 u79 79),Z1751,(R u119 Z2627 119),Z3792⟩⟩,⟨⟨⟨Z184,Z3959,Z184,Z184⟩,Z1132,Z2016,(R u119 Z2889 119)⟩,⟨⟨(R u1 Z421 1),Z4154,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1299 18),(R Z2195 u59 59),(R u63 Z3267 63)⟩,⟨Z650,Z1509,Z2349,Z3602⟩,⟨Z948,(R Z1794 u97 97),Z2682,Z3832⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4025,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1187,Z2046,(R u57 Z2969 57)⟩,⟨(R Z483 u2 2),(R (R Z1367 u31 31) u59 59),Z2231,Z3331⟩,⟨Z718,Z1538,(R u63 (R u45 Z2396 45) 63),Z3661⟩,⟨(R u82 Z999 82),(R u98 Z1838 98),(R u119 Z2730 119),Z3875⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4059,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1222,(R u57 (R u45 Z2070 45) 57),(R Z3092 u59 59)⟩,⟨Z541,Z1406,Z2257,Z3488⟩,⟨Z797,(R Z1628 u31 31),(R (R Z2482 u111 111) u128 128),Z3737⟩,⟨(R Z1048 u17 17),(R (R Z1904 u97 97) u109 109),Z2794,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3912,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1063,(R u34 Z1916 34),(R Z2804 u114 114)⟩,⟨⟨Z316,Z4067,Z316,Z316⟩,Z1227,Z2094,(R (R Z3118 u123 123) u128 128)⟩,⟨Z554,Z1413,Z2265,Z3496⟩,⟨Z816,(R (R Z1653 u92 92) u95 95),(R u57 Z2499 57),Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3939,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1103 82),Z1971,Z2872⟩,⟨⟨Z377,Z4118,Z377,Z377⟩,Z1264,(R u98 Z2158 98),Z3223⟩,⟨Z613,(R (R Z1496 u95 95) u125 125),(R u45 Z2331 45),Z3575⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1765,Z2652,Z3806⟩⟩,⟨⟨⟨Z194,(R (R Z3966 u15 15) u79 79),Z194,Z194⟩,(R (R Z1154 u31 31) u55 55),Z2025,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z440 65),Z4161,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1322 82),(R Z2218 u111 111),(R u63 Z3272 63)⟩,⟨(R (R Z670 u79 79) u109 109),Z1520,Z2371,Z3617⟩,⟨Z961,(R u34 Z1801 34),(R Z2696 u114 114),Z3849⟩⟩,⟨⟨⟨Z244,Z4038,Z244,Z244⟩,Z1197,Z2054,(R Z2991 u50 50)⟩,⟨(R Z507 u66 66),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2240,Z3341⟩,⟨Z723,Z1545,Z2450,Z3686⟩,⟨(R Z1021 u92 92),Z1852,Z2757,Z3881⟩⟩⟩,⟨⟨⟨⟨Z88,Z3917,Z88,Z88⟩,(R Z1071 u81 81),(R u98 Z1936 98),(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z330,Z4074,Z330,Z330⟩,Z1232,(R (R (R Z2116 u97 97) u109 109) u121 121),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R Z564 u79 79),Z1452,Z2269,Z3524⟩,⟨Z820,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2594,Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3946,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1114 82),(R Z1984 u55 55),Z2877⟩,⟨⟨Z402,Z4123,Z402,Z402⟩,(R (R Z1285 u81 81) u121 121),Z2166,(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z617 u92 92),Z1500,(R u45 Z2339 45),Z3586⟩,⟨Z926,(R Z1770 u33 33),Z2656,Z3823⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z3975 u15 15) u79 79),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u119 Z1162 119),Z2031,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨(R u65 Z449 65),(R Z1337 u92 92),(R (R Z2222 u111 111) u123 123),Z3318⟩,⟨Z695,Z1529,(R Z2378 u109 109),Z3632⟩,⟨Z970,(R u34 Z1813 34),Z2706,Z3860⟩⟩,⟨⟨⟨Z275,Z4046,Z275,Z275⟩,Z1210,Z2058,(R (R Z3013 u114 114) u121 121)⟩,⟨Z516,Z1398,Z2247,Z3403⟩,⟨Z790,Z1552,Z2458,Z3719⟩,⟨Z1032,(R u45 Z1867 45),Z2768,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3925,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1076,(R u98 Z1943 98),(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z342,Z4103,Z342,Z342⟩,(R u57 Z1242 57),(R u34 Z2132 34),Z3196⟩,⟨Z584,(R (R Z1471 u31 31) u61 61),(R u45 Z2283 45),Z3540⟩,⟨(R Z824 u79 79),(R u98 Z1739 98),(R (R Z2616 u55 55) u59 59),Z3786⟩⟩,⟨⟨⟨Z172,Z3955,Z172,Z172⟩,Z1126,Z2011,(R Z2883 u55 55)⟩,⟨⟨Z406,Z4139,Z406,Z406⟩,(R u18 Z1290 18),Z2185,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u45 Z628 45),Z1504,Z2344,Z3594⟩,⟨Z937,Z1789,(R Z2673 u50 50),Z3829⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z3980 u15 15) u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1184,Z2043,Z2965⟩,⟨Z460,(R (R Z1363 u31 31) u59 59),Z2228,Z3325⟩,⟨Z714,Z1534,(R u63 Z2388 63),Z3641⟩,⟨(R u18 Z983 18),(R u98 Z1829 98),(R (R Z2722 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨Z287,Z4053,Z287,Z287⟩,Z1216,Z2064,Z3086⟩,⟨Z532,Z1402,Z2254,Z3469⟩,⟨Z794,Z1620,Z2474,Z3726⟩,⟨Z1043,Z1888,Z2787,(R (R Z3897 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3934,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1087 18),(R u98 Z1950 98),(R u119 Z2855 119)⟩,⟨⟨(R Z352 u79 79),Z4110,(R Z352 u79 79),(R Z352 u79 79)⟩,(R u57 Z1251 57),(R u98 Z2151 98),(R Z3201 u61 61)⟩,⟨Z600,Z1481,(R (R u45 Z2300 45) u61 61),Z3561⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1752,Z2630,Z3794⟩⟩,⟨⟨⟨Z185,Z3960,Z185,Z185⟩,Z1135,Z2017,(R u119 Z2891 119)⟩,⟨⟨(R u1 Z426 1),Z4156,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1302 18),(R Z2196 u59 59),(R u63 Z3268 63)⟩,⟨Z652,Z1510,Z2367,Z3613⟩,⟨Z949,(R Z1795 u97 97),Z2690,Z3833⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4030,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1188,Z2047,(R u57 Z2972 57)⟩,⟨Z486,Z1381,Z2233,Z3333⟩,⟨Z719,Z1539,(R u63 Z2399 63),Z3680⟩,⟨(R u82 Z1000 82),(R u98 Z1839 98),(R Z2751 u125 125),Z3876⟩⟩,⟨⟨⟨Z300,Z4060,Z300,Z300⟩,Z1223,(R u57 Z2074 57),(R Z3093 u59 59)⟩,⟨Z542,Z1407,Z2258,Z3489⟩,⟨(R Z798 u15 15),(R Z1629 u31 31),(R (R Z2484 u111 111) u128 128),Z3739⟩,⟨Z1051,Z1905,Z2799,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3913,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1064,(R u34 Z1917 34),(R Z2805 u114 114)⟩,⟨⟨Z319,Z4068,Z319,Z319⟩,Z1228,(R (R (R Z2111 u97 97) u109 109) u121 121),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z558,Z1414,Z2266,Z3498⟩,⟨Z817,(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3940 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1107 82),(R Z1979 u55 55),Z2873⟩,⟨⟨Z378,Z4119,Z378,Z378⟩,Z1267,(R u98 Z2160 98),(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z614 u92 92),(R (R Z1497 u95 95) u125 125),(R u45 Z2332 45),Z3577⟩,⟨Z917,Z1766,Z2653,Z3810⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z3969 u15 15) u79 79),(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1155 u31 31) u55 55),Z2027,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z443 65),Z4163,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1323 82),(R (R Z2219 u111 111) u123 123),(R u63 Z3273 63)⟩,⟨Z671,Z1525,Z2374,Z3618⟩,⟨Z963,(R u34 Z1802 34),(R Z2697 u114 114),Z3854⟩⟩,⟨⟨⟨Z249,Z4041,Z249,Z249⟩,Z1200,Z2055,Z3003⟩,⟨(R Z509 u66 66),(R (R Z1393 u95 95) u123 123),Z2241,Z3349⟩,⟨Z777,Z1546,Z2453,Z3688⟩,⟨Z1023,(R u45 Z1854 45),Z2761,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3918,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1072 u81 81),(R u98 Z1937 98),(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z332,Z4075,Z332,Z332⟩,Z1233,Z2117,Z3177⟩,⟨Z565,Z1464,Z2270,Z3536⟩,⟨Z821,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2597,Z3773⟩⟩,⟨⟨⟨Z139,Z3949,Z139,Z139⟩,(R u82 Z1115 82),(R u119 Z1990 119),Z2878⟩,⟨⟨Z403,Z4135,Z403,Z403⟩,(R (R Z1286 u81 81) u121 121),Z2170,(R Z3228 u125 125)⟩,⟨Z618,Z1501,Z2341,Z3589⟩,⟨Z934,Z1777,Z2664,Z3826⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z3976 u15 15) u79 79),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u119 Z1171 119),Z2039,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨(R u65 Z450 65),Z1341,Z2223,Z3319⟩,⟨Z701,Z1530,(R Z2379 u109 109),Z3633⟩,⟨(R u18 Z971 18),(R u98 Z1826 98),Z2710,Z3861⟩⟩,⟨⟨⟨Z277,Z4048,Z277,Z277⟩,Z1211,Z2060,(R (R Z3015 u114 114) u121 121)⟩,⟨Z521,Z1399,Z2250,Z3417⟩,⟨Z791,Z1606,Z2459,Z3721⟩,⟨Z1037,Z1868,(R Z2778 u50 50),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3928,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1077 18),(R u98 Z1944 98),(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨(R Z347 u79 79),Z4105,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u57 Z1245 57),(R u34 Z2134 34),(R Z3198 u61 61)⟩,⟨Z593,(R (R Z1473 u31 31) u61 61),(R u45 Z2285 45),Z3542⟩,⟨(R Z825 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2619 u55 55) u59 59),Z3787⟩⟩,⟨⟨⟨Z175,Z3956,Z175,Z175⟩,Z1129,Z2013,(R Z2884 u55 55)⟩,⟨⟨(R u1 Z415 1),Z4140,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1293 18),(R Z2191 u59 59),(R u63 Z3265 63)⟩,⟨(R u45 Z637 45),Z1506,Z2345,Z3595⟩,⟨(R Z940 u17 17),Z1790,Z2678,Z3830⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4019,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1185,Z2044,(R u57 Z2966 57)⟩,⟨Z471,(R (R Z1364 u31 31) u59 59),Z2229,Z3327⟩,⟨Z715,Z1535,(R u63 Z2390 63),Z3642⟩,⟨(R u18 Z985 18),(R u98 Z1836 98),(R (R Z2724 u55 55) u61 61),Z3873⟩⟩,⟨⟨⟨Z288,Z4054,Z288,Z288⟩,Z1217,(R u45 Z2065 45),Z3087⟩,⟨(R Z533 u15 15),Z1403,Z2255,Z3471⟩,⟨Z795,Z1623,Z2476,Z3733⟩,⟨(R Z1044 u17 17),(R (R Z1900 u97 97) u109 109),Z2788,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3935,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1088 18),Z1955,Z2859⟩,⟨⟨Z353,Z4112,Z353,Z353⟩,(R u57 Z1254 57),(R u98 Z2152 98),Z3220⟩,⟨Z604,Z1490,(R (R u45 Z2302 45) u61 61),Z3564⟩,⟨(R u82 Z906 82),Z1754,(R u119 Z2639 119),Z3800⟩⟩,⟨⟨⟨Z186,(R (R Z3963 u15 15) u79 79),Z186,Z186⟩,Z1141,Z2019,(R u119 Z2892 119)⟩,⟨⟨Z429,Z4157,Z429,Z429⟩,(R u18 Z1303 18),Z2200,(R u63 Z3269 63)⟩,⟨(R (R Z666 u79 79) u109 109),Z1513,Z2368,Z3614⟩,⟨Z951,(R Z1796 u97 97),Z2691,Z3835⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4032,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1190,Z2051,(R u57 Z2975 57)⟩,⟨Z489,(R (R Z1388 u92 92) u95 95),Z2235,Z3335⟩,⟨Z720,Z1540,Z2435,Z3682⟩,⟨(R u82 Z1008 82),(R u98 Z1840 98),Z2753,Z3877⟩⟩,⟨⟨⟨Z303,Z4061,Z303,Z303⟩,Z1224,(R u57 (R u45 Z2076 45) 57),(R Z3094 u59 59)⟩,⟨Z546,Z1410,Z2259,Z3491⟩,⟨(R Z799 u15 15),(R Z1630 u31 31),(R (R Z2485 u111 111) u128 128),Z3741⟩,⟨Z1052,(R u34 Z1906 34),(R Z2800 u114 114),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3914,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1069,(R u34 Z1922 34),(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨(R Z322 u15 15),Z4070,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1230,(R (R Z2112 u97 97) u109 109),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R Z559 u79 79),Z1420,Z2267,Z3517⟩,⟨Z818,(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3944,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1109 82),(R Z1982 u55 55),Z2875⟩,⟨⟨Z400,Z4120,Z400,Z400⟩,Z1273,(R u98 Z2161 98),(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z615 u92 92),(R Z1498 u125 125),(R u45 Z2333 45),Z3578⟩,⟨Z922,(R Z1768 u33 33),Z2654,Z3813⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z3970 u15 15) u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1156,Z2028,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z446 65),Z4164,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1331 82),(R Z2220 u123 123),(R u63 Z3274 63)⟩,⟨Z674,Z1527,Z2375,Z3619⟩,⟨(R Z964 u81 81),(R u34 Z1810 34),(R Z2699 u114 114),Z3858⟩⟩,⟨⟨⟨Z261,Z4044,Z261,Z261⟩,Z1201,Z2056,Z3004⟩,⟨(R Z510 u66 66),Z1395,Z2242,Z3384⟩,⟨Z788,Z1548,Z2456,Z3716⟩,⟨Z1025,Z1855,Z2762,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z3919 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1074 u81 81),(R u98 Z1938 98),(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨Z333,Z4077,Z333,Z333⟩,Z1235,(R u34 Z2125 34),Z3194⟩,⟨Z572,(R (R Z1469 u31 31) u61 61),Z2271,Z3538⟩,⟨Z822,(R u98 Z1735 98),Z2604,Z3774⟩⟩,⟨⟨⟨Z146,Z3950,Z146,Z146⟩,(R u82 Z1120 82),(R u119 Z1994 119),(R Z2880 u55 55)⟩,⟨⟨Z404,Z4136,Z404,Z404⟩,(R (R Z1287 u81 81) u121 121),Z2174,(R Z3229 u128 128)⟩,⟨Z624,Z1502,Z2342,Z3591⟩,⟨Z935,Z1779,Z2665,Z3827⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z3977 u15 15) u79 79),(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1176 u95 95),Z2041,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨(R u65 Z452 65),Z1343,Z2224,Z3321⟩,⟨Z703,Z1532,(R Z2380 u109 109),Z3635⟩,⟨(R u18 Z972 18),(R u98 Z1827 98),Z2719,Z3862⟩⟩,⟨⟨⟨Z281,Z4049,Z281,Z281⟩,Z1213,Z2061,(R (R Z3016 u114 114) u121 121)⟩,⟨Z522,Z1400,Z2252,Z3427⟩,⟨Z792,Z1617,Z2460,Z3722⟩,⟨Z1038,(R Z1875 u33 33),(R Z2779 u50 50),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3929,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1081 18),(R u98 Z1948 98),(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨(R Z350 u79 79),Z4108,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1247,(R u98 Z2145 98),(R Z3199 u61 61)⟩,⟨Z595,Z1478,(R (R u45 Z2297 45) u61 61),Z3543⟩,⟨(R Z826 u79 79),Z1746,(R (R Z2620 u55 55) u59 59),Z3789⟩⟩,⟨⟨⟨Z176,Z3957,Z176,Z176⟩,Z1130,Z2014,(R u119 Z2888 119)⟩,⟨⟨(R u1 Z420 1),Z4153,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1297 18),(R Z2193 u59 59),(R u63 Z3266 63)⟩,⟨(R u45 Z638 45),Z1508,Z2348,Z3596⟩,⟨(R Z941 u17 17),Z1792,Z2681,Z3831⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4022,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1186,Z2045,(R u57 Z2968 57)⟩,⟨Z472,(R (R Z1366 u31 31) u59 59),Z2230,Z3328⟩,⟨Z716,Z1536,(R u63 (R u45 Z2394 45) 63),Z3644⟩,⟨(R u82 Z997 82),(R u98 Z1837 98),(R (R Z2726 u55 55) u61 61),Z3874⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4056,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1218,(R u57 Z2067 57),Z3091⟩,⟨(R Z534 u15 15),Z1404,Z2256,Z3475⟩,⟨Z796,(R Z1627 u31 31),Z2479,Z3735⟩,⟨(R Z1046 u17 17),(R (R Z1903 u97 97) u109 109),Z2793,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3936,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1089 18),Z1958,Z2870⟩,⟨⟨Z362,Z4113,Z362,Z362⟩,(R Z1256 u17 17),(R u98 Z2154 98),Z3221⟩,⟨Z606,(R Z1494 u95 95),Z2329,Z3572⟩,⟨(R u82 Z907 82),Z1763,(R Z2644 u123 123),Z3803⟩⟩,⟨⟨⟨Z187,(R (R Z3964 u15 15) u79 79),Z187,Z187⟩,(R (R Z1151 u31 31) u55 55),Z2020,(R u119 Z2895 119)⟩,⟨⟨(R u65 Z434 65),Z4158,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1311,Z2205,(R u63 Z3270 63)⟩,⟨(R (R Z667 u79 79) u109 109),Z1515,Z2369,Z3615⟩,⟨Z952,Z1799,Z2692,Z3837⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4034,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1191,Z2052,Z2977⟩,⟨Z497,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2236,Z3337⟩,⟨Z721,Z1541,Z2446,Z3683⟩,⟨(R u82 Z1009 82),(R u98 Z1841 98),Z2755,Z3879⟩⟩,⟨⟨⟨Z306,Z4063,Z306,Z306⟩,Z1225,(R u45 Z2077 45),(R Z3096 u59 59)⟩,⟨Z547,Z1411,Z2261,Z3493⟩,⟨Z814,(R Z1631 u31 31),(R (R Z2486 u111 111) u128 128),Z3756⟩,⟨Z1057,(R u34 Z1910 34),(R Z2801 u114 114),Z3907⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
