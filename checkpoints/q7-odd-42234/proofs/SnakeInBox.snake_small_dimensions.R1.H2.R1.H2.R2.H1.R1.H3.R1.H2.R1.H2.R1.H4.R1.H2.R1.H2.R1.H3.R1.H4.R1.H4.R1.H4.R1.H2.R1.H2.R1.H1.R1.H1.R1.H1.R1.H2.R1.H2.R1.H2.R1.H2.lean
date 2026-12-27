import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2291382 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17114685615) (lf 155653) (lf 155653)) (node (lf 6644080675) (lf 1884295) (lf 6644080675) (lf 6644080675)) (lf 34638576148511) (lf 729113)) (node (node (lf 253959) (lf 141304224653501) (lf 253959) (lf 253959)) (node (lf 101716705222823) (lf 116560447045686) (lf 101716705222823) (lf 101716705222823)) (lf 14161633475) (lf 8523620447)) (node (node (lf 1677910035) (lf 3277077) (lf 1677910035) (lf 1677910035)) (lf 4228243499) (lf 8560262138234951729288) (lf 59930430971941)) (node (node (lf 981886983818403986) (lf 3342701) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015642841239) (lf 101553901350691461298487312) (lf 59380809351242))) (node (node (node (lf 873787397950718084) (lf 17248952557) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528088969251) (lf 12483436602) (lf 55528088969251) (lf 55528088969251)) (lf 17114325167) (lf 123159866671256)) (node (node (lf 1187857) (lf 141304358953151) (lf 1187857) (lf 1187857)) (node (lf 8560081976655523119240) (lf 131953878499386) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 112713432342723) (lf 140202833862815)) (node (node (lf 819742003801809030) (lf 3227941) (lf 819742003801809030) (lf 819742003801809030)) (lf 11215841098488869093392) (lf 129207314768067) (lf 134705543946405)) (node (node (lf 10805813397) (lf 11275378728) (lf 10805813397) (lf 10805813397)) (lf 3825541145) (lf 5704933443) (lf 59930565189709))) (node (node (node (lf 1237127) (lf 811091) (lf 1237127) (lf 1237127)) (node (lf 30239321546787) (lf 16107315312) (lf 30239321546787) (lf 30239321546787)) (lf 12819243169) (lf 120410684874907)) (node (node (lf 5570224147) (lf 17249050865) (lf 5570224147) (lf 5570224147)) (node (lf 129205167055019) (lf 128657088397396) (lf 129205167055019) (lf 129205167055019)) (lf 4899528771) (lf 123710025179297)) (node (node (lf 119307280507017) (lf 3195197) (lf 119307280507017) (lf 119307280507017)) (lf 417811) (lf 13758980293) (lf 15503777959)) (node (node (lf 10805829787) (lf 1884293) (lf 10805829787) (lf 10805829787)) (lf 279256166205636634) (lf 46734814781461) (lf 132507057873101))) (node (node (node (lf 368669) (lf 16980549845) (lf 368669) (lf 368669)) (node (lf 8486322024707362447494) (lf 138548666662936) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1597507) (lf 68725987057749)) (node (node (lf 5704425491) (lf 3227913) (lf 5704425491) (lf 5704425491)) (node (lf 7315365933) (lf 139653010145376) (lf 7315365933) (lf 7315365933)) (lf 3837319128084159971396) (lf 7181459491)) (node (node (lf 50031738707987) (lf 3342663) (lf 50031738707987) (lf 50031738707987)) (lf 4094107685) (lf 13893198023) (lf 132506789404873)) (node (node (lf 10625756950164884619280) (lf 11275395112) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 8389107771) (lf 6376022039) (lf 8855504637150434525356)))) (node (node (node (node (lf 548883) (lf 1144046262452797614) (lf 548883) (lf 548883)) (node (lf 3615787041520735256611) (lf 16107233392) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 69823216672815) (lf 5973385289)) (node (node (lf 647215) (lf 140754468896956) (lf 647215) (lf 647215)) (node (lf 128105521160359) (lf 15436529718) (lf 128105521160359) (lf 128105521160359)) (lf 46734143692867) (lf 6376087631)) (node (node (lf 30238650327059) (lf 3277079) (lf 30238650327059) (lf 30238650327059)) (lf 11879702695) (lf 58829979623499) (lf 486445941139456036)) (node (node (lf 4093878299) (lf 3219847) (lf 4093878299) (lf 4093878299)) (lf 7010591510958326464662) (lf 132506252353743) (lf 15906726091))) (node (node (node (lf 303109) (lf 16175145169) (lf 303109) (lf 303109)) (node (lf 6778331173) (lf 14228267092) (lf 6778331173) (lf 6778331173)) (lf 140200551866551) (lf 52233044189259)) (node (node (lf 663569) (lf 17114783967) (lf 663569) (lf 663569)) (node (lf 1400875) (lf 119860189937736) (lf 1400875) (lf 1400875)) (lf 125907840311491) (lf 1008928926708908190)) (node (node (lf 13745439023113) (lf 3309863) (lf 13745439023113) (lf 13745439023113)) (lf 11879702697) (lf 1679437) (lf 9003056068993060733092)) (node (node (lf 1302559) (lf 12483338298) (lf 1302559) (lf 1302559)) (lf 12416639145) (lf 679955) (lf 68727060930661))) (node (node (node (lf 40134926082057) (lf 2023669) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 17046839422) (lf 96218610196643) (lf 96218610196643)) (lf 17248526521) (lf 120410617757850)) (node (node (lf 10403094675) (lf 3162371) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064430763) (lf 123159932829786) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127007083520195) (lf 141302345441441)) (node (node (lf 119307280490633) (lf 3211583) (lf 119307280490633) (lf 119307280490633)) (lf 3959840803) (lf 15906480325) (lf 62129454227529)) (node (node (lf 10671579287) (lf 16107217008) (lf 10671579287) (lf 10671579287)) (lf 103916399648923) (lf 414379549934632980) (lf 130307900350637))) (node (node (node (lf 1417361) (lf 17114783927) (lf 1417361) (lf 1417361)) (node (lf 26940786647049) (lf 109962437656616) (lf 26940786647049) (lf 26940786647049)) (lf 6644342851) (lf 68725718556749)) (node (node (lf 5704491029) (lf 3244301) (lf 5704491029) (lf 5704491029)) (node (lf 15906218155) (lf 138553766936676) (lf 15906218155) (lf 15906218155)) (lf 114912455614661) (lf 15369789603)) (node (node (lf 87421711769747) (lf 3293515) (lf 87421711769747) (lf 87421711769747)) (lf 32989107339284) (lf 1695943) (lf 132506789388457)) (node (node (lf 10805829785) (lf 12483354682) (lf 10805829785) (lf 10805829785)) (lf 8389107741) (lf 51682952658966) (lf 17114734827)))) (node (node (node (node (lf 1335429) (lf 1144042963649282222) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 17046757502) (lf 11476983971) (lf 11476983971)) (lf 11732696719070832476190) (lf 53332287234073)) (node (node (lf 1695889) (lf 2089087) (lf 1695889) (lf 1695889)) (node (lf 128104984289445) (lf 139650191573046) (lf 128104984289445) (lf 128104984289445)) (lf 55531042021443) (lf 69825364451359)) (node (node (lf 84022336846697872777953286) (lf 3244315) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12819226795) (lf 12175328513094859710530) (lf 128108474425541)) (node (node (lf 6241394717) (lf 1106053) (lf 6241394717) (lf 6241394717)) (lf 9076653869361651826838) (lf 132506252353737) (lf 129207851638955))) (node (node (node (lf 1351813) (lf 141303419347177) (lf 1351813) (lf 1351813)) (node (lf 125905424130211) (lf 15033573472) (lf 125905424130211) (lf 125905424130211)) (lf 140200551833759) (lf 52232909905995)) (node (node (lf 1712273) (lf 1153061708849987774) (lf 1712273) (lf 1712273)) (node (lf 10994736874783114616866) (lf 128656283091016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377215173) (lf 1843297)) (node (node (lf 3246879172297385738248) (lf 3260715) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 132503030833321) (lf 5436448837) (lf 128108608643271)) (node (node (lf 6375612447) (lf 14228168788) (lf 6375612447) (lf 6375612447)) (lf 101717040758936) (lf 14295916739) (lf 68727060930605))) (node (node (node (lf 110512261243017) (lf 2023651) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338443943) (lf 109961363914776) (lf 127005338443943) (lf 127005338443943)) (lf 17248493729) (lf 68725987057755)) (node (node (lf 14161207443) (lf 3227907) (lf 14161207443) (lf 14161207443)) (node (lf 3020251173) (lf 131956025983066) (lf 3020251173) (lf 3020251173)) (lf 1035941177416278150) (lf 1153045214564843680)) (node (node (lf 7969714099905612644488) (lf 3195205) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12282388627) (lf 6376005711) (lf 57731139051561)) (node (node (lf 14966579351) (lf 17046741118) (lf 14966579351) (lf 14966579351)) (lf 855787295844221098) (lf 134704738771141) (lf 132507057823949))) (node (node (node (lf 1679493) (lf 68726792364093) (lf 1679493) (lf 1679493)) (node (lf 3837138962656239321096) (lf 125355600674856) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 6644392003) (lf 105181121531399715726917660)) (node (node (lf 117108525670547) (lf 3162383) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992677) (lf 16913318012) (lf 12684992677) (lf 12684992677)) (lf 128107132035269) (lf 15772442819)) (node (node (lf 120407060603027) (lf 3342673) (lf 120407060603027) (lf 120407060603027)) (lf 1499191) (lf 62127843434569) (lf 1080992019110461608)) (node (node (lf 123705863938201) (lf 14228185172) (lf 123705863938201) (lf 123705863938201)) (lf 16980091067) (lf 5973385289) (lf 16175128783)))) (node (node (node (node (lf 1597575) (lf 62129655382064) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 11275477032) (lf 15235113123) (lf 15235113123)) (lf 17114325179) (lf 123709622493337)) (node (node (lf 1433759) (lf 8523595838) (lf 1433759) (lf 1433759)) (node (lf 128105521225897) (lf 123157785346106) (lf 128105521225897) (lf 128105521225897)) (lf 55531042086981) (lf 123710025195727)) (node (node (lf 100615985488019) (lf 3244321) (lf 100615985488019) (lf 100615985488019)) (lf 1564847) (lf 129207314784459) (lf 134705812644005)) (node (node (lf 3394471143134332141588) (lf 1187973) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 3825655833) (lf 8855446076609906933904) (lf 68727060930667))) (node (node (node (lf 188423) (lf 132507057660081) (lf 188423) (lf 188423)) (node (lf 1026913085091496068) (lf 1884305) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 12819341473) (lf 423388398255423514)) (node (node (lf 3422724115) (lf 141304358904033) (lf 3422724115) (lf 3422724115)) (node (lf 129204227498147) (lf 119860995244116) (lf 129204227498147) (lf 129204227498147)) (lf 8412670170696942895236) (lf 436900847076180000)) (node (node (lf 101715094462613) (lf 3211569) (lf 101715094462613) (lf 101715094462613)) (lf 1466419) (lf 7315497029) (lf 135805324288167)) (node (node (lf 4228112407) (lf 15033475168) (lf 4228112407) (lf 4228112407)) (lf 33539064487963) (lf 981901281160872082) (lf 110016824881924623630434348))) (node (node (node (lf 237585) (lf 1859763) (lf 237585) (lf 237585)) (node (lf 127005875298467) (lf 125354526933016) (lf 127005875298467) (lf 127005875298467)) (lf 1153025970829459616) (lf 51133398294557)) (node (node (lf 1220629) (lf 3326211) (lf 1220629) (lf 1220629)) (node (lf 4094042157) (lf 15436873824) (lf 4094042157) (lf 4094042157)) (lf 40136939708425) (lf 7181475939)) (node (node (lf 7969822190145161560200) (lf 3342661) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825623061) (lf 14027448523) (lf 7047028777)) (node (node (lf 53328528793625) (lf 1187975) (lf 53328528793625) (lf 53328528793625)) (lf 855786745484361882) (lf 1098997070630109332) (lf 139104127590605))) (node (node (node (lf 918828892453732484) (lf 68726725247036) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824421) (lf 138549740404776) (lf 97318121824421) (lf 97318121824421)) (lf 14161584323) (lf 53332690034767)) (node (node (lf 954848893111279748) (lf 3293455) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1433647) (lf 139653681234026) (lf 1433647) (lf 1433647)) (lf 128107668971721) (lf 57731139264549)) (node (node (lf 120409073901723) (lf 3342685) (lf 120409073901723) (lf 120409073901723)) (lf 279253966913945622) (lf 62128917192781) (lf 1925227)) (node (node (lf 1335331) (lf 15033491552) (lf 1335331) (lf 1335331)) (lf 16980091037) (lf 794713) (lf 17114685671))))) (node (node (node (node (node (lf 155655) (lf 17114652879) (lf 155655) (lf 155655)) (node (lf 2886000675) (lf 15704342535) (lf 2886000675) (lf 2886000675)) (lf 69823216705591) (lf 53332287332425)) (node (node (lf 647175) (lf 139104664527037) (lf 647175) (lf 647175)) (node (lf 97318121824393) (lf 119858981978166) (lf 97318121824393) (lf 97318121824393)) (lf 15235375299) (lf 6510338079)) (node (node (lf 30238650343447) (lf 3162391) (lf 30238650343447) (lf 30238650343447)) (lf 4228243495) (lf 8560262142083443769480) (lf 57731139018789)) (node (node (lf 1286173) (lf 3285391) (lf 1286173) (lf 1286173)) (lf 100617327796375) (lf 114912858317001) (lf 59380809351210))) (node (node (node (lf 1089541) (lf 16175177937) (lf 1089541) (lf 1089541)) (node (lf 6778298403) (lf 13422362641) (lf 6778298403) (lf 6778298403)) (lf 17114325151) (lf 119311240331416)) (node (node (lf 139273) (lf 17249067231) (lf 139273) (lf 139273)) (node (lf 8560118005452542083208) (lf 138550948364346) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111478853827) (lf 140202699612367)) (node (node (lf 819742003734659206) (lf 3309861) (lf 819742003734659206) (lf 819742003734659206)) (lf 11216124826914795126800) (lf 981897982156300482) (lf 9003074085041039229124)) (node (node (lf 12684894365) (lf 12214255621) (lf 12684894365) (lf 12684894365)) (lf 466985) (lf 5704933395) (lf 59930565189677))) (node (node (node (lf 1368199) (lf 811059) (lf 1368199) (lf 1368199)) (node (lf 30239724216359) (lf 16912449553) (lf 30239724216359) (lf 30239724216359)) (lf 17248542881) (lf 122060489244874)) (node (node (lf 5570256915) (lf 17249050849) (lf 5570256915) (lf 5570256915)) (node (lf 129205167022243) (lf 131955623329876) (lf 129205167022243) (lf 129205167022243)) (lf 5302198343) (lf 141302345490641)) (node (node (lf 119309428007063) (lf 3277117) (lf 119309428007063) (lf 119309428007063)) (lf 3959873587) (lf 15906480331) (lf 9076843046387410583718)) (node (node (lf 10805829783) (lf 15704342533) (lf 10805829783) (lf 10805829783)) (lf 270248416591036442) (lf 51133264076821) (lf 132507057873069))) (node (node (node (lf 630829) (lf 16443547861) (lf 630829) (lf 630829)) (node (lf 8486322024707295297670) (lf 139648178307096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4765294659) (lf 53332555767837)) (node (node (lf 1946361877) (lf 3293449) (lf 1946361877) (lf 1946361877)) (node (lf 11879686315) (lf 15436906596) (lf 11879686315) (lf 11879686315)) (lf 3837319124235667931144) (lf 15504023779)) (node (node (lf 10404224882845128286226) (lf 3162443) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825508373) (lf 14966972619) (lf 132506789404841)) (node (node (lf 88521357631641) (lf 12214255623) (lf 88521357631641) (lf 88521357631641)) (lf 68723570860077) (lf 51682952757318) (lf 9298240007368015970476)))) (node (node (node (node (lf 548899) (lf 1080992568866095278) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 16912449543) (lf 11208532131) (lf 11208532131)) (lf 69823216672799) (lf 48933972287513)) (node (node (lf 9961593105864873607174) (lf 140754468831420) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447402121) (lf 128655075131446) (lf 128104447402121) (lf 128104447402121)) (lf 55530236715075) (lf 8523604059)) (node (node (lf 2080563219) (lf 3326231) (lf 2080563219) (lf 2080563219)) (lf 12819243183) (lf 58829979639883) (lf 468429893160960036)) (node (node (lf 6241361947) (lf 57349) (lf 6241361947) (lf 6241361947)) (lf 9076653869361651925158) (lf 123709085556937) (lf 15906726059))) (node (node (node (lf 565253) (lf 16175145137) (lf 565253) (lf 565253)) (node (lf 6778363941) (lf 14630469649) (lf 6778363941) (lf 6778363941)) (lf 140200551866543) (lf 52233044189211)) (node (node (lf 1187977) (lf 17114783935) (lf 1187977) (lf 1187977)) (node (lf 58827831877675) (lf 123158724870216) (lf 58827831877675) (lf 58827831877675)) (lf 125908377182403) (lf 1144037465621479582)) (node (node (lf 18143619768329) (lf 3162411) (lf 18143619768329) (lf 18143619768329)) (lf 132503030849705) (lf 5167996997) (lf 9003074083391570215076)) (node (node (lf 2214846491) (lf 13422362629) (lf 2214846491) (lf 2214846491)) (lf 12416639129) (lf 6107586627) (lf 62129722662989))) (node (node (node (lf 79790579942186610048679940) (lf 2007267) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100616656707747) (lf 92369177608216) (lf 100616656707747) (lf 100616656707747)) (lf 12685025441) (lf 999919527894007962)) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 1053944578930204834) (lf 125358956118106) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127007486189767) (lf 1153045214564909264)) (node (node (lf 119309428007061) (lf 3277119) (lf 119309428007061) (lf 119309428007061)) (lf 3959840787) (lf 1062963875027697860) (lf 62129454227497)) (node (node (lf 12819095707) (lf 16912449541) (lf 12819095707) (lf 12819095707)) (lf 103916399583387) (lf 396363501956268052) (lf 139104127639757))) (node (node (node (lf 1679505) (lf 16577781943) (lf 1679505) (lf 1679505)) (node (lf 57727649128485) (lf 116559507521576) (lf 57727649128485) (lf 57727649128485)) (lf 5033746499) (lf 68725718556701)) (node (node (lf 83418980732527781374738436) (lf 3260685) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686309) (lf 139653278580836) (lf 11879686309) (lf 11879686309)) (lf 128107132035271) (lf 15772475619)) (node (node (lf 102815008792731) (lf 3342667) (lf 102815008792731) (lf 102815008792731)) (lf 30789681315860) (lf 1827023) (lf 128108474212521)) (node (node (lf 123705863954585) (lf 13422362631) (lf 123705863954585) (lf 123705863954585)) (lf 11658900734477227884572) (lf 51682550005782) (lf 16175161551)))) (node (node (node (node (lf 1597573) (lf 1974385) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 10200743953) (lf 12013854883) (lf 12013854883)) (lf 12819325111) (lf 6510288921)) (node (node (lf 1302663) (lf 1040478) (lf 1302663) (lf 1302663)) (node (lf 101716168319113) (lf 109963645616186) (lf 101716168319113) (lf 101716168319113)) (lf 46734412161093) (lf 8523604047)) (node (node (lf 87421443301523) (lf 3277083) (lf 87421443301523) (lf 87421443301523)) (lf 1433771) (lf 120410416455883) (lf 130307497681093)) (node (node (lf 4093878293) (lf 139269) (lf 4093878293) (lf 4093878293)) (lf 9076653868811560468630) (lf 8265082710607389065360) (lf 1062978719843958954))) (node (node (node (lf 1613957) (lf 132507057856721) (lf 1613957) (lf 1613957)) (node (lf 125905692565667) (lf 15301640209) (lf 125905692565667) (lf 125905692565667)) (lf 9371806279240076607646) (lf 423388948615282762)) (node (node (lf 1204243) (lf 141304359002353) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 131954818023496) (lf 102816082665643) (lf 102816082665643)) (lf 125908377247941) (lf 53332690051153)) (node (node (lf 3246879176145877778440) (lf 3309867) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 16174686381) (lf 6241787981) (lf 16577798375)) (node (node (lf 2080595991) (lf 14630469637) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 14295916691) (lf 68726792429645))) (node (node (node (lf 6198790635083801870468) (lf 2023635) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875314855) (lf 116558433779736) (lf 127005875314855) (lf 127005875314855)) (lf 17248428193) (lf 53332555816989)) (node (node (lf 12013756563) (lf 3260675) (lf 12013756563) (lf 12013756563)) (node (lf 4094009387) (lf 138553095848026) (lf 4094009387) (lf 4094009387)) (lf 1035941177349128326) (lf 9445746397715736690848)) (node (node (lf 7969822190145161576596) (lf 3227973) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12550824099) (lf 5302214727) (lf 7584161865)) (node (node (lf 14966841503) (lf 139271) (lf 14966841503) (lf 14966841503)) (lf 855787295844221082) (lf 134704470204565) (lf 132507057823917))) (node (node (node (lf 1417373) (lf 8389492828) (lf 1417373) (lf 1417373)) (node (lf 3837174991453258285064) (lf 15436415016) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 3615931174303144902723) (lf 105181121517887267174711324)) (node (node (lf 117108525703317) (lf 3211535) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906218149) (lf 17047535742) (lf 15906218149) (lf 15906218149)) (lf 128107668906181) (lf 15772442787)) (node (node (lf 120409073885339) (lf 3178845) (lf 120409073885339) (lf 120409073885339)) (lf 34638307680279) (lf 62128917192783) (lf 1049465172316979368)) (node (node (lf 15100813469) (lf 14630469639) (lf 15100813469) (lf 15100813469)) (lf 139100906021037) (lf 729173) (lf 16175128751)))) (node (node (node (node (lf 1335443) (lf 62129386946608) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 12214255633) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12819292335) (lf 119311307448473)) (node (node (lf 1695903) (lf 8523595838) (lf 1695903) (lf 1695903)) (node (lf 128104984289417) (lf 125356808634426) (lf 128104984289417) (lf 128104984289417)) (lf 97926090784102505085681668) (lf 140202833862875)) (node (node (lf 6715326495144419672198) (lf 3277089) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1450033) (lf 120410416439491) (lf 128108474179749)) (node (node (lf 10805813403) (lf 10200743941) (lf 10805813403) (lf 10805813403)) (lf 466999) (lf 1728595) (lf 62129722712141))) (node (node (node (lf 319495) (lf 141303419314353) (lf 319495) (lf 319495)) (node (lf 1026915284114751620) (lf 15704342545) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 17248542909) (lf 122610245066955)) (node (node (lf 5570207763) (lf 17249067249) (lf 5570207763) (lf 5570207763)) (node (lf 129205167038635) (lf 123159530176596) (lf 129205167038635) (lf 129205167038635)) (lf 8412670172895966150788) (lf 436900846807679008)) (node (node (lf 119307280507029) (lf 3244337) (lf 119307280507029) (lf 119307280507029)) (lf 450611) (lf 7315628109) (lf 15504007367)) (node (node (lf 6375596055) (lf 15301640197) (lf 6375596055) (lf 6375596055)) (lf 34638576115755) (lf 1744981) (lf 110016824868412175078228012))) (node (node (node (lf 368657) (lf 1728691) (lf 368657) (lf 368657)) (node (lf 127005875364007) (lf 15436283928) (lf 127005875364007) (lf 127005875364007)) (lf 1153025970829394080) (lf 68725718605901)) (node (node (lf 1677893651) (lf 3350935) (lf 1677893651) (lf 1677893651)) (node (lf 7315267629) (lf 128657893703776) (lf 7315267629) (lf 7315267629)) (lf 48933703852103) (lf 6778806339)) (node (node (lf 1269787) (lf 3162439) (lf 1269787) (lf 1269787)) (lf 4094058533) (lf 14027448519) (lf 132506789404901)) (node (node (lf 53328528777241) (lf 10200743943) (lf 53328528777241) (lf 53328528777241)) (lf 1548349) (lf 9002984002601856041108) (lf 139104127590573))) (node (node (node (lf 253969) (lf 68726725247036) (lf 253969) (lf 253969)) (node (lf 101716168335525) (lf 139649252048936) (lf 101716168335525) (lf 101716168335525)) (lf 15235326147) (lf 69825498701915)) (node (node (lf 1237015) (lf 3326223) (lf 1237015) (lf 1237015)) (node (lf 3288719399) (lf 138554572243056) (lf 3288719399) (lf 3288719399)) (lf 128107668906121) (lf 59930162520133)) (node (node (lf 120409073868947) (lf 3211615) (lf 120409073868947) (lf 120409073868947)) (lf 252231819058266134) (lf 62128917192777) (lf 59930565173323)) (node (node (lf 2617548835) (lf 15301640199) (lf 2617548835) (lf 2617548835)) (lf 1135011022429847708) (lf 6510288921) (lf 15772475599))))) (node (node (node (node (node (lf 286727) (lf 17114652847) (lf 286727) (lf 286727)) (node (lf 6644097059) (lf 15704580202) (lf 6644097059) (lf 6644097059)) (lf 69823216705583) (lf 6510288981)) (node (node (lf 385055) (lf 140754468897004) (lf 385055) (lf 385055)) (node (lf 128104984289447) (lf 123157516910646) (lf 128104984289447) (lf 128104984289447)) (lf 8338874188302428700867) (lf 69825498701903)) (node (node (lf 2080579607) (lf 3211543) (lf 2080579607) (lf 2080579607)) (lf 279249568330498086) (lf 8560262142083443753096) (lf 59930162274341)) (node (node (lf 2214830107) (lf 3252619) (lf 2214830107) (lf 2214830107)) (lf 105015642742935) (lf 123709085573321) (lf 59380809154602))) (node (node (node (lf 73733) (lf 16175177905) (lf 73733) (lf 73733)) (node (lf 3020234789) (lf 13422960712) (lf 3020234789) (lf 3020234789)) (lf 105015911309487) (lf 123159866572952)) (node (node (lf 270353) (lf 17249067199) (lf 270353) (lf 270353)) (node (lf 8560118009301034123400) (lf 139650460008506) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907571876035) (lf 140202699612319)) (node (node (lf 1253401) (lf 3211559) (lf 1253401) (lf 1253401)) (lf 97318524526761) (lf 1053955576194228418) (lf 9003074085041039229092)) (node (node (lf 12684861589) (lf 12214902838) (lf 12684861589) (lf 12684861589)) (lf 466969) (lf 745555) (lf 68726792478797))) (node (node (node (lf 1630343) (lf 679987) (lf 1630343) (lf 1630343)) (node (lf 10846892702916925472774) (lf 16912621692) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12685090993) (lf 122060489244826)) (node (node (lf 3025491222364862709779) (lf 17248952545) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 837765199746654370) (lf 138552693194836) (lf 837765199746654370) (lf 837765199746654370)) (lf 5302181955) (lf 141302345441489)) (node (node (lf 88520954912905) (lf 3309885) (lf 88520954912905) (lf 88520954912905)) (lf 3691405347) (lf 14027432133) (lf 1908841)) (node (node (lf 12819112095) (lf 15704563818) (lf 12819112095) (lf 12819112095)) (lf 279255615845777434) (lf 51132995510293) (lf 139104127639781))) (node (node (node (lf 9887797121271134814212) (lf 138554908639444) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 100066832859176) (lf 1384489) (lf 1384489)) (lf 5033730115) (lf 68725987057741)) (node (node (lf 46731190542357) (lf 3178765) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611234469) (lf 128658162139236) (lf 11611234469) (lf 11611234469)) (lf 3837319128084159971336) (lf 15772459235)) (node (node (lf 10404368998033204142098) (lf 3195211) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4093943829) (lf 1695947) (lf 128108608430249)) (node (node (lf 10805829789) (lf 12214919222) (lf 10805829789) (lf 10805829789)) (lf 68723570860061) (lf 51682952757270) (lf 9298226494919463764140)))) (node (node (node (node (lf 9518817198302440767492) (lf 1144046262452601006) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 16912539772) (lf 11476967587) (lf 11476967587)) (lf 11732412989545260630046) (lf 5973385241)) (node (node (lf 1302673) (lf 139104597409980) (lf 1302673) (lf 1302673)) (node (lf 101716705222821) (lf 131953610063926) (lf 101716705222821) (lf 101716705222821)) (lf 46734412128323) (lf 6376087583)) (node (node (lf 3691175955) (lf 3162395) (lf 3691175955) (lf 3691175955)) (lf 1450159) (lf 58829979607107) (lf 486444291670442020)) (node (node (lf 2214830101) (lf 1105925) (lf 2214830101) (lf 2214830101)) (lf 9076653869361651925142) (lf 132505178579145) (lf 130307900137643))) (node (node (node (lf 1122437) (lf 17248952529) (lf 1122437) (lf 1122437)) (node (lf 88255274378863047984037892) (lf 14630920282) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866527) (lf 51133398278219)) (node (node (lf 1319057) (lf 140204310257855) (lf 1319057) (lf 1319057)) (node (lf 58827831861283) (lf 125357748158536) (lf 58827831861283) (lf 58827831861283)) (lf 117111747322053) (lf 1144037465621381278)) (node (node (lf 18143619751945) (lf 3195179) (lf 18143619751945) (lf 18143619751945)) (lf 16174686383) (lf 6241755211) (lf 9003074085041038983332)) (node (node (lf 2214846487) (lf 13422862408) (lf 2214846487) (lf 2214846487)) (lf 101717107875993) (lf 6107586579) (lf 62129722662957))) (node (node (node (lf 79791760533807327459983364) (lf 2007251) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127004935774371) (lf 100065759117336) (lf 127004935774371) (lf 127004935774371)) (lf 17248526513) (lf 53332555817045)) (node (node (lf 10403111059) (lf 3195139) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 15436824666) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007486173379) (lf 1013431976446263456)) (node (node (lf 119309428072601) (lf 3350935) (lf 119309428072601) (lf 119309428072601)) (lf 12550856883) (lf 1695823) (lf 7047258185)) (node (node (lf 14966579355) (lf 16912523388) (lf 14966579355) (lf 14966579355)) (lf 105015911276699) (lf 414379549934518292) (lf 139104127639725))) (node (node (node (lf 1286277) (lf 139654554501302) (lf 1286277) (lf 1286277)) (node (lf 2066251531580122365960) (lf 119858042454056) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 5570617411) (lf 105181121531399715726983244)) (node (node (lf 86321931657363) (lf 3293453) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 15705358442) (lf 12685025453) (lf 12685025453)) (lf 119310502125705) (lf 15504007363)) (node (node (lf 120407194837147) (lf 3178833) (lf 120407194837147) (lf 120407194837147)) (lf 32988704571412) (lf 1712209) (lf 132506789159081)) (node (node (lf 15100813471) (lf 13422878792) (lf 15100813471) (lf 15100813471)) (lf 12685107373) (lf 1777753) (lf 16175161519)))) (node (node (node (node (lf 1204359) (lf 62129655578704) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 10201735192) (lf 15235080355) (lf 15235080355)) (lf 12819325103) (lf 5973286937)) (node (node (lf 1433735) (lf 1040446) (lf 1433735) (lf 1433735)) (node (lf 128105521160357) (lf 116560715481146) (lf 128105521160357) (lf 128105521160357)) (lf 55530505183301) (lf 8523603999)) (node (node (lf 100615582834835) (lf 3178785) (lf 100615582834835) (lf 100615582834835)) (lf 12819226791) (lf 120410282221763) (lf 130307766132933)) (node (node (lf 6241361941) (lf 1187845) (lf 6241361941) (lf 6241361941)) (lf 1515577) (lf 8855378520966094717072) (lf 1941613))) (node (node (node (lf 1105927) (lf 132507057856689) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 15302008932) (lf 125905692598437) (lf 125905692598437)) (lf 12819341497) (lf 423388948615282714)) (node (node (lf 1543675923) (lf 141304359002337) (lf 1543675923) (lf 1543675923)) (node (lf 129204361732267) (lf 138551887888456) (lf 129204361732267) (lf 129204361732267)) (lf 7822338331541218279556) (lf 53332689952801)) (node (node (lf 3246879176145877762056) (lf 3326251) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 16174686377) (lf 7315529805) (lf 15638257863)) (node (node (lf 4228112411) (lf 14630821978) (lf 4228112411) (lf 4228112411)) (lf 34638710399019) (lf 14698569923) (lf 68726792429613))) (node (node (node (lf 7379382255801213173892) (lf 2023603) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059360931) (lf 119856968712216) (lf 100617059360931) (lf 100617059360931)) (lf 855787295642878112) (lf 51133398294605)) (node (node (lf 14161240211) (lf 3293443) (lf 14161240211) (lf 14161240211)) (node (lf 7315234859) (lf 139652607492186) (lf 7315234859) (lf 7315234859)) (lf 1646665) (lf 1153045214162190496)) (node (node (lf 7969822186296669536392) (lf 3260741) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12550824083) (lf 6375989323) (lf 7584161833)) (node (node (lf 8191210140627843104918) (lf 1187847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 1098997070630109380) (lf 139104396091597))) (node (node (node (lf 1679517) (lf 8389492796) (lf 1679517) (lf 1679517)) (node (lf 3837174995301750325256) (lf 128654135607336) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 13356277955) (lf 1826911)) (node (node (lf 702645114753925252) (lf 3244303) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 15906349229) (lf 131957099724906) (lf 15906349229) (lf 15906349229)) (lf 119310502109321) (lf 8634112179769926238370)) (node (node (lf 102815008776339) (lf 3195229) (lf 102815008776339) (lf 102815008776339)) (lf 34638307581975) (lf 53331750395977) (lf 1080992019110232232)) (node (node (lf 15100813465) (lf 14630838362) (lf 15100813465) (lf 15100813465)) (lf 139100906021021) (lf 5973385241) (lf 17114734799)))) (node (node (node (node (lf 1597587) (lf 508966138500743216) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 12215001142) (lf 1351717) (lf 1351717)) (lf 12819292319) (lf 123709622395033)) (node (node (lf 1695919) (lf 17249067255) (lf 1695919) (lf 1695919)) (node (lf 6789194545579406164104) (lf 15436562490) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97926681079912863791333380) (lf 123710025195679)) (node (node (lf 711652314142883974) (lf 3326241) (lf 711652314142883974) (lf 711652314142883974)) (lf 62125695688745) (lf 129206509461699) (lf 134706081079493)) (node (node (lf 10537361557) (lf 10201636888) (lf 10537361557) (lf 10537361557)) (lf 3825655849) (lf 696403) (lf 62129722712109))) (node (node (node (lf 581639) (lf 132506789224625) (lf 581639) (lf 581639)) (node (lf 1026915284316102788) (lf 15704662122) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 12819308705) (lf 122610245066907)) (node (node (lf 1812127763) (lf 17249067233) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 125358553464916) (lf 102816082649251) (lf 102816082649251)) (lf 8412670172896167501956) (lf 436899747296051232)) (node (node (lf 88520954929289) (lf 3309873) (lf 88520954929289) (lf 88520954929289)) (lf 483379) (lf 3984911095072614334532) (lf 15504007335)) (node (node (lf 6375858207) (lf 15301910628) (lf 6375858207) (lf 6375858207)) (lf 34638576050203) (lf 51132995625029) (lf 132507057873125))) (node (node (node (lf 630801) (lf 1108019663920054450) (lf 630801) (lf 630801)) (node (lf 6715398561535624495238) (lf 128653061865496) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1153025970560958624) (lf 68725718605853)) (node (node (lf 46730922074131) (lf 3178761) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009381) (lf 131956428636256) (lf 4094009381) (lf 4094009381)) (lf 44535120453641) (lf 6778806307)) (node (node (lf 50031738724379) (lf 3211591) (lf 50031738724379) (lf 50031738724379)) (lf 4094058517) (lf 14966989007) (lf 128108608659657)) (node (node (lf 10625473221738958618640) (lf 10201653272) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4094124077) (lf 1098995421161226388) (lf 9298240007368016167116))) (node (node (node (lf 385041) (lf 141304224719085) (lf 385041) (lf 385041)) (node (lf 92919941079177) (lf 102266795671606) (lf 92919941079177) (lf 92919941079177)) (lf 13624729795) (lf 53332690034719)) (node (node (lf 17044108140563) (lf 3178773) (lf 17044108140563) (lf 17044108140563)) (node (lf 4228259887) (lf 139654083887216) (lf 4228259887) (lf 4228259887)) (lf 7969930299079227113608) (lf 59930162520101)) (node (node (lf 837756402579759250) (lf 3318163) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107957927) (lf 101553310987325458780586000) (lf 59930565173291)) (node (node (lf 2885984291) (lf 15301927012) (lf 2885984291) (lf 2885984291)) (lf 1564735) (lf 729161) (lf 15772475567))))) (node (node (node (node (node (lf 286739) (lf 1144046262452797646) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 16107044871) (lf 6644129827) (lf 6644129827)) (lf 69823216705567) (lf 53332287332377)) (node (node (lf 647199) (lf 1153060609204256956) (lf 647199) (lf 647199)) (node (lf 101716168335497) (lf 125356540198966) (lf 101716168335497) (lf 101716168335497)) (lf 1613893) (lf 69825498701855)) (node (node (lf 3691192343) (lf 3227927) (lf 3691192343) (lf 3691192343)) (lf 11879702699) (lf 1663051) (lf 486445941139456068)) (node (node (lf 1946378261) (lf 3187075) (lf 1946378261) (lf 1946378261)) (lf 135802505322663) (lf 132505178595529) (lf 58830449360938))) (node (node (node (lf 172037) (lf 17248952553) (lf 172037) (lf 172037)) (node (lf 55528357437477) (lf 14227767313) (lf 55528357437477) (lf 55528357437477)) (lf 105015911309471) (lf 1794139)) (node (node (lf 401425) (lf 141304358756543) (lf 401425) (lf 401425)) (node (lf 8560118009301034107016) (lf 116561655005256) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 117111747289283) (lf 1144037465621479630)) (node (node (lf 18143619768341) (lf 3227943) (lf 18143619768341) (lf 18143619768341)) (lf 11879702701) (lf 1053962173398221003) (lf 8707908163813707907236)) (node (node (lf 846764701413228692) (lf 12482723845) (lf 846764701413228692) (lf 846764701413228692)) (lf 3825541145) (lf 680003) (lf 68726792478765))) (node (node (node (lf 1122313) (lf 6577340466) (lf 1122313) (lf 1122313)) (node (lf 10846928735012479320070) (lf 17046683665) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 12685090977) (lf 122060489179290)) (node (node (lf 10134659219) (lf 1157564759124345056) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 139652204838996) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12027628456416746422278) (lf 123709622460577)) (node (node (lf 119307817394325) (lf 3162431) (lf 119307817394325) (lf 119307817394325)) (lf 3691405331) (lf 15906513101) (lf 7584161893)) (node (node (lf 14966595743) (lf 16107044869) (lf 14966595743) (lf 14966595743)) (lf 105016045559963) (lf 414379549934633028) (lf 130307900350669))) (node (node (node (lf 1286289) (lf 17114783975) (lf 1286289) (lf 1286289)) (node (lf 26940786663433) (lf 102265856147496) (lf 26940786663433) (lf 26940786663433)) (lf 5570601027) (lf 68725987057693)) (node (node (lf 5704458261) (lf 3195149) (lf 5704458261) (lf 5704458261)) (node (lf 12684992683) (lf 131956697071716) (lf 12684992683) (lf 12684992683)) (lf 3837319128084159954952) (lf 15369789635)) (node (node (lf 10404369013426501156891) (lf 3244363) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 32989107339300) (lf 14966972615) (lf 132506789388489)) (node (node (lf 123705863954589) (lf 12482723847) (lf 123705863954589) (lf 123705863954589)) (lf 8389107757) (lf 48384015122454) (lf 16175161575)))) (node (node (node (node (lf 1204357) (lf 1144046262184165550) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 17046683655) (lf 12013838499) (lf 12013838499)) (lf 11732696719070832541726) (lf 6510288969)) (node (node (lf 1433745) (lf 1153060609204256956) (lf 1433745) (lf 1433745)) (node (lf 97318121808009) (lf 138550679928886) (lf 97318121808009) (lf 97318121808009)) (lf 55530505150531) (lf 69825364451407)) (node (node (lf 3691241495) (lf 3195163) (lf 3691241495) (lf 3691241495)) (lf 11745452199) (lf 12175256455500821782594) (lf 486445941139210276)) (node (node (lf 4093911069) (lf 1089543) (lf 4093911069) (lf 4093911069)) (lf 9076626847213796245654) (lf 132506252353741) (lf 15772246187))) (node (node (node (lf 1220741) (lf 16174948529) (lf 1220741) (lf 1220741)) (node (lf 95119098552483) (lf 15033171985) (lf 95119098552483) (lf 95119098552483)) (lf 140200551833775) (lf 51133398278171)) (node (node (lf 1450129) (lf 17114587327) (lf 1450129) (lf 1450129)) (node (lf 10994520702001000833058) (lf 15436677192) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907840344261) (lf 1144036915530023070)) (node (node (lf 3246879176145877778452) (lf 3244331) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 11879686313) (lf 7315497035) (lf 15638257891)) (node (node (lf 4228128799) (lf 14227767301) (lf 4228128799) (lf 4228128799)) (lf 12416524441) (lf 14698586323) (lf 68727060930637))) (node (node (node (lf 79791760605864921497911300) (lf 2007219) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 102264782405656) (lf 100617059377319) (lf 100617059377319)) (lf 17248526497) (lf 53332555817037)) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (node (lf 1417261) (lf 128657491050586) (lf 1417261) (lf 1417261)) (lf 927851487757353094) (lf 1153045214564909216)) (node (node (lf 6789122479188201341064) (lf 3178821) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12282388643) (lf 5436465223) (lf 7047258153)) (node (node (lf 12819095703) (lf 17046683653) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 119311307530389) (lf 139104396091621))) (node (node (node (lf 1417349) (lf 2072701) (lf 1417349) (lf 1417349)) (node (lf 3837174995301750325284) (lf 123156577386536) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 6644359235) (lf 105180088500219139439820828)) (node (node (lf 117108257235091) (lf 3326221) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906250925) (lf 16108011632) (lf 15906250925) (lf 15906250925)) (lf 119311039013061) (lf 15504007331)) (node (node (lf 102814874558611) (lf 3211601) (lf 102814874558611) (lf 102814874558611)) (lf 32989107224596) (lf 53331750412361) (lf 1080992019110461640)) (node (node (lf 10805813401) (lf 14227767303) (lf 10805813401) (lf 10805813401)) (lf 12685107357) (lf 6510288981) (lf 17114734823)))) (node (node (node (node (lf 1335431) (lf 62129655578672) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 11274616849) (lf 12013887651) (lf 12013887651)) (lf 12819325087) (lf 123709622493385)) (node (node (lf 1695879) (lf 8523595838) (lf 1695879) (lf 1695879)) (node (lf 128104447385737) (lf 119859250413626) (lf 128104447385737) (lf 128104447385737)) (lf 55531042054213) (lf 105785658228184424664121374)) (node (node (lf 100615985504407) (lf 3211553) (lf 100615985504407) (lf 100615985504407)) (lf 1433767) (lf 129206375243971) (lf 134705812644037)) (node (node (lf 6241624093) (lf 1089553) (lf 6241624093) (lf 6241624093)) (lf 3825655849) (lf 8855446076609906966672) (lf 62129722712165))) (node (node (node (lf 73735) (lf 141303419347153) (lf 73735) (lf 73735)) (node (lf 774711505958748292) (lf 1884177) (lf 774711505958748292) (lf 774711505958748292)) (lf 12819341489) (lf 414381199000682522)) (node (node (lf 1812111379) (lf 17249067261) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 139651399532616) (lf 102815948431523) (lf 102815948431523)) (lf 8412634141899923931268) (lf 436900847076180048)) (node (node (lf 88520954929301) (lf 3178801) (lf 88520954929301) (lf 88520954929301)) (lf 8855234388183685070992) (lf 6241755205) (lf 15638257831)) (node (node (lf 6375596059) (lf 15033171973) (lf 6375596059) (lf 6375596059)) (lf 34638710399003) (lf 14698569875) (lf 110016382146554406048989228))) (node (node (node (lf 7379454313395251101828) (lf 1859795) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338427555) (lf 123155503644696) (lf 127005338427555) (lf 127005338427555)) (lf 1153025970829459632) (lf 68725718605909)) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288703013) (lf 125359358771296) (lf 3288703013) (lf 3288703013)) (lf 44535120453701) (lf 1859683)) (node (node (lf 7969822190145161576584) (lf 3293509) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 837769598262853778) (lf 6375989319) (lf 62129453998121)) (node (node (lf 1318945) (lf 1105937) (lf 1318945) (lf 1318945)) (lf 846779546229620890) (lf 972894631594852500) (lf 139104396091565))) (node (node (node (lf 1679533) (lf 8389361724) (lf 1679533) (lf 1679533)) (node (lf 3837174995301750308872) (lf 131952670539816) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 13624713411) (lf 6510338139)) (node (node (lf 954848892909928580) (lf 3260687) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8707709976289488486564) (lf 138554169589866) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128106595131529) (lf 1876069)) (node (node (lf 120407194820755) (lf 3277149) (lf 120407194820755) (lf 120407194820755)) (lf 279253966913945638) (lf 62127843418185) (lf 1080992018976014504)) (node (node (lf 8264866511433774596240) (lf 15033171975) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 16980091053) (lf 6510288969) (lf 17114734767)))) (node (node (node (node (lf 1597603) (lf 16175177961) (lf 1597603) (lf 1597603)) (node (lf 2751766563) (lf 12482723857) (lf 2751766563) (lf 2751766563)) (lf 17114325175) (lf 123159866671304)) (node (node (lf 927837191354318982) (lf 141304358953183) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123428) (lf 128655343566906) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 97926681115943859833552900) (lf 140202833862863)) (node (node (lf 819738705199775878) (lf 3195173) (lf 819738705199775878) (lf 819738705199775878)) (lf 62125695672361) (lf 129207314800843) (lf 130307497435301)) (node (node (lf 12684861595) (lf 11274616837) (lf 12684861595) (lf 12684861595)) (lf 3825655833) (lf 6107603027) (lf 68726792478821))) (node (node (node (lf 1122439) (lf 9445818463007429755056) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 16107044881) (lf 1368103) (lf 1368103)) (lf 17248542905) (lf 122610245001371)) (node (node (lf 3422740499) (lf 141304224686305) (lf 3422740499) (lf 3422740499)) (node (lf 129204361715875) (lf 15436775508) (lf 129204361715875) (lf 129204361715875)) (lf 1630279) (lf 141302345490649)) (node (node (lf 119307817394327) (lf 3178813) (lf 119307817394327) (lf 119307817394327)) (lf 417827) (lf 14027432139) (lf 16577781959)) (node (node (lf 3468267126628559306774) (lf 1884165) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 279256166205636650) (lf 51132995624981) (lf 139104396091627))) (node (node (node (lf 630789) (lf 16980549861) (lf 630789) (lf 630789)) (node (lf 8486285992611741450374) (lf 131951596797976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1153024871049330848) (lf 53332555767885)) (node (node (lf 1946329107) (lf 3211529) (lf 1946329107) (lf 1946329107)) (node (lf 7315234853) (lf 138553498501216) (lf 7315234853) (lf 7315234853)) (lf 44535120437257) (lf 7181459523)) (node (node (lf 50031738740763) (lf 3227975) (lf 50031738740763) (lf 50031738740763)) (lf 3422855189) (lf 1712335) (lf 128108608659625)) (node (node (lf 10625756950164884652048) (lf 11274616839) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 4094124061) (lf 1098997070629994644) (lf 9298240007368016167084))) (node (node (node (lf 647185) (lf 141304224719037) (lf 647185) (lf 647185)) (node (lf 128104447402149) (lf 109963377180726) (lf 128104447402149) (lf 128104447402149)) (lf 14161600707) (lf 6510338127)) (node (node (lf 30238247673875) (lf 3227925) (lf 30238247673875) (lf 30238247673875)) (node (lf 3154468903) (lf 139654889193596) (lf 3154468903) (lf 3154468903)) (lf 8560226109437932765320) (lf 55531981545509)) (node (node (lf 981871590655615122) (lf 3309933) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107859607) (lf 101553901283135817486237712) (lf 58830516477995)) (node (node (lf 3422855203) (lf 1884167) (lf 3422855203) (lf 3422855203)) (lf 34638576148527) (lf 5973286937) (lf 17114685647))))))
set_option maxRecDepth 524288 in
private def p2291382 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x317e5148a45109628f41d280e710ca17242e58c5f10e2121c3ca879906de290410e87670e4d313661c86bf147a29146268a3518be1e64635c8c51481317e4318a29109e2134048808f00d601a443988750cae0f6c1f08a2d1442190c45e85251492007c163889518a70ff41e84c4d93aa265405086d90f3e1c1c384887310ea125424582dd032e019447288cb04460d6c46488470b52003261cc0b1015a1b4433a8c57189a30e44318a29016202b43688a450d3628b432b8c5e989b02c405686d10cea28f452285ed13aa26540508c531452218c30c8617146a285451286d90f3e1c1c38488730916088c1158c6b14921a6c51685a5189a179447281011673232c59c4c6b815e02b444b887518d30ff41ed845a98a702c405686d10cea28f45228c530cae28b434d8c5791262922629c5ed016202bc6328a150c3a28946298a3510e61e543cc8a4118ae20fa633c79f10e531962ce8c6098c7316450e4c6181ce172262fca3d148a02c4057874510e61e543cc8c5d907e290261cc745015e28d461c87471481316e3ca887298b3107c22e4c578eb628e262ac0e706d1314e36c879f189d31463cc8872989f125c3834c4d8cb619740324963930e258a625c4770a8212ea624c861118230845da87d511092f9e2c78be6819f033c08d4c478752094c1524bb587f22ed2622c5470a8a1c8a621c3a9071530fe61f8c418fb2221261fcbc5110930f60f986ce985730ac61e8a690e962ab261ec7570e9229c261dc7ef147130e6034806b01621f9441f4c2b98562b9a619c8850fb21f6c6194c37938226f461ac6e30e511f5e44287d70faa30ce03c8c3187f22222617c3a1185b012409a4c2b95661d4453b4c29883e22c25d9c3af1765309e30e86d2984b26544c688051006027a5bcc7f316f12f065e089a298470cd422b4c2190c2222260fc251183b0c341524c1987362f025d3cba718322e9c1ca80fb0736268c4df825307220ff420f8895139d30661d1899e976707d40ab4ba79782268c60e8bb3133e30643aa89bf138e1fc45d34bb3983a2f044d180fb0052009c1b58339071e094c4df4ba781f600a4013836b17662e9a60ecbc1134626ac1d5899a98371a044494c1981f600a4013802506d609cc19c833b047e0e3c4d14c1788062f5a60ac9af182717cc5e44c118f2a20625d3c339134e2e9c1c64c0b83ae055a4d5c3a5020e302c4d54c0f81161034606c8f71306252a605c9a310d626fa4d5c1071346180407d89aa928326244a04bbd9766269a4d5c029004e008c5e489af06d62ecc19c89a71796104c1d48393133e08fc5de87450e9e1d644df89bb1356096443186e309621ca439182f3046d302644483db06dd301e372885c980b240c4c38914980715444494c01865211525fbc02b004e2fda47dc08b11b623ea5ffc3e107812ff62bd86ba97f7169433b863497f321142e54bf78cc217325fac57b09cd2fce0bd83d897e30fc44444bef8fa201e25f6c72b17d71e5443a4be989621c8a5f3c7d1107d2f763ea8bdc9797104c5e54be5869a10a41e94be3862a027a5f0c68f11352f7e342889297bb1f5c03c4bdb895a17525ecc34306ed24364c3890c921f26244874bd5869a2f525ebc681112d2f561f883d297a70ff444b4bd18d16225a5e7c33508b92f3634c851f0c8d2f2e1a6838c979300ac0138bc78b3a172a5e2c7db00f12f0e33a8892972b00ac0138b94978300a40138bbf86760daa5dec029004a09ca5ddc5af0c892ee6014802706dd2ede33a889a976b0fdc03c4bb3867a2ec6014802706d52ebe45f87cf110d2eb62cd88469757194443b4ba986a20d3c0104927930a249a5d3c995131a109c212809e974b022c2a6809e974722dc4424ba18ece2e7e2588504973b1f144434b9b8052009413b495f930a257a5ccc7cf172f22fc4424b958b3e172a5c9c75d0e8524c64c1893097230cf41f08366971f169c4234b8d86760e5c1b54b8b892e1c2a5c4c7af0f6201925c3c59f108d2e16232852b0a1e12745c1c963130e253a5c0c7290e4a15243e9807896ff1ca4392854909692dd62b48b7496fb20142b4809e96f71b643cb878296f31fc404f4b778db21e7c3c04b758632027a5b9c6ef00412dc60b9817b02f22dc401082b7057a01e4289809e96e305cc0bc85150a3601e4159809e96df150c174807896db0af41ec4b6b9112213c1e84b698a8622125b3c85b079219125b2c2b307a92d8e374885c96c31e5c3834b5f81ce295a5aec21d06cd2d6e10e872a96b303641b54b5787a6074c3224b5582f619125a9c41707a52d460838378969f1e2c45788a307a6213c4434b4d8d4a1a8c04f4b4b919a00325a4c0e10b912cc6006822b16612d1e1fa8b28968b0d4c1aa8020968720043ff809e968323cc59fc065167b233c4734b3b9196038459cc8c900192cde37885210f252cd60748b33801a2cc603288c9130e2392597c7470e112cb6478898712d92cae25f85ed0bc52ca63e687cb00f12c9e28f86a30c852c96430888c9647216442a8b0c9643100c44a4b1f892e2aaa58ec51b09092c6e1e786449633003404588cd131223ca58bc8cf162b23cc0454b138686211a588c3ad02ad2c3e1268742961b094c3a14b0b8bf217f45554b098bfa29fa583cae30e8e2bba582c5f30bf22aea581c17d001e01e2580c02f019206740be808d00f1) (ReplayFast.packedGroup 6 0xd341a8817c9a93125c2e64d47875e11526a2c3fd1129046e04689d9019f046c0678d43819a0f4a6a0c22906d534fe05880ab13b2024428185050946134a69ec04904e534ee30a8d398092138a69bc3fd071534d634588929a67169433b85f90bc52e7e05880ab173d34c630485c69a5f19dc67d4d2d8fde1fe45208a3d0e061d246404d2b8036007c2dc4d29867a0da2693ca3d0f2e34963818d238db21c22690c75f0e4523d647a808a9a3f1d6c3914c63872a318a68ec6e1108d346e0838cda9a3319ec4494d178b4a179268ac403112d31ae1d38c6b1431344e3a98b4a9a2322dc6144d0f8b4a19dc2f24d0d81f60de239ac4ab0e461cd42424d0b8f521c1a684c7950e4934166828a189a0f228c22d4d05988e28e2681c76d1431340605880ab0e8a1d3c28284b11469337e05880ab0e8a1d3466f4cff946a33f63d4887299f715ec30786b699f30cec1b34cf7869a0f4267ac0d9090e176a679cce310b933c6114870a99df1e543834ced81ce0daa675c60d18c133a651e8ce78ff228e2672c33b108d338e00d801d0de92dce51c89d913321bb45b94ce184520dba66fc505144933762f98cdb8b3a179266cccd51429335e36c8c3899ab17d46324cd381aa05fa668c08d13b2034408e4ccf82ae333607d85e49997041c2f24cc9892e171a663c69b0da133062ce85c6997b12fc27f4c818db21e5c38442d3947a232438182d3142a330451486d9190228c430e8a25195b1d345c54c81947a232438182d3142a3204522814b0dee02bc0558069133232f43a2874f195a2864152820b0475331627f8cc3890e172a65ec6d9197933066408a450db2186430d8a31144a1d3465ec7090f2a1e5c5208cb1196b306c5244caf87b62232640c6d90f3e3204514861b144a1d343844c81989e28c430e8c8085a71c0c65a8caf148a28f465e8a490db226540508b770f06224c3868c9b10e6119429582d30c5215540cb8cbf80ca143c4b188e498d702bc0558395073e31aa65eca3d0db21c2465dc747169532e61a18c7a996f09643a14caf919232bc4448caf0dee2324035806911821f844464cb5995e232451e87950f3e22345224cb38b3a1722658c8b3110932be1ed80d90e060e941b74cad815e02ac3a2874f054e2862655c49717e91c0e3818ca984522862653c4950e0d32962d38b38994719d43214ca18f2a223264fc4870bb932763ca8b2499371e7c43a4c998cc6325e2d085a31665324e36c87a109321c1a5a5ca3911af1fbc52047039472087451e80af01561c0c46b82a1047e094c1538a1d19260ebc0838a1491b71b643cb87470e0d235e36c87450ec61c1c3cb8a408e0728e410e8a3d015e02ac46d8a410e06287412983a9053923364c488cc8e07235c51887030e0a28e410e80af01562d2c11f82a10eca32565128c918af620525a5c39b043a32440838a1501f60cec1bb83af1929233e467849116952d065a0808a992b0ff405780ad0156053c06c836907b61152648cc9119270e546474c91815e02ac14e8737054d235e2f687030e0a28e413286d919221d945128c4d091628a430c8a15073e041c647810703f6235c2f384d71029235e4ea8995108a16a41bc800d0606235412288d712513246243821d0bda02c405780ab05420a9c11f8c9091b7087451c84870bda02c405780ab0ec60a84153823f04a6287446d8a311923324424b8a250c3a13fc50a84bf0b3a24d608385e691b728f43f78a490e0a1b643c187811126225459082d103fa0c0415784650a561a1433d89350a1e236c4b54c9194520e5430c8a15020e323e19d837a991b041c1bd4c8b8f0e1e0c297850e98c702bc056839b18c532260718368978f039c5e34c85903e222a63acc1b146130e63cb8c4c919330e44308a2910be28d451e89d5132a02bc05680a118ea0f6c43f888307e2288419e8c5d190a23241ca845d07fa292419e8a3d10be28d436c8861145221341e08b8702b628b444b88cb8cea1912464c6d9108e0da41b385a30b42170407482230456003438388c90f42232c643c8e500c9321619e884d015e02b464283fd190d317605880af0e8a1d1c62e4c85867a1b6405780ad0782056c6428c8788ba0e541b4836701ce08a450a83af143132164578645170e28b263aca3d18ea30e2641c6750da131fe38185ca98eb31d44308a2910be31fc51a4c81989a289263fc3fd0db222545248419144231f619e8c7b8b3a211a63ac85f146a1b6442680af015a116c46188b7118228c45248a410f2e1e04449850718db19d433d8c6c9873213c51e8a45187228a44318a350db21e7c43a83db07c2288463a8c7987a20aa43c14c7587fa106444a8a4898e302bc0568395073611542098a1c987330e45188a450cc231c4524884f109a0244047806b00d221dc1ed83e11442225444983fd0cea19ec1e88a2d058e190c00f852498e328f45228c391462198463a8c7118ef0f6c43b4c7588322884639c3e110ed31c605780ad08b622ec6288a4098df106422d4c6b854a094c50e4c5f9462313e3308872989b1d346274c3998de30e44318a289873313461c8c5f144a1d4c6354b17962e239a62fc59d0b7630e435f85ed0c3a317c50a4c6f989a30e435f8a3d148a213451a8747148222e45248b771126141c3458c6d8c8628b2626cc390d7e17b46268a250c2e18745148a150b3a)) (q (ReplayFast.packedGroup 6 0x28a44d880511b3621444248855073636b4194832f1b7201e425787230e521f1c10e8231058e0d9c6ecc3db07a136e61f781ef08b1366e4d8895b00a2365c5408da706761dac4f88a29073636b4194832f1b3636e40f781e900f2027c257858309fe132c55f4db988b237bc6dbc3db01b20da26d6c4571b720a9a6d3c95b157a37644248d97150236dc52981070c020e7c6d38dac92a326244a84dad9b2e2a0422b845d07b6075c6e7833b06ce36b41bd4db79bb2212455e895b1b6e369e18d8335158637d440b4d9f80a2367c6d34df58f2a1ea45628df387e2221a6eccabd12b6376418d8335158636cc40b8ac50f2a37c61f8888a9bb3365c5408dd914a6041c4ad845708ba0f6c0eb833b073218041b3837b1b9e36b610e8dac9bb32af46db831b066a0ca45618d9b1b4e2aec55f8de50ff2205c6dec7971581366e4ad805113e228a44d88d9b158e375c6cfc61d03ea05646cf84589b6f01444ad8d971502115c1ed833b07360d9c10e8dd9054d256e6cb8a8109aa36dc4ad831b066a2b0c6ef8dbc9bdf01440a74ded8192067407b4ddb83ae11526dbcd97150213544ad831b066a2b0c6db8dbd958e375c4618ac5102e206c3d78dc89b6f365c5408db712b6376c55e8329065e11346d2839b06760cd4561845306360ecc51389af112222dc45e8ac5157636f4529810706f60de41818deb1b9e076c0ec8411129226244738b89102d37ae11f8de70ed627c44d882a304622afc3a184c90ff22d146f14dbd95020cec3b589f1145226c4028814f01b20dac10e82a31bd2098c6de801d094a132407b84ff00ea157c2cb4de9842608441e84de790b21b943748de3858e0f426edc95b066a2b0c18d8de3158e375c4618dda9b7b2d146de80209bcb306c5634de3916e376e5628db18f52205a4adcd971502256c3b5833b1bb60f6c6d84de186762d741534ddb9b2e2a044ad833b0ed636dc51389af145226c422a81d71b4a0e6c6e782a7054a087411a823f06ce0dac1bd8193020e043452980eb03de23fc03c89850a5223a403283e7158a217c3ec888c92b7365c5408dd912b60f6c19d8db187360d9c6d8821d047e0a9c1bd80511ba7041c529495b957a37646db8d97150211540eb8da51b9e0a9c152821d1ba62b1c11f81d709aa099451389af13de376c5298107073e04cc1bd804f1086211446e870b0bca179c4c3869308c6256c2634ddb9b4e375a6e9c8bb116e2b0c56287a9157e376c3844dcf808e01445298107073e04ca6dbcd97150236dc19d876b01f627c44d88dcf06520cbc2268d430246047c0e4805107360dec11f82a30462008437384a507a60f5442782c70f161c8a6e7cd97150236dc19d876b01f627c41cd837b047e0a946d8805108aa070c0904db79b9e0ca4197844d13e2365c6a1811f00a2376407d8a811ba636dc30e8ddd9bae2b1a6e9c9f11b2e350c09181c907a60f5455f87f91ba5373e55e8ddd158e373c56188c51bad373e4f88d971bc22b144d888130f52231c6f181210386373a6f1c0510c3a07d40ac84551b3f031c6cf4de187e211546a181c30245377e4338abe9bbb2af46ec80fb1b2e2a0445d88b715862b143d48abf1bb61c2410e829f054e08fc0288a53073e323a6edc6d90ff22b026ecc765157d375e60d8aba9bab08fc1bd4dd386a60b1a6e8cc9b1581373e6d184549b9b217c4434dcb945226c41ed83f107de0fb41b38ac500f20874257872d90ea1e54393c72710961cb26e4cac7144e27bc46386b111262254601857d037a10245964dc78b161b32606c08b181a10426e2c3db07e20fbc1f68ac500f2163443a8795107d370e6d483d2965b2cb40454dc185860f426dfc56b013d36f606483d29b770cd45614db987b62d726dbc39b06760dec11f82a50546114c10e8b5902b136c61ed844d1b6136d63cc8ac09b671ea440b887506360f6c22b4db186ce087414f40cf8386113c0674d4386aa350a6d7c4870e1536b611f829c9b57194467e4d979b2e21ac55f4da98382066c0fb4da780a207d430e81569b4b17b4582860114a601445d94da387b621d26d0c7a910e9367e1f780f69b3b19444394d9b916215ac0e8809e9b33169455c4d9787520d341c58253157d36560b783d297df12bc39147df8f2a20723e9c7d317dd1f763ee80770fbd33ce06a8cf29b27261c4ad4d918e121c3c36d849a9b1f094c1c54d8d8686100c1e04d8b84b20e4a6c4c07500e61f826c3c5af11122eec6c2c64305ea067c5b4807887231b8c265874287130e4442a83889b07199c43b818f0d7136062058695112d32de377886b196d334e1a6885d07a20f5c2138cd29aff15a42674d7d86260b1a6bdc67f0d7635e62a785e29aef112421d838a9aeb1e6440a4d738bde33026b8c41d022e0e325bfcb7f1adf00cc3944d6d84621c925f1c04317c5180e301859f199135ae19e833b14f935a65a68d678c8a191c24085249acb1b645764d63930e23c26b0c4770a49357e01781a517b9357601780330bb9356e46b8a489213022c08888f7130624226acc33d06cd355e21483929aab0cec5a84d53816202bc3ca883f0fce1d6c51e879f146934361fe8d0c98d30cec1cd83788f2331a444a41438f220f6208dc3fd143a02bc056840314420fc422a81430235354604680671a9f034c0be4d4d81ce17325d4c99913b22ea26a5c08d00ce) (ReplayFast.packedGroup 6 0x826d6c19b08b12d0e3d387a500c92cf626584c91c252c5e0e083d291e307341e948e591ca2b0c58b8b43167a28a44d888930cea306c55d88f107de111c1f6807912b7163c36848f196862394561833518362aec59e845b03da27c45148b79157d1f0e3e087c300f123964ad8aa7162e0ebc5298d9715020e545a18b3d04ca289c4d789ef145226c44728ac507e236ec55d88f1158236b40f9845b11160c6c6d9c795102d23c651389ef112622540de88f10f2e1e546e68abc91e30cec40b88151b3615c404588f1130e24dc19082d905ae0d9a6d6cb2911152e2615d83d091cb0cec4724b17967a365c540895b13e228a44d88b1715762e24561833508ba07d402a833b0736380c6d64b8996862cf46cb8a8112b62a9c51389af13de36cc18d881b102e15c43ca8e3107360cec44a84090816022c479898911ce38745c44e05832a21da6d9cd9715020e6c19d8b1715762cf44ad89f1145226c422b845d07e207d456280551b6638446d64b1796862cf46cb8a81144e26bc4f78a2913622c5c561833508ae0f6c1f883ef07da2b1403c833b07360d9c43a852905be37e4713889517be38126b1cd6301152c5e6cb8a8112b62a9c3078b43167a289c4d789ef0af60cec1cd881510360c6c6cd845708ba0fc40eb8ac50d761a146fc8e27162d38be42488b0981b0ba41634b43958e2cf46cb8a8112b62a9c5a183af14a618546068abb1c5e169455c869b1b8538be66586751b872afc43388b0981b256c5538ac716860ebc52986151b2e2a041ca8b3d067627c451489b100aa0ecc1328a2713de1ac46dd8ac3066a041c1bc837b060608fc6068dc307b60d9c10e82a11c071d8c55f4dc39b86116c42a81d7116204cc33a84dd0bd136ee358833b14a6289c4d78a290af6205440d879506360b6c6cd8321127226244738dbb158a0fc4443884f1b8536ee7108b8896872cf46cb8a8112b60e6c7018abb1c5e0c6c6dd881b102e15b43ca8b431c6337c45624b4393e228a43cc8ac11c6207b45a14e3196861a843684e2f867627c451489b108ae11741ed81f506ce294c02a821d020e375414e4e039c062b0c3f78abe9c07256c5538b3d1c5e0fc47018ac49c5f115c18d8335158638b62bd881a967b2cf45618e2b918a2aec45d8de49c530b7c1b3449f89ca139c231849e9c4f199c712c3e910ed388e43a887307d20f9c33280649bf3102c6edc687112d2cf66cb8a8112b62a9c1328a27135e27bc6ed8395075e294c19d8df9020e0de4204840b1bae230c5628e2111262cf43498b17962e2e22472c8950812102c59e87b11c422e2447288e7130e2624478893901160c842b8881a9c43038c1f483689c0b10245a04df992b62a9c6ed83af14a618546cb8a8106760e541d98a2713de2b1c45e8abb0af6041c1bc837b060630366fc86830cfe30326fcc6bb0bd207642618c0c9bb7365c540895b154e099451389af13de38145638ddb11862b146c0889511261024349808b11e623c44c4898711ce24dc6fc8b891c3f0cec1cd8e1d87d2386c43b4ddb8bfa2b1c4098abb118e15ec34083f110361aec18d8dda96bb2d743934e1b832a0da270cc84506f5384e04f8b451c25385e10683d09c2b1a0435d4e139c0e0f4a59ec875102a37e41f483e70aee2cf2476c06512fa23b2708cabd0ebe2afa707c68b1c1b16942f14e0b90821c1a704c85b07a5381e0ba80209c0b256c55388b7117a2b1455d8e038af620543cc8e0195821fe455f4dff958237f63cc88749bf7194455c4df9902e21d41f383209bef071c22e4da78676041c1cc837a969b03ec1bd495b9b2e2a041328a27135e27bc26a895b072a0ebc529833b1b4e2d345638601020e0de4204840b1126378e3408693011623dc4788983130e246c46e804f026204cc07181de9bc30ca419782810e86216437586ef1bc5371651489b11b89377e0f9845a9b93217c6194b4d8c02377c5a648cd919a00326e1cdc308b5255e4be8956969b27c451488b10cea332c2d28ab9169a201455f4da79b2e2a044ad833b075e294c1ca84d504ca289c4f7810706f60de41818de1158e102c4498dd70d262314461808b15862b144788da7130e1ec43d789371b920c8440d4de192b60e546cb8a81075e294c45d88b7117a2b0c5628de1157537d606d80c49bc30cec083837906f60c0c1328abf0ff236d46f0446d88da211a6d3cac5102620546d388729bc3289c4d78de09bd719446284de1902e205443a857907d20f9c6e7c321167b019459e89389b73019424d88e912a726144a94da78a6637226cdc2fd05f60dda5d2c2c107a1256e6cb8a81145226c46d3876b0676366c52983991b9e0cbc5d288511092256c1ed83ef06ce01e410e84af0e51256e6cb8a811b36294c0838da707320cec4ad876b1b9e0cbc5d2837b047e21544248851065228a44d8845907a60f440eb819b1b7201e415184af04621c8c3e382c6974b365c5408da71b36294c1cc833b0ed6256c5d28db903ae372c22c4c3f90be30fa5d2c4d504ca289c4f789af1b36294c6d3895b0c02365c5408399020e0cec3b5837b047e0a8c10e836707b611640eb8133009e23744c388f106f20c0c6e7832f065227c45148deb158e375c20581ed1749373e6cb8a811b4e366c52983990ed6256c22b845d07b6075c6f08db98c02373a6cdcd971502369c19d876b12b6))) (q (q (ReplayFast.packedGroup 6 0x26d44ba49ed90d6350a4c8c41317a9027e4cc809e92d326644b44965932e259201fc02d007d00d64c78034929b008c4a64057805a015a029c02d00a501560168054809b028c026404b8146012a027c0a3009d013601b804c809700dc025404f806e013a04fc991013d006600c809e802f005c04f4015802a027a010ca09004127a64f8802093cb279401049e1941a00824eec9f900412766508802093af2814010498d93da00824c4c9dd0041261e5008020930b27f4010498393c200824bec9e9004125d64fa802092d32764010496593ae008204ac0950041024e0498020808b011401040438086008201fc03f004100d601a8020929b26340104097812e0082020c041004101964a68064801b2534006491d929a2472485c94d1215022e4be808a91ab25f446a495592fa25a2471c97d11c523ae4c188ea91b3260c46c48d39306234a4a3c98312a923464c288d0924326144904907930a241a47fc98511fd23864c288e0925b26244ba492b9312259248fc9891259240e4c4891e91f3261c4a348f7930e24aa477c9871205022e47c808a91d723dc045406591de0192474c8e900c923664758064801b236400648d591aa0032469c8d300192346468800c9ae31b645c347358dda1cd26b0c0451afd33ce0698cf28faf23043eb43918eba0e426a1c34f1b1523ce43588f29a2321ac6c74c4b875635c261ec8c318792df60228b7c8647029c19141e1814a07820eec0a503b9077e05281de81d7009c0754321814e0c82116c0290459044601c8110848b00ec12242478076091a263c03d098d1276015849c970b00ac5c2449b8056126a2bec0a90af90136012804c809700940254581815216022bfc0a90afd013e012804e96f321a4688459981621662269c04509a5133e02284ce89a3011426844b9806612e202bc03f00ad164e05885928b2f02c42cb45958162165207ac02f01e903de01780f6866f02bc19b4053807e014a02ac03f00a907de05681f696eb01145ba411d8082047208fc041023d0986021826084bb010c12e41238082048a25ac033096903e601780f8847b00c411e42638086098a12fc04304bd12ee01984ba896f00cc25b44bd806612f211dc031047508e60188238846f00c411b4b71815a36a25aec02f1bd92d162a08d60968700cc6254b3d8c02332a479c34d1b1d239e028815691cb147c32142878a3e1e4a140c6d10d9607d431142798abe20fa067c0cf08323514563412187fa2f5a067c8e5019e2a9c09083350ea62b0a090c0cf154e2afc47287451b2e2a044f88a29136204843a9874d15862af43f787f10fe62de4371839b158e0cec449827907b60fbc1f683670fa601e410e883f0a8a1c9a13cc9f1145226c422d81e503da1f4c55d883f0cf6164c55c8b71188904860678aa7157e23946cb8a8113e2289c4d789ef14521d4c56187ef0fce2de446088c5158e2b040d48ac51576225444984090d0a022c479898911ce388c7138b42819f23943a28a2913622afc14083ef07da01e406783351586048442488670e7e2b1c3a38dd7157a162c25784ff051e30d2090c281019e0ca419a8d9715020cec1f68a2913620fbc03c83db157e23943a28121157a12bc59e839b04f215a440687c716b909e625786e30e860a0c13c8d428243033c19a8ac30e8e2392067c281019e23943a28121157a1d1c6e28ac28243033c55f8b3d158e0a041f68a2913620fbc03c88e50e8a365c37184af0242111c14388490e7e30d4622829309fd0a1e1d78a5315020e6c4f88a29168a0a1c2b4809f1bae36942c581d10da10a1e25786e30e8609ec1438d438e4e151c27f4121819e2cf4563845d1bae2cf45638d9715020e6c4d880cf02412cf614083f1158a0f6c55f87ef0ff20a366ff8ac2850326c451489f111ca1d1455f80cf1b3e350c59e833515861d1c55e828d05020cbc1948dbf109222246dd4dbf872236fc4068b9d90be2e7259ec3291006219c04f88b11bc2073459e835307a5350e51489f1157e033c22d8dcb1a86367a6e5c8051b95367e5148abf019e365c54089f11362115c22c83290736372c5638dcd0243367c0f681209b9b28a44f88abf019e116422b83291b9637726dfc9f1145226c46df4dcb9006219c04f81c7116135a613e84fe819f033c4728abf07b60fc45628d9715020e6c6b48abd06761d146e54d698e8e2b0c3f38dd0819f38ac0674b45875e0264090ca53150227c409040cf957e23945618747157a1b8c3a289f1145226c46b488bd1186350c0678329065e36fc4248855168a36ec1e88dcd046230326dfcdbf1b76213c1e983d11bc62034163824d0721378e3c587fb05861c9c04f84a51c0d36ee3718b451b9a36ea6a1cac71b2e2a041cd89f1075e294c6d28d43023d04860908da49b9b1f243c587c70ff637341ea40cf917a2b1c6cb8a81073627c422a81f514a6033c6d2c4d504ca289c4d789ef1b4a041c44986951bc6379620488949b771b8c5a28dbb186936fe371823104f22cf43a14d6995762b0c6f288e50e8e2af455f86e30e8a27c451489b1116e200c3fc88a3100a2b14560809f18a2194455c8b7102f22d146b485430c8d2dc6426884f07a60f445b881791b7e190a701c05102b12d163918725168a12bc11a80789b9b027c0b580789b7712bc3f14d958f1a19225a2c7230e4a12941188b451b2a) (ReplayFast.packedGroup 6 0x1e843c14d879d9a29aa580ced507463b544308889110a0bd41ed85af1aba0ecc44986751b0e2eec321806b01222c0476c85dd146a1f145a24ed98452356276bc2290e1d3b261fc8bb516d215243248ec90bb93b5643085af1aba2864769cbc31b093b4603289790ce5361644488851b0a1912767cd2315813b364d88a291d9a372455e4ecd936228a411487d715861d2c6408e6515813b2e2b18b449d9303246f04ec78eba30d2762c40511293b0e331865f167d3b061d18ea1867a3a8275fc36b1d7b21042e0870a9d77087c1128c969d7319342cf86069d6f0edc1b44eb5841a1caa630c5a10b462ce2303c60718c13ace2d688d09d6321847324eaf86d603642ec47b98f7201944c04ead946e27fc5a04cf5845233d2755c759155933d63858cf506d53aa636f85ab108d3a9e32785758aea1ada752c21d0e4d3a8e394872305e608da750c3dd044a0d9a739c27704ea07ec1234d939b26253a727caf50af62ac26e1cdc31c9e1bdc71c8b051c862b845638e7315a93a7e12e801f04162dfa74ece9d157617c45554e9d8bde17dc5534e9b88060de274ccab1135a28947324e4f9b8638e47458e391c86393c56a4e9189622ada727c5a5067a29ec57085f9108e178c23785e50dae29245238a0f139e274443185bb1c9e39943708af31d2a312457e8e9710d62a4459e810f021a2ce472889151d213a5e57e8af3097e291c50789cf0b761d0c18b880d0a9a15947478e51016604344ec8259152139460068b3912c223f42638cfb0ca6193c7288225190d3a565798a47141e273c3a2875b0eba2bf455b84c319f615ec329864f0d7606b440a881b0f3a3a4e18e8b409d2315cc6bd86b703220772747c5b1095612126e1ce391b863a364498aea9d030c7440d4dc38d4e0ecc6e18e391d023a2e4498afe9d0338e47408e8511262b52744c3df1d0f101c2028b409d0b0cf4741c5a5108d3a0671c86d9112639fe4308e4e9cfb0f6c1b34e7b8db2211a73cc0eb11a6240273bc161166538fe1d081011c7e3562734c8ff11d1394619e86530c9e321c1ee836d1ab202d41d080ea9c9f27445248e6515f1392e2bd84e49c8302a405286ba9b87370c1fe8e411c962a6454a89a713ce2a6c54b864d0b3e17bc33b85c7092e12442e480e901c2154e31a85530c65392e7288e4f1cee2c147258ac90b3a39a2725c59f0cee392a73bcad70cee2b2a73aca2d0032005400b89749ca32c147288abd15ae2b2c739c33d0b3a193442385e31cda1ada728cb051ca22ae42d2833d1c02211a728c59d1c9616747288e69936627cc5158a6d04520e8c7264e51867a16744238e690c9a16747284e4b867a392c4234e71893a00344ac4e6f92ce1442736c46f0a9e171c26b85311cc5380636c8e009cd71fe45674e698db229cc3fc8a749c971b647254e419c72225c7204e67867a211a487c90f02c5154e2f185e50aa606cc4238163067e23444884185835a02f40c281628aa71b742a94e65910a22241fc8b289cc712744a78e619b26131a72fc405121139761a7825e9cb72da42428e598a922212602c1ad02ba05840ee8c050221395e0ee8e5391b2246a2a9c03d0aa6131c00689609c9b0cf4423836b1ab21b6c36e80e901c20f7459c8c871c8f197c722c4990b8d370e7228b051c9a370c45888671539370e6e18e471ca622c44338ad89ca7167c3268e531162219c5714e5591a2259a729ce511162219c5394e51867a0e8c1148c130b8e1264248884719660d9c36e85e30d6e03a407083dd007a02a45994e4d9c8a393c7268a990cee2a5a726c33d1c99393e55d867715713936723859f108e393433b8ad69c9b1b6433b8e4b95b239263fc8ada9c8f22c44338acc9c8b3904721ce391125390671c8b0515d62b844e78a0f148e29ec5528ac715aa08a42d2864d07460cf42e38847093212442e483670c6a1b7405b81871c7f0f74599490f921e2c5258cc6dd163138f635c8bdf0cbe2d0271dc3a30736299271cce390d021a2c5644e3995c219dc56a455d8aba159c2814e378af215cc5a04e358bca29740838a8a9c6738cc53283a7149938ce1cf839d149538c6545879f150d38ae1d3804904ed388e570865115a9384e575874f14f507de0e381f69c230c4c18b821a9c0f159c2b184849bff024c04b86a88b3315742cc4ded95b619445674ddd9bba378e57c879f15d537860e6817c9bbb2be46e28aea9baf024404686ac9ba30b4c51a4dcd9aca1e7c3834dcb93ae26146e2c6d90e0d362e6c58af50f3e2b9a6b7c0311add18465318ae114f62adc308857b009213926dfc56b101e1aae04c86ac8d4f1aac04d86a69b77025c04986ac9b5316c4378885c9b4b074408e4d9f9b3e183c30a8a569b3f2aac3098a509b2f07440914d8f8156015a6c5c7990f522b926bfc00f00220d5a6a1cad70ca22b2a693ca55020e2a0a61fc5f90c02295a4fac9f517ab0f8443a4a118bf22772506c9750ca22772504c3570082010c1c44a0580ea05f24fcc20d13f128061148b9093eb27d443949fd8dca16bc2558521090927e6172823693eb2a643288a968e6b218c39a49f1918630fa4f4c7471a4d00864e4802093cb26c44f449e1934a27924e6c9cd13c127764dc89dc93b327444ec49d7938a275a4c6c9ad131926264ce8988930f27044c34985937a26124c1c9a1130525f64d4897c92eb)) (q (ReplayFast.packedGroup 6 0xe8c55d833d0366397c073860d1ebe3b041b4836b07b608a456b88c115ba1d54659885f145e26dc4fb888d0f2a225440a85511ed1397e0d98a6f157617cc7af8ec11cbe3dbc44a4f718dba1b6c29d8b329edf29bc51789b713ee230456e87550d263da67ab8f690a662cfa72fca6f15763d7c7608b49112a28bc4db89f70d26361e2028403080e3d5c72f8d8711ea2cfc005895f0b3a179c2e38493098d3db642f87c511193dae1ef8e1a9ed33d5c40a853b167d3d9e10f836a9ecb1f143954c89867a0f7c6444f63809613927b0c0a9014a1af27afc3a31dd13d7646089c89eb729844608a5e9eb30f8c43a82d5077d3d5e2038405162915be2b784c309c93d5635c86b703ba14d47294e9b86863a6a1dec61b1e4d06ce1de81b31eaa388c6394f5583660ef47aa83a31e5937ee3308dfa9e5b06cc1de8f2d1eab29bc7898a6c9e5b06cc1de8f2d1e9b3d3456483e1067a31cc7a9c3c10c56225a5f4c6e317d13d367508ac9080a101c51789b713ee0ecc4fa8c730a76197459f8b151e7f1a3c4494f2d83660ef47968f13136628ac79f4f2d9e2628ac4f989b31e593c4e3288c7283673d3453d83a31e263d3456385af14f62b8431383bd1ea606ae63983e1067a0da406c8ea1158e3b6457588631c4e291c4e786650bb2177447485ed096223fc1e08ab71e3a02dc0d981ab01d601240994f539e263d3456385af14f62b8423683bc9ea306e40d781329e9f06d478e446d87c231cc71388750cca0f845638ed915d6218c19e8a47141e273c6ac8ea106d2087c47488ed01b223fc49985d90bba17b424384b1156e1d647a780eb1e4a0124271846f08d93d3e05b80bb0786211c1808f329e9b3c4c31383bd183629bc1d18f469e970cf41f08c7310ea14ec7508e211e9319bc46c89769e8f0f8451789b7067a31cc43a8e1b1e8b14ec33789791d4201927a1c01713053d0660c89a29cd339a40754f3f867a0f846398e270782225c33286871e3915d633285749e7b17a42f180c102213cee05a85a90bc93cde59f8f3716293ce6176818307f53cde3428e3d1806199472b86ba9e6b246c0ee4f338efa0ac24d5c027004a26ac0984f3189621c9a797c863014602a41b480d90bba121c2588a230eb2139a796cc730cca389c20284071d423cae59f8f2997be2c52793c86309621752792cd591d423c8e10f8b329e4316a405e85e49e3f12ac2ea4f1d867a3a841b488d9016e244c0b24f1b9d422cfa789c3bd1e263b245704f1989262ada789cf1311293c5e074836c9e273c4c1de4f158d26224a789cf131d9229ba789c405080e189c76489f7136e28bc778c3a3067a0f8463988751d82356477483690a76087c07085bf190e23a44688847121a23dc36f81651da70ac41e14ec98cc231ca71ec6851de1361e6b18d871629370e4308885111216bc7648d849b0f321c24688cc919f2c04423870b0692233a580c6dd0db623321decdc3077a2b8456f89b914622c0455d85af10c23b4a58cc5370b952c065378ae1146226e46e48ad704520cf41d18ed907b60dac07080e714ae22543a785bb145e26dc4fb83fd080e100c2028a850756115c18d826f047e0e2407d8b050b3a17942f388470d2611bc58c43bd96020ef453c8aff1c7a361c5304f118b42168c4664efb8dca1c926c3c0e70742272c5218a0b067a3a846c3836a9dd708441624e3d94f20e8c71e4e5f880e397a71eca791396290c5058eeb1ab2272c52186051d42282c0928eeb112a10142038ee91c7a1a1458a8ec31ac6321c46e8ef908062a3c1d583fd067a0f6c2ce884708ae081418d826d0b8e124c0264eeb9d42361e10f8efa877b2c041de8a7b1492291c50789cf13a20e8c77b8d869c9b0d3c1a889d8877b39347888e3b17ae18141ca83fd077a2124427838d01f630c63408cda877b10142038a191342372453889df133e285c19e8c310fae221453b879516521d1c53a86d9108e236c3848b7b102a224c2de85c106c23bac1de86b5033238da788c3a31c993c2635984e09de7125c2e54e4d867a39347848bb11dd23a841b580e71e223c147838895080e10143408e3d8c0a3bcc0ee8e3c9e230cf45d8874f1e1e3bdc01b803b04e53c3e05180a704ed3c360ad86449e17125c3a885c710822e2a784c0290452087c1128f051e0e3bea77cc6051df13c1e4c789d51b9227ea782c997014237245194f038b8e3c0623488469c9b285c50c899f1342277c6e4860514e23c042ce8e4c9e0328644d08dc914e2277c4cf8a171dd6088c77d4eff8b9217346308499190d3bf66b18b15190e3b0c24c85cc9df718147748893112a1a1c34284051df3358c47a8b15190e3b0c2468b4911a13bde302833d04521d3c75f8e4c9693168c5a4448d8b4212342e34ef590be2222779c915122e358c7618ef198061ada777c4970e1d09ae40a826b10313bb640b8815063a38da775c9a1143208ac6e48a709dd30cf41ef8ee781d20da2580cdc31602306c57f4ee5838e116a771c019002a010a770c04904e93b7e3c1852f0f0d3b7637287c90e553b6e02484e69d9b1b8c3ad872496032c044e88a4914f62b1c43083a311120f6c76c8d879b922baa580cb0114d626bc51389ef0746361c42f8abd0e9e3b641ed83df07ba224c3438685112a10141da8b15167e3b345608ed515861efc4454ed58f5615e440a4ecd8db2) (ReplayFast.packedGroup 6 0x2ce42608f3c82bf066457f8a7b03c2057c7d7864f0c222baa327c19914f62bf4570864f14c61f6c71c464f83322bf40cc8ae114f61d543098e91024a3ebc33a88610bba3df43228e3882bf07840cc8a7b07462bfc570833d02be193c57582291db20dac1ef86110b76283c4e7859b108e1b6c36e85f91e7639e2327c19915c229ec57e8a630fb60e8c76085f903322b5453d8ae115fa291c50789cf067a169472f88470bca178c2378e530c9e23a464f8f6d07b60da479d8f24993f11bc36b8a0f139e2be43708e9511a22bcc74b810d10d62a423edc3a31492274419e8e51164a1f643ed807901e63ef42f68c9e9ca316bc43083db176a0da42598e3f81b2177264fc5af0eaa218452489d1164a1e543ec87db00f203cc0f78fbd0bba069c30d848709561c540b88ab713b215ec27084e7103a12fc1338af317b232dc548415f833229ec1d18afd0b762bfc5238a0f139e2b8419e861302be2bac114836b01b206fc64f8ad48c230e8c19e822906d603643084c9f81b60cf42d285e3108e179436d86dd1ca106fe2d7861082bf0664570861314f60e8c57e875515fe218419e81b31d22057c1ed888106ce0da410e80d90e56215c2ee415f83322b8453d8afd0eaa0e8c30981e11d822bfc19e8c9f1c7e057c0ec8105037d38fe64489cf148e3a444308a0f067a3db457c8ea90b4a3b4442385e5043a1b8471f879b1dd93b462d285e3108e179436b8e950e51327e5708a7b0eaa184c748812515fe21841d18ad50b5e17542ee8f6d164a03647be87d906d62eec324821d0ac61494373872915e61d7431241e1833229ec1d18afd0eaa2bfc570833d03c2327c76c836706d22bac06c8ed1090e12c455b860f0af6139c134881a9da33ebc757c8610bb93a4624384b11f322ada64fc19915fa078453d87551d822bfc57083db07be06f45238a0f139e2c943ca8eec8c23218464f8f8883c3066453d83a315fe218450789cf15c20cf40f08ed906d22bac06c861119f62adc2588e9114c6186c2ef4e919d821d541d1861319121ae435b81d9025a38dc18182fd04e918460cc8a7b07460cf40f08367043e3b6457583691d8216ec52389cf15c23dac3088e910c9e23a447688ff126603ac2d680b7108e0f0c31c83010efe0ac2748ca7b0eaa3eca308ca7b07463dac19e836901b20d9c10e8ec10eaa2bfc4308a47141e273c57081250c26036c748864f1e4a16ac754884715f21b5c23787c50e4a2bcc3ae86109d232bfc43085bb148e273c56a8ed10b5e14dc29985dd1db63a420f0c19914f60e8c57f8ae1067a0edc7da8a6303c233ec55b861b1d5e2bac7db8ad50b4a18d2757c86104520dac06c8fbd15aa18d42cd8eae9f7b21847ddc5af0bb13ede2d78f2683c306647da83df07b629ec1d187551d8216ec57f8a47141e273c57081e115f23db45928aeb0f2a08a476a8f89102a1c24474857b0db618b64a9849a83c30ed41db83df067a07843278fb71d5223a431688e1124e211c370877b11a23bb440a8085080206e42bd8247018a01341b2827283c30784768852d0f093ed61ef8a7b07461d547608aff10c2291c50789cf15c2184c7da86b919f61adc0ec8ab71c6e0c0c17e8eed04de1e5410e822915d612c43958fb98dc62bca7dacae1076a0edc1ef83db14f61d547608aff0b76291c4e7833d1f6a193c47489531f722bac1148b250f2a20542bd8d909f73291c4e7864f11d2283c7b68af91d523edc31688470dc21dec4688eed01b606e40624fb78c7221043c34fb587be1d547608fb38b76291c4e781e11da23cce2998814840f081c7994f4f91da24cc1f0833d1e9d3ec6190881c9f4b0e8462a4f4f97223d3c7d24faf8b5e38e27d6c5a70bc53eae18f87b1102d3ea6013802906d93e9e23885109c6f02a471b4fa58786087c1584fa381f6336a7d0c59d0bc53e7e23784c688e715ec35d847303b93c6e1d08c891e353e7628287230a02151c7cdc55b0b2d3e662bd8eda9f2f37843244f8187b60da27a6cf810c853d1e4668f568333066460d89f7136e28bc53783a31e9a189c7a38abb112a101c2028ef09e8f16ec1d186271e8d3e5639589f90f253e4e7618e52981713542bd8d8f0c3e302c35d4f919d7616f42bc86b69f1717342e5865f1d753e1e2db835110b93de63ad86e30f9e1c9272fc6531f0d394e35c86b7035a07742bc8e529ca3049c6bd8e508cdb17dc239c57b19f6064435d41e18a763b420ccc1b31cbe306c56f8a6f11263e2c71c8a6f0cea2b7c52b83a3067a0ecc7608f730c362aac44a87590d261a542d7867515be19140ad86430a0e189c1d18861146226e451789b713ee16ec19e84051eae23ac496891b1182078456e8f7915b63e3c3368b3f07be06641b380d901be087c2ee88cd090e169c36f84c108e53e3e2bb879b10293de62d786430a321e247bc4f8b8cea3e2c71c4f8d869e1bcc42e4f8b824a21842d786451efa17642ee84871f122b5c25886249f130e8c76c874f1dae0f6c64e4f8782ba18d27c2c6350a5a18e27c1cf7d0c913e060e686489eff0774475891a9efb067406480f49ef717e47204f79976a2c927bbc86315d1392e01e80371c9627aa7bac8c115193dce43085af1aba17542ec8bbb0c8603640ce80c902fa11dc2a08369013602341ed852516522c927b7c0eb06d53dae19e8f6a9cbf306c56f889314de)))) (q (q (q (ReplayFast.packedGroup 6 0x1d5463988751d2e0d9c76287af0f32087c44a8f6b067a0f847d48b19190e3d3c47b862b1da53f6e3588a07138e28fc76088951e8b31cc1f088750a760e8c7b58407080a3a1c3478ef11e893ed62378b389f6731cc74b866b0cd23a1a7c9c5f31f413e267b58c729ee716745354f0787b63562782c47d0ac2133a744c6e111a1251e1148c80837f06fc53c810b11861ac444989df1342267c50c8a1714f20cf41d986950d261a2c5368dc91b8629c4535859d0be6211c7628b15125a2c040708b490b96126437f8f170ce106fe4a38d8f1f66042c7b98f93021606fc4494d878f2a3b5a5e2c037007627ec1148272963302a4053881a936b1f645e241bf87463b0419e8bb10eaa19d41d986930d163f8c7828fe7037e3c1c6c385fd112a3e3c4da8dc31f12335c58c49b587462b2c4f98e891db106fe1d187551fce1a2c760833d176200bc4c789ad137a26d42fe81bf1f6a3f6c4d84d8787461d547828fe70cea1a2c7f183b31e0e3f746c34fe79e1e08a45194d878bfa1a4c1d18ec10eaa22547c48fe716333ba4349833d176227ec58c8d869f130e8c44a83fd16421d5455e8a811db23e241ed8feb94a63fa60fa83ab08b13f9e76c849707b63b5c3ca888a9fbb370c7588ace9e0f1a2c1d1833d076627ac5118aa9155a370c1148aa706d6039c7ee4f058cea3f8c1d1833d17621d5437b885f1e0a3c1c6e48885135a1e542fe88151f6a15b44ce81f50da13f960fa86190d9d3f8e05680b10da13f860d681de9f9b217c7e68fd98dca1f1401880330e553f0e01780330bbe26c27c8c0ad01621b527b9cafb1f86224a4a3cfb311263f640858f91128e042a59dc59f067a03840b080c4928f0e8c19e8bb10eaa19d426a86b10d261a2c7b9859d0be6211c4a382291f9e1b6c36e8f0f16763f7e01e80390bcd251e1d1833d0b3a211c77485f30d16251c7828f071fbb0e8c760833d17621d547edcd871129251e2ce80e718ca172c2348537093a19c44a389769ee70e8c760833d17621d541d98fdb1ee6289c4f78abd1db20f6c1ef888b0f2a225476b88151f9314c47434f7390c2185c7b986cb136a28b42c58fc89fb73f6c51489b11b913f6e30b8f73187a26d451689f09fb33f0c57d4fd7809a3f5613b827305f60c8a7e1c3a31392290451f89c7140e0cf41d9868b1f862b446e18dc915862b9c114874f1db20f6c44588470f2a1b6c36e8ed709322cea7e9c6390c6605840ae8fd18caa2cca78bc33d07be3c5a59dc33d1d423ba41b58b3b190d3f3e24c87ab1dad3f365ce83f913e13f2e1ed84589f932ed44444f898742322419e8bb11d4208a4787836b01ce27bc7ab8f891d0d2c664fd8abd1466039c632859d16323a1a7e1c9c9148216742d28ac31b862b427d9c10b1f663f0a7e3c4930caa171a7e1cd8f11862bec7c9cab511263f0c1d18ea115f61d547c988949f8b18642d786430d9a147c28c85949f2729840fa86751396290c505833d07fa100c6c38a8f158a0eac30c81590d9a03642b68f9306d13f0e1d187551396290c50586151f693f0648d81de9f7f300c2ab84e49f6b32247508693112a3a1c2bb88150a723b6a7d9c10b1f66224a7b9c6171ee53ece4618afb1f233e4444a4faf81ce35027ccc0e70b953e467c88403151e29841d5861d03ea0ff476087550746272c5218a0b0cea1a2c5698d87158a3edc3668ae90ada3b647c9c81b07b60c6c22a4d878d263ba42f98f691692361a7c8cec10eaa0e8c4e58a4314160cf464486931eae3da47438f8915d218043458ad318ca2b147c5c6171f6d3e2611487ab06d61c2406d8b009e7b3a5c7848c871e3319943d788729e13199c1f288769def254c4744ed1863e2072763cd830aea321a74bc3e31d2b1ec443a4e9185be21d273cc4b110c61c8a728c7a710e92fa625888631d4511b62ea81b388ee150425b41ab8eba2fa2085c19914f6042c6398ae107463b245638e230ca216bc23681aa82bf2384474410b833229ec5238a0f139e2b841d1815f158e042c77b8aea8217066457f81b31182042a605c59d158d042e0cc8aff02be042c5708c0b158d32be2bc85391029302e57f8a7b15fa1d5442f86051ebe3b041d18a47141e273c19e8e511cf22be465780e11816167442385c70dae1b8436f848711a22bcc39188e90eba3c62657c85f195e0da273cc85f0c0a0e8c5248a47141e273c4e8833d0dca3db41ed8bb506ce0da4294821d01c23aec792872b108e11bc24384af0b8e3c2455b4e5195fa217c53d8a47141e273c19e87950f8a2be472880e701c2302c2ce88470dc21b7c46688d1122e23a42bc8e5f8d7a06c40ee4c0b8b7e34746054e5195fa291c50789cf06d608747c584871ca2172475d8493156e3b1c5794e518d662052085c199036623040854c9f8dbe211a605c65f0fb716fc474864f908e11ce36f88d082172bf45708a7b158e193c531885f0dee18147af8ec1074629245238a0f139e274419e8cdb01f6394c7c9865f122e23a40858af90f8a1b947b683db176a11241b38c0b043a2adc257872a8217254c66d859d067a211c36f86e111a2038408585cb08e61272327c85f0dee18147af8ec10746291c50789cf067a039c7d2836b07b63e2c4608afd0eaa3e44675865f1eda23a457c8953111a211c3ca86df192212720afc19915fe06cc460815e8c2313047d641e191de) (ReplayFast.packedGroup 6 0xe8462a8fb302160784358871d0c02223e797900e8e3b3ecc08588c51f2204940298ba113620f847d9810b10ea1e5438e483d83c20f847d9833d021620f44478fa5080a100c20383fd119e18747a348cf98e6195c19e83e11f52276c5098ef0911f20f40f083e108060ff47d9810b119e223c80588c51879233e41e88cf03c2100c1fe8fb302163a847a3cf1d118a3faa78ec3a307c21014203833d0eb218247608f5f18e621d47d483690cae19a42df85c5108e3fec78e8f4f0efa0f0a750c1e11ce7042c7d988c51f2216441f088750f2a1b540fa899d00a61c72467c83d03c2223e1f0833d1f491c7638e888e907b07841f08fb3021620f47398ea11e8a18641d188ce9e8b402c52c4e7388060ff435888c51e8e39cc30c8ec113b6266c5098f449e8f1ac480785ed0d62185c797c86307420f8419e88751f5232245c883690f2a087410f80db1d9a2abc024875911263efc797859b0b5e3d1a797c759067a0f841b480d918e621d429d8fa91d82218c2ee8f2f090e3a1c01e84e2a01b08745c8483d83c20f8420183fd1f66042c462883d20223a8480650118d62218c807c9af1d823fda38ec8c51f2216443b385050e3a12bc41f833300f207cc36a483d9f66042c46281e107c2100c1fe883d200e403661e900b87463b62803c10b03c23a861f083a1067a1ac45008fa91d422fae4fd8a331e89233e76c8abc907b3ecc08588c503c2100c1fe8beb1ce60e8c19e83e107fa3d2c46788c517220da410e80d91f76176442b8725200207d422d883d0da9400669a8a549fd729fc7f48a509e9700bc01985de9ce73fac5404beb9f862faa447c8c51f2216443b385030daa20fc447856903da0cb41998017046d2fae0858fb3118a3e440928053074207841f083fd067a1ac45c88fa91d420da410e821f01b2036c5f58ff71f7639cc4678ecd1e8f2abc2ff8f4b0d16178c01e84c1098628dc7a34f4b874228ac7a548cf918a3e444674ff7944e27bc7a2cf45112539ce2cd85d897d723142c887670a062fac447cecd107e1c9419685690dca2042222c44517cd091e24385d483c3100c7d98813067a042c44785ed048e0f6c0f08a0b1486272c54783a306ce0da410f80d91ce62b1462a80e114c218740fa83ab1b1e2ad40a7859d01f6336c2f3869309823d1a739cec1074618645308c891ce5347e2598d1e83c322fc1ed85ed0806101c19e83a31d823b645d8836706d2087c7fb8f5f01ce03845cc89fb137a28cc51a8a59176a18740fa85290b1e2ab43688c870cea07827fdc0a90146139c5114ff787b60e8c76c88bf07662e6455e89bd146a370c4f888929f931f3c767c85f1109091e2f6840307fa204c19e82471416290c4e5900107463b046448e73158a039c1b5821f19aa3c547fd4e739396290c50585ed080a100c2038617156a1d640248ecf098623d40458927127a0c8c7394ecf89ca138c6018fc8848f22fc2f6840508060ff4409833d07463b045d88ecf1ebe091c7fb885f13f628cc61e80e718aa0dac1da821f19aa3fec44587950f7e2b9444985550f093b3e45f8ff710c2217c55e82290e9e222c3ca87bf1d9d400e114874f1a4527c63458aca911f3ecc08589f108060ff419e83b30746223c1ed8c55200629145478a61118a015e0fa83ab08ba0bb41fd81a50daa05642c88056a0070cf41d183db18aa3b6420190031733217c5cc5003917e3e4452c900303ea40162c786d4a0072ed4016802f134a26745d7c1f507560562447c3a308060ff419e888f1db2315480088bf187a217c5d74c3d950e3fa452c488f88060ff44479001118a18340738c3d11253fee7438f570a6e3c442e54c3d8cea1b2c367859103ae30bc55a48cf918a233c3e9488f9026100c20283dd048e0ff4447885f137a22fc7c8888b17ba233e0f98ffa848f0e8c19e86f704521d3c5d8836b178a038475e88cf048e211a447c8bf1f22224c33a8baf137a30f45ee888e9fff167c31a4f77818e03d24f8cfb302160e8c44986751eee2b1451489b1187a2f747ff8ed913e22af27ffcac5117e3ff61ed888a9eef0e8c7fe8ed91eee400c57483a3067a0da406c8fdd20093ff633a83a3080a100c20383fd067a0f6c1ef83dd1ffe08a43a7836b01b23ff480088c5200e213436585d70ada16442438ab52013185476d5007867a0dac06c8fbb200b1a2c5694fff87b63ffc1d188130d623ddc7fb8a43148a2ba4800812500a62e8455a8759009218547df88eb0116246c49e81df064604d41b28e2aa00722fc7e18f91189140065478a61118a3fa25d0c59117413ffe50589ef1ffb22fc6104ffb88b620e436a4ff983ea1162123c6dd124a24e4123832304dd3fde45f88889eef21847bb4fb3821606fc7698fb311293ede0fe82d105613ece53b88931f663edc7fc8a6a9f6f277c4cf8a17067a185c30c8a6914961d4c34983a518e63a5c7108f689f6719d453b89df133e285c1f08ff7074a292c349868b14da3edc7d98a6a9f6f07d47db88749f8b1d1c5384fb794ee1ea43cc8a7114ea3edc7e24ff79fee3fe64ef899f142e1a4c7d94ff793be267c50b83e10d6231cc43a8e970f5e3dac7f74ff5840208b2684c21d1a113fce07381309fe303844684fef9e921a3c7434fdb8f522072769c1bf0216224c7698fda9fdb1ea440a4fe38aee20527eec8631f753b4e1f0833d0746)) (q (ReplayFast.packedGroup 6 0xc42d180e10b9617243268975111a20d43ca89bd0e521d1440a86b3112520d637b85c100e201bc1b88891118e4074427888d0fc2168c0098011001e0ce442d85c5021a03141bc815b07fa100c324897d0f1a0f522e0c5c1001e004400988351182273241ac5c1106a23144dc4835a0b621dc41a83e1135120d641a89d120b64174439887705c2413c4de87b311261a1c71e8997131e008c1a689a51c4e2cfc839cde5162941760098011001e216c4278033005e17b4302905ca0d7004c008800f20c71f9c4c3505d8bb6279282dc85b109e3bfe0098011001e19846ae89e4906b22ec2e0d05b106a0e540098011001e0ce442d884f10b2265c4c78033004600c46ae89b120ba2734835872b137a17044d083af13123d1c0738e2106d641a411186691dfd17064de839506721d3c2e0884720e2418c1ca833910e21bf41b350718df621ca2e0c74f067241cc43988770f6a1ecc83887050b820daa838c841132e263c01185cd0e16064c83850739082265c4c780230cd219ac2de87070e161ed4838c221192d41be4de80130022003c4e2879f0db221cc6e5906d8b7a211a835c0130022003c4278859006600c483589bd0e521d6c4c3506b8026004400789cd072a1e5443a8873032e19a419c906913061d3c8315069872a265c4c780130022008c00783af13123d1c0738c8706d6088c6309067908e419637f85caa0c70ce4830ced70452417e2e2836aa0bb213c0098011001e20d444288890f2a1f3c3df901d137a27141d490031305416e42d884f006600bc2f685db0be626c282cc8730b3a1bee42386fb0b8d415e1b587050b9941564e290538db231ea828c1db0d79413e42788590066004c008800f00621cac3ca87cf10e627326b7cd6f1379412636c8e82a08b1a2c4ba483580260044007885b109e00cc01788351e5b17744f2483590aa20d44e88f2d1afe22c43fb87f5104a37dc04f4d7f8832107c6bf4f2d9e5a410e42788849e5b410c42c8033109e00c439589bd106a2744008800f002601bc0368f2d07460e6c4d089e1066a0d3420f83fb08ad3cb60098011001e0ce41b382291e59410e41a89d10022003c0098855109e0f6c44389cd07c225f420c87f7116211643fa81c7013d40f60fa845c906b004c008800f106a0e8c796c9a11d7a410a41ac011001e004c81e88351d7b1d8c4c348358022003c0098339109e21640198031130620d41ed8367045226f439587950f9e21d44e648358022003c0099045207a260c41a833908be075c75e898901ce1834617836b131a08a43b389bc9d7b00440078013208a40f44c1883508ae117c1fe88910b760ce4017802d03ea3cb44be834d134a0de44e080fb0ec2187c0aa4835802600440078339109e21644cb898f0066008c018831b106a1cac4de822906ce0dac13b83db01ce03840748ebd110e27347a388471e8a1b6c5808b3911be321c02686690c123c2a81ec011001e004c19c884f10b200bc0168d6f137a410c4c1822906ce0dac1ed80e7133a413c196903d03ea11640a790490702048a81ec0130022003c448885b00de01c44dc8f2d12fa0d344e0903d0fce15a468c82c7013e14944ba904b0c85413e0098011001e410c448845708be07d40f48f2d12fa105404f87f11381410e0168031208541164278859005a00c43a28d6f137a1d3c822504d8e9e08a4384504b83a607341ea5049805e00b40f581cf029d411e0eb814ea08b2684821c335054d4106083839f06f140fe3228974a07b215442c903b8e861fcc12e50318452265c4c780231f9e40c45c550398db61b7459c50378b46168459850358cea40ce5bc89d0a0631b6c36e8b32a05f22c44e84f9b8a023e6c282502d8f520082815cb490456088c814c0e9204f12642488b32a04b1e543d4872b1379346e2f78d1aa047158c3245021805e00b40f48117029d407e017802d0712053c18b81e9013d4076008800f07e20d5a691c22b1a45406e3e487c700f1406623f855b09a539661f983f51cb201e280bc59d202b17d47cc50138b22140a808c47509a5403e1e982e707b1401e0e086cc85ff0bfc10182aea0031d5440d4ff78dae215c12387069fdf1c247f5c84306cd3efe21483d09f5314ac24d4df3909e37ca7afca31002e00544ee4f4f909a1912598c22316613d1e1f387b510e93d1636e833f108d3c7601e8b3f1ce53bc61f083689d431bb437789d69ce7155c61ec1bd16292fae1bc830306f52e862d384c10bcd233e06d834106d1223e3b5871d80a2140202bc1e11f66042c02b871d07c21ac48058ec113762faa41ec0170032010238ec3e1080a101c19e8c731f521c7441e88cf0cae187478e8a2313d63bc241ec33d07c23ea476086b1107a18647fb483d98e60f8443a853b07463dac19e8fa91d821ac44ed8a131fde224a38ec3e10bda0cf47d48ec107461ac462a888f0c2e3fda02bc1e107c2402c38e8fb302160ecc0f0886f107a23147c883e108060ff45438ba100ae3d125d0d0070e3b1c747d9810b07660784437883d118a100c1fe8ba11ce6363c78e8a7f187a29425d0c71d1f66042c1d981e110de20f4462840307fa39cc6c78ba11d413cbe0fa81589d432a045298c3d875607d422e815905da06941fd4ba190c60f841d188c5067a0da406c85d91fba16cc80081f50d9e05640a883ab1b2d1c760f083e1067a) (ReplayFast.packedGroup 6 0x260c7da897d02f225d450686349f6b265c4c7802307c235644238f3d043e3ed284cc1e907360cec0d4802f005a004c008800f0cee19fc4ba909901f6053c0ea83af02f2260c4d48a011d9226f443189e4a133265c4c7802317d642641bc50979092004c008800f07360cec21181a91122265c4c780230c02041c5f58379212e22c445e88b7117626e44e68021199619fc84cc8eb1ac6252c79e8410a12f19d459e4ef18e96251a6b7c0e71de120d66bf9097106a166c211809b0026004400788b1117a22dc45d89cd0042261c00980710ff227142928d6ea12f004c008800f20f3219c4c348358026004400786a5106935fe6bf8805002600440078986a0ef1064812c3f107a1407e2f686091f8535be6b78c509aff027c0098011001e200c4c34d6f802600440078643141920d62d289748b830c3419b43839a3225d21c0cd6f133a213c42d8d5d1362003c00980110706278441a838113a2170446583ab16f235fc2b5901e919703ec66e45c187022744007801300220e0c4f088350cea2de21c0cd6f133a216c1c089b900260044007838313c20d344d4883510de17044cc806f00da01c444881bf075a40845818d191196224a6b7c84f10b635744d883811372004c008800f070627841a689a9106a0ce41d280e719120dac1b483db05ba223444488b713a235bc6edc4071bb535be007801300220e0c4f0834d13521704010838113723b143ca8d6f131e008c83b43818026004400788350672213c83c89b1204a22241ed8381131242061d28c548703003c00980110706278441a884f204a22143ca9079136235bc2e08021005e00b41d581f5029e03ec1c08cdd08ba19d48405025918620d280ecd9b10350e0e812884f106a0dc480e8383212e274444488c317ae26e284bc83510aa22dc6bf88b0a12b00bc01681f50c3a0542849c5f3196542463af8986a11f14c42998cc0a117065c0c98cb2a0df19dc35b505d81d217221c1c38313a220d4812885507fa22dc458502f8026004400786d913ae1fe44e043838812102c1c14f298b3e33aa1c1c83506e2407442d884f132e263c6ae8889111a26c44618795137240bc1c18f28a05f20d4427888d0f2a004c008800f1ade17040108859006600c44de8729102a15ec83d898c87070e0c6b78339131e008c58088470e12088c7885025a04a2f0c4e85025a04a0dc441a884f203a2222812c8b7106b004c008800f139a409441a89b8a04b003c0098011139a40bc4be907913624094439865712ea41744e8906f1786422a846c40b1629422e0078013002240bc4be9025069a269483c89b110e6195c4ba905d13a2265c43a83e70046065c3348b3f10b6191432181790a3e422a837c0130022003c2e089cd1ade0ce4427885900de00cc03880310fc61cac837508b932e263c04f82f91b02422678a8b14a10f04c47f08134a10b265c011859d020e332c1bc8beb1e3a179a841c107025d4206368831b0ada207282ec8550832416e45e869b116120d6812905b10e50e0e0098011001e20d44f0834d13520e0c4dc905d139a416c639505d8026004400783831372417441a89e121022de46bf86750ad616a42f280fb020226741d5901ea103003c0098011106a27841c1834d135227440cc8987001e004c008883513c20ea41c189b91ade1704010802d0062094c151829d0eca0c6c71689ac9e5b201404f43838026003c0088f2d131220d44f080db07060d344d48339109e0da41ed83e1139a41fe4618888a05f40945ea4f2d80260044007883513c20d344d4885b133201bc036802f005a01c41d581f5204205640a78b030c323cb21c1c00f0026004441a89e1205e2664036806f00e20d341ca83a5133a408458189a910b600bc0168383137207d430c814f1e5b26c407d8b3b119633721c1d02f0bda2664036806f00e2003c0098011106a27841a68395074a26748108b030746268442d802f005a00c4796814f01f60e0c14e85a90bca0ca433a8677013e25d42b2864a9e5b40bc1ca80110026003c41a89e1074a267481083a31342216c4278033005e04fc827809f1e5a40bc2f6899900da01bc038800f0026004441a89e1069a0e541d2899d20422c0c42d8b490c9a25d48118644a09f093c20d8388a05f2664036806f00e2003c0098011106a27841a68395074a26748108b0313520ce442d884f006600bc01685db02aa05644d880fb03ea168c0708a11018a2cec79088cb919625d241ac39b021a20d44dc904f20f226c42f9833906f20ff483c89b10b4640bc4e884030816038406285cb06d60da40c482dd07b62d24427899700260044011800f0a6e321c444890d139a195c0b3502f90aa22c433a85e4906b215419c905d106a0de41fe85a90bca19d4340902ea0fb004c008800f20f71d744c34d6f8026004400785c10042213c42c87450e8e35ba41ad079136220d44e8907b002600440078661116e273283dd05d20f22d244d85079909e216c6ae50779c6e205283ac10d06f120d641a89b9209f004c008800f10b6213c46189cd204a21cc6ae89b101c2195c4ba904f0cea043466e504f909e216c6ae89b10b460ce4322815b021a0312812c0130022003c2e08021109e21640198031204920d61cd80130022003c42d884f006600bc796905d0026004400783711122170435888c7203a008442788590066))) (q (q (ReplayFast.packedGroup 6 0x8c7a3836b06ce0fa42e18b3f190e23a449c890d12a6102c2dc80e701b6058c07f8841209a1c2c3d48467093638ac6cd83228817102c1bc81bb112d170e3d98ed70a6e21ca2dcc5b90b85283605b81628b8721cc67e89c90026004400790b48b7326741cd822906761d3c1b383e907b60dac7a38381132e263c017802d00260044011800f0b8621c482690611dae1b6436e86db13ca14dc4eb8b39167e02d41bc8beb07fa3cdc58a83d107a626e42a682c103ea186404f81c902a111064d2818113a2265c4c780130022008c007844118b642144d685b91372283433086650cce183c77f89e510c626f47a38df91aba3cdc2048bd69abb26e4008800f0026283477f866113ca00cc017884d0bae049431240ff8676263c01188471e8a1b6c59c80ff1be916e662d818113a211044d290970026004400785b90bda3af44de8d970c32218c4c48d5d0b3616bc8228cca9b2f26940c089d10882316c84b85b91d7a26f4842833b0026004400789b10cae25d43119097070201bc019802f005a00440078031075e07d40a781231b2e073c2ce809902f2211c1ec86450c8e1b5c163884d0f1a1caa75ec39b0bda42144d682650676265c4c7802f005a008c3a68f471d7a26c4334866b092e41a459f90c311be267402581f509ce053c60180fb20a93af684289ad07360cec01680130022003c01886191312041c84a837b139208fc19a8ebd054116e684289ad07360cec019802f0026004400790bb131218547108f4b13920cd42dc89bd1e8e42a4861c997131e008c33480e706d6125c643822318c2172a2dcc39b06760e04037802d002200c43b485b90f7a0a843ca823f10ea0ddc1ed83fd07a20c3c1634f4b86760e6c7109095137a3a547a589b118aa21c48484f4b90c63d2a74ac3e71d29425619d839b1c421ea47a390908207102c0818378a1231d4c4cb898f0046224c44a8815037a10242b88577168142160098011001e424484290bb1312425485bc765130d4256019802d0a0212fc85b90950c02179a85dc3af1e5d425607d8107212a267285bc033005e004c008800f0b3616742eb89e4a10b0e6c19d80130022003c2f6861d0c2e26244d88c550cd219ac1f39084a123306c4dc4c5b8882316c01980130022003c018802119fa26f4439879521221c9a62dd0b7137a316c2dc50b7802600440078873216b1e7c846d06b13ad41561bc8beb211916e601980310ed21c9a220c265134a0cec84b818113a2004c008800f139a0fc422089890b7227244608c2113622224445885f0f7e41544de45b9801e004400989cd07e20e6c19d83b30b7242d44dc90b713ca42ec86089750cf62cf2860c861006600bc85fc5af0bb942f633d88970c6a0ff40ad83d2a177218485cc59b1ab942de309839b0676265c01180e718aa0dac16e90b3216e198c32f90b0a16f37e416e8e3d216e237449f90b903b60faa85cc6bd026a15ec02750b7932e263c0118c611ac607ec0fe84091b360c1285ac00f0022004c4e68997131e008c461888910be21844de89b10c1a039c62a836b05ba088c4458795216621042d085a31e22313438388d111be1264474804f031e04d2859c0e70c1a265c0118ceb0b96065c29b90b187d623644a150af8dfe211a2dcc5b90e8e217c4de44418026004400783af212e0fc44d2839b06760e04037802f005a42bc0a781e92162110419483d1058e027c3fd8986a163004484b83f1134a0e04037802d00620a7411f837707fa0f4418782c7013e1fec1314c239182308a857d09707e226941cd833b0702003c07d837907fa0f4c0e48122837f06fc4e84fc3801e004c00889e510c218647e1504188060d0c82050ad8ebe30d2855c66910e5170e2f68033005e004c008800f0b8642a64f290a79e9621342eb4f2f805e00b47975097830227444d48b2113493bfe0098011001e198477f85af13c941e6232850e9f6b0f846d04f558b4a2cf26bfc02f005a10e421a814e986f10f43674835821e17920c0c9a51afe20d483c81808b731d1401980310e8e30da135cc35138106067da839b067609ac4d885b9212e0044009800f142226e4211809b070201b47aa89cd110a22241ed83f106d2039c4ce81e9214642944ba81810cee179442380fb0dae0754454885ca14b1a9432150a3802601c43c485249eab26e40d480130022003c3308ec919d625f47aa86a5214305e43224f558022004c0078a11137225d433b8f54a12f0e0444e9096a13f190c4ba45b9936226e421183810026004400788530b721a9445888b71176273401086611d9231444be89d7213b05e4323909b8f1e0f62135c0130022003c1cd8a1113723ed419d81a9005e00b484d85af12ea19dc59e85e51eaa267407d89cd03d205440a788b70c360ebc4e08885111226b44c187ef0f2a0f6c01083670af609aa84dc33b07022704433909790ba1b5c42350799afe004c008800f084622f43509079116140be35088b09f6b21240098011001e0e6c19d8423035200bc0169097133a07a47da88b10cea1a8435281d11422053c1d789831eaa273442f89bd205e1d3c11490998e120d9c3ca8ffc9eab003c00980111372265c0118a0d1b0621dc43982e11ea93ed60f4839b0676108c448802f005a004c008800f117a22dc45d88a3137228444e68021213217942f180fb021a053c0ea83af02b6) (ReplayFast.packedGroup 6 0x3fc1c080130022003c4e08c531a220e8c4c14b9d8b3a179a4ccc61d1e5d09ae1358863136217cc62980130022003c135885f139a218c4d8838100da266404d8f4b12ea05fc32b8c73173a21da7a5c26b00260044007885f139a266404e901f10c626c4426851f1e9621cc33086430d3226e27a5c011001e004c7a5803300621e543938737130d41a628f903f8ad6190a80fcc5300260044007826b10be2734842802100de2714163879920d126660098011001e26647a580ff203e40fc04f825b130d40fe0078013002209ac43189b110be273432b89750cc226e44e88c53210a213442480ff07021a743228179039226a41c683a91f65407e0088013001e3d2c629826b10be273443189b1109203fc1c08c7310ee25f41ed901f07a60c3c04f8c4b02f2425a4ccc0110026003c135885f139a421401088631362212407f8381133231444eb8801207e027c6258c65131140fe0078013002209ac42f89cd210a00844cc8c510ffe275a4cccf4b18a609ac43189b1001e0044009885f139a213442480ff070200cc03880310cc2195c4dc89750d3626643228643062e15940e4852521460e343fc87270512097a7a5cc53001e09ac43189b1109203fc1c08393071603ec2f98cdb0cea40fc7ec4b03835e06c444b499984d6314c426899900de01b400980710c8a190c58185651e96149281fc0130022003c1358863136217cc42f89cd109a03fc08b81c91312039c791903e98a70ff462980fea10b004c008800f210a261a84ec8271161425e4c4897501ce3c8a842c011001e004c135885f139a00c4019875b0e4e1e5407f908508262f544d450858022003c009826b10be273401880330eb61c9c3de879500de1fcc163906990ea407e0078011002609ac42f89cd07020f6c1f083d112f93f661d5811c97db0c5412f478b862e097a135c26b01fe1e2c20f89d08f173514135c03300622704371872b0f2a30d43ae89ad00260044007875b004203fc4359069130609ac1c0873707160e4c3c580fb074603fc0098011001e407c40a856d0af626e41d588c31312012409981d71b4a1b423c5c9cd0f1600cc01889c10dc62fb23c5c9c1006200cc61a875d135a004c008800f0eb61b8c39580ff20d2260c135838107b642144eb8fd9139a0f844be84130f160f4284ac3ab03ea1152848c1c902394216008800f00261e5401080ff10d60e8c03780710ef21f8c80f8817102a0c6c2bd89b9118642141ed80ff0702004c008800f1fd2116c4c481d7009204d4099836501f609cc11f8392a10b0ff4629c41f18a541a60098011001e41a44c3507d83da1b32834c033006242b27b2c6e51ec941561a385a3108d4116493893a9f87125c62688410b953dc633088769e970e043ff8801213a027a641c1d719053cb632b88769e47167c32b85c89dff10ac1e84ebd81c203125cec3db173937d616083d89bb324841164dcb90063cb26cbc2c108560f626aec10f06f135261128f2298b71a4c26185e298a722544e84b9d87a625f24d2c997131e008c660870f1ee21c2a318c033005e429a2dcc6771679138618983d88883182c6a441818f3e372a07fd097134a06044e8838100de00cc0098011001e00c4220898301fe26f42dc89cd09c21d143aa8727139227043ca87bd0fe61fc4163809f082e376443a44e1802600440078987006226940c089d1212e004c008800f0882260c07f89bd006616e44e68631109a218c4d88c530e4e0cec1cd840b132e263c011875b0eba00844d68e950c12225444983fd0812316c33086690cd63c745ce8b3f10e22c541b48c030b8a138262dce950702265c4c780130022008c007887318a221dc3d789d707b60fa41e983d1167e0b0458a854d0d1e027c0bc897498a70cec1cd840b132e004c0088023001e1e5443988750cc219a432b866b07ce321c4ba8b9d13921ef44cb898f002601c444a8893081219d46b186430a9a14925cec99700462cfc4b78815212219ce601857c8c6300cc0098011001e00c44e08c350dc61d743ad872b135a00843ca8e9510ea0fa4848426b806600c43a2826a8b730cec0098011001e260c07f85b9137a217c1f886310f2a2e744434631937a217c1f886730c622e764608b9c8c6318c44234b9d806600c4393872b0dc641f43ba46318b3626f40098011001e1f144e287811126141c3188675213d19ce4de8381173a27143c188950552314a2dcc9bd10be0fc401980130022003c01886d70e561ca43ca87cf0e8a008440a89c10eba26b42bd907f137103fe1d980130022003c2dc89cd07e203fc4b9896d127e24540078011002608a43a7839b06760dac1b3819307d6018c16c82e104ee413476b8d230db627044eb840b18b626e46ae8e2b092e183c26f81dd0d7a1aec33d86729abb253c46e804d01ce126a62dc0130022003c35887e70042207460184df0af90e0e114898f00463b5c384836b08d21b7459c80db01c23f0c4ce40ff801e004400989cd04521d3c1cd833b131e008c1b5836701fe267462d904d0dba1b6c59c80e113ca3f0c86083831371316e0c9800f0022004c4e68997131e008c3ca82e107d6251447687ab0a72272438588c10dba1b6c4438b3910c203844d840ff87360cec114836b06ce064c205890d0026004400780e701b627940b18861217203fa2dcc2290e9e0e6c19d83b3132e)) (q (ReplayFast.packedGroup 6 0x3c59289cc806709ac4de802d18a603fc0098011001e039c1d489830e9e08a41b5836f1086211419e87090b920b8443890b280631d444d0402f87d2038c1b7402d81fe004c008800f217203fc1c0802f0062274420f838d071601bc04f802d116207446e5402d8026004400788bb117a261c019802d00e21d04401859709fd027e07f803113a2107c008802f00de0e041c5809f13921d843c5409f81fe0e0420f838b04d6204c39b877080df004c0078011070203fc01889d1083e3d2a018c02f00260044007806f216e00c2037c0130022003c4c1826b137a027c010874b00de1ea401784d518a6265c0118cfd10ea065c7a385c3209a3b5c03288430db62564830849a813f004c008800f1306204c037802f18a603fc1c080130022003c21b809f12fa104c1c5823f03c226644dc4437902601bc629826b137a03fc1c080130022003c04f897d08262f2c1c5823f0e9e08a40f0826f13720c6c462811d070b07b422e41e184d626f43a78997004608a42e18f471c4e09bc476893d0646062617e8894813f01bc13589bd18a62802037c0130022003c4e6838513a210dc03789a90062260c0f08894806303fc01680130022003c01890b480df004c008800f070a27440c480ff070201bc2098bcb13220fc41e8838b03920c3c04f8b7108b2115446090ad066d10de1c289d10022003c009802f01fe062421b89b9119620ec20989a9216e042a465c38513a203fc1c0841d071a03ec0e481d1214630c44d8438581fe0e0420f8b79070a07441c644379186314c0c4826b137a0044007801301fe0e0404f841d03da0e2c22c845d07b60fc414289a91db2260a04fc013001e00444c4826b137a00bc62980ff013e185c4d8811d0b3a039c5e585cb13520cf4857836a813f003c01780ff0702232c21b88c301fe106c04f85850d95232e33a8bd3107703fc1c0800f086f04741c64189805e03fc8108385133206221c2c0ff0702107c5bc838b062e42120c4c9b90022003c00980ff070227446bf838d01f64234618897521822792017c26b137a03fc017802d0026004400789ad03121d141c289b1092e330421b89b90c3e20ec330899d139a055407d88cb186240d221bc385136209ac4de80130022003c629818901fe00bc0168f2f03ea27040a780fb119619d44d289cd16f2274484689751ede0f6c1f889a91db210da7b7c8c301fe4084036800f11123dbc4268fe982fa19124d2c26b137a26b462987450b3a26947b789a9067a2e445ea86fd108d3dbe13580ff082623cc7f488c50eed2696437826b137a125c2ce85cb0022003c00980e11982065407f806f00da0f6c1fd8875082623cc3da898304522692797c385136209ac4de89ad092e004c008800f0b3a172c0738988907709ac4de8497132e263c01180e71f8617342e5853b0cc6210481b8b8a8aeb116422a883b118d0e1607f8381070a3cbc2ba80fb1afe0e322bac3851e5e26e407f9021002600440078189135a0e042ba89d1083e0e2c6878f6f12e93cbe30c8f2e9edf3dbc07f86a3013e096c4e04f6f81fe107c13590a88aeb2e8409285bb18a609ac4de8997131e004c0088023001e42344ba90c1139a3d1c318861913721a0471385e51d8e15d446c88450b522ce448082231edd0e160098011001e062413580ff131240c483580fb023a36941c281c92152425c4e850a9916222ec39b876ea147004c008800f212f425c846c5a5215141ae0098011001e16ec629826b137a03fc1c0899700462f2c1c689a907fa107c64489d117a225d45eb90c1139a3d1c1f0887721462f52818c0ff0702003c4e2c38b071e107408e49a1845235044218b8a831303fc01680130022003c01889a1135a0624629826b137a1d3411489c520621c224e2c26b137a08a44d6874d01fe0e040098011001e1e5483589c50f3e273446089c1211a0e341c5823f04b609bc18d827908ba070c04f508d81fe106c20e87f1013d40c613589bd0026004400786d921190e0e3f389d683130994629826b137a1d340098011001e008481889e50452251c1c187950f561ea43d689cd10c243040c48e6f89161b6c3854189801e004c0088975139a263c01190c721920dac1b7884506820cfc0c481970c6a18dc46885551cdd432607f806d00260044007819301c635644ce897d204205fc4c850c7932e008c64388d91286431c0df8366a18f263c011834121870cfc59c41bf801e004400989cd07b60fac44388b7037d0e0e0098011001e09ac4de874d0042314c81889e5045209944cb80230e1e1c2424584951382210c36e836706d6064c86189cd218225d41c18c8705b2431613b84df10390e0e13589bd04521c24421836b0dba263c0118383167226e433b8f3aa187064c1ed8011001e004c13589bd01fe0e044cb898f00de008c1f08f4712fa321c2098bcb167218c41c580db04b6267419b813f08a940c613589bd0e9a125c76b826b137a125c3d68229171621042e580e101d240c285dc56d09fd42e643589869343268485ac2a3215b094c4c350a98d161792853c8450c0d428e3d98f48a13f22cc4585097977625d2614c869185135fe6bf89b89b9700446e5878aa10b15ac04f501f8cc233026bfc0ff07fa107c5eb89d0886f268480f80ff005a00c421b8d7f070a0a7280fc0ff0702004c008800f1e9734444c34c53872a) (ReplayFast.packedGroup 6 0x372e28290190a012e4e45a8b929b93118c7d64dc3811e0234048859b0b5e178c6ddc6771ce9003e0078e58907b003c41e49b5801e26d26dbc00f203536160078eb09aff003c6c24cf9801e3b8a663c00f1b8533160078e64812b003c04a4c83801e36ea049c00f0125010600780409413003c5044097801e025a021c00f0085011600780448fa7003c3e94c49801e37223e1c00f0f852f760078bdc9867003c6244bb5801e30ca5c0c00f17691f5e00787d696df003c5b74b47801e2e0203cc00f00f12ca60078b289667003c5a34b2b8b3a33924dec8df009d0e067c8859d0be6318c05880ad0156023c04680910c3a285407385cb090e2e4c36883811cea19d408085e3137a32f2516ccb30b3a172c29b8463090e130c24b8a39146a2cac5168b9314621984522885f166622241a08f80972702c40568cc6966727544ca885f111222141ed87950f8a0da451e8843067e23444b3850f0f012cae37189d5014226547918659148a217c44483db06d20dbc1a0833f043a234439488e90ebe089450c49c98b7626e4048808d011e39d42d286750bda02c40558623142a039c2f185e5020233144dec0e709aa169463189d5014226543a28ceb0caa19642e58463137a0f6c444885f146a03fc50c8765147126f64ea80a1132a0da41b7833f0e5a39c24dcc091011a023c73a85a50cea2caa4d2c85510b22e4a4d0d02b1965265e42388731c4e119c33286611b711b0e007885510b2010c0228997001e1b0c4de89a110b6213c4b489a51112272427985dd1abe069459489b89393213c4d288890d8626f44d0879510b625a459989c913ba186461e85dd18a7069407a4c3d8a9212da599c85b109e1f546af84b70bb927264c687451383324401049a5801e1b0c4de8985134220c401089a50d7e228c6dd46c3801e26f44c289a110b6213c4b485d5090e1b0c5ee8b290042236c4eb46c3801e268442d884f0baa15244de84b7090e17644c28795008a00fc0d288890d86140c3a28ed713811b0e00789bd130a268404b88370042165c36189a4937b003c04b89a10f8a1f642928969136a216c42789bd1666272425886170bba37fc0ce86489667003c04b89a10f8a1f642928969136a216c42780930bb206740d28649111237fc45a86ae9393003c4d0885510b6213c42c8043008a27242ee8715132d272600789a1137a25a44da884f01e6069444486bf0c4926f600789a10fb21f3c4b489b510aa216c4278859008601144de89870e861c5459949bd801e216c022803f012e3c9c25886170b2e41ec27f49a5801e216c4d0884f012e25a437b89a50b4a25d432286430a861494594819d0bba17644de84b6934b003c37b885b1342213c4b489a513922ca43e584b7166717742ea885b109e0694079819d1112189432288b512ea34d44ec49c986722722598c5430a49269619c89a5139339ec4eb49a5801e215442d8045134a26843ca884f10b2010c4e485d5090e3b5c4c1898713a31d943a149c9801e26843e5885b008a204c19c884f007e025c30d86171312165c1d289bd0bba13fc06c836b0452270685b8982937b003c42a885900860114279899693730bd442d884f0fc2362425685d50bba26c630d80f4935b186c0a849a98a82148a4d2c00f10aa216402180450e8a265a4d0c84f110a2234007843b08920fc4504499d833e05f24ccc2e50589265e3a18986931f18142e449478342116a4a2c39b19f1232e2a88c3c84d7003c135483b8d021ada3a8c8b511091cb624c8491166118c65928db70bb9155e2c8876109fd10de2f385570bc90e0e08285e5036204ba1c0c5e5190604ba135c8c31cc908866c08d6283c3089c1108b3281ff16742e58229006612441b5836f10860d04845870911a20b84474409f843a1cb2038c3a9082623ca036c00f0086010419c833b067a27844be88691aad00ce111833f06d500b620f802387520e22009c33d1cf500460738030801f008c2f9800f002600444f280230bda18c2011c0ff005a008c1d5899c8047004c008800f00662794011826b137a08ac07f89c110d600b462980130022003c1d489830e9e3b044be806d1e8e2732036c0ff08260e04036800f21820fc44c8817f039207041c9823f04de0c6c18f8f5d08b501be41186d08047003c00980110066279413589bd01fe27040168c530752260c3a7822900460d9c6ac884312fa1c243ca806f19361ea4038406f8022004c00789cd07e201ba011cc5300260044007802d01fe09ac4de83a913061d3c114803313ca27044358381132e008c0f0836b01c6036c04f859b10821c24385853908ce2cfc474893912a6126c0248e2b04e60bec19189470f52275c4e686eb037f218442e409f80260044007802d01fe09ac4de83a913061d3c04f89cd10c20e0c3ca8847001e004400989cd07b609ac4de898f00461b7436d88d5128a06fc46088868707003c0098011139a43044ba826b137a08a407f8997131e008c76b87090dba1b6c46a88d1128a23a41f585370a5618dc31983b70cea2f44819409f80260044007802d01fe09ac4de83a913061d3c11489c1132e263c011809f0e121b7436d85c31665027e0078013002209ac04f89bc83c30f6c0098011001e00b407f826b137a0ea44c1874f045200cc4f289c110861c243ca806f013f1ea43cf807187062722037c0110026))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d443d88f1c99cf1e646744cdf8bea3346073813498ab0b7c073836e8ce70e045228cd90cd219ac2dd88c5117a290452490971e2a188c26a8c550ce532f608286950bc919ce1c08a450d62224c34a86730f6221d416c88168ce72754050899500ca2cfc4b88b150ce632ee0c4881a98c70ea46884c55815e02ac3a287551a092d562db8b549727121c3914b0d81a635441a98968945b154440a438191860e023a8d06519d914f62908642870331543a88795016202b436886751f2217b44ea80a1011e02344ca8091172639d429e888910c2217c5148a3519760e045128497189a3d743878cc10c221b7407080e904563f4229ec7510f2a3e4451c853d146a32ec3fc8d25147926e619d83768a7b28e44338751110602340478091172639d42d280b1015a1b4433a8f910bda034403587c50a4e14f430c8a1513723a3c66585e5143a03ec20f8ba913da42d24e4c75f161914f63a887c5147a02340478091172639d405880ad0da21e5433a8f910bda28a44e4861d144a169466e85e30c22318c07d83db13aa02b405580a1132a28b406c80e101d2053c29e83af14323c941f88a208a7b423c2848655092614f24e4c9c9145131b623c885c8ea331547c8875119ce232262aca49187302c40568b9797861b4239dc67518ad1cc62ee8703803a03d2169c34d01a221ac42e8da919a227b2068c2d31452436c51a8731144a125c39d806b21a61c0c66f80d1148a212c36b8b9714821c1c3ca8cb118ad2e5e1698a2921b628d43988a2514721bac51e86d718711cc63818a3900d6436c16990d3016202ac282873109f91cee381806b012228e437586ed0a4a215c05880ad011e023433a86cd0c8636ec518470380d6024451c86eb0dda14943818a31197a31b462a8d5a8e0728e437590db146a1c0c03582d321a628a436b80b1015632b45128b970e121d1439d84fe972f28e43758a3d01a2291486d8a3510961e543cb8b97148132f686d8a3918aa29042f6806b05a6434c51480b10156187c2ce8761197a178a62aca390dd6436c4f48a3497f30e9462a80e717f133be066864485a7437c1694b7387260a241c642d3947a2dcc169848721b628d40688a4510961b5c84b8a491976340c6778cb09a07436c51a88db14812dce03590db05a6433c2438a350dae185c51890df0e061c2c60d8cbb14910b4e42590db10ae177451a85d521be0b4a3f2c0b1015612c427f473d82f60f5a068c0b1015a1f9439e86cd146217e439e8857109601ac0688a290baa436c86790d900d6215c39e884b01a228a42ea90db219e28d424386d70e161c1c3d4879f148228f43758d3f0452340a068c7e5015a02c439e86cd1462198406880d90b9203443f285bb10ae023c04680910b3e39d45ae864481a3034450a87e5015a02c439e86cd1462212c42b85d9145219843028c6481a302b439e884b10ae176451480ab02a22dcc3f280ad01621cf43668a31022a034239ed0db0e7a437e3758a389c0b1ecc4394d0b8cb621ca62ec3e91c0a0dba39ec73d146a1b5c51e870316971e7c384473d946a02bc05580690e8a1d3c51c8a190dde1cf411d82a08fcb21bc36b808d01222d2c68590db146a28e437587e5147a1c0c3cf870918ba1afc35650dd90b221441d4838ca1b302c405587450a061cec51c4d0b969633fe84b8a48969721bc5a58a390fcb01a403586eb0dc61f925a5cd0b19fe2d2a6e8c96f0afd33fe42b884b1ba217545148cff2193023c04680910cc2195c518869b1ce9374642b884b011e023404890c919fe436434d8e750cae28a451c85dd0dd61b8c6e850d990ae212c30f86250bba03bc5b94cff98a228f43728cfea193432486d8a34a19317b433a86d7011e023404887470f521c1c6e4887321b228c434d8617219239d286cc53709aa02844ca86610cce126c4ac8f4700c9342e23d84870dae01ac86d8a35096e342c52090d90e8a1db46788a189a17121c36b87471a15436e3718a38a1b302c405788a3107d435e32b8872a1ab198462850d388f612ea636c85718d943460bd8648a19f11ec25b4c6f815e02b463750cd88f630f2865c65719d5432632b8a2881a317e405680ab011e0234048859d0cc2172406c815101f6048c2f28d0f01a2033433a86451ce9431e3fc8a3ca18317cc5ce50b9815e02ac12983ad054942de3ae8b9e9b530d346d490b590ba16cc4b44f67867e3d9a44cc40911310c16204831d04860c12859cd351ce942be0ac8157018e048a856c3a7009204c26a0c3a31a8142a6435885ca14708a48425097912602c405686750d021b3451850858e16210c1b5507b8a064044282506b8ad21212830c3f9165141563cb8780999318246644bed871e2fb41c6503785861e4a81ac35306aa2782819c87310ee1ebc1f28c86a0630fbc0b981a6a0570c64219809b10193ace2db85b513c116ae2d58eb2a047066c0bf50218692211a487c6390c6606d40c5890ea037222444283f517b940662c886170d95329e3d98ca69f870f841f3840d11f2321a7d6c42311613e0650e8017002a00644f04e93902a3eac40b8f8f0ae23a4a7b7c8c1066a20fa7aec6091f853d2e2c888c50da93cbe01580290e1d3b8e82a834511a13ac603289810f6d399637e8fea9cb316bc8118bba9b4b03446d24dff942a005c00c8015131120ee2bc865f1075271642d88531389) (ReplayFast.packedGroup 6 0x2844ca8d730b3a197c42390f18dbe3c92877c749146a217c5d150d380ce042a637cc6f21a531d65208a250e9231d451a50ed90c612c42ee4e3f88062f626a9c6611ae52e4e39a8795148228943a48a3501a21c8c5c984b114512e4e3a48a3500ce28c406887350cc21e545c98d7299cf0f6c4a24cb586a62172520ca4100ce28c45228ce71969344e2bd87531029339e3a48a3510be344c5d1806714621e546808e3e94831cd48698ce7148222ec6a98a3899cf339c39a50eb81b60daa869c067196a28c285ccb450c8542de4fc83d0a12f1fe465a4c958e9228d43ca87c51929375e434834d08520e2a6e1c01b01e934063a48a350f2a1f3c64ac735148931d63ae8a3898df22dc1f88c6e98d71d5c6484c5f967e232a587c0fb186125a63a48a35015e02ac3af8c468e6b1cd462f8a288e6b28e439a8969144a21bc3f78c950ea62902586c4cf161d1cd68698067149225a45868749146a1d7c05780ad0156023439a90970c4a42e450e8123075e0a9c0a7821d01b20e6c5df473580ce023404886ad10e6019c518808f011a024432887351ce925a65868749146a1d7c43180671462034485b84b10fca186c39484c9142a08741188c6b12d216cc5c88a2106aa43a465a4b0d8e9228d4431806714620344047808d012201ac50c8c750e8a28e43ac8755144a290468087e50fce17b425f84c90a4a21cc6e186511cea190c3248dd7161a43a6433885c98eb31d451c50e785ba0b641374c7590de31d45248c958e9228d44318067146201a403587f90fde1f8c52081ab1929439613484e6a1c703ec870c5f91a1d437e05a80eaa1a72f5451050c98c361762863c24b071542d61298a389f23006c07b4e3f99222902705c33b07011d263a48a3898bf019c62f49e99c16171a46bc57b0e9a20523a4cc75149227a45128e3f0e92235a7b4c0671b8628c2169c6dd05a538fe63a8a4913d228940338a310fde1fe45208a3d1b7715ec6d4c797102932a620f8c4293d331d452487ef148236a43fc80b1015628f44f488db090e14143b28ca89b5331d452487ef1482431c640c7471901368e05780ad0752104c22a4d5b8f2a41326a5c4870e0d34fe16e8b4092af126c4ab893c9a5b14ec29a86bc98eb019c63a4d0584b208f410d4cff9a3239d2618c5ef186133663288c6698af1eb46434c3b854e0a94105823a8ce71efc44242d383f61c22033c06714520b4c512861719fe19cc05680b100ce28a41698a250c2e228c3664ba986760da239ac17b17750e0671f836885a717f433988bd149222540338a29011a023c0488673117a292439a868b1cea16bc34a8693212e186450a86bf118a29041c08a450ea61ac44ea80a107fa2ea4510864317760b4c083839f1bca2e8458a892d187628f462887991f1e21d40cb866e987705ec4ea89950a422c344b481f9058623341e883db119d0b4e51083fd0ce622f45248381148a231452080671452023c0488a1d1876062440b87990f5228f451a886305a6203a61dc9d50142303a5d4c067145216bc1c08a451492290406889d50142023c4ca80910806101474b8a1d1ac640cc7b4819710ea1ea451a88631776352c42e886b101d1cd633988bd18ad19ce05880ad0da219cc34d873a8ce7019c5148f910c2e289430c8a15016202b436886750bda2754050808f011a26540488e750b4a19cc5208753199617942f18611143a04140808a3909861cd411f825314320e9c024827304ea0c7458a821f11991cd60338a291f2202c405686d1012202343578619142a17b40478e750b4a19d41c08673199628744348617144a28e42f280fb00d201ac45787f91a5a0e4c3f18527146a216c39a8ba88ce7023404880b1015a1b4461d86ae80cf16746828da919b229243398d3f0702291430e8a251e2a356c2dd89d5014226546dd866b1b4629043a990c9216a287474a8c8711de434c51084131ac6062444a881b0606019c2f384dd147223cc50c83a304e9019e09280ad0156019c07d8111029e02cc07b4d059b5233645248d0521b7225c86cc1b90bc9434e4ca80a1167e27547438ec5112e1a5458a50b59e2a27540508995216943264ea80a1132a0eac50e90b59b023f466f28e5d9d2a2d026d1c381148a19cc69f861d19b229242dd80b1015e02b446282810cea225c1fe8a3908b6354c6d14dbb99b229246dd86930d2a336452486731b52356c1c08a4513aa02bc050899510e621dc17083db2116321c6b18de51d8a28745108413212936ee66c8c569b53336452485ed212d356e1c08a450cd221cc1c08a450cd21ebc29c8a41118a3e442f68cc09aa319a424985c69a7f336467f4d25815a02ac033815902ae031c07b4d0599b21a545244cd9917a3362681c38d1cba0e22674c5f3198133661c08a4519b230ec5208c5119d133661c08a45016202b486486d098cb03640a74c39a0e21272339c673016202b43688c39149228542fa8381148a43246324c39987219ce50a8cd9073e19cc50e4cd98702291466c86690cd6167450a85f50b7602c40568673143a332c33a86cd0c4613546818871020e10dc35889d50142231445e8a41149232f468282d91bca23d447d88eb11c225c448d857d03be20740998755009d34164ea80a1132a019459f8971162a15f40c488189a07041c2f38ccb07022914050899510ea231419d8a4117d6)) (q (ReplayFast.packedGroup 6 0xea43b19136a2732e044455137973e318a89ac64d0c0d44ce0e9856b063244c600a801913b144be2b581d3225b0c6400b512b8ffa1fec64a51298fe21fcc64a5127924223a2892c799102d448e3fa8a48a24301e425985d4a23f31dc43b4d3d874e34f288ec2eb066d446e30c85d8a233200c4028c94a22f363c0ab46c99b1e05540a786c90c3d445654a8a81157e01c45354ed38d3a3b4a889c3ab17953dbe3b18f6ea223094c435838ea21f195c31b510ba2161912886c5af1776442e32181730a3201e2884c5b5220f16dc4c34b8987e62e224e2c9c50496010a621c25310d6107c0168c43022e2df4591510585ce0b22881c1eb0862045c0ea51018eaa205287fc2310e5135866b08742a1fb1fd400b502f9176214c3fb87f5002e108c81750fb80a613f215fc2bf002d10e621c88af0da143e670882c8a1ef09641258774a1eb26d444650f387de43be1f68078a1a72234866c3f5216b0fcc03c50a7911222141fa89b4a03722cc80d5097917e406a848c413071541be15b83d0a0c31fac3f68014a0ab2b8c3a78a72a09f2ba43a78a7880cf019c830501b80ce406a135c06704d5003e033800e907b019c41e49b580ce26d26dbc0671b6d36160338d849f9b019c7e64d7f80ce35fa663c067198d33160338cc4802f019c00b401580ce005200cc06700311f4e03387d29893019c62447c380ce1f0a6afc0671abd2f760338bdc9867019c6194bb580ce2ed25c0c06717011f5e03387d696fb019c5be4b6f80ce2dba5a3c067168d014e033805280ab019c02a4b7580ce2dd203cc06700f12ca60338b289667019c599503780ce213c1e883d3057605cc03c4b4b8db22d2a7e9c2f104753f3e52483929f87214c7934fbf80ce16d403c85150c853ece03383f507e60f1c03c85190c8d01be410806e9e87019c00c8f42973f019c435838f173e1d0a7d7c42b06260f42478c1d311e13ea63a1831704b93dfe00e801b097601dc11d4f698f260c4c1624eeb80ce005c00a801912f93b8e2b0847d0a45147600f851d058d3b4e033851900f205b43224ebb84623842756c01d023933e60e48cf8906f1b3c41b86cc9cdb074c7364ea187fa2f4274cc3fd176d3a3e0cd86d09ce7213c0b983d6969b1db45a64e6d83961912506c1f50da506de31b8633036e2832729c76d107d38ae33a8fa29bf7044c0494dcd909e21240e881d30719368e1278c429adf09341514d5587fa11722b3c5670119353617883d09a4b1a5444b81b90bd5348e2f7906e9a3f2a6c1148a669a1b21343214d0195421ea454d4cf9819a05f264ac067002a20f263bcdfb1576195c5644b358b42088c59a4c758c8631c62ac853f0b2d31be5a186429813093c1c54bf98632202a5f1c067002e006400a89cc973f073c5ba4b9380a20a9a5a6c0510549292618b806b80ce01aa522cdfb10e529064208e6c93ab09944ea4a3d87423eba51cc8911f6528d63bc8dcc94630e646aa474b90c61d2a514c7a31a452026033819d00f1201e403809d1011154e2d28552944b167c7e94a219c82394a50ec8431dc528661f48fc280af099402b4a158c1a2fe24eac8911da5078601481e08e5b00a4396499980523aea0ccc8910331265619e8d6e92d302947bf48cb937e3ab2464c6d920a91d2e3e88d1e8bef1d2c7e7456f8bee15ba3f2c7591c551d264308e988e7702a44654735807a39ca390c6f3206d1c4e1d4904e8357218c0d5455b88ca3ea2103c34d1f7d046e16a820681a31b9c74740b1861e3baa057c713219902b6106899881571bac75040a18a02156c282409180ce005c00a8019130d023e0669090811b019c5f1406b802e33e2034c6630b91019e5208a250e9228d40338a3101a201a403580a114321dac0468a2910c612c45cf87e50c36265439485ed097e28546808c95043a0e943f18c1b1ed229242ee88b701b23022046c749146a290451280a114321dac05780ab011a0e541cd82a5216a2872046c06714621d2451a8a41144a028450c876b0162291442f86050122023c04680d1015e02b405587210c9a39d439a8a1d0676046c10e82a705421c9439483af047e32542438b45142a0ddc5fc80e707fa0f6c2e5845b0b3622dc39d86428237287419d8749146a2904512885f0b7602b41b5836719da03641ed8a1511120ebc69288b71bde292408d88948e431c8450e873592d228e2390c06714621d2451a8a41144a1dac0588a4510be181406880af01561c8410e82a70e520ebc2438d4d14291c8619d8a41144a02bc05689d506d60d9c50a80d907b60ebc6f78d0d08a902c60338a310c0a1d2451a8a41144a1dac05780ad01561cd4330879501621c8450e833b119228541d782a7054a087411f836b01b22d346f748c98e9228d40738ced0b9a087424387268e4331cc5108c771b4502c60338a310cc231cc5108c7718e1028663a80a1148a2e4c0338a310e6a1e544ca8a290cc209943a48a3501621c9c2438d728163019c5188a41144a1d2451a80b1015601a40488721046e141427f801f1192425c26949d580ce28c48538cec932b29045128749146a034473c40a198ea0e8c1328a41144a1d2451a80d110be31bc51090d3116e028425887291112087478340a18746099486990ef192a28f445b8749146a217c0688a2911120f6c6ac821d0e52121c19e836901c23ba40338a3113aa) (ReplayFast.packedGroup 6 0x166c68291f323d9341642d83191a0a09843c7821aa41b2a548408a4ea3370ff48cd920d0cea074c00b8421241f225c579520d8c8e05b400b808d0622086c42d8642a4170e1c5a191d3225948262f98ac6a3cb007c25c84b50dd21c6c03a85412337466c8e9c1d30396191a8cdc01b002e02340be83110c92216c10d4d05886210bc00b4387890e0e1c8f285af2336474c27984f10962341428f912f0c85341604d809d08660d3c2d7801b0e8a39640be920300e6066c2ec8fbd0592212c4248d051aca482c34c9208a41735941a7801b0d9a48268ee920704960ea4701811d071d481e0cc8aa314ce2a6c8f08a9e9a0b0d3c3b28d04a40b042c54e5203833a05f28e9c3872336479490187170e3615ac2d788e50b5e026c04e84330dd248141a7801b1cb205f403982c923a548161a790a8a407026c1c391e5003e006c25b807502fa396274cc7451d31466e8cd91e4a4030cf45ff51ff94ce3b5c54d51fd95e22ffc54e51fb90ba086c4348260a3cb15948f251f98be6172a8fbc59d157d47d62ce8ac2a3d72c1455f91bd16be172a8f3cac3178e297a8f2c38723ca026c04e91e7086615ac8f551f3970222328f8c59d152947a61a7801f096a43dc8f451eba3d6026c00f801b090e191c321817d0b3601d40cf819b096a13cc27886cd232647be58291eda3a2476a8f5c34f0e361ba404e801f0ff61d7412c84b523d3086c03b82c8a3cf479438d86e9070e027404d801f00361a8c8ec864302fa216c03a8073096a1d743b587ff0592086c20f8260a34f469c55e51e5870e026c5a1801b003e12ec03a817d23c715ac32351d98d46191a7fbc6751d33225c8ee4387813a0d4c7fb91d91cb216bc1e78e990dd21c5c38d87690eb6086c42e838704c1477e6b2870b146a08a453a4e99a3b239641e38b2523be158c3908745090e3fdc3fa8e9923b9477e7fb91d91cb20f1c3fa85af0e8a190c28f91dea3c31e7c82651df964a121c6a291dd9bba2bfa8ecc56b23b1476e57f8ac7237a2b828eccff723b2007c3b384b50a821d6c3b4871b0dd20d4c04e8647079e086c2098260a3b3007c7fb8b430e8a121c25c87610eda1c848ebcd6514e633c457151d594f633c457551d390ba086c1c3886ca3a3306c56c51cf95fe1a0456f51a38d022b628d0cafd0d022b726b2cd6515c53fde1a98ff70dd21c5c38d91a11cb216bc25884b3079e0f1c0b9885d043601e439c82f7065e1dd28d0c56b1fee106400f83fd090e46848d184f309e21d748e6d1b5238f471c8e5caff2393306c56f51c7a38647165eb8ad8a3872b846a98ac6a37b19842e351b18e42201a8d1c71b0dd210641a9801f096a15043908647100e0f3c8cac73704353fde00f91951cb246f4289863f0ab212dc27991b50832465472c83cf078e46f400f8513096e05cc03c84f30a3e2c941a984870e8a468c3b8822f05ee0a1410d91971b16212c8df8ddd1fee46ba8d1c76523462bec57b8ae91de229e28d1c3fd0e8a468c6c587451bba1a048d88a6f04522b5a8e0caf514ee400c57351bda32a39641e38b250b5e106424387210c8646f48cb51bf912637728dec67507fa1d148d151b78bf22b828d1c8971bb9465600f848709762d0c25c80750e4213cc27b91a3109a166c8ca8699236e46ee1f8888ca36f465c58291b7235146e6125821aa36f171c33091a5a34a2b728cac48708322d0c00f84b9097601d427984f72346215c390854506a61d148d08647079e201c39b821b043a46548dac6cb08861b328d9cafb15ee320457451b19bba1c3c8d7c68115ad468e390801b0c86192434c83c7160a46a48d1886f111603dc221843f02b217ee5e385faa347468c8cb51ad90da21728d3c66115ad468e8d191a8a32b46b48ca8b05235a469c8d451ad95ea2b9c8d5c6d90e1546a655e8ac111b62b0a8d1cd8b160a468c8d3d01f234b2b5c46d8adaa347313c56e4f5b9de229aa2fdcf5b14ba236c52c45f58bea294c2fd8aba8beb17bc2fa8a56a343467c28990cd2325467e3218647109a0f1c446519d8aca191a8cdc6a30b5e46662b28642a32f2bec8cacaf711b62ba28c9c88d164a1c5c25d519187ea01e28c7c69d038a1b32277c4ef0a8a12d28c6c39507360e3c7c05167812e204c26a85bb0d6225944a68627112619d48b391890f5226128b3cbbb0b5e218c7ee9167231707d47be5189902e205443a88730aee065c8c3c2d91e9146162998f48a307073c0e483d8a30307240668122a2ff2bc432b8acca2fb01d403b83fa941b2314506517b8ece39e229ec5b50a7945e61ff8401162945de1a9917587c22a92898c017226140164629004a2e71ea43845171865245be20d845ca2db0cd43b182a4966b2e2c5a485cd166a171a8b5c5af1cb22d1432451698b5e218c4448ecf0f8a26d40cf81a51cb219245a285dca2cf1b342ea85450b29309e2c88c26a2cb014430e8158a2c7185c79351418dc609348a04e7784622dfa0aec15d1ced45861a8834f0d85457e7138e951dd945767c38092a2b729bc3aa8adca2b30d3c0495157921a058a8aac3ab0711454e5768dfd15dd454602a829ca29f093c1c4413b8bba04ec2ea4b238eca1324591514d875a452e2189149822e0e228a3c79917a94516306860914a144ce8979132a28729243a149c98dc627228a0c75f0e8544fe1d49110a27b104c1e9513b84a6))) (q (q (ReplayFast.packedGroup 6 0x19140d9920309e61762453cd29154910ee5a191d3063240fc21acb43140a006432484bb10ae0e1e03b8f6886170c541c387170e3610d4185843b1d9e22341e383f307ea45ac03c8541095e12a48cf88a722e910ee18a8387086a1c4438b83fd087612ac2d7916b245a05ec1e6885d115a2ede5db89d888770c541c3871b086a0c2c8c783fd083210ec33a92151d32493c2da80190952192434c83cf078e05cc03c82f70666484a927c89713b148b65aa8e990c850c2e04e8311061648745a288a10c9202541e381730952490a90ac0150ac622828bad2471142025c4c390d18eb62032450c5b721a110ee5aa8e990c8616d444a89d8886b0e1c38b84351d9e10ec446443591420ff421a924f0cea45d221ac387086a22841fe875b24a248548c7922d0865494645083870ed2463c1fe841b249e19d444b8aa522621a64085524f8bf610d2926c89515e50a3643b86610519483e51c8a9c886b22848c78435086602745a28315243a0e1c1fe86430cea483c8ba4bff954a2ffc57f5213912e47368e68afea41f19d43ad920ea39b2be45638afd21aa2b8221ac8a1231e0e1c1fe8487083610d4429886b239a484c3b587672499484e923864902b619d444b8aa524022bfa8e6d1cd0c8510d645083fd086a19d49099175a2ea3a2a920cb050d32006400a85f313c945d6920889722e949361fe91c70d32492e8988a391dd5484e1c38717114210d418a87110ece1da43ad9109248e19d420d918f07fa217419c83510c92056c0be8075096a006434c810b24262a8a21ac315086a216c2da85b712fa27944e6804300820f8419e838f21020eac4c44435870e1c4438b8315086947361fe8487168a156492384f3239947f68fe8aa2986f17f42f98aa6887f10fc61b52478a8211dc25a524595462bfc8fec9d514f12ffe57c914715f922861c3831507fa107c45085af22d6056c5ff88671ad647f25ffc41f070e1c4438b831510ba034c1ab48a18842107c8c787110e2e0ff42439247248a219c45688a10c8619145a2854108ee15640ad84b509e61b2c5828af115b2407c54a8d6b17fd491e2cd85b50b6e488c74c89cd007e01044f284870be6491c34d9249a37a3d7a923c4870c8e480c0be8075033612d427984f10eba054436691eaa48b463c24384350d46354e34d8019002a2f8c7af8d5313c9490e17b8078a48321d444b922e935726ac4cd5239953e1e64550522f95f21e6457e5207a3e22cf452751c5939a27948de89dca31f026c5a291d29907042c552443590ba191432180d31d310e1e21a85af070e0c548b5817b1d32190c1e38b2524160ff42438c830e8a10ac9128019231d3a665a28477012d0e1e21a838710c22c9421d8884870f10d474c9207070e16bc8e29239245e2d142ac91b4a38b0ff42438745238a16bc2438ff70c8606cc3b2810aa47f042c7fb522f8b5e190a903c43524163a64903922f086548f61cd8368a4772a3c5188a60a46f0e6c5485207a40e3a6421a920b07fa106c91b86750d32225c8985237886a481c46285af203248d2903ce99086a0ff42438c83090e1d148ee92371aca481a91cc4f32469481e2d78643240e1db40d952378b5e1d8491ac1b30c8548ce54f8a9b1a3e46aa918cbd5154148be91783878cea0e1a917c435245b16bc04e90b8a4570f6c90d522988ea133a910c0cd023947563cf90029d3322bc74c519b890e3fdc8cb8d8b17a93fde54f8a9b11b62a8274cc4350bf716bc221c643087b15945a24435887a2d0c74c8ff710de121c8cd91a908260fc421a88c308862234426864916ba460458285fb02a613cc30f519b887a2d0c74c919f1fee229c33a83fd090e483c1fe87450ec6225c5758af90db247527fbc885111621348cd4e999d3210f418a8ff6a43f00540104ff7a43e2d0c1fe84870e8a48a424387451fee4882914cff716aa190c2da922793ae261446d8020a4432d0c243874516aa190c2da84b9139a275c4c287611469487e5a191d3090e1d149128019002a463e5f1818193ae06044c24e99887a2d0c8e9831507fa121c04e842b243a192432183c70cea3a64445921f231d3a662438c838cea3a6221ecb4323a60c5418c8c83244210cc21e8a05207f488c81f4435887e10d444552219686474c9128a050c92191c42688a71109320e5a191d307fa121c3a29221086610f450292231fee190a21ed12d16861924323885310b616d42db84b90082320c02184f3087a0e3a910cb43244a281491052258d46190c911c5b50b6e025a910c8af0c8d281600c8015140a12ea90fc8bf0d5910f621f843ca40703249014b6196c2362c3838abd189e2b5a90ec5b50b6e025221ec43d0da92d865748af716c22bea90dcd8b10e947168e291dca4332ac43048ac0a42f12e425e801d140944b6278854509790e1e1fe84871d310c561c38315241644b290ac675241d484e44b8bff1549482e0e981cb177547966c591e515d134161f08a9a862b0e1c00f8d0524161ba438d91ed062a005c0bc81d30c8e2d1428c84b50eba1d9c407431586a60c54908c2bd043547b6215842d002d479657b879715f5466e1e38648a31f225c7cbcaeb15f2236c57e4d05803e006c68288570e2212ec5a180751f2e190a682c38723ca13c4279848724161c5c38d875d0ed612bc8cd8b450632005c8c781d30632005c0e58645160a) (ReplayFast.packedGroup 6 0x38045628f9914c1380690992bf234e3804925c66115b147fe3a287f90eca47fa8f1c17d23c60afa803d2b124961a7491a864509e613c4803524ba2ea4ac496592b50cea492c94652d186261e4a925d17525624b2c95a8699088e4acc3fe924aa56b111c8ba92b125960c2c2438745246a4a1c321864509e613c428f851916861b34694819b08a2113c2298849109e01e467c927f071a0ad417b87fd043a4ad2967c39b074a293295acaf3112a4a2495a92cd95362c8454352cb8d362c9c91a864509e613c436681c10336200493f52c98bb2213c06b52c5a58a2bca963cd1515414b1654e8d1515114b0e117829ca5832b145e38a60a57f484c8d387071a0221c41e152bd8132203a95dc2b904354ae60bb8092a56b4ad43874217865e085c117821305ee112414e515986a24562958d17525624acc22392b795c62bc454e8fb515dd4ad63d48aeea5671d943fd81b3096e48d432480750ffa073493f52b1a2ea111c24387710ff21d148ffd245021634048ff52af8dd61fec25d8b4300ee1e4c7a682bf1ed14ab632386cd038205f241ed2a910794aae5ea8a9ea553093c1c58393075a4882945c84f10924a2a953d1e510ea465a8d4d1e5090e2d0c321869b160a46a48cb91a70e0e37144208ac1237a2b6a952c6752337224c7cb5175a336111e223917510ae16bc25d84b9168601dc3b0876d0f26209c7b487e90fd60afc902869d250d4a860f68f4aa53b2a9493b8afea5071bcc15c8792a2eb111c8ba92690eda01d42a09283246945d68ba844725221d8494e92a0a54707240bb83930422024a950c7ed0fd6024294ec827253a19d434e929f8216224c552529da50e4a660859260a527190c94a8648a5231f9c3b952838c9207348308de0a2eb1fa42234c6f87c2402a223c4870e8a31bc223884d0b5e16dc25d84b9225a2d0c279876d0fae01d49489174a3bb224c8ee5233871a0e2c0208255192945d6323817d03821b348ba444798de0c2c2438745250649f494984f309e21d843b6929709762d0c03a86491bc233e40ad80d3253222fc36a8885111621241ed8447071a2bcc71d9232a537100c5405233a46635646c68a870452299294cd29318de1db42438745021648ca94bd16b1f7a4a560e69202a5274a0c61984b8a4fb190c5a1886124f94a0e63787452506121c948cbc323b94a3e2fe8a50a51b224c579528b84b60e4a41ec015107a01ac1c952899546100c547528398de48d43b69283118a4a1e27984f10d954a16539805715394a0e3a29174a50333e45b94c6f8616121c3a28c6f109a214c84e8cb1250131be1858c6f19622124430909d0fee2d0c35286a3140a1922637c30b090e1d1463792818fee060635186a5030131be637909d109249f293fc01502f949f63218d2901362d1293dc7f7002d49e619e927787c20f0a93ac17d0fee0052939c229235549c646d8ac0a35333a48d4526f87362a1a936c34d215149ae41582f6a4d31da43b684b6a4cf0d4c11c5265839e3252931ca8b0f322a32930ca9924bf306c552523998e648e4439525d8b3a2b128cfc095233d496e54a8a39158d494e5ff8a3924a5496619e9080a4a72a5454985f124a5433e04d90cea4af041c5275255960a042c929ca9523e2171a928c21b01292ed645b8bb4a49318042f98a52a3d731444eb4db587c22a52091c01b024605448f591f50b3a36d2920caa315be2a3c60b8afea42721cc6398d00a417340443942878572005c3798286a2eb042c54f8a9b1546347c5a550cf813a10ca0c0cbe30032005c00a8180a07f0d3c1a88096976f17e456f443b8ad600621e7ccc115790c566748ac486170ff418a830b0876433c38b871b06320f3c255920b207e45d490a8bb6a2eb40fc2d7831916aa44345dd809705760f1c1e682f7180e20ac399880ea07f22bc2d78bbb079a22ac60343cf879e074c18c903f062a49021e7c30b219e0c6421d83150a7a2d541e79175012e491c899c75d012140fe457843b085a0c2c18c83150a7a2d5404b903ea19f484c867913306320c54905924187fa15ac00c9240a427433c905913306320c2c351903ea36b21844425133a19e10ec18583150a7a2d548998d4513b144ce18a830b08762d5429e8095012e482c81f50cf88760c2c1fe8b43079e22bc44a9132879f190c3238857079e1e4a21dc43b219e12ac18a920b06160c648da856b07fa484c920c015176d484e867920b061610ec18c8315095646d42b5903ea36b0c641fe8bbb231e056c0be897d033e2c9490089cca19f0c2c21d871106321c5c18a8487219e074c2b58019070e12bc8da91f317c546d60e98015003219d41fe924f233f005400c89e50d36490480f8f5ea19f0c2c21d871106321c5c18a84870a7a0e1c27984f1095e45d48c791f3219d463e2db88e5002945d60e580930b6e1912867c9e5139a025c2f9859d0b8e19848da8f5e870f491c1c384b48ba314f44f280970b3a121c3218645248e05f427984f103361b342f9924888770c6418a830b0876482c8ba918f1092213c2e890cf086616bc321851f011a3bac64a9131071e0ea421f8198a31f0c6418a830b0876482c69490cfa19e15ac00a50cf8cea0c54185843b241645d42d783fd219e128c92750cf836619240be807500e6433c7b45175862a0c2c21d920b063216bc593903f8ff20242694c5af0c86)) (q (ReplayFast.packedGroup 6 0x191432486a3168949f61e19275877e48360da8164a3ff332c52d519f99962972852c85b10a60e4c035919f00853cf621e86469d33206c16d8814842f2aec5e38a56824710d418581230d4a0a3474c87f9042e214c42d85af0b6e22c404988bd1e790ac61e183c106020ac279ec099086a1c6c3888487160a3cf43b584af23fe086c8528260a3ff1e3c15c864721f305b403c50a598964b048ff8a991576295c1f08a149e7b10d4388830b090e491c3c9864705524a8c0ad8af1160a35ac93b90f8842f0c2c09186a5086a0a3474c87f901321c6c3888717214a19140e0817701261e3c10b8855113a086c8fd8289050a117210bc1230d4a19140bb809303f205b4852854100f20c2c21a828d1d321e3c0e481c102b61fe43bc871b0e221c5c37b84870e8a2174458833922b23cf42588775117a085a5facf6b1e91085e132833903f20b3c10b832f008e0bdc1ed8b0b15de2fd454483c307820c04158892f124208b44a24f3d8a8201e4167864502b6121c3a2924701ee13cc27b84f10ed605443668c3f258230fc71d8bb11e7a0f8487cca99203e2a5279ecc3f241a0f0c1e0887510ee0c04158853b126623dc8f38b1911da3cf43358aba9d331a9404c809b0e361c445a2864310b616bc2db809310161d7439b84b5043601dc87c428d8d4a026c185909d10a642943f48b44824710d409185af096612c4146869b1776190c93a927d164e165474c817d117a3a3a93ec69b088549d63f4843c9d33200400a428d824616bc1468b2718312fd65498bf5153139a61a883a9141130663fc829b90020242146c435024612c425985af0b761c5c18584870e8a45ac90185d90bda0a3414d885510ce21a43ba8625024a35ac7fd8af115120e6c60c83af1d32190c44f8dad00f205f4167832f0166115c1ed887510ee0da429d8e689b5b067c6d64e998e8a2bc42438ffb0eea1c6c1858b45013a3a6403c817d059e0cbc00d80b3059a0bdc1ed8aef10ea21dc1b487af1cd306547344e998e361c440cf819b1d320a1422a429ba4061c4438b885d0886353c0698073033e066c3129275230249f43ba83af029e0a6c22a527d8ebe17046835275869e0eac50452718336116a146c43502461c5c2d7916b0e220c2c2fd88a910ba353c0cf819b117620ac22d4123886a1c6c38881230d360a342db919b247e191c9238565226548fe0be8075033612d427984f10d990a36091869b0c86491c45e9286824710d418584870246166c2db8b05051a1ffc40091bd802e3d7c5f191bd13c90a362db885b0e361c44243828d0d463804903ce11002d47fe80f8abea33f216c4298255072536d65788abf203e2b62146c5b710a6166c243909d087a191c0be8075096a1d745788b0515b20a348de8db4a337216c708921c928f06944a348a7812a0b12091c8a7024545d60f781509aa739045174ba393ca2774764897c914f2c9c24388a71002005c6a948a7964e200400a80170ba22f8a223d247070e4b4400b4123886a229c24384471746110c33a86a3168a19249498d4f01a601d40cd84b509e613dc700834f23022bc40a8812317aa45d2700c6a3233e27325d1c30b086a111c58288a70e221c5c42e8ba309e613dc3b58af115b20a3421e8e009d332d1404e807302e20b2410d8e989c030f6c43486430c924a4c33a889f230238040eb86b90cc221c45ea8a949c0311640a883b09747491c25a87750c86192403a86a3113e49fc8be8329140b115c22d83af16e1229e38887170eba219c92384b510ba192403a8d4e888f10d43b39247096a190c32480750d4649d221ac4471c0210d442b884d10a6216c2d785b7110a223425d84b9225a2d0c1ed807509e613dc502809b0132024c8ff8ba30f260844453880f0892113c6bb876501ee05646b5810b2419402e2e581950b8d2e8e70084350b6e16bc8968b43097601d425c84f3140a47fc27b884d088e121c5d1884d110a22342cd8449089e03dc0ac923f0eca27147b4cd651ad6211a502c4350b5e12ec03b8075168616dc42b8a050f26478c7b44a05886a16bc5a185b7097601d40be86470cea111c243919b114f380421a884d174510d6700843501363d345a285191702464a21ace01088e281421a92cb240e218459288851a520f6c35f86750d323eec06c9293034a14640d9807909ee0bb4178900b0ee2292414e83951126229a805ce01240e2c945028861086a34a434c83db25661ff400a80171dd63d0c8058984a40f281421a8e0109762d0c03a80770c9205f400d8f69109609aa8bad20714f910d65028e01088e45d43b7843510c212b48f95213818e010221ac4bb168601d4321864902fa36fc00d86a3100210d28baca051c021fec95788611a521fe43564a059c02111c93e8a050d3633ce33a848723352816700927d0cea111c1858487140a1dbc3b884f309ee4a5c25d8b4300ea19248cd817d1a9e4a5c24386a324fe33cc424883d1efe35ac5828d6506520c5c14e83af23ce31ec9388abc99e7221444f8cf2940b380493e8675088e121c8cd8e0124fa1a8c5a28649140a401e4308ba2940b20145024e01888e0c2c2439175200e215c2d785b7097612e48968b4300ea01dc27984f70f264b447b491e31c0247fe34e92ac9c03026c15485b70b5e216c429859b0e8a2c148ff880f0d4a191c0ad81c103924a8c07b81511ad6) (ReplayFast.packedGroup 6 0x166c42d821b0c460a24142828b029e115406c83db15e62a242e58d8d1529111e0e48646857f03e404d8b45090e0afc25a8545088e47342ba8bc30c8d15d6463809900ee0cdc0e0917d08b5111e0d48745255a3d342f6859b1ff62ffc6b5925b248a38ec5d8900b1fbe28e454f8a9314ce2a843cc8e92857f026c5a2848709e613c43ae92ad1e9a166c8f740f981362d1404c871b0e2203e43b591e9012616dc7a640f9a2b2026438d8711057e1dd425a91e910d601d40498c4b0b6e05dc08c80f901ad0afe27984f1255a496c922810b153e2a6486a8aa0850f224c8e64213886a0a1c2d790690246084c3b482bf0fda418477591311e86015c44a42bf886a0a1c09182130eb61da415f9204870f306c54c42bf8d3a2eec0e08827057320a43684287886a084c3b4876702461c442439247096a0e1c3c988270a8a1fac15f8f4d050e166c58291db0533042c453929e8427048c15c821305321fec3fe8f811dd62c8489842998e8a10d438b871102461b2415c82130ebe1fec185875d053212cc24381a9088e491408589a713ce287c5498a6715322a945508a7d0af6457c7d5860f1c4e379476d87af1e6d111e2d78f4d0ff616542dd87450c4e1ac4956869d1da617b430c8bbb059e05dc399809310ba0ce49228e3b17623fec2238893112a28e45498a67154229f452791891bca388402487af1e3a138a223c33917622a947c491508533121c92384b5070e111c3c992830a5215142e082a90532231c22d81c70382191a14ccf4d0b3606a4956869d0bda191c0ad8d6b24b6491480585cb004e3f7c94e8ffb1e2a49dc5338aa114fa0c147d58b40850f1a7432381c10da1084e09182b90d9210d438d87110e2e0c2c2438745050e1dd47b885af096641a48838213118e0a64436885d056a1ab45dd42b58336353a14cc5750532116a109c5af20d2441c1098bbb10da217479c85af10da217433a906906ae005c18682b500f207cc2e8845501b20e5419c889306d245dc57f42138d6216bc83485bb0c4e480c2ec886d0bda186442e805501a6353c1ab81830426005c186829d072a35ac5d88ffb22a2225494492cb07c22a728a8caff22ee4b2a883c5af20d24af2852c0f30bb13ce606580150bb21b042e84ccd81e6446a143c6c9024610d438d871106161dac79c88c7255e0a1c834830b086a1c4438d81230d920ae43b58f39118e4abc14386ad19990ad615a8fd9864e0bda666c4350ed613dc27981230e221c5c18586452302480c436885d1a9e36b48ba83b0850f216c2db9107199a027428f856b050e1e4c8f18647066e49c279cc4f109e6048c15c92ad1e724ad421a84b102461c4438b8645247e21b4069885c9e7313c427992ad086a12c4091871b0e22216c2db9107199a147c34c923f0c8d333615f923285731b2409184350e361c4418582b9199a1dd47b883a90b5e12cc79c88c708ae0ca419780791b5a39644074f398eea38ac85291511b7e0d3c87b82bf043536fe02080430045333615c8123086a1c4438b830b0ebe21ac958886b0ff6491c1c384470f260d3c4f692a303a2191a453c68115311746968863f034e01e415a832505ed0ae63648123086a121c258876b24b6491415c810b1532198492a42b98eba4a3415c445384aa1e2a15cc4f109e64ab425784b10e360c2c94386cd03e6114c03c82f7056a0ae48c780971fb21742364c123086a1c4438b830b090e1d141ed8ccd114e1d743af86c9021649144d389e7143e2a4c5338a99154a2a8453e857b0c1e251443a822510ee389c76d8df91bca14ec79b46c98ff60f6c24386270d621b242dd85af096616546b592451c762ec46df8bbb0cea4b542ec85ed0d821afc30c8ffb07624b2c79c845ca35b0bb41fd4dbf87b621dc6b586b10ff6189c0cf87fd24fe4ab42f68ffb1c364b2a364c3db090e491c25a84470f2601d42a2869d1e9a07b495682a90c8e166c36885ed0c46056c67c84490d9203642e58a9515020d0c1e148a7999a048c21a87110e2e229c7b892c51b7e46b296acd6b07b603641b492d3912648da8d6c5af0c86191428f92bd179a46b2962c5af214a21b4962885ca59721d443b853b1e921ec416f894515194b165e68bbb251b19d494652bf95fe34545474f71a48e12d41c3879325a201d400d91e30136203a453c123199a10d427984f11ee24ab443688a710b62f3432292b58cea4b125e6c19f1a9d229e388871710ba1c6c38885b7133a2f344534ccd824610d43888717199a1d743af886b22fa12d4958c5af1cd3494442e4ccd824610d438d8711061633347b8877522fa12d42d792af1cd24ac428f92b39b7e190a958d151114d4abe04d92bc9ee30f6c258876b24b6042c9228f711531333609184350e361c441858ccd0eea45f425a85af1c5642948a888a71cd30d3c7345151875200541278713065204548a850a59c564af2666c123086a12c43b5925b0ed6494427984f1255a0c2c24390a51c5617cc2ce85cb01b23332928ce4d069e0d4451c897c9c57147c34c8642999b167418584f309e24ab4852876b0e361c44453801b002a1e2c9688ccd02e2191471580d6999b0c2c666863f19f24a1c2248388999b191406b86751999229e91982bf05ce229a919ca4924a2203a852c5b7133a2f347ecc85b10a648cc7ec90a4a55b1a7483e4123886a1c5c5da8122a52f)))) (q (q (q (ReplayFast.packedGroup 6 0x13c642d8857118a407c90344ef8b5e12e43b685b7090e1d144c28cf11305114616485af044212e42798b43225a16dc42b80f906161d143b8863d0b5e2d0c2db885708a21c8496887ff23b511462438f3d221235942d7885308a213dc35188b123ca22f438383ce88a316bc10e92710d3622f436542c9909a03e48dd82210b5e12ec03b84b90eca08f43b084f30a522d0c89685b701f20c2c2438745059211443908473930a273401089830f523b5a228c5b710ae0c148cd87450b5e11cc8f291c108a212d65748a7920062bda239cb61079d11462a685af10b6214c3a286270d321b34365923f0e6e11441e881f507160aa49248e33102a02a48f34305812a025c40642c9844216bc25d807709721d9411e8b430b6e166c07c830b090e1fe482d9195160a4712110c5b70b5e216c429859b0616121c3a282c90bda13cc25a861f0a5213bc3ad875f09e20c144f28043008200d44a68965139a00844c183931d66402c7d58c8720b6276478a8de504410c1627784f10ebe1d6c07c85af059213cc923861f096a14a403b86230bda1c6c42d830b090e1d140fc8721232a494404e8337247e0f4415490950a9a16bc2cd8ffb08e62bdc5608a0313862a2c57a8a7515f2402c6c083051cb911ce7fd854d0d6216bc2cd862708e6282c562831515fe2a3c80588951b021024338892d162911ce7fd8fdf182a32fc5618afd23d22a3444a80e106763604204884708e623d2277d10901f21c6c16484f30b5e13bc923861f24aa216c42b92870be12db646282808be316bc92380f910a60c2c3ba84f70d324ab48d842c98b6e16bc2cd848705921d7c3ae8d8f096a01d407b84f11d2627944c68041012a025c04985f10b962db48de4e93859213c42d7875d096a151429492470ebe1d6c38d885b10a603e418584870e8a189c39091951d2649442a686990d9a1b2c91f81f508a20f446f4924907160aa471992c11ff6479e4d591e715822f1c52e51e7a3ce32fe6fe8c510f32065c40b87830f0a0b6436f8cbe9d2716bc2cd8745160a0a2c7fd91cd1126468434a8fdf0d022b7c4db8aab157629bc62887990cd63a4a8a8d151158548fe42d88570e6e15ac10d83cb0c8d465642d88571e7a46546f488032421465642d8857247e4652164c71b05924a8c88480f90b5e491c92a84b50a8a216c42b92b5250f23149438280a56b16bc92380f924aa12d42a2877509ee1a6436588bd23614a8e2d784f10b36121c942cb05157e47e621a85c68c7b481440344f790b6215c94244f181f221348dd42c98b5e213407c84af21a616dc2cd80f90616121c25782c909e213dc4f280d923f10b262db859b090e2c148e28b05090e18f48e882c88c7b216c951863b0c7a1c841e9923f07b14a8e42d92a30c8e4ac60b9928f80f241be1f6906e89ef13dc2db859b090e13c44f280410be6172c5b6c0e7131207d40a844f1895e216c07c830b09e21a6434e863d16da005a278c4f110b603e418586cd0d96113c0f9928ea55f0adc03c505b90a6416a956c8bd11614a8e42d843d0c824a7e16183d8a53b224c4ec528fa0de01e2943c699240d4a1600b824924214a063308ac09e7b05e43528f3c96c32c145b086d9051549de00b8255242149c638583cf960a2ba48d383cea4ab05e434e8646a47f0f2c15e8f3d23b248fa929caef157e2bb421a8c50a4a31c6c388919aa423484400b524b93b24844898519ba336203291fc6a5002d4816390809723df4b4440751e995662b0c2fe85caa3c70a1408e46ab813a1aaa8edc0930121471e12d838aa31f16bc949916b168a461e04d9202a2ef10d455f515195f6198456e4435a4962bc2144c1e90761048e08b8c9481f310d409180f90ebe45dc94c40f9824610d407c8717111a0c2c14484b317010a268a88717248e12d403a87d715e61dd414488930cea190c323885310b64a028bbc43501f21c5c8bac8c311094586435916110b945462578b80a20f041c74d40f9824610d407c875b0ed22bcc81fd2852499407e34c86ca9f130e2c09c83929e7318049474e698c8e39a40be4db5961636d2145caf715b6407c560421380d632541c4414d9816172a07cc0f90426048c21a814d05152fd63cc85d197aa2a72145c5d105161d142dd862717fe306c6b592451c7636347b88bb116323ce22e8c28b17ea121c2e88bff17862fd49238647247e39a62db864285171d7c1454bf58eba1dac9078af2829b10d40918213029a1d7c403457593562fd20a6c213024610d418587170e221c6c2ba814d0b5e1dd44358e689ee328e45504f398f3237f46288817102a065c29991869b1b28e454f46c9819a01020a6c487029a174692d924524a6042c3308a98829b12d42a28075248e1dd4364807710d617440a6880d066e45f49288699212a0e3431184510d991b2667c86470d3220348cd8648829b21ac2e8880d0d3240fc36586d1071a053431145d193da21ac12d809506a20e4a2bac123042610d43ae8806857f042c54c40f98426048c21a80f90eb60afa223caa31532198454a42c99816476a15fc0990136204207cc21301362d140918435061603e42d78f4c85172bcc144ca8916422a72142c1d1088d03e604d8b4501321c6c388848701f20afc3af876b096a01dc2a282c9050a2bcc8e38a8908060e1a142c69d03da4ab4323815b02ee07240498f4d0bda) (ReplayFast.packedGroup 6 0x19240b98f4d0cea121c3a28249087646fc8cb443b8e3612ac254807917862bfc8e6922f0d3221d400c83db05190b26561915119d10a361598fd8850f088c38542578fe610ea124c0f908ee11ec11082490cea174a124c75b251908862da8f4d20d24b4400c414395ba2b0c5468d1b14bd03e61248257044203e4185828d19e20a1c1648b61028622847a68095012e0242143c30b01f209241468cf10cea0a1c934854111421fa494e428785920c2c07c8249051a33c41438257044213ba678c7210c7e31aa277c3db09de214442c81431142010c0208983130a0e4c1148711928a27820a1c8590c7e050a277c4ef1b2d0b2612480f906160b24279c3531b810b2612b828d049203e418584ef05910a1e146824904ae088407c830b0e221c6c83482870ed213cc5b0ccf10a8233c431f8c6b09de2626678863f18d641a44c483d905760b0403c81a5130e2d8490a498986aa025440744f39b6a12dc277c4ef130d12de33a91ef0c7e12dc1e942878e361c44146824904ae03e41858989050e13cc6dac353058637a410d44f38fd20b2633a82c90c7e0f4c1aa8986850f09244c48f6d04421c44834871b0e2e0a3433a825701f20c2c2438775096213cc8f7863f07a631ac42a828693131c441468249044203e418589890fd233c431f8c6b1b2f19d425b8cf10c7e426a678c649197f0f2c3c949898e361c4438b828d0492095c11080f90616121c3ba84b1095e433483484f323de18fc4c48c6b86a64a7a4c4c675050e21541ec82bb13112d860e880d689e71a942778e0106a6481a277c6a506aa05ec6cb9214851b092412b822101f20c2c5aa86430c8a442c2a0851f02f20aec146926909de0f441a98095012113be15d817916aa2d9c17884ef24661bcc4c344ef82f20a6a146c28d049203e4110910b057619140bc86430a3e095c185877109de0f44933926a89df2d545b382f1130e1bcc903428d81f20924110910b05762d5412b830b051a0f4425cc353130d0a3612480f90442190c28f864502f2442c3888a490e362d5412b8b670c7a261a124c28d049203e427784f30eda12e45928827001d13ce12b8249090e1d148eb44ef89e619d427782490ba7121c3a291dc85cf2b8c3cf8aec851b092427780f905ce08841858487254a0a32277c4ef01f2088494b817905ce13cc351927a89e7088422144ef81f2088494b817905ce0d4c124830b051a1a8c00b82bd20ee0d4c94b8179051a1a8c00b82bd07a20f6c24392a6851b0d4c2438c6b09e5092612b87170e221c6c17382490ed20a3407c822106a621742218ecb1e9a21b42b5927688e70cec840428d81f208841a9828d08e61a8c903447386a6190c2798b45056e02748fd424981f21c5c11082e704ae0c2c12491bb0e2e1c441a9885d0e36121c239876b09de13cc76586491e9a05cc03c84b30ba648444ecc6991b69174e87b886c89e7190c322854102e601e2277c35320dd11ce3ba84af251a0d4c9588644849303e4110871105ce0d4c38d825706164a5c0bc817308e6190c3519211002e37a41248775095e43ba239d29702e60d4c2a0928e85cf095c11080f9245a3b2c4508986850f12dc42e425781f20c2c12b87fb0ffa0a1c23982e706a60b0c00b817907b111ce3b0876325210b9e12b87f9050e1bac11080f905ce11cc33a8733253a0d54450885d10c22d0a239c22101f2190c885854107e6464a173c2570ff20a1c07c822105ce1d940d99235114219d494e42e784ae1fe414380f90ffa1bac11084870e8a1ddc27982e70e6619d494e835502f6228490a885d168607442e992c885cf2d54239428784ae088407c8717050e0d4c3998c06850f03e438b91bb0442095c07c87170ff20c2c14386750592150431f84ef10aa0f4c1ec82e713130fbc03c44ef980e12de1aa929c8593228494e42878442095c07c86eb0e2e49b43fc875b0eba1d7c3a2862716aa190c8858035129a259401089d9131a27844e69247059e38ec19d85bb112637942058c1b0d2627748c48b1522ce1ebc59f86191c42262212bc221050e03e4277876103663d343a2876311420b2425b8077047a0d4c3f882568e732b9453a8a8b04522512164c4870591003e430800e89df0a1c11080f90616121c3a284ef22d605e40bd873916c232fc3b292350cea33c442491bb23b933c6377835310ba21848cb856b002e0af491583d0997f0d4c8b58173090e1ddc256807918d70adc1e883db07e64a9a5b0c487244d1ce624384430d46489c278c805002d13be143822101f2121c25d84b9168601dc3b288a11e9a190c11e92270ad60c161a982578dde484412b8016850f088407c87170e221c6c3ad875f0eba0a1c8b584b302f205ec0b9807909de0c1442e873909e218f615b821a89e30c1404b922d0cea13c2277c17b21d2110c1e483530d3622344c680211306275c4e689dd0f3231aa143c75d01f2088438b87110eb61c6c2439247114219247a6864309de46ec182867509e21a6414345f198362b72182c353060913c642e87391126492a277d0e907920d4c4468e0088a33bc453243cf8eda475a164c985130649cc4eb422181f221348dd82c90b5e08845a185b701f20f3c3908986879f03e411082c908a216bc25d807709721db411e84f3168644b424387451aca13bc1e7925509e10f3e6b283cf24e2477c27bc22914f1)) (q (ReplayFast.packedGroup 6 0x46f629c88729c0b199470251b18b5e185c2ea519b8cd6466a8d4c66b0be6466e8458876a32b12643d98706a28b155483c50f7918a07d46134e4f84fe393c6b28a7315c641343ca88c1112a015c6f88a9ca0df22fc4454fbf8baa3c3685f861b1ef9393e578827f15da359453991e115c531261148b4a906341bc5bb44b987462d6a25bd14514a61854553427f95e6466c41884b709723c3462488c30ed61d1444a889307fa19d413f87951b7f2abc5778c9115b133e657a8adb1c9e205213fcc490ed6217c38a888d07f20fdc7df8cf904fe43dc3958dbf10ae465267cc02319f21914429885b1aed3c3625b84b91892230c14c4e0981361a746b344b7897212dc4da83f502e6224c44a867507fa3824322483d9e1a480225cc4b915e5201e3358669190d1c4608a8040897312e441887110ed6483a388c8071062466c388884f109a21243ba889507fa224c33a90690c8a4af441e4711897220c4403877523362a743728715112a0ff4578871110a6216c2da85b716e601044c4c2310e561e545ea47118e2a12e441888070eea466c54e86e507fa46a41d4833d07c22f545ad8795074a2624395821d046209fc1b687110712036408a80fb0bba3ce466d8a52a3530ff437286750a7a0f845ea8b5b0f2a0e5439586430c8a087411882350a3246a43884b5b97aa2e443ca8b5aa337466c44a8403151146a60b88078a33712e454e48079062201a8caccef21b946261cd8a7ea07f0e6c540483195e612e43b4903e8e7b0f8419e83be8e2b1c5407c463ba1e643ba25cc4b7106236dc3e487c702e643cc8c486750c761e3429083d70e7a12e28c9c7890c8d18ee450864910b616d41eb83d3058618ea8c4d10b0c8e216c8b3c78d07ad45568e78892a27b0e4c1c583ab23c542de1f682e907a120c640384b70ece1f4c4188833251a42da877c34d227942de0b98bbb0502380285ac6a320b71a9487e4b1b8ed212dc82d8849109a213c38c90ef085610a42168261216e024485a86a31636086a877d09d0d461a9493d86a30d4a1fdc90a90eea25b481c4c350b7a42a2d5285acde10121416e07c872b0ed212dc82d823713f242d41a990b6a0b71da44fc84b705e208cc39e8de120b610ac21680909bc33784912505b93f2341c82d81cd0ad643f63fb8090a1df00644c350b787b21fdc0bc90fca16b10ac216906b8fea024282dc3d110aa42725b2c427084a005a388c0970126025410987108e7b0d5439e49898b6a42da31dc3fd249d12de82d86e516ca41ac2b584b70632074c04844b78ad647bc290863f0c7614646358989096d41ae82d86e516ca41ac2da85b7240a147c320910918d60c64407506b81f22d9482d90b50dca2d548358233221541ae07c906aa16b1b9485a872aa16f1484242856923dd42d642790b5109a2d5483550b58e420b0c10d851f062e203a835d0b50a3e41ac04b50b5a3de14844c3509b8b6a41de322864302e6145403c506f8a0e190a82dcb65100d40d61f68de90c793f7e365844f0d9913e636884f90d9d2d965b28af29a0f27e4683823696cb2f0c5b287ed0fd61da407c8fde9fe3005c00c80150bfa26327efc6e51fe21cac4268fdea03f0e4c4f04ff193f222541fe80911fbe05e442d83d89fbf42840484fd9869a40d25d2c319174935366a682369e7b3df41ec4b6596ca2bca759c41322a9095e20a825696cb2f0c5b24e5187ce3942749c3e710ed2d9657991d116ca218c2d78e5d81f22eec2ea85dd0c323df25b2cb651c0347445794de18a36025a6e0c51b0031365e37386e9130d2d963b3876901f22db42c785891b2e359c0b98b6500f1365e8798d969b6b0cec6764b6596ca0ff49264b65866623148798b6508b60d3484a81ed201e0f4491082b705ca174c1c94d9790a2212442a886d0e56104c85b4d1ba1822afa683c2f107a933ce37386e9008132362da801902f2192a2e9c5d304bd2d96462833321e6116c22b81f50761276687983d4904f224c57e45d3861e174a18ac3f316c90b2658283150592314414547778ad6203238bc6990d3a0062277d28115b50f3e6e28ed714e90c2e1e8830708ad0a36879828d00f1095e196845a81f303e423b85b50c86092607c847b08ee16d400e8257049219247a68221133a222c4468b250e2e228c2438f4d0c92485c67987450ec20f3a124c25701f211ec23b830b0442092427785b508ee3d343518019003a19246f0819b133a1d1441389d92352128c3bb49d9894a20143ba48278652341a38dca81191a294a277c2490d4603e42da84771e9a1c6a21dcc8716720d2c63d424981f211dc12b847b04420c2c21d824919e510ee33a843b11262ffa250ca911996298a21dc4ab094a007423b85b50c9237840cd8f4d133a121c3ad89d900320cb4413845a84af03e423b85b50c9205cc21d84ef1e9a095c3518019100a1fdc3b784a100f20fcc451888a84af10ec07c847b08ee08842da864902e613bc67980f908ee16d47a68257251933c61148a6a96c33fc41b444ef8e2e12a485a888c887703e423b847b044216d432481731e9a1d1421d86a30d3600642778b612352128c402876e96c303e42da847708763d34351871b8fee0062277c4870e36129425584a900f20acc3fb880509dd174e18482f689df2c2c14592850eea2bc48fa83251bfa0f6c17b443b81f211dc23d82210b6a) (ReplayFast.packedGroup 6 0x174240fccd515890a2e13f828b0d4a1a8c40f4b1b8baa42fc415c0f30c49207e87e827e85170a2c4158cb91962207c58d4cb184fe1b9c37487f7196132e63fa827e9963024463ecb55012520ae13f90b5105520ce19e838090570a2c13f882b10be1f3c658482b85161da438a827f18fa427442888491066207c415872b15e21fd43fb8869197141ae32286d120b707040cd927e997308746b58e3b06ce0a261ed8a3508b60a2422b4c8596b6111a63ec27f084610848354b6d94e612e454e4a3587c23baa419c8bb04fd20c65dd90bf0396480a414cbbb240642fa21cc5130c850a2e571827f24f60a2c34d8439105210644188aec88731a6c45d87d7106621245c0909d0b1e10e2414c27f11760a2c34d8c29254649ec6b2843b10521db445d8af10d3630a43a28b4b1ad631ec67848298d3620a45b6443b95822a7c65c8a8a851709fc45d828b08760fc4642443b84fe0a2c20c92a30e8a49ec6b28aed08762bc463c8b4b146a319c19c906d19e120c684e885310622bc221dc76d019e10d4903428b84fe0a2c3eb8849087513be211809088771fd482d909d084643f2145d2a30e8a2c1493d8d65051610ec5518c7d158910ee6338c9b07c2111a145ca3b1406270c5608af715b613bc1458a9f232a167443984911e1241c43da834908754a8e9518ae2a52305e494852a384fe22ec3398af104fe4a8c85a85af10614a8e93d8aeca53f18fc2a5529d8be62b1294bc01700322612948c7f521f931e664d879f07b631e2277c4ef15ed481e6339206a51b31ec55f528788622f8a93dc7e904fd49ce0f986d0a4e30ebc22e42218de21484110427f84fe2bca933c0f324e149663d58c8700660dac63087050b9539565108cda9b2b03843964c978f56325a62fc86117e2331a599d1f5108d0fce94990be84ff09fc1f98ae28ea32ca45998d9511110fce1f9827f0e8a189c72a879513fe2bbc3a88d6515da1c1c40a88171192224c44a85311806062483c892b0e751d463a2927307e62bbc62f8e5523a22ca40c18a5b137e27fc51b879510de189c3588751157e39ce430826a8ea30e94073860d12f22104421875092f32cbc383822b09321cb403289791691395613f83f30e8a189c7398d6513fe26fc5778aed0f2e236c40a8b2f112649ec29885510446166c464884720f211941a08e54a37f29745609259153d39ce07c927318be09fc1f9876f14b60e943008e7324ce14648df526795b226fc4ff8a37251a47cc54e8861067a2afc63d86dd250d39ce9338e73157e2f1c2ce928d153a0cf473386ff19d94a36866888d206e213418c8e6d20d20242943c3a5067a376c7628c8917be420467682dd1df146fe8df858323de215c9595285908a33b2940c3a5149d49ce13f83f30ee21dbc9398c5ea4f723244498507194549ce93991d0a4ef399c54c5273875e014446181f50c3a2ecc27c86990d3a42bc8b88c94a4e316bc864526b85e20bb414e4e7390c246c26cac84d02e63654739526981e63eea933c58b237d317e62f8af2932f21d41ad8996a31746bc449512d95be184c5305077908e41861af870a98bf09fc62f8ae29f3315b440d4c5f87e6224c5788aef0e8a1ea44df89ff146e21cc43a8197102e205444a82d9031214cc62f4f5f80ca25e64bc8670938b16d42db89c49dcb1b348c58f4e9d870b0c10d4ebf8cca21ca502c3f1082a28141e94e8f817603aa1f9c3f315e522fe460888b08be07bc5ee4833917e222442688328c7b0d4c31e4d5f86a60f5a671c1d31dc920ce445883319c62f72188c31107a5338e74786448ce721846108673110a2f746af819f22d642fa64cc59d15012cd600c8f5e8f833afc423477399c60d5442e43f3978609fc571874504fe1dcc3b690610f820fcc6198a9d15da2abc4df89ff146e359455f8609092e32b46498c4d0f463b0c56c833d04462cd464c88469d871e5445f888b07b6285444a8a5b07fa0ebc0fa8bce87e709fc3b9876d20c21f046b2826515da224c557874507e6218484b91a287e726fc4ff8a37157e182424b8cad043a324c62687950f46088c59a83f315b2198c3598ec3190e139c46f8c611f32012a1f9cb55117e425c445884b109a213c1f98f4f219a190c83b81790a2644b2925c5af2495494624b8ffaa42f237c90b47c1912641843df91a3117e1f0489c524f867a2a62926c6811555492e43085d4a18f0d3c8635233869a104c8efd0f323bd41868308892a4570d7c2e547c18b1e1f0259ac4971669325e2e685c701d2325a830c27f15c62bc49159061246548fe1f08a9ea4672bb42d78675106148ae13f8ae320c209fc6b287730eda2bc455f8aed0f3e313455745d18ba22bc2913c87317aa111a912c6cb0da207c4311522198e62a62830d1d10cea418433a853d118a261c3f588290fda1b440f68016a0c316dc322817720c1485e02584e6a42b0ebc0fa845ea40f2ad4562849719d127764f2866113b948166e4849aa3f706541b751e99c4e2cfa3b9c7731125479e00a8f42a323477c5c4919092db358c35d896d0afd354e6a98a270c0a28ba8efc3d307a205cc8ed4e4f8a7633a23b9c27f1c9e1dcc8ef91a2a3c7225417e830304dd477e33a8591118a1fac3f68091239b07b436847c18f8203e48e651dd8a761c1a8edc2bb00f1475e3ca8708a39b1f048df51c587463f9a8dfc5190a95))) (q (q (ReplayFast.packedGroup 6 0x2ad2965c5a10b9a4b2603292c592b212722a2c5030a0215142cb4c09869a109460452bd950e2a2c3cb8a8ca56b08d4392423d85e208f2911c51f244619221a3c34711a14ace3e88beea56301d403987e281f31cac07c872498fb20043ff8c7d0121355e0358019192a3e047ec8d56a553403c16352a791ba321c026822504ed4a960868c8ea5470cec548529b8d4a3bd621688b096e73bd45b990cca52f10b463ec17918d602643528c7d251b1484646526985362bb292cc4b906cd489652c8ccb150d48861a8811ca43f2324649850ea29f0eb48a751f7802a00648fb498d802a006400b898ca423200452e51f7802e27928eec5470b2d471e1978235172546fe30e81eb0d9d15462a8881880d303a403449978052265a4d0c5f3134140ce74b90328513218414450ad8c2a42b2887c7591a7941e62cf910e9d7b0d0475e4c4190be230c83c8c4117012f263d6925881ff2f2407f4e558bde3952776cb191dd9268601589a09b233cbc6c84a058652281210bc5f5042d3f3e4348fce80af224402b430b882a0c2a81ac353206945864309160907717bc41d502d803240b28cec69d256546361a99210a2e71d1c8b94d238c9a348a75ec5a31d7945c630c926883cf1a840f3514590d6471a881c6a1220541e642f907ea0470ea48b84ca990d232a275dc6e91d753f362d786489ecf0e8c7b3452b8a5645124e4c86b1391147604e851c979b14ac83c474b8dc61d2a1e4c8c31f990ad61e48bcc8383070415a49a98382408a23bc47713512e4e1d78b929cbf16743038e5f0d6d45de0748663212545663e2885f1df544f62188eeaa21302dc1584f0d8dca1f143918f0d0e4943f66b28846a17712fc85d50fba3fe2a22835c5430fc13fa62b0850291af1e5c46b4fad892e2a4a7a1c5430e4532962d48ca49e1b491c056d2d1015a1e4a008c3a100213b7642680150032343459b80751fd139a67b88afc903f207c5304cd5958e33545314d97a59a2baa6cac017243d353e24b8ab69a5301d403b851904c239a2677c015252d3216105804298eb4a6c54a4bf985d60bc422d4bb58be62b0a5d1c5af10c235fa5b9c7d91d9d2db611a82f6897303a46ca411f84fe047c27784b8966f1594292483d80ea14923b8c8b50c821dc442688530b6e2224458899d233a2fe23b8c8b5107912e625c87710b36227654e8d651ccd20f63218d7f0aca21245fc88b08ee30a2c25c8641023e1dc441e88611a511dc614584b90c821dc408f827f10d21914321856517f2202c954884f179a22746a74989a3ee399a455cc81154122766c4888c907b35ac3c7cd65251913e60cf807889df217c5da44b9823e09fc3ff8801087722dc662884909de22c2144cf0d249504e629b91dc823f2bc487e811f05160a243ba8f8b027209fc54e88bd15de13e41f081f51bfa46fa144caf105122134424811f04fe2a7445e88b107fa20f2144d0fd0e2a09fc21d885110d22a2454e828915e110ee57890fd0e2a10ec54e88571312442221dd0fd0e2a0a2c09c864108762a7425c827f0b2a047a320c09b0132202a21dc28b027243f454e86d70e2a20a4320843b228e2c4a320d0fd1b2e2a7442c883d07fa33bc5b94595917a30a225cca8905130e6c5ad4139823e09fc3ff81391092200404881e7917a3eb209ccaf104fe200408f90fd0dca1ffc38a813910a6024495982610e560b941198288827309fc400811f21fa1b9414581390eea1ffc38a84b90b2a4acc2da85b701262004372872b015a08cc3c9851900f2079c45e84f88b2b1b9442e82610f923b74172820f05132cdc89e413984fe04e440090fd0ffe21343b5828b023e024413080770b2a22f4835413982722bc2130ced30c8504e613f90fd0dca1c5429e87ff0272214c42d85b710020984049823125661caa130c6e514923bac64a918d16b504e613f811f21fa1c54953876b051604e43ff86430a32165403c88bd244904e638a8f8b25621dd208fd0fd0516047c13088630271098608f828b02720a2c08f82890516047c87e809b04c204e2144c80b013243f4130c715105104e69528af0823f43f438a828b04fe1b943ff91770ed62db408f8849109a213c38c8c750a7a134c09c8af110021ffc5d18c4b04c2190c322878f02ee4a8a09cc62121f5047e5788b6d21fa45dc3b5827f10021ffc37287150516047c434889d11562e8c959872b223a38ec6428288823f2db487e91770ed609fc40087ff0dca1c541458ba31e864acc39580ad223a2cdc3c9851922b216dc3208093046601e471d8c8510ee108c0f283db03aa11540d38139023d456642e820f227b024c0bb86449e871b942188f4310b616d42db8c4b09a6024c310805309fa31c42cb87c70e56082c89e4f438dca217429e9158974700645d14b6d95e243f438a91770ed62db2144c28910ed2db643186e516d912e6775801509723d0a8bbcaf121fa1c541458775256245dc9108abf1d922a72959cdb70f1205b432352b18b5e218c9538bbb217e190c28c8808a54f08d476e52a5a2ee48e25d1c017002a2e8a943c86911620c6494352a38436024a93fce67154549ee0e281cf02ad40b600a8017205a2612589d1f516262a327dfcfbf177543f687e8af081bf037c06252078842108c5f150fd85163ed65778ae31f6a2a72836c32f08a934a66948828997347942e84cb18f2a) (ReplayFast.packedGroup 6 0x11741ed828d1512034c1838309043608744a24315801e02bc14685af10c632d485f869b0baa1894077814901e6052c05786a309a21a9404a92ed090a145497180790eea08d41928a4905390a3635286a30121034e43190bf0b5e175431280ef012a4bb418a400f801e02bc65c800f116e331a007c0af09e22c1c6b2869b001e212444f886906ae16bc85f85d50c4a051c0a58a8906760e6c7e58380801f02bc27880d310b20f34146847b0dea0af41e883db001e486c578400f815e13c40698859079a0a3423d86f5057a0f44451800e851b02bc06983cd10b2212c278869b0b3216bc85f85d501b2189409d814b01e60e3431f87dd15120cec1cd836b070208741ed828d253e0f4a31fc84b26190f3635286a32526005c37a40d3815e2c1c6b288a301a60d5e24383cd10c2003c44440d3815e13c4351880b06261a6c26885af01a64794578887507b60c541e8884f06ad13c635286a3085602421e6d1e50e0e2b8a1abc85d0ee64bba18ac5af090a18fc28a89d921e60acc1e98079109e2c6a069c0af0d46134434d85af10c206fc757924b0ee6189436180f32526121431f8515062a01e2057c7f90fde13c405785af10c6034c1e68643059b1b8c2b28b450e464ac497140af81a60f3405788670b5e0b3432181b306ae4ab2586c75315590b361e685af0c86141c98e87ef0e5e0b3461543578b5e190c2b28356859b02bc1e680d30b5e190c0d9931d100a1f748f285070c8a219c401872f20b60d5c339816d02ee20c458682cd07b621d417b4b0d90622c3404942cd803e11f428a82cd0e8609ec03c42f795f61d1c574427b865e115413d82f690631bb437780928ce73b7441443578b5e191441881cb10964bea069c6730e2a219c43185af0dc621741e680af0c8619140698829217e17540b6873719f2024c6dd862506ae052c8a54cf9803e083c59b85430e5519ce3f783cd0b5e190c3228cf91746201445e86729aeb2bec57b88c915d12e8e45a8ba299f316bc1e686430a0e1d14278872fa3ca33e43c086d915ce2ab46488ad68ce7219c40188b10396005439744f1a63a0f363f783cc899f22cc33943cd899e4c6435186a509e235d437688050d361a943518b35131a0054677874d079935d626786a50d46219c98b4b1d97aa2a62267c7450d361a8c35284f1100a4a4c59a898d002a0f3601089d70af61a8c35288a31b5233bc8b48d7517c50d5e00e8356815f1fe43f780ae856b1bb458e801881eb218480d40af815e219c2d782b5099e218c3718cb50ebe219c2d7885d06aa201491686430c8a42fc2ea8de116ce05e40b983cd01ea0064292814b028e01dc2e08454899f0ad42d79235099d36ee30c80f48e5f3704283872f100613c2397cde11381133e26782b5100a02bc2d786430c8a2d5428381790e5e200c27889c1a642275a397c8610d861cbc87446c386a61b0a267c2b5100a16bc3768b1d2142006215ac0af10ce16bc35186a50d3613c415a88630dc61d7c42e8355100a4a4c59a898d23ce1b0c01089d70af62f8c3cc9100864f0fb41938454856b02bc34d86a50d4613c43a28805252633bc00a8b35131a00846dd89d6815f219c2d782b5008648d43f780ae8087218c37184ab196a010c42e40af856a121c43386a30d4a3b2c27892292286212c37686e3015e228404a8021130a1d1c451888503010ad63f782b510ce4c7c4e0880510ce16bc5dd864316aa05e42838dc10aca13c4267852513ae212c99088b516d14c866778b7717c54c7e2d788630dc632d4970885d2136010e1aa804293830ad44e0931d916e2e8a4e0c2b50b5e200c5aa91e5100a19140bc84f1131a2cd400c89c09a8f07a46a342b5a6321fbc15a531b8e9a1d3c53453198d4a1a8c43386e3262f2df48a142b5856a4c4e430930d916e2fc215ac4190d36166443386a30d4a13c48f287dd056a212c427931325264c34189854b262b43cc1e842b58d3616bc35286a310ce42fc2ea86250296051c07782b52526263459a89c199de1d344e042b5812a1bb4986885d061a192415a84549d5f16bc75753138d461a94267531181960d5a808d0110a894c3e047839296c70d3c5b152938d461a9400c483d802a006401f44838b5e177494980f5090620f2629cc5307a9251e4a380f4899f133c8a1530d8aca11f48a14bd995422f64546530b8132024c1aa92a8a6131fcc00b530785c60b1a954d2a907b14c165638afd15f22bac66b8ab6a6072a1c5188a58a6032a445188a62a5ff125c97ec22914d14bd65a592f4a5f72dd48a152f98632203297bc1791e9d010e02180450e852c762668b1ca5eb3bbc5585191813a026c2da8dc10c8532fe19d8a8680232b1c55b8a7b14c6004457547cd8f9a216c8c887cb0a32223465f86468f9b21748858b670f9a22327a1c5690e8515063238d670a823d0a978d2f123bd4bce8798458a5e301dc88552ef86a60252976c6e70dd202525f9c35517e54bae179823aa5d3214c32252e7803e3a8a972cb55057a0acc84d8094a5c74b84391854300f14b8639482f30e454a36946817916aa31ac049528d8132026c94652df883222c296ec2290f814b6e073836ca5b3270c5018a3b16814b5e4dd89fb14662d0296aca8f06762a3c5308399873233b2195c32b049e0a9265ac6e919690c4618883d6947b0cec51e52cd958a29845748a790022)) (q (ReplayFast.packedGroup 6 0x1d9427f489d90021fdc44e49b188ae117487982f503460fea44ec805115e22744d88aee93830d7443b49b195da2b6486a8af0928f2c4c550489d900a22bc2ce8805128e13bc44e4947916e10841f8831316d5239e557874d15c522be0078abe915b399c54e489f80262a822fdcadb15ae3bc45374443956631345734315955e1d4c57740af99662aea007c0af0fd2003c22185fa830301444d6400f8886060400780af0fea0c52007c443001e02bc45d841911622124184483d94f22e34547471d8c361c72414d04d14c91cbe3e9917a88871a9435180af03020a6e3f7809084ab21a42178255069e0e4a0c0c7f7015d051e3a78a76815f02bc3ff80af001e051c0c0829b252e110c39747c9a1f22eea397c4b1256d0a6e14d931c851329846d38a8e828f003c2d7829b0c8a02bc1848289028e1fe443192b6828f16bc14d8645015e2c9c0bc81468a271dac87f44f197aa29f2221c7f9015d0a6e35286a3030302bc0a3c7f9053602be2d780af0d36110c2d780af0d36003c5dd86172362175c424814703ce480a0a3c0af0d3613c434d8bbb02f2003c30b85af0bae3df43218805056a051c292858509961b340a284fc828f144c2c58180815f051c2d780af0885051e057800f028e218c18444838eba1b8c970443d95ee0f343c14147801e051c2d780af0c8619141448507087a486c91f8b771a0911ee1d788e6887b0f34414417d80ea1454049817c861316bc7df42cda5ca3bfa0bbc8511161051e057800f02ee218c25885af0c8a2d540b9814683b30aa43c24177815e16bc321864516aa141c0bc81771096213c43091e50aca07644058faf07b643cc28a80951c22087443a91b283b3201400c8017138106064028b7d002e20f427e41778b5e02bc32281730c862d54007843d028d031e37190e8815f02bc431800f096242fc06c85af1e4e186c3518f7d0c9207641668309030205dc06580c708f62bdc54f8a5d067a0f841d2838088f71cbc434871308f61f24550848310651f265fa8af08e5f0c94397448395f60f845504325864a2a720bbc5af10c612c485f8f270c363df4324814702ee120c03992b10a4a39e4395801f0ed608da0c0c0af10c616bc00784b1217e3c9c30d8f7d0c920604184472f8e5e1f24545472f8e5e2a343e4d2cf1c151cbe6fe92cf17522a3a184c6a50d46003c949801502ee14920c0c863001e12c4215831303010b363ae82cc83b30c24057418197e61cba069c1d91c6d02be35286a3001e13542dd8627114602bc0699293166a005400b8cef0042275c3a38da9264206042b9855b8ab62e0c5e640d38626201400788a3015e22bc0698bf3256d034e402800f114602bc35286a30f92128c2568095256e43cc06947c9900a003c45180af0f924ada414d1e50f024aac6ba47c98626003c45180af115e1cbc45788051aca1a94351884f15c649a463c8af08e5f16bc2ea90bf0c363df462940af90c2221444480af05ea1f82268c5370a621ada23dc3951c7610841c643cd95ee1b645744261899212120dfc867037d05de03a84ad028f16bc2ea89b1217d02be2d784ad0a860a24324400f801e1fa42688863001e051c23d853d177602bc2d78829023e0f3413081770f92166404943cd815e051c414811f001e134437288630b5e11ec3218b2717462eec90183cd0c3220043c48be31dd637fc39283a5201913460a3847b0b5e003c59384d1015e2e8c94b92b689a302bc00785af164e0a6a23dc00f0fd202bc00781470e5e20a444f89470122134408f85af155e2b645778af1115a1d4c2bd881510d21ea457188630dca11ec4fe915c9637329442349478ffe003a456caef153a2bc41928a89128a21d410e87950f522b8c4318efa913f051c98e48298e5e003c05787ff0ee74a5c048472f9002003a37ac8b71b0919ce154927c8aeb48341e144cf9aae21a47c04147815e003c35286a30535003e2d7800f0c862eec05781470fee4a443fa843d062b19cc2118314828f051c007859517461ac405785bb0c4e13c426785ed0c322bc454e8a8906ae28ec57a839b07c225145ea82df0f5e15d491c4357953a0d5c57744f1917a16bc3218bbb083205ec21e88b10aca212440585d50bba0c3430c8946899f16bc0078643177602bc1e6864124050f362d78fdd0366175a0a3c3cd028e16bc007864309e210f42d7800f0c8a0c540e587f50ce50c5645d84cf0b5e191445887f51092416c33990bf0baa05b47be814b062918fe6848b908b331ba41198724879b051c2d7800f0c8a190c057931d079a10645aa817302f237044c38353002e144c94744f1815e051c2d7800f0c8619145aa81791b82261c2b28016828f003c98e87f70b5e190c04e8b450132141c05781471052218c583872e828f16bc0078643013a2d1421087f70c8a02bc5aa817309e2218c97690bf0baa4b8c7be87750296051c194832708aa426c5b38ebb130d13c6007931d0fee02bc58391e51b7d11ee4348b62801f003c05790b481a70d4c00b82bd23da0f42007c0d3015e003c1e6ca9d15de2bb41abd14715e10c961f08af0862b11648d6845c801f003c184c8a322d10a363a98aae81a7003c35180af01a63b2c25584b322d622840b98079130e08cc8f686e92069034e057869b0b5e0c5443488ad113e2154428800f10c642fc2ea86250296051c35184d108b2) (ReplayFast.packedGroup 6 0xb3684788150a72393a0bec8010ff21dca007c00f10062bb400787f5078e235c007880310de0d5a007c2cd001e275c00681e710ce2bb2007c8d7001e0b3441a83c7001a0f945fa8853115e00340be81ed0c82108c5448325072a0e7422e833514e50c96437817d0846190454e859d184a29cc4ff8a37137e21bc2e883250f4a46a44e04c2595120cd4403832508e6296a0bec00d0d36006400b817c97eb079c048400f801e0f96006869b0b29003e007800d059a219c5fa869b106a22c41e387ef11ae16742f981e71dd6006400a8017184a3e041a18965006a00840be83e51cf6215c1ce8cef25f61d7c8f34bf583ce47da46bc2cd106a235a5ccc7a50f4e23a246bcb99001a1a6c46b8091083222c44299198973b21a421488b09733003434d886725bd275e00c8015002e275a4fec31d1ac5270619e8e6706d20384878499d945a35e440a49478f5e42aa3b8c5f315810f1e41a83c70ee1235e006869b02f24ba494d477195e2003434d88671006481c45843c7928e0b34006869b001e235c1e387710fea2e6466343c791ae251c1668091001a1a6c44e88b10aca190c8ec884d078e222246bc947001a0b3434d880311ae005476e8889133a191c5b48d66928f003434d889d116239b40e591d3109a2da470448d7801a1a6c682442ba5aa2b12166c805059a1fdc57742cd900a2bb440288d717ea20d4006869b08560c4c458885507a20f6c3fb886910a6235c00790f30c8614fc7ef82810c3a251c1668ac3151a11cc52f494795822a2c2398a5c91af201446b8af1001a1a6c3fb88050ee1235e41a800d0d3610ac40288b115e222764298849001a1a6c6bf4835917a0032166c00d0d3637f41ed82cc900f07a4938417d8c8a190c00a817d0a491c5624385cc899f2a8454d8aa3088e33f221dd2590b8d0a2e0b281fd07850036006828b0876133a351ce97100e40ca267c7f90e2910ee00687ff001a1fe4351889d08750a2e20c800d0ff231f2006c28b099e1a8c61488bb001a003c41a428b899e0a2c0068715915e1c5457848319726082c131471595b2198419288768517003c3518b05001a133c55f841915e21c544188947051622ec45888511092214c3fa90b91382235c39149c18cc216746b290931382211a4a3cb9d15e920c620c889d0d462b7445d88b10fea150459a4715801e003426789468adf0f9c43d454182f24ba2267c89d0d461fbc6ab856f0a8230a440184cf0e2a2b747648aa08e2b22742a086a318521fbc40184cf0ade355c418889d0d4630a42678adb0f322c72267c37113fa133a2a0c56f1aae150438a43e58f320d0c2ce8c7b10ea1b7c37083e507c631443348da70802357238ac7ef0e2a20c633092388e2b2a6456d914715b915062b78d57001e003458288030d4610643f7889d0e2a1b8c4188661173a2bd42a08b269aeb0e6c5464b2780322c9a5cec6610b3a172401390d510e62e747b08a8d06762d2407487a50f4e31ec47486df1d1120c644e86a3166a15060bc85408e2b47946278a8515b62e0c56b456f9aae1a8c3f7800f001a2c1444e862715be1c54614880317c606a44fe8aa30b3a2bec57b8a0b1396290c19e8d750dee15bc1d283a314c22df453c456f867a167463d86df0dc220c48bb865f055603842e5836906d60f7403288ed12b2248c24e822d0af61d4c40d831d04d215bc77c49fd883e219c1a6817913fa4aa412c8d768e2b355c006800f160a1c526d3c8e9190e2344629810d17d535d61e688468e2b2a3c2ce87ef15f62bdc56f8a0b1396290c313839b067645dc3418715154649fc36c86df0dc220c432f82ab021a03840628eb718d10aae59c88d1190e244415583dd175305941e14831a2ee2d246608b39122a397c847857b1ce11c5656f8a8f0b3a1a0c8bb86a30fde227420c8b5510062f8c0bc8831175215067a786450a82191c6b3885b0e2a150c9548eb507b12ea65478afb15ee282c4e58a4315d20bdc8cb91b30e5a2ea40868c689aaf00340078ac515822aec44e87ef15861e645ea8a9513de289c4d780cf0fde29ac56188030f321d548fb81a922bd27f60bc842d07a5251e4098834801b003c44e86a313fa22dc2778b791a0a00344a387d7109222c421187f51db9251e6b28946801b003c44e89fd0d4613bc4098641160e3414048854d0c4e2afc0068a9c9a0b22dc20c88b1069721245f8434988c6172a006caed0b3a27fc4df8ae321fa236c1a58349092200344b5921e99f30b9416349fd913a1a8c43388b716f222c4401841908463e047758017002a00641a189fd13ad2df64e48253229a2df25cec03d00722e72663cba323ed32e63ce8c79863e205a629cd631672043421b4c2b868639ea5f9c03d007243025d4c7971b5228a440b82fd1c6d2e8e00a8019002e3bac677859d0026275a5c6c7530eaa29a25c1c6d91655051e5b5814715cd2dae3aa8fc496cf2774573874d15652c7e07d8c6896272aec58f8ad6961b2a543028a9893bb1d1c58648d78fa605cc9744835a4a62bc2352cb47046a01e2341c68310691a8e44e86a30d4a024444e800f0d461a9459a8017252600543fc88d717c627745898b27802a005c8f54b138fde00824fec00f23ee13bc8298cee91af1a943519293002a005c02287f913ae00fc3f7802109de33bc3a387970db2205482688db11ae15b48f38487131a)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d443578280930f34d46c08a34897700fc424884b002e006400a804500d62744048403f802e006400a803f139a09ac44887d7101900fe5d184d511221ac400b8019002a011401f89a5130e1d9444986750d2a1a4c596880d066a23142c88557203220fc2a484ba965b006400b8015130a259401a8e8d0fce00848168cfd102a205c299857d03122cb24d2cba3134a1dac448801700320054449868b12ea3e2c4f28db5066a20324d2c0910dca2e8c3b5801700320054022806b1a6a27244d2874312ea3e04429889511262c841fe867525e225f25d1c6b1002e006400a804500d626340488d3512ea2e8c5f188930cea1a543498d3f13921d7c3718f810e86214c42a889516420ff44be92f1113534fe00b8019002a25944a68035130a1d3451a8763066a1f9c6da88d713ad28d61328019002e005481688751a7e27840388a349a7f40b443a8019002e00544c2802119fa065c3a68965006a379458a8d63125a24dc69f866f00c615dc7d84d3fa05a21d400c8017002a26144c1802119fa065c2ce8d510032005c00a89850e9a25944a68035205a379443a8d3f1ddd2e8e00c8017002a230c135837317e231045d189e49b6b006400b8015007e01ac15282a1072a0ea41d7821d1f0236d46ff4a11883e0e224d6c1a5111107c607981f102a1260e4c18017002a006474b85ed008a00fc64a8ff1142217cc30089e51bfe3ad40fa91e702ae26b41d580d91f023abc19d850106d608a48998cee9d5f121c25890a31309260e00b8019002a3abc4c18eb58bda006400b8015007e32545088601176637fa757c3950bda005c00c8015007e32541d38dff02ae07d45084e978122005400b8019008a17b43a2803f1fe23a5c2f98501004227943a384b119dd3a5e00b8019002a011401f8ff1142216443b085029d1b006400b80150e8e418c1ab40138b3e004a44dcf151b02275c19d8c9f0736005400b801912ca253401a889b06f60ddc0868409162a233437088470bc2224a44dcd8113ae0cec64f839b10aa212400a8017003225944a68035113621043708de5162a23340868c691d360ff44be92a902b6031475e80d901b627946ff88930d161a044ba8b350c323eea44dcc9f108e16947468b1508122fac2f0889a993f169c64f4e8d9256211c64585a904062332745c6191c613a26563866115fd1e763ce8ed081cb03942e44e71a23a1152736c0530a09397e42283a506d1393e56a8fbd231e492a718c8631e3d388e0068ad10fd22b3a682ca2b001a291a61cc59f1e5a21cc2e382e1032614e4643806512b226047188c3906ba388c68288469873002405c8c389c63167c2e384891c47171c29c8b49190a2ce2708c009016e41e47ff8e0b8aaa1442704c6810cee378e548800d150537867118afe9b831bb423a903a9b7f167455d4dbb8d163e82605cc0b001a35726ccce31151d36566f18afe9aff2b2c569879f159d35e655a849715d135762ce8d989aaf093c65446c3a19a1b0c1e94c578f56315a6a9c0e70c16172a361c3550d85353e424888c9a5331dc5698adf0c9a2b12686c33b170d341681c86df0f6d32167a2833f1a3a1eda5f7c1d10d5123ee47d89610b3a336c2f189090012131a0a6c14d158d2dd615282a3065e08ea416c9c9083a2dd2172c4c9094a13fa13dc85f00f226d45f7411380a20ebc60f833522da2e4c03581e9022601cc17982e505e208d413d845f24f6073c30d814f01ee3dfc3a0882d09fd044e0288335075e45b45c9824d1a0a07a403c823b0226321426484a509fe20b4403845f039e06940a74113875e03b40894d0580ee163411d84af0e8213fa663cc1b226131f645b842308b120c61d7805110620a92354c6a9001a1ab262fc1ef1c0509fe006827e938316744e085c8984b2b446878adc97eb193433b88a4938331dc3268ad2811b027404c8329054a023422a4979890e470a089c11303d237ba4abc3a5068243aa46bcb4b044628a436c8c67193604e41ad83e9108e23a42d58f48915f1b8c3ae8722914b17cc6b98d330d6e121c85d48a3910a151c36a489d8abe15ac36948358b3e2b520fdc1fb05f60b5c122904506411dde39685ca8cff09144928929119a022c2d3867f098a178a2dcc5a50b711dce45188a503a90f9636c8ce482fb05f433a800d07ca3104745469b98161a0a31fc1af035a0de21f2c00d0d561dda0bec675001a3a2c0be837307ca174657a8a8d15ce2e0c56143e586e61ac433a8893001a189c4e78a0f148e2a4457c8aeb158e482491b8f970db21e5c3a38c8112f20cec25c83c7a1160da21b9c8c318bd05f60be83c715ce2b74561860515ea1b640068afd151a19d444b91f50bca0dcc42343c7801a19d46a98893160a283c5488af915d62b845638f971902336c08691770e5905f60be800d17862bf20bec675001a05f433a88930cea003457c8aeb001a48dc8db8ae111b637242688797152216ec514833b1de236a440b857b1b36255c190417d8e8e3a32007cac71a9e2baa006c00f0ffe003c00687f90fd22bba08fc2ef05ea116a006c00f106a0f1c006869b0ff20f940be811f0ee622744288849115e204c544839b0ba218fc7da48af8ff205f454e489d801a1fe44008bf48ee71fe457883c7801a1a6c44e88b1078e09ac4268d0d1a521e2489c43c78ea23ecc445435780323652192c1650561) (ReplayFast.packedGroup 6 0x326536903314de17e433b80c9069a299c08582ed16aa29e2176d033116e2de42b586a903d20bb2064ca6f14da19dc2fc903316aa29e408a810b14ce0fc4064411590d22de46258e4c819329b433b85f914ee264481b81d713521ae45fe80d5022a03243268a69071a29ac42490c896ab194435c887718e6075c1ed903714cd03de71d80f710d629ca07bc3951c760e9407b88c314f2231453b88bd14f628e4533903314960d340fa903707b60fbc62591130716045481d817f16aa37f453a4b55869a0e2c822869916aa09645395045869a29241c5503b87b20844187825f22564aa281bc34d08aa40dc17183d0a06f0d3419b830707a103de52581f501ee40cc176c45d08b20bb42e05033883e104c34fca7b1472299a07bca4b03ea40b4819869f002a107408b845908ba0e2417690370c3a18646c7814f034a0fec07b9113003621ac12f503783ea3d2c88b469f83ea162436886750d3e224c53d503383ea40b481980150b1215ac368503383ea10742ef858f0faa1b446e68884a05b0cb48b7501f86c6172a679c8691852079c679501b90d22de40f3869f061a005280cc7ef0fea2fbc681501383ea187436a500d8dd642a2069c6b901a61ada7f8c8c3111533ce34f801480d70454679806b01253f7e0e986a89fb31ba411b46a18d3e1a827e2c6411c9b15ac35446a18d4200521aac3550125351e6a38e4d1f7f0ea47dacd112222073c8944fb395fe365443a4d478ec621ac12986ed0e861324593801f1a8d3ec61d691489a8f094c3b1833507522dd420e809500aa3f4c6a34faf803e1bbc6b04fab9e861d0c6b0922925cd3e563f587ed00293b4e7698f4c9f17218484b4f81996e15a44064f6590be3d925e4c60d01ce0e943d68f810b9628544228bc89f03039c1d280330e0a255c1b78197204d3dfe0e281c30725123e466848f167d26564ca8ac69e3f074c00a4eff8bc6179c33b8d269beb0ea45e54d5f884a37d25a7cb4f209503c6078809287330cec1cc4b558a7a2d5404942c38586357a77dc8c524e53b762d985b10126213442b85138962144a768c1c30d993aee52f860d15853ade2b5914299df33bc5654eb59e5e26ea757c1d1215d3a5e3fd8e8d8ffa005272ec417002937fe0e790ae85230a4422f4dbd9e86203269fc5b719ff16d40494cef8e8e2b4264ac5a51855025e5658acf19022b4204ac763066a0a7a049c093012e025400a4c6d8a92177262ac87315fd2f8e0b68648979f43cc20b845a966b07d459a4bc9832e2f2259ac61d08f52c9e3f987f10029279636886cf0b22188a4f0c3ab1a8a0e322efc8c3170211622ebc5d7109a177a4e6c45908ba36b48d6498d957a1d1c561498385c60cda2f0cd150bc23a6a3a8c61d00a21d4212ec20b04b925f62188965900600523bdc77b0c65253601c803b191e278a44dc3af179d20262fc86b889771dac73c447f8ffe005214dcd35152102ae2188014812317542ec8549101101ae6368722808b358423f874280432ab43cb8ab0803336f455e4015853633bc00b8019002a00d44e6806d2262024443380450dc6450c3ae898d0156008425d88b718822cd42bd88150f2a3b3a01ac29b19de024400c806d2262219c00a8017008a1b8c8a1875d131a02ac01084bb001a39d403587f913ae00fc8f3898312ca253401a8c950f322c9c8808875032e14cc2b88fab224a2cfc18e8b150b4a1a342f2810f020a27846ff83ab14210a6e0369131002e005400c80ab004202443fc89d7007e3bc48f340ab80da0a6c898406d80da2f8c4488091007e479c05589d723aa33bc4be886b11363e024bec0910dc6005c00c8015008a43448a149758cd21f363d28872815701b45f18983002e005400c80910dd602ac3f380211d2a01ac02287430e8a225464a8db518aa102444981bd0cea0ff44b2894d006a306c69a8693166a25d458a87cd21e6477c81b885b12fa279432187891cb925f674a91a9059a2cfa3e6c965129a01dc294910d167e46a44f240ab912619d444a83fd1b6a006400b801510a6215469a92f112e901b601f91e70032005c00a8d3f002a024403680ab13ae224444a889307fa19d44be87cd109a213c5c4910b21651f3613587cd19fe2cd24bec6751092214c42a826b1712442c71c435786d60d9c0c982e1216101b601f91e7002a006400b889511260ff402b897d07e20d5c6778c4100d90d5e01f91e7002a006400b83a3192a01ac3a786d9209a08a4778879506ae2304619888713ca212474687c09d2713442e34d4f8f2a353a62acc5513c13a3619c833b203d36d601f91e70032005c00a8d3f92fa331e02b889498ab104c7ec83929747185c8094b2d90be1f143728f94946b219c4e8c75f0dc61d0a4b9c6d91a19243e4b9853b190e3154337446b8b4a1a2c48785e308d61442036c681166900fe01f8b3500da331a4d2cb291119261e3288e9280db003473a80170032005403649858c9a424a3a8c5910eda140a01fc019002e005401f9131001a39d4036c5a500da211c04888670dae005c00c8015008a01ac3fc874313ae1d7c36c89848977005c00c8015008a01ac3a2874719de024437188670e8500fe04884bb131a00fc4278849109622443588017003200540228c9500d61d0c89f87450ec61d7c4068f8100423c54590897d130e27341f888c3111621843ca88150ada)) (q (ReplayFast.packedGroup 6 0x2bec56f84fb158a16bc3248e590a421e341aa8fdf07b113ee505800d15fe272c33a81830c0a187c27d8a8f0736226437d865f1486272c1d981830afe0b74858457f951e0e6c19d92d50afe0daa37dc33b0d721adc31f85731c6e0b741cc896889f705cc30f83db058613ea30fc17309ea187c54784fba44613ea30fc33b0736420453083690aff036486a44fb82e60d346af8015084e0f643c68be3114233fa27ad12f18d512f66db817323250d561a9835485c718744e08adc849307d430e86cc827f1fec00a413d908a263a066c339067a2a8419d8a8d019a13b445b8afd11862b744c8815b082640941f88341067e211450389c7111a04f43bc87cb165248cc27982c102d605bc5688093002a19ec230854d11a2259c31c8f850a2104f6174833b151a0ce481d8aee819b13b44618413204a26441f8884b1092213442f886110fa2f2c1c580cd039237a41878015012613d4163807700e60b8c0bf845523222dc4703813f027a12f4124855c89eb1fec57744ed882640944c883f10616115c22c8dad13060b8c03c8bf110922f2c86380cd01260b1c4d487cb04411316358867721924682035c61f0c3647d456184d50bf204940358a8d0d0613140068ad10cee19346918d3321262024847854f0afe06340ee891d12e113162fc861f0c362b0c27a806b151a04348fa8683073603ec4e084d50d62049451f8a07138e2bf48d08d151f420cec03484ed0c9a197c56884fb075e014444c86fb1af613140eb81dd029e245448b80d918a625442e5803309391bee51f8a0712d225b227dcaa107e221bc8fa8ac3147e281c4e38a7709f603642e290d50df6217c573874f04520d5c76b46fb911a1e544d289b5238113ee1b585cb1b923522276c5f91f4235cc40486b71b9207742a78e61122901ae2fc861f0c362b0c27a80fb138201ac2768afd0242008c1298aee89db0eac1b880fb23ea2b0c092800d10d22de45688bcb0cea19345508c05101101ae1d585f90c3e186c56184f501f601ac27644f58d6230c4612800d15f913b657391f5158617e4577886b179613b419c8e69001a1fe456891c10c9a1bea276c38d083e43ac57e421590a221641c7821517d901ae27683ab1382187c42f89b509ea282442888590dc61ba40358bec89eb186c56185f90d621d7413f84fb15a2309433b864d01f6424c40480d9208d13b61d589c10c3e186c56185f90d6207bc63e84ed15a2309427d864d01f6319484944ed830613b453b83711382187c30d8ac30bf21ac40928a3f140e271c63e83a315a2309433b864d1a4622946998d731692202484780470a9e37246a481ad04ee09cc17d890889db29dc4e0861f0c362b0c3a2874f15ce2bbc42f86e3141231f456886770c9a229427a84ed196e3a8a63ec00d1cd205cc4c84a0990be26d413d807723e5270630f861b0bf21ac46c2800d1381187e3588ab30c3e3b1c1098a0915f631f40068d8598362bf263ec5f90d62049451f89c715a2309433b8ea70ca236740878d8310ee20241708e5694131ac450488b71c5128266c28a770d6238a419d8af510c20e742fc86b1147e281c4e3800d15a230942d28d331d52043c086884709861b8436c88d1119a2b9c47a90a704862a848bc837684272bbc546886b075617e43588c1b15fa003420f8ad1184a34cc07d84bf14222f2c4f6838d04b62a8442c884f10b60d445048f1315f622dc5bc82131cb63adc5c081e918f943ae5e58f709d8f1ac4763861ea1ab07bc81850d1831e065c4044ec787c638a68d0882697b30f9c714887487c72bbc55985f90d62049451f89c7001a2b442d2867717b22bec32890d107c6367443b8635184a20241708185121a3b1a868c00d15a22a340388f1315410f8e32886770b4a17e46c188770d063a9c40483e31cad2f66433800d100a22dc37a8af521a22a341cd833b151a2b442d288610bf21ac451f8a07138e211c64f86d70dc21b646998c2515ce12fc261810d0ebe429c3a188cd154208fc8bc8bd8a1a30ebc1098c42a19300345684213883e1cdc401914b042527065618ad115f62b743288a3f140e271c61c89c0a177074c97d4fe983662d142ac80511fd142e67d78b749c13382454243f5869a10a45ce856b0c82202c7e78313040e0f641fa80cd02fd42d65318a39149d30663ff8c18a1672b5c56d879715b9322e1018c8a9cef1ba473b50ab94b62b3489a8ad89aa7292c24b8d52a153005408b841d1a05428e2d28a82a137100c5a850638fea418c3fb80aaa0f30cf453340d781ae024a831c7f70d42427a822c42308b5046619e8aa4808304640204835906a2b1a4aac555055e24cc4aa808b0d2214aa80cc8b10846005222fc1f5118a117a5aac767256503de3fb8cf2819303dc71d839501922d54536904514ce042c434841f14de3c4c53c8b790fee4062602cc050c6941165aa8a6d01ee29bc71d834d082619dc2d29045204a29e432888770c6a0f6c0ad83d4a08b03dc5378e3b074a292c2fc8b5514da4114435911320a703ec6875045872a38ec20980f714de17e45aa8a6d20c6414c1089044a0a738ec2098b5501ee0e548295063861e4112829ca6f14da17e412f90458712375c07d908d14f540ee435914507160964163503394ea1e7c5384b5581ee003453d82ed983629ba064c0f714de0e945258e3b072a03240068c1b14f5) (ReplayFast.packedGroup 6 0x121c029884d112a0ff43db86bf0d8a191427f808f13da4a2c2b04eb7952a47c453e8e6514ce219473bca4f143e279c42f928115361d3c07385c9202e14dc07f4e65909e212c1298c6307522e7a730cedd1e4d187e375861e839f073c08e4e5b841608da72cc4b123ba165c73c872700ee3f62718c22319e63d12708ce111c6138de0fa83ab08b938c654e8e2390ce200c0f38eea9c23201454e4e078fee1a82458c867100a1a84401913d1161370609c8e44878f03a41e34db590c247ca6d6c86124cd36a6129886b06a20e4a6c2c59f0c6a18cc7088163010e144250ec41f0752115a01fc3350b221db441f8bdd1df607cc2b58ce308b60c6401f49518e9a371248cc6d9165d13661d79164873f21a483140dd9546495c50f89e719ba1a54349907324ae293c1cf859d0be6179c6af89a7143e279c4a880dd1232172c098846309b2127248cc0e7149d03762ce85f301ca357c59f8cdd0d261a5434087b510e621d416e891901ba1714580870c92330e7c2f9859d0b96420c24881df122a24646b18a1d17d5039633580e48ac321342b08eeb03da075495c847d0c85158642685610c851ede78a8d851546287c4f38c0f23521eda6c2c1b90d2a33723dbc3fd08fe224c17e83010cea1a2c54b87b7072a4a040fa89cd1e9d1ede449868b152e19d417c85bb10ca2a8c6af847f0d6229f44d38a1f0f6e2a8474a806512e22d843ca8799153e213444886451c5608846da92b9039227b44074b61902e20643a9857c8f6f21344248a7d0dee2a8c6af859d0b7611fc42789a7143e279c4098b0f11d201944c08d850c86191428387b70f0a2a7c3f58db520b6312c4f247b790e232143db878710861b7c5b04d859abe17cc2ce88770b9221cc5a4835d190a1edc64f88d09abf19a48de8ce8961f21341678e51153e1fac7698db488ff2a6423f8b0f0ca22a5c006925e99ff1a1c58186b8961f2c3c54a8863153611fc54c8c6710e62a7c6808cff1a321fa45524cff88fe2a645878a9510e6218c54d8c670f52388c92f4cb7905a318a587c47f161e29f261ccc391e452c3e54c85bb23e216dc527860524be0eac4278849001a107c54b9053071911fe54c8a7d1546218442f8a951536181423f8b0f14ce347c3a783a319e6391c03483a30e9e35cc4d38a1f13ce33fc24b8d5f01ce361438486dd196e3faa6c2c491092e35cc67989a7143e279c6c28f45204d361617082db06ce430c9534d5f87463d9c1b5836f204e210c170904c99ff0e8c3a78ed70e1646ac3dc82e11cc92c3e550884f109644ec54e447f9546218454c8a7d08fe2c3c8f88cfe961f2a6423f8a6714fa213c9408b0f022a2a92587c861152a2c3c427913f153933fe5518861152a217c54d860500d2299c67f8d5f068203848334d5f943e2a8c4308a9510be2a6c3028069134e391c67f822b190e279c81c877706be211a67fcaa310be2a6c3a38861152a269c50f89e719fe2cbc3858c57092235cc6af8b389ae70d04070836a9abf2a8c42f8f45153533fe42f8a9b0e8e218454a884f1092212c4d38a1f13ce210c1b58ced153a0384527825320720eb462b838b1dde2e7c3b28a9288ff218442f8a9b109208a423f925e99e7210442287c0961b0e8c1148ced19d6210c5e4904c88ff3bc454f8a9514fa269c4f3800d152e167c23f8a99161a19340348f0b0b8e2d2424886770aa511fe45a847f100232c635088b098fb2a8c19d83a304ca217c5b58d1f1536218454a89a7143e279c63e85f706d60e640c980e119622cbc76b8eef0dba32de81c902705b24a9a658caa310c22a54132885f1a3e0e8c19d8a9b0bee269c50f835698fb217c68f8944891f2c0438487070446123a632ca870e8e2a32629c6ed0dde484a618d1210b3203ba26dc6190bb216cc07744d789ae136c2e34c0795be15ec57d43f5801a0fd2602c66110f52ff600f8dc097e71d1c6d44bed867641d24c7c609131d2c8e00f8e76963b183c5fe4b1182ea4c2a2dacd3f24590ad62da82b494130d346af45b38b6238c21a8cb2302dd05fe2d8835082df0d3c0bf409382de024a0b4c169012505d60ba809281db03b404940ef81de024a0bdc17b0125032e065809281ab035404943518b66024a0bfc351012502ce0598092803b00740bf401b803605fa08ec01b0239270653c910f156926a65298a551e5a29824c7c59f1f8d25b645e891d900233ca484c0f3114b12c42eb48a180a22c4244cc68d0e2f043c66e46fb86aa301a0cdc1a303360b0a2bfd0ab157d134e00f84d288ff2004218847e89eb45fc55f43f39d122b8200bc00d0f8a005c25e86e509ea15fc43185af07e6187c92084bd002e1e5458e84bd001a1e545ea925e8d5b306c641461f90d63e1c7c680928b6f1984303457f801a005c3e287bd118e13d425e8db70afe2bfc56f8aa3158a491419e924113921ff42b4803f0b6e298441681e507523f2c84045b784a62f5c1fe8fb08aff005c3e284bd0f2a489a27dcbf313dd05c60b88092802f005c27ac7c5097a32c200bc7fd09ea1fec8ce801687e716bc431852109560fca27ac4f5012614f43fe871689eb36dc2db81710f12192225ec4bd1b6e05cc27d869d0d3200543c484f5243a192227dc4fb097a36dc3ca887502e60f6c161800d0afe074c91186ac8aff0f6c1ea83d30f1a216c32444fb8f8a1ef425e8db702e6))) (q (q (ReplayFast.packedGroup 6 0x19a454b800d154a11fc06c80e701c216fc52787b706e2114c43a83e706ba23a458181f5075631ec4838d8f161a053c46880fb03f21b8466e8711153e19d429e44538f6e0dc405c85bb088e2a8c32b8a9708fe039c52785bf01c2003455286690d8a03745498609109a269c50f89e70f2a278447488ed120e25fc58688d103f232143cc8a9f1c5608843888452961b13045d08d250221114e427884908a6312c7754453909e212418c914f07264a2c22949e1801a2a943d88e5115422a7c3f68b0e8f6f02e45518657152e003455286690d8a269c50f89e714fa35ac1cd8f150816379458a8bd9167d11fe55180b90cae2a5c0068aa50cd21b144d38a1f13ce11fc53e8d6b0f6e0e6c1f38b3f08163794844447f88fe2a8c05c8657152e003455286690cc216ec43286c501ba2a4c304884f1092269c50f89e710ea0f9c4748c8711b2243448d88b11606299c7b38c2f18c2293c2e5848911a22c3407d89e0961b337475e869502cd2c0e4278cb7153922c658181de88ff2a8c05c8657152e16ec43280dd152618243ca887108fe168c1a085cb06da0da4243821d074622ae3938a670f931d7c13f447f954621c43db8795017216ec22388650d8a03745498609134e287c4f3847f153e1e645cc8aa10f920da4422833f0b96122446847c9909e21241d1928114ce1da4462833503ea312c13c90231dd511fe55180b90cae2a5c43886690b76111c36280dd1526269c50f89e708fe12242de87c911d2234419f884704020db23e4c84d059e1ec47698f95154111fe06e8a93017218242dd847e8d8b02e43628a9b10be46a455147b794fa35ac91e46c5817216ec06e8a93092e03a4304847fa3e2172a05cc0b9153903fe19d8e82817302e454a8863153621845518c670d8a482a05cca9510c22a8c07f8a97001a2a9405c86b10cca11fc6f289e7143e269c4308aa3001a2a94358847f06760e6c205886315363d1c7138f2a8d7f1f9c55040b981fe2a5c4268a99152a2184551886315360374549874d143e269c4f388d7153e38ac7a3884f0d7e02e43db8a7d1ad622ac10e87c91e920fa470d47c9909e213471586bf0172218c54d80dd15261d3442585290a7614cc4588eeb1e9a1a743e4852117764ae412692ba91631fcc40a8aa0915725140cb88711e9214dc38747b78da6318a05cc8611546218c54d8f4701ba2a4c3a689a7143e299c68f80b90b86321c1f491fa8da7106c20e8eea8d7f213c424839507464a041cd8a6714fa3444625841b1dd503fe54a88611546194406e8a9310c62a6c3a689a7143e279c46b8a9f0fce03fa05cc0dd1526218c54d874d10c22a8c4d389e714ce347c73786bf10e20dbc1b380b921851afe4d389e7209a3b5c4219039090e0dac4ab80d9149e158630c85d681ff218455186511532197432d80dd1526218c54d874d109e269c50f89e71542340407f8a670ac23a5443a822306c20d6c1b288e9190e16ac42390390f6e2a9435f8a7d227e318c07d83fd112e18ac06246bf90c62a6c4308aa301ba2a4c3a689a7143e279c20588150ae23f422b0c8611546218c54d80dd15261d345508d0101fe299c42789a7143e279c737870f0e123a5424388430dba23a446887b712ae2a9452786190bae03641b5839b14fa3a8463140ff934e287c4f383a30452413442186dd0db63b5c74a836b090e23a406c88d10bae255c30c8a4e81bb135406e8a9d0eba1d943b080ff152a218435f8aa281ff16ec06e8a9d0ec22a843b28a670eba2a6c3a2884f1092269c50f89e723e217cc1d18ef10bee2c3407f8865153e293c06c886f18fa29f423f83ab189618740fa912b02a5037606e8a9c89b307d4462889a81bb22ac3698aa50ac2269c50f89e71b021364431885f152a2a8c78a91a91abe3f4406e8aa089b322ac369856109b217b42f98601152a293c43081f51e96388a26cca9b11561b4c552856106e2269c50f89e711622a843a38e2310de218463e8d6b152a47c4533839b165638c473d8a9f0ffa04fc0f68e771d6e3b1c2e5901701b213645274ec78dfe417a75bd0930b8e2d248144e77909a0b3c7698d35152d388e5528d811546482c5528d0110ea065c5508de515361d1c4d38a1f13ce3d1c40a853318062d0235fca9b1e8e2a843a38a671a3e170c35f48b191561b4c552856106e22c9c0f688b101ba2a5430b8f4a81bb1644462901301b922c64308d6b152a31ec36c86c491572a6492f86d38ac213540068a970b4a0dc436987f9153e35ac73d47b7900a388a369c5a5134e287c4f38a9b10c6217c54a8aa30be6195c59585c919d203a42348f2d10e630e41f387af25911b163f38a9e8ac329f423f8561152a2184551886315361ac426a89a7143e279c7328a671a3e1d3c46b85c31e8e2a7c3f386bf9536269c50f8d01241621d46c881971ded158653e884f109216ec2f985611546217c54d8e651d6e1afc68f8c4b153e2c9c45546bf8ac22a8c42f85f30b7629f442788491d6e312c1d5813f083645122b0ca7d08fe21bc2b086bf154a1b142c888c5164e1edc0f688970cea1b4a362c47f14fa399453386bf154a3c5435884d5134e287c4f38aa1128e1d548d48e9500ca321c4b8857d1d02358c34a8cdd0372225a35fc8bd1161158623f8617152a17b430e91f114fa39945338e771546293c07385c90cae2a5c0068aa5202e) (ReplayFast.packedGroup 6 0x127c14a91e911bd127e10e804914f608d41188079074a2e444a28171154a18ec548429580960994641894524662a42148caeb0dca2bfc3d887af0f2a0a444388de107e6088443185af0e461cac13f821d0c3e2514548429195c22adc2bd860f0ea62bac3728aff148e273c67d86bd03ae06c443b83db031e23a446c8953123607740928cd515d6273c2dd8863093e1c8c395804914f60a54148401798aa0fcc57588631f6a37842d785d51f1a2adc30d8f851f7239e400b8fc70a863e0a7e5cf4d0d52190a7c1caeb10c616bc7c190be9f1b3e3457e4fc78e464b843f14fb595fa31541f984b1156e3e363a98c909f0f0fcc62a497992f21c8a7c2c75d04fd3d863ca81ab15e53d3e2688dc91b27131c6c9849a9e971b748104f2b8ae62fca789cd13156d3bde491822c992f094c14f49e9992e27a277ac76515e52eb65d683809dd72364474891311a211940db4ea184521d541d190b116860b6481c92a69d3f378443b8afe97c734fc0d28be30a42035a091c86b228a048c1c64e91831e064c09a4e7794da275454b4e5381de176a715cc731549388e369909485e30bc40d280789c3708c411a807902e22eea6eacacf0cae2b026c5c58b095e14126bfc4871ec9359e6728a908a471e4c2b28522884b0f44213842500291abe04e80990d5d349619d8dd499232bf46488ae0999f16e453f4cb381e6175a5abca8516422b82413c7e715e51afe25383110c8a19242b18014894f05e45ab43e387ce3a447f5421384262b44006882684272acc2fe83ab06e216941f18d8f04262b740fa8619199d0f8e65983e315ba186425343e387c6209a253c1f502de216c42783ab1962176425380f300f20cbc35f882699672bbc1298c6319520ff45e88afc9963213c42d85d498b31b4c00a906d049e49aa61cc867117a201465844c181d6001c8844129898211a45d0812909c52f66344868d11e92f1e1aa80c692fb219c4be8392974712ac39541278c2619dc687812710112d0e3d68b2e961b1a8477a801496072bec5bd8af685d30ba41ea4a0d8cba23a24f8ca830cae2a02455c31924c91ede74f8faa8bcb29540738ab8820b169434681050bc91ed632b8c388f6703bc0aa43b98cee194443b82e10bf216942f290d110123d844238635035a02fc64383b922ad1b2632b8f288d8b231419a85911ca5155e32e8e2485cf0a14173443183da2314417858f179d0a16364886f050a36642ab800d1b2a37942188d670352387c34987b48aaf362c4378bd91126155c3628015035221bc6bf8d8b050a366421887ef1b2a1a3c6f28e1f0f691b264378d8b11262f62362c7f11b15155e3f98d8a88631ecc3d28ae4850b21bc6c587ef1b2a2c9c3f987f1050a135443589f10f3e306c44a8d35112628341fe8d7f0cea32cc54f84310ec6094c7d883a900aa42e2218c05720650a166c587f10f6e0a144378d8b099221ac3b087ef1b2a1bb48a184310d8a306c5068d8b0c3a4a82218c86f1b1613243b087ef1b2a34940928053183628342ab8ba3090e405c45542858f6e1b24692828500a61b146c587610c0231642ab8ba3090e2f1c4554285850a05bc435843107560e32218cd8b10de0ff45818a0d164e10c45eb8d949607362c30e8591164e07ac0e986cc8d931edc0b7828510de21ac6c587ef0e8236546a28392850b362c14284bf0996132458686c501f621bc30085e70b4a35fc2f4800d0cea36543648b02961b045c98487108d93362c2c8886f0b3a16944558d7f0c2e1b340e193090d92484c7a78fba850b34946c58d67022e014c3f7886f1b2a03ec6c58761161a2e8c2ab9249168642341428d7e961b21bc5868d949acf2c9c6c54d259b1634761d48c7d86a23ed24f8c4d51b16225444983fd0cea27c48d78cb318fa23140f68a7111360ea4129805522d932ce1a6817925522eec4f692551ace045c0e1853f0c461b3263ec0571535204613c881098b321bc6c58b0d17b31fbc6ca4b0f868a3472506ca0d15ad2c3658188928f6b2c3457287b525b12c363d3879f25ad2c0e34091af141b1e7c56d49e18c3a3d2a483c69521b522ae560879f15791ede558879f15591b4e20d841d00291b1652e879f14b1007600e81c90035007636481c900391afe45e8c588a7b07b4822448f9c0e283223fcc8718ae08ac38741b9973e0e2a06ec76504fd02e64d38a1f13ce037454980b90c121b140dc885f15361d3424b84470b8e40542e580e108a611fc06e8a93017206e442f8a9b0e9a125c1158a290e1e2a7c3d686bf153911fe643903920ed114e031853b0a66123c76b9216888f125c3a6860910821c2c62682290456088c63088dd190e14ec29a85cd09ce039c02541b995461b1406e8a93017218244d38a1f13ce111c2298a7d1ad60e6c5a4887710e60f9c23f8d510b8e211c47488ed091223444bf8c850dc2081454f837706f62a740dc853d0ff22a9229ecf151fa111fe05c85bb23e1114e22380b90b76219455186c501ba2a4c30489a7143e279c5a488730f2a114c527928101ce17242e68f23108a16842438493152e33b410e8d491155114e06e8a93017218245518447075621244278c4b10ee0f9c5a486c5134e287c4f3859d196633046a8835d091223a463d88d10dc22a7454f87fb0da645147754447817216ec4328aa30d8a03745498609134e287c4f384470cae)) (q (ReplayFast.packedGroup 6 0x1fa43fa89d7057205dc39242b9917207b415c4b7d9c0e19ca5adcc0b108d164e3b483350e4e09e441f84b30962164a3abc769066a0ea4153467398aa00341f0886f17aa21dc3ca8d291a86218c66a8b7d0ce61e645688757172208746614757801a0e8c1cd83a501922a0c52a8769066a107c13c88070fee39d2339c00d16fa2b2471383e110ee31546a1886f1a522b3c3ab8d370dca26cc43183e110ee2f5429d87950cf20cf45c8836916b60b7c05d84b30956321c291890d0ce51d5e62a800d07c221dc6a18b7d159e1b945648e27136621bc69488630b762f5429d8679067a211c6f08b9106d22d6c1f18b1b090e12c447688e91d622aa449988ff0eae15ec3078edb098137860068d3696fb00341f0887718aa350c4378d2917562df41f08bab136e27dc43b865d10c616ec5ea853b0cf20cf45c8836905be23b4474893311fe36e442386d7163608045ad848709622aac64884c1056218540248de102b93246754877d192136e631785ab03fa49e266ac00d07c221dc4378d2918aa350c4318bd50f2a33545d58db9172208746f68add1d9a2b626f6c3e119aa2eac4db887717aa14ec32e86791b722e4416f88e911fe23b4499833d06d227dc437800d1a5231546a188630b761e546fe8ded09821b9409288cf16b6121c25984ab0962148c5558d9f05520f0c317884716363c940248de188de16d26dcc3e119aa2eac43b800d18aa350c5bec3a307360e940648a8514ae2df456c4cd5801a0f8443b8c551a86335469bc3a307360e940648a8314aa2df45664cd5801a2b2471389b310de0f8443b8d2918aa350c43185bb17aa14ec3ca8679067a2e441b482df11da23a4643893311fe243445d8ad11bfa2b3c26086e5119e2d6c25984ab0ce6148a661cecd159932460ae83c298ab003462a86f717aa1fa41734c5587c22f543d48add17562b42618d039108d2d4e7a387b115cd2c6e16f91270d6928062b590ba93a70aa41088d37077d264e042816492f308b435a87a9140e2c6a33cc05d00b201f403f805b00f619e496b8bd50f5228fc173807f00fa01ec02e805900b61f9c465487b8ec6232a41ac84903ce3e5233cc679144e0f8419e83b3106a28ac6828bd50f2a21ec51781990f92238443185af0bb217b4498c0a501523852470c86301b20db410e80f90e4e1b948c7487b906a2f543ca8679144e28ac2d7886310f60e8c1d28a1714261f2430c8e8b22e230c47dd487b97aa1e5403f807d00f6017402c805b10f61b8c46548358b4a2f5419e88470dae19e4513879518e61944517883510f719e4513886317222d6c10e848709621c9451187450bfa3fea41ac07f00fa01ec02e805900b60e8c1cd83a5142e286c50986190b6605bc65b88ca8cf319e463946b780fe01f403d805d00b2016c42481e7164e232a33cc59d0cf2285c19e83e10cae2f543ca8a2b108e1adc070836d043a1bf451987c90e4e17cc66146b7867a211c5ea8a2b00fa01ec02c86b7122224bc0b2811b24f11ade19e8847142e1e544e9899300b60f8449086b51ab20e6c50d86b711a21b847a28a3b146e28cc110816f196d1ade23086db02de28cc65b8a368d6b1bf47fa46798cae34145ea807d00f601641f0833d0746015c1b4873d240203842df8165108e244c498811a87430e841f0833d06d203647d288cf140232241328f2513de27ec33c89f7007a16d44f586b38962185c2eb46798d62042c5d5861f801a27ca2dac75909c5119e2338f008ae714e429b8878893f18145a485c700d2409a232c3ad011d0fce1d18a7a86cb34fc2da8ecb0c910a563ad827e85230d7409e41dd82f22d4a0d8c76304fd063e2b986790d6d04b657e8aff002e1ea47c38afd002e2bfc3d48747025a324455b412d802e2b848db8aff15fa1ea40ee84d50b761d1c52389cf031e08a41158a7b036204b20eec3e90cce21ea0d8c9cf148e1d1c3d485bb09aa063c1158bd5154a367456a81b10e0e077443d836506c23b5410e826509aa16ec52389cf11d220544708953009e126c6e486750d6a443409a832f14c63bd45c941dd8cca23a440a89530d6648120d8c22304561ea45ea8aa5148e273c507884110861b6c67e887515e619941b0807115221a0c6d3418f8e121c3c43988750db6199c33283e71b7104b657f8afd0f521d1c37b8a4715f23e5c5a586d9132d005e5758017025a3d840968aeb15fe005c9178afd031e06c43ae8af283631b943ca8978831f2bac0c78aff0f621ebc5708ac707e6273c52384d5036246a472a41b18c0a039c2e491a92595063e427884d15c22b1c30283f30dca2bfc3d887990f5e1e5452389cf2352321c48689631c5631cc0c781b103ba41a400a41dd882a4b4428c91de83632b1c57f8ad5106a3c8c33c81b70b8e1194288418f8cea105c9468e38825b2bfc00b922f15fa1ec43d78aeb118e2b8452389cf156e183c2bd8291090e04b44318ac707e617348d48cfb0d7a039c46c81b11e6904b65708ab70c1e2bf42bd8753118e005c57f922f0522121c2738aeb0f621ebc3ca8a47139e0a544388cfb0d7a19d40d8818f11b2246c0ee8049025a29ec2e68ac7095612cc71c86e51c3603e214ac01715fe48bc57586e50f2a3a7c07c829507e621da14ac21d15fe005c9178ae115fa2adc74f8aeb118e0a44307857b0ea6121c27387b10f5e291c4e784ab0966) (ReplayFast.packedGroup 6 0x35641ca838510de0e8c06482d50ffe298c52b8a5d13521fac4e287ed1da601b23ffc3fd0d6a19844378adb0fce10d216ac3a301920e6c3ff4041867a0f841b68bd505aa0f0c05b815b1eb206d41fe87a70d66193c43b81950f2a0b8c06c8d59072a21bc1d1839b074a211c06480eb0dae23f448681650c4e2eac02087ff950a136496740418082294c69486b5866a05864628e3680831da443181610e4a1c8c11884ab02de035c38880411f2a2972359c33d07c20db443b819517aa356433c85bf01761acc16a8f59078606d43178165122223fc35a46b3817616fc0ca853b004e236448086b48c9f0cf41f0836d10ee06540138d590c9e16fc05d86b30d6b0e9407546b387c221dc5ea853b070a19e419e88fd1202243446c8f4705aa3d6457583c3080e18bc0b2464f87c235641d2833d17aa0b9c3bc83e106da0b8c32787e715c51a8e79680ea8c9f0f8443b819517aa14ec0138679067a3d1c7a288d911da244c480893309820ac432b899285c70cf41f0836d004e356408d8679140e2f5443b83a50a76065417182e715ce2d4c3bc88d911da321c4808933098216fc0708c3085c7046c1f08d59074a297c1cd8a8d067a0db41c2886f10ee0ecc73480d9072a193c8a887ff158607d43e485bf05c61a8c7328aee85c70b8c70146a387c20e1408d87ff076639a419e88470dae2f543ca80f9046234fc3e4872315fa491c65188928c9f218c0b085d90c3618648d0821282c3215c429885b02fe08c44e991b8823719e41f0833d17aa21dc6fe8e950a761a8c2dd811b0cba05846ac836d004e2364476890112662e420b0c11b07c20e144098dfd1d2a21dc5ea853b0cf2197401488ed1266193c0b0862f1246236448086a30b761ea419e88470d6a09944ea810b141e0fcc57587551e4a0da4237846701b213043598d3b156d046e35185bb07c20e1443b8bd50a763a5433c811b005223dc13283a302163dac3588f4891ef046c5ea87a907c221dc74a8dfd11ed24be372886301f11a8e62a838510262f543d48e9507c237f443b811b0d462b1c4ea88f791ee062c93c864f03fa376449748f780522f543d483e110ee14ec74a8dfd0cf20cf446c88ed1636244c4918933108e08b432780c317511a8e08d802917aa1ea41f088770a763a546fe8679067a46a435188ed121a23dc491864f13260da41d1822d000e2ea60fe9274932746a41f0887717aa0cf42df80e1108e05940da899282370f841c2886f102621dc5ea853b0f2a3a546fe8679067a0ecc6ac836d072a0e8c1d28027032a032446c88ed1226240449984c10b7e0384423899307fa046c5ff8ad5246e08840b78d1115e5046e202840702362ea24c9c73d2402264c08d4c5587c20e14409887717aa14ec74a8dfd0cf20cf4796865d158e26bc4f788d911da23a4480893313aa18ac6ac836d17230e94260462b87c221dc32e8bd50a7619e419e8db90c5527367db873c8fff2b447968ac28c9f0f8419e83c124f20c047db462b9636211a2dac8010ffd0e1633988bd070a0f843278c550b6a1a844e68c290ff218ac57747ff83ce1ffc01a462b801a2b3474a83e110ee2f5429d8679067a2ec47b588ed1266236448083691e5a130430083e11d2a21dc7b5833d17622f5429d867911b224041b488ed12663cb4260812511d22e444a68db9108e0804158862b21f5273633985b50d420f8419e83850c9e31541b480d917222ec445e800d0cf22bd45678a0324362f5443b8e950a763dac6ea89cd11d21acc7f288cf1b722ac479c88470ea6080409488d08b6b0f8419e8673070a193c62a836901b22e445d8800d0cf20be44008af5159e280c90d8bd510ee3a54796853b1ed6375446c88ed11d21acc48089331b722ac47db84c1108e17f41e1820116360574024846f08ce16d262ac8bd072a0e8c1d280c918aa1a84210832908ba07d49084c55873622f40068c29259e2a0c7f28f2d207d27366ea8fe514b9193e33988bd070a0f8443783b31bfa193c1ca83a307360e9453b8a8d14be107c0fa89cd2046440c35080351303157c368464f801a0e141f08dfd15a2281c4e38b910ae719e41f08bd510ee197462a8b98870b19cc006867907c20cf44098bd510ee1e5429d85730f4e0e145d88b9106d23dac5cc806513023244642864f13e63cb44f7464f867a315455c85bf01c2193a642c7a70a7600146428c550b7e2ae2648c67317aa1e542b98385106a0e821c2c8b9072a0e8c06483350fea1fdc01a842307090e865ea877905ce218c2dd87a707c2326c43b853b0d6219e419e8bb117220da47b583811e9203645cc84871d52176449085ed0c323154002803713b60e841164c558a7619e41f0833d18aa36e44234c558dc21e9c6484c2788ae45f44d848798fee1fd403781ed006920d6817817e857322e43fb86a11c5e05dc3fa801505721c9207bc8b901ed15ce339800d0cf20f8419e85730fd20b9c5678a0313862b9441a88791722196c32e822b11d236e44ebc7ef21f915ce33983e10ae6275c10e8d590fd220d645c8835074a07d452e483587460e6c1d280c91516297420f889a8ae71bdc33988b91026003433c83e110c620d407b8dd5159e270c5458ac110f20e6c2cf8ee908e62e4452e82df03ea3ac42b9852f0b8e18cc90c8675184d275e4eb842316fb10843fa801493af19cc45c8b7d0fee)))) (q (q (q (ReplayFast.packedGroup 6 0x18ae05380a91fb5164e2438ffa8aeb041c0994573814e02a43aa83c1043a1f7c39244c18fce28fc3aa8b1888ef1f9c51f43c18eaa3c3a1d0c3a31e1d0e162fe8a22865717cc5134325890e1f7c3954321a2560e3a171c0a30152139214ac895112606f43498295162a0b5669a8a2a852b34d44f9428b83120c8213fc8270e8e2bf20dac817133a27f20d8cae10c0a2b1a0b2c0051549030e34e8417251902ee197807880db185c429884917b5001e4318ccd0fa500161c2811b008208740018afd000a29ec1f98c6f15d6001c0c18ee90fa62b1c4318ecd15e5015e2ac8476800f0e14001800502161ac41f0833d07e60da40208a7b043e3b046378a0f0052046c33c8bd510ee14ec46c8eb112ee15cc33780e10d45001605d806d04ca0e140018041005219e41f0833d15c22eac5ea887705be14ec46c8b1b1226211c02b8005000e07f42ba40bb870a046c0018afd066a231405d83a5246e298c35a86d30186193a05dc3850006010410e811b15fa0cf44628335018602ec53183af09b2193c14f83fd0da608fc1bb8a9081770cf41c280410006046c57e83e106d2030c10e8165066a049405d4165866a1db45c98a6301ce2b1c30b92a1164e2bca0b0c4870bad02ee02a82a7075202ec54840c38ec62bca05dca63020e087402a8d25054101b61c2811b00062bf41f0833d10ee3c240c58f6b15c20f041d2923707fa1ad4531405787c221dc020873d240207f43178004800701b4020821d07c20cf443b80bb0006199c32e818b1ed6015c1e080c907fa0cd416a8161159206c41408ad880072f541f088770a76010416f80290cf20cf446c88e911da244c490893304fe06641328b1b108e000c14a8005000e07f41df83c3080e0592002c04117aa0b7c1f088770a7619e401488ed126623a449088d912260cf41168c9b0562030c0b28085036a2732001c003010200144fb822d1756326c192427f808200a45ea83e110ee14ec16f867911b2244c64380bb00da0cf435888c503ea015c58d82e3108e032444d83fd0e7a48040fe80c30c5e3d240b2808118c102ee5ea83e110ee14ec03680410052046c33c833d140e275414a80bb04fe16ec8d48b1b166509fe08d8add15a2281c1d983851cd22f541f088770a76010416f8795005219e419e8ac31e9218640c5927903fa09fc57387c911c23f7213fc2df0052326c37e82b1108e24cc2d485a711a902ee08d89d5140e0a5443783b3070a39a45ea83e110ee14ec02082df005219e419e86b11c4e45444748c87124202ec111897881772b443ca821d15ce218c3e487250dc62bba036c0410052046c33c83e1067a01b45038a5f13aa2f5443b8295074a420471088cf05be14ec46c88e904fe3d22036c3e100da066413280bb05162eac4fb829485170f8443788771a5216ec0cc826517aa14ec02082df005219e419e8a5515920e9471088cf11b223a413fc32b1226248464d828a817701b40cc833507c221dc5ea87950082087431381b101761bdc393848709820e84431827f0b263cc425584b30e4a3b3402a86e905420a9c3ab916b0892098c0b8830f24850e860cc826517aa0f8443b853b00820b7c0148679067a2aec52983a11c4e0e944678b9911b22484489828b845a376c14540bb8c4e0f84036887717aa010417387790176469c38283a10983198450a8a5687430f8452983a5119e0caa05dc06d17aa0b9c3bc8627033209941f088770a76010416f80290cf20cf42dd83a1259e0da47b588d911da2c6c4808933108e130405d832a874316ec0368bd50f2a0f8443b82e704421de40cc81b10c4e0cd429d804105be00a410e8679067a0ea414f824b01660cac4ed8a5714b2389c11186fd11d22e3c468432b97aa0f8443b853b00820b7c014811b0cf20cf41d28e2111b223b47a48eb1122624cc11182b11bb60592140c3a9192d09fe3de892e80db0a0413f86b107c221bc1d9887700ae01b47b582e280db23141ca92cf00da0322171c33d0cf2010401483e110ee2f5429d8b1b108e166c16f88ed12661ac41b485bf1e920a54317800513de0e84158405780822f5416f83e110ee14ec014811b0cf20cf46378057074648041b48f6b1d620b8c2df832a85031ac4663828113b6292c14a81b114a90a560208bd505be0f8443b853b005219e43158a0c850301045ea82df07c221dc29d80290cf20cf41d290811c421acc7a488e9010618aa13fc6b1050215340208029023619e41f08bd510ee14ec16f827f052a16ec35989db14aa15cc32e8eb111d208a431546b380822f5416f83e110ee14ec0148679067a0e947108f491ea6101c02b8e87080a21ec4ef429580822f5416f83e110ee14ec014867910de0cf44d483a5210238844f78ab91d0e3d4a13fc29504fe1fec17342818b122314020821d17aa1e5413c83330fd615ac1738efb0d661c9c03c84af05011ace2c488c50d6609e4393833309663bec03c46b39df61f4a351c0270cd21f6a0a9c14f02a618746c7464f83ea01ba195c62f1e9101b619a86d308ba309c0f686c500da0154195406f84f215ac0374041867a0f841b680271ab2046c33c8bd510ee14ec0ca864f0dee1acc02088d91d62244c48083a5108e1df41df83c3036a02dc351816485c72f5419e884700ae1df439e4041867a0f8443b8bd51eb2010496d86610b760ff43d382cf05c6) (ReplayFast.packedGroup 6 0xc51185fd06ca28bc0368199142e028c05482d514260f242728753146e28fc3f78a47112a10e61fe84d88793066450b84bf13a228da001c3a1014e01fc03e807b00ba0164054805b087228fc2c9809b0132030c519800325b2203440c87950f32290c45a8ece800710e451f80c31466164c0cc8a17146e1d9403680a701521fe43758a470e8612fc608800281871d1c58c4003879206ac5218a271f261a2c0018a2b0186287a2c9ca370b263a5c51d4593887228fc05380a917e628cc40c87991882290a21cc1990872285a2b9c5910fee1a843fa91cd0029129e45c87f70fea2c3221cc32b142618042a0432b866a10e2036c07f00fa01ec02e805900b601b4465403f8d8a00fc3ea8b8080db01b450f82e31436219c5908a4680db01b41fe8419065510e61d78b4c870b22a443c432b912a291a036c439065601b41c2432b865610e2036c4390c1610e442a806d21e60f4c1718199142e18048c08b35142511961e9809300f10b561718a1b09d20b5221cc0a5015210e4517862b0d7510e61718a1b09d2066450b807f00fa01ec02e805900b61194521843907b621d43ca833b06ce087425392d70f521c043828a3f0d8a3fea253c84910a2066450b87250e561d143b58592887319bc4628a3f0332285c2328a430ae628cc42a83d310a615041d781f508aa41b41948679144e2d743518a2b2062129c03c80150d3210e2351c5731466212442886570b3e435c2e38795090e1c8c3998a368cf3214c4248619223603cc890466f8332285c2a08575875e3fe22a0c2e3143613a405180a50aea284a232c84911862fc21e0c38b08ca0e4a1d0ca2f06cb17e433742e38a820b8c3378a2e85c715041e084e90332285c05180a506ca284c171813501b2039c5138edd10c612c430b85da85c715041e08199142e0ea45118055146e094c4e4916d097e28fc1d082e2811b07d41d4861d0ed62cd40288e03238e045c6c58079034a023400a85850aba09222a0c3c10332285c2f686010be617f45098a271446242476e88630ed6471c89043c180fe01f403d805d00b2016c96b83c1109e0d3450f800514861504517826b25b21b6473385a50b3a28ac1b98a268a830f041a68a1f000a15021e0c05b00ba01ec03e807f00b2232c0cc8a171f7e0f02337ce410c5719dc3408d0489d313a451785f909d228bc05280a90d7618ac33b8d048c5713a4359460b8bf228ba2b9c7470c5515065218f7b0cea2de43408a4689d313a41cd8a1a89d30d941d28a1289831da45f3436586ca0f0651f8b190743066450b87530e8e288c5198a3706eb0d4465b43658332285c03f807d00f6017402c805b066a231426c86d310f6193a192ca2714461d349284271865e092c961423982de128c6584237869a42420ccc07b00fa016c03f805900ba066446541dd81ce182c617419983ba213c02d807f00ba01f402c807b09824b641328325147e066496b91d514861bf4107823883330c9451f81dd10aa213c42c82650eb609c43ac8a2306ca083c75182370e3e1294175835502de287c3f78fa9148e13a40cc88c5107d0d960ee884f0d4630d452184a506aa19e450f4271864a28fc3ad83a303ba215442d884f10b2099413887cf148600147878a1f043a49b41aa8bfd186909c61928a3f0746077442782711d990c961d181dd109e216402d807f00ba01f402c807b09824b6405380a90eaa3f9c337857314860f043ae8c41043a288c517860f06490b5605180a50ae9077602d805d00f601f403f805903ba4b5c3a791c484e3087478741dd84e2288c3ac81dd043a0e82138c1dd05aa09c41b2886710d6291c50d8b2711262c8469a8675143e1504515436585aa07741b282710dc61d743a1820b0fde0dd4523439d97f208da1bac8930d1628ac69f885c84e30d9410e8a3f0eba1b8c3aa827110d6286c1ce857284e3029c0518743047e09c216ac0a701520b548008a3e85ab1cfc1ba82d50fde291a16ac2d50bda185c359c931145d0b5679385af05a90dd6513859d0be612fc0ee821d014e028c1d1826d0bce08fc07d87ef148e22541fe83750726286a1b2c6e3043a016c03f805d00fa016403d84c125b2029c051884910be1c644318a43144e0e8c3378a3f1e1e09b43ac823f14460d943a141dd80b601fc02e807d00b201ec26092d90d66290c3378a3f23aa28cc0ee8679143e2c9c3f78a47112619d434592f714550d9633c8a1f109a12fc26584c90be63e8433a86b706ca28aa35bd0a10c8a4c240bd43659f4236ec33b8a470d6e28ba0eec05b00fe017403e805900f6130496c86b3148619bc51f86e30eb62d1c7668c350f2a07743ac8a230962289c33c8a1f10ea21cc1ed86570cc228ac51781730b223bec1e986bf0d32214c85d41dd890e1e54371805b00fe017403e805900f6130496c83a30d66290c3378a3f014e028c13a823f0e7a288c25887f1144e19e450f887310ea0f6c32b8a2b03ba05cc8c683648e7b028c05485fd09cd19be05380a90eaa19ba359c3a3014e02a435187450d661bf451f8fe70dc61d7439e8325864a3fea39ec3a30d461d147f3875d07091ace3a2885f1fcd1a8e1d1805b00fe017403e805900f61a8c51f86fd10be1aca37ec3a300b601fc02e807d00b201ec7bc86b3a5ae08a43a78f0e8d470e8c3aa8fe710be1b8c2b9466f8f322072317c2e710e5)) (q (ReplayFast.packedGroup 6 0xdc25c46b380063d7a351c003132d057601b800302b919be01b90388c5700dc001915e8b5700dc2d5461f800628620f0c037000607822c9c03700061cb22c0c003006e26822b9c0370e75154e00187348a8300dc0018a2489f7000c78e44e9806e3c42272c03718c1138e0018f1a88ef00dc58043c9800600dc79243a1806e3bb21c5c03700063be21b9c003006e3bf21b2c03700063d5a1a3c037000626621a2c003006e3a1a1a1c0031e910c9601b80031e6d0c1e01b896885c700dc46a42d7806e234a16ac03711990ae601b88d0850300dc59c4273806e000c58a426d806e000c47a41e5800600dc6b141cf806e000c475408b806e000c0454199800623620c6c00311d90196001806482bf000c474413780062cfa08dc003190d02a601b8552814f4c6c7558a7081070a144394081871e073c1c54041813a433c738403d848629ca01dc307130500e60fa89e0806f00dc1ca804113fe0e8c1cd83a513be278c4ed876500a20d441ba825318c60ae45ba4037868601041928a0b09f627fc01d8037007200f430b80a913be02043718863035612c43ae8fc31e4e1e54394859b02fe08742f3820b04da18041c888750636276c4a683db1c45020605482d513bd01061928a0b13fe029c4ef80830102281c05389df066a27fc3b1804107360e944f189db03320a047df820f25d5029e05389db074627ac3ac8081140e01041928a0b09f627fc01d8037000a279c13a8bc5129a0c6c3a587d308260eac87981ef08a9029e4f587590102281c27d89ff007600f430a8d3d043a08a44fd8d390dc6218c171408193d6046c4ef8081014e276a08dc325141627fc054839b13c601c408d89e681530c94505808313fd029e1928a0b0ea627fc1d1800513ce25344358137222502060018753014e00ec01b80810072262c01e8615074e42b4887827509ca04cc16b8577031a057a020c9eb09f600dc01c803d0082029c3a989f70bfa138c27285e70bd2121c2b685770b3621142d2867513e602a430c89db00060c945058037010200e44c58e95074a38840af81328153029c4fb84fb0baa3b942eb4083800a279c038894c808327ac5038041000627ec3a68a07064a282c27d8083006e00e44c5803d0bfa139427180a90bce17a4298858113ee211433a896f118a3d1c59f8fe513b60e94710416985ce3672020c9ff164e27ac27d886313fe1b8c3ad872309563b343a58041043a13ec1a2827313be08d403c81e502d101064ff84fb10c63b3410e874b064a282c879804113cd0d1610e8231068905a60788169034d0d164ef8273874609ca192c4fb13fe0c941a38345140e23043a59138868b0d144fb89ff064a13ec1a381ab014e27aa1a3c34513ee0c9427d87950f9e281c1a389f30b5e0d9479385ed01510d9668989ea868f0d1c45b8a0f068a34644fb4347864a1f645c08c2109f50d166208325864a27dc46184fb10c22fc44f3833d06e627cc7398a03209227ea1a1c9f7064b17e405442e3890e1d6c3944273807600dc3ac827285ab27ec3a78bc4826f13ec01b8039007a17f427184e5015217a4243856d13ee19d430c86cd026e175a15cc6ef173d0666129882d1f622c9a0afc8d91f81029e3a980a681870e947f940a9807200f42f48d0f0d02187c50740a789aa183c72540a5895605ba051c6e90dce394a03fc345068d01f62f98a8080f707a46fd847a80bb113402dc2a5054e09347e9404f8cd23912012c003004a057c02740598006009401b8b408007000c11f84e905c6286c31580a5147e016c02e807b00fa01fc02c80a325ae029c96c86d905c6286c0548a4318662cac51340a98006066450b805b00ba01ec03e807f00b2028c96b80a725b2030c51b824d04a2029451f80a918ce1fc4593889316ee2c4433a85070c52323451540c3814a28fc523805b00ba01ec03e807f00b21fbc46540a980b6017403d807d00fe016405192d725b21b64001823f05c6286c2748a1f068638fc42385a51a09029e02d805d00f601f403f8059119611dc052c05b00ba01ec03e807f00b2028c06192d6814701fc03e807b00ba016402d88cb057228fc0518a230ea62c62051c0a709d2028c05281ab144e0c941718a1b0332285c19d8003047e13a41b28a2f06f603ec59a40a7857228fc05380a918210ae61d0800305c60f2452382d50fea0c5c52487ef0846098c10582b885ab0e8446283c9148e15cc51182d5144e20d400385fd0a810f261d08199142e1da4462833517ce0f245218003047e0b8c50d84e90b261e543e981f310ea0f6c22d862b87fa26e2305c79110e9164e4628199142e0cd400182e3143609e441f8a4908622c8450f43c98f9e2e0483742d58742066450b8769000608fc1718a1b09d2028c0528335118a2f9c16a8e3f143e43cc90a832599be284a16ac3a10332285c4628335148e34142b98c411446290c3048f231e5a0f6c90a80e7142501b62c4856b0d95000e03f807d00f6017402c805b11960b540018a230bfa01b405180a9064a01143a284e4808b215c022432585aa215c0368199142e01fc03e807b00ba016402d84bf07921d0c31592d685ab000c51185fd06ca28bc0368199142e028c03f807d00f6017402c80a900b6164c96b874d064a3fec51b84e505aa121c25f8a130c32182c315c763018628fa305cfaf0e86212c3768e528b27) (ReplayFast.packedGroup 6 0x1f4c3e18ad720062b6a117c18d026e24f446f8fd6814712c48bd8857014503e661f8b0501f208bc07742718dd21cba117cc3f160a03cc06c80570bf22c2c2f6822f150a0cec1388d410e5e2b5a138c3a304ca1b5c42588570dd21bbc56b905519e908be02b82650bf230fc5828b0b0bda08e456c886b04b23e243f887ef16ca0afa07cc5f9160a2c2c2f685d709622b5c07c86d915b2078e3f38ada81f3015c2fc8b05161617b42eb84b115ae08a43a78dae80af17e42f68b0b160a30fc53780f9095a015c03c818181e606020cdc84b10ae176207cc5f90bda2c2c5828a6f1cc22b5c61f805100ae175c079807903c62b743a380f915b626dc2f9819b0e022eda0f1c76d0b1a14120cdc057187e2c142fc8a6f0bda175c07980791616014443085d50b36066c2a382a50a09066e58285f90bda2c2c5378e6115ae03e456d86d9164a0fc493b40f98bf203e456c4181875e317a07ccb0501f22edc02b85f90bda2c2c5378c3f030212b403c8dad0ab90606375876510c201442eb85d50a0a03cc0bf8079134a2ca4126853f0e422214056844d054103e602b85f90bda2c2c5828a6f187e014407c85d701e601e40c08ad90eca14142a3853f0e4203720c0c5d701e601e40bf80ef0de2145c17740f980ae17e42f68b0b160a29bc61f84ad094601e407980f90302066c06e4181875e380a07cc0f908f905561d68711071d03e607981e31bf6060206ec0051531015e2fc8a6f09962edc03b85ed16162c147308ad7187e01442f9805715b60b9c36c80dd15b203e456e8f9b0e8e352a07cc05104e2044a06ecadb136e1d1438040578bf22c2c15280dd00ee30fc5858051160a17b407c8ee30e3a015c28140f98bda2c2c5828c3f00a217e40aa817f01f208ba0aac5f916162c140aa84a30de20bbe1308ad882ab17b45858c3f00a22c142fc80f9045e03bc0aa422f80e601dc11792830f860bbc7cd854520221d0415041558bda2c2c5828c3f0bf203e406e805102aa175c198855d8ff2390c8db4331987e01442f6901106621fb4418447d9d2e2b6207cc7fb15b1037603b8c3f1616014458285ed0b5e037423e80f90aba239207cc5ed16162c1461f807701ba11f426585af176e17e47e5852115b203742d780510bda1ecc2ec8e9701f2001405c47b381de08bc126832f054111f62d78e610f663f2c2928b4508fa1c723d9c051014215747f48642899717b45858b051cc230fc02884cb0b5e037492587b31fd23f2c2ae86428f6701cc03b8587965236d2265c5f915920fdc26588b70b0734d48db44cb98422c12152c76515b109c626585870a05028e43180a282ab0eb40aa82710e21093e02883ad054a00541278c1c85d7045c45042a580a20eb42c180790142128c151824b0e221eca151c2a305d60a922c1c4ad0b0614124cbc55d17de1aa40e3815693270eb4701498b835a20d24c1cd9b0d7d085637486e3042925fe4fc8d4c82a307ac6fd815092f32e047b649779b8617724b4cb811fe1255652a867714ad070e0e1838c929b19d43238e388acf01944ac434f83a6159a040c34f010124c62588dcb1e4d24be4b1811a8f7706344bf87ba842b1b9c3888214822b216c45b841f18520454487cda513d923f6376826091f724ac13948f790d605fc12c804491eb214c0bf88ed849a3eba1bfc16f06fe035a475c8ff02bd10be3f78af0815710bc05548e99a662b7a470c0f3034d23665ea8a9291ab02741d486d318011f2676e90ec850b0d3414280148df708941f38944897b180452d438985ba0ba60cb8342850b109c954422187362a2a10cc7a106ad052e15d89d881f305e45dd80f906aa16bc0e981d105d23d3207cc5af06aa428447880f90296218400683db0cea224c7d9417d9c262be45758a7b18922bfa0a5c5af06aa026c85081d31e9a149403a817907b22c441068219042223c442e800d0b5e05e48b585d50bba03641ed81d103a619d407c8dc3029605241c4886d044205f415142219c76224c110417d87b603e41428763243605f2142c17922d60f6c07c8e3b07e21ce425e8ae9050a21d225ecc9b0db22a3c19d8bac84432bac6708a7a81f305e404d85af10c6235411083550df60f644288bbb1e9a074417485251622150c10680f885d305e41e9900f0a3231ac5f1807884430ba425e822085d312ac373801f11aa218c0bc82e911ae2eea174d2e10f920ba246bc01f013216bc1638f4d2096145487946fb996a1bec58842e99a0e1cac17a82e891ab05e40e98bba91a74b3c1b348d18f4e1e9408d48cd916e0d2a45cc2b904d922d616b891291530a0408d41b583ca046a03fc0db057100de01b807e800700dc00181b490f7000c58d487980063ac224fc0370006127a41ac0031cad1ffe001803713d11f7e01b80031dd51f6e00180371d41111e01b8003088d1ee601b800317b1114e01b800308a51ed600191848f2300dc00187b488ff000c23f477d800600dc75b4777806e000c6074757806e000c4aa473d806e000c5e4473b8006315a069c03701a51cd600180371a9111ae001803708d51cce01b800311f51cb601b8003204d19fe01b80030cfd1c7e00180370eed1c66001890e8e03000c01b88d686af000c1ab42ab800600dc15546fd806e000c6d3443b800600dc21d46c5806e329235fc0031b9d1aee00187b88d6f000c95344b98006))) (q (q (ReplayFast.packedGroup 6 0x3b7442988630962120c61a8e5b0b9e07140a28743097e0e444fc817f0b36014c6e18f7d0a0a06941eb8e5920fe4ac43fc86d3072603ec2f386012169071625887d3104603cc73641458b9e214c76e886309621d7461a89f910b608743718e79028a26647be8e3b038a0f646b58b58828b036476e875d10c612c461a89f90b5e216c429821d0dc639e43ca8145038a108a0a2c8630962120c76e88530eba30d42e085cf0b5e05fc42d86e31cf207142cb81450f8e36dc17880f303420ec422a41458b9e214c76e88630962120c3ae8c351cb60e442d7817f0dc639e440692b11f8e1abc6e18d8b028a371a2cbc0d90eba218c2588c3513f208743718e790f2a1fe440292b11f8e370c6228505028a108c3508dc6884720f4138c87507b60f444fa41c58b9e3b7443184b109061d7461a8e5b072205fc3718e7914024bec18c81c50a0a014c07982711b6e108c40641c5838a072c45589f90f2a15b462288230b2e0bc436783d70ee641fc922923122021a7a289c8630dd2144a2dec2310ebe35ba1dcc861134905460e88ed081df03bc0a841ab8582005205ec5ed0b7a02f430b80f59c122a1454580f5151a00348518a83151606ac6f58a8e835722dc546800d150634cc25f84d5151616ec0d5884707722a1c7958f4f11b50ee643090a71ad506ae4308a8b0dae1b645438a89096206ac433875d0e524b844da87431cb626b43e440f5801a428c1dc8a8f116603d442386d91f922a1a1dcca85001a2a0c70490a31346078632886330a120ee205ec0bd01a32a2405fc867100620140f38014817b18942de8a8b0bda0494704800d21462a1453f8a831a1e34cc54484bf10ce0784532898b1d4e268c3a9857b0cda2c740d6877b017e02f473d8639150e141c8a080d101651dee08889051d3204da0f0ca7f001a2a0c75386111a1e1dec54386d919b2211c54780bf01ea2a34640866d03c103d607a8d6a8ef71dec53f498b8fde2a323bdc863024a003454189a307722a3c45b8c33214e2a3453e866d163a3b044c543b98ca236743bd83b89243194467d465b9b3a2a3a2dec7f91511028e30d80a28acf3934614400994da003453d4001801200042b345b78b6e196c32b89af026d16de4d98ab90cd204da27acab90cd619a44d9884710f621d20ffcab90c1a039c2e583a50b9219ac33485b7000a2a5c4d98e95026e245c0ff83990b7a27c424484f5004a421a27ac41310de34a455c875509ea183461c8ad507063c548f1827283ff2ae430680e70b9226cc2e5848710de08740ff84890922119c5548acb06b621d43ca87270eba13d20ffc0e70c1a17243358669074a3a540af8953124204dc48b811b13c20da446781ff0501278630680e7074a172433586690b6e172c1ad88471d8e08044f0849c8b7b0e940738ced12ae0dbc19f828107ce046a220cab901ce0e9430485a30b92172c244866b0b6e35444d984410b7a210c100836907ce04dc0af8917124227861168c2f13bf3f8485645bd957219ac2db83a51366211c0ff835b06820a0438c88748b4726cc55c80e708822b2c1d28841108a16842d18e5f1c420dac1f385bd15a2277c24989e10e6a1da453649e1843a26cc24384930e4e057c3ca87bd05722b3c0fe87828b7b2ae407383a5108a0dac10e8e210b4616844d984411596251c4ef8735090e16f453688730f2a1c9c3af8acc93bf2ae407386091aba172a220c609092e172c220866b088d276e1d38ee093b329548208a9693a7212425348098cee20224e6cd65001a3a0c56649c5800a2a724dcc333179d26a619d8bea9343022c49e48ad8b4a22b24ccccb3136925c63b384b10c2e16447308e6c91cb2bc46ce8ad89143142432a863290af210455f85c70b92119c249847d0dc22bb2418c33524291f3633287cc8f873d1c08d47b381ce29720f5c1eb022e055a397c2d712011c7628881b68acf159c24e45ef8bde3e845208d228de338bc6e68e4c8bb702dc0c381628b631c0c61e458d9aa629a20bac17507a5160e24c86551981157623b82728a8b19bc38545178afa01944b8442d813210b495444cb923e09ca262c4c515b912b60cf801c88fb038407488a8871f108c4034331874a296a177c57b155d0afe52a8a97074a3222152c6f515e639cc8e8422fa59e0dba0b0c3a906a2094c89b40f990c21b943e28723096625e202bc5ed16162c1461f85f901f22b5c25880570bae03cc4da81ab15b1015e5828b0b0bf203e456b84b100ae09941d18c3f0bda2edc0028a990bae058419d8a8501e6036443184b10b663c9c077885710a616bc11787950e5608744fc836f07b6334a117c87507b60eac2098de9046d058625885d701b2218c1b5821d1e4e215c394875d15b103e62fc80f915ba015c132915b160a17b4114822f054a2edc3d48d410e1e03640b042a58bf2015c37b822f1a82036456c80f915ba09942fd87f90bf22c142f68fbd0b062b22117c5f901f22b7402b8265160a08a48ad8843249e1c243ca87a9176e21848dd40f98be62c2c26a85f9136e015c07c84610bda2c1461f82a501462b5c2d884a3045e21842ed80d904521d3c6a08843067e0d04826870b050214e44a7849a845f015c2fc85ed16162c1461f82a501462b5c114874f10260e8c4db812509aa2edc7a385c318ba08ba152cb0501f22c2c2518c3f0bda32cc3ca80570bf2) (ReplayFast.packedGroup 6 0x12cc2ee87031efa032c1e9424989f6230c12481f514aa222c1ed83f1152e0cf484091b51571092646184fb04e209246f88e768493230c27d827115a2222c4b486d107e215b42c58aa90ea6092440d88950636355227dc79506a62b4c1388ad109f607cc59489b5159e2b2c6778ef1112622545148817145a06f417e852593420a2a27dc79506a62b4c461827115a21b442b68815188233ba1a9c27115a21ac44398e9510ea0fa427d4271918a09c4411852506a61b42292c6751126381c56a41d39046209446287d517ba2e040f9845b0da20c640e9851d8ad600521a9c1ed164e2b32138cacd04e22aa42c888c50fde2c9c56a81ed172d09c65668b2704e20e6c1d183a5150629b452a841d0d6909c6138835315a62b2c462888b12d20f6c1f8858f152e3dbc76c8a6c8a2723144ad896886a72b2c3a686b1159a1f9c1a942718a2609c2260c3350981144e4628acd0fde2c9c56a81ed112619d40028a9708621b42287c90704e6224c44a8379860213fa1a9c379159d09261d483af06a506ee4d987af023623bc09b82b50d6221c41a185bb052a379444986750b3a17cc0ff81bb14aa0d9c6b98249067e0a040888ba1155113ee4d98893112a13ec09b850f12de02240c48b6089f7204c334853315722054566875309f633ba287c1bd023604dc0f289390ae61544880828a89ff1e0c3c286df0a5a1554497850e89f7005c55444a18b4607fa05dc8c31702177c22b81f30175120e20a8e5c888302fc5664423817e2b521c8ca8314aa349c70c8b3c86f31b645658ca713662b3c173862f19360de45a5438981260f4a1bccc4d07110d4e4ec8a82849f186c0c0824f05d707a4175434986c221d2184c61903ea01443b281811b8e0a8c03c42b5872a0e8c536839b1506001454b841305690bc60028a9685af0cd422f42cb8a660ba215ac8f315990a4e25683d0851f0b5c48d40ab90d2427c3fa80aa84fb19cc56941bb957219ac10e81bb0bca29540ff85cb119e2b44243871f08822b2c43a8aa90f2a1d9c39341bb824a2ae43358669136621d413e82df0b9616dc1af80e1120a13d463d873508de06ec7d0427d8cd619a42dd85c506d20cfc1a0887505be16dc08d89050502118c6e481bb8bce06ec088403789221bfc01b884684e33104569426195e60034566422f95960034575420f821e0de40de8cdc838b3c540f28d5f0235067619d8de5108e0f8c8d483791abe179c27d8cdc828b005c26a8ac718162a44531810701ce183496793011352128421b85e7037a09b44af8349098d04561d780ed029d01061a98ec2802f1d743718e790082144c00b8db707221d743718e79002e0454258878904c1005e020851309621d7408a8f270c36218c61a821d0f9203647be820f028a0d5490980171b520f4c1ed822e802f1d7437181151e4e12c40208863090606743e48513028a03c413d820f25c61bdc8b18bc7002e186c7be894d17a50516107875d0dc60454793861b096201044318483033a1f247be8513186a13241308703038a051413e8d7d0aca0f5451a92f8841f083c02085130dc6218c0ce87c904e2045442e886710d640aa107c0410a261f24107827186a24c42107c75d0dc60454793861b0962010473c886309061f247be851322c61e5442e886710d6083c971827b1f9a2534138420f80821d7443184b1033a1f242898c35028a03c40d081c505260a3c22a419d8082144c258875d0dc604548b18863090639e43ca87cf0fa60514107885510ce21ac17882b51c7206741e98271a4c209c495f419d833a1f22138c2cb04e10ad63ae86e31cf21f3c1078867022a458c43580410fa612c4289886309061e5418487c90cea1aac07882b511ae49845ea92be85e31d743718e79041e219c43588550fa61d2c020851309620454793861b10c6120c61a87c901e209841788b270a4e074c18442f1a19e1474178420f8eba1b8c73c80410fa6144c10784c9072303c43e4420f80821d7443184b1186a1b8c73c89d1104635a20a2c1a50f9101063ae81151e4e186c8b18863096230d4020874b028a083410787ef25320bc62ee8f7d05e20f5a0dfc675061238e20a2c75d0dc62fa2020c75d0dc60454793861b00a6218c2588c351cf207140a289b50bba03c410781bf008221ac5b140418eba1b8c08a8f271cf205144da84b110c617743e287d90c36014c0e29163186a0ec4078820f13f206841788f7d07ae01046418525129a224a0e2c11522c612c43ae86e31cf20b94130855923b905163ae86e3022a3c9c30d805310c612c461a8e791d46083c0a292b112ed05163ae86e3022a458c2588e7910c61fec42e91dd0e7e13fa08ac4b1028a175c43186170eba1b8c2588c351dba214c2418e5b0e86045430d85ed097e16bc2cd81c51dfe2a120e2c5af0b36178c2f3810712a904560a288531dba218c25884830eba30d472d839113f216bc0bf885b0dc639e43ca81150f9e1d2c3f79309104220947bf85d70c2e042c3698bcf04e22a8a08ac85b028a214c3ae86e31dba218c2588483186a396c3a184bf072227e42d7817f1cf21e540e288a50c2e1b4c1c9811d0132108c3e281151f01108e13888e915a507160a284b10c36175a0a2c8531dba218c25884830eba30d472d839110b61b8c73c85cf038a051421180f31f1236dc05592f88847216c3ae86e31cf2)) (q (ReplayFast.packedGroup 6 0x5d413e8527173a1d042428487117a31dc1644073869a10a44348035072601cc108830f07964aa2039c073069a10a41ed8869006a0e4c142819f04a6454a0cfc073069a10a443480350726067c10586411491082e1a6842910d200d41c9819f071a27b412d801504fa11245ce419f88520d34006809b013a006c401825e80e70d3421483d9033e0f6c01a82850fa60af4434834d08520e4c039831709c101ce43484a7069a10a41ec8393001a1ba4105801b039a4274392886300e513863f7825e857b21a46fa4073801a447a01ac429069a0034039803507a101ce15e8429069a0034189801da5520b1c039801c857b10a41a6800d0b660af427045b3a306006a270c2a909c21656350859489c30d34214800d0a1a375c14284e10b4703ec006802d1a2e343c56d85a30c521e143cc8ad90fde30922d1c0fb001a21dc62883db184a2f943fa81c9002913861d58c3e850b0a14214834d0b4616cc2db84e1255116de006801d00e6067c6be82068b6710a41a68869072629244018af08b470a14214834d10d2003400d82110b460e4a00dc3d100360f622d1c34d001a10a42868dd7050a0eac08e428588520d34434800d013602642d181d103924a1c14283d30a1a35da2d1c4290b462c444f68af08b4721a41a68429071a0e4c04c809b003e09f494385a30e821cdc4e485b70b66303422483d08b6f003401685a50852121c25284ab156a2b146988c391a5116ce4bf87268b47026c04c842f101505d61aa81748b431fdc00a45978c3624c22afcfef1452233c6448223115100860108ab2899700340164397872e0cec64781031352090445c420d841a33e2157c4cb055d156657a855195ce14fe2d283e48a4711c415c450d842200d46f440418de60102284c34d201913ee160825e89eb143428488a8895b08747b244a190c218c2232c229209a35041b381930e75110609b8dd0857f34b475f41fb90824192063c4d10935025e3738ba2805f0d0415c402d805e2b24566802d15a607ec56782bf15aa1fbc56887991d2a344c5228aa9002e2b2c04b8cef018e1b6435143918d0e224a186c22923c507ee56687f9061900b62328441159a00bc35388b70fde1fe45688e4d159e12842568acb012e1e5c0168cef102d00b65368acd005a2a0c1cd831b03f60e3c1c844ad88ca00bc27786a6894300bc23286a7159a1fe456787ef15a23bc42778aca88cb2b342168ad50882224a01dc45908aa230401d4441959a00bc33a8e39085b22dc402886710064062211c8c107e21064466909f1c9a23c467188251be50f261f888b7119a4b7c72681cd169d0e861f387b118090c3615f8ad485e303ec4f642bf805e306c564401b833e006a13ec1cd0859031e5658acf05ce3712016c27d152e10a40168a551006048a016c02f159200b456982bf0cca199c694827d152e1fbc568834d0852318c53682f1136604941868acb018e243c0bf430d9e8e08a408d89570cde45ca15fc7ef15a200b45698c511cd5031e43180c684fb00bc13e802d805e219c1788ac91366108c45b85670ff21fbc0d481cd159e2b444c88a97005a094c53687551de23b045658ecf0f2a26d40c183a0805b00bc56488b7083e159c0e68991152e0cf464f81d1035226cc186802d07260eac536884f14aa0afc3aa8ec107421e543cd888707b6233c1e4442385e200bc1ca83a314da0d4e129830d916e28440e8856685e30bc454b8b79000a2b4a178c867100a0d342148b9d100600541788dd7072607242248be485e31fbc568825314da1d540178805100600543fc81a9159e2b244d98b7915a61e6431542b58c12125c22390150b9634c407084530d650a56272884706821cb4138d0610b9509264e9909683ff185461641bb8eb214d429c900881970d342128035895a0f62017c44115aa2f0c566842304e22b444d9824915a60d4c3d887af0196389409b889504e209245698ad106a61e6456782f108ca13ec0178acd0ff6048c54184090ffa00d40d48f1504e5048e1d5834d024501d603b80750c32218c0ff86cc819713ec1248ad306a600bc0fa827115a21ea45658799159e1b9417887af0f621ac44d980cb0b76186443183430d9a16cc0c181bb00ee07fe29f91210e4205fa0ddd1db0a45032e27d824915a60d4c01781f504e22b443cc8acf05e211943d787b1112226cc55c866b026e225444981bd03fe032c879845506360c340dd856d0abe206c4078755052a29b46f288f31505032e03a80ca83ff09c4568824915a622544d983530f621ebc335813709f600bc1d58a8308120a52065c27115a21ebc3d889b3157219ac08d8871056a1e6456782f108ca225444981bd01960da42df8ab9056a0da407080d906ce07d44d984f5043e0a04132846102a62b3400e912b18d637ea065c27115a21ec43d48acb0f322b3c372889106720cec54181bb0abe14fc09191ee805f09c456882b50f322b3c3d48acb0dca0bc43d787b10d6226cc52a80cb07b643cc43b802f1572420442281fe805f16ec43184b306861cac10e802e819709c456882b50f322b3c3d48acb05e211943d787b1136629540658ab90bca18340ff84a12352168472f806510e2256424e85cc88cb120c3fd8acc81971b94279817f01961544255852306aa0aec232455190c61cac2ee821d01b23df41b5833907a5032e0bf886300ea) (ReplayFast.packedGroup 6 0x44ac8005093a172400585d282b34b3c0a881d700f62a1471d8051072a0564540861b04c6265c3b28a8884c710b4544415989961934404415180f62a14265815101b205644c2903e82b301ec2658e3b0c3611ec07d80571c12345a0a8c07b150a38ec1ca90e31bdd01ee71d8051072a07d430e815102b21cb42c580bb00f62a4445e862b08b20cbc0d290f307f501ee03d8e3b072a098c54480510c3a2ecc0fa90af03a2460407d81590eca314c184874300fa214c84685ee84c738ec028861d072a07d40a8858b176603ec0ac84bf09d60a8c03c80f3218240fa03dce3b072a05442c2861d03ea1cdc03d873509a6098a03dce3b00a218740a88585072a07d439b801502b203645448765049a140403d8487094640fc03e8c990b951cde028873682a34b3c71d839502a11cde04c90ae8e6b18740fa8051049a132403d90ae82a3187402881f51766054485746d591861b52396c61d072a38ec02881f51bfe2eca394c173005917e61cd873289c320ec34085f90ea615ec3368b1d182a336c0d684b19d3220d2165c017037e218c1658729021612c4270879515e6224c8dd88a68e530b2c00b8c4109c22be469a83d922c51386577879915e10b2e0df8053002e16ec70086b10c2e3104270874515da2bcc4df8aef14e62bc443a8cb9102a34d4165887289632be460d8ada87470e8c06441bf8e52218c25880171dba458c27781bf15e51ca62cb8edd0e52458c3e48f7d025a224c33a8d350bdd06fe0df88928e53132c00b8af1002e3b745768aef0f32458c47245978ed6005c0288596817b3b7405e8f268e4f1b8c4e4875f24521c8a38fc17b0bdd1c660e483928a07140c2b4907a8dff094c01144c1918a1302379c5e503da27922c4c5890bbe1b42374c1790bca1b9e1e9885b0bdd1b361d884588d6b1b7c35a46b78ed2231419a81ed17ce2f3a35ac6e108f904560f781148d5f16bc106419f90d6094c6de4095866a067c04a46ab8ed220fc408831906260f541e8817310b2213c622850c87130d543ad86e30a1a1a941c446a78e9643cc3538417164d1a9e3ad86a306aa218c7668e170d460d544bf46a58dd235b2157c301055d1a8e43186e709561c8a34fc6e30ebe4ad234ec3d924d91a66283820c8ce7104c1e882370616115c6f493068cd705e41e9464f8e0a13942e5464b918237c2324c20d252a00b2323cecb168a461c2f746458c362f6a2a7cb8d14ee1d64559401980322b0a263c9c114c105d62a785a5098e258448581750221190e0288bf48593211c2d284ca814725c416487d3014518d696784d91c7518c671d88bd08420ca4315c395207a4b3a0f0c5a503c117fe1d29281000a29822ebc86b0dde09640dc4535902e14d440d4073908201ca229c6770bad017e02f8452825317fc094462790863b1a2dbc4130b6d180e3138d2a805b192401645ef8c8a00b20bdc17b005905c60b8802c8a37146c016416d82da00b20b9c173005905e60bc802c8a2b145401645e58d3a00b22efc6990059147e28f802c8a43148401645198a3200b22d7cd3f00590f662d7802c861f21a420c8df5069a0e4c1ec8211061e097c4c887f9001901ce42180728baf19342f745d3804e1f7a229c53708a5173e32b8d8485570cf415545c197721c622dfcb9b0d6d11263718faa887710ec1b4405d889201722dbc3ab206d050e26281428b672314327432190d60c822d1c3a918b115fe1d590a881cb1834072453d897a43ea293c4bd23fd14363b486a489db167c45043a78eb2276a0ffc3a703fd11f6013847c89c3005c498415582de0552231c4631b2512d63ac9008887b0d34276442590be3c32211c0290e69106e431912082271d94089441580561cb21e5c4cb1c9d02be58280ae875b106c6d142498492108a091c6d30245060630d818082c31d940b0438d917630a2193c02910f501164298044862f0d3421242e5917a14f2164c61b121100fe461803e857b1dac8e342a18eba0b920f8c61903e10a4e3268602850b1054193409790c6025a13ec4a5111d096e3f4800c841b190c016420b8c8e00b2103c64b0059067e15083af00a905d67908634819719bc42340738db61b7437e401d9e7243ea00dc051132d003600d803508520d34006817523ca032c00e85b3055210f41a6800d0852006c065801d0a1a00d40ba91e519524704006802d195216540394175803621a42538429069a003421780cb003a16cc15487f5002a045c61f85a28037006c3f7819f173a22f401a801b069a10a4434839304a6479400681750059067e01a801b069a10a4434839304b6094c8f2800d005a1a840bad1c10bf6367425a401b90d20d342148393006a0034016801b019621a41a6842907260af412f40cb81320274214834d001a3f3c18980ca81ab35943c18a75209a2b9200ed2a9003a0a4a039cd9d0bf5006e108801b0c82129c578816915b100d6214834d10d200d41c980731bd2081c5f2830f181a08340ba819f04be1b8c874872b08f203520cfc035057905d60398207069a10a4434803507260c3c6f4838d001a22444318175094e138412983ad181615fa0bac073040e0d342148869006a0e4c6f4830f058e083460681751bea174a0bac073069a10a443480350726081c1878965069a10a44348035072601cc1038de9061e0b1c03b800d10c6213442582850136))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72c106906d06c5117e1f891bb0ffa213c3fd84830cd60052225c6630cbe0fac0cc89428843197c65785cc88371b8c690440f8c32218c47a85d90d3e03cc20d440d9bca224c2b98894853f08c4126829e87db0cbc1f682bb16d90f8637281f50442120c1d083ed20d90e860fa83a10a3243cc076807887434b4439080150b5e179410642218a3e1c8411041d582f20752005c39b00150de60fa861d04f10db64a38de5026e0d221b1c51900f10d2678a8d8104e50ca626185e8863301443b68c3b05e60a9a184c3490e1d0b1680f8eee854715dc40e405d83ea01743ee428383de03b202ec8c300ba1f842a386d481db05cc16181a70b5e03b413ec521005904563af80510c3a307c2de91dd002a0a846fd811484f30144701847b0b7a484c264827c847705b42f7405d865e0bd490a405b909a2c8c2d7400b9c760e54967805b00162a3419a876900ba2a4426588bb071e03443ca87cf0fa226c421080150cb616cc54240d191760cd413c85a080bb306c02e8a8f1c76016c0058a8d066a4b3c1ca8a8508be1304068405d80b6002c5468f751f91002e02e800b246e225c11d8e088017002c8c4823b150a15ec30783a51346132c1418a8f0ca224847138e951b3a1af433e87af10690a0e277805a84774b3c0fa800b23121d4c02d839504762a443188c41151e1a8445e800514fa106422c845d06363e64033426382e617ba11dc89500bb016c02e8c4100b6017470484ef25a5017600591890ea6268c71d8265151e0174542857b000a389c74a813f037a0544548840f099625246ce87af026d04fe49088931bc5017654783fd259e0e540fa805d000a29f409f8459117a4b4a110c5af0437147c0fcc5df041904fe547881300b64b3c71d83db10ea1e5493186e5027e40fc79684cb25a504fe87988630c3201d4259817f04621caa068d0f3017901d61f683ef083501760de92cf03ea2a3c1fe89a3072a001474a8a7d00ba2a4420784cb117a25242ab8459026e14a4879405d951e3a5400281bd1c76099402e81890516103447c893680bb2244547800514fa06f433a92cf03ea0ff400591890ea6204c02d8395102e206c3ca92630ae21ddc17c805d08aa0f6c8798075207e3cb428c87210d5d01762b68a8f000a29f496781f500ce01745444067889a1b4202ec13f05361ba202dc00b23124b3c1ca926f0e9a016c02e8d7503f207d403383fd08b21154461831b1b622a3a033c0d100cd07e602e8d7501a248dc02d800b231249bc71d8265072a2a140fc81d787fa075a0fcc0d1246e382444b41d78af61d340a88b1d03ae115418d881a82a31a1c342881b1d32062429240d180b6002c8c4926f0996054454788b701a22a141498c2115010546265805d1aea016c93792cf072a21bc6d58a8503ea22f422c841902a20f8453e405d80b64b3c71d8395066a017454888bb071e2df422b405d80ba4b3c1ca805b1c760cd445f8a8f03d23e5431792cf072a016c71d833508be2a1445f8a8f0ca249bc70289a31e8e389c08d88f9000a3e5444a8893044236640de83790819056628c820c80bb4b3c1ca805b1c760cd422f8a850242115202dce3b00b601745468763151105261fc83f117ba433c18c8f1f0a25017602d83db001649bc409876f00ba05441f88a7d1ad6002c8c48a85074a382458e866d013a2a4426585a51cf61fe4110409d97be376c762830680bb016c00588130ede0f6c93792cf00ba0fc446180bf1ad629f491b809d17863f9204ec00b23122c2481f8c991de63d2c1b1826280bb0f6c0a8926e80b72a2493792cf00b601740fa81e9150a2c9c0a4405d80b649bc9678e3b00ba2a1404e814902b2226a0a4c00b2312183c02383db0e9a4b3c71d8d750af605442738487092e2a0447a88610291027600591890c1e011c1ed874d259e38ec04e8d750af6139c2438497150223d40a8887f029317740a485d4813b0f6c4608a8f19361f9c110405da4de38ec02e8329063218ac04c809d07b6230c5478e8d1936088202ec3db24de017446188c5151e36846ba405d80ba18d40acc3fd0fde019e44a923680bb002c5848d7507b649bc0a8926f00b638ec1fb83f1017e017411d82c502b218ac14183f11ad62e0496780670dae212c42388a30c3232620accd45246d019e6ba800b231249bc3a68e3b072a0a7c18d8067257a205a033c06704d61e4c4248f050e8501761f88a7d017e48dc6b5800b23121d346ba83db134638ec0fc824d0dde098c10e83630456017410d82a9220a0f0c1df8e7318ea125c77987ff0316111a02ec0bf109e21541358dbc80b738ec1ca8c1f00ba016c18d833508960562131c00b23121d344d18c81044239cc737836d207e03a40708eef05021cea0acd26f1aea002c8c4874d02b238b45424159a4de0f6c6ba815107e229f46b5800b23121d3496783951612056430c903f1932098c7cc86d084c7002c8c489a30cea1a8491b8ef3108e225c78a80e108ee0d920acc1571d5e1b3a0a8cda1151d01ee1fc827a80174b3c03d8a850016306c91b41138fe2044a05ec00514f9002e9678e3b00160cd419588bb071e448a005c4cb259e01ec5428e3b1aea0564547800b0c0a2a0405e8dab24dd002e967807b150a132c0ac8a8f0ca205440f78d751c7613544d18cfd24de0af405e8079207e14a42cf865119fa0e848d485c700ca) (ReplayFast.packedGroup 6 0x3ec0868a5f08ee2cd446f893914ee01341148ec11fa9017e0cd8b670886273c5638afd1522302c575800f156e0cec66085cb202e0654070805f019611fa221c4eb04d62d9c0cd84430d8613d405c46c38336002c39a8f410ef20ecc14d8de50d862af4556834917a2151c4c787728d87379419d840b04e61ae62d288470ba711dc2a3c10d2119110e13587891ad602e47628b211502326453f8c7b120e3c541398a871e82002c7188ef30db6110a275c19b260a34d40cd800b0a8e35ac6cb88930e3e19d42758b21017113ae461907f09d60f6c5c0859b128a0da42948f451cf6211c115883b1581151e46183f997e20fc4426884f051f222c11cc893112a19d41fe820d216e41aa0cdcc4100b9040602481ff0262077c080828e80bb0bd473988c310c22fc402e8d651159020611c8161227e314c0cd405d85ea230c4308bf100ba39fc08c904915d5017635c85d305ea230c4308bf11ce61c8402e888b12d20fe42a3808080bb3624040861900b902061d4886b0d86121c040817f0bba1f1e7bb870302de44fa390ca391b1a2a6c68f8c808d730bd473988c310c22fc433ecae715ea2a8436c8e848ba731042e9466b95fa2a34550909b14bd174e17a88c310c22fc47398d6b0ba62a6c8248a9e8c93412457a45d38cd613d6590829a85eb230c4308bf11ce60f644428c4118420bd48358b810c9231b2246c59f0b92171c5a484f5091a174a27ac59f1692172415c84f5122206da31fc67d0c7e1ae2214c59f08a6211a1e0c859172a00aa19ccabb10d22b0436c8e7b1cce320419c8a9519e210a412988050782007c954465f8c9a063c2e386771a6634bc6e4865f1cc5135e23e81fb06d5109e2298ad682eb211c19d8a88824f19342e385c90cee34cc8708d23024e372426b817487af2d242cf85c709223d1445a85da85871efc3d882c30a321f1c39085ae858728241a690cd05860f4c1eb85af084e0aec00a80790a3e1ca232fc65f1d25176e2cf85da910733b40738c7e805700ac51486d91c6213944238341082a172c1af91aa844f1b6411345db8b92176c7ff402b9926220a014d1670e51009e015802700524212084c10903c9235e115847c919b3bcc0708476917f236c5e688c8917309cc1c584e900d122ce39b8ada8e1b211c915870c91571f9c55f48a9992628a477484e5023509c61a0841504e12296114859f0db239ec19f834114521c2c42c841491473c1c44548a190b2160c441ca29023521662cf865920b9164e3ca8bdd0e121c1c0c185928623425c426888717ba220c0b9831110b217ba44fc65508f9226e56086d91579223e2f28b26910f05e42f285ee91032b1c5758a9117062be243fcceb14c5145e847851690f714dc35946e796e6225444983fd0cea1b9a0dcc6eb10d61d9412983510371216e1028244901b14d440645398a7214ec66048598bbe005241ecaf523ea227a41dc6db08f91cde718873690673d1451487368b031acc2c0482b908e48ac5c5427d90b609f40b7482380be11fa410c5770a762072408c17300f11e263c487fd0ff6203e2f28014901b145c40d47898ffa1fec00a8179041617bc28c8789109a434a38bc6950e2d200e0b982c28fff327c37e47df82e643d23eec6d9165e08ac11187368dcf26d444081730dcd110e07082d48043110c4238021195a0d7c779444396ce1c24115822308861cdc5588c4d15811cde4498895145a06f439b444388862b0a38fca7f151a2a2c66b8a80883716bc38f40438ebe106c47a80428fab1d7c476402f867e00ba164cd191531095619e82c8803f007c0b784cb1a1e03ec12a87d48fb3015c07a833b1cf6467a3eac25912f9194e32990508fa329fc1f28ab08f9f2dec56d47cb84da257c7cf452590c240340b785210a4906ce0d986488f932b5c3a68aaa8f8f146401687b182f23e5236ac6251efa1b542ea479b82e61b542ee882b0ba91e4e575811920922be23c1d0791d051dee371926c8ee724ac235476f9a6a2bca3b3c3d91a6a0d161a28af888db0f64236820c8e8734d41ec4741978608322d8cd890b611cfe5758af90a7e2a4239bc2af16f5089e3d182268cb721841ec872d0cb6176239acf3f156e130c3448e0c8e5b21841ec86470bb11b560168ecb0bdd1b0e69a8f968c8f21841ec86490c8e175234fc15b17f519ae57c8aeb15223254552466395c216e45484227844e1c220fcc51b03f1196e28c86488103092c04043298d260ca231ac1f50c3240122f4c6d90bd118c608c8e82868b2bac1ec87790b76273c1a28d9515fe3674380434595d61b642cd83450bd3399c552434595d61b646198afd0f2e413453d859b15e639ec03892a2856306f486c418790c21e548ba8c3310c21e5456d8d1907b22c948dd818707b62e0454f8ae5096620ca0c3cadb15ea2f5c3d587ad10c2270c3ca8b2523760f6c54f8d5917be0cf42f4836504460d1448f8187056118ae430841b096636d22f4c33d06d20f7c39d8ddb1d8a16ce5ef81e48b430e7c57c45718b3e40522a3c619118607d436a85472369149625188fc8a0300b45b783d489f32c941ec8861134a1f2c0b987290ac6148424186c289d7221444482f5041a17bc5b484f889a70f6443084830c4a17647be85ef0ac600b2264c51f041911ee28c87928293052426c43638ff61464016820d039a3a320e5c1cd02da)) (q (ReplayFast.packedGroup 6 0x22540738cb908123d9c45c4541828e142c53a853d947a297228fc2390012098c2fd83f12316015c68c83d9164a1a643ca8a7514ba41343408841199513d609e884308cb1cf482642639126002411c82630d022b5c5428abb14ae28f453743c588ee119213fc861088508e600483c504fe08e4004800b0766033c60d84f48a171e5c514873689eb2b5c56e8adb21661d1c51488b284ff002413f823900120fc406784f509f3110c426884f174a13244788e4c899313242f78179002913d62fa859f1a32002c56b8a8514ae2d7c19d906719d911b65728ab10f663d721e9c443109e213443e8b29140a0f4c394851f0029110e1f88443134a200c2d7444387e222344d287290a42147c3c683550906409221ec5f515ae2b7452b8aab16262d7c2e6873d1eb90f16449805d1c12305c453423984720eee004827f9126382459088a6847309fc43082631a6a0f648dd8d8907760d5411c43bb89461cc2131c3f11a6a0f6427c826307710bd62d2853c84ff0bd413f43ad88ee1c1a17ac0090c4a0bd41bccd35036721841ec85d503661762190ca8d098a4b1a17ac0090c4a34d41f8886109f211b213fc7430012189443085d904fe34d4323427f90c246ec2ea85b10bb101765ab8a988013310413f800900ba4822014c029157909fe00485ed118609fc92481f517861b3a0d5c26b109e230c24181ab204909fe69a82f480133104004422b875e0de20fec303074d057619e868b1cce327c42c8ec109da1b842a0813702ba142c3bf8365078906ae1e981aa8337275442d8e3e8177125c779847f01c219ba026cc8111b6232444a889316f639ec0fe830105a20eec3ab403790de03846b9836905ba0faa014cac1019e3d6a010c84704e60794136847708fe00dc6b9400980122bcc0048ae303360084004802904d6230c424884f009a02e413f8ec5137e08ac51c8e67074a0eb455f8a5b1e2a241c6258273002a11dc05d80e10d163bcc2fc427f84d6213c42485a5019602ec51c83ad002908ae76289bf1e2a241c1398e6709ea2afa05dc26b109a086a026c3f10826264421e902509e60eac1d482c104be4c3a014cae304d6213c426804d1932169459091f107e23fc45948173005101365778b07001626fc55f805f009a174c544405f9e2a2a246f28443119a0d22026c26b0d6221bc7338dc101720fc47f8879516521c1c384818304561602010c0090336230c6b2802118162bac57c8d6715fa399c7788aa514f60ea421e40218012066c010804d1aca2c1c571805f0b3634d4411405f9cce1784576404d95ce47d402f4021801235940cd85d1009a34d4010404d957a2cac5434021960e19ac419833b21f900260cd804d00422bf4605854304d6213c05d800907e6318c0cac41d1d2d0026552826b109e2bac3a38ac700123ba42c1827f14f608a46b989cf154a04647608195108d02ee4618991087a02ec1d5808e84ff2bac56389cf075201c40dc913f154a046400780fb04fe211a004c26b109e1d1c4e788c30d6221bc3c480cb154a04641908ee9001208a42fb8ec11ae61acc08d8ce90cde1c14384454395fa2bac57c828f8db2399c7788aa500e229ea13fcb3b0cde11fa0cac66f023502ee135884f227e230c1f884131712222c94583371bbe2ca2010cd350041017e02f8af4804301340ca827f004202ea13fc26b0196213c19083a28043230c026819503360a3c419874704fe1dcc6098020851f230c1ca843d107906560268195017609ac3c480cb109e1f2c54d40bb95ce21ac461889511260ff433a828f0e420ea463180bb218e410c2a186ae851f2fc41f8834d109a0a3a0cac04d032a09ac3c480cb109e02e43e5ca3906430ea41298320832b066c02681950f9620ce2cd88238d32167456046999126232433a86988f971d1c0cd8027009a230c13f87730043008473d88470dae05843908a75087a35041d587b28ee71d1c421833d0bc22a7c1f880711116356c53a45e18f2e20ca010c747004239ec4238ab1092e3324779901707f3402c070866f10450086421833d004109fe56080190bc106568fa805f032a2bd202fc8c30db239ec066833d07522a840a38a7707e208a48eb888a809b002c0cd804d07f21de402f89cf158e2a446058aeb04fe065438fc89910b2160c19d88471c621b6c039822b0f5a0d9c1b58d730e1e0f742e282b907ae24444b386890e39032e135884d01951c163ca87050d8739f4445405f87f2017c26a819b0d862af454387171b2e1e247078f15165637943e546c383363d04361829b0ba7169479f8de50676360442385d304e51b0e0058f4104d61e246b580b91d8a2c845408c991e2a31ec483827309eb11dc07081fb1ae50fe6026805f09aa066c461888109ea365c69a83f889eb1d1c3358d3509e919ae5458c99257a178636c8e67106513d60058f4107f235ac27a85e123e113d673d8ac109d73c54221c33b0e2e1d1c63d8de51c621b6c136895f05723e7c08690c0809b017c005819b11862bf45618ae7151a47d419d8e7b15ea09ac4278195009a051c74b83d30cd62cd40e891be87a70fc420b888b07a605ac594404d8d160cec73d8af504d6271c26a88c3009a02e442383f110b2160c36d88990a8e222c03980a90f2a08ac313870e832b09ac4268e97019717940ac85ef12d205b4594404d938e13547338e9b220e) (ReplayFast.packedGroup 6 0x76c74c87ba8163035437283a901621dac8ac8235039502c63e2885f110a1b9402a80ad9eda2e041fb844d08f6146405880ad05390a0e01b87c50012217c1b2810b05050d9601b885f04321f14179800901f217d437b85a515b2197c55f432194ae3ca455d42f386ea1fec393419f87521b8c3af8c1f033d0b2e23983db1ed90a9e52f85b91519086660d800901f221bc10c42839a32098e00491bb153103e601b80f9059603e4004803710be189469a83d90daa176207cc2a5006e03e4004875d0c4a34d413f865b12f1086602b8f41150a295c10b8abb1a6a039c23983992126422c16e887a839701ec7b641c18f8a18ac152418787e2217c3ef85ee806f00dc090c0090be102762099024806f306c01b404b80e20e1a01bc04b006e002456b8adb21661b648268a6f00d62a6492789b7190239ec11185a70b520b5478a8365112901ae0388ad8809700dc03580090096027454d810b15ae2b8c09081d6813b00240258ad7038200da025c06b006e00240c382190396042c582804b024a0dc47628ddb17be2afc34084e10e65012e1328747075604940dc80571d8a376c5ef81e511ba012c04e826319564932131c89707fa3e8c37f409d954e1a0458e866d01390866004803700d6061c5eb83fd0396042c15281d784a61bfc7d8912a839700240c38037070e070668c80d4830f01ac01b800902b22a640858187160a0eac56c8747157626dc09281b91b7e2aac5898e671de60fe466441878012056454c810b07562b6443086eb1a6a0f641b19161201a2e04290827d041a07040e58e4c82b334d406a406b801201ac8c540d587e2104c4c8834d09e62e2481282c102b101ae00480d50e8e061c03581d70746042c01382f300521d1c1d1802710de142c3d98a751a8233841148843027a2d0c22541d7801203540c3806b0e8e00dc68c826317be22540eb928106ca24ac45f83a514b9075e00480d50bea1d1c0c3803700d6086413181d71539098e1d483f1082626441a68b71204a235422a906d06360b1c40b8d4f218d086613285f50e8e0dc40388bdf04c63b146ed827303ca24ac0eb8219074a266c52e88a1117d075e3a38ddb17be3b14139892b004e0a0c77481d700562972141cac11a3222fa131d281153e142c88a406b8bea1d1c4db8adb14ae2aec19083a500d5061e00480d50e8e00dc0c383a30216009c14182f307e2104c4c8834d09e62e2481282a7058205641318abe82b305e40b985af002a01e42b5815885e70e8c68f925b14ce293c67680e709e90a9e4c88d1902e60f4a141c7470746009c52b8abb14de039c1148d4119e6210c2328cea84330e945294187801200dc06a83a91836061a0ebc33d1dd2039c84083dd06e5061e4db8abb087a06e456c40d58012462c00480d5030e306c3a389b715b6295c8598a990f9e493c1d291a517e6119c298855f076a22520c3c0d50012061c0858009070d061e0c3800901aa00dc15283a90372189468c81b2830f035401b80091532042c56c83a9037218941bc40d58e8e00dc004899116e203540eb83a281ab002401b8413069a40941548991019a1f3c5b8874703ae00dc209834d204a0aa43a38767043203545bd818684332644430926d0dde1bb468c817a83af104c1f888610752115418d8db32375033620983f110c213cc0bf8509054900de01b83ba80d73ba4015405f908e02ec3ed4037806e2b9c02f8af50db22a341f880cd06762ccc0358c9d238101ae57a800915ba2b9c1d78551164a1e5403584870a9225443f08ab3065e0bcc02882a70eca2bba035c3d910c201ac2ea405f806e033469a828307a62bba01bc0370012462a01bc05f019a049400481d70766002c2fd8219005200dc228427787822a2a10cc7470016009c1d985bb04320f141ec869915162f7c13b43c580163cfc77882771515075e3a3805f07660334004800b06420f140eb80cf0812142c545440980120ecc19083c503ae033c01bc6050e8e009c5ef8de51bf2079401b827283af0ebc13283f110c20f645eb8b250d320ff40eb8d890a022ac430d85d50122128c1aa90b6878b3464190c74715b642cc3ee405f80be0334190828307a62b8a190c0091a322b5a02fc00b00be03340048321078a346414183d315110f1600480cd00be0c841d981251a3209fc3a3802717be37946fc83c503ca09cc3028037927e00da1e9cb2908bd0a0e1f88282806f0cec71884e900d2211c01b8476878b1d1c013827714d50c863a383b3024a21bc54289b714de0cec1148277180620543d5835684ef37943a3886f067636041148d4103ca25140c9893f07d60b6439d806304ee207476b84df0b7d017e00580090206017c68c8a8480bf00240818d1900bd040e1f884f880bf00246f289b70676360402b8f1504e6040c1e9827f08be033c6df805f1655040e4db86b88043360419d8de50e8e1a3c2c188590b3e0082066c0cd0012040c1904239a35e3452081c009047203347198d6b02162a6454d89a714fa299c5278d1f0206255c5ef8de503ca0f1413942638b3e193485e421994de29d444988c911b61e5c5ef867b1a26156a066c263076608e4719886f076210244e38ae715ea29dc8e080cd04520862204c23904c61024543845188a22a2a204c2390012051c13185fb076638cc28f85f500523d0444986870d0a15045728a5914e2))) (q (q (ReplayFast.packedGroup 6 0x298c3098a9100be217c0358ac7073208745798a63158e039c3af8c35090e0532035c05d006e0184579805f037e0f6442f8037001218ac4da86250f360f2a030c05f10be00dc00487c500c246ec641406180c2017c37287c5006e2a4419d800b10be002457081c1075e2b1c0d8806b033e1f1442f888502d6002401b81c103621b945708afd156e02b4212406b95fa167c32685c7090e1c8c3b58d2f156d018602f8037152200245708a6305962b1c2dc815880bf00dc57e8aeb00be01ac066803700122b840358ac700be018464180d51322193434f4061806e2bf4575800915c201ac56381b100be01841d580b101aa046405789cf22ee0502058c3ab052602be0588ab680d7018402f803715fa2bac0048ae100d62be436c8797209a29ec7898ef5049d01ae030805f006e002403580d519060a940ca81d680d700dc004806100be2b8487080fb00d6320c1f88413069a444c04e8eb309e621ac27d406b80d60a92030c05f006e2bac57e8061015e033657c8af318160a3a057c009006e2b845318061158e3ae41d2805f01aa2a946418c89075202bc058c1b915e5018601b8a63074a017c57e8aeb0e8e21840308af91f2e0d14778848715e629ec1478845094217746c487c680c300dc0048ae100be033464180b107b201842928af28163438407d8af300d7065437f405f806e2bf4575874700122b844e7800b00be2be47cb806b01622b1c0d89177005502c65758af90e8e2b841a28861090e1e5c2ea861b1e2501ae01b8aeb00be2be457e874700121e5c48c82231de2002c5488ae1139e298c309806b158e335c239802b00d23a4427489bc80d700dc5318aeb00be2be457e874700121e5c48c822300163e5c2438a2915220cec57089cf0b7621841a2806b094217746c48f7d0e0617bc0168563166101ae30987471d523b5473d85ad0b560a040af894f0ca615ec24d405f806e2bf4575874700122a4419d800b139e21bc035812502762b1c0d880b114f6042c1148d410bee0d9c6b98cf301d2017a058c009006e2bac035813b03622b1c058812515fa1d1c548833b00162b844e783af02062a947748141156e0144605869b1c8e2bcc3b28c1f0302205c3d6873b0ff620d40ab80151af603640f481e51bde03ec5f5418184ca0c6c6cd8c3b059e1afa0abcbbf0066193a0a0c747088e211c72380ba827702c401b8afd00122b84430827f07b2320c09d81810c8a161a09dc3d910c22adc15283631702048644680c58f2a344a058c125006e2bf40048a910676002c57089cf10de02c453d810b045235041b38193018a2b1c0d882930b0635cc3ed40c5801200dc548833b016229ec6a0800b04520d9c0c9812515c2273c2dd80570cee169479d88471e8a03ac36d872e81631de401b8afd0e8e0024548800b139e02c456381b10b3e1c7a058c3af024a1de401b800915222b8457e8e7f00ae438407d80b10302186c0288157089e0ee2058c5a50d0619dc4e78ab70af619b458e8ea7096101ae01b8aeb00122a44531805d00d629ec6418a3d04fe2b1a035c05d001200dc5708a630c262bf4575874715220cec00589cf02062a94644806b158e11cc0738ced07ba00cc0fd80b10e0e124424c8c0b0d361bf2058c0e70e7a415a057cac715d6273c0078ab7088e4052035c03715fa2bac3a380090016298c02e8103154a0994570861315220cec4e7886107b24c04083840107fe0dec0358af306c619fc5c08ca105a501ae2d480db119e0edc06240618c4a06ca02ec03714c600243314037801217c460d81410012017401b806106ea2b62030c009155604ec56d875302422aec7c78e9d112622540de89b700ba34d40588125006e09940308b4900d62a649278dbf015e211c64f80e90dc20aaa030cf8f112a224c4db86f710de076c54c924f1d8a072c03083df1e2e062c1e182ad045a248c48188e30aa615cc7b141cb8d6619c474c892d0ae504ee004805d006e217c3e2813b05e62b620a0cd35006e217c00481cb0281017660d805c83b7217c0e5405d9a6a00dc42f800900ba072e37391ba833f3db41ed8b8106ce12bc256416b90be110a056c57b015a1d1402382971afe139a090cd35016200dc00483d9077a072c09084c50425048605880371a6a0f641de800902b206bc0908298828328e454c4121806e34d40ac80b1001209940df81af0e5a072c090816b105a067c0a086fe839734d401b815900120eec0d7c3d910be46ec3cd89b482b307047b68b8109661464596413b8012042c0ac8a98824307040df885f0e8a0c5447b86e3139220b437f916108ea04ea08ecb1d19f6225c0d78191060d02c60908009043200dc08e810b01620e1c07cc85f132205cc4da91ba8163002408e810b059208641a6809d0552346400480f9023a042c058803710be2b6c1908263112618a43ca8784823b02c400480f9043200dc0e58375023a2b6454e833d157e296c1d29081112a0f741ef8407080a33b45de8bdf0716080463d41cb806e08640588265001201540cf831502d72b6444982ef02a104763b583a907e2104c4c8834d013a2dc446a906d1bce0b1c13d824b02d6047401140b1801203e42fa8219006e0a0c06a80b10746042c92d8a99149e072c90787c510be1d744579159090e087494290148397299c3aa80e7134e1de437b886f152607742bd8d130842) (ReplayFast.packedGroup 6 0x1f5c619884f181601b40558a0500761fc457940ab8bd22be2036c0090fce098202ec01d00120cd41d480ab018a01742d2806d1aca0024057863081572304055841f1bee159a036c335118230cc3f48ac715c23e54326841d100e21fa02ec009018a098400ec009112202c4059803f00f601747c58623019a01b42d2801c80db425c427833511821fcc036803a803b1a2c00e40cda12e213c1f883111fe10176066868b0b4a017400480b3007e2244058807b1e7235ac4238e350db24892066c05d0012224405880b300f600fc46087d7186635ac42686230f1e1fcc03680150033179400c407b918201ea01dc3f10076120c58b801481670024058805d18661f5c05980cf0b3a306c56b8adb0db202c46728a84816702e405980cd1ad6211c36c8a8b182e2b6a066c239150d017605888910012230461987bf0fce2afc54480cd0196343403d805c819b00243f38ad92346345454e8d190205032e0658f94816736fc60b8c988163002405880ad016503163b18e650fad02ce05787d71096213c05c913b1aca2622058c00907520cd446087bf1f2a1074442845d1092213c0e140af87520fc42098c22815b30cc004407b83ea0524418407391823f22035c3f10ce5003e563800f0ae2298a034c1ed083a117202ec00b10862afc52d80e71ffa0da201dc3f10037120c22d401983da17bc289816d17b9002600484ef001222dc4488019007601a46b283f500d6384419e8b5b001201a445b803b00320fd40358e11067a006c6b283a300b901ae0348009007600643208e4d16f101a600d803b001200645bc88690ad6132c448896d0dea200460580618afe2b6455f913514b500ee004801916f215ac26580bf100a1fe400a8bef039a0c3c33e8009003602fc02b801916f215ac402801503521fe41b884cb0bf61694093803b06722af201dc00900322de445b841f0ad6201400a81a9017e015c1b8801b0ff20e8c2fd84cb0b4a049c33a85e317de073418789ed038e051c430900702fe1e5408f8d13133a20543f085791112152423183db07020cf47fb40198012006405f806b0012006405f807b0075017e30b8504806f18144524019803200dc6b28009099601849898d6b1d0500de00c80090dea018200cc0090036051c265842d00ae19d43fc80370f2a42cc95e90071eaa30542d2801900d2017c5738a77114a2bd202fc64d21c2169432f87ad144100de0a380370ab22a3201bc057006e169402f8843197e0cec414405f9d6a017c5438ae51d522c3c4ce8e0d21c2211c08682d512ba344c7cf405f9d6a0e8c1e78e7b09a22a2c53a87391a824134341819318f201ca00dc009116e006c20f886900be165480d81e71aae1c4c71b922080bf2de402f8fc5116e0ea420f86f11989017e1d4835316f1006e00d805f15dd0176430805d200d017e004801b151a0cec57384cb0ff2192200dc01b00be01ae004806100d601ee135884903ce3062030c00915b226fc030806b9aca132c55f859f02e9018600584cb1122015c60583c91ad62afc0308427108d0186326858308762a243268eb900d218fc404883507ba2a7202fc01b001600242658891017e10b402b8c0b0cea017c3fc80610eca01ac3a3865f131901ae02b805f00d62a1c13b8a8080d7015c19d806b1cf6211c2138abc80d72b04321919e80c301843e88aac80c315ec69180191a25017e02b8ad7150a26dc55d80370e8e1de438f405d98420f6c5c085491759006e00486f5003600ee9898d6b1399006e00486f5099602fc216803700760ebc02e87650c36006a02ec009200e1e5445b84cb1a262ab43a4853f14fd00ee00480bf09961bd401b842d0cea00ec02b80f5099616942dc87d914b100ee00480bf09961bd401b90070f2a344c6678a50806f2b5c542853f15b5002601b800900be00ec02e8c8301f2017401d80370012320c1a6809d13f20fc402f885f15c2018456381b10b3e193475c85c714c6121c1d582150b6e1cac0f789b480c3017401d80370012320c209805f10be2b8457986e324da05fc17890e080bb00ec02f885f006e00245708afd15e627241ba8569156e344c3ca87268077017c42f803700122b844e78a910016018401d806b00ba29ec0858c8307e22bcc03d8ac7036202b43ae80af01b222341f889b503de05cc0d340af8676217c4378bbf06d20874112844b0e2a30d2056c009006e017c02e8c8315fa0fc442f8ae102422ada03dc017035d017601b8af3006e002402e81b100760ebc035806115f22a4419d805f10be2b8457e89cf0dc61d7c05682bd00a209ec03d85bd183e302c34d818303de22342d782790f2a045404d80af154a10cc64f8b0f08aa0c6c40c856d0af20a8405982aa815f1ca42b18186815b017c3af86e3006e0024548885f15c22bf455b80c50e4a0874673888c80d700ec092803700c22be4548805f0dee00245708afd139e01ac02e8a7b0eaa015c33b85a50d062bcc00b8ab719723e3c58e866d106901ae19d8ae108522b1a02ec03715e600dc0048ae115fa018402f81bf156e0314315403b806e018457c800b1522017c0048ae115fa273c4378a630c2601740358a7b0216320c1d8875515e6051455b857b009212d43ce848700762b1c23983990926112c74883470c0d00ee1f8885f07b2134c59285dd136a3df40d0803b07a901ae004803715c2)) (q (ReplayFast.packedGroup 6 0xac09b8a7114b22ab448b80e70b3a32f40ef81fe806f0cd43b18c46801f0004004801d001e2af45358ac111364784562401d800205f2007c0010012003c57b8ae514ea1ecc173904d10863502007c00100121354007801d15d2296443a8bd521ae0f6c54d8f15069a104c1e89017170a076200ec00124921b648268a791ee621d41f3870d14960066423801381ca0cfc1a08414801f0004462924905ce1fc43f98ae9209e29e400a88a50de500264628335075201a459340018002310400e4001815a002400e800f0002006401d805d002629c45359079003a032c2cf826b003202e43df88c3111625a41ed85291c62399c6ac83690db6235a009c001007600dc55e801d0fd22bac461826b003202e406587bf111625a400983db0a5200fa02ec00f0fce415201fc5ed0b3e0cf44dd8e6710b23564760836902be087c07082b908de383a01bc001003a09ac00c80b9067a08a43df88c30d8500663f581aa80271efc46189690b1e401436581ed0fda1472000c01d001e00043eb80cd0172006401f801314e229d4064899f006e29aa01fcb2720a900de36c8e311152399a009c01d000200ec01b801313762af401f81d31fe100fe00e87d7019a02e4358886f07b62e04294803e80331f5c4268018807f0cf47608ee906ce0da410f86b308fa0d1c781403b801e0e8a009c74f003a1f5c06680b900262b047188ee904523b046ac8d7307b610546c38ff0802700743a787d7019a02e4461800f0db2004c678833d213100de02e924880271b643a787d7003a033405c833d25b9000600e800f000200dc0098a7b14d6092405f859f20f243f201bc001003a2af4575859f04920e7c01f401380020074009833b006e2b0457c859f017e43f201bc33b003a35c456380bf157d004e00e8037002616845454037958e03dc54040138e9e17cc4524001801e004c0008a7114ea25cc535400180260dc4005801d001e00ec4dd8ae5197e2af42cf8001153600dc2f9868b0072029c5568b870dbe1b8442c84ed1132151c62d86fd05aa108c13983670486439a01bc01d212e213c1f88371197e230c00783b1061643f43f88483002a07b422c4001937600740008039155a18245c386e10dbe100c01b88591d82124c5f08e3f1d36057c08d824302120ae2000c9bb003a1ac40008a588077004c1b8800b10de1d3c030812500760ecc114833b0b4a0f943b889c315821f042c188591ae60d9c337835702360b6477785be80770074009806106e2002c6b5803b15822a7c0368039243101b6114859f0e9e38c473385831d8220ec1b5406b908e08a436c82270e1635641b5849507be23ac74740618a7e14f4560403b86e235ac8244013803a003c009803b14e229d453586d90072029c5c387830682164c325403b803a004c461803b13762b945438abd0756167c01c8aad0c1205745718a9b10d60d34035403b803a004c461874f00760fc484b8849109e0184540807d114a2a2a030c3ab0ce500ee3a7801d0026230c007803b15822a7c1d1822900722ac424b88a30f2a0f3a01dc013001e0e8c00e803b00bb00e461b403b8db21d3c4618229114a1c2c3848a95067a1c12009c01d001e004c5388a7514d61b642cf884700c241e2009c00f07460074030801315ca2b0454f8a5d04520cf46764013803a018401d8a5314b2004c527403b803a018400783a30d6200ec4dd8abd1536000619e80e70c1a167c67586590caa3aa42e58ec106d6138c21189171676000407e81df03b900ee00783a3102600ec92484d50e9e009c3a782270db208a4452870b0e122a543d0833d19123aa4316815e80771d3c00783a3096e009c3a782270db208a4452803b0e162a9c644849500b901860e9864a80771d3c11386d910de2294114870b154e1c2488787e5092a122c17d832306ae00bc49d401d801201cc00e40378b3e2c3c75485cb0b8e3b0444f401d801230cc004800f006e132c3eb801d00761efc325401d80ae00dc265801d0016003c4378061013a2bac4e78a9114f6384c6058ac715f20cec1148c2b1c8e1b64036409d803a003c60d806080f73dcc1148cf280db0d5c384406180162b5c5378a8515762b6c114874f06761b643e04037801200742d2803704921fa4059403780c2169402b800911820074005800f0cee34d457589cf1522384c5638037067619343df8ce90876424c0368dc9092e422c79d83b30151018602b800911820074005800f15ae29bc5428abb0e9e08a4452833b0f822b6c7f587bf1ff900de5758af914f600dc563401d801201cc00e405d831a012449e8fd4803b0024460805d003a0fc42098991069a02741a5806b0756023c5b8839304ae116c1088333058d007600e805d0012003c03d88690fee30cc3f785a50fea018203dcd350f250076004800f09961f5c00e803a80bb0024460800f0fd21efc02e806d07e2104c4c8834d09e60d2c3f38f950f161c62036c00f1a6a2bac1f98a7b154a08a4451405d80121fa400782c30fae00ee08580b8803b26440b98bdd0c95003e00480730162002401d801d00ba1694007873f049200fe05f8f68801f00fc61987e900f6003a02ec00900760074265822f019603346198c0b015500ee004801d00ba00ec03685a5015e0924059cd6b13ad02be02e8009003a00ec39f806d8fd2209a01dc01d00120cd446084cb045e) (ReplayFast.packedGroup 6 0x2afc0008011158a2af40078ac3131a03340008ac50f5226bc3588cfd000a1c047a38875152a2b041f480cf0ff229ac6788ac70b8641348f18343026e046c42088430db619bc79f827312c6350428880b70d2218e200cc5090b5e13cc3fd8b648023004400c80bf15c500864c0880a8033003c00c801100f6132c32b8cfd15dd006605f801180222b8c010801100310086007801100660084571404f8112062440640338022002c1d183a514b618740fa82eb166a01444c980fb01b216742f98d1b0b9612fc24384fd0b0a162c00a85a300f2069446a4021960e01ec2f9808280231ac40108aeb00660004574800f16ce2ab430491a915ce3a544dd8005153616740308de503122a1c892807115ca1fec0918010804300cc007802100160e8c0388b67006200146808fad061100c60008b67186e2ad46bc8afb24ba0b14779882b1e8a1eac3d6883a804300cc35880310002003c5b38027186e020c55a8d7915f64974010900b10560ad403180ba80630dc4000800f16ce009c61b8083156a35e457f803124ba02c42e5882b1e2a241c76280e10ab900ce000800f008200cc5748ae715d6013c54391a900022ba44dd8e9506d9013e2f9800115ce2ba44dd84d50d6200148d48e95153601c45388147009b167478a85171d020182020c00100160e8c435807102c2094c37786ed02aa17fa019c5f3002500860008b9510b2160c2cf82f715f62bfc54780211e7e37946c0833b1a2a0f5c0f288470c4e11fa009c00f09aa004c01980831e8e31940278b2a806700046098afb15fe13ac5474013801e004c0418005028e1d1c0388aa080270004007886515f62bfc92e804d15ee1bac0b091fd0826142469a85af04b213cc11e8040801f000402a8ac5000a2a540098055157a003c55d80ab154e3a7440980330fd22b1c0008ac51e8e389c4d78e05026e24e40028a950e9a033c5358cf11faa478c024839106490156000800f01563a74409805513762ba43c8918b045d0156057800b01560e8c00c8037806e01541298b27083a3ec2057c001001e02ac74e8813015e26ec57491a715ae2ab47648a9b235218bc43b88730ef21fa41ed83e710f22bac2498d2d19fe38f468c85cd0f62039c87783071bca2a1a057c00f01563a7405784cb0fd2167c3f780ca815f000400780ab1d3a02bc473808315e102be00780ab1d3a032404187c90cc21f9c31740839e8e013c0138082809f210c02740ab800202ac0578ac5019b0e8c067803a815f02ac00780cd07460e943b6833514b202bc8c58aeb11760e3c06840cd801e2c14055839500160e8c63e807b0156003c00583a3072a31f456c80cd0cc24162066c66106b204f2055c0ab115600ca055c001001e204c05589bb15d2469c8d488770c5e21cc1f387791abe21e2055c00f09aa02ac5828813019a132c3f4859f0197359442380cb00f50336000807b1e8e46a40658bb115b210d45798c4f1c0a33fc71e90570882039c41a86bc819700048d48f47108a0cfc1a0841523f102ae0078b050fde02ac0648f4718f6013e42086dd009d032600780c58002472a027c6db009e135a055c00f1086211419e833b067e0d0405580b11e8e46a420a870d01671f9c17340b180022a8c0388a8e815702ac3a782ed1c2502ae0008845108602ac8e540af866a0ebc18c40ad87d23b9a055ce31108e3d1c8d482708027033c1d1400f8026003c55f40a98b4e16a4032811b12b20a0424d8286813b1fa4317406d874a18248d48d5119d640544238489067e0d04017828102be0f9c2e088748027003c571800f002600664738c3700f626fc557859d092e46a46648ef30cd20384415866f0f85004e009809d001e01b400c409d874643dc3a8832b069e1362041ce31010501b64df806d0c3a1644539876d00a2140a00cc001001e2bc2009c00f249201ec00c8a5b074a167444190171e8e004a00cc9bf06623d1c8d48e3101062104421804f20e2006452d40839e8e46a48ca8295023501ee0008af080e73d4444b400f8fde003c3f3803280db1d3c1148e311e8e46a42e18d73023610542a2403180022ba455a8d791c62000453c84f700623b5c5c58f0b1cde3fac29d82e108f9018648381c480bb37941868a64801f1f9c2f9800e807f3d043c8400f807e0b9c409800f13762b94575859d1abe21d41f383e90f223c5409b850f0c5d003e01f800f00ba0184173887507b60ebc16b406185ce029c97a92ff079d017601c800e807f000457b83cd24ba00fc0058009074500fe358803f00022cac0048a8e807f000457489cb209e29e427b88a5209a39ec3d087a3067e1df438586b30b8a065c670400f8fde003a01dc005152900ce000803a8033006408d401b87de006a007c00f0fce0004019803b957a2b0444d8ac50f3e41345358bd5019e2a52019d24900762204173800b10ea3d041f383e90c5e19a408d803314b22a1c2ce8107033900ce00c8a5d1706293200cc0e7006613942e58627003100ee0008a8f079a4974672400f8fce003a008c00124920e8c96689ab235200445388a59155a039c80b859d0057241c7b38489020100460009249259a029c8d483a3135601ec2c68f47009e08a408d89071e2a478c0f2400f80024924358800f00aa00dc9668011014e020c0158abd14d63124560402b814e0b9c75a83a310ea0fa41f3846d0cd2)))) (q (q (q (ReplayFast.packedGroup 6 0x205a023c3d9008d02060588081001e34d404a83d9000a02ca058cd350d620254009800f0b761d1c3d48cfd1d6a3a540588874816f1ed47f640818002003c2dd80131a6a025405386b1016e26ec40980bb13ba185c57291e507b2224c44a8f150cea1a5404083b3041a141c3c087850dc23a5415740818102365a05dc0011026479443988150a663a54174921a816f000440991e50e8e33f475a8e95243602c617480af8a663fb2053c0a72316029c009809516d63a5469a800f0b761ea467e80bb1e5e21d417483e902be254c0578d13018d02be00785bb09aa02ba053c095001e34d41ec80130b761ac40538813147202c4059c047153502c63588b6b1d2a1ea467e8f2f10ea3ccc17440a780022dac74a8813001e16ec8f2921b0c5e3ad41f487b51029025600091c9002634d400780950002029c1ec80ab151e2c840238aa28157029c054c7fb0da6318c37f827d03923a5a053c00115d2204c57b91971606232444988950602155429581bd11f50256000800f1a6a004c574881307b229e48fe8ef1110e3a5c57b406b881a206a02ac7af1a1500760c4861e80331a2c7aa40138002006457f8afd15d6273c0098ae100aa2adc3a68f471c4e00743b187e71a8e2be46ee8a910db21f345a5848b0676211c08d821d04460254140823f0182323a00ecafd0fce007202ac0010032004c57089cf15d62bf457f800f0b76135402a82650fce351c1738af9152246dc5ea88750db20cec1f383e9193e211c63385a90cca044c012811b0152298c98088f9050202c47a8841106060c041044055800200640098ae1139e2bac57e8aff001e16ec53d8e1304523d1c71385c302be254c0598d908027000400c89cf15d62bf457f800f0b761ac40098ab70e9a1c043f38af88027003c00c801315f900be0028aa080330154017801915ce462c0008ae901662314018833510ea2f541ed8a9b242a01ac9814019805e015400c80a70be200c400785bb1e8202cc0558e05016d02ae00c80b310ea21cc7a380311e82003c2dd82e90a5a2ddc0f140a780aa00bc00c805f8002455200cc019138e017c00786b107b216ec0028f47154202ac439887505d214b45bb80a68033017c00780310166004c00c874d14fe0cec462887511b20f6c4188a5116a201ae1fe86e9164d006600987630d620f642dd8873000a3cbc7a3887500d61c0400c82e9108214dc387821d012a08fc12880c91bca224c2788a8b0cea1322064cf2f120e3c5444a82730eee4a941d6405f8002003c57d803100262a3c02f87951bca36040008ab50e9a2a3c19d8763139609942fe80c9047e0b4c04a8245043a24944948e6f06d60b5404586931e7503260008a8f051210e41bb402f801e01540178ae7231600045388ae913760f642dd86b1118a004c5568005153602ac439887507b60f9c1f482e90f6a14dc25a8a5903ea3f942c48257101d02ae02382e6805f000401780ab028e2bec4e38a7715ba08a47a380bb1c4e478c08d83910b65031e97e8d90815700bc02a800f0b7602ac05980af0e9a009c05b80bb9c0a170c53740b790ea21cc7a38c1b05d102be057874f05d902c611186f906b61b1442340af80ae009c43a88731e8e02bc76b82ec815f065c29b82e902be1a044a98dc9018d02ae0009155005f01540178001001e015435883d90b76051c57d89c71cd21c04053caf5008f1ff474b85e5099100be00785bb0026029c01780b310e63d1c01386b1008e21d417484950fce0f3a023c7010fce2ac2017c001004e004c6c78a7909ee2ad473785fd008e02ac53084c70fca255c01782d31dae3fbc15c849505b2057a055c001118a07d40148fe50b122a3c33a85e5128a345400a83db04ae2a8a017c7e505b606ec01740478002011c5478083928a064c5df4047800200a40238a6119c20124748405580aa34d457e87e71a8e1cfa035c8c510ea0f6c00988311e71017e00083350ec6231441f8b2708622c84551405580aa34d457540559a6a384c02a405d94c603642b0405580022bfc53d8c4915f21f9c57e4047800203640718a610c322eba017c00115f616ec35d818d02be1b6449e870b1faa121c0238055156a39bc024802f00d60d5a02ac7610b22017a028c5e5047500ce0f9801a8063347401b4029918a0eac0fa8619205a16240f580148033065c384813905ba0d0a009c61725422c9a008c7651885003e0098abf00262b8c00780130022006401484cb0b3e195c7a289bf1e8e21cc24f87a915b900a60008ad9183604b200cc00115e2004e0008013158a03340008013158a2af40078ac30f5226344d780111576219467e86650ca2199c2658005158e3d1c43a84cf17be04dc1ed8029019e0064540805d1bf209ca009c001001e0044432801300022ba48d38ad70c0a2b9c76484cf23523a544a3862f00621fe4575403180022ba443b83db0c5e2f7c67f92d71bca224c543867b0031004e000800f002200c4009800b074601c400284ce802700c400780110066132c00940338cae33f44e38add0c0a1e42009c031001e0044582808300262d9a018c001001e00cc00583a3073602c419e803124ba211c36b816080670004007801105ee2b7c57d89cb00a2132c01940519c6218142cf864d130a21641e08583031e2d242e3849f097212445a18feb05720f7448889670e3900ce06280118022) (ReplayFast.packedGroup 6 0x327c7b58f67197a0402062c0290fce020401c80c100ce02c40898121067a033406a86b1010a027464f8e671dd23b043708c5b01e21acc24980c50b9603240708e9b1c7e0b54087824304e503160fa88c50b120eac816880f018903c68498cc109261ad2062c3ab03ea2314062882f0da1021604080270fce033406a88c50dee099401b88310192040c1ed8bed067a327c5878d59077e0b8c1688ef680cf23142c887f10fe600540f685e50da101460648103146100e60138051018e005c05883d910c61d6c3719107019221ac0048449013a08fc12c910f074e3a8c10e831b09562d1c0f980f102e20dfc06240298052009c3f386b10dee00140ac8c13235202e454f91f112ea39442f980650332046c03089591236021404488b1028e22544498a7d07fa0c0433a800914ce00e4527901703ba05b201cc00910d623143ad90f703ea0eac71b844908b20ccc72d806710723b32014c02700a20f6400b87e7000a2ef45498a9f0bfa00a46b58a7d193e00e45338a4f24ae053e19490ad01b60e5a028c8c5111e3f9201ccd81002e2a4c2fe87e7153e1d2c43188c50dc60cd42868051030607cc92b8329028e23443054029802e2a4c43188c50eb61b8c435800914ce11246c7823f0052293c1d3910f063608747668b470f2a07cc3054033895e1294879863b029a05cc957817a80372bcc08583b30066024c35880270dee05ac00d89bf00f62bb45398abf0b3a357c2f98f15235239444838137023601940e28917121a051c4ac81df02ce225454483010072363c557875903ba478c52d821f029e03ec5d08ebd050100e626a803914b6405c0b6cb85093a1b7c3c3414f882623140fa83ab1d6640b40a7845904be06947c8416b8f7a1ec4110848318d63e542d78886823f0594059410b938a01ea028c863000e05a43b486a4806701ec049802700a227140518d8f118a0f64431888702160054196803309061f4c08f886d196a05a41d8845d08ae01d487986c70d8212cc2a58515083505a643184da823f231408583d9110e005419680330052104c1a68863023e12cc1898f3d0bb9047e879807905660c5a085c3d90bbe159410640518126009c02889c500370cd426088c521e61aac3e981f30b12006a028c4c107b2218c3728f9500a21432062c8c50b121b4c22e409381262b8469a809315c226dc05b80271c0203145828abb000a46a454c810b0fce2b6c6df8e51120e07146f28893150a19d40b4884d164e05e42f7410b816e2c140028a99157646a44db87e700e22b6c5428e511b7e379403040c58126380401380c502161f9c0b58a98818b0f6401380170e96218c05b86e30a1a1f9c002879b1531024e0628e010fce024c5828c1b158e047c57c8c0b0b9221dc43987a506ba0b8435a884682d3104c1a6886b0eb61b8c3bd85af04b2175c4f684490756023c5aa863a8127024c0138e010fce05a40b58d9d0f2a1a9a0b5c01710c60f64353879b0fa505a635680939c02024c5828c1b158e047c3f38c7310ee21cc8d483e705222be455287a500e22a444e78c0b0d36035e58787fe8127009c700875b0dc6218c3a580170a1a23d401b8c1b0fce2a440028aa521e605a46ce87950d461a941aa80f10712024c1fe8b1f01ad05a600b88630f35056601d80c082af07d431a90f300f207c48c088e082ab104c0fa863507564bca0a6c41319ed05261a88c62828f37940f24001800217fa0a0c00122590036000800c806b000401a413d800210ba096c001025904ee0008fc6827300046034127800210aa090c00124b9047e0008e888233000414441158002207a089c0012539042600091ce8207000494440ff800248ea07ec001258103e6000924481eb00048be40e980021f8a06ac001139503360008af68197000446340c980022a3a063c00114c103060008ac48177000457d40b780022b7a059c00115fd02c60008ab4815f00041fd409d800229e2040c0011545009e009802715c5017602e84c90a42146416080ae80bb0f6410640278002004c013805d09962bc456c865119fa0274577405d804e004c70040278026003c013800109961ac42dd8af1137e01745838aef0f5233f402a865d000a1c0445e8f4710ea2a7457683db083224742da8a8910aa0cec1e8809505820aec132833705ca306202ec0010fd2359457884cb000a2a7412d80ff1511009e009800f004e017404040af86aa4c52040c5bb0d622c1c4df8f4715de1ea467e8875032e1dbc05b405d8102009c009800f000a02bc02e8a9c815f004c3b740a7918a20c431a90f28103009c009800f0b7626fc5798aed1a6a0b9c3588f470c5e21d4174852d16ed01761ec88871f29009e0008af10027004c3fc80010026132c0138ae9014e05a456b40278026132c00785bb01021d1c013805d1b561c0405f8e4880bb004c3fc800109960f3402e4081814e020400984cb0fde2b7432887f90c5d029e05f8012810300040098afb0fd20f340008afb0fd2132c02ec2551546003407f8a8e80270004007801301022bfc57587470f5233f443a83e9015e000457f8005154a3a544e78747102604b43d4811b00ba29ec0388a91067602564c1881680bb273c1148ed7209a121c421866f1a82255c02e40818102462c00780131a6a025405382650b761d1c3d48cfd1d6a3a5443a83e9016e38140c6893d0516)) (q (ReplayFast.packedGroup 6 0x25e4a2832710e9017669a8031801a019c0188a890676387413088930d2a1a4c6f2805d1d2a232a02ec027000e1ebc6af8abf07b2458c18a8fe3155d00c613089c509960ecc0138067001a001c1b8803114e61d544498f15112a1a543bb82fd05f2205c892879515da1b9411091ef002a14640bc863a8063001c0068027138a09842098067112619d434a869300623a5405291a907d22afc6fe83d900ba2bb2018c413069a14a46af90f300622afc0a68235216e0adc04b841a814b09941308413137e1ac40cc8137123624e44b781df014a0a343a9808d004a15f452d84bd051604d4099881901ce03ec3ca8abf21ba12ea052c26504c2132c1459125102e2bb43ca86e504420fb48f785190061028e139831d1019026e74a8947235204da04cc88704360052049c96d006902161d781f507c236dc1f780ec80ff01fc5da85fd0b2e2aca03fc5ed14be3aec30a8e611565006e0c6815f1246006a006c07b001a2b6200dc22d12ae0ae2006c07f0996003400d8651010a30fc7a080051c4e3a54035c06b1b39021603f84cb001a006c00382a680ff001c096800d00362b6461f8f411c4e019c74a8bdf1512296c8d18de51bf2034c33288ca80770f9c43a82df11a5006e0068e01003600ec56c406f9576195c190403b8746132c0038651187e00144c38e271b3a21dc4d583db007601ae3d78069823624345fd8d0f030a202201dc4cb0ca200bc34f8be480372b6470084cb001a194443b83db138a21a46fa808f17c9003603d8ad900760034092801b00ce132c32880688037001c0968ad91c76019c5448a730676379470e86fb1bf22f7c78c88ca801b3804006801b01b90036434800c803700ec70083a3083e21a426583ab003620048718d02807f001c60d812c807701ec56c803f099600ec092865100ce01a602b8f410aae261c33b8a2121c1019e0038aee807f01ec01f8ad880a304dc35f806a807f00ec003812d024a042c005803f15de389c74a8bdf151237946fc8307057e232a01fc0270bda181430780cf1cc22aba01dce0110d2042c006c00d069a312c60c4031902218ea003c03b000e002c01883a2807700ec0338007007e0e8c003800b072a22ec20f86f10fd2003419a8a1d08ba03d40d1850d00a207dc0bb4067807e001c00588bb0fd20e941d18335143a0f6c02880c714ba326c52c4051866a22ec1c6838f1c9900fe700803b800e0e941d18a5b118a0cd4003800b09b207d4369806f0ed2003c30c889c806f304c3c84029800a0e1a003c007007600a405f807a805300ec00380bf007600a400384cb007e169401b8abf2196296a01bc4cb0b4a1fa44df8aed157e2a242f98657067602b40288aaf170e001442b87a7006d01462c8861d091d00fe01d8029000e1fa42658027014600fc57680511e7226fc5448aaf14b629cc19d810700923a0c37086df17d60bd4098807f0f71014601d802700a2271201fc03b004e001c4e28769094e1adc1c280d08077001c09e80070fde204c01386f7000e132c3f4803b137e002456c403b80ae2b6c4e186510cee16946ce8d83130e18cc29788788053001c3f7807b000e03dc00387e9001a132c00dc005177a2a6454f80098cee0782003c0670166006c00385a500122a4419d8ac70be602b432b89cf00520ecc07887e715f22e1c37080370f4e123201bc657161e15bc2464029800e006c0148d35006d00a607887e70036001c014811f1026169401d80d50102044c057403b814e17cc01d4029812603c4004801b000e047c013822b0b4a204c61b8159007e0212004c00701e2024c04c8b270136188c00481ed118a40144f281cd0c75002604d8007004e024c07880990012006c35887e700d202e405280290165029692485a5000a035405880c1019a027407080c680d32314593841d03da0024435875b0dc6112412c839d1d463b345bf847910ba20941be80688137009c04980f1118a0264593841d0012014c3ad8591054205bc04d87e7162227b42eb808f21de111431d409b8126164401380f10012026402982a102de001c435801b0fce00dc013875b0dc6204c04d80b92492169440980a501aa02be06080cd02ba0272052d249014d026e924885d0c063a8c24380a7249203f204cc009118a07d41d58b270136107408b806908b2054c19981a5024602ba003c0f1004e1d2c04988c502aa07b400380a501321adc20b90f30d990266013809301e20554052800701fe019c0b2400783da005c3a588630eb61b8c30c80a5000e23d4852850c800f186404c801710c61d6c6c780c504ba011422480070cf21a8c2cc80ee818b1864431875b0dc62d1c06281d103e1040e2fe8a92814b1d6c00480a481ff02cc08180fe814b005c43186e310d623dc5b1885d014a3a8a0aacb2701e1031643188371d99029e00289a70f222a52028c0a3014e01446c780c4828f08941b740f180ce2bca062c1ed118a055431a89b902ad019e69a801a80a3231430c81f50c6a43cc12b889d002900e6760809c806f02cc5528029932a298a00dc0270036024c0148b27007200dc4434039804e05e42f286e3110e082c426848116aa1f9c59b40378eb60f643f9805b0dc6213442985af008a09643db4029823e006c04986b10fce00a406a8081019a00e406081210226019c05880c5018e038404e803700a10386073833d19d6) (ReplayFast.packedGroup 6 0x8ac00a8265000e004457e89cf156e2a443a9833b0bfa38740028e95154a00742d280550e6a3a0c04b813700ca046c4ae896b121a021c1398beb1b36043440b912502c621c47d38636803b08ac55b85fd139e009c0428c0b019e2be46a8820f01ad00460068013001207d4115801500420074008829a803b00840068013001207d4115801504ca001c01380051e8200740678e95013646a4042894700561d4c0188a7e805724e414580291bca0142014d263102d007654987530039009e11583af0ebe23d40b487d5053e0cbc33c40158ebe1b8c003886b00e2094c41689c91cca3ec46b08f4308ea3a5c00a813b01ea2352010cd35000e0034009807f000a2a840388a8d1bca271c004822b010a2bd47288021158647d48cd806080431d7c371861910c623d40b485d5081e0934118863d096603a2008c33b1c3a3a545e08010803f1ebc2bb88730a6e12d200eca7d152a379470f801c8033382c2e740119bca3604010400f81ce277c0ee4009801a001c00480b70176003c00580c900260cec37b80110996015c33b85a5108e114c70685b90d06030400b80b102721d4c58e866d09864074183400f800e002405d80b7001a003c0a080c7074a004c00884cb1d72030400b8863016204e43a98625003e19dc687817f163a04ac12384e68023001c004805f0259003e006886b000e002405d80b701aa049400780b10c1e0044265841f0cee343c58e8ea70cda03ec0d688352226020437f80388023002405b80070176003c0588753027204940968bdf1976042408e400f801a01040068007001202ec05b80130dee005c02b80c10242306c059865f09950026006800f0996004400c800b00261bdc0138d9f1e8200142ab80091d2a00ac5428a9914ae0cec36480371575009e00580130996001c00b85f5000a009c0a140198022003c006801900520e8c03880008053015c26580130dee00144d58009005200ae74a84cb0aae0014328806a8033003c20f800d003205241d1401980ae004400784cb000e0034009801700320014013c02700dd004600784cb001a0494008802b0016004c37b80571e8200142ab8009006a3a545428a9915560cec2d28e8300aa019408d896112d62434043803715763c8c32b8d310bb606dc35a84890d12144201bc4cb00ae3a0c555875300aa01944b0808702361694009803714de000c3cc8e48806f218c433826500861e5404a4009800e155c02b8add156613144c38d9d1d4e002443c402b801a003c20f802b0746094c37f914d223100ae006800f00ae004409284cb000e004c002802b005200d6265855710ce19444c386771a1e2e9c510402b898a084c00c4011801e132c4488007001a1354008800b00261bdc00b805718163d0400280190aae3a540138a851576251c59586570b8e019423492c48023003c2658007001a00441d18013002e015c0028019004e00a654c87f90069009e2ab8651130e36743d7806917ee26ba00cc0371585003e006800f00160e8c0388007005204b2007c057000e0034009812d001e26ac013803f15ba2a1452b833b1bca360478a80191c42073c139891b013622c455d9083002e218c1ec80d90c4a1762013c057000e003c4d58005001a004c096804b007e2a6452b8a6f004e2aac69a802d157636fc10b91a901ce00aa013c00d000e04b40098005009600fc0078053002e01bc013402d8dc6218c34e40278dc6005c3ae80290c4200cc2828f9d014231c4426820d005a0734354400f80ae001c0068013025a049400780271782306c56e8a8514de456c74a833b1bca360470f8f15039e09cc480809b026e2aec3d7801710e62aac29b85331042139c134826706d6437c647402780ae001c002800d00261b8c065812d10d60eac01f8a99069a2f2c11b812301f6096484685af0e22133428d8485095243cc3fd8672801f001c002800d025a099401e804b1782003c56e8a8515563a5419d8de51b021d4c78a8e1d011609cc49e813705161ebc151400f800e0034096800500962f0401e826500ba009c53f8753001d01760038e28807b001c00680130dc604b400b81610052033c5e0803f15ba2a1404d80319bca0d22013cde51b023a547138bdf04e63c6409b40219e7e01540da401d9d2a251c028400f950a29fc2bd8151027d003603d800d000e009c00583a3074a296c0fa800f15e622f44b690230d420082007c00d004e002c1d183a514b60dc40338007001e023418a8aaf000a2a7469a89bf010a2bb44498895224a3e3c6fe86950039003e006802700160e8c1d28a5b072a001c0078b0715c6271469a861903ea0f64018809904363024504828510a2212404883a0806316ec4df86b10e022bb2013c9c50766009c033800d0d62001c4df80310b4a017457988bd0832024c544833b014a29cc3aa86fb108e015470e8065026e1b5c4b08087011219d43448e2f1196028c01e831d09aa09bc40b87751a1102264df806512c2021c0cc894b1226057c539833b0b4a02bc044841118d20ddc086824102c6148c31c40af937e04dc53987550676232c051803d063a2fac2fe80a78c2209bc0868422810f1694043868d021e345c2f585fd1f3d02960068027138a017457980931512106445e803100ce099419d85a5137e01544238e1d1d2a04dc04b83db0aea296c25e8527020e28c42f38beb0aa5))) (q (q (ReplayFast.packedGroup 6 0x44001801915fa298c4e78a7b0c0200145528e950036302c56386c90136405c07391a9128e245c1c18065001e077c4ac8ab7025e12740a280fb08c2372420989ed0cea106a00dc00700322bf40018a631d2a004453d8755000a2a9430089cf001a004c00486b1002e2adc00f801b0e6a155c0828137122e09cc0ef831d185e1f9406d835f084604a4741401b8b76273c3588047005a48bc54888731c3e0d0a00ccd35001a002435880110006008c00986f7000e00d492489ab00623a5401280290a9e188c00d80210032466c70f8a8080533c5474a92491356135401d833b1b02379413981e5013624545298a6b1ba61c6c7108755116204cc133880c804b001c0188e95249226ac51c800d00261bdc00486b1004a153c311801b004200641f4919b1c3a317443b8a5306be00aa00cc9ab0032294c2ce80611126062465d8675224a15b452e907d1d2d006678a8049003e006409b802880430084553401b949629a45358f7300da405c6af91a9108611a467682010035009674a9249135613543ae8033007e00dc3aa8a4b14d6026c6af8917004a22c4668403789aa00dc01e403f87d2027c62e403d9e2a013c1b880398eee225201bc695112500c692480071356003400986f700121ac452f8a7723ea2b0c018901701ce357c0728a8d082600dc09b80651126245c4ac8675116204bc07d89ed001e1274230841a806f0f9c0a34023804600da01ac0030022003400980070012005c79c854f135600dc016804700723a5478a80351b02379470f803d04e500d601a8a7e80733ce40038a5f14ee2acc5468af50676041c64f814e806f3ce44d5800714723dc45338a4f15263a5478a80490032007c014813707d2038c43b802b832207fa014c273112a06240fe40198d2a01ca001c029000e00ac57e89cf0b4a001402a8e950aae01940cc896b1226000c56385f30cae3c8c7968c5119d206dc1ae84670031000e01589cf000e2bf40088a7b1d2a00a43aa80550aae0664489815f11fe04dc4ae811b000a2a942d28125001a004c00485bb002e2adc2fe8735006e2a4419d8847010e09cc5f58d9b0486000c086826f02c6108c075847106d221c431b40378c3207d443583ab0b6e08dc03a825902fd00ae69a8029801207d4008800d0026001c358802915fa273c53d8755000a2a9400e8e9515220cec70f8037156e17f401c8c0b158e00ac6a8809b041e09cc4bd8beb1b36090c34b80a680732bf43aa8e1f000a2a944e786b10b76186443183d9008e17642ea922f01b2121c4398bbf0686208429990e4806f001c57e801114f61d5470f833b1d2a001455289cf001a004c00486b109aa005c563809b041e028c015cac70be6302c0038afd002229ec3aa8009001a153421b899d090603ec9178e970bca0752014c011005600e40218e95178200a419d8d811bca00fc00380291c3e37946c08bc11d2a363c51c800903ea003400986e30c32218c1ec85d90baa05a406c80f3090e12cc5df8079043a012c4439035006e42ba025c0070a9e299c54981031e2a09cc09b87af0aee439440e4029800e153c5e08e951472003400986e300122c2453f8a7d14ca00d464c8a811aa2241c8d480610236062444a800300520ff43ca82211d2e0e840bc80770295010e01c802b0012004400680130d62135400b8e95178200ec19d8d811bca00fe78a8273013629ac3aa8e1d007b04dc3d78f3310e500ee532807d15021d540104039805600240fa8011001a004c37180071cd22a3401880170c32218c1ec8d8f02d2221c65a90af0cf208cc81a8037860a177c21f40318676001c4e38ac3015a2cac38b83e31bca0712015c007002228e4092800d002600243588371003a3dc453380b9134e1d5474a80231526040c015925b23e2026c8d48907120a018444a818919760c0c13a84df09ba172c2f380b5022100ae43583d916c605a2011c0071ee228e45338e950eaa269c00984d5002e496c2f98021a352013200ec3ab10d62f2c091823704b21c442d781f8802300440068013000e002400e8afd14c6273c30080051d2a2a94038814515224c0455b833b020e38844d480230042041402a87350369008e3008c0b158e3544158843700b2030a010cafd0ea6273c35885bb008e48bc57c88731f1e0d0a00ec0111a6a003400982650012007401080231e8200c401b8de50056011c067809b069100ae6c0833b1d2a00147a0802b0ea6294455881071462388478a87991126314427f8c8f04060aba015ce951e82001c70f803900561ebc7f1402b826e00aa01ccde515621e646288f3300a100de006826500261d7c00e80090042008c0188f391d2a3d040038a7f0ea600d402d80cf1932026c4a391a900c200ac17c8098806b1d4c35885bb008e498c545887310ea3e3c17440319d2a00147a08d6b017a2a4c5278de508161d4c78a8e21011609cc49e8137051614d2011c00d0012004c010801d04ca1ac426a801724923d0474a8023019e026c4a391a9122e00944588cd100622932011d249000a02f454a925723e20672010c75f0dc621ac1298375105a27246b08023008a3c140478ead0bca081a00ec00d04ca002400389c714be00145508071151a0cec0838d811bca388401d8c8f11261a4c136808b04e6249c4998137048a0bfc6af820515863b7c0238af480230034009800903ea) (ReplayFast.packedGroup 4 0x1d541e3892d01aa04dc338831f044a33a41ab90c480271d5419d83c71e2a36046f2827303ca035426a82cd0b7e0c7c09b4011800202cc69a8001001a004c00b80b1000e02ec0598005013a3c5400780c91b023794139833b0eaa03e406a800907b2011c0668893193e3e3c65c8675026e17bc041815b043e0b542d4810d01bd003e0038001017602cc002809d1e2a28e407c800d0026035400486b106e2003c08980c1024234d4483801d018e03f408a80e71ece00440588c2f091206440804011890e1d543ae80390312225440b83030f2a3a94137400f800e000400280f9016600340098d35005900160068013000202cc00380d50012099400180c90676001408980c118f61c5c78a8de504e6022c49589290336020400780cd002208ac04280b117a2151c4c7846a8023049c08c82010489003e19d8c9f0dc20b5412292a4800b00040598d350002003400b80b1016617f478a8009000603246c08de5011624a4139892b04ca009c06380ff0232041c0238245174203341028c8a80071d7c129882d13920dd402286ff1e0a02c407d85fd211a1d02000c00d0006002c00083a300e20592000c0030016001c004800d00820e8c038800103ea005401780051a6a02a2002c007000a486c54d8a9f06c23202001c00700121ac400680130dee)) (q (ReplayFast.packedGroup 2 0x2fc0064001801a001c00080bb0166001400583a3000634d40554005800202cc00380bb00121ac4002809d14723c5400780c91b02379413980110226030409080131a6a0052009cb2b1e2a36046f2826d12be02c47cf8935002500563aa833b078e250400a80630a72423c24983eb103a139c1348944802b) (ReplayFast.packedGroup 0 0x10012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2291382 : (runProg 6 (evenMask 217) (s2291382,get4 s2291382 0) p2291382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z764 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h43 h51 h58 h59 h60 h61 h64 h90 h96 h107 h110 h119 h125 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2291382 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u119 Z2847 119),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z802 1),(R Z3968 u51 51),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1546,(R u60 (R u43 Z2233 43) 60)⟩,⟨⟨(R u7 Z292 7),Z3199,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z982,Z4066,Z982,Z982⟩,(R u65 Z1684 65),(R u43 Z2388 43)⟩,⟨⟨(R u43 Z478 43),Z3417,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u7 Z1124 7),Z1849,Z2554⟩,⟨⟨(R Z631 u69 69),Z3817,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1360,Z2035,(R (R (R Z2721 u55 55) u61 61) u181 181)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u119 Z2887 119),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z849,Z3988,Z849,Z849⟩,(R u96 Z1569 96),(R (R Z2272 u107 107) u124 124)⟩,⟨⟨Z315,Z3244,Z315,Z315⟩,⟨Z1000,Z4086,Z1000,Z1000⟩,Z1720,Z2418⟩,⟨⟨(R Z525 u107 107),Z3491,(R Z525 u107 107),(R Z525 u107 107)⟩,(R Z1184 u32 32),Z1895,Z2587⟩,⟨⟨(R u70 Z670 70),Z3906,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u26 Z1389 26),(R u57 Z2072 57),Z2759⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2926 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z900,Z4008,Z900,Z900⟩,(R u96 Z1621 96),Z2320⟩,⟨⟨(R u1 Z383 1),(R u96 Z3305 96),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1045,Z4118,Z1045,Z1045⟩,(R u43 Z1748 43),Z2468⟩,⟨⟨Z562,Z3599,Z562,Z562⟩,(R u57 (R u26 Z1226 26) 57),(R u70 Z1938 70),(R u119 Z2639 119)⟩,⟨⟨(R u71 Z714 71),(R Z3928 u51 51),(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1451 u61 61) u157 157),Z2126,Z2782⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u121 Z2978 121),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z949,Z4030,Z949,Z949⟩,Z1640,Z2341⟩,⟨⟨(R u26 Z431 26),Z3353,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u6 Z1077 6),Z4146,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1820 u164 164),(R u57 Z2506 57)⟩,⟨⟨Z599,Z3651,Z599,Z599⟩,(R u26 Z1280 26),(R u71 Z1997 71),Z2679⟩,⟨⟨(R Z764 u32 32),Z3946,(R Z764 u32 32),(R Z764 u32 32)⟩,(R u26 Z1488 26),(R u43 Z2183 43),Z2802⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u119 Z2854 119),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z814 u145 145),Z3972,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1552,(R u60 Z2237 60)⟩,⟨⟨(R u7 Z297 7),(R (R Z3207 u110 110) u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z986,(R Z4071 u51 51),Z986,Z986⟩,Z1695,(R u43 Z2393 43)⟩,⟨⟨Z486,Z3427,Z486,Z486⟩,(R u71 Z1142 71),Z1860,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u6 Z641 6),Z3868,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1369,Z2045,(R u119 Z2729 119)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u119 Z2891 119),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u26 Z860 26),Z3994,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1573,Z2278⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u119 Z3254 119),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1004,Z4104,Z1004,Z1004⟩,Z1725,(R Z2430 u107 107)⟩,⟨⟨Z529,Z3505,Z529,Z529⟩,(R u96 Z1194 96),Z1905,Z2591⟩,⟨⟨Z686,Z3912,Z686,Z686⟩,(R u96 Z1406 96),(R u57 (R u43 Z2080 43) 57),Z2764⟩⟩,⟨⟨⟨Z161,(R u121 Z2930 121),Z161,Z161⟩,⟨Z925,Z4014,Z925,Z925⟩,(R u96 Z1626 96),(R (R Z2327 u110 110) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3317,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1054 u69 69),Z4132,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1775,Z2480⟩,⟨⟨Z568,Z3608,Z568,Z568⟩,(R u57 Z1234 57),(R u70 Z1950 70),Z2659⟩,⟨⟨(R u71 Z723 71),Z3932,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1460,(R (R Z2140 u58 58) u170 170),Z2786⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u121 Z3038 121),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z963,Z4036,Z963,Z963⟩,(R u1 Z1650 1),Z2346⟩,⟨⟨(R u26 Z440 26),Z3375,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u70 Z1093 70),Z4151,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1826,(R u121 Z2523 121)⟩,⟨⟨Z607,Z3668,Z607,Z607⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R u119 (R u71 Z2003 71) 119),Z2686⟩,⟨⟨(R u96 Z771 96),Z3952,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u26 Z1500 26),(R (R (R u43 Z2195 43) u59 59) u171 171),(R u119 Z2834 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u119 Z2858 119),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z3978,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1558 u32 32),Z2241⟩,⟨⟨(R u71 Z303 71),Z3211,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z990,Z4076,Z990,Z990⟩,Z1701,Z2398⟩,⟨⟨Z495,Z3445,Z495,Z495⟩,(R u71 Z1150 71),(R Z1875 u5 5),Z2570⟩,⟨⟨(R u6 Z648 6),Z3898,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1373,Z2054,Z2745⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2896,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z875,Z4000,Z875,Z875⟩,Z1579,Z2287⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3260 u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1027 u5 5),Z4108,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1733,Z2435⟩,⟨⟨(R Z551 u140 140),Z3522,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1202,(R u6 Z1918 6),Z2623⟩,⟨⟨(R u7 Z695 7),Z3918,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1425 u90 90) u124 124),(R u121 Z2098 121),Z2768⟩⟩,⟨⟨⟨Z187,(R u121 Z2936 121),Z187,Z187⟩,⟨Z931,Z4020,Z931,Z931⟩,(R u96 Z1632 96),Z2332⟩,⟨⟨(R u65 Z409 65),Z3321,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1063 6),Z4136,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1797 u107 107),(R Z2485 u110 110)⟩,⟨⟨Z575,Z3633,Z575,Z575⟩,(R u121 Z1258 121),(R u7 Z1967 7),Z2663⟩,⟨⟨(R u71 Z730 71),Z3938,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1476 u125 125),Z2157,Z2791⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3178,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z974 u148 148),Z4041,(R Z974 u148 148),(R Z974 u148 148)⟩,(R u1 Z1659 1),Z2353⟩,⟨⟨Z454,Z3382,Z454,Z454⟩,⟨(R u70 Z1100 70),(R Z4156 u51 51),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1837,(R u121 Z2531 121)⟩,⟨⟨Z613,Z3696,Z613,Z613⟩,Z1322,Z2017,(R Z2695 u124 124)⟩,⟨⟨Z778,Z3958,Z778,Z778⟩,(R u96 Z1511 96),(R u43 Z2225 43),(R u119 Z2838 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z2883 u55 55) u64 64) u184 184),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z837 65),Z3982,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1564 96),Z2262⟩,⟨⟨(R u71 Z311 71),(R (R (R (R Z3236 u55 55) u59 59) u64 64) u191 191),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z995,Z4082,Z995,Z995⟩,Z1710,Z2410⟩,⟨⟨Z512,Z3471,Z512,Z512⟩,(R u119 (R u71 Z1156 71) 119),Z1886,Z2582⟩,⟨⟨(R Z656 u142 142),Z3902,(R Z656 u142 142),(R Z656 u142 142)⟩,(R u26 Z1378 26),Z2062,Z2755⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2901,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z895 u90 90),(R Z4004 u51 51),(R Z895 u90 90),(R Z895 u90 90)⟩,(R u96 Z1616 96),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u1 Z376 1),Z3298,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1037,Z4114,Z1037,Z1037⟩,Z1743,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z556,Z3546,Z556,Z556⟩,Z1216,(R u6 Z1924 6),Z2629⟩,⟨⟨(R u7 Z703 7),Z3924,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1434,(R Z2112 u107 107),Z2777⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u121 Z2943 121),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z939,Z4025,Z939,Z939⟩,(R u96 Z1636 96),Z2336⟩,⟨⟨Z421,Z3327,Z421,Z421⟩,⟨(R u6 Z1071 6),(R Z4141 u51 51),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1803,(R u57 Z2493 57)⟩,⟨⟨Z579,Z3641,Z579,Z579⟩,(R u26 Z1272 26),(R u71 Z1988 71),(R u60 Z2667 60)⟩,⟨⟨Z746,Z3942,Z746,Z746⟩,(R Z1480 u125 125),(R Z2166 u110 110),Z2796⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z978,Z4046,Z978,Z978⟩,(R u65 Z1675 65),Z2384⟩,⟨⟨(R Z473 u90 90),Z3388,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨Z1110,Z4161,Z1110,Z1110⟩,Z1842,Z2545⟩,⟨⟨Z622,Z3749,Z622,Z622⟩,(R (R Z1345 u59 59) u155 155),Z2025,Z2700⟩,⟨⟨Z792,Z3964,Z792,Z792⟩,(R u96 Z1523 96),(R u60 (R u43 Z2229 43) 60),(R u119 Z2843 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u119 Z2849 119),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z804 1),Z3969,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1547,Z2234⟩,⟨⟨(R u7 Z294 7),Z3202,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z983,Z4068,Z983,Z983⟩,(R u65 Z1685 65),(R u43 Z2389 43)⟩,⟨⟨Z480,Z3422,Z480,Z480⟩,(R u7 Z1127 7),Z1850,Z2557⟩,⟨⟨Z633,Z3823,Z633,Z633⟩,Z1362,Z2038,(R (R (R Z2722 u55 55) u61 61) u181 181)⟩⟩,⟨⟨⟨Z35,(R u119 Z2888 119),Z35,Z35⟩,⟨(R u26 Z854 26),Z3991,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u96 Z1570 96),(R (R Z2273 u107 107) u124 124)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u119 Z3245 119),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1001,Z4088,Z1001,Z1001⟩,Z1721,Z2422⟩,⟨⟨(R Z526 u107 107),Z3495,(R Z526 u107 107),(R Z526 u107 107)⟩,(R Z1187 u32 32),(R Z1900 u69 69),Z2588⟩,⟨⟨(R u70 Z673 70),Z3909,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u60 (R u26 Z1390 26) 60),(R u57 Z2074 57),Z2760⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2927 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z903,Z4011,Z903,Z903⟩,(R u96 Z1623 96),(R (R Z2323 u110 110) u125 125)⟩,⟨⟨(R u1 Z386 1),(R u96 Z3306 96),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1048,Z4119,Z1048,Z1048⟩,(R u43 Z1751 43),Z2469⟩,⟨⟨Z563,Z3602,Z563,Z563⟩,(R u57 Z1229 57),(R u70 Z1941 70),Z2644⟩,⟨⟨(R u71 Z717 71),Z3929,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1453 u61 61) u157 157),Z2130,Z2783⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u121 Z2980 121),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z950,Z4031,Z950,Z950⟩,(R u1 Z1644 1),Z2342⟩,⟨⟨(R u26 Z433 26),Z3357,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u70 Z1086 70),(R Z4147 u51 51),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1823 u164 164),(R u121 Z2516 121)⟩,⟨⟨(R Z601 u5 5),Z3661,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u26 Z1283 26),(R u71 Z1999 71),Z2680⟩,⟨⟨Z766,Z3949,Z766,Z766⟩,Z1490,(R (R (R u43 Z2191 43) u59 59) u171 171),Z2803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u119 Z2855 119),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),Z3975,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1553,Z2238⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3208 u110 110) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z987,Z4072,Z987,Z987⟩,Z1696,(R u43 Z2394 43)⟩,⟨⟨(R u43 Z487 43),Z3430,(R u43 Z487 43),(R u43 Z487 43)⟩,(R u71 Z1144 71),Z1866,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u6 Z642 6),Z3895,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1370,Z2048,(R u119 Z2730 119)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u119 Z2892 119),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u26 Z863 26),Z3997,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1575,Z2280⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u119 Z3255 119),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1013,Z4105,Z1013,Z1013⟩,Z1727,(R Z2431 u107 107)⟩,⟨⟨Z532,Z3517,Z532,Z532⟩,Z1196,(R u6 Z1912 6),Z2592⟩,⟨⟨(R u7 Z688 7),Z3915,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1407 96),(R u57 Z2081 57),Z2765⟩⟩,⟨⟨⟨Z162,(R u121 Z2932 121),Z162,Z162⟩,⟨Z926,Z4015,Z926,Z926⟩,(R u96 Z1627 96),(R Z2328 u125 125)⟩,⟨⟨(R u65 Z402 65),Z3318,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1055 u69 69),Z4133,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1778,(R Z2482 u110 110)⟩,⟨⟨Z569,Z3610,Z569,Z569⟩,(R u57 Z1235 57),(R Z1952 u110 110),Z2660⟩,⟨⟨(R u71 Z726 71),Z3935,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1462,(R (R Z2141 u58 58) u170 170),Z2787⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u121 Z3040 121),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z964,Z4037,Z964,Z964⟩,(R u1 Z1653 1),Z2348⟩,⟨⟨Z443,Z3376,Z443,Z443⟩,⟨(R u70 Z1095 70),Z4152,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1831,(R u121 Z2525 121)⟩,⟨⟨Z609,Z3670,Z609,Z609⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u119 (R u71 Z2004 71) 119),Z2689⟩,⟨⟨Z772,Z3955,Z772,Z772⟩,(R Z1505 u32 32),(R (R (R u43 Z2196 43) u59 59) u171 171),(R u119 Z2835 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z832 65),Z3979,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1561 96),(R u60 Z2242 60)⟩,⟨⟨(R u71 Z308 71),(R (R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64) u191 191),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z991,Z4078,Z991,Z991⟩,Z1704,(R u43 Z2399 43)⟩,⟨⟨Z501,Z3446,Z501,Z501⟩,(R u119 (R u71 Z1152 71) 119),Z1880,Z2573⟩,⟨⟨(R u6 Z650 6),Z3899,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1374,Z2059,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2897,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z878,Z4001,Z878,Z878⟩,Z1586,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z368,Z3292,Z368,Z368⟩,⟨Z1032,Z4109,Z1032,Z1032⟩,Z1736,Z2437⟩,⟨⟨(R Z552 u140 140),Z3524,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u96 Z1204 96),(R u6 Z1920 6),(R u119 Z2625 119)⟩,⟨⟨(R u7 Z697 7),Z3921,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1428,(R u121 Z2100 121),Z2770⟩⟩,⟨⟨⟨Z188,(R u121 Z2937 121),Z188,Z188⟩,⟨Z933,Z4021,Z933,Z933⟩,(R u96 Z1633 96),Z2333⟩,⟨⟨(R u65 Z411 65),Z3323,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1065 6),Z4138,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1798 u107 107),Z2486⟩,⟨⟨Z576,Z3635,Z576,Z576⟩,(R u121 Z1260 121),(R u7 Z1971 7),(R u60 Z2664 60)⟩,⟨⟨(R u71 Z732 71),Z3939,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1477 u125 125),Z2163,Z2792⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z975 u148 148),(R Z4042 u51 51),(R Z975 u148 148),(R Z975 u148 148)⟩,(R Z1661 u161 161),Z2354⟩,⟨⟨Z460,Z3384,Z460,Z460⟩,⟨(R u70 Z1102 70),(R Z4157 u51 51),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1839,(R u121 Z2532 121)⟩,⟨⟨Z616,Z3742,Z616,Z616⟩,Z1334,Z2019,(R Z2697 u124 124)⟩,⟨⟨(R u96 Z781 96),Z3961,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1516,(R u60 (R u43 Z2226 43) 60),(R u119 Z2839 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z2884 u55 55) u64 64) u184 184),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z840,Z3985,Z840,Z840⟩,(R u96 Z1565 96),Z2264⟩,⟨⟨(R u71 Z312 71),(R (R (R (R Z3237 u55 55) u59 59) u61 61) u191 191),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z996,Z4083,Z996,Z996⟩,Z1715,Z2411⟩,⟨⟨Z521,Z3472,Z521,Z521⟩,Z1163,Z1889,Z2583⟩,⟨⟨(R u70 Z661 70),Z3903,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u60 (R u26 Z1379 26) 60),Z2064,Z2756⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2903,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z896 u90 90),Z4005,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u96 Z1617 96),Z2313⟩,⟨⟨(R u1 Z377 1),(R u96 Z3299 96),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1039,Z4115,Z1039,Z1039⟩,Z1744,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z557,Z3547,Z557,Z557⟩,(R u57 (R u26 Z1220 26) 57),(R u6 Z1925 6),(R u119 Z2632 119)⟩,⟨⟨(R u7 Z704 7),Z3925,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1439,Z2117,Z2778⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u121 Z2944 121),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z942,(R Z4026 u51 51),Z942,Z942⟩,(R u96 Z1637 96),Z2337⟩,⟨⟨(R u26 Z424 26),Z3328,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u6 Z1073 6),Z4142,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1804,(R u57 Z2496 57)⟩,⟨⟨Z580,Z3642,Z580,Z580⟩,(R u26 Z1274 26),(R u71 Z1991 71),Z2674⟩,⟨⟨Z752,Z3943,Z752,Z752⟩,Z1481,Z2167,Z2797⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z979,Z4047,Z979,Z979⟩,(R u65 Z1676 65),Z2385⟩,⟨⟨Z474,Z3390,Z474,Z474⟩,⟨(R u7 Z1116 7),Z4163,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1845,Z2547⟩,⟨⟨Z625,Z3752,Z625,Z625⟩,(R (R Z1346 u59 59) u155 155),Z2028,Z2706⟩,⟨⟨(R u1 Z795 1),Z3965,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1532 u90 90),(R u43 Z2230 43),(R u119 Z2844 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u119 Z2850 119),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z808 1),Z3970,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1549,(R u60 Z2235 60)⟩,⟨⟨(R u7 Z295 7),(R (R Z3205 u110 110) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z984,Z4069,Z984,Z984⟩,Z1687,Z2390⟩,⟨⟨(R u43 Z481 43),Z3424,(R u43 Z481 43),(R u43 Z481 43)⟩,(R (R Z1132 u55 55) u151 151),Z1851,Z2560⟩,⟨⟨(R u6 Z635 6),Z3854,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1365,Z2042,(R (R (R Z2724 u55 55) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u119 Z2889 119),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u26 Z856 26),Z3992,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1571,(R (R Z2274 u107 107) u124 124)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u119 Z3246 119),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1002,Z4089,Z1002,Z1002⟩,Z1722,Z2424⟩,⟨⟨Z527,Z3500,Z527,Z527⟩,Z1190,(R Z1901 u69 69),Z2589⟩,⟨⟨(R u70 Z676 70),Z3910,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u60 (R u26 Z1391 26) 60),(R u57 (R u43 Z2076 43) 57),Z2761⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2928 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z921 u51 51),Z4012,(R Z921 u51 51),(R Z921 u51 51)⟩,(R u96 Z1624 96),(R (R Z2325 u110 110) u125 125)⟩,⟨⟨(R Z391 u137 137),(R u96 Z3310 96),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R Z1051 u69 69),Z4121,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u43 Z1757 43),Z2478⟩,⟨⟨Z564,Z3603,Z564,Z564⟩,(R u57 Z1231 57),(R u70 Z1944 70),Z2647⟩,⟨⟨(R u71 Z720 71),Z3930,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1454 u61 61) u157 157),Z2135,Z2784⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z2998 u90 90) u124 124),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z4033,Z951,Z951⟩,(R u1 Z1647 1),Z2343⟩,⟨⟨Z434,Z3372,Z434,Z434⟩,⟨(R u70 Z1089 70),Z4148,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1824 u164 164),(R u121 Z2519 121)⟩,⟨⟨(R Z602 u5 5),Z3663,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u26 Z1286 26),(R u119 (R u71 Z2000 71) 119),Z2683⟩,⟨⟨(R u96 Z768 96),Z3950,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1491,(R (R (R u43 Z2193 43) u59 59) u171 171),Z2804⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u119 Z2856 119),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z3976,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1555 u32 32),(R u60 Z2239 60)⟩,⟨⟨(R u71 Z301 71),(R (R Z3209 u110 110) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z988,Z4073,Z988,Z988⟩,Z1698,(R u43 Z2395 43)⟩,⟨⟨(R u43 Z490 43),Z3441,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u119 (R u71 Z1146 71) 119),Z1869,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u6 Z644 6),Z3896,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1371,Z2049,Z2736⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u119 Z2893 119),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z868,Z3998,Z868,Z868⟩,Z1576,Z2281⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3256,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1022,Z4106,Z1022,Z1022⟩,Z1730,(R Z2433 u107 107)⟩,⟨⟨Z538,Z3519,Z538,Z538⟩,(R u96 Z1198 96),(R u6 Z1914 6),Z2593⟩,⟨⟨(R u7 Z691 7),Z3916,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1409,(R u57 Z2083 57),Z2766⟩⟩,⟨⟨⟨Z163,(R u121 Z2933 121),Z163,Z163⟩,⟨Z928,Z4017,Z928,Z928⟩,(R u96 Z1628 96),Z2330⟩,⟨⟨(R u65 Z405 65),Z3319,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1056 u69 69),(R Z4134 u51 51),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1784,(R Z2483 u110 110)⟩,⟨⟨Z572,Z3613,Z572,Z572⟩,(R u121 Z1255 121),Z1958,(R u60 Z2661 60)⟩,⟨⟨(R u71 Z727 71),Z3936,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1466,(R (R Z2143 u58 58) u170 170),Z2788⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3050 u107 107) u124 124),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z972 u148 148),Z4039,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u1 Z1655 1),Z2350⟩,⟨⟨Z448,Z3378,Z448,Z448⟩,⟨(R u70 Z1097 70),(R Z4153 u51 51),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1834,(R u121 Z2528 121)⟩,⟨⟨Z610,Z3689,Z610,Z610⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),Z2011,Z2692⟩,⟨⟨(R u96 Z775 96),Z3956,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1509 96),Z2223,(R u119 Z2836 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z2880 u55 55) u64 64) u184 184),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z834 65),Z3980,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1562 96),(R u60 Z2243 60)⟩,⟨⟨(R u71 Z309 71),(R (R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64) u191 191),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z992,Z4079,Z992,Z992⟩,Z1705,(R u43 Z2401 43)⟩,⟨⟨Z503,Z3469,Z503,Z503⟩,(R u71 Z1153 71),Z1883,Z2579⟩,⟨⟨(R u6 Z651 6),Z3900,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1375,Z2060,Z2753⟩⟩,⟨⟨⟨Z88,Z2898,Z88,Z88⟩,⟨Z884,Z4002,Z884,Z884⟩,(R u96 Z1614 96),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u1 Z370 1),Z3293,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1034,Z4111,Z1034,Z1034⟩,Z1741,Z2444⟩,⟨⟨(R Z553 u140 140),Z3525,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u96 Z1207 96),(R u6 Z1921 6),(R u119 Z2626 119)⟩,⟨⟨(R u7 Z700 7),Z3922,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1430,(R u121 Z2107 121),Z2771⟩⟩,⟨⟨⟨Z189,(R u121 Z2938 121),Z189,Z189⟩,⟨Z935,Z4023,Z935,Z935⟩,(R u96 Z1634 96),Z2334⟩,⟨⟨(R u65 Z412 65),Z3325,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1067 6),Z4139,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1799,(R Z2487 u110 110)⟩,⟨⟨Z577,Z3637,Z577,Z577⟩,(R u121 Z1261 121),(R u7 Z1973 7),(R u60 Z2665 60)⟩,⟨⟨Z735,Z3940,Z735,Z735⟩,(R Z1478 u125 125),(R Z2164 u110 110),Z2793⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z976 u148 148),Z4043,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u65 Z1670 65),Z2382⟩,⟨⟨(R Z468 u90 90),Z3385,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u70 Z1103 70),Z4158,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1840,Z2537⟩,⟨⟨Z618,Z3743,Z618,Z618⟩,Z1339,Z2022,(R Z2698 u124 124)⟩,⟨⟨(R u96 Z784 96),Z3962,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1517,(R u43 Z2227 43),(R u119 Z2840 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z2885 u64 64) u184 184),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z845,Z3986,Z845,Z845⟩,(R u96 Z1566 96),Z2267⟩,⟨⟨(R u71 Z313 71),(R u119 Z3242 119),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z998,(R Z4084 u51 51),Z998,Z998⟩,Z1716,Z2412⟩,⟨⟨(R Z522 u107 107),Z3475,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1170,Z1890,Z2584⟩,⟨⟨(R u70 Z664 70),Z3904,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u60 Z1384 60),(R u57 (R u43 Z2067 43) 57),Z2757⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2904,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z897 u90 90),Z4006,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u96 Z1619 96),Z2315⟩,⟨⟨(R u1 Z379 1),(R u96 Z3300 96),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,Z4116,Z1041,Z1041⟩,Z1745,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z558,Z3550,Z558,Z558⟩,(R u57 (R u26 Z1223 26) 57),(R Z1926 u166 166),(R u119 Z2633 119)⟩,⟨⟨(R u7 Z706 7),Z3926,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1442,Z2122,Z2780⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R u121 Z2945 121) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z945,Z4027,Z945,Z945⟩,(R u96 Z1638 96),Z2339⟩,⟨⟨Z425,Z3351,Z425,Z425⟩,⟨(R u6 Z1074 6),Z4143,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1806,(R u57 Z2497 57)⟩,⟨⟨Z590,Z3644,Z590,Z590⟩,(R u26 Z1275 26),(R u71 Z1993 71),Z2676⟩,⟨⟨(R Z760 u32 32),Z3944,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u26 Z1486 26),(R Z2168 u110 110),Z2800⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3195,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z980,Z4063,Z980,Z980⟩,(R u65 Z1679 65),Z2386⟩,⟨⟨Z475,Z3412,Z475,Z475⟩,⟨(R u7 Z1118 7),Z4164,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1847,Z2548⟩,⟨⟨(R Z627 u69 69),Z3756,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1350,Z2033,Z2707⟩,⟨⟨(R u1 Z798 1),Z3966,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1534,(R u60 (R u43 Z2231 43) 60),(R u119 Z2845 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u119 Z2853 119),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z811 1),Z3971,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1550,Z2236⟩,⟨⟨(R u7 Z296 7),(R Z3206 u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z985,Z4070,Z985,Z985⟩,Z1693,Z2392⟩,⟨⟨(R u43 Z484 43),Z3425,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u71 Z1139 71),Z1852,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u6 Z638 6),Z3866,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1366,Z2043,(R (R (R Z2726 u55 55) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u119 Z2890 119),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z858,Z3993,Z858,Z858⟩,Z1572,Z2276⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3247,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1003,Z4102,Z1003,Z1003⟩,Z1724,(R Z2429 u107 107)⟩,⟨⟨Z528,Z3501,Z528,Z528⟩,(R u96 Z1191 96),(R Z1902 u69 69),Z2590⟩,⟨⟨(R Z682 u110 110),Z3911,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u60 Z1395 60),(R u57 (R u43 Z2078 43) 57),Z2762⟩⟩,⟨⟨⟨Z141,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z141,Z141⟩,⟨(R Z924 u51 51),Z4013,(R Z924 u51 51),(R Z924 u51 51)⟩,(R u96 Z1625 96),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R u65 Z396 65),(R Z3311 u124 124),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),Z4122,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1769 u51 51),Z2479⟩,⟨⟨Z566,Z3606,Z566,Z566⟩,(R u57 Z1232 57),(R u70 Z1947 70),(R u60 Z2658 60)⟩,⟨⟨(R u71 Z721 71),Z3931,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1457,(R (R Z2138 u58 58) u170 170),Z2785⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u121 Z3036 121),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z957,Z4034,Z957,Z957⟩,(R u1 Z1649 1),Z2345⟩,⟨⟨(R u26 Z437 26),Z3373,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u70 Z1091 70),Z4149,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1825 u164 164),(R u121 Z2522 121)⟩,⟨⟨(R Z604 u5 5),Z3665,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u71 Z2002 71),Z2685⟩,⟨⟨Z769,Z3951,Z769,Z769⟩,(R u26 Z1499 26),(R (R (R u43 Z2194 43) u59 59) u171 171),(R u119 Z2833 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u119 Z2857 119),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z826 65),Z3977,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1557 u32 32),(R u60 Z2240 60)⟩,⟨⟨(R u71 Z302 71),(R Z3210 u110 110),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z989,Z4075,Z989,Z989⟩,Z1699,Z2396⟩,⟨⟨(R u43 Z493 43),Z3443,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u71 Z1148 71),(R Z1874 u5 5),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u6 Z647 6),Z3897,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1372,Z2051,(R u119 Z2742 119)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u119 Z2895 119),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z872,Z3999,Z872,Z872⟩,Z1578,Z2283⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u119 Z3257 119),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1025 u5 5),(R Z4107 u51 51),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1731,(R Z2434 u107 107)⟩,⟨⟨(R Z550 u140 140),Z3521,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u96 Z1200 96),(R u6 Z1915 6),(R u119 Z2621 119)⟩,⟨⟨(R u7 Z694 7),Z3917,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1418 96),(R u121 Z2096 121),Z2767⟩⟩,⟨⟨⟨Z164,(R u121 Z2934 121),Z164,Z164⟩,⟨Z929,Z4018,Z929,Z929⟩,(R u96 Z1629 96),Z2331⟩,⟨⟨(R u65 Z408 65),Z3320,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1057,Z4135,Z1057,Z1057⟩,(R Z1794 u107 107),(R Z2484 u110 110)⟩,⟨⟨Z574,Z3632,Z574,Z574⟩,(R u121 Z1257 121),(R u7 Z1965 7),(R u60 Z2662 60)⟩,⟨⟨(R u71 Z729 71),Z3937,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,Z2147,Z2790⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3158,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z973 u148 148),Z4040,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u1 Z1656 1),Z2351⟩,⟨⟨Z451,Z3380,Z451,Z451⟩,⟨(R u70 Z1099 70),(R Z4154 u51 51),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1836,(R u121 Z2529 121)⟩,⟨⟨Z612,Z3690,Z612,Z612⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z2016,(R Z2694 u124 124)⟩,⟨⟨(R u96 Z777 96),Z3957,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1510 96),(R u43 Z2224 43),(R u119 Z2837 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z2881 u55 55) u64 64) u184 184),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z835 65),Z3981,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1563 96),Z2260⟩,⟨⟨(R u71 Z310 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z993,Z4081,Z993,Z993⟩,Z1707,Z2406⟩,⟨⟨Z506,Z3470,Z506,Z506⟩,(R u119 (R u71 Z1155 71) 119),Z1884,Z2581⟩,⟨⟨(R u6 Z653 6),Z3901,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u26 Z1377 26),Z2061,Z2754⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2899,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z892 u90 90),(R Z4003 u51 51),(R Z892 u90 90),(R Z892 u90 90)⟩,(R u96 Z1615 96),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u1 Z373 1),(R u96 Z3294 96),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z4112,Z1035,Z1035⟩,Z1742,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z554,Z3545,Z554,Z554⟩,Z1212,(R u6 Z1923 6),(R u119 Z2627 119)⟩,⟨⟨(R u7 Z701 7),Z3923,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1431,(R u121 Z2109 121),Z2776⟩⟩,⟨⟨⟨Z190,(R u121 Z2942 121),Z190,Z190⟩,⟨Z937,Z4024,Z937,Z937⟩,(R u96 Z1635 96),Z2335⟩,⟨⟨Z417,Z3326,Z417,Z417⟩,⟨(R u6 Z1069 6),Z4140,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1800,Z2488⟩,⟨⟨Z578,Z3639,Z578,Z578⟩,(R Z1263 u90 90),(R u7 Z1976 7),Z2666⟩,⟨⟨Z739,Z3941,Z739,Z739⟩,(R Z1479 u125 125),(R Z2165 u110 110),Z2794⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z977 u148 148),Z4044,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u65 Z1673 65),(R u43 Z2383 43)⟩,⟨⟨(R Z472 u90 90),Z3386,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨Z1105,Z4160,Z1105,Z1105⟩,Z1841,Z2541⟩,⟨⟨Z619,Z3746,Z619,Z619⟩,(R (R Z1344 u59 59) u155 155),Z2023,(R Z2699 u124 124)⟩,⟨⟨Z787,Z3963,Z787,Z787⟩,(R u96 Z1522 96),(R u43 Z2228 43),(R u119 Z2841 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u119 Z2886 119),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u26 Z847 26),Z3987,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u96 Z1567 96),(R (R Z2270 u107 107) u124 124)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3243,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z999,Z4085,Z999,Z999⟩,Z1718,Z2416⟩,⟨⟨(R Z524 u107 107),Z3489,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1176,Z1892,Z2586⟩,⟨⟨(R u70 Z667 70),Z3905,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u60 Z1385 60),(R u57 Z2070 57),Z2758⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2911,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z898,Z4007,Z898,Z898⟩,(R u96 Z1620 96),Z2317⟩,⟨⟨(R u1 Z382 1),Z3304,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1043,(R Z4117 u51 51),Z1043,Z1043⟩,Z1746,Z2467⟩,⟨⟨Z560,Z3598,Z560,Z560⟩,(R u57 (R u26 Z1225 26) 57),(R u70 Z1935 70),(R u119 Z2637 119)⟩,⟨⟨(R Z709 u143 143),(R Z3927 u51 51),(R Z709 u143 143),(R Z709 u143 143)⟩,(R (R Z1450 u61 61) u157 157),Z2124,Z2781⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u121 Z2977 121),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z947,Z4028,Z947,Z947⟩,(R u96 Z1639 96),Z2340⟩,⟨⟨(R u26 Z427 26),Z3352,(R u26 Z427 26),(R u26 Z427 26)⟩,⟨(R u6 Z1076 6),Z4145,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1812,(R u57 Z2505 57)⟩,⟨⟨Z596,Z3645,Z596,Z596⟩,(R u26 Z1277 26),(R u119 (R u71 Z1994 71) 119),Z2677⟩,⟨⟨(R Z763 u32 32),Z3945,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u26 Z1487 26),(R Z2169 u110 110),Z2801⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3197,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z981,Z4065,Z981,Z981⟩,(R u65 Z1681 65),(R u43 Z2387 43)⟩,⟨⟨Z477,Z3415,Z477,Z477⟩,⟨(R u7 Z1122 7),Z4167,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1848,Z2551⟩,⟨⟨(R Z628 u69 69),Z3816,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1356,Z2034,Z2719⟩,⟨⟨(R u1 Z800 1),(R Z3967 u51 51),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1545,(R u43 Z2232 43),(R u119 Z2846 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2291382 ok2291382)
