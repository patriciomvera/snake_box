import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8523735135) (lf 155653) (lf 155653)) (node (lf 128104984289417) (lf 126457259802696) (lf 128104984289417) (lf 128104984289417)) (lf 9445602264933327044768) (lf 139652943790238)) (node (node (lf 46732801187861) (lf 3326231) (lf 46732801187861) (lf 46732801187861)) (lf 91882494582086001678942224) (lf 128107668971721) (lf 57731273498697)) (node (node (lf 14698127515) (lf 3187075) (lf 14698127515) (lf 14698127515)) (lf 4362543159) (lf 5436465229) (lf 110016824881924623630434348)) (node (node (lf 29140078338083) (lf 92369177608216) (lf 29140078338083) (lf 29140078338083)) (lf 106115557138605) (lf 14564360344) (lf 9372022478413690945710))) (node (node (node (lf 79791760605864921497911300) (lf 1153061708850118846) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15772016811) (lf 15704342614) (lf 15772016811) (lf 15772016811)) (lf 55531042086981) (lf 1892579)) (node (node (lf 30238650327059) (lf 3309863) (lf 30238650327059) (lf 30238650327059)) (lf 1499315) (lf 14698537163) (lf 62129453998121)) (node (node (lf 14832345243) (lf 15301640197) (lf 14832345243) (lf 14832345243)) (lf 101717107974297) (lf 1745107) (lf 139104127590605)) (node (node (lf 125356406571173) (lf 105564391079976) (lf 125356406571173) (lf 125356406571173)) (lf 11732417495893667069982) (lf 990912328639266970) (lf 132507192074417))) (node (node (node (lf 385055) (lf 3227907) (lf 385055) (lf 385055)) (node (lf 12684992677) (lf 131956831289446) (lf 12684992677) (lf 12684992677)) (lf 47834058006599) (lf 130307497435301)) (node (node (lf 18143619768329) (lf 3350935) (lf 18143619768329) (lf 18143619768329)) (lf 828761849185206420) (lf 13758980293) (lf 1080992018976014504)) (node (node (lf 10805829787) (lf 15704342535) (lf 10805829787) (lf 10805829787)) (lf 12685041835) (lf 990910679573217428) (lf 69826572574799)) (node (node (lf 127005338443943) (lf 119858847760436) (lf 127005338443943) (lf 127005338443943)) (lf 17114325151) (lf 68725718556701) (lf 2023635))) (node (node (node (lf 1187977) (lf 3326221) (lf 1187977) (lf 1187977)) (lf 11745452199) (lf 48933703852103) (lf 131407277777063)) (node (node (lf 119307817394325) (lf 3211601) (lf 119307817394325) (lf 119307817394325)) (lf 100617327796375) (lf 6375989319) (lf 1941613)) (node (node (lf 2214830105) (lf 704529) (lf 2214830105) (lf 2214830105)) (lf 68723839311917) (lf 5973401625) (lf 132507192058063)) (node (node (lf 3837174995301750308872) (lf 138550679928886) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691421857) (lf 6376087583) (lf 1702429936700964954)))) (node (node (node (node (lf 73733) (lf 69826371108926) (lf 73733) (lf 73733)) (node (lf 8560081976655523119240) (lf 139651399532616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1728709) (lf 6376103969)) (node (node (lf 117108525703317) (lf 3178785) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783081) (lf 8560226109437932765320) (lf 62129454243881)) (node (node (lf 2214830107) (lf 3309947) (lf 2214830107) (lf 2214830107)) (lf 35737953542185) (lf 62127843418185) (lf 132507057873101)) (node (node (lf 55528357437477) (lf 109961363914776) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472861) (lf 423388948615217178) (lf 62129856716849))) (node (node (node (lf 109962438246537) (lf 141304359002353) (lf 109962438246537) (lf 109962438246537)) (node (lf 4094042157) (lf 125358956118106) (lf 4094042157) (lf 4094042157)) (lf 13758963909) (lf 59930162274341)) (node (node (lf 84022336846697872777953286) (lf 3309867) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 32989107363860) (lf 1053962173398221003) (lf 128108608659625)) (node (node (lf 12684861589) (lf 16912449541) (lf 12684861589) (lf 12684861589)) (lf 106115288703145) (lf 50583441154116) (lf 8855504637150434525356)) (node (node (lf 56627600613411) (lf 119858042454056) (lf 56627600613411) (lf 56627600613411)) (lf 12953575599) (lf 6241869901) (lf 141303419347153))) (node (node (node (lf 1302673) (lf 3318163) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 138554169589866) (lf 1433647) (lf 1433647)) (lf 12027664488512367419398) (lf 1062975421309026468)) (node (node (lf 3246879176145877778440) (lf 3293509) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 34638441930775) (lf 14832771277) (lf 495455339819909162)) (node (node (lf 10671579287) (lf 10201735192) (lf 10671579287) (lf 10671579287)) (lf 12819259547) (lf 52232641372183) (lf 61030076833839)) (node (node (lf 126455515512999) (lf 131953475846196) (lf 126455515512999) (lf 126455515512999)) (lf 1581121) (lf 121510733455517) (lf 1728691))) (node (node (node (lf 1543675923) (lf 3260687) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 3837319124235667931144) (lf 131407143526567)) (node (node (lf 6789122479188201341064) (lf 3277151) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9076653869361651925158) (lf 14027448523) (lf 62129722712109)) (node (node (lf 88521357631641) (lf 15301640209) (lf 88521357631641) (lf 88521357631641)) (lf 11658630518499183001628) (lf 5973385289) (lf 140203773485287)) (node (node (lf 128104447402149) (lf 12885606464) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744817) (lf 8523604047) (lf 8389369917)))) (node (node (node (node (lf 73735) (lf 141304358887647) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 126458065109076) (lf 1400875) (lf 1400875)) (lf 1859783) (lf 51683221241888)) (node (node (lf 116558702772373) (lf 3178789) (lf 116558702772373) (lf 116558702772373)) (lf 132503030833321) (lf 1663051) (lf 7584161893)) (node (node (lf 6241394717) (lf 11274616837) (lf 6241394717) (lf 6241394717)) (lf 3825639465) (lf 114912858317001) (lf 130307900350637)) (node (node (lf 88255274378863047984037892) (lf 125354526933016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1564735) (lf 121510733439131) (lf 508967238280806448))) (node (node (node (lf 9887797121271134814212) (lf 141304291885296) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315365933) (lf 138553095848026) (lf 7315365933) (lf 7315365933)) (lf 15369609413) (lf 59380406452260)) (node (node (lf 10604445847) (lf 3309873) (lf 10604445847) (lf 10604445847)) (lf 103915996995749) (lf 5436448837) (lf 132506789388489)) (node (node (lf 1302559) (lf 12080021511) (lf 1302559) (lf 1302559)) (lf 864792845495992488) (lf 119311307530389) (lf 1957999)) (node (node (lf 30239724199971) (lf 131952670539816) (lf 30239724199971) (lf 30239724199971)) (lf 106115691372703) (lf 68725718605909) (lf 132506789224625))) (node (node (node (lf 1695903) (lf 3211529) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 139654889193596) (lf 3154468903) (lf 3154468903)) (lf 15503794375) (lf 61029808136231)) (node (node (lf 101715094462613) (lf 3227975) (lf 101715094462613) (lf 101715094462613)) (lf 30790016876566) (lf 15906611405) (lf 130307900137643)) (node (node (lf 14966579351) (lf 12080783412) (lf 14966579351) (lf 14966579351)) (lf 104466222563482) (lf 423386749323493398) (lf 110620845065368920025317422)) (node (node (lf 1384489) (lf 109963377180726) (lf 1384489) (lf 1384489)) (lf 35738222010417) (lf 139103053717661) (lf 16577781943))) (node (node (node (lf 1220629) (lf 3195157) (lf 1220629) (lf 1220629)) (lf 35737416622121) (lf 119310502125765) (lf 9076870068535266394278)) (node (node (lf 7969822190145161576584) (lf 3342701) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9076653868811560468630) (lf 13893198023) (lf 68727060930661)) (node (node (lf 864779649745649808) (lf 15704342545) (lf 864779649745649808) (lf 864779649745649808)) (lf 12953559213) (lf 48933972287513) (lf 140203773485231)) (node (node (lf 128104447402121) (lf 128655746220096) (lf 128104447402121) (lf 128104447402121)) (lf 141300197728433) (lf 52232909938719) (lf 141304224522429)))) (node (node (node (node (lf 1122313) (lf 140204310388927) (lf 1122313) (lf 1122313)) (node (lf 1342130966160048171) (lf 139652204838996) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 1613893) (lf 15504023779)) (node (node (lf 47830433718291) (lf 3326245) (lf 47830433718291) (lf 47830433718291)) (lf 8855234388183685070992) (lf 120410416455883) (lf 7047258153)) (node (node (lf 3394471143134332141588) (lf 13422362629) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 4362543129) (lf 1080978823360118928) (lf 132507057823949)) (node (node (lf 125906229502117) (lf 138548666662936) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956079) (lf 120410684874907) (lf 132507192107217))) (node (node (node (lf 1417373) (lf 3162371) (lf 1417373) (lf 1417373)) (node (lf 15906218155) (lf 131956697071716) (lf 15906218155) (lf 15906218155)) (lf 125908377215173) (lf 125909316706469)) (node (node (lf 1253401) (lf 3309885) (lf 1253401) (lf 1253401)) (lf 101716973625493) (lf 7315497029) (lf 1080992019110461640)) (node (node (lf 4228112407) (lf 704519) (lf 4228112407) (lf 4228112407)) (lf 864792845361676440) (lf 121510599237781) (lf 62129856929839)) (node (node (lf 88858040197222780681601030) (lf 105565196386356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12819292335) (lf 6241820701) (lf 9445818464107209818288))) (node (node (node (lf 139273) (lf 3195149) (lf 139273) (lf 139273)) (lf 11879702699) (lf 1646665) (lf 57181517430822)) (node (node (lf 101715094462601) (lf 3195211) (lf 101715094462601) (lf 101715094462601)) (lf 105015777091751) (lf 6376005711) (lf 1071986469458690218)) (node (node (lf 2214846493) (lf 13422362641) (lf 2214846493) (lf 2214846493)) (lf 1548349) (lf 5973401685) (lf 140203907735787)) (node (node (lf 26940786647049) (lf 125356540198966) (lf 26940786647049) (lf 26940786647049)) (lf 292768064666468384) (lf 1826911) (lf 1024091))) (node (node (node (lf 46732801122323) (lf 3162391) (lf 46732801122323) (lf 46732801122323)) (lf 62125695672361) (lf 128106595147913) (lf 9076870067985174806694)) (node (node (lf 1270031589472165906) (lf 3309935) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 31339772813337) (lf 16040714439) (lf 68727060930605)) (node (node (lf 23092294615075) (lf 16912449553) (lf 23092294615075) (lf 23092294615075)) (lf 12685058205) (lf 729113) (lf 9372026984762366017710)) (node (node (lf 101716168319113) (lf 116561655005256) (lf 101716168319113) (lf 101716168319113)) (lf 7121298999747529801888) (lf 140202699612367) (lf 140754468700348))))) (node (node (node (node (node (lf 286725) (lf 8523735103) (lf 286725) (lf 286725)) (node (lf 128105521160329) (lf 128656283091016) (lf 128105521160329) (lf 128105521160329)) (lf 9445602263833815416992) (lf 1144036915530023070)) (node (node (lf 83417800140907063963435012) (lf 3162395) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 97318524526761) (lf 119311039013001) (lf 57731273498665)) (node (node (lf 14698143899) (lf 3195259) (lf 14698143899) (lf 14698143899)) (lf 31339772715033) (lf 5436465225) (lf 110016824868412175078228012)) (node (node (lf 55528357404707) (lf 98966247473176) (lf 55528357404707) (lf 55528357404707)) (lf 106115557138589) (lf 14564262040) (lf 1974385))) (node (node (node (lf 110512261243017) (lf 1153061708849987774) (lf 110512261243017) (lf 110512261243017)) (node (lf 128654538801323) (lf 16107044950) (lf 128654538801323) (lf 128654538801323)) (lf 11953868503918762827780) (lf 1925347)) (node (node (lf 47830836371475) (lf 3326247) (lf 47830836371475) (lf 47830836371475)) (lf 1482805) (lf 15772278987) (lf 7047028777)) (node (node (lf 10805813397) (lf 15435874309) (lf 10805813397) (lf 10805813397)) (lf 106115288719529) (lf 1794259) (lf 139104127590573)) (node (node (lf 1368103) (lf 109962437656616) (lf 1368103) (lf 1368103)) (lf 11732696719620923834398) (lf 999919527894007962) (lf 141303419363537))) (node (node (node (lf 647199) (lf 3252619) (lf 647199) (lf 647199)) (node (lf 15906218149) (lf 138553901154406) (lf 15906218149) (lf 15906218149)) (lf 56630151028807) (lf 1062977070778040516)) (node (node (lf 18143619751945) (lf 3178821) (lf 18143619751945) (lf 18143619751945)) (lf 846776247694688404) (lf 14832738507) (lf 1925227)) (node (node (lf 10805829783) (lf 16107044871) (lf 10805829783) (lf 10805829783)) (lf 12685041819) (lf 972894631594852500) (lf 69826572574767)) (node (node (lf 127005875314855) (lf 125356405981236) (lf 127005875314855) (lf 127005875314855)) (lf 140200551833775) (lf 105181121517887267174711324) (lf 2023603))) (node (node (node (lf 1319057) (lf 3162383) (lf 1319057) (lf 1319057)) (lf 12819226795) (lf 44535120453641) (lf 135805324288199)) (node (node (lf 101715094446217) (lf 3260753) (lf 101715094446217) (lf 101715094446217)) (lf 105015642742935) (lf 7449731143) (lf 62129722712165)) (node (node (lf 4362346525) (lf 1187926) (lf 4362346525) (lf 4362346525)) (lf 68723839311901) (lf 5973401673) (lf 132507192058031)) (node (node (lf 97318121824421) (lf 139650191573046) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744829) (lf 6376054863) (lf 2072701)))) (node (node (node (node (lf 172037) (lf 141304358953199) (lf 172037) (lf 172037)) (node (lf 8560118005452542083208) (lf 14227783764) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1859781) (lf 6376005665)) (node (node (lf 117110136316053) (lf 3211553) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849705) (lf 8560262138234951729288) (lf 7047274569)) (node (node (lf 1946378261) (lf 3342715) (lf 1946378261) (lf 1946378261)) (lf 35737953542169) (lf 7583965261) (lf 132507057873069)) (node (node (lf 55528894308389) (lf 116558433779736) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971885) (lf 122610379350227) (lf 62129722499121))) (node (node (node (lf 368669) (lf 141304359002305) (lf 368669) (lf 368669)) (node (lf 7315267629) (lf 126458467762266) (lf 7315267629) (lf 7315267629)) (lf 14295834821) (lf 59380608049220)) (node (node (lf 84023517438318590189256710) (lf 3178801) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 30789882642452) (lf 1679437) (lf 132506789404873)) (node (node (lf 14832345237) (lf 17046683653) (lf 14832345237) (lf 14832345237)) (lf 106115288703129) (lf 50583441154068) (lf 9298240007368015970476)) (node (node (lf 30239724216359) (lf 125355600674856) (lf 30239724216359) (lf 30239724216359)) (lf 12953575583) (lf 8389369947) (lf 132507057660081))) (node (node (node (lf 1433745) (lf 3326211) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 139653681234026) (lf 3288719399) (lf 3288719399)) (lf 12027736546106405347334) (lf 1062977070777794724)) (node (node (lf 3246879176145877762056) (lf 3342661) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 34638307581975) (lf 15906513101) (lf 131407546245323)) (node (node (lf 12819095707) (lf 11274616849) (lf 12819095707) (lf 12819095707)) (lf 12819194011) (lf 51682952798278) (lf 69826438291535)) (node (node (lf 126456052383911) (lf 138550545711156) (lf 126456052383911) (lf 126456052383911)) (lf 35738356260913) (lf 139103053766861) (lf 135255098540210))) (node (node (node (lf 1812111379) (lf 3293455) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 3837319128084159971336) (lf 131407143297191)) (node (node (lf 7969714099905612644488) (lf 3318163) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9076653869361651925142) (lf 14027448519) (lf 68726792478821)) (node (node (lf 106113677910169) (lf 15302008932) (lf 106113677910169) (lf 106113677910169)) (lf 11658900736126696652828) (lf 729173) (lf 131407411994831)) (node (node (lf 101716705222823) (lf 119859653066816) (lf 101716705222823) (lf 101716705222823)) (lf 141300197744801) (lf 8523603999) (lf 68726725247036)))) (node (node (node (node (lf 188423) (lf 141304358887615) (lf 188423) (lf 188423)) (node (lf 25841543503907) (lf 128657088397396) (lf 25841543503907) (lf 25841543503907)) (lf 1728715) (lf 51683221176352)) (node (node (lf 116560313417877) (lf 3195173) (lf 116560313417877) (lf 116560313417877)) (lf 132504104607917) (lf 1486237360290627659) (lf 62129454227529)) (node (node (lf 4093878293) (lf 12080021509) (lf 4093878293) (lf 4093878293)) (lf 3825639449) (lf 132505178595529) (lf 139104127639757)) (node (node (lf 99517413531813) (lf 126454038577176) (lf 99517413531813) (lf 99517413531813)) (lf 35738356211759) (lf 121510733373595) (lf 508967238012370992))) (node (node (node (lf 1286289) (lf 141304291885248) (lf 1286289) (lf 1286289)) (node (lf 11879686315) (lf 139652607492186) (lf 11879686315) (lf 11879686315)) (lf 15369674949) (lf 486445941139210276)) (node (node (lf 12215058583) (lf 3326257) (lf 12215058583) (lf 12215058583)) (lf 99517816152213) (lf 6241787981) (lf 132506789388457)) (node (node (lf 2214846487) (lf 12885426183) (lf 2214846487) (lf 2214846487)) (lf 864792845495992472) (lf 121510330785989) (lf 62129856929895)) (node (node (lf 56628003266595) (lf 138549740404776) (lf 56628003266595) (lf 56628003266595)) (lf 140200686117047) (lf 51133398294557) (lf 9445818464107210014928))) (node (node (node (lf 1695919) (lf 3227913) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 127007486189767) (lf 60480119693382)) (node (node (lf 119307280507029) (lf 3293511) (lf 119307280507029) (lf 119307280507029)) (lf 279253966913847318) (lf 8707854109071898132676) (lf 131407411765419)) (node (node (lf 14966841503) (lf 12215001142) (lf 14966841503) (lf 14966841503)) (lf 104466222497946) (lf 1777753) (lf 110621361578709332567638062)) (node (node (lf 26940786663461) (lf 116560447045686) (lf 26940786663461) (lf 26940786663461)) (lf 35738221944865) (lf 995415378645057692) (lf 139654554501302))) (node (node (node (lf 29138736029715) (lf 3227925) (lf 29138736029715) (lf 29138736029715)) (lf 62125695688745) (lf 114912455614601) (lf 8781695141208057757862)) (node (node (lf 7969822190145161560200) (lf 3162479) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1515577) (lf 14966972619) (lf 62129722662989)) (node (node (lf 864779649611399312) (lf 15704662122) (lf 864779649611399312) (lf 864779649611399312)) (lf 12953559197) (lf 5973385241) (lf 140203773452495)) (node (node (lf 101716705222821) (lf 131954281152576) (lf 101716705222821) (lf 101716705222821)) (lf 141300197728417) (lf 69825364418639) (lf 139104127525053)))) (node (node (node (node (lf 40134926082057) (lf 140204310257855) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745468587) (lf 14630469718) (lf 11745468587) (lf 11745468587)) (lf 46734412161093) (lf 15772459235)) (node (node (lf 30238650343447) (lf 3162407) (lf 30238650343447) (lf 30238650343447)) (lf 8855301943827497320592) (lf 14698520779) (lf 57731139051561)) (node (node (lf 10805813403) (lf 14227767301) (lf 10805813403) (lf 10805813403)) (lf 3825541145) (lf 1080978823360086160) (lf 132507057823917)) (node (node (lf 98967590600869) (lf 139648178307096) (lf 98967590600869) (lf 98967590600869)) (lf 69823350956063) (lf 999920078253867210) (lf 132507192107185))) (node (node (node (lf 1679517) (lf 3187075) (lf 1679517) (lf 1679517)) (node (lf 11879686309) (lf 138553766936676) (lf 11879686309) (lf 11879686309)) (lf 125908377247941) (lf 130307766132933)) (node (node (lf 18143619768341) (lf 3211583) (lf 18143619768341) (lf 18143619768341)) (lf 103915996881045) (lf 7315628109) (lf 1080992019110461608)) (node (node (lf 6375596055) (lf 14630469639) (lf 6375596055) (lf 6375596055)) (lf 12819341491) (lf 121510330671253) (lf 69826572574823)) (node (node (lf 88859811084653856798556166) (lf 109963242962996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12819292319) (lf 8389369933) (lf 9445818464106941382832))) (node (node (node (lf 270353) (lf 3244301) (lf 270353) (lf 270353)) (lf 11879702695) (lf 44535120453701) (lf 495453140528185382)) (node (node (lf 119309428007063) (lf 3293515) (lf 119309428007063) (lf 119309428007063)) (lf 105015777091735) (lf 7449747535) (lf 1071986469458493610)) (node (node (lf 2214846489) (lf 13422960712) (lf 2214846489) (lf 2214846489)) (lf 35738221977645) (lf 48934106603545) (lf 132507192090831)) (node (node (lf 3837174995301750325284) (lf 126456051843126) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 292768064398032928) (lf 6376087639) (lf 1040491))) (node (node (node (lf 29139004497941) (lf 3211543) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446957) (lf 128107132035269) (lf 1908841)) (node (node (lf 1270064574955225115) (lf 3342703) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 3825655861) (lf 16040845519) (lf 68726792429645)) (node (node (lf 1351717) (lf 16912621692) (lf 1351717) (lf 1351717)) (lf 16980091061) (lf 5973286937) (lf 8855513644349823500462)) (node (node (lf 128105521160357) (lf 13422477384) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595545776) (lf 140202699612319) (lf 1153060608667254972))))) (node (node (node (node (node (lf 286739) (lf 8523604031) (lf 286739) (lf 286739)) (node (lf 6789194545579406164104) (lf 131954818023496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1630405) (lf 139652943691934)) (node (node (lf 83418980732527781374738436) (lf 3195163) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106114751783085) (lf 8560262142083443769540) (lf 7584161895)) (node (node (lf 119857371906203) (lf 3219847) (lf 119857371906203) (lf 119857371906203)) (lf 3825655849) (lf 7583965263) (lf 132507057873125)) (node (node (lf 55528894275619) (lf 100065759117336) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472885) (lf 1794139) (lf 62129856946257))) (node (node (node (lf 92369178460297) (lf 1153061708313116862) (lf 92369178460297) (lf 92369178460297)) (node (lf 1417261) (lf 16912449622) (lf 1417261) (lf 1417261)) (lf 11953940561512800755716) (lf 1876069)) (node (node (lf 47832446984211) (lf 3162411) (lf 47832446984211) (lf 47832446984211)) (lf 33538661720085) (lf 129207314800843) (lf 132506789404901)) (node (node (lf 12684894365) (lf 15704342533) (lf 12684894365) (lf 12684894365)) (lf 106115288719513) (lf 1744981) (lf 9298240007368016167116)) (node (node (lf 25841275035683) (lf 116559507521576) (lf 25841275035683) (lf 25841275035683)) (lf 11732696719070564040734) (lf 1810525) (lf 141303419347177))) (node (node (node (lf 647215) (lf 3260675) (lf 647215) (lf 647215)) (node (lf 15906349229) (lf 139653412798566) (lf 15906349229) (lf 15906349229)) (lf 56630687899719) (lf 1062977070778040484)) (node (node (lf 3246879176145877778452) (lf 3195205) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 846777897163456660) (lf 15906480331) (lf 7449976939)) (node (node (lf 12819112095) (lf 16912449543) (lf 12819112095) (lf 12819112095)) (lf 12684976283) (lf 990909030104334484) (lf 69826438324327)) (node (node (lf 127005875364007) (lf 126455917625396) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833759) (lf 121510733455565) (lf 1859795))) (node (node (node (lf 1450129) (lf 3211535) (lf 1450129) (lf 1450129)) (lf 16040452267) (lf 44535120437257) (lf 135805324288167)) (node (node (lf 119307280490633) (lf 3342673) (lf 119307280490633) (lf 119307280490633)) (lf 135801968320663) (lf 7449862223) (lf 68727060930667)) (node (node (lf 4362346521) (lf 14630469649) (lf 4362346521) (lf 4362346521)) (lf 68723570810925) (lf 48934106505241) (lf 140203907735759)) (node (node (lf 101716168335525) (lf 109964048269376) (lf 101716168335525) (lf 101716168335525)) (lf 106115691389105) (lf 8523604055) (lf 8389501021)))) (node (node (node (node (lf 303109) (lf 141304358953183) (lf 303109) (lf 303109)) (node (lf 8560118009301034123400) (lf 119860995244116) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1663175) (lf 6241787937)) (node (node (lf 117110136348821) (lf 3244321) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607919) (lf 8560262142083443769480) (lf 7047274537)) (node (node (lf 2214830101) (lf 1187845) (lf 2214830101) (lf 2214830101)) (lf 4362543157) (lf 7583965257) (lf 139104127639781)) (node (node (lf 55528894341157) (lf 10201251864) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971869) (lf 122610379350219) (lf 508967238281003088))) (node (node (node (lf 630813) (lf 141304358904001) (lf 630813) (lf 630813)) (node (lf 4094009381) (lf 128657491050586) (lf 4094009381) (lf 4094009381)) (lf 15369576645) (lf 59380608049188)) (node (node (lf 84023517546408279781031942) (lf 3211569) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 32988905898004) (lf 5436448843) (lf 132506789404841)) (node (node (lf 14832607389) (lf 1187847) (lf 14832607389) (lf 14832607389)) (lf 101716973658265) (lf 48384216432660) (lf 9298226494919463764140)) (node (node (lf 56628003282983) (lf 126455112319016) (lf 56628003282983) (lf 56628003282983)) (lf 17114341567) (lf 6241869853) (lf 141303419314385))) (node (node (node (lf 1695889) (lf 3350935) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 138554572243056) (lf 4228259887) (lf 4228259887)) (lf 12027736550504854511622) (lf 1892455)) (node (node (lf 88520954929301) (lf 3162439) (lf 88520954929301) (lf 88520954929301)) (lf 34088619008038) (lf 14832738501) (lf 131407546245291)) (node (node (lf 14966579355) (lf 11275477032) (lf 14966579355) (lf 14966579355)) (lf 12013887643) (lf 51682952798230) (lf 69826438291503)) (node (node (lf 1035927981531660455) (lf 139650057355316) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 35738356260897) (lf 139103053766813) (lf 17114783975))) (node (node (node (lf 1812127763) (lf 3326223) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715651750) (lf 3837319128084159954952) (lf 135805189808295)) (node (node (lf 7969822190145161576596) (lf 3178861) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9076626847213796245654) (lf 14966989007) (lf 59930565189709)) (node (node (lf 106113677893785) (lf 15435874321) (lf 106113677893785) (lf 106113677893785)) (lf 11658900734476825231388) (lf 5973385241) (lf 131407411994799)) (node (node (lf 128104984289447) (lf 125357211287616) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728441) (lf 52232909938767) (lf 141304224653533)))) (node (node (node (node (lf 319495) (lf 141304358756543) (lf 319495) (lf 319495)) (node (lf 58826892337187) (lf 131955623329876) (lf 58826892337187) (lf 58826892337187)) (lf 1859787) (lf 51682952740896)) (node (node (lf 1237015) (lf 3227941) (lf 1237015) (lf 1237015)) (lf 132504104607913) (lf 1486246156383649867) (lf 62129454227497)) (node (node (lf 6241361941) (lf 12214255621) (lf 6241361941) (lf 6241361941)) (lf 35737953443865) (lf 132505178579145) (lf 139104127639725)) (node (node (lf 125905692598437) (lf 128653061865496) (lf 125905692598437) (lf 125905692598437)) (lf 35738356211743) (lf 122610245066907) (lf 508966138500743216))) (node (node (node (lf 1417361) (lf 141304291786944) (lf 1417361) (lf 1417361)) (node (lf 11611234469) (lf 126459138850916) (lf 11611234469) (lf 11611234469)) (lf 117111747322053) (lf 130307766132963)) (node (node (lf 100066162573463) (lf 3195197) (lf 100066162573463) (lf 100066162573463)) (lf 103916265447589) (lf 7315529805) (lf 128108474212521)) (node (node (lf 4228128799) (lf 13422362631) (lf 4228128799) (lf 4228128799)) (lf 833265998702641304) (lf 121510330785941) (lf 69826572574827)) (node (node (lf 56628540137507) (lf 139649252048936) (lf 56628540137507) (lf 56628540137507)) (lf 140200686117039) (lf 6241820749) (lf 9445818464107210014896))) (node (node (node (lf 113261375897744) (lf 3326217) (lf 113261375897744) (lf 113261375897744)) (lf 7449468967) (lf 15503843527) (lf 60480119693350)) (node (node (lf 88520954929289) (lf 3342663) (lf 88520954929289) (lf 88520954929289)) (lf 34088551759894) (lf 1695823) (lf 129207851638955)) (node (node (lf 8191210140627843104918) (lf 12885426193) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103366039781530) (lf 5973401685) (lf 110621361574202983892762670)) (node (node (lf 22542605918217) (lf 12214517814) (lf 22542605918217) (lf 22542605918217)) (lf 292768064666533936) (lf 1135028616763637916) (lf 1040509))) (node (node (node (lf 46730922074131) (lf 3277077) (lf 46730922074131) (lf 46730922074131)) (lf 62126769446959) (lf 128107668906183) (lf 9076843046387410583718)) (node (node (lf 1269787) (lf 3211631) (lf 1269787) (lf 1269787)) (lf 35737953558581) (lf 16040714443) (lf 62129722662957)) (node (node (lf 2617548835) (lf 16107044881) (lf 2617548835) (lf 2617548835)) (lf 16980123837) (lf 729161) (lf 140203773452463)) (node (node (lf 97318121808009) (lf 138551351017536) (lf 97318121808009) (lf 97318121808009)) (lf 141300197695665) (lf 69825364418591) (lf 140754468831452)))) (node (node (node (node (lf 79790579942186610048679940) (lf 140203773386943) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129204361732267) (lf 15301640278) (lf 129204361732267) (lf 129204361732267)) (lf 55530505183301) (lf 1876195)) (node (node (lf 47830836387863) (lf 3211559) (lf 47830836387863) (lf 47830836387863)) (lf 12282405043) (lf 15772262603) (lf 7584161865)) (node (node (lf 10537361557) (lf 704517) (lf 10537361557) (lf 10537361557)) (lf 106115288719541) (lf 1080978823225868432) (lf 139104396091597)) (node (node (lf 125355869667493) (lf 98967321215016) (lf 125355869667493) (lf 125355869667493)) (lf 69823216672815) (lf 999920078253867162) (lf 141303419363561))) (node (node (node (lf 1679533) (lf 3195139) (lf 1679533) (lf 1679533)) (node (lf 12685025453) (lf 139653278580836) (lf 12685025453) (lf 12685025453)) (lf 1026937276964864197) (lf 130307766132901)) (node (node (lf 13745439023113) (lf 3277119) (lf 13745439023113) (lf 13745439023113)) (lf 846777897163571364) (lf 3984911095072614334532) (lf 1049465172316979368)) (node (node (lf 6375858207) (lf 15301640199) (lf 6375858207) (lf 6375858207)) (lf 12819341483) (lf 990910679573217476) (lf 62129856897103)) (node (node (lf 88859811120685952352403462) (lf 116560312827956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 17114325175) (lf 8389369885) (lf 9445818463007429755056))) (node (node (node (lf 401425) (lf 3260685) (lf 401425) (lf 401425)) (lf 12819243183) (lf 48933166964805) (lf 135805726957799)) (node (node (lf 88520954912905) (lf 3342667) (lf 88520954912905) (lf 88520954912905)) (lf 135802505339063) (lf 5302214727) (lf 1062978719843958954)) (node (node (lf 4362346527) (lf 14227767313) (lf 4362346527) (lf 4362346527)) (lf 35738221977629) (lf 5973401673) (lf 132507192090799)) (node (node (lf 3837174991453258285064) (lf 128655075131446) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 292766964886405152) (lf 6376087631) (lf 1040475))) (node (node (node (lf 46731190542357) (lf 3227927) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446953) (lf 128107668906181) (lf 62129454243941)) (node (node (lf 10671595675) (lf 3252619) (lf 10671595675) (lf 10671595675)) (lf 35737953558569) (lf 8781650092566125297862) (lf 68726792429613)) (node (node (lf 29139809902627) (lf 17046683665) (lf 29139809902627) (lf 29139809902627)) (lf 16980091053) (lf 119311307448473) (lf 9372026984762365821102)) (node (node (lf 128104447385737) (lf 119860189937736) (lf 128104447385737) (lf 128104447385737)) (lf 9445602264933595545760) (lf 139652943790286) (lf 139104060407996))))) (node (node (node (node (node (lf 1161947396767268868) (lf 69826438225983) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 8560118009301034123428) (lf 138551887888456) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1663173) (lf 6376104017)) (node (node (lf 99516339658901) (lf 3277083) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849709) (lf 7969930299079227113608) (lf 62129454243913)) (node (node (lf 1286173) (lf 3277179) (lf 1286173) (lf 1286173)) (lf 3825655833) (lf 5436448841) (lf 139104396091627)) (node (node (lf 29140078370853) (lf 105563317338136) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472877) (lf 6376104027) (lf 62129856946225))) (node (node (node (lf 109961364504713) (lf 1148553160883421374) (lf 109961364504713) (lf 109961364504713)) (node (lf 3288703013) (lf 17046683734) (lf 3288703013) (lf 3288703013)) (lf 11953940565911115702276) (lf 57731139018789)) (node (node (lf 47832447049751) (lf 3195179) (lf 47832447049751) (lf 47832447049751)) (lf 32989107363876) (lf 15772377291) (lf 128108608659657)) (node (node (lf 14832378013) (lf 16107044869) (lf 14832378013) (lf 14832378013)) (lf 101717107875993) (lf 51132995510293) (lf 9298240007368016167084)) (node (node (lf 30239321546787) (lf 11274993704) (lf 30239321546787) (lf 30239321546787)) (lf 12953575607) (lf 6241869909) (lf 132507057856689))) (node (node (node (lf 9961593105864873607174) (lf 3285391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8707709976289488486564) (lf 131957099724906) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687948871) (lf 1044961022799544484)) (node (node (lf 3246879172297385738248) (lf 3227973) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 1499191) (lf 14027432133) (lf 7449960491)) (node (node (lf 14966595743) (lf 17046683655) (lf 14966595743) (lf 14966595743)) (lf 12819259563) (lf 990910679573102740) (lf 61030076833871)) (node (node (lf 100067236446375) (lf 128654940913716) (lf 100067236446375) (lf 100067236446375)) (lf 9371810785588483047582) (lf 139103053766869) (lf 1859763))) (node (node (node (lf 1712273) (lf 3244303) (lf 1712273) (lf 1712273)) (lf 12819226791) (lf 3837319128084159971396) (lf 128108608413863)) (node (node (lf 119309428007061) (lf 3277149) (lf 119309428007061) (lf 119309428007061)) (lf 7010591510958326464662) (lf 4058707078566841499718) (lf 62129722712141)) (node (node (lf 87045020344130017658339344) (lf 14630920282) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570810909) (lf 5973401625) (lf 140203907735727)) (node (node (lf 92919941079177) (lf 116561118134336) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744825) (lf 6376054815) (lf 8389500989)))) (node (node (node (node (lf 565253) (lf 141304358953151) (lf 565253) (lf 565253)) (node (lf 8560118009301034107016) (lf 125358553464916) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1728711) (lf 51683221241936)) (node (node (lf 98966516727957) (lf 3277089) (lf 98966516727957) (lf 98966516727957)) (lf 106114751766697) (lf 8560262142083443753096) (lf 57731273269289)) (node (node (lf 4093911069) (lf 10200743941) (lf 4093911069) (lf 4093911069)) (lf 31339638497305) (lf 101553901283135817486237712) (lf 130307900350669)) (node (node (lf 88253503491431971867082756) (lf 119856968712216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298023808193998979228) (lf 122610379350171) (lf 508967238281003056))) (node (node (node (lf 630829) (lf 141304224686273) (lf 630829) (lf 630829)) (node (lf 7315234853) (lf 131956025983066) (lf 7315234853) (lf 7315234853)) (lf 14295867589) (lf 57181383196708)) (node (node (lf 100615985504407) (lf 3244337) (lf 100615985504407) (lf 100615985504407)) (lf 270246767524872212) (lf 5167996997) (lf 128108608430249)) (node (node (lf 8117414157133615939732) (lf 11274616839) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288604825) (lf 414379549934518292) (lf 9298240007367613317292)) (node (node (lf 56628540153895) (lf 128654135607336) (lf 56628540153895) (lf 56628540153895)) (lf 106115691372719) (lf 51133398294605) (lf 141303419314353))) (node (node (node (lf 1433759) (lf 3178761) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 139654083887216) (lf 7449485359) (lf 7449485359)) (lf 13893181639) (lf 57731273252903)) (node (node (lf 84122774184073) (lf 3211591) (lf 84122774184073) (lf 84122774184073)) (lf 34088619008022) (lf 15906480325) (lf 130307900334251)) (node (node (lf 12819095703) (lf 12080021521) (lf 12819095703) (lf 12819095703)) (lf 104466222563498) (lf 48384350666774) (lf 110621361578709332567834670)) (node (node (lf 126456052433063) (lf 105565330604086) (lf 126456052433063) (lf 126456052433063)) (lf 35738356162593) (lf 139103053717709) (lf 17114783927))) (node (node (node (lf 14295127719955) (lf 3178773) (lf 14295127719955) (lf 14295127719955)) (lf 1450033) (lf 114912455614661) (lf 9076870068535266394310)) (node (node (lf 7969822186296669536392) (lf 3309933) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9076653869361651826838) (lf 16040730831) (lf 59930565189677)) (node (node (lf 725166411895472272) (lf 15436226662) (lf 725166411895472272) (lf 725166411895472272)) (lf 12953559221) (lf 5973385289) (lf 140203773485263)) (node (node (lf 128105521160359) (lf 126456722931776) (lf 128105521160359) (lf 128105521160359)) (lf 106115557105825) (lf 69825364451415) (lf 141304224653501)))) (node (node (node (node (lf 581639) (lf 140204310388959) (lf 581639) (lf 581639)) (node (lf 1342097980676988962) (lf 138552693194836) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1017928978064261316) (lf 50583441113120)) (node (node (lf 30238247673875) (lf 3309861) (lf 30238247673875) (lf 30238247673875)) (lf 7084346957107568115856) (lf 13893214411) (lf 7047258185)) (node (node (lf 6241624093) (lf 12885426181) (lf 6241624093) (lf 6241624093)) (lf 4362543145) (lf 941365585509941392) (lf 139104396091621)) (node (node (lf 125906229469349) (lf 131951596797976) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956087) (lf 122610245001371) (lf 132507192107241))) (node (node (node (lf 1679505) (lf 141304157569216) (lf 1679505) (lf 1679505)) (node (lf 12684992683) (lf 128658162139236) (lf 12684992683) (lf 12684992683)) (lf 125907840344261) (lf 128108474425541)) (node (node (lf 12215107735) (lf 3277117) (lf 12215107735) (lf 12215107735)) (lf 103916265447573) (lf 6241755205) (lf 132506789159081)) (node (node (lf 6375612447) (lf 14227767303) (lf 6375612447) (lf 6375612447)) (lf 864792845495894168) (lf 121510599237829) (lf 62129856929871)) (node (node (lf 56628540203047) (lf 100067638165556) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117023) (lf 8389369941) (lf 8892402629997261095088))) (node (node (node (lf 1187857) (lf 3178765) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 126457663258823) (lf 495453140528185382)) (node (node (lf 119307817394327) (lf 3162443) (lf 119307817394327) (lf 119307817394327)) (lf 101717107957927) (lf 5436465223) (lf 1071986469458690250)) (node (node (lf 1318945) (lf 12886089792) (lf 1318945) (lf 1318945)) (lf 104465551409306) (lf 48934106603593) (lf 132507192090855)) (node (node (lf 26940786663433) (lf 119858981978166) (lf 26940786663433) (lf 26940786663433)) (lf 292768064666533920) (lf 1135028616360984732) (lf 1024107))) (node (node (node (lf 46731190509587) (lf 3326229) (lf 46731190509587) (lf 46731190509587)) (lf 35737416605737) (lf 119310502125705) (lf 9076870068535266164902)) (node (node (lf 17044376608787) (lf 3285391) (lf 17044376608787) (lf 17044376608787)) (lf 31339772813353) (lf 14966972615) (lf 68727060930637)) (node (node (lf 2886000675) (lf 16107315312) (lf 2886000675) (lf 2886000675)) (lf 12685058221) (lf 5973286937) (lf 9372026984762366017742)) (node (node (lf 128104984289445) (lf 139650862661696) (lf 128104984289445) (lf 128104984289445)) (lf 141300197630113) (lf 105785658223678075989245982) (lf 140754468831420)))) (node (node (node (node (lf 79791760533807327459983364) (lf 1153061708850118878) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15772000427) (lf 15435874390) (lf 15772000427) (lf 15772000427)) (lf 55531042054213) (lf 15772475619)) (node (node (lf 47832447000599) (lf 3227943) (lf 47832447000599) (lf 47832447000599)) (lf 1482931) (lf 129207314784459) (lf 7584161833)) (node (node (lf 12684861595) (lf 14630469637) (lf 12684861595) (lf 12684861595)) (lf 101717107974313) (lf 14698586323) (lf 139104396091565)) (node (node (lf 125356406538405) (lf 100066832859176) (lf 125356406538405) (lf 125356406538405)) (lf 69823216672799) (lf 999920078253801626) (lf 132507192074449))) (node (node (node (lf 112161730035856) (lf 3219847) (lf 112161730035856) (lf 112161730035856)) (node (lf 15906250925) (lf 128658296356966) (lf 15906250925) (lf 15906250925)) (lf 1630279) (lf 128108474179749)) (node (node (lf 31337759301653) (lf 3309887) (lf 31337759301653) (lf 31337759301653)) (lf 846777897163571348) (lf 14027432139) (lf 1080992019110232232)) (node (node (lf 3468267126628559306774) (lf 15435874311) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 12819341467) (lf 8117540287063797563540) (lf 62129856897071)) (node (node (lf 100617059377319) (lf 12080300084) (lf 100617059377319) (lf 100617059377319)) (lf 17114325167) (lf 68725718556749) (lf 2023651))) (node (node (node (lf 663569) (lf 3293453) (lf 663569) (lf 663569)) (lf 16040468655) (lf 40136939708425) (lf 131407277777095)) (node (node (lf 101715631349909) (lf 3178833) (lf 101715631349909) (lf 101715631349909)) (lf 105015642841255) (lf 6375989323) (lf 1071985919098699946)) (node (node (lf 35736342732825) (lf 14228267092) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311925) (lf 729175) (lf 140203907735783)) (node (node (lf 3837174995301750325256) (lf 131953610063926) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691421881) (lf 8523604059) (lf 876635))) (node (node (node (lf 46732801155093) (lf 3277079) (lf 46732801155093) (lf 46732801155093)) (lf 91880723694654925561987088) (lf 128106595131529) (lf 7047274597)) (node (node (lf 120407194837147) (lf 3162491) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558553) (lf 1712209) (lf 110016382146554406048989228)) (node (node (lf 55528088969251) (lf 17046839422) (lf 55528088969251) (lf 55528088969251)) (lf 16980091037) (lf 14564360392) (lf 9372026984762097385646)) (node (node (lf 128105521225897) (lf 125357748158536) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933595480224) (lf 122610177917086) (lf 2089087))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x254c496890d00ae0b3c572896298731f3c61bc3bd104130d63298c33888a258a618c92d121a015c04b809b14fd195e033806500c21adc3dd820909121cc40d1843f0cad30be0d18654985b019c030862d0c5e2c0c371841912b625dc35b8488985705ec370862c98532b944a94c278fb625ca585c06700ca20a45854c258dc6303a611c5e50a9530862d38528983f1abc3374c1d981a18aa60dc857006130663ed897e982f25cc60ac7d712f5304e1d683fe982308340e18952981f1a5c5fd4c0d8832122254ec83b1539302e4b78c09888a152a603cbff12a5301603f852a98071a444bb4c018fae25ca5ffc3b308012ff603f82a897f7107c31548d79202235a5fcc51f0b392d164178bf7165a1c745a24bf78ff21fdc2e88b7897eb0c8c5f9c1c304192cb61c48b2c97e3132c263864297df0c8c174469b8d362fbc4d1869513fd2fbe350869313552fb63af896e97cf00d401b80670e5a1ef234dc69b14712f8e5f187210e462f9a5f5c6190c8d2fa65f1871f0e3a2f9e557803f17cb0e243fc4be38fea1fdc1c38aae8d37281434d89b097c32f84500869b13592f86340868313452abe2e68aae97bf13d427487ba97bb1d9428987ba97b70ecc4114bd9870a0afa5ebc4530cdd2f56355867097a710cc3234b65824e13445b24bd1852a0fea5e7c42d0c8d2cae48a82fb16552f365e4891a97972d0c2af891c979315645a14bc78bb618425e2c1a305992f0e120803e97831a643174bbf8c322ef6228866e977714842a14bb98ff21fdc2e68a8a976f187c3374bb584c2073a5d9c6e10f212eb613e81e096bb055c0784b2f812a243405c891d013e245459782f306260c644898917053a2ddc4958b5d0faa1f743ed8929123e24941bd8101057e2a2c5d08090965f247404f89150af20254597892b0f9e002c0048bad173a245a597c00d00161f543ee87db1252247c4928b2f001e00341bd8b431236171c3fe86e10e1a18c449043a1808e0e845d8c86911ee22f25d7c1970d6619125d6c3b3167a2cea45ac90511692eae3fc8ba986b20aba5d3c68515192e9630d87ca97470a7c55a4ba18b8e1ff25cfc1970d66186c3828644966b0ca459a4b9d82ca032a5cdc28907f12e36007800b17192e6614f836f05792e5e194829507f121b630c8670909b011c426886c972b0f6c5c9c7890c292e462868614971f1f1c36c4b8d8b6e14ba5c5c50d08d92e262ec8614970f0dec3fe4b8586ea1fe25c1c719007d2e0638287b696ff0c1c0654b7d8bd220225bdc4390c852de638e8b6496ef1f3c1d98b3c96eb1cec3294b73888a19625b8c3a7169d2dbe0e1867096db0a841de835096d71dcc40f4b6984ce01525b3c43f0ca52d9638f803e96c710d429e48839202220a5b0c29f06a12d7e0a983c6910b24144424b5d874e24345aa89290fb21f5448f892b05420d5c3e78b5710460bc41308abe96ab0a845aa4b5b8c3a14842198497082d2d6625385a096af0a843e782eb07da0d425aac37506a12d4e1c287f896a30dec1a84b4f85420baa5a6c2bb0c912d2e342865496931c8c01f4b478ebe20825a2c5cf0fe92d0e007800b0a592d061d68a86967f0a743e54b3d853a0c741754b3b9656244a59cc19705792cde33f8b24966b0a542014b33894e168a598c00d00160aba597c2ab12252cb61c3803e9657003400582aa96530a7418f82ec964f2484592c00f001a18ba591c4430ca52c8647e889e963f20ac3fa4b1d8872123a58dc70d0fed2c66223854b09ca194a58bc43f0a952c564338b1391fa2342588c5ed161f111c2a54b0d863a2c22585c75f0f752c261c28402960f20ac1c287f6960b133401f4b03883e18ba580c6f70df200c2579c4c315e52bfe3238645099e1c6c01f4af989f22be257ec77509f2015257dc7570dbd2be6135805495ef131411c803e95eb148c2cd4af3898a1fd2578c5230b392bbe24d859a95db086c1a94aeb8a522ba621f8419082d2b9e3b28829103d2b9605380a514fd2b8e3718ae18e661e3256fc5230b452b76038852a95b705ec1534ad9854e2b5e0bd864895ab01c41554ad386a2054c2ce4ad187560d42567c6930c552b3604f82ce959706bc1664ac989a21b5a563c7f710161f2a562c6cf0f952b0e36688110fed2b061a887c310412afe2fd85f900a92af63e6861f0f952aee41087bf0dad2ae631186d6956f20f40034ab58c461f2a559c0790a552a56003818d15292ac629185a0955f172c01f4aad86fe2a2a555c6d90dbe0914262803e955315f42a14aa78ee21dbc02a4aa590ca2a8e0188aa1907e216254fc7330ca92a7641c80069537188c25386dc953301e40408a97800e2a5601888391527240442b4a918d2218b2547c8631202237a546c4450ca52a2e38a8713007d2a2625285f90b352a1e14f836f06a12a163e387c314e92a0e2278a818942105a53fc1b5036e29f60038047107a24144324a7b90ca011a53cc40b080e1b5a53bc32701e129d60e1867494e710cc2a14a718116150a537c08b058129b60cb864694d7271434289c894c7296c52e8a63032e29a64e78a67862e267a532ca110d0a2852531ca5d060a0c040cb89a094c3154c529853d0872297e2af857513f5297617982bd14b729644e7830d136d296617d83011371295e52b8a350d0a28e252bc67f0d22290252ac55f1439294e2b5855f1415) (ReplayFast.packedGroup 6 0xbcc1838c06996715640318061196532d62ac806300c232d4660c1650c2132fe13e81de997b10fc2434cbb812a257c4b18cb98bb232aa65bc0370066162c2e94cb5929232ce56e80ea9963156c6024caf809200cc0824cad812a32ae2ac854c995302542a64ca780c6018402480eb01e60b6c05b4ca58066024a651c09f0a99328636d84150db1327e03380650eb21c1c3dc4c9d84fa1e3a64dc41f0a5132663988652992f10fc2444c958b8e166a648c6e30c59323e34b8b0298f325cc09f8c79129232442bf8973027e31e44a48c9112be01c43eb897b0aa6019c0308c8f0cf619fc4b784510912324e20c852c991f257c295862d0b4a323a648c7d712f615f429c895b0d2e18b4647c6e10dc625dc63e8c18991b0abc645c3590ff931e663c8c169903056c30a4c7f951a25ba608c06500c20bcc1838c1098f3320409f8c8318f220a4548897698f302e463c803318fe1fe2644c5a70a55321e2d2852a990b05945c84c83984e25fa640cc79017225cc01986e10dd625ec3fe8c7f8a72024263dc8290fed31e605c897318f61bac63c897a98fb20a43fa4c7b86b201c409f8c7b12a20c4c1574c7b85760adc316806500c219ec34c820f129931e6019837b011d31de3a2865298eb16dc2954b8b883e2e2a639c50d0f1931c6286879498df019403081c3040931b61c8837507fd319618e8402982b1cc432a413f92e604fc4a68c651829318e32a896e982b04fc4a68c63031625440bd8c151292319e0458c58982b04fc4a6818b12a205ec62c855312c604fc4a68c6705e6062c4a8807118da027c4a9831d12ae30545ce4c49883a18aa60ac13f129a062c4a88c6712c625cc631855305e601c4636809f12a60c744ab8539031218940ec80c118920f6c60a8391121a015c3f18c6f0c22185408b84b3108f00c442e8847116e0db2637c037006a17642f2897f0f9e208c3fe88290e5131b61798553018e03140ea816512ae0c74168895298cf318c4b1813f129a062c4a8817b0aa631a44a4831b18ce0af4162829d00e2254c04f82d118d707540634c6980c60184024808b058203a414e80b698c704fc4a6818b12a2318c4b94c6792e604fc4a68c65831625443eb837b12f5318e4af829f02f6154c2c08c630a5601c41608c611829318e14f85b712f631841bd82bc98c3039c62fc37b058531762dc852a98b716943fe4c59853e0b0a62bc6e10ff931560d7865898a701c42964c518dda10843154c4d92b6107c2964c49863605941ee81d90195311e04882c4988324b4486805700ea01f454b483b82ca255a16fc7db077a25fa09fc2df12de04fc4b986251076310c620897698871b8c421c6910c5520ee33d86ad0c561b8c4bb413f85be25bc0bd89730c4a154c496890d00ca018402b8037006a310c4bb8729027e254c0e18209040a1abc1798323063e0c9c4ad895712a2252420e8185031a258c421889f0062215c41d8839000e01cc2a7845f018d227e0af807b0189210e496890d00ae026400388391076215c018807b107f0d74154483d811e151216ac007113a241441e413f8c4e18a44b781d102f624b4486806500c2015c4b182d5034605d410482050d5e256c2c1841d0a1a0cbc3ca878d12ae089c12787370376226c44e889f107620fc4218857107a219c0188007008e03de0b180a501ee179c1ca813e85ab258c0bd806500c6018416a8095013e252462382f305f6083c07489510d5e022c2bf4c4792c605ec31485530c4e0b5404f8949014a029c04a892d121a015c1668391188e0cb4197895112ae06140c68397072625fc3e68c49189a0f3c627878d0a0a29f255bc83f156d313e39887891712209a626c78f0f2a0f7439b84b11897058c552caa5008d31261c8835907960d7c1e6878f12f61cc43fe88270b4a17643084c47872201940318061041e03a4357807112b615fc286808b0f2a2544154835907960fe44ab42d592c6154c2a685d90bca25fc16a82f305a10b563e6806500c208141078661104e0e4416a4c45860e0b42549c0311526226a621c2df12de1ab44b9862518833064396c06700ca00dc01a875f16161cb43db4c31845a089c1ee4849813e0b4216fc97305be25dc37187330cfa07440bd8553125a2434032806100ae18ac32a86530f1a1e3c0d181750962116c26b8227040a31041798951031e0cb418f88911126225c4a48953107620fc4248c311072214446480070042108c03a80c698830744496890d00ca018402b86550ca61e343c781a30962116c26b820505e6310441f883d10b223140038031084601dc15481170a553106125892d00ae219444e88ad119e011c0dc827f089230d61ca80a7059d0b7e4b982df0fb630d261fc15d072a0f6a61ac97f1052305216fc9730cfe0b7c37086eb0c5225ec61a87f4987b0194031830d05f6301c4ab4c35986a171c3ef8966986b16942a98a6f8a52257a32bc07f0a590b7e0bd862500ca018431584190cae256c20f895f186a0bcc10281a30caa0bcc4b9806700ca018c01b80350e621d143dc897f0e5a0b7c4a9830105f6255c584895085bf0bcc3e7882107660b7c4ab830d0632254453789489877059430a4c3592e605ec20c865712b630d461d8c330cb130ee3a2897f0e8e1cc42a98c3912a630ec328874512fe1d1c398892d121a015c41285d912c62b942a84c3b8722)) (q (ReplayFast.packedGroup 6 0x34bc4b345d58aa6259c5628033006e16942e985d51a9615f44b1895b0bb61f744bf8d030a9625dc2228829181625bc6a7c7cd103d302e3af8c0a9a9b1c5c63d4cb580ce019433d8cb49a971f744bf89490aa62b142d289631a8b176c651861112a605943e78d449a9304fc3164d47812a0b3c4a94d459a82255a608c31b182225326a1c67b0d161a744b78b0b12ed35064158bda9a7f176c2a64d3d8a1a185a692c5db19e9348e4bd8d2312f634844078ac5006e00cc2eb851f1a7a1f2c1a48d249a7b25ec69bc6231801349e243895a9a433484562806500c2012c01b80331a4e20a44bd85d50bae147c6008759104e1efc3e187cf0f9a0d444a9896f0b26073c36b86e10f4a1c144b5867f0c5a18ac0bd84190412105c4a6843f18a9349e690804b006a349c3e1834f1a6e088a69dc13f192134de69387cf1a421f0c1a887bf10161f344b78caf0b26258c3e086d70fda00d401b872f12ee1a144a9892d121a015c01985d70abe10cc58c8417087e1964572854e9a5f1f644bd4d279a422b144138d2f06a232bc2c88d269a5f0a7c15089530f921f1c56288270e623484026804b009200dc01a80331a5e1fb469b85d3020a0d4c11186d30ed2073c69d8433082e1924321819b0d6a115a69dc97712de1a140328061006a068432a8653035e10fc4a68417041234e621586b89a6f1f243e38977158a013402580350b8e257c69889730ef6088c1a985931a6e25ac6218419083e105c228895a9a6f15ac2d28d291a6b10642944d33812a0b3a698c7c9094e2a6c1a685a29a5f1f243e3873112ee2b1401b80350066175c2ea8c170ed2129c4b785a30d0a0d3454d872f086634b65b384169a53190c32f84169a432b1401b80330fe225ec69087c906861754692c5a3094e3002690c7f1158a00dc01a80331a4a0e3c41685d70baa147c69487f112f60d642d287bf10163482695c6f10c5534a64138d278f96013402586210c461dea692c033006e1fc42ea836f12f60d6441b8ac50b4a345c41387bf1a431fac3eb86e112e6345625386d69a1f05ec3164aeb8dc21912562cd0f009234544ab8d21158a2bac4a980b116ed2bae57589631a2a255c6908d25158a252468fc5d91945343668f894c958b348468a8957158a25dc57585d90b4a018c030808b065603cc2be8d0c9a4b018c03085530ace2524045832b01e534864b1855f1a41348e3ec89669a4334544ab8d0f0b4a348c4b18ac512ee176402680490bfe340c308858f12b634844a9896315d61764033806300c215342a58ca3012a10fc4a4857d1a17342c0754d2192a23484192894916da0d642a680bb055134861d9806500c634842004d2392a234544ab89631a1e1764026804905e60bec61e8953102a17fc2af858f1a4332a45ab4d1f97ea25ba68dc8170dad34562d28d1512f62b144bb8aeb0bb2018c03080350fae1f644b989670a3e340c67a895b129215f468d87eb06b20d7c4a8808b053e03cc2a182c3065a10e40ce4d1b8afa019c03080350dc21bc44b5861b0872150c324848f01161ad40cd4ac59a2a343c57585a5009a012c0248035158a203440a8811105a17fc28f858d0b1e346c14f83570f96188c1114d1b92f6255c01a803312a20e3c1af87eb0fae1b844b986d70f8e0d42562c5a515d6343c68a8d1f12ae25ec03380651a421ee468d835906be1f5c3ec895112e6259c14f851f0b1e0d441aa881b1589348668b897a9a3f0eb44bd806500c60ffc1ac8d1a9a3b06bc1684d1b80ce01943f587d70dc234664b987590f71345e3ac8c009a2b2bac02680490b8e17fa687cd0f1a2725ec688c7d512fd343e575804d0092171c3014d0d9a06256a685c53b090d2ffe032806310562ffa684c7330ca5341e21584869a0b0e441664d038a1a15d43074d018dc21fda67eccfd07b5326621f8c9899e301c46784cff99f61e3a67ec39119f71cc44104cf98c3a1f2a67bc223069d33d62bc8cc099e70cc4045833699e310642a14cef831618b2676cc9f0fbe25ca675c419090d33a60c5862e99cf065c1074ce580ce01943dd87ed0f6d338e3118ce185421f2a66fc6e10c552c5658a804699bb01fc1554cdb835e195266cc56919af14343074cd583160a9a669c70d0dad33463838780999f15cc6024ccd8c3e1b5a664c7dd12fd32de032806305e60c045848956961b01940318b0c95d701340248aeb0c0930b63ea897a95d700dc01985d7196e257c4b1804d009217fc2c68c2d0f7e2baa616c049009a17fc2c6895f12c632dc61687c715d715542ec85a515d6152a662c1b50ca932ce01a819a985b32dc3e58049009a17fc2c78cb30bb216946168cc70c3a17644af89630aaa25bc604895b198a19ec4158cb300ca018c2c08cc9193e1aec1978ccb875a1002664c96b12de20ac031806112e631e409f8cc901d20cbc192894d12a606bc32a86c50c59332603280630092036c5ff80b6998f18843e54c2d985a1f2a662c06700c23186208840b091130b64af89630afe16042aa806700c6018402580350a9a152c2958529012a10fc0388419091203a4311867b12e6088c30e896b027e30b40ce8c6106620ef41ab4cc3853a18643e54cbb81e2252265ac7bb0f7a1d7c38b896f0cfe25aa659c95f12c6156465d85d90b4a01340248605196a255c6598949194614ac4a9807f16ee2542603c06500c6) (ReplayFast.packedGroup 6 0x129c2cf4dc18de21e343c7862d0a0a089c6dfc27f008e218c45548cd920223326dec73b0ca936ee0e182e89b731a5464e4db7807600e43944db58b36091408f8af3007d0bbe30c84530ce90b9e17787c305cd2dbe3e88b6e9b6711142a84db1813e15426d7c09f0aca153a6d6c165018936ae150834f06aa0eec0824da987762be26d3c265044536962e885cf007d368e2d385df19e907e60fd81f9091d36862f186151b3f135c2a543e387da0f8c1744d9d8a1a1ccc34386e50f19366e2aa85289b3319fc32c4d97876202bc1754d938996145a6c3c3bd1b09351e3b38d15877e2082672c5691935218e480886298db04a45bc4c298ebe25da468c96f07b225fc05f8ac511a21f344bd87d712e61da4479c827103e0eb441b48d192de0f644bf87cd017e2b143af887f9a46207a1ecc0bf18590b7e48088f2817f25ac56282df12de02fc33d869112ee353c672897f0eae309a05fcac50baa25bc4b185c712be294c03380610b4a14a41ec8419083e25242c0895b090e123c21f865f0cc61abc355852b0a9e152c4a689770176027c05f85e512a625fc6a0882712ae0e4466843d992de258c2ea85c712be294c033806300c2169429484190842107c4ad852b00e221fc2f2897f07b2121c075843f1b3121fe038895b017225bc496806700c6018402b890d0a9615343078611087e025403484d70266043424480e908961abc17988cf11a2253448288fd10b221c444680310106059c42bc18710730d6c15343d98baa2b143e68d4f12ee34ec30f8769103e1fb468a42df92c617542e3895f14a625ac4968057121a169433f8d930b0202e416f852b0ca62c6432c854f0a96095457280690bce0b8602380a910d223dc43f42df92c610fc2ea85c70b4a2b145298d930afe16044b5867f12be019c032806118da255c294841908421224295883912fe0b844148c9f0d6e25cc09f894d0c5a1b843dc87310caa06bc4a987cf05be208a170c5a512c617542e38a5312be2b146c985810afe10fc636895712d619fc294842100c2019c20c84890a5620e44bf8071088e1934496806500ae24344bb86bb1a7630a42a685e705c219540d18d471b0e08140bd862d0dea00c442b890110c6011c13a87930c160f626c3c92d00ae2434193832d12a6254403c8a7e87b3068c33f892d00ca018402b890d040a05ec31686f50f1600c442b890110c6011c12981b707b60f644a9830d06b2361c4a84d47925a015c486808100ee254453f8953053a1f3c432c6231a650b86038867f125a0194031806100ae2434398873f008e219448288591a8e185c3c287890c5a05ec6cb8031022602041ee895105e60c04074820512a60b841604d9782f601940318061186208b4179830107b203a4102895307220b944134d4780ae2434305816300621bd413d8794985301c42ea8963088e171c5298ac5125a018c0308057121a169404a854900d203a430882f3064e05744a98a7f0caa0b3439883911a42209241cc07112d6111c05c867f0c9a24b4031806100ae24342f2854d0c1e184404a806902ba058c074883912ee1aec39d83271852195241cc459125a015c48687830d6e143c4a688df11c22404482883910c621644388007008e00c404181a9030a084e109817898db17542e389630b4a294c6c9857f0b0219344af806700c601846a3897f0bca14a42a68419012a1224295807101d20c94197895318da1aea6a3c96b0cfe1934033806500c601844158d530a56365c29480710832122435d832f080203a45ff83911a8d365e4158c9f027e18b43708c7b06b20e1415389509aa720ac1798d5317fe254a6c9c96b12be364c6cb897e9b3302542a74d978cfe24b402b890d0a5210646938b190cb2153c0d1809515ca254c6cac2a10f9e0ef41784d938bca14a46c8c4191a4e152a6c7c0b701e136360d186589b1709f43ca4d2780ce018421f84451a4d362633e862a9b0f0a7415f4d8585420bc25c0c06700ca1d5c5c04d778ed2207a699c5230f95334613e83da996f0e446994c6d92fe17542e3895f0ad625bc4968057121a16944178c6d19a235dc65b867b101217ac2f486550a5601a453f4b0980ca018c179830105f6255c4a8882f161132de16782fb196d360e17d82ce9b03188c68a4c0d981a14a236ac6d506ad35fe5628d21104535f603f852e9af7107c2334d458de22fea685c7310f19332619783f898171ccc4b945d5806600dc2e985d512ce2b14033806300c216946058cc912ee1f744bf89630bb6157c6818d4512b625242a5854d087e02546854d7983160aaa6a7c8290ebe353a676c06700c210ac2474cc99816259c66487dd19da25fa664cc0b1992259a6bbc06700ca1cc43a287b90e0e25ca668c06700ca012c0268ce519a21ef2636c06500c631b266bc55d19ad35d607589489ae7019c03286e10dd61edc3ab89729ae3006c0ee4ce78652339a6b7c01b08d135b633d869d163a256a664c829199135ae2ed855f0a9535a60cb8950963b019c0308b1c9acf2c5c2434d658aba358e2228d618a1a119a6afc56f0a5135762ed8d029ab72b542a14d598c32065c35486469a7734ec4b94d578d52190a6aac2cf15ca0b326a9c2f3187a32de65b895090cf219c0234c7f8e621d7c63f4d51888a153a6a5c68b151934be3528642961b0c64183831312ae254c58689509817))) (q (q (ReplayFast.packedGroup 6 0x390c5088e4588a219d2721ce410f26194c27f843f0919390670b8651027a154271ec9bd0d6a257c01180e900e20aac0bd820b039e10b42288093091219bc01d84ef0a3138ee3e3861b19ed38de5058c4f1c7a294c14a8a15051e0a24137895f1c6e286441887db142638ec0d18dbd1422187c228866f0ed61f7402a8a0d155e148c71fc10316b138ee71b8a190bca1f6c5098e3b1422187c58b86749c7b313c14a8a15051209bc50586af142238ee06a89d31c6e28642f28e210e7636f416588089c6f257c4158a170de21e3c39888271b932afc59c4c4f81aa274c5058c4f0d6a37d44de8e3706b20fcc6e44e3995b6083a71bc0d513a6313c6fa89bd0d6a282c4ae891b12be0fe40ab8a5305f6388c107820d02f606540d182a705560b44089809f014a262c042816d10e600fc47e84ab10b600c41b28a1710561c8450c87fd0bca16943084e338cee2842627c0d513a6282c5078c4f1c660d641b783f3137a37266e482a71be605ec0d1820f05a2008c04f898a9c67283c62780d513a6282c1fc815714a6388c107820d02f638cc50c8deb034636f450881c11c6a262c622c09f188938d64af816b00aa114c3ed8a130c3e1dac3374e33905a20ac50a8a171c5f1bc43164c4f81aa274c22c895d1236257c35b8a15189e0d641b7837506e60fcc1b889bd142e372401f86f105520a9c255862b0fd6063408a8e298062216c47e88c70845313e06a89d31416294c35b8a150d5e284422c895d123624dc1fc81571c46313c712ca1916ea36f42238ae51c41313e1fc81571056313c50b4e238032008c4c5809f060e0322627c6f10c5a05ec315895d1236257c1028dd10e62313c41387950bb2142c30884230b7a16ac4638a0d11fa2afc42d826100620d3c0c6829f137902d606a8e23016a1f0c71283f11c5138963df80d50d6a257c7178a171c5a0dcc1b8803f086e190c3878de8816b035471186b5012a282c05a8289051e0fc405b814902a218742168e31104e0d4c11186cd0c8502d606a89d31c4637d44de86b5012a0bec16881a3041a37cc01183f9028602d2711c0d51c460fc405b81491c4a1f0c1a84e259c460a2414783f1141603540598023052a285450780951c4a38c67108a189c4b035405b815102923894413835314221da41114e239c46286406a8dcb1c5f0dd4716c3f9028602da711ca0f1c46025406a89d3105a20ac50a8a170de218b40bd8207041e068c0118c45131538ae3b488269c47025406a8a0b0d5e1adc5088a151c460fc41008e21143238943e18e29816e05241a84e278de2285a712c0d51056285c05b86f102a2374439888269c471abc50886b7142a025406a89d3079207444ae89371c4628644158a170de218b40bd8b99137a0bec16882cf034606dc1028023016a04c470b8dc09c4702545058e2194a6376a5dbc7310e6a2edc5094e1f84460d4a70ec7db1425386e6e58a189c33195470bc73d0e7e38560238bb10745384e262872a9c23285414a8e0f87f638361ba8dca9c17373c1a84e098a1e2a3e54780469c0f087c1a94e058fba2832701c235034138061a88dcf07f137fe42c88931602064403d82aa9bfb0d6456d4dfb8f8e37e621686429be70d641f88df29bef1b945094df5832e2e626f9c2a702f6081a6f6c4190c5d377e39d8dd09baf129c2cd4dd58fbe284a6e8c62d0f1e19540bd826f17bb068c1024b398fb2283206ac95f05420c8c5ee87bf0fa21f3c5088a0b1432035433d8a650cfe1a2c6eb8295141e27e452985e51672055c4af861509fe373c1a8837307e637626e7c141023605ba59cc295004605b41078727032a3752172cc2f05cd035619180d505ce068c5ee8a0b0fa228446ef8bdd0fa2284419180d505ce068c3e78a1914161efc150895f14a636f432a8a150e621d1414a86b714262aac2f2821f1b9e055c30a84ff0f761edc1f9870906a2046c01f40d586462f7450587d114221efc04a82e501aa19ec532867f0d16375c14a8a0f13f2055c1068b39004600644de898b0ace0c4c06440d597ba0b94191895f1bda37cc6e88a15052a1acc20083fb041a050c09280d502dd37ce6f68bdd05ca025419187cf1432282c3e88a111ba2285414a83fb06de0dc46f989f90ac617946d94df38d6e06841034df1942637be3eb8a169bdb2f743e78a191ba237ae6e68a149bd31f5c5094dd197ba1f3c50c87d114221cec1918a0b14a617946e84de78c561e346f2c41909fe121a6f1c78f02f609bc1024bdd94a62f745054de18946105a6eec821104613ec0a8805497bb377450c832305420ba40e18a1103462dc404a8bdd13f21a2c2228db30bb2209c398865a97bb377450c832305420ba40e181bf16e2257c6f0867b14ca20b414a840117ba050c02a4de19bba286419182a105d2070c50881a316e202546f08c15104d37862ec854c9bbf2dcc4fc4ddd86462dc404a8ddb8bca15326ecc7270f792ce619182a106de2ce26ebca1112be19ec532867f0d1a1a2c50789a513f20a541fc837306e21c9c6eac03f1ba710dc3214dd18caa15340d1809505cd373e2008dcd905e372e3ea8a1695570d5c1a7811f1555372617982fb137a371e1b783f89b8b26940e08a1103462dcc5054dc3808e218c4274b838dc21b62393c71b17051c96392803d0e4d2a9e4af87eb0fb21f5c2d28a0d1426370c0818aa69b87) (ReplayFast.packedGroup 6 0xfb41e4895d123624dc416882b142a285c403886d0f861f341a88a1101ea194c223809f0a9a179c53f807300dd21b604f82cf05a2094c0d18a0f0d6a07444368a110c3219c440887691bee2a9a436c09f059e0b44129856703a2331465187ff12ba246c2ec85e7104e0e8c55388bb120a2baa403c82d142a1ffc0d186b50792257449b8731100e39044368a109b831c346fc4aeb8df237fa553c95d12362a9a101c26d044237a20fac0b505e603544e9832f1316080c5058567013e0b4416788071c62094c4c5809f079207444ae8937105a20ac3e68a15142e28446e081f5026a2baa403c1a30f7e201c50c87d30d5e38f2403c3c912ba24dc3ff882d0f9a28547208a10840702d417980d513a60ca44de832f131607441018a0b0ace027c16882cf04a6201c71883c912ba246c416882b1bd6285450b88110de22a9e3c7878d154e142c1b383651c3309fc550c031154222b2403c1a3013e1cc46f58a19100e154421f86511c6537ae68f88269bcf285467fc82d105e386a5c7cb8f069d231e47e88c68cdb00c442c8905115a09fc1fbc24d04960b32101c0b505e603544e9832f13161abc35b8203142228545058567013e0b4416781f5143220142a641f59316159c1e4895d126e1ffc4158e41142e160432986f1087e379a05ac0d513a6257c1fb86b51bea26f4336898b05f2386414781f50f7e02d41ac8373054e00fc0bd84370c8d02d61fb80b50d6a386414781f50f861efc144895f07fa0d441a7811b1bd507d670c8295142a0a3c13780d513a60fdc336898b0d6a02d4505895f1c4607d4575815707fa0dcc01f84371c1a192c50c86e119fd38e6398878e9c4719b44c58a0b07ee03544e98df5137a0be404f86b505a2068c105817b054e0d641678e19052a2854147828904de0f24718898b0ace16047234e1981aa274c1fb8df5137a19b44c582f914161ad405a83fb08020d640ab8e3915d7159c711466d81aa274c1fb8df5137a1ad405a895f00462bac3df87c305f619b4144828f1c3200fc21b86430c8e1c3c0bd8223054e38d61ac834e9c330dcc0b683fc95d702d401180d513a60fdc6fa89bd0d6a282c4af8a5305f619b4144828f15d638640b6816b007e015421b8511091210fc27c88211846286270cc3fd1c4e313e1ac8071055119b61fd8dfd041d0fde05a8a0f189e282c06a89d307ee262c04f8567060e19b414a8a151c4a09bc1e4878f1c3228642a68807059d38663e68e351421307647088c5920a2312336c0d513a60fec200835906de055c70c89bc87ef313c50780b501aa008c1fb826f052a0a2450a8e251c8639243ca84ff0c5a05ec105866d1839392e20c862a9c9318b40bd81cf0415390e50580b5189e294c50783f7052a2854712826f01aa274c1e486af03ee28443e98b99137a0bec3c78e358ffe257449b8731104a17642a6854b014e194470b82cc9c4b1b843788df3942e37761ba87f6989f283c05a80d513a6282c6f9898b013e38941378295142a313c5088ddd1c61313e4c5856701aa313c4e94e2581aa274c5058df31316027c05a83fb08020d641b78157137a0be42b38e19854e0b44711817b17b937ce50780b501aa274c50583f704de0a541448a1515d6294c6278a110d5e377450c8e3507fa389c1b783730125377641087310ed21e3c6e8c6e31425313e4ae891b126e38944ae891b126e208441187310bb21e4c32a850515ca1532575c0b51416257c04a8ddd1c610fde01180b501aa274c50583c912ba24dc1fd835906de26f417d82a702f6083c10286af0d6e068c5088a1505a236f416680a71c3102d606a89d3141602d462787c314a637441fb83f106a237cc6fa89bd05f638dc713898b013e0b3c1688aeb1c6138f639888071c792bae35a8295142a09bc3df83c912ba24dc3ff87cd0b0228447218e4103ea2bac3c74e37823a024a6f9cc4f0f8637441f88295142a0fdc13780d513a6282c05a8a53141e37cc15f89bd05f6389c4c5809f059e0b4471b8e309c7b154421f86729c6f0f244ae89370ffe20ac3e68a1714221bc4720878e9c4f008c0744df3989e1f0c6e883f1069e0d4414a8a15051e0a2406a87c10f7e257c08e8093007e2e640bd82230852127420b84510fa618b44158e269ba303544e98a0b016a294c62787c30f7e257c6e88a0f0d6a37d44de82fb1c6e262c04f82d1034608346f98e231c77055c1fc4e378d6a008c107820d02f6065415582a700e20d64074834f02da09846f5c223007e1c3c6e94dd181aa274c5058deb1316027c6e88e309c430dd44184dd181aa274c5058deb1316027c5298c4f0f86257c416882b1ba2285450b8e011c461bc41ac87eb0c1215326f5ca0b14a6313c0118dd1143217946f58a1912be1e0c3ed883114260dd41fc815702da18445458c5a9ba31f0c3df80d512be20b441587cd1016285450b8a110de218b46e8817b0e6608145098bb51555313e05a80d513a6282c627829505120a3c1fb83f11c6e283c71d8e49143238f44c5809f1c4138f66fa89bd01aa274c17d8e3c9c9303544e98a0b016a313c71b8a0f05120a3c1f88e3b14a637d44de82fb052a28541fb826f0792257448d89370ffe20ac50b8e3d1316160404f82d1059e094c7238e2302c2056c1d188bb117e2414475885910d62c04023878f09b61e52723c1a30ffe38ec35a895d126e)) (q (ReplayFast.packedGroup 6 0x2c6c3be4aa78f9a114455348c9957e216472388c91429391e3af87571c8b387450c48c999fe257c05a867b10b21a444644e4392be216455f8cff07fa0fec1448e43143202d414a8a150d22283c6e5895f0fee1fe45f18721024e174a719c95f1c65390e3b987cd00aa051c4114df783ce12226f4c7691bd133fe67f8df69c6738cc720c6191bf2390438886cd0e1e1dac72183529c8318646fc8e4117d538ce30c8e1183c639126fbc0b5142a1a445078abf0c3219ec6fb8a19106237e43868e1c9bef2afc42c882b0ed237c26ecc02301e5372621f8674957f02d433d895f14222afc6e4837306e200fc532867f052a14546ec8a0e9b932afc5088859016a19ec4af8a650cfe0a54464ca0f07f60cbc46487c707f60cbc1ff8dcf06a609946fc86cd100d2afe05a8cff14c9216605a867b10b22afc4fc8dc11422383c50c869d0d2e285450782950f6a1c5c6e54dc18d1602d255fc859157e0dd450b8dc9052a37026e4cabf06ea285c1b8895f06e600fc42c80b50cf637dc6e0ce111c652afe42c80b50cf6257c6e4829505120a3c50a8e331b820d3c3488a0f157e088a721c05501fa00fa6e4c859016a19ec4af83fb065e37246e088c89b9319ec5088a650cfe3722720c4370e5538ce53280b49bd71b442d04abb85e60bec6f54859957628646e68e331576285450c88591c3938f60ca86449c672aec50c80b51b9a299255dc82d1056285455d8a16957f18646e0828f08a20d4455f86730e1e07ac01f8e2d82360ff2708ce0b1c1f1f344104dc9941e1ed438b87051be137063e387c317792efe10d826c96cb10b420b4abf8c3e19140f184510ce52aee3c180b50cf6257c53286910f9a283c41386190ce207046e448598c3e21643c180b50cf620c434e869113f2370450748598f0602d433d8a650d3a1a443e689f9177e283a101c14d06a102d6101895f016a285414a8abf142e0dd41ff84638fee2d943fc40d58e121c2c01f40b5816a27e455d832f065226f406a89d305e6080c0e8846310b13806370878e9be7089c1534b8995161fda580c21f069d118e05a89f915760cbc4c5857b08c6080c4af87310e761cd45088a130c3e2afc50b8375160207fc0f586710f861fdc3fc835102422a2a580c37507fe055c4af88c90a1a1f247164abf8faa118a55dc46304062aec708486390c6011a55dc0b513f2118c101850d15761e4c1378e0e957702d44fc85750a1a118c101895f0e621cec39a8a111426187c55d826f051e1e5437086d70faa285c1ba87fb07fa049c2618aaf0ba52aee1fd840106ea055c50b86171c5a16ac2918a0c900f08e41114463816a27e450c8abb065e262c2bd8329137a03544e982f30406201c4af8027079207444ae893710b2285414a8a0b013e0b3c1688253034638042318359054e05ec10486ad157d118e46483ff0f86055c41180c90bb2118c2a8485993160f244ae891b0a1a1e343c986e104560fdc13f88ad120a21646f98e2316012aee10180b513f215d47198375142e2aec3708b89142a0a542008157141638f4398875f157d38f641287b90bb2371627f8614971302d44fc80d513a6080c7198375142e2aec3708e3d137a0bec1ac82a702f60dc44af8373007e1bc43728a0b141e284c6e2861b0dae13043244abb816a27e42ba820312be2e2450a829507f60dcc1b8803f0fae1f645098a0d0eb21c2424f8aba97131434638878d04de1cc4200882502ae2e2271ec203016a27e41b78e3387f60ff4137829502ae28542ba850d0f2618546f3c7310bb22092101c2031bcd385632882cc884f109c2364bb184ae0954166420381aa274c101832f13162ec470a4e2380f60d9c1544e15816a27e4101832f131615ec06a89d305e60f244ae89370a1a282c04f82cf05a2094c700ce010bce178c70a4e018c2a15440ad84411c29367656d864a8407080c50c80b513f2282c2b18783106214342f283751c65080e70080d5016a27e44af882b142e15d42868a0b1b8a080c3df87c30f9a28442228d9d08d6119c509801908322aac11081cf041a09bc63886e10de2190c5074e019c0228647118a17016a27e42ba850d06ea282c2f28e339a0618542d2815707f209bc718cc570f2938b630a86170bb2177c2d28dd71419388e7008e0b8faa286242fc03111d6217a700c78301aa274c05a89f912be20ac50b85750a1a282c2bf8dc504061efc3e187cd14221ae42228d9d1bea119c2358a13137a106400c8aab05f608840e78e0104de07dc63886e10c913806102817b054e0aac1ac80711c5a03bc7004dc58a1a1cc43c686e514261da455fca8d1421080e05a89f903a2257c41385d91a0616ac5068abf051237141014dff8b5628326fbc7b509961eea6f5cdf51379347e137820e90db0b2c06241f58346025416840b5816a0cbc4c58329137a03544e981f503a20f2422c82f310da28645d8ca0b013e17942b3854c954f0a2414781eb0cea1f1c30f8cf690db257448d89370ffe201c5058567013e0b44167825310da1f345088cc50ca6111c55381351c292bae5d88046954f0324062802100e62adc42848c99c160ffa45dc8eb119121b668f8822900f1cc441088250f9a17645058a110ace027c16886510aa107d606a89d3016a0cbc4c58a0b013e38c405a82f301aa274c19489bd065e262c505809f059e0b442b381f5141e) (ReplayFast.packedGroup 6 0x426099806d021203e2758c7f50ff23abe1c48a8a9d5b21f44334eab82ce3aa6425888e9d4f16d4752c4210a513a8e4e085db137d3a865068e9f8bb6282a74ec8d909293a6e74d8317061a267274dc9a1062226e274cce99060a0c444db4e99933a0bec4cf4e979d2e177c2f28a1a9d2f289c2ed8a329d2b13b427b848c9d27142c2828aa49d231f5c2a68995013e2772747c7d714413a360468383057d3a2e745899f06362612745c307060a2602744c9dd0dd62762743c31b00360782742c5ab14653a0e51e869913693a060a3816e9cff1c9c01f843b0c9139f606a86d69cf71aac3374e7989ee13cc20b4e7789da146a73ac7d90fae28b2737ce6f1ce7292c3758a3c9ce31f6c4ee4e6f8c5628f2736cc7912d539ae375862a9cb7396c52386eb147139a64da8a4518aa278a300c04f0c0917f630080510bf9399e3ce87a50dad2ad62908ab49ccb05440584e638aea15e44c44e6182a202da72fc6210cdd39760ce82c48053018401442fd85fa267c17f898085fb0c5417e89849cb71b943788a369cb3263c04f89d69caf150c095853c9a772b142e28d3a9cab157c2bc898c9ca719c433c84750d8139462af89be9c9f1b5c483872e9c9b1b64724c9030c9134ee2c685c9120e00fa5aac2c1057e09040ce490b8c36147c2198909894e105a483c6d704721b7a482c165062a0f72481c235033524060c4862c91fb1a4469d48f78aae3022475c67d16e923061d38b54803f016400f401d80b20072010c0590041007e008801e803b004400e402180220082018c8c10061001e460800691672304459489991822262440c8c11101228e46088a290ab230442a4877918221da023c8eb008d236e47588da91a723ac469485d91ee2172425c8f71095211647b884491c723dc471484191fa210244ac8fd112921f647e887c90e723f4439485391fa214a47fc90511fd236648288d8914f24144534893920a224a438c90510e121ae480886a914b2404452489b9202226a43cc90110f11f8648387e091ff240c3f0486b91fe1f82434c90b0fc1218648487e0808f21ac023485d90d2011a018c8610061216e42d80309097217401840079096001a422c845000d210642080069c8f0c1c5664e178e76385a6d9c5631b652fee3408bfa9a5318846944ae580262b92721c01514fd118e03184629a8b1a1c6a24be9905e2fa244fc30b113d2f9e0328be69c831ccc5d34b57877a2d5a719c67d1b792d1e3e68b469b831f446e04dbb8fa236ea6cbc3251b2d2d4614f8b5099871f446614e258d0633ba65ac829196930f61798c3c8157004c0554afb8c3e2bea140c05d0501059e02d8166810b002c042427f80ba09fa0c7c00d031d06460068190815b004c05640a9802602a20ddc015037506e600a81b8837b00540de4449802e1122226c0170899112e00b844a884b003c2124423801e108a00fc009003d0076004801c8a1f017c287402180120082041c00b010537d61948df49b27019c6c94b818d4a2e0264fc829193d35063e78d408a37019c28d451d80ce147228bc0670a2d146603385188533019414c429780ca0a5a0b9c06302e505be031816e8537019414d417180c605c26e7c0631b9d38360c982229bd3159c6514dc1854236ea67fc16506160f5a464c12d0bae0bbe01e838e816b02d41d68a1912be232417783e719fd0bbe464829512be0bbc50b8abb905e3702553c02301e1232605a83a713a60e4446482f3065e262c5668a0a9193232405a83ad1432257c1d483ab00aa0bbc50b83750ff21fdc55386e1142a2844532873b1575232605a83ad1432257c1d483ab00aa20c455380b5075a23241d387d29b9b14442434dc186ea118c20148c9919202d41d68a1912be0ea41d5805505de285c553c95f0fb61f745098a0d0c3e1dac25286d70dbe2a2c1a585230b9a1682464caa7119202d41d68a1912be33fe1778a170fba2fa45064cd38e0e1fda5dcc4a50dad2ede3da84ef0f792a9e05a83ad143223244af8aa707be1f7450687d50fb6285c5dc8a12954f284450a8a65016a0eb450c873b11920bbc50b8375154e283c71287f70ff22aee4af878f0fb609bc5098403024e2a2a553c0b5075a28644af83a9075633fc02a48c9816a0eb450c8dcd016a2a9c1d6895f07520eac02a83a713a60e4446486a915762eda5e2cbc50ce12ede30c8a15143220c45db8cd308a627e434e850d1c19334e5e28674976f18643988735176e284c2788cd29193283c50a8691016a2a9c1d68a1912be0ea41d58055072223244fc85750a1a37a47068dc1176d38363ee878d0fb628343708a13094a187c3b586d69b8302d41d68a19154e27e42ba8de907d60f9c39887351b82284c6fcc61f0cf137a621f8c231415370605a83ad143227e42ba83a713a60eac0f88a0b0afe17946c78ca31315232622986af176e232267fc95f0fb61f543ee8a13142e283430d870d094a1b743fe821f155d2a9e05a83ad143237345534abf8bd636fa553ca11016a0eb450c8a150e760e44464c80910b3179450542ef816a0eb470540b585de27e46e08a1110b202d434e8e4714290bbe4648a191c1a0bba464c2ef06ea285c55f8de910b10bbe4af80b50cf6216455f8cff1c8623245538295142a1a44507861903e607ac147828905de1f0c6fc8e4106a21c843fc8be30242174a177c2ef1c66)))) (q (q (q (ReplayFast.packedGroup 6 0x428e13583c6a14308841df8356986b0bd461a4f4b830e3d2a78cc35d1e3117ce2f984410a95427e2ed8de8a13b1bc43f5439f873e026c167509b883a12cc23350998b8e425e28f8544a12b0dac42588b6a1272b942a64bd1905e2f42848cb130895423e3e0881ea11b111c3294f478bce3d1a845c0a70a99422642588b706d1421e34a8ff0a10b0dd41a75083870a0b0a840c36f069d41fe2ec882697fb0c4c5fe4b7d8e822df283ec5590a5541ee1ed810f07a941e613a8bb10f2541de25884b30a5141d683983d7022204342955073822e41c6089852aa0df3bfc836c0810a5541ae3c983cf0c2d41a613a8bb10f1d419e0df83af05cd41967d58d0aa0c72a8c09d8a7a9073063441c506184421b6282fc3970599417629382aaa0b70aac314852ea0b3058430b5057826a2a9282ac153029a0d4a829c15701d1414613e81daa09f1cec3c7504d888a3422825c0f301de050c0b850498e0e1b5a7d0c48b1f42123a823cab3031a0614822c0812087108454b50418aaa328a81fc1570c2140f627985a0a077051c0b850398dfa0d843f55037831a18b281ac7110e1e00fa819c44520631a3c32c502f888e29f2816c38b071a00fa582c7f70fea0e2c1c68b0497871fdc3fa8645025a2f0a815c37d06fe369401f84cf0fe940a62ec854a8ab7156c32b50278ac2178c6d8502582420d52811c7c306a20d5c11b838e84a30d4411b835682ef09440bb8216a0432d841aa8263100d407e0cb8644a03b09f434f8792a0034004315501b86c6057c1ee5019859e402c1ca8862a02f0c8472a5015877a0d3a809c1970e221c3c15e82c1025200fa54ac18515293c0630f8f00a023005c551900ca01f0cac5cc500d89c204f453d500b859e094c168500980e60aa2803c0230915401631e863f09a5400e3ab8670a003106429e4fff83161a643164ffd8af63c427fdc69113553fe603f80c49fef01e44204ff5847a0a627f9c6f10f193fc60c58c909fdf10646294fed80be01743c94b498e422d22796cf2d031625a27f5c41b08cd3fa600b80130a9d3f9e01888e49e0f10843798f069fcb0d641fe4fe388363f862d785289fbf01fc6bc4fdd84f21e527edc5550a953f66127825503bd3f5e2d28c8a9fab0c540b283da9fa71bd43c74fd1835219527cbcf970db13f3e4808aa29ec71a9c7b14fcd8de61bd47e5c85310b53f2630781370c2d3f1e28584b90f193f160bd8f249f87186c32486450f3a29e27e0c163022a18427dfc2a908763ef603885449f7710cc2a24fb98c321afa56ac17b15a93ede28f85c70a813ed628f85c71e993ece2af854c9f6314344d14faf8a3e3a5a7d6c4390a853eae02f8e929f533ae47c386149f4f03bc078812302e13e9636b8fa38fda166a5aec615012a2d727d0c4eb0a313e7e21f84169f133e242cd4f9d8e0a190a7cdc87301093e6632489030db93e5e48186449f2b142c3074f938d4a186438b86449d531844307813302ce142c7544f918aba3e3e2868cd7022218527c6c5090dce1e327c5c35918ad3e260a685a09f0f059c42e888e9f0b185425986109f0712dc3074f81838a19e27bfc11d011d3aee00b80111d7624d27bec9cf105e277a7bdc4070b353de638687fc9eef05f41554f758e1a19227b9c05f00b6185a7b8c6fd12013dbe2be8f4c9edb12fc28b4f6b82ca0f5a7b4c95100a93d9e77786549ecb157c5134dff8b6e37fa7b1c61916f53d8609380f29ebf04f42f18a7a9ebb1a0c3174ebf9d7e0212773c5bb1dcd3d6e43c80a89eb301a42a64f578a0618527aac88f02cd3d4e0058009165e031a7a8c49f0a2d3d3e21c864a9e9b10e429e4f4b82fa2a5a036c06d0a993d26219853c9e8f04d43084f4582ce36827a1c4e30a953d064e4873b13893cfe3fc87f70e462aba79ec56b10c629ec77f852b0a52108460d8077156d3cee2b58a7b1dfe14ac03a8ab69e7304ec1674f379dfe333a79ac61b0c893cce0d48f31803e0772797c5a51a693cb602c805d03c13cae127825503b53c9e2b58f269e53218c53d8c1b1dfe10842974f2790ce29ec77f8ab310813ab61678bb11d5a02aa792c4190c913c8e03c852c9e431cec4f74f1f94721cd451b4f1d93e21cd44f94f1b82ba0f5a78cc08105513c5e0a383fe9e2b23e43c187509e27186c38886489e23006c2364f0f8c321a943224f0d8de63c2e285878c9e131c346134f07831618ca782c08510e6219a6dac7f90fea36d42ce4eb59d62172c2e68eb49e0737f43244f018eae19ba77fc5b90b6a2a8a77ec5a7199d3bee2da8ee69df31c0401888f09def143477ac7350f193bce4b6893f15493bc60c58cf088bb117422d860e99e318bc67882aa9ddf06b40d48a7c9ddb218c4614eeb8e461fda774c5a91dcf141c3074ee58c8e190c121819a9dc72fc428b4ee184fa0f520dec1e103be05d40de4edf919a230a76ec27d12093b663868ed91b4a1fd276dca470a1a280a76cc7230c361fdc1208ed78866192243bc425010621dc4654ed58aaa15744fc4ed39946277a768ca0312b63ada767c69f1d9b09f46384ecb8a4210cc20b4ec98dd22a8a763c2730f253b163e382ea9d87021442288749d8319ec3164ebf90e6216a75ec97f14963adc4fb4ebb8a1a11aa75cc05f00b6185275bceb10ba2173c75aca8b165a1fda759ca1d0bb628a24b3c96700a9001e21280071195) (ReplayFast.packedGroup 6 0x11142238d2712b61064676862f0316253419391b315ca254a8dfc06300c232a40754d9192d61ffc024804d0c0a470c8df8d91017219fc0258049009a18ac37087dd12ce30b43fe8bf906f63dfa8e1c04b009201344af854b1a4e106420385290812169c8e0c59b12cd46fe2a0804b0092013428f91bd8fba259a8ddc5e519e946e60458540a36f1234202848ea36b103436b51b39b3211144ad8e330d6e25da6e3c06500c6371a8d8c70f08621b5c27c8416a35f0e9c8d6811d150d46b618e82bea3570a543da517f8d5245fa8d4c37b234f0a7c1a751138f9a444a798c2d1014a027c16681390caa11145d8902f10c605fc4278f308dff1f5c2db85291566020437f87eaa34b0bb486b82eaa34704ac048519d85820af4094919ca3430a7c15e919f86ee0de401f519d848a00fa8cdc84d11f546663e1835106ae04b411b803ea32f0dcc080812e8acb1594604519589a204b401f5193853e45f28c8c11b0209463e1be87f6a31b1fe43fa837f16f1462e545838d0ff146262a286410585461e3569185838219c28c1c6fb189146064158775076a20828bfc6ad0e5d45f604582be8c67003c0068632a2f70c341af912d15661f5c15390ef1e321bfe1178a95097200c447886fea2f30234082503d8a3e40f45fc51778aaa45c28bac2f5059945ce28585b5225d45c60b185b90c2145be207848aa2db04a4047516b8e66271a1efc3590722019403083de97bb1b843fa43df854e0f7c1d9817b0316254c4a68bdd059945a631280bf0632059465acc8b07ad300e65a8c02a2cf09ec552510f831a443a8b1c4190af2059405c8525125a019c030805700960124486804d0a8a14f40388583018a032c22c809d0132458c4b385db0a96368467a843f096e16b421184891186232c33d88cd10aa112c8908020a2c710642a2853d18f2012402691630c0a375a8b1c4190a7a151463c857902ca01c4062809f12a6026405c858308b21494496890d22c61f3c2ec8cf5096e108c4618a9d223a25448b2c29d1569458e2cd85450a7a129c63c516180960124026851f0a96176c4b3515d883214948ae807122bf14842a2515d8af20594496890d018a032c2a4809908be330425b84231186232c54e885502fe00828adc6e10f0e454e3fe835907b942d62a982f303a211648a98949064e258c85a8952a2af1894151806500c200d48ab915b12de36640d181a10411456e17985530f9a2c2c4bb88fd0c3e1da43388b6f12c6068c4a982cd072240a44135157887e455c4b787cd161625dc47e861f22b31da4337515780c2019c21f84890832019433f862b0c5e1b840bd813f0412068c32a91558e6229e285acc350aa624b402b890d0cf61abc35b896f12ee2c6447e86c322aa35541c98a7b114e23fc2d38d3f0a522acc1659047216a40ba8aacb19186a24b402b890d0ca6153c6cc873f059606d485c8f3ca2a7015c486915180fe059488380cb1e6e2144010514f85520d643fc4cfb952a18b257dc40d080a10fc562892d00ae0124486804d0bb21f243e3845112b617fc4b185a10aba0a841a1834d06920a7c4a9895115f625ec3fc87fd105620a440886e112ae25dc36f8d030d3a14344b9878d0e721cdc3ca8467186a3e3c13d84b715492bee3e38afb0dc21b744b986e50dd625dc697896a95f70a7c3f1806500c600cc3e187c915f625dc2868cd70b6e257c2a2853d011e039c1fc869d106e33ec3c64afb95f630028a6c12d02420d4a89bc7c30f8e44da823d0470a55452e17d809f1c4637a4167900b0a9e0b4480886511f8d45260448582a28f15f404751458afa03aa8a1c23d0535450618682a89ed70c647b5513f8ad614aa89ec12307fd44ee093816ea2730bec15351378ed219e289ac61f0fa219e2899c61f0f9a19e2898c5f507362022897c5e50c1d44b61af87ea952b108454a4c4f8ffa313c2a251298c3e1d5c3395121a24644847959128a257153c270854ca24318b44809120a2533bbc53d81db04562a8a795c1ad1e561952893c09d0a9a04dc062512583b2031a891c189224305fc54b511f86460e9c6e0511d830a0aaa88dc3b322330c8c1735117813e031288ac61f0eda4182889c769104144464148820a21f0d94153510d829202c2885c6ad16dd442641787f6a20f0d6c0c682aea20b176c2a55103812a0bc26e2cdc5090d44060c590ff86be0a9a575caeb074917c604e85f10a9943f613b818903b542960e48269214943ee1fe83f90f5e20c287cc3b1016143de1c88826a1eb13fc24450f38346082a878c43f1b3117be2f7854ca1df1f9429450ed84ea3eaa875c82910452f6e3e78bdaa1d316dc29450e78eb61b5a872c59b21c713ec36b50e18ede17e441350df84ba0a6a86ec8270f3a208a86dc3bd104d436617883250161435e13381c8a1ab0c940b750d383460bc2868c1c905e1433e41683b31041432e12990caa19b05d41534a93952606e2865c24b07a93dd630d8f74915f2c8445750c982ca33d4863c61709b2143a862c6f1181d430e222850ea1831e2c1ee45b18b6214aa85fc27d217b14343c950bb877e0d3a16ac2d5037542e61ad82a7216f089c1ea50b5854e05e41ad8218a16706140bc50b180f201ba69ec02b06ba0aa41ee81151a7a0a02857c35d02c60f5a856c759106d42ae1108356a1533f2c00e50a789c2194a852c2610db1)) (q (ReplayFast.packedGroup 6 0x106421c91cb9b36257a8e4c55f12c5471e1b382a6a38b1bac31651c18f8e1efc19182ea9a2f345c3dc51bf821a3f9e7f3850ea37b238428750658c4623f2784c56b0a5138e62b18c089aeb17642ed91c09a331a1c6394cbb839e0822653c5d91811304e03380650dc21bac68c46278eb225ca15cc06500c6304a0fac1f5129a06944bf8ca7161625dc34f827d058e32ec1e4833105720bcc3e683d507220dec6bf8626994f0b1c65d81f5079235d419845098fb2259a15cc1f5129a019c03082b90d46142215cc2c7197607d41e4833106b2253415c8ca71aeb25ec71c8d7512bd38e62af806300c201242db852b00e233426bac06300c201240458cd1816e03aa653c1a512fe1f34585862712ee1fdc562827d0dc238e440f42b9997606944bf83c906620d644a687cd0572189c4bd88370ebe3004025861f178b071c3384627834a25fc0338061161625dc3fe827d0dc231c4284c95b08a2123215cc64d11a218646918d210fda329c15c864483eb06944bf804d009601241638cbb065a3da4197895705e614240fa835f12f62c2c4bb835d06b60d6461a87cd006a00dc3138cd11aea1b84394861f178935d632688d10ff93346585897706b20bcc3e68619178a1b8432287fd03ca34844098670978b24b448690691f561e343ca873107962f12313cb0b12ee1f34496890d0ff21fdc56286e1103e41a483241f580ca018c0309139055205ec038820903ea03aa284c04d009601241638cbb065a3da4197895705e606944bf806300c2142404a80eb00e2189c4af8cd112f635b61af82a899a32c2c60189771ada25aa313c5591aea0aac20c862702f62fac4b54cbb80c601840248d8e8a1306944bf806700c214244bb86910d3a25ac4ad8b1d091a257c21f8c8d8ab2153a284c7cd161625ec2af87d70a9e25cc1ecc43f1e0106962af81a4837b019403081c3064e08320d2cb750cf6376c04a83d912de3234354894d19763c2435289771846256c496806300c2015c0258049121a01348de807100d203ac4a4809d003617cc6688b21237e21047b481a500f601fc43181bd12be09e47b38547183610642848f1099a3308c4ad83d912de2dd464686a512ee19ec6ed80950d52253465d91bd0bca17cc030806300e203ac4a4801b013a01a4496805710ce069466851bd8bca2dd433d8ddb012a0f644b78c8d0d52253465d8f090d4a25dc611895b125a018c030804b009200cc486804d0fb625cc8de91bf1ed23ddc4208099055225243ee87d506b203ac4b3897b0126470e2e38f78a37f2c844b789530fa20254496890d237e252404c801b108206940de827d12ae0e9c59e51bd9846256c1ec896f16ea323435289770be619ec6ed80950d52253465d8f0912a624b402b91bd19a23ddc4a891bf1292027400d8867034b09cc0d281dea37f018c030832101e146f604a892d00c6018402b80990146252443380f10e860c94404839912ad33466ed809507b225bc5ba8c8d0d52253465d892d121a2adc43d8cd09977018c0308cba99a3308c4ad83d912de2dd464686a512ee17cc78486a9129a19ec6ed892d00ae334404e801b10ce1d0c139880904a6077a668c953012a018c0308949015203c409c8133064a33444ab4f0987b225bc5ba8c8d0d4a25dc354894d1bb60254611895b125a018c0308057121a027c05380a5129203c407580711e1217942f98fb314f93c261828f089f670e743a188089e13012c024804d034e417c4ab832b1eee3da2646cc8d16ea19ec6ed8c2312b60f644b588d11e123eca8d9c0711acd3c2604a806300c2107c2968d7500e225440758949013e254c14e87d5160625ec0bd8c5e991b0f64646896e96eb0f644b78b75191b187c6134b759846256c1ec896f1bb602545ba8c8d12d6234434b85e51e123ece4af896b0096012402687dd0faa1f6c4b3897b12e6147c29e84190c56101c37085a10dba0d143fe4f09812a24b4031806100ae243420f854b0a5214b421f8071022a3d640758949013e02f44a9846d0fa212cc33a81a30386253489181dc991b30b47848c2307b225bc6ed809516ea012c024804d0c86191420c817b1f663da46ba895f236601c429d8c8ca367012c024804d1f6e46f26bac06300c214b4038807f1ae93ece322817b0c86106404a8b7512b6018c030901f129a1a8c219895f0a5a101403880eb1292027c00d895303ba1f440d1867496eb018c0308b748cef1efc33b4f678b4a17946814d918636006c0634d67862235e2676c7d10f95308e2f2854d07b2308c6b38cec99770bcc18d8cba9acf02544b786af129a19ec2f2896b00ce018c0308d91129203ac7b384191acd3d9e038804b00920134296895f011633a47b44d9192de1aac4bb86af129a19ec2f2896b125a019c0308057121a026458b8487083210ac4af85290a5a0454315862f0de6448a676c5e500ce018458b848c98470f644b7806700c21a9c246843f184530462d2852896eb0bcc0788c1112910f66496806700c2015c4868fb30bca157c1ec8c0912b62dd44af8cab0a9610fc2238d27091a106435a86b10a5a25344bb8f590e76202409c8f6687b30f646c84b7599da1ac421c89771a4e2dd27d9c06700c219ec34591b712b536462f2896b0abe1ffc02680490c0a19fc031806100ae012c4868d911292470c8df808b1ed23ecc04a80f10a96) (ReplayFast.packedGroup 6 0x193446887cd02ca0c6430a85d911ea1b8437189730ed2209c1c88cb491eb35cc4bb850d02ca15dc34b83190c2a1764913897f113a1f343c68731104e0e448f28d7312ee14340b285770d2e0c6430a85d9244e25fc63c87cd0f1a1cc441383910f2a09d46c5894d0c2e189454c8035006e070c33c843f22d2426c47a872898f335cc4bb850d0d2e15dc913897f0f9a25ec3788db1182e189422c8d7322c21b044bb897b0de2143434b80b9244e25fc92589530f1a1e541278c78a49701240e180b1223531e63618d7312ee1bc428686970aee22743269227060e31e492882d098f315dc23584e318f249528b0cd7312ee25ec3788625006a00dc397850d0d2e489c4bf87cd15321e34398866f0fae46d44b94db18f1a1cc44ab883702ca18542ec881e9ae71a5c2bb922712fe1f3405c862515320194030875f1b6220b4414897b22c22534356872d0cde2dbc6b9843f0c5a05ec1078333053e492c7e7895ea49734f455e5249986218b28b0c6971b62489c4bf882d12ae0c64414897b113a006c0ee818b12a23f3c4af87d712e60a7c2908abc9f9f16dc6724db1a44e25fc3af87cd1532019c032804b0f761ab44a68db10cf2071c0328067244e25fc3af87bb0d5a25343dc86e10d2e18b43158c0f031610644af8951053a30a62908c289b63006c18d86970aee227421f8db112a611a421f8697083e3f3c4af4c298c4a1934468922712fe30a429e4fcfa44e25fc3e68a9903ba34f40c58b3f12a136c621f801b06361a5c2bb846b1b62258a614cabd027d2276913897f0f9a2a640d1924912b6227433d8693185219c244ed22712fe492c4a983072492256c2bb81a30f9a2a640338065249e19e4338843f113a1ab44a681a70356006c23585030a0e458406481651f9e255c370882d0f7145864968057121a026c04b8a7c9f9f24b402b890d02b605847e78a7a9b63027c6d8860b019134f68b08962913b068c54c922712fe1f349278679087e19c49258953060e49244ad85770c9a189402b890d12ee143436081d108ce107492989730dc632443c687952436089c12a81bb113a226c4498aa31156063c0b08d3d04fd494e0d18a99244e25fc3e6924f0cf2494c37091b4a4a7489c4bf86c32492256c4bb850d03462a643e6924f0cf210fc92589530c9a1e3412a925302b649548138962a4ab24b402b922ca4a7489c924895b0aee492c4a989770a1a068c54c897f0f9a493c33c843f060e1e3412a8467083a23d44ab86250ce21b0403280610c2a176440f882707ce343c1025251925a015c04d80c10c2a47ac916d19b0ea923d63ca897f0d861f343268057121a059413d86150c2e17648f588270eaa0e4447a922d07ad493e913897f2492256c398875f0ed225dc4b9850d249b1b8c3c6524b8542492a5f7c3b317dd492e913897f03461f341de82f1017201240585249834633ae2288bd59532489c4bf8bd512ee1f3403380610cf21da44b988fd19d6310a923c419091d4916371878e99231a446484bd58f9a1d7c5ea5243831a08a415352418a42392c2a2523f8a0a1d043c6523d80ca018c19183a707f148ee25c9094a41f0c749075239857a05ec91bcc570c5948d621188bb917622c2861c92d00ae213447290c30a9548ce25d84b50c2d48c61148280a45f0f3c0ed4f578bd23d5a916c117154548ae116862ca4532a8c428801ea44f1ffc312804b0092013491387d50c0a1f744bd87db12ce02fc6eb8972a44f012c024804d0fba148c4b352258a3e259a7fcc16506323fe26edc5551bb5488e37a8c1aa4431c1c3fe521f8342083a90ec1bb243705d43165219839e081290bc11107ad485603882a901162542550caa10501484e7de82a8a42304e42a6520f874e371a906c06300c200cc04980f2a4170c0416952098d522532903c92d00ae24348b3c27522cd481637c920384f61e3a900c1c905cd47fe1de8b4ea3fb018c03085591a4e14ac2a78071012a03aa8fdc6430c9207ec35f51f98f9e0ef441151f7864636ea686c06500c219ec342869f1a193d0e2728f42975b1a8400d8315175947d620c8642a3e72a648f8c29f0f9547be1af8bfca3db024416151eb89b213943c651e98dc2303a8f3c02101954796166895294eb1aa453a51dd84fa0f728edc4090f95435e33c866f03de1b02832c07f1291418e22288ea95332a64310896e9a93325c2a54d37a182185263cc09b02b60322584c15b0c212a6630e896b0cfe31e44af892d00ae24344b1855916322a644ad8b03181e107c2228c09045e14a429686530cb2153c84d811504aa418a54cc4110c3a25ac63c895f12c61564205806700c212242438a99012a1534832861d12d619fc69b897b017e2c243fa86e10e0e3522584c8290bca25fa54cc61d12d619343e387bf15320bcc58482ed05d6476c86b4b099a6e25ec30e896b12a62c248324a9992c6477454c895123ba187469b897b23c702fc8f0c6e1170d2a6669b897b0c3a02fc37087fd06b22a6415351df84560f5254cc61d12d631e44af8559125a015c4868629045e0614294852d09762a628eec61d12d619fc3168623027d476e35b9065a0ca25da8ecc6e10f0e1ff41ac83d498f3102c63c51d785e207bc1754c799a6e25ec30e80bf12d61f142a2853d0c4631e28eac5c70ba9474e0338061087212228e8c50d12b5473e20c8f08a39b))) (q (q (ReplayFast.packedGroup 6 0x458a54bc0a103aa15944bd8c4102ca2a6402b804b009224340268a970f960a7c7b4818b031a0c2c1af912d0b7616f45ea4c4180960124026851f12c6259c2ed85ab19e92a5e54b81d5180e254460bc29f1569301e050856512f60c6437d86fd02ca015c486818b06be388c5ea4be787ae0f74126828097ab0f5c1ee8aa3049a22b41404b0d8eb220b41d68820952f159460b48f591ea258c2228d3c8acb075405089770cbe25bc913897f0c4a012c024804d017e327c41487f50dc20da44ad86810c56106447a851f12c6259c2ed8564907719fc31643698c4a02fc913897f193e36c20eac62506d202fc4af856d014225dc913897f06d220a432f896f161a19fc64f897318a2019c0308bd512b62a5c316862b027e106424784870d6e10fc4a686591c4a24040bf81d512a2310406588b310752a5e9138a9712fd2f564af80a112ee489c4bf8369181e2a5e3708c7c86d30da44bd48d1a44e25fc312806700ca1eec3ac8be686d3257c2db856d014225dc913897f00ae24341b486fd0df6304c416895707be2a8c4708c9b21910f7e03e852a86d315b432f896f0cfe16dc0508057121a2fec316862b0fd61084116852b199e01f4551884b11c222dc8648368814302843c183df106e0f7c32f896f014225ec378867d0c5638bc913897f11a21fac1ac822d075a34840318065244e25fc1d683f90cbe25bc2bc867d08321e0c312806700c2258c44e8a97129a1aec0c5848912a2256c90784451b5e254a54bc57900ae012c024890d009a0ca491e8f692296254a468d22712fe197c4b780a112f61bc433e862b083202e40258049009a16942db85bb0b56257c4b3851f0a7a1514038858308b223444a88c4d01620c1c5bb895287bf197c4b780a112f61bc433e862b0832489c4bf804b009201341ef8bd512ae301c54b85a50b6e16ac4af89670a3e15140388c4d8af202e4024896301622ddc4a9809f018a18246f44a978de2489c54b897e97ab197c4b780a112f615e433e86f10c5638bc913897f125a015c4868165063230c45ea8cf5213a185c2ec91eb06c647e44a990691f56142c60d813b20312f5618c804b009201342d285b70b56257c4b3851f015921f62f3896287bf197c4b780a112f619f43788e2f009601240268f690626443c0c2887d225a16ec1ef487d809a012c0248f69014225ec32f896f0cfa0c4c71186f11c4a443c315922712fe255c43e88d1096e2a5e3f5835905712346050897b0cbe25bc33e83131c46443c378862b00ae243401888cb11a2313421148d1814225ec378865f12de19f41898e23121a015c8878031119618ac39f873d11a2108a43ec6f10cfa015c48691830a1a31c4551878d115a1cfc13f43df925a015c486830b06be40247118a968143489c4bf80a10632354c4ab40a18cbe25bc913897f0c4a02fc33e8bd5014222cc4ab83df0ca64784316887d0c5522ce4158b5287bf2f5432f896f0af2189405f867d02ca456c316862b10fa34f4056d16312c50286913897f0c4a02fc0258049009a3da405080ad0dc21fd4415895702ca456a056c04d009601247b480a10e622f5432f896f0c4a02fc33e862d0c561064056865907be255c43ed15d12c50f7e913897f0c4a02fc41587f906b20f7c41087c1242502b620c804d009601247b4865f12de15e4913897f0c4a02fc3288d3d0a8a01c44b1916312ae20ac8a740a197aa149432f896f0af219f44968057121a195478680ad1c4a18b4315878d0f1e486c0c6850d0a0a092c21188c31196226c54e8863116600c40dc80a1113e09fa056c65f12de19f42bc8f0d0ca61954913897f0c4a02fc4968057121a1b8437a87fd0fea0d644159009219a255c0b28d37219633fc270813d2022219c817889f10fa0b2c0564c4d8cbe25bc33e8655181e1e343c78505049623425eac65f12de19f42bc8bd50e623c34329865512be489c4bf8625017e015c4868c4d0dc21bd43fa87fd10560d644ab81651a6e432c8b483dd20221e2c2dc8616989b197c4b7867d0ca610fc4af80b900ce0184607862b19c6256a5eac95f0cbe25bc33e80b900ce01845ea8c4d12a231e4675862523c531e631280bf12b647846074c4d92be15e403f8c4d0cbe25bc5ea867d0172019c0308c7919d718ac671c41919c531e605c8a9900ce018437086e312e61b5c2038ce297ab15e431280bf1139234632f896f0af201fc88e892d00ae2434712862d031a3cdc79d885102b6479a44ec43f0096012402689630a96103c2068d748cbf02e444e895b11a231e435786ab0cbe33ac913897f0f9a2a6433c8bd51cd933ae44e895b18f2199c6754e6d80ce0184671c581090d2f564bb804b0832310c204897319c6071a32fc6610cbe2f5263cc89d12b6489c4bf87cd00ce0184736875f0ed225dc63c89729cdb2a645de4c798d221b8c31588fd248d234644e895b0c4a19344688c790c4a36c6290842b11e935ce69f8966996b0d645b64c79a44e25fc3b4889d12b6189432688d10f9a02e454c804b006614842158451156a15143379133011e1abc14e81c691eb14f47368544913b35cc4bb850d0d2e2274913897f0f9a31e447a89571aa620ac65a878d0e6220841c883b323c932d6026804b0092489c4bf86250c9a23444158b531ed2354c37086e30ff625cc1ef911291eb489c4bf8c791ae625dc28685770c4a) (ReplayFast.packedGroup 6 0x189e913897f027e075441589570fc642d48ab453fa44e25fc09f81d510560b1c151833103a20bcc0e68957105225dc0508949125a015c29f83592272485439685530afa258c4ad8c350a1a41e4313862908ce11b42208dc300391cb603180610092334229fc1d50c4a02fc3fe86e10a7e189e0ea8625017e0734050894901ce490229fc035027e489c4bf81d5105200dc31280bf0ffa1ca454c853f101e204c290853d0f960d1c20386de8a7f18940ea80bf0ffa14fc3e4851f195e0d4229fc1d50c4a1b8405f81cd2001075609f80a11292012c024804d12f607543c186f1106e14fc7b48627065e3ffc4a64627809a012c024853f1ed204fc0ea8783106e25ec37881cd01422524913897f0c4a019c032806300c2015c48683ad07f20d643f5862d0b4a16dc2dd85bd02f6062c0c6862b12be212c4a6841910ea083c10281a312c6157c313895318de1ae444e857d090d189e17d82d1055201a4042453f827e07543c1883701422524913897f06560f661d68dc686d315f42a042ff883e05ec2978071058907564bb897b027e075454c804b009201343eb87d912e6259c2538e6683ab0bfc0e6806700c207542a9857512b6392c24742ffa44e25fc03380650dc21bac31387b683ab0734913897f0142252402582ff12a61f3c15083bd03aa2534677895106420bac17487d7012a25cc4b181c907b2153a0eac0a1129218940328061006a0754193921e85ff0734913897f027e20b44ab80a112920c0417f87eb0b4a16dc056862b12be106446842ffa44e25fc09f882d12ae0c0416381cd1532012c1af895103aa2534603896f0f9a1d7c5e241d5839a02844a4806500c20cb4687820e839b489c4bf86250cf619fc34b869112de256c4bb87cd0e5a1144780413fa44e25fc09f867b0d22300c17f413fa44e25fc09f897b06d22a5c8e48957244e25fc0ea894d062e02844a4804b0a7e0c844a98c0712de1f5c4b981cd17b9305654c80ad0f95301e0d78c071b31304e04582c2980f06bc32a84e3125a015c4868c068a7f0a7c913897f03aa253418b892d00ae012c48687d712e614fc4a981cd17ba25bc0d786551b32138c603cf3112c52f7654c87cd0ed219e440f843f0bb2152c4b141cd834607341668391222514fe913897f0f9e0ef417488212226068c3988c6283ab07540508949065a2f7418089531a1e14fa5eec0a112920cb40ea806500c60184316817b040a068c29f895305a2025407880e90aa601c40458c7512bd14fe0308065040a068c913897f0f9e31bc1de896f182a20821b4c97b03aa02844a4922712fe24b402b804b009224340268f69187a0da44ab835f19de2534316912d02f606342d285b70b7616f40568c1b0062212c31582a912be232c43a841900e2021429f80690aa6108c4b1912b0a9e4064222895312de0c9c6374369a44e25fc026804b00923da44bd80a112922f74197836912992f76032806319950da60ea8cee827f0da44ad804d009601246038f69027e253431280bf0fea1b84677413f8092301c050894900c601845ee832f064e254c609813f12be02dc8a2413fa44e25fc026804b00923da461e813f12ee255c31280bf0fc624b402b890d0ad63c6463487fb06b244e4154818d00f2313454a86e30de6306c29485a710d531a678c8625006a00dc37087290d863104626c56b125a015c4868079189a33ec2944c4d8a4e18aa620cf190ad6489c02b890d220e14ac2da85a71853217c4304c13a44e25fc026804b00923da461e8625017e01c48a74bdda44e25fc026804b0092301c7b48c3d0c4a02fc5ee8071009a012c024914f1ed12f76026804b0092301c7b480a11292018c0308e2701e602542a98963225615342ec85e7016e489c4bf8c3d027e25dc31280bf0f9e2ffc40f882312ae1cc41c88bdd1e1a1e3c8579206980f189405f8bd586f61fe2585c09512c6148c6b948f58a4647ca2b2c32d0afa022c6ec4369827e25dc913897f0c4a02fc28687f50dc20da44a68cef12a222cc6c5895686d3489c4bf8625017e1fe41ac87f50dc202844a4804b009201341b4895f0aca3da461e862b08321484468d2150a8915961b4895f0c4a02fc3fa86e1014225241968d0f18d10da631280bf23d21fd209fc36912de489c4bf8b0b0d56256c03280670ebe1ee43708c9f0c4a02fc3158c0f0c5a10644af813f0a7a1f2461443698aca15ac2ba895f06d2256a2b2d22712fe327c31280bf00ce01842b2895b0fea1b84315862d083204fc32fc89d090d1596913897f193e189405f87f50dc218ac607841911ea257a17fc8d112ed0756913897f0de2304c4bb40ad8096012402685b70b5648944af40a183aa489c4bf856512f60bfc32f896f014225dc5ea882d0cfe255c620862f0632348c0564bd592f6489c4bf8c131d82234217fc56512f602844bb922712fe24b402b804b0092243402682ff12ae20b4468867b17aa3da40c5818d030a253435b895b0626460c7118c1b153a0ae41ac900897ab489c4bf82ff12ae02844bb882d152f0dbc15c42ff82f6028432f896f0172489c4bf892d00ae0f240b28a970f861f3c4b189531caa0bfc04f80c5186201c45ea895105820b0c19b835903a20f5c1ee8be7049a0e544558863088e409a5eaca970aca25ec913897f0cbe25bc33f87cf12a60bfc4b181d51882301c896862b0b4a)) (q (ReplayFast.packedGroup 6 0x2844b58a990c8607d433d894d04fa31c43c78b8112b52f1620c8525014225ac54c80350fb625cc386864903ea066a0dec0ad12f6013402580491ed215ac6028949152e25dc6cd84190572255c0de80ad12f602844b58a990096253434f827d18e21e3c4ad873117021c344b9873312de1f3446886a70ce20a840e34b818e6202844b58a990c861924353890312de1b646054a979b36106429280a112d62a6438b86430d4a1ac44b7857f23f9242e2b58057121a1a7c13e8d8b18e2078483b9228837b366c20c804d009601247b4856b180a252429280a112d607d4386871712e606f44bb41f5814225ac54c86430c921ad40fd857f241906f66cd84190a4a019c030890b152e25bc0de895303ea15fc2288488952f366c20c852500ce018434291fd1a12325c2bf490b814225ac35a86a912b623f6720896e857320ac1ba82b8815b02b401b80330fc6175c0258049009a23f45c08bc50fb21f5c4b389731a222a6454b8523094e242c3e54bdd8d423bda5e2cbc512ae2e0447e80ad12be16dc0258049009a1f543ec87eb12fe259c1ac85b7014225ac54c856b0a5601c4161817b032e253429187cb11a21f3c4b78953035e1a340ed83cb05992f164ab8b8111fa02b44af85b7014225ac17987eb06b20af40cb831712992e2e050896b00ca01843548bf49703013402580491ed223f4056895f0b6e00dc01987e30bae02844b5804b009201343ea87d70fb225fc4b98967225a1fac4ab83590572148c2538ba5121720342cd48fd815a257c2db803700661f8c2eb8a990096012402687c90ad61f643eb89670a5225cc2538419113a105a43fc44508ce181c604450981160cb4160413f86b21faa056c521014225ac21980ad153221fc29e8545027e065c04586470d6a160a09fc0a112d610cc290887f0a8a14f44b1813f12de02b4025804900660134047857d01ce256c22b868b088a23f43598977209a25cc485850891fb04fc4b780ad00ca01846c6820c90ff02844b58433015a2a6443f86b50c8e35a42d287e30faa44b43f5897f12ae0d6469182b890ff175409f80a112d6013422b890b180104fe05680a112d61f8c47e895b1a221f34219852115f62b1409f887e95f701340258049014225ac6ac8f6915321aa4323817b0a7a15142c18071037a2bec4a9413f8ebe04fc34e897696170ca415e4afb85f60aaa47ec0ad014225ac354845123a502b6050896b129a02b4346896f0d3e25dc5c08c0091a31f343e5472d872e45d229fc22d0452076a0eac849129102b6056896f129a07544a980a112d6012c024804d0fae1f6462a897312ce10fc48541d5817e07363e78d10815b02b43e880bf814225ac0258049009a1f5c3ec897312ce147c1508ba4815b02844b587e30096012402687d512fe1f3409f80ad0fd61f5c3ec897312ce147c5d280bf053e255c1af8f68815b1f8c4a9894d0faa25fc09f87cd014225ac54c804b0092013405687cb038e19c433c86a50d4e10fc3f4897712b615d42868c7108d60a7c0ec91391ed104fe050896b006a00dc39887690ebe1cac4bb8f6323a21e3205fc7cd00960eb40e3882715f644da050d22712fe04fc4a987cf15323384024804b009a02844a4853f00c6018405f80f30aa6073205fd22712fe01340258049017e04fc4a987cf0a7e02844a48a9900c6018415087cb194a075428f80f112ce258c04a85318abe34fa0eac531194902fe0ea837b017d189e0338061012a034c65e854e839b2c2c07440bf83aa04fc4a9829d0a7e073431280bf247104fe29f81d50c4a00d4313813f12a20dec14f819d057904fe913897f027e075441589570c4e253418082c70a7e02844a4806300c201240c582ab00e202dc0744627a44e25fc09f81d51056255c180872d03460b3429f81d511a225441bd829f0c4e0af2468d22712fe04fc0ea882b12ae0e541c9872d03460c0429f81cd105225dc31280bf01422524496806300c2015c48682d1012a03a4038910705520d641ae83cb1d2638c2396c53f0c4a01940308035040a0684313c17b039a075431280bf06f648da29fc2f3039a489c4bf813f03aa20ac4ab882912ee02844a4892d00ae012c024890d009a14fc4a987cf06420c9c15083bd1ed225340c5827d1fe2076c4b981a305e2025406880db12c6157c69f89671f6e257c6558d790a9e17642f38079104e1da44b78f2b035240ba29fc2f3039a489c4bf813f03aa20ac4ab882912ee189405f80a1129224b402b8035006e14fc4a8832d06f625343fe827d0dc21ca43ca878f18e21b0c26d850b187e189c92a8863035e213c00f81de8c4f489c4bf813f03aa20ac4ab882912ee09f43f181cd00ae24341c981ab07aa41ec87e88468a7f0b1c17981cd244e25fc09f81d51056255c41489770fc6019c03082a30662074429f895f1e32189c396895b11a21abc4b788fd189a18ac62084190e662d9e5b3848691fb489c4bf813f03aa20ac4ab8f19105225dc3f180a1129224b4031806100ae243437186f30dea310442d807100f203ac04a82d1036a2102468c06700c246da396c56b027e489c4bf81d5105225dc0e680a100ae243420f850d08da303c7e6801c8c4f489c4bf813f03aa20ac4ab81cd05e63c642b582c705460cc40e8882912ee1f8c0508057121a23f43618c41189a1bcc37a8aa310a200743138b8b12b5) (ReplayFast.packedGroup 6 0x440c2a74bed853a0afc174835907220f52537c29d05820b0c1908359120a25223c0c96312be02fc4ad806700c601843c087cf12fe308c2f28ddb0b02152c04a8321087e2fb23c0c95f053a29bc190878094df257c05f895b00ce018c0308a6f11ea152c655843f012a2fb62448fef01d129be4af8781929205943c048fd814225ac54c80ad0b6e1b848fa8d9a8f032a640258049009a23d430885a71a66259a234c35f03eb0bd415340bf92c623f44bd8d110f022f14050896b00ce01945378bed0f6e1a944b784450cb215d453788fd12f602fc4ab80a112d61e040328bc500ce2fb43db86b3129a1a944b7831703ea10642228467151a11a428180ad096a1e0c12a81af03ae254c3e783bd20fe36cc861815d02720f6a5f6cc7f0f0129be3c08bc500ce019433d868b17da1eda47ec781178a07d420c857511fa25fc63e85a523aa29ba47ec781178a11646168b8712c6475447e4c2d814225ac3c0804b009201347b48c2d0d4a25bc6208962986706bc8ba4c2d814225ac3c08bc5153219140bd8963017e255c3c0830d178a07d422c81a50afe14dc4a8cc8b054d21f61ac91388f0325443c0887d017e30b48ea88350fe930b64bd87811a212f7641a87f692a31e044bf845912c623f62bf81a48f0325dc34e857510fa1e044b988fd12de14340fa84191866119a47ec1f50ed229e23c0c87d12ee1e044bd88fd17ba1ff247ec97710fa1a7447e86e70dd215d4050896b017e255c28681f508322a640258049009a0d644a8896f0f9a30b44a686a90c8a407c0bd8f692272254c0e18dc908cd30b64968057121a09f480e831707ba1ce439b8b7582ba312a4a8ce4112c523f64bb850d11fa2b844b748fd92ee07d42028963017e255c28680a112d623f46c5920890fb25dc43e80a112d610cc0fa48fd8d3a143454c8e4112de1f34685866e90fb1a742ba8b8112e602844b581f50c76143422c896316ea23f23c0c6e5015902fe0fa80a112d610cc05f897b0aea07d420c90e912bd02fe43e897f18de25fc05f89510f0225dc689838522111e0605f89510aea14343c08c2d014225ac1c28f79184d1e062d2912f12c502fe05f897b10fa25fc637878118ea25da3c0c97b014225ac03380650096013441787b90f7a1a943c08375163531d64bd887d12fe31bc0fa8c2722aa15d434e81f508321434236897b10fa25fc1e4892d00ae1e4c4b185e50be6153440486151f1e030412681391f0d31be3708bc5170225dc4b9850d0d3a3bd243ec0a112d615d40fa84191532350c6018b1f178a18ec43e89770e621434233843f170225cc3998c1992de1f343374c038b4a258c8ea91ca97bb47544af85a503ea10646af487d8dc22f146398976817f019c03280ad0dc2344405f8977105a345a05fc0ad0dc207d4372897322aa02b405f87e51a0502fe05686e512e61a7437c86f70a1a15d40fa84190f2621f41b385bd21de185c4af810d05520bec4a987cf017d21f634e850d0aea07d420c846709c224b402b890d18362f7443e886297bb10fc34e80a112d62a64139824b129a19544b786a90f9a456257dc07305552b1618690fe83eb07d44b1455d80360c540f041f5953202844b581f50c862f144bb850d170225cc562896f0aba116434e8b75183200d401b8a99014225ac3218bc517021cac8ea86470f9a14842a287cb05662bec7724b75978a25dc01a803717021cac3708a9900960124026857f16ea25fc3e6878d0e6219bc21f854b081e10342ec85db103e3e8c4b34ac583ea02844b58a990c862f145c089771c8225ca47ac04b009201342ed88f512cd07d64b1867b08b202844b581f50d521a944bb8bdd0c7a2b144b98c0312fe06942bf85831ece32cc045915e980702844b58a990f9a1da436c86d712060a7c2098ba4958b253401a819b12c62a640258049009a2b1437486e70dca25ec3ed897f0f9a300c2ed8967187b148c8f84c038a1a15744968057121a340c7c786150b4a306c459895702ba407439c873710c52b160568ac512f52f7633d81f5014225ac354894d0d4a25dc4b18a99006a00dc32486e1170225cc3958c0312a22b16286878d1b162f74398895712fe22cc41587cd158a207a601c50d0aba24b402b83110f1a1cc439a87390e6e25fc6c587cd12ae20ac410881f07220ecc2ec89531f1e185456682cf02663e1a0fac9630cf602844b58a9912de300c4bb81f5209a25cc3248b81814225ac370870d170107d660184590d7e25bc4b1855d014225ac0cb81e903f607d46378c3d12fd31be026804b00923da417d8c6883eb258c2ae867b12de111460189770a1a02844b584590d7e065c2358e4112e607ec0f4863d02f631044bf81f518d3254c626c7cf05420ef417441f5809a012c0248f6900ca018c89c8359055607d44bd835f12ae0eb41fc41f5814225ac7bc85a50baa171c30b81f501862522601c96312de111433d80a112d61acc601895318aa2532601cbc5014225ac3598a991806258c4b78c4112fe012c024804d189a259c631c5db1c7131363e78a990a462cfa620c55d187b17946044c078bca1542601c0351803066c3244bc5814225ac3708717170302b44bd4a97814225ac1ba8f78837b013402580491ed215ac29280a112d602b44bd8c051b36252420c8a9712ee2f144bf82b9037a255c5c0870d12e6148c3ef89669703))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc410481a322ea0f3c3ca87910d0a1cc460c490b806e368490383dc80af01340258049039a3da401b82f5186a3c64496806500c2015c48682a706b6242c77f894d0412068c8ba8393079a368453d4641809a012c02481cd1ed202844b5817b0c8225420dec04d009601240e68f6912a600dc17a83d90aa602fc4ad8b8b12be258c61a8f19014225ac54c892d00ce018402b890d0c8e190c244817b0dc22f1421f82a7037a25dc2a5835b0b6a3bfc2f18609240e29ec1c983da971700dc026804b009207347b4895305ea0f642a980ad12f602fc4ad80a112d62a6421c91d323aa191c21f817b1a7a3ef41554957806e07344a4804d009601247b4895305ea0f642a980a112d62a6403f8cdd02f6324c32343d9814225ac05f895b00ce0184216848e857300dc026804b009207347b4895f0ad60f24198852d241a419201bc957009a012c02481cd1ed202fc4ad80a112d62a6401a80370572253435a83d912be10e458e91d30afa309c3238553087e25245e28b8102f60c4c4b9872b23aa1f6c69e897f0a8a20ac0388baa87b302844b580bf12b60ae44a686b512ae01340258049039a3da4032806107b225ec601897717160bcc17d8d53041a254c4bf81a3038634346de896e9717255c050896b017e256c15c894d0d6a0f644bd856b009a012c02481cd1ed22a640328061171616945ff817b041e191c19784190cae25225ffc04d009601240e68f69014225ac15383590ff23de44158c82971702844b580bf12b61ad41ec897b180625dc0328061181a254c5c583231a1a25bc5ff820d12fe068c6de4c0d814225ac05f895b0d6a15ac026804b009207347b48a9900ca0184606817b041e191c19784191afa2522606c04d009601240e68f69017e256c032806318960aac153894900e20d641978e27196e0fe244ec1cf04190f662db8037006614943f185d70ad602844b580bf12b61ad40338061113a303215cc3d9057202b44bd4c4b809a012c02481cd19ba3da2056c0ad0dc2309c4af85b70ad602844b58a99188334d43214c27817e256c050896b15322dea15cc3d912ae300c15c8976982b07342d281bd12c5300e0338065178a20bc3de42b992ae0ae44bf837507b2305461380a112d602fc4ad8a9917023de43218f63180530563c1897f07b207440e680a112d62a64025804d0efe1f6c4b98b811f2d0f66026804b03a202fc4ad80a112d61ac435383d912fe06963bf8963014225ac05f895b039a2a643ed81a512e611f45c08e4c8c4f178c2a543d9814225ac05f895b0d6225dc026804b009207347b483110d4e25bc4ab83d9182a189c4a94c15814225ac05f895b0096012435381d107661f3c19282a1039202c41784a6f887215121ecc0a112d602fc4ad86a703a2255c02581c907b231a4050896b017e256c3588977009a012c02481cd1ed20c44353896f0c4f19ec4968057035e0b4416681391c2e336a1ecc0a112d602fc4ad86b112ee1a9c4b7867b12fe1cec1ec83a718290f66032806307f2388420041d58b6e333a0e6c1cd07b225340ea831712ad07560e681d507b3073417980bf12b602844b5806500c2065c35a820e83ab2534182920f12a507364b181cd12ae189c050896b017e256c53786a712de1ad44a6920f12a606bc1ec832b03a9305666d8952952f0c741d982e894df02844b580bf12b61a9c358897f14de1f6c3ea897312f6475454b4a6f92de25dc4bf873b00ca018c4b185e5034a1f54404858112f60e44195838507f1189e05f895b014225ac313897f085a02844b58a9914de190a313c1cd12ae02844b580bf12b62a64033806500c6018401a80370c4e123c3218bc517021cac459838523aa20ac2c0832b0805189e4b181cd12ae3054459862712f53056050896b017e256c21c8c03883200cc01b8c030bad23d603882be839b258c0e68953014225ac05f895b153223d460a897b015a1f54370897f0f9a25bc313867b0d6a1ac44a6897704fa06bc0ed817b0c92106421c895f185b16dc6cd4c1591ea1f0c8e48c15185a257c62084191b3614b42d2807118be02844b58641170d3106050896b1532190c3238bc51702065c4bb8973129a1f6c13e869f12fe2fb43e6896e985b305447a87c1039a254c8e480a112d602fc4ad8439163a47542a2857d00e2252447ec165222d23d647e897b182a472405f895b00ce01846168489087e23d42a54c2d814225ac611c0bf085a256a60ac1cd12a602844b580bf12b62a6433d86b50d621a9c4a6897712de09f40d781db17da05ec32484190872257c6cd8c0b8b4a2e1a47ec1cd12a602844b580bf12b62a6405686e10c4e19ec35a86b10d4e25344bb896f04fa06bc0ed817b053e30548e686488c4f02b437080bf12b602844b58a990c8623f421c895e839b472414e8627039a2a643c0c5210f950736050896b017e256c21c87cf12fe07344bd878114df2e046134781814225ac05f895b1532190c3588c0a8c4f1e044bd81cd015a1b844af85b7014225ac54c896311fa14a43138f248f03257c050896b017e256c54c87810cf61ad435886a7129a25dc4b7827d17da302c3138a6f1fde1922605c3c90f9e0dec5ee4bed8dc22e04605878e8c4f258c050896b017e256c353896f0d6a2534358897704fa0a74025863f0392308c19091a50c4e2fb2611c963129216047ea8d270722) (ReplayFast.packedGroup 6 0xb0a7c3c9c5142226b44c9856514013dc611891de9d5f08b485b403380663aba7b4c03323293d9e01991989e7f00cc8ce4f3780664682792c03323192c160198b049e0f00cc8154efb806640b25a4c03316913bde0199034971300cc5c44eb780663ada77ac03320252f0e0198bc29b6b00cc6da4ef380663cfa75ac0331d6939fe0198e7e9d6300cc7584ed980663b6273ec0331cf92aee0198aba9b4b00cc6d2472780661c9a6d4c0331b512aae0198aaa81ab00cc06a4c6d806631b25fbc03317ed2de60198b78968b00cc5a24be380662f8a596c03316592fa60198be8955f00cc5574afd80662bf257bc03315ed2bfe0198afe804b00cc01240278066009a57cc03315f100fe019803e951700cc5454aad80662ab2777c2a7055618bc08984b910b53b2e33f818d0c5a08c41534ec18d561d84754c4530ce53a4e33f862a9d0f1c1c36d4e6d806617242e2803e9cbb022c092812722fa1f242a04d518ac63542726c241034138c618590089c4700cc81687f71c43090c1614dc987b22a8a6e3c82112be0bc2395c0331b4a1caa6e1c7c5099e13442a24dbd8066065c80f8647099e46726d8c7bf0f8233826d5c033233d368e122824305893636043832b1cb935fe2af852b0c223d6408680bb02ce020c438888a9afb183c7e08fe69af71f644d44d7580662a2c36c4aef8066148c01f8aaf15dd25be01987d105da19d44b786709ae70efc1a78265104d080e0a982029ad3110c281846a9ac31f0c3e386751cbe09a40e34d53872e20226a1c5231a7b348c5288d258fb228ca691c7d50fba28c2671ca4d0faa293a367c03319d6169467d8d110dc21c3438387f315161c54090812b0ba20a7c671835505861b3c366817b033a0ca419681e503f6348c6928a911a4f293c3ee8a2e9a4b283c4f68a29147a368c4c84d238e0e1c343708d2314ae1f343384d238c5a27b451489911a43349450e4d1799ea2642689ce430ca934461bd87f69a1b09ec7e94d0b8602355267dc0330b9617348168b8899d700cc8c587f499c700cc1bd8b890ff204ac15f4ce1806610e47a686430c8e395c2688243007d33460d790309997128c1114cb78eea209a659c7db139932be37289c6994b1a943384c9f8fba273264bc56f0d2e35ea649c6a70ce1322e080835492c71adc4b14c83860e26da63fc7df138d31e60c781b91136224263ac1af036a063a637c36104f60f52634c363242e1faa625cc1b20d2218a613c0230b01308e3eb89c698331d9440f4c15850e1ee2606c7db138d300e34b862a980313a47b64bff8faa27325f6c15d1f552f760e2867097af09041a74681888a1a043294bc58aaa176c3074bab8072175a349c693083e15a46b04b8b8d0219f45024b81942227144f791ef13252da64e4916b13892c7626485d6953313a425f8518952b101c2d1859b024213342eb497f837e0ba24bdc26b0ef525de17a8acc92e71b8436b8e5a92df053c57c496b8046083a4b1c0230419257e13480488dff0a9437f495b861e3f7a320c6230c81255e17c8acc92a719f471747798dde40da33bc033023a00fa339c6770ce51dde3bb80530ef11bfe00586fe92a33ae4754494d8d2631ca4a4c00d224524b60068a94921b1a3466d490b802e40ba42bc7051f85197e00a8eee8c83125c8d845d580b63e1a238c9231de50f66184885685731a5478341cd8ad23bea0dec683120106963518e86817f1a0c7b840ad8ec6461a050c0172019019e3b4913280c70c8c83340618542405202bc61d1d95015624584eb091d01365eb8048809700cc3b98afd006e19d2024c03300a900de0198b68806b285c5288ddb144900ce01b83c9039a02fc4ad80a112d62a64019867b0d6a1ac4353894d1d3625dc4b7827d17da00d44a981af03b605ec3248419087211f415c403580ae25fc01b80a112d602fc4ad80330cf61ac44bb86a712de1ad44a6827d009a012c02481cd1ed22fb43e78035129224141de835906be25ec6bf87fc806b00dc050896b017e256c019867b0d6225dc353896f0d6a253413e81cd17da2a6401a806112be10e46004061814225ac05f895b006600dc33d86b112ee1a9c4b786b5129a09f40e68bed153200d4030847d180101864b18525014225ac05f895b0066157c02b897f0f9e00dc0e686b112ee1ad4353896f129a018c030920d00ce01c4075809505b632ac2a7907f1a4e1cc420c901d0c0e14a2033c963017e256c2af806700c214b429584190b4a197a02bc0a112d602fc4ad80330d621a9c35a804d00961ffc0d24033806e01340258049039a3da41868057017e256c050896b153200cc4af8b1d23a6309c2a9843f170225cc3ed8d3d12fe0a84032c7cf0f9500ce0de80ad12f602844b58a99006625dc5e28643083219042d28d9b12c500ce026804b009207347b48065054e1e0c01980ad12f600dc1ac805707921f3c41a8bdd0ff21b8460a403380ae012c1508a99015a25ec3e58359014225ac01a80330a4617546d58f79044506f605f895b014225ac54c8bce80cb2a64050896b02f6308c3234057815a25ec01b83c9009a012c02481cd1ed202fc4ad80a112d62a64032806300c2254c17a83d90aa62e2c4af8f1912ae02e44b18c35037a1064238852d1b3601c42d285b50c8219143708bc5170225dc4b987db12fe015c152890b0c121834655809501d2)) (q (ReplayFast.packedGroup 6 0x54c993534d947e26bc56589dca697297c98ac7db26294a1e9439284a63b0a7c98e5349944e4d1e3ea8a24a68b0d2c2d1534393ba1b944ef5341899a0a7c99a8f370bae2c141f38834a67f2abc1be8ef2a67b1f5c4f8533b860a2b2a59fc7cf167d4ce63ed8a18a66f0b0c15e832101214cd6095812d05854cce18f9304a5a70a7496953318ae615644c64be390562f8a997c32105794cb686182bea657070c33c53298abe2892993c14b080e168a992c529141d4c8e50b8d9b14494c766d582c2a5bf4b7c203931d23624c7a990c4fb00914c7e36b86db0f8a0d2c2d0531d8b36167c3e2834b0db94c6e15489cca6330a8429184310f960b7479b5317949628245278a451c82289a6b7ca09136a29145138d6f13354c5650189af147e28846b78994a6274ab452853118a3a13f2987d0c305853d4e2fc80489adf11146b7490f9ea6243a986ca4b0dca293a985ca1314164c264fc8a111c82285216dc0eb05b603ca983c7db13e140ce0d79032a60b0a74160530385f60aa2980c9e305f62732976c32d057d11ee23d84c70a2d4b7e20392df0a464bb297ec7db140628fc71c8a209fbf3f7c4ca52dfa5fa4b7c97352ff835e2a7a97ec407077e148c2d0833f0ffa4b9a97dcf191df14be616789e2a5ef0a745ec52df880e4b7c0248af58bf22bd297aca030ade284a979c47b098e10f2978c9ed06be270a977c27d13d9396e72d8a3b14921b8c52652ed8ffa0cfc2d052eb947a292c6218a4ea5d31f6c51b52e7a55e4aaa972c26b04c61b62971c9b5139a0c444da8a451596278a970c56b14314b7e0a9814b0b3d4b7623e8540a5b703bc078812301254b66399890ca5af28544e48657132d455e3e783b322ad4b5659687fca5a7430c968c31d05794b3e5018c0914414b362db8a0ea59718bc73589c72593062c4d752a98faa4aa21f2c3e707ca1ee2963c32b22f94b1652890e914314b0e3ed89f1138e33fc4ca52bba5762732960c7d514854afe3178a3aa57b33a44d752bb936a33a451e52b994a2179451252b78bca287295ac5e5143d4ace52785e514454ac6520844514094a9e9538a26a55f1f54956c7d714954aae52892a98fb62922953cc2d143139be7379284a54b26c451c8fff13914a8e14782469cdf1f5473752a18ffa1fd41ba8834a53f29345248c9114754a763e987caa5370af4161832d01214a665078a131886285294bd08713494a5650e8a2318862882949c99518862642948d2910aaa15844c55291941615b44c6528f949a28945038a431c822922946c9e913e627944f78e4113e14a2e4e289bf1392271c72089baa5134a1472d92878fae18ac51b4b6b8f9a2daa942ca4d1492310c51d52839392271c62189c2a5030dfc01f527f8a423d3293ece43059949ee01f849f1cf949e614f86d90e120354645cdab191549de0a7814906ad49d60a480b6a4e719fc32a52718d622dea6ebc5231bad49be0cb8329058949b60ad861102760322935c1ad24d31d2432a5267852a1ab410650d5955e0e1c2e688c1074e040c1fd90d507fd3cc61c5871f0fed317e14f8c5e962b06bc32a84e31e620b441668bb1089204e458a52658a3e498e20385a0a4c3171c28f8ef30fea2d2408f81290b42497e2038544a4bb1d6c3ae8048a4b71ee43d9825904661acc14b52598852122425f8416a20f00fc8619106a4af1f1c16052558c3219bc33c86a9038d494e0c982c4a153058c0b290a8a4a322ac13f524f917e0e92925c10d0ba92fb65f683daa48f19e433986190d81490630c86a90ce148f618b8ee0a473101c244523790521c72914c6eb19dd3fc630c8ff0a44f18643538ce0a44b27ec90bc50d203948560a682a106ae080c11b8222a41f0d741ee520d963e1fe41c48b48a4130c9417351118ece4442903c1bf05e147f60c28a9ca3eb0f0c8f9c3c5009147a62a18e57011d479e0df82e6a3cb1514069853c950b1abc2288a849d531abc75451e38ae63fe2754c7731d5147861e291df815e0b9a8eac35f07ad29d630c8a74a3a72c4c42d51d1864643ba8e6c3a706a1472e74083fea3932cb43fd51b182a613ec8d0c26b009109de757827703c10ebe1d883af0091467e3108678a33b01d44a451998eda1dac0245195912a216a8c6c29d063e36ea8c5c5a719e9461e14e831f21dd45ae30e8dbca2d3218c8b1c84f00414586106820b04760a6a8afc76f104d25fe14e831f12fd457650387d7140535c618d8d70a2b708ec14c51598ee61dd40245157906e207a8a7c56b1911452e014857f01dd44de12d82989fd741dc7f55133864a2dc2891cd47104243fe3b280488fe71fcc87f5107810e0afa881c37b170e43fe15f808716f143be0e187d105d943263d787a5048d430e1c18381007d42d685a859ca16f147c5fc90b58b36040424f803e96030df4580509ba0fe261c1808984a0ff0c6418389cea0f3265418c89f08e3b2fdc38e90678fee1fd42e78efaa0cb2d4c12184d10e5140d63718a20a06309f47ea502f8ff21fd438ec71d1df540b60128486a0571f6c51050278eea208280fcb490ff940561aa901382960412806c7c9011a0b0a800c37306e200fa7f8c6a7009914ce3e28649087614cc7f7c7fd1fcf0dfc7e9c37d007d3f363fc87f506fe2d227e1c8291f2e2fdc7dec37d1b493ede3ec8a1a9f471f7c5104f9790523c927c7c2bd19e6) (ReplayFast.packedGroup 6 0x3f4c0498e6b081643947c4840505b6106443f85f900923e5c9ec87cd0eea46049b4867920761b040cf826104b6071423e847f08524a0c9ee803ea7b33e5c35c86bb085200fc1be82830ff620449db487f9ac621fc95053bb8dc61cd44a653a98fb6354c4f8487f880e148c2d081011ac639ac5c3840b21ca106433d887f0d5a1ff41ac92bb0a464d5c3ed93c0a50b26f40c589a49fa71ff42178fd290ff101c20590e5083219ec9428429085e176497e8a0910fe2912942c4070a46168408093bb1ac539ae21893ba9ac7101c20590e50a4616840808f89080a19ec9ec85f9009211ec6b18e6b250a10ac35c86c1259b1f349b44e6b8a46101c2d08101081643949ec8f890bf2012423d8d63080a0b6c20c867b25261d9c81d8e6b0d561ab43e68679034609840e29275275223442bf802914be0a7c04980eb1d364b3487453a98d5a2d1c20385230b420404205842f007e0cfc1a188d0a5af3a6c966d3c325ad0cfe19f90c89cd7358c2ec840b083219ec9f18a53275205ec9f0842926be4b3473592f4a7c31d9c01f821b050e1ee49f08246a7c7358c3b3840b085610bc35e803f05061ee49db93e1901a0d0c3e553dba5be3a243eb93889ac7102c20284190c7e10b42198431007e086c9ed8d6311a21f343ba86a90686491c9efc25b048d358e33d8d62a7bb0d6412353db843618fc3b382870f72091c406834327954f66203840b21ca4b9a9ebcdab069d0cfe19f834ea7ab0dc49c8c21b27214f4e8208986a5eb280c51f8a2125ea30229dbc21b276e091a534ca6927a30c0418289a0a79f13b427d87b8a1cb148c7c490e5279b4dbc0244ed58dc63b529e5c6370f951b563e385970da94f2614b87b8a59f4b3c51f53619812289a95ed2bb0fb628dc95e89c6a64f26b43a289aea507294c94152d793b228744248990a5271d9c4169326a50749d494180eb25ae4d845fe9292a78f166c2ce84c1020200fa9e2c9dd072e27c29ddd3bb007d4d8e35586ad26c54f0e317862b0dd64d029e0ca37138e26bc4ee818b22714efe5018c71148d4ef627b84fb0cf14eee1be87fca773277c843899ea76f07a41365341a68226ca944c41925114ed651d89b327673ffc4e54e8f9d1e28929cfd39f1429358e5298d62a6ff4dfc4ea53b1853e0dbc96353af8586039c15e53ad8b6e284a9d5c7d514754ea631792cd94a628ec9669324a74f1f5c51f51ed853e0dbc80791eca74b1d6493d477f8dae4dbc3bf4d63a1d21f5c6b1460180a618029d1c1c505d13b569588a228ad33b544fd856914154e869ce8a10a6fb4df4512539f8b6e29329cec5b714854e6e057804890ff28642b58a2710fe366a9ccc13914f5034617480d105e143a652490e914252c2e8618b0aa72f01c41615395949e292c52289b525b2278a657ccaf139143ee87d81ff07fd4e4e0448540a1cb1294872421d843a4e461428246a1c71294871538f939a0c344fb4f219e4227ca9c6c29d063e0af29c5ca1f1946264a9c4ca21194626529c3c79304561e328eec9ef23ba26b29c2ca25151a281a6b1ca4d148628946b18a06a70727444ef89db13ba39044ea53818eb220926e4cdc914f538b608f8e2ca6ff274460489daa27b04a489e537d8b6e282a68dcd1b0b354dee1fd83ff065e373a8cad195031d4de629681150a514bbe97789aaa6ef02944855375944e28644f1904113354dce19b8b54a6c34d84507537193b2277462189dea6df1b5c13286dca6db0bec1898984a607276498189c29c571f34715536b809206fc17482f1064e02c29b4c775038219e2942ce5b08324a64942862b25994d9e0c982bca6cb26642a6809f13c14d8e20386bd0eae33329afca251486302450353538f921f0417882e9064239929a5ca0714862a345124e8993b23a2431553418316272a993c28d0f714c662fc85fb00914b7e51d8a07148628942228d9894f329e439d8735147d29e65208745148d0cfe14f819e85b74b7c26685a50832148c203840514f24c9c19f863f085a10cc9a98aaf0b9a0df4779935f00920b6c28e9319268220d404983a707d60f9c52f80b70afe03b42948e1d26614c667a9881309f90b6e2918a79264e0cfc31f92df26a62abc1be935f0b9a10cc216840b0b4a106433d86b30d4a2fa463d8029078e05c498c857f01260b6c9a59330a6a70cfc219852314f24c9c20392df099a4d4a9afc26304ba091a9a9c5230bae04049a985a2a643168c09085d6867f148c53c9327080a101c96f84cd067e4d8c2e3842b0a3a1ae49af92e694f3102c20385230dba4b9453c834b0b46054c9905363a5be0cfc2d2841925314d866218a12a5334a646cd9294a6bf0efc02485f90ee613f29a9d2e71ea70efc7a9433f8816101c96f93531cda4d6419f535d8b8e4b9a9adc9d905f6270a19fd2df26a6171c20c8407080a39b42158523264e0cfc9735357854233b219fc5230cf60efc1d6935100921ec43d684ed16d6168c35e834b067e091c0bd8193257e18bc4f68ac513854d4e205840725be4d4c557935726b3087c36e5357a5be4bcc20284070b4a10649a88a531c8b14a47225353880e101497993510a464d4c2d1834b15364b9a998ca19266214a29aac4fd00914d4e203840525e64d44205815325ce4b9453c875b00914d461df83c1009217e43b284fc9a5728f45278d2b14a14d3e2f28a20a64f))) (q (q (ReplayFast.packedGroup 6 0x2acc9fe8e7926994ff69ec839125c64fee1dd83b900914d36495897d09aa128427e843f0cb2289c32f85e718114bf69f692fc98ef1acc9e5819f0c924fe45f48e9b1206066c12087fd18ee41542c5858f1cf2012416d83b907224d329fccb8703322aba63bc19f279619245f486b10d6619ec0cd82410ffa3bcc3d6879d0336090474d890318ee4f641c893f90b260d54150934ca7f30e4474d83f507724d363ed934ca7b3066c120823b12060d3c16d82a102064f6263bc4a109fa10fc97e92b518ee4d3a9fbc7db147d1dfe291877ea7eb36ac1a853cba5ce4f2c0cf8d430c361dfe25384170dae13e43bf53f39cda15129f8ce6d0ad14fbe291859d0b36040424d803ea7cb29246848a4ca7bf147c7368545228e14f29ecc1cb04da01225c0cb8114854f2e0cf86b30d624b9c9e58a4514124f642ec8e39144d4f6630d90e70eba01249ec829f0c9206649ef53d98c36439c3ae804902064f6416d8648a7b30e441dd92e285b7240c16d819aa7974f2c35893d8a20f0cac88353d98bb2297c3ea935ea7974b9c30d819f279619240cc829f27b24f7e2918103174a42d42d187d3093e0eec7b353d98c361d748738048a7974b9c35886b3033e19ec30d864912061b643989060a6971f241ab50618faa4d2a3aec75d20c12f5e5eb819aa1cf12948735209874e4822941c3a925054d8e18d8998a66314f42a2808b0b054c562e2931ca5e70944736525b82fa06a40bc5027894201225d5c03d175534e66d3925a9867168c2618dab177f2d841aa8263044519764d789dd035e409a31fca43136627d44f08c33139511ee120838e85b709041a9419f85b62b1c23d819f0f9a209c2038773196e0fd629180490206168a0cfc19f1a72171c5578ac7099a169420c83f5080e102c21e93590d564a621fac2db033e34e45578bbf06fa171c2e68ac708f613342d284190c6e18fc35286a70d523bcc9ab851d080e20d42d19359080a4f648f681030092024c27e865d27960d3412383f5261649d48a587db26614af650490bd149d39be0d38f269a73101c9ef819f1a7239b420c92bd081619ec9ac8e6ea57b2b1c69c936325cd34e621993de958f34e45638407033e4f94557840b0b4a106495e837d26b231ec94c52bd9a722b1c203819f0a4611ec9f285a3155e4bcc205840505b60df49ac8103257a1aec3bb84fd00920a0c9db52bd9a722b1c203819f099a148c23d93e50b46040c2058aaf26b20df421e92f3080a0b6c20c867b0d6e4c5458292bca7db1f6c9a753158f3a4c5419f53eb9df64cda9ebc9a7143e336c4ea4bbf8f9216441284ac7885a4f940cf8aaf06fa4f5c5df863f0c6e34e423d84cd0b4a0b6c20c867b080e147429184050b46040c56387c3069a209c123873104de294c9f5852914292b1e1be8ac7262a0d3a9f5c5290f264fa628689f8a7cb34e49efc47b033e1334203852326414c2e9858a20a7af2efc31f863708f6067c26693d7155e17341be8ef3106a4e4421684070a3a4d6429184050eee168c27e90c9820601225dfc47b033e133416d86b32192101c86e84050f9e3d9c9ef81cb0242040c024803f0ece0a1c5df50c98c7e11ec0cf84cd080e148c20285a30242040c01f93d706fa3bcc3d6879d262a43229ebc19f099a101c23d85230b46048431b803f26b24b9a9aac9a5035e274a985cd9b14254b7e98e829f046a4f5a69cc4331a720b6c23d930b033e13342198405080e4f7c736842b0d7a0a4429b90dd0f9e147c2d192750f861efc2e3853b083219ec9ac810326aa01243b3821b276e09b41bb81a303de07c40778a5b25be3a243eb82d11442027c4ca53df8eca20943d684fca7b715d45015355852240049bd834f0f5a1e7498ac21b26a94c2e0cf85c71cda4b9c205840726b14b5e11b86dc9adf40041a94c15934a284c5079087137911ee0cf92d708f64f942d28419253211ec0cf93db155e4b5c9f2840b080a17642d282db083218fc2168c150bf217ec0248d6f0f9a1dd47c086790fe209849ef4d6fa616366c5118d0313f53056216819f27b64b5c23d93e5080a133416d841914a62abc2c785a51ece0df41288aed1de60a849f1883524aa1afc29480b495db0df4576447b88f6067c9ed85cd155e4b5c9f2858f099a0b6c6b7447b833e4f6c55785f90bf620a423d80490ece30526b7c4190cf635bc21e86b726294f9e14e9336a62b0df45b092bc9adf294c20c867b085a1acc3528be90afe40ec014837d04a22d841508093066203cc98a8d6ea7b74b5c9f2819f0b4a106452993230fae43a29b4c0eb066d4b5e0cf85c7086610ac9f2840b080a163c26682db083219ec7b392d70d721b04737936926314b5e16d819f0b1e39b412882a1053e171c219853b0b9214dc21593e50bb2106433d8a5f1cc24f9c2fc931908f61d9c9498287043640ec136835303460d6496b86ad03de07c407993daa5af00a49e080eb25ad4f9e0cf85c725ce4f96205819f0b1a106454d90e326de01249f28a530bf6169410f8aaf258a1f5499153e5833e2a6c10f8e6ca7c713ec3be53e18b6e274a9eec34f04b20fea7efc9af138e3f7c50953d98c7e10c49c8d001272200fa941c28d07fd067e2038523033e166a813ca03135e35c44ca4f818f9a409a735c9d31092262a6b1c7d11f0121fe4f1847f9946266a0cfc4070a4616840808d63170e) (ReplayFast.packedGroup 6 0x454e0b285792466185c2588e9290031c1c400805f00b601742b58be90c2e25542d29152900319eca0a940908b217942f485eb10ce2c4c2248800a83b1f544d9541b8a1e185aa0cc5e513d1505e3ea92b89213188c4845415835a1d3432a541387220a7c6d5834f06a2087c0ce8677058520064008652a823285c2109323281f12ec315540da1860a741d391af069e502e10f803ea813005c00a8658a80f087c54d5337955e42d2722c49f09a52ea607d90b08e3b12cc5d487db27da391497385c70e3a1e945c34cdf8cf6106466f8ac69c8b26bc51f8a37124a25044b882a314264b9c3f18be913e215ac18b9171266e20243a5874d1c8a500c78d4e458ad610842da8e449e372a8c4238f1b14f54cde14f837b07224f148d48b5102024cdca02c2350339500e7b881bc835306a42248658a7e7108437d862aa5f7058c30b44df89be124a5d4c4b30f0619ec97387e30fb625c44a08925146e28fc4e389af1ffe062c18886e1033e18bc5d484b9142623b44f8882f1fee089455783750ff53fde188870111de217c777c081055523b60c583110c5e3ffc25c8f2b1dde1d2c476839b1ee24bea476c31110c623b476587009ddf062c1888fff1fa20f647778ff705552ea62e390970ffa01c45d453cf81020d741575395a12e15f47bf477f875e0baa259c4b328064fcc25993cf17d2293c5228a4b0e6619ec3bf86e11692040446093950d6a1e342868a08a79f12cc9e794038e1a1dfa9e7d3f328061ad45048a4514964f3c52787330cf61dfc3708c72a8074fcc4fb93cf149e26d413e8a4514961ccc33d878f0dc21dfaa00c199155e1ff29f9c4b30efe4f3c38686e10cf64fcc35a8a790fb64ffe5238c7314054fce259877f169204049e7870d0dc219ec53c93f311821f6c9838a47193a26ba9f9ca790fb626bc4ee8cdb147d4f3e25987170efd29c62be8a709deb065c30d8ef50c914f262a98a531caa29c628f8a70a6a304842d152e38dc22b5a830c27f0f25415e4dd82fb13a1413e4de82fb13a534e628f808d27e5329e039865e98330c4418d898294ff2b5c15545638c762b1a259c67b0efe1b8431e8d3925ce1c3c77b8711020e04049718a7f05424d842b186b5194e30641ac8e9b209e25f44958947148a29444da89f7139a293c3f58d8b04fa48f4259878f07ba0f6412b873d20ad413e3ea8a43136627d4526827d209d329e08085a5025a0d441c893c90faa4b0452692b90e7620222b1d2e30dc24d448308a451412289c2b18ca727fd4d868008c76a0c31f545218a4d0e7641829a8c101025a31dc9e752e382020a7c6d5933518330d54368935094ff1dfc9738ef70e221c3c69c863b14fe1ad408086e127e21694096883126c2500497183911832453412c8298a8031f5452189b313c2293439d890ca6c34f243ea89e10c7e0e5c4fa4a7f82021b8433d9361200229fc9f8c4a726a3350c2d052f9a16a167c3e490fb8da20d5253fc6bf0cf6169409385c927e202d441890fb07220eac1d4935112fa24ac4a38a45141227344f19301149e012455992f9059a340c26a813b14fd4fe60da8a7ca6c31b8452d93cf27f229145288a0913ee27341af912d27fe4d8490985b714314d862ec851f25c24d829ffcd4321694fe63709350a7b3338c3ea8a4313c227d439d8d52a79f16949a893c994a227dc89689cca6a31f545218a07149a1cec63951cd86e243fe11c834e9a731dfc38292e698ef0a848e64c1987f60ffc0b68334970339b45fc4297852e281a2ccd2f517024f243eb93ca852f16dc4fc41cb852e1dfc0e583bf0782128402441cb833e192460c8199053e0a5c358877f18ee36ac1b78d390f5a134c0e585230f9620342ce41cb9b56126408183450b322cfc0e54d398efe43fc1ab8d390a4612fc2d050ff82060d1425081cb0f9e203a0e5c6b3039601243b3826d09361ec48024c77853e2efc08084a1007e148c24d90fe9833067c32482970d66066c35989030efe08ec12084a11a6631dc60c881127b134ce1df8c3387820122250c4a115e9306648182db069e31dc0a687c3279e203e6a380488cbb17e460c434986a2163c86e42978d621acc3bf819f0cf619240bd829706920a7c0cc8e6d26a20aec15a8c330cba203c699465d853e0d5c2c88b3f24ea452c32e87d72792290c9e5ca07088a289232ec65d147d4f263eb8a431366281c66889e098670a7c1a285230f9620346195351853e2efc2c885930f96203c1a7822300a643fe22b841686931acc0cd86b304822eac9e5851f101e20541df83c10f9601241a484a10b450a5e0cf86490d661dfc9fc8199279236ac1b784c9098634e487f83bf07820a5c3dc8af926a143fe14f83570b1e040c412876721fd4f2614f8bbf0202163c2c8803f0f9613249ff83bf075a20649e453ff869e20943b38222a7f31acc0cd86b30efe08ec1208bab27960efc1e080490eca12843dc84eb00ad4f2e48182db0b1e31de1a787c321b91dfe0cf93cb18ee186c32493f9267e1dfc30d86b30f3a240c36c533fa67e1fd263bc61d2796067c3248c7727fe065455792a0a7ff4f2c0cf8c770d7e19249fc87770336090477988350a462a0c9ec93fd87560ea40244c778c3a31da9a6c52b143131de63b867b27961acc0cf864927f227343588a090aea26d4522819b04821ff477985a50b8e1eb43ce8a190a46)) (q (ReplayFast.packedGroup 6 0x278c73482f3060a26d435b8a0905fe323a734c4bb096628f473486b71f9e2822734cbf7096612ec33d86bd08b239a2a31d40d09a2507a734ca45147a26d42d2856b06de251c495897d0a5601c40ce82c5063a31664f18b151cd12fde62c8bf728c30dfc1be8aeea8bf51843fc544398362a8c43188e102ba506a5fbcc59097627dc52284b3288641c49e7938f28be2fdca30c7a50ff9517e4e6867b147a292c3bc8947125625f450c8c510ad620042dc8c1b20ba1adc504841f191e50de0c2852d00f22a7282ec9cd147a26d495d818b20b920062b58a4b0cf628f462889cd0ef2251c495897d0f0620029e7cb870f4a3c92838c4bb149627dc2598a3d148a251c495897d0f0619ec2d285c70b962abc2e68a19044a15ac6289071139a4e3c400cab31936282435b89b5031649aca2c93cf0353306c5519121119a2a7447088010bce06a2838c4bb143215ac3f1829f20e20d5411a8add263941c625d8a45096628f450c82250ad619ec62882a320e20a7c07a945f286e1af2a2fc2a30cf615ac1128947125625f43c184590d6e26d418b926b28b2517c0b1811907ae01c41c892dea8bf306c5518f1b10c6238409e8800a8b31d1c32984e1282541c6495897d20e2211a62cc4bb28b23162a2ec70b283d5166a2c8a5128b71f5c6eb8a4aa8b329443eb8a4b025a0354a0f4c59896612ec62c8dd709764c4a62cc9f7147a19ec98985a514a2251c495897d0f06507c370870b01aa42dc0958a190ad645ec31689cd02f6316278bc1531e2d515e1318350a8ab086c1a74c6d8b8e2fdc08fc7f516f231b408f9453a4ca425a1c3c71f070e1feaa24c17b16054bf60bd82aea4430ca40c982048e3b0c3490944bb8e3a1adc25d92fc8f3f1f6c50144bb89765124383819f289a488401d803d1c8a1e7c311927aa8a31b641a087fca89f3f9c3fd544d955e16342c7944b86fa087c9ac87c706a95126a2184baa88f302450e54458bca27eaa21c707283d12ee25d92e6a8830e4417344bb89664eac25d867b0faa290c66f943f8a3e129ca1981010b92168202cc05f00b22584222846aa87b0a841d3943ba002502a5fdc51f0a7912ee36184b30e3a1adc3c187d5125225e451d8a07142e2fec2b7841f191e08bc672937909763be2a0ac70b282950e61bb8193053e0af2a1bc193253550d6095933503f60afaa19c623094e105c64c8e7ca863007423654278c46129c483542594762fee5218a0717f6285aa10cc8b093e1b72a0fc623094e439c3ae83f4a82f04042d14c8b853e322c01f541586ee0a4410f8193048d4356557829321a9504e8b893f18c1e2a8c26b88e110014d8e0818251170132060188aa311ca3202846c74b2119320653d850f1901200653d850f02ba184a38ec4b30d7a1c74400941f26c6171c910536389664d8c9d550b79cda42da9b1c4b30d7a1c74400941f0a3e4d8c2e38707033e1ff4a15853d212e15f48b653638e3a20049b1870b01aa39b408093f0a5bb39b428f8d39011a4b729b1d2c10e3a20040cf941709661af4a0f87830cf6504c1e487d5125225e44d9936313964d041888fff1eba3b2c15582a70972044c84a536394e24d8ca1354138d861f544948979136627d4a0a941313964d048e45413936627d418b8979128a24a4151941314e2266467a81650af23e141eb81172841507e384849f0a2a10d42e284d29d0f016c02e83da91db0f6c6d5829f0722502a400c71d0d8612cc35e8783100225b449189ad146a284496087e30e0e067ca17856b1d4e3a1c4e2818b06223ffc15382311fed200640084b30e3a1af422c87830cf65094383819f285e23b44908969141e24bc910cfe7244124be2b585a50a52183c2589433285123b6383819f285e19ec47689a50ad63a9c743899d125e2fa44d0492f8ad6252c49789110e0e1f8c361878322e20c34765885f11de1c04749862d125a01e45598fd7055123b6383819f285e1f8c36184590f0619ec476895d12363a1c4de9285283e47267ff8317054e0f647ae835d09723be2743c7071df650ac14f86cf155e1e7410f94311d0d23b638386c30f0615ac5928ea7284623b48e485a52852183ca19c74b285b135c32951c98fc61e0ca1591c9164a3a6c4dc8ecb03163fdc7ff54298b4a2abc29586110c1e08948df48eda82a50242b58ea7164a1f8c361831711da45c4a10839110060e6c1cb942d0ca61694a1484d70c1d50c62c98354a85f1c1c24f85150b96134a8e4c82f239150b6a1589b705424a06a058b01250150ae77d87fca85315ac431884f062e1694557861119ea08941e7801f1e7a05fc0f0542589664eaca0e88012846372ca1284b30e3a1af433d87d513ea15ac66f8ea728520bcc182831113c2272ca06803d033a2e62a14c94512521b0c22c878328520dbca13803d0e12127c28a84d30b4a06742958071058a0c744f08c55962a3152a14c92913964d047128ecb1fed509e42c940d07222b2c4f05425900212cc38e86bd0cf6337ca118dcb282a502459283170d8611643c187d511da272c2b591711d4e50841cd88032826194c384849f0a2a134c2d2860f09ae3822a11ceb90ad62572a10c80928061d2c78d4859a1860a7c42c8a86a83336ac14f940b86a221661a7810128152006259871d0d7a505c95a88010bca269a400c801062e2fa4a0c480190022162a0fcbe913cd) (ReplayFast.packedGroup 6 0x41c0c6892d1546028c53d4e098e9a1d2c19780231c121ff4a35ca8b02da03cc0788089012a51ac50a4e09928625d422c85a50b8e28542b58e09012a51ae6ed8a229c1303bc078807102ae14bc3088617084217ac7045441a8824fdc08f946b06b219ec25986b9237651046958a7928da1b841228db7007e133c606862d27be00340c2818d260e19ec18692730f1a0054865805f11d61f6c51084d7142644c479e546d823e20d4a3585950fea172c7f3546ba8824fdc259811f0d761ae48dd94411a56165441a87f70dc229e401187f90b4a171c5578225181a51b4a3192731522154c00a800d28d551b64998955122e279c4f8856b1922411c294546b8fb6284c51085e5225e44c48b8880907323eaa1b4c51f06d15106a3594410b2a047c41a8aad0fe951aea208595023e51a641a87f8a8c71cec33d878d09fe2d9e33d873b19be2d9aa2fca8b0ff951062ca8aaf06fa5102a25c9ef061a2712a20c11f0b2a20d42e68b88a87f4ad44045437906a33ea8ddc5950966047c35c86bb0cf646ec1c28329286e311c615c7fd18562e62a1bc385004650dc3fe8c2b201d50de19483850b962abc0c9828f24424b4c0e7826704c20fec3f68246a867311c3fe86e10c5a05ec15e87c928070e143fe871315161c549ecc1011bd6322a623c329070a171c55785cd0326311a10ec329070a008c10e87fd262a2a2c14e808702da04bc93a8e26843b33ec1c285cb155e1fb40c9828f2442087496981cea3771654259811f0d7620d49ec8bd519f616943ed89f1144246ec4ca53d9865a2f542e58aaf03263cda98ac7fd25da021c5454cfb99f633aa95dc193007d34ae3ed8a468b2b165433d84b3023e28f45278a51148a1aec69592bb139a4b0450c8cdf25ce289c7b29314a757390c16853158a3e188c2538417087e152c32985d90e62241e48390b6a5831bc42db856b1c5e14ac15287eaa577293c51e8a51065238bc830c17b173134ae2ca811f149e12cc51e8a510de224ac4be86b908b219ec4fb9061139a2a440c68d2b225a16dc2dd85bd1c5144064638422a0c3165408f8a4f096628f45288a450d72116435d867b20c2266c2bc8165063238bc0bd8cdf144e440450c8b19257601c498a9096a577251c4be81d10196445c893802113c6213c9c6886306b209d41ee510182ca1bc418c92490af238bc0bd8947125625f42db85c127e614ac58c909d19ea01c41ac85e7058a312c18f89e2a0e3008493650618b2a12cc51e8a51023e293c35c86bb0cf60cb47b28e2f02f6337c5388a190b6e42741ac905d95ba0b122e0c5c107bd1656259859527553f3e0238fab11624182734c55f143d1656259811f0d76165467187d514864ae4512873b1c66157c2a68801900220226bfc57913252fde589844890030e440d18095059644644f04595823e12cc35c86bb0b2a4eac960845903a219ec3ea8a4d125225144bc89f50e7620044e5830d24e6068c7868ecb25724f64404839107360e649a3855f0a9a423404a886305ce213c60d832700423f040b180cb133120063ea8a4d0e76337c7198a7103464aa440085d927b2202418f83911cca0b9a400d0b728720c7c95c93d88b2b12cc9d584b3023e1aec2ca92c10cf6372c3ea8a4d0e763c344fa89cb061a25e44a289291e323b2c60d92b9268e202484691310732218a2cad2c127561f54526873b1c66068c01a92b9012a4f64404831f288112ee0918125057d0bfe080929a823f16545f484bb0b2a0bfc28f85c728be0d6408f87a5033e35fc4e6938f2425047e2e3811e85ff12ec4fb88010d6e282417f85d9096628f44a3892b12fa2864970841f191e303c8b881cd045e306c6bf9437139920062ca8be9097612cc17f85950d7a11644da85d9147a29144a3897d0cf627dc18b8cdf1002149428f85c70a8a517c29e807106b23d942be899b02ca3dac4828f850c2a032c0628139049a07640eb862f0caa136c7768422900312ec4fb84b30b2a1af44da83170cf6286451e8a4519be11643f1892b12fa1e0c6bf89cd2576062c7ff8bf709720a8440086c31cd23fdc1c89402900326d433d831720ba2002734d42f250135fe2ca82ff06f64f3c557858d0b1e41c438f944a8b2b12cc25d8a3d0cf6165435b8cdf147a29145288a091f9e28646bf8a508b2b12cc25d89b514a244047348594a38f471c7144e699cd228f26bfd43f255d165617f85d9096612ec51e8a450cf6286497085b719be1f5c3088a4b0b2a273418894628b2b35fc2ca8101286535fe1b782a30792176463b8b6113c60e4418281af05a604cc6bf8a26a20312cc35e8459097626d452882ff0bb228f4522892b12fa1e0c33d89f7062e337c05f946928ce266c53891011399519e2bc8cf502ca16ec2de94670c2951a62ec892b12fa286497093f30b6e45c430794679546238428784db2859316641787fb080605b45bc4bf7947a26d45228947125625f462c42ff85fe2fa45fb54658afa46e2a2dc52914310bfe25d8a5105fe516aa2ec31313350bfe25d8a5105fe2864736945d255d0bfe2d284bb05fe273452884b3147a518c18889b50d6e33945045463947a15ac4e68c9b14121adc4da8fff03161f9c15342ff897629442598a3d05fe39a6522867b19be1f5ca1f8a4a85ff12ec528945b097628645fb836f14a212cc51e85a5175615ac3eb8a4b28c6)))) (q (q (q (ReplayFast.packedGroup 6 0x3cec621841910793cee28f857d0a7a10649754de3806630ac4e685950cf612cc08f86bb03a2291407b83c9043a36fc50c85c70a3e1ae40cf87fd17f615141ac857d00e2517498d4c2b8b2a00cc33d84b3023e1aec0e88a4501ee0f2410e8dbf1432171c51e8385065230aa6dfca4f14961ccc51e86e3128e24ac4be856b192239a43c78a9f044e09fc0ba88ab115a2a744498eff1566063a10ec0f7079200cc2598a3d148a047c5278947125625f42ca87e30d721aec0e8867b0b0a1b0c10e89cd1bc61b8454581070b9a3cec50c851f06d218b40c68e6919be15147bf8bf9207a18140988fab0f1a1e5439e8dbe86d302241b44f3b8c5a06347498421185139a639f865504961e3a6f5c1b30ca933ee4a8854c97ab1cfc3c28fc914f5087607b8033096628f42ca811f0d7619ec1c28329043a50ca07bc033096628f4522811f149e251c4be85950d72116435d81d10cf627dc41a8b5d14961b8c39980f7139a4e3c6218a9124e61e340bd8185031a068c28585050f1e09bc13a8bd50846230c5138c479136218c61a81b897ab251c495897d08b207442b58f3d22a2266c0118205064e278c61a8a2681ef293c5258733147a1b8c4a3892b12fa0a8c03d8a19192231443c7878d1a122a7c13a827b0a0a05d40c78891112e226c4668a9d10c6217c0dc80f708912d76734839e90b301e4496439f96ba1fd203dc5c717a900ce259807b25d201ec259811f0d76165451a8a390e76074433d8deb132221644e18f3b188e33ec370871315161c54019923f020e1b843c783c9062624f44b4892102024be49b085d913b20e7c7d98fcf0452089c89c4cfb8966047c35d859500f628e451a873b1bd621649508c479322270c2d285c7199e283a42cccfb106a0e1462387fd0e263e0c404839110b13e0e2ec8dd69bd701ec259811f0b2a28d451c873b1e763e0c8dd8a8b0e264adc4048391250204043e48deb1add46ee259811f0b2a01ec51c8f3b25423e0e1e480b9124216942e38aaf141e08942b5946b14393cee41a8e6916ba4a8210ec5950966047c35c86bb043a50da734ca8b0b9a2afe55687f8925f18b4496862a80f701ec9fb867b237601ec4e2892f1326047c52085952882518c3708a8b020e48fc55f8a111e7619ec3c78e69049a50fa79dc59500f6047ca20867b237624bca3189c513262904370923f157e284454581070e8639a64e2867b247e35fc491893f1522337c315818d212e4ad47bf8bf9207a18140988fab1f0611c255fc71515160c4c5208923127e25b403f911d155a04043fc92f9106a176463b89db1f660e7c5fe8cdd045a3cea03dc67b0966047c35d86b908b246ec49794410dc20744a368c0d1a5639a42928abf0fb600b44ca8e930626058403d85790196108c0108855119539a60e88abf1cd216e470e546d8cf612cc08f86bb0d7211642ca91bb28821b840e88a8b020e51b4a378abf8e762c943168e931fda1e3c3c68fc7281223ac7198185031a092c282803110be232c46a88a10846112455f81b8a8df047c25986bb03a216548dd892f28821b84545810728da19eca318cdf1d2651bc28f90971efe04a45fc903d0b4218143689054a8df1b844cb862d031a0c4c4a1892712ea2a2c08387e3142a10844968aad10be40243fc88b9106a0f241b5546d8cf627247a0894f122618b43c78f0d1c66089c90d9194a8c716942e38aaf0e2a39a2a20c595023e4a846f1892f237616542d285c71cd330347048ccf1c3938263ed89949bc7165408f92a10b2a377ea038aae9b8b2a6428c84ef0dad2d9e2bc898296bb172c7f387f6957f18b449680a51bb524be259811f0d761ae42ca9441237624bc4e293f714820cbc1e480b90cf62d742a984810afa11f450892b5143e153455f809516ce1b843898a8b020e05b47138071023a14b449f896d0c5a24b49b080a513b52d9e72292d496bb0cbc01192b5143e39a466f854d012a152c078843f02ae371255fc9230b4a171c5578a11044a51aa497c4b3023e1aeca20832f0d72008c33d892f157e1b846ef4abf9c1224bc39d84b3023e1aec35c9441065e008c33d8abf0afa2c947f68e33016a068c6f186e3144217946ed908d1012025457283912232277255fc11f09661aec35c9441125e38240cf832f00462afc5fd8a531c3a518c3718b67144213fc2f28b5d1bb52afe704892f0966047c35d86b90b2a5104011873b0792074433d85a50b8e172c55782251c3a15ac7f694091c662d9c27f85190f26183c26a824b157d382649784b3023e1aec35c859528820cbc01191bb0cf63824240847d1c66068c6f186e128da2cb42e58e44a8db38cc0d1946d0ff9378e39d8de30c5951b61978aaf0e2a0a3c1028e03153551ae2f28ddb20fa184408689509c131654a208375125e12cc08f86bb0d72008c70486e128c5382670487fd0b29382649784b3023e1aec35c859528820cbc01191bb0b962abc38a828f1c662d9c0d18a990a3208142778e030db524be259811f0d761ae42ca9441237634ac1ba892712ea19ec4978e090aa64acc511854d0ca6111c04a865503462b9490489de9c1324bc197802328d619ec0cf87fd0b962abc14786550ca6068c21f8205090e380c54c851909de1b6a497c9c91286249c4ba84590cf61d2c3a68e090aa615f450a92b3144624bc7538ddb0ffa1b84545862d1d26) (ReplayFast.packedGroup 6 0x24a44a28979148627d450b89cb144a26cca08877924d635e458c80790a4e02040d44ff78f0628dc4e38971124a284c4d792bf03163ffc3f18f971d4e2abc1128ff698ab00cc62a8f519f2e2abc38f837d18f5325e51b8a3f1426280c51092f5088a107c64b86072615315633d8cef00660cfc52f80f70f0631547a8942499df00cc87285fb0bf219ec67786b708b20cfc636852501ee0124a1787cf1a8d439633d8cef0d6e00cc19f8c6d01ee50d43b28d3321ba1f3c99b471d86be1c72677c33f18da03dc52f8cef0bb2511a85ac7cf0542371a677c67b00660cfc6368a5f01ee31543eb8a43140e2894546873121b64a4a62aca37147e29244e389f114062884546830d0e62443c41290db07224b3c2f190e4867f03dc3c180330cf620a462a85d919de0a8c19f8a53284642d422c86b7023e1f5c4948945148628ec4fa8a17144a50444d991710a9a0c5c9358b19037a2a8c9cc8f1a837b1bbc0de411f946e28fc52489f1142626bc51093ad27e6047c29550b58cf6294c97a94330f5b42d44ff433f853e00cc40688150bf617e43d2819f0f5a147c3e5841500924bcc99884d30d6e30ac6d5821b067d4bce2c792f299df00cc62a85d9105203dc3c1867b19de294ca11859508b21adc74d92bf0fae24a45218a3b13ea285c4e58a25282226cc9e18d790ef22c642938d7ca57f29244e38941124a27c450993ad22f5165697a9425052e4df43eb859499df00cc62a85d9105203dc33d8525289a116435b92bf19dd50bea178ceea57f116429291bb1d3617643eb892912f227d44e58a2513664d043bc855f1ffe4afc3768423119600c41ae8fc1055d33be74d8a37147e29244e38971124a26bc96580bf19de062c8e3c6fb238d513652f9447a59e51063eb935ea87f1d1c6aacae50cb1315601988290f3a03dc33d90db1aaa116435b9437237600cc35b84590f3a436c414867b0fae24a44a28979148627d44f08c55136550de51b8a3f12e2250449289f1135e277462ac30118a918fe3eb863ea86b436c99bd337285f46ec3eb8a43139627844d98cdb0d8a3ffa99bca49138e40f64f8835f2781355601988290f4a067c07b867b266e3554a17903d237650ce9918f51a6fa1f5c7a8503da75a40f2a17c51f26614eb69d68a489aab00cc414867b0f3a436c07b92931aa94e963eb89caa1b71f3c86d4d55905228dc52489c713e20c348878d54a66f00cc41480f70b4a4cdc2b493a520794c8e3eb8a17140e107c99153a5a74a46eaa12d425274a29244e38971128224944f8917b142550964908969127a28ec50789ed22f6270a9d2c7d7142e326c50353378d7a00cc41480f71cda17141128a5f1aaa064c6d59439263a4e34179832d263f01c498dd0fb0fae4b7297cc9ed143a276447e8990a5bb27d44f08a2511fa266287dc83d1441355652f88290cf635543e78a5b21f64a4e3eb892912f2290c50389e1144a4a062228659151a1d1c5728d50a1f728fc5108a0313ba43ec2228659059635426aaca5f0f3a20a433d90db21ba296c1c883bf0782355487d51bb8fae28ea6aac7d7125225144bc8a430092278451284d51aa943ee51f8a211632439651b8a3f1492271c4b88941124a27c450189dd23aa460c8ba81b716e942d6a238a348f732abc38f87b8a1431d9c024503d946e284c6728a029f9f1f3c86e4fc9947e24944f889af132a02fca334f519486285c2b58b19147631444bc89451252281ca12935f088a2a3420f86ef0bce196412a937915493cfe293862e907b27c44ca88fd13b903de01980f70e1220f41d68b0d20021f0ca054f3b8a3e44f484b854108fa160c35e816d1b7f0cbc200483d806603dc3d280d502023cf43ac870b0e0e20f46df93191e753cf685087c31a8d3cee847881f216a168c3e188c921f536fe07b80d50202147c2e48b589b034a4c240853c81ef03dc68dd4071cda0d223dccaaf0b960a4428b87b88b2b302452143498c46129c87240f786921adc019875901ee20b414a83ad161a1ee441287bf0bf23d4436b40f780661d6407b88290b2a2094a268c7c8b2b20a43ac8d810f8236fc40d933686930d240198759075a2c34a0387bf0f861b5c9d2849f06e6502a1a4d4070d7a067c01980f7105250bc557944e81ef20f4a0380330eb203dc2ca81011a363cf42fc834900663cf42fd85f90eb2205479d86d90f8e0d5a79dc221009103de019875911923cec07b865d069334cc41040f780663cec3ac8f3f0076127c9d286db0f8a1f1c07b83489e7f00cc79d803f02023cf440a858d28161f1c7334f3d8066437469984a515bd3cee3ac87bf0f86439c36b8d330986502a6dfc0390eb21efc6ba823718f5346e3df87c1094e346a36ac7bf0daa437269cc0391a7130ae96e803e907b00cc41e87091b7e30aa722c7c3057d36fe1d69418985700cc41e87a50e121c2c06a8dbf1855378e19680f303fa0b126dfc759053e0de4a0c8d810f82206ca1a90b49b030f047a9881e985700cc41e87090e16035414f837902022db40ce8f3f0586021c19b49098a46242241ec0330eb236022cac19f0eb24e9401f87bf093e391498f87ad104112cea03803e843b0eb4412858f150d047e75c8b37017e2c646be40f7902a4d12019c11f0066293c2598a3d148a165435d81d10d7219ec07b83c9043a292c6df8a190a3e171c6158de31b6e)) (q (ReplayFast.packedGroup 6 0x455e29382a8a2471f3c1e18826a243270c5b49245139143969ca8bfaa19f1414270860ea05b32f4329501b93a626dc66789849fef20ac75a4fcf896e503a7e4c19327193d7652389af203a27c279ec32101613cee27c84f5082d3cc6028804f0ef53c4e038907c97731dbc5dc4ef58b0240b2740c1951e2539267218658852f4e7c14b937d274239049d64de786523bd26e4c7cf22ae209a6c0c7cf104609ac8f94cdf828a053c0784cbd887e2422615c07f20b52b261169088920f0ca499647978226422238dc49f15911af614783f88c7f0edc0244599804632f20e5c767076a209205fc0bf0d661ac401480330cba18fc2ec85f90bf61c6c2bf86bd1856337c0e587190e4e1e5c0808c5500920efc5608dab200204940948599066203ca35ec6bd00911c6e01985fb0bf2197435886b30ac6147c4838c2b19be072c38d87271cda33be72b9149212d337e01987bf101d30ae0198cdf0cbb1c5c677463f817e00cc6c0863f19be18740e587971a66209231fc033017e1acc7e78c2b1b021e0c3b28cdf0cba209484787bf0f860e441d681cb0c7a1c9c080859d0b4a4cd431f8ff699bf1e9466f4d818e0a507a615c033192e30ac677c829267d30ae0198c971856337e30e81ca992f1c6c3938101170130ae30d87590e0a1b6410f90b6958f186c87349078a3e186c3ac87050db234ec9988e488f63187432447a7833239b499847a1893200fa36ac36f2762472a35ec6bd0f4a03540808f3c8d7b08843b383bf0eba1b5436d421d894a03dc9a88a88823f129448340f781aa439a06fc5a50b4102fe07b811f017e28dc5f491ba817f047c5f4811f00660eb406f867b14a603dc05f8b29043a1af422c87a10bb217e42fd94230fae24a44a28a43136601243b3854b0b2a27841828b148f4320b433d87d714861e9c4d9421d96520eb4416867b0d6e02d4991939d052e30246f38a8c817f19ec4168783147e25c44928a13144229249d690e9192e4fcc295841f0d6e2c644d780bf043a176430891bf0c1d08765ed88250f42277206fc033023e20b4636821d01be46ea2cac7cf219d037e08f8033075a165435e821d105a31b428f867b19be1f5c52189b30f4e17e42fd80491a8e1f0c9798d8101be1b841b793b28f4f2f6c41289e10f431cc466d40df806620b41da828d1e760fec1ff8e8101be425a2cac21d0066047c4168c6d0cf61adc52f8059075a1f5c4948a43140e289454684450e621d1c32c8821104a1f3c2ec89e115ca36ca19fca0716e6289210ec0f70066047c4168c6d149228dc292867b19be0cfc35e8459075a16541b793b1150e373c1ff87a70f421ec41498825043a30ac4acc59709a5165651f89af017e24944b889c725960c440c591c71ffd0cfe019811f105a03dc33d8a210abe28fc35b8a03151a1cc41d688250bb24b3a0d4ca170ab2289202cc96d00b2256208fc033067e06a479885950cf6294c56386b7023e33bc2fd8c55237617643eb8dc89e633cc455793ce9b933ae45948929128a290c4fa8a17136650444f0854d22e249ac0de8b19014e2a92677c11f158e1adc2ca8033067e06a415187b9237600cc7e7867b14a61f5c5948929128a25e452189f5142e26cca0889e1062e49ac0de8cdb16321cc4412839120ea3c6a594c7d71449047e56386b708b2165433d8a53035203dc3c18a37147e25c44928a1314422c647538b290bb2047ca1493ce96532b1c35b84590cf600cc07b8fcf286d2b1e2ca8033067e06a407b8c97158e1ee48dd4ac78cf603dc019833f0b2a325c0d494330f733e5c7988aae8b2b00cc19f8c6d03520a7c2ca8cef0bb217ec59486b7158e1ee462ac3bd0f9e448a594c0330cf61af452f8c551d72248451a89ff143a2a342228db30e8e196404a8ae5034627643e78b2899df1654019833f18da06a414f8cef0d6e3f3c56387b98f7246ea563c51f1caa4f24a32808b158e133c736824326391ee666f8a71066e3a2c5aa87d70f7133be35e91bb18ab297c28f8cdf266239b42e287d703260ddca1c931d271a0bcc19687b980e24b722cac33f18da06a407b87830cf628dc51f8971128224944f88a211492157c66f859508b21adc53889af1f9241e44ca80bf0bce178c0b287b90b4a16ec2de9097154601c453d80c5035a20f62a486588f73059405f91530c2e143c46f88e110c62a8c138901a8b2b288428f86bd266239b42e2819306ee50e498e938d05e60cb4038883c835300cc07b87830cf633bc62a85d914a6508c2ca84590d6e1ee40d48f5d146a26ac4f68a1d138649ac2a68b1921ca283c8b8893d12424c94308860f026612c46e44f5d8f06294c2ec87b9035217ec2fc8f5d21cb16947cb4f5da84643945e68f5d127e271450889ef00921de462882492826152a7aece9b179a508ca048f5d18a2153483e8b191eb21844307810d0266143c89088e1133a1de45514f5d93ce26f494289a50c22183c3bc8f5d02c612c471450e5943e282c48e893913d2269c628917124d606f4a2c94428f73508c51b8a3f138e24944f889af257e062c3f191c88b2b00cc19f8cef18aa294c2fd85f90bb203dc3c186bd0b2a42843dc8f969f9f0ef47e74ff7938e25c44a0892513e2284c5108a490ab245ea62acc550d6e439422c8cef006603dc3c1867b14a63fdc0d4c7d7035228ea872cf51006506a674d87d72786) (ReplayFast.packedGroup 6 0x54e657881011692190ca9bc7fd086e3f9aa93d0a32a4e0f1aa9ac689193954ce24d84d2a7a727a49e989ceaa6310b45415425885a3b925f0cbe1284a27faa97ca1d13fe28d44ec903313553f7e7ef8a36a84b509451a552d8f861efc1108aaaaa57090c0d0534baa4a4d2c2ce55298f823d9c2ce552784ba1eea3aec7050c361d72a92c21b27dd548e30d821f1dee1b72992d3250ff15486a8f8643098a00faa8fc6470486190aa8ed4a513c5546e0278051295954661d68822aa2f00ec01c872eaa2b24944a089711549544e490893d12d22a92a88c9531479543e4e589e113320be617c8cdcaa1b0144027810307ea088c2618d6eaa170a2ca84c1bf0419515ea2b8354aa0f17345bc5505942e26644e58a3b12b626caa81c1a1293d5406246848b098e1462347c68f148226b43508a00a9ff1b8ca248db913450c2e2b6830a982b305450a54fd8816122a95fca4714064afc4ca53b9936e4ee44ee54f9a9f22772a7dc7fd09a63f9aa7cc9d913b6277ca2489d0a89b27cca2689eca9ef504c4e454f585ea0b3aa79c9d913ba1b8c4ef54f1a9ba1f6c9e254ef89363f9aa76c5cd155e2d2471e54eb84be0832a74c3b922c1539e122838ea9cb133c21e50bda17a4d62a71c4310c8553867069404a743386c2aa93a10a552ac62528ab0a9bf4e243ed887e961f124c2578b0ea9bb29e440454db8e3600faa6cc7191ba5535e01c819915fd53566d5803f02022efaa69c5150911534614f8dab1e6e0afc0cc8087007d533e3878c8aa99b2e1c5a481012041532e324819f0c8942f62c983528d0f1a1c85e50e1a9564384a57d4af00912ece2d283d507b60d643068bb30ff9532675c860f09b6466e8cd8752a98f0d7c39f805d225a1e1c3c286f90dee0f543078aa31fd23d7aa62c35b1f55530e1288222a9831b842d2860d1a6f1ff41ac8d36a97f0e4c13a83daa97b14348b38792a977213c60d801f030e07828b1d163019152e62fd83c110453bce7799325a64a3f9a785c6f71e1552de2dc94b582c21842a59c15d0c294bee97d8aa2a41f058c90754b184ea1e3aa57c04f0bf652b625383f4a9571dc41108623094e1b7a1a5c34b0db5311e33e86530caa44c42238c47118544c633e8a8d1e1a108a686c5550cfa152c22391730e9a44c44318d0d183552a65d59394a94f42e460d541790b20a9a07bc4a5282e03daa52c7d513c1528e3e085a0a943065ca4fc20f0416096c0e747b990521ee27cec61b1f39527626b8d7ca9370f0c4bf549995ca2a7a8f3c32723cd525e51e870d1495364e3dd8d930f69525686682aca8931ccca244ec385ea07d415481851d85524e3998a12a9232acc497548f8996146244ac28f032a520a184c437007d0ab660d885b153a225403c82a9055a0c240c84c5d81023172837cea727d641bc55153eb8dea40da58ac683162935f60058d7ca7b31564823533f853a4faa95fc577190942a696792be9b23016c854457b8af636426b8c6a31ae148560a992149b1b0e0c6c6527d8f064cfa5fdc37917f5454616780a7014a49f2625c63318950c2e18591509e373a1c78d4cfb8aaa33ea640ceb9190135f675c8d7c8dfb1bf49245047801e411a709c61d1c253fae9ec803e8f4f147c3d345578aae3faa6e3c7cf1b8d52362e390e49cd319f473453dd87524f725dfc29f177d42a600490a8a9171a746385215809e4852881c29f2205388e01e8e229b1b00e46c651738aaa45ca810c29f204108762fc821ca59f4b3ca074a838a462a0a96fc03d25bd52263488e2e978b169c5e2404b8f9a012a9d1c30d215d0da62e48368a4430a3c910533f8c9a4cfa8d7c7d127453d4e0a98f52992718646494bef8f9e2fba395c4d10e5532de3e68cb69eef0c447bb4bfb853a46ba1c3c82f070d072e41681ca89bf171c5fd44af895e137a97bc31d25ed29d63e88a749997014c6655487895e124a8c0c7cd230146460a091909ed309147b454859546306c53d8deb1539520e197896aa9033f1c212547f844e08bc618860b0f2951f6794886703062102a3dc0810b7241f202ec05b00ba0f72a3cc61d0c8d3cd63868f34a8ef179ca3ac15d0c2137ae39f8deaa8e71cfc8658654a8e31cf453d474d87321d34404546f8cfe3a9c7658b191836218ca36c74928d706dc32a54678dfe2b12563c705158d518e3e7882705d61d9c3b2939aa8bb28d45208a3f2892280287ac43f21e9516604f8dda9da74a44511899725663b4a9c5d38b13b5513e2628728a89b27c44f294498dc62532709c6431c26105a347d4490d1e1a1c4d85449940a1a244d15447832e083c1058289039d50de30e8642a86b10fc27f8484a1e705ec8795433823a0242a17ce3701d1509634789aaa83f28744df89a7210e2882a09c9c30dc6271aa08c9c3133a36e44dc540f9de64c9477d53cf8122368a9e1ca131bb628829d9c41f14094e7613381cea733293439d8a50a72b134439753519432289c658899aa67f29e43998a4aa66f107c504530582f601c49825333a8920af2996c51f0b8e36d2992c7210b961fd2181c09f06060b4242cc08110b14c8e44c818ea5bb1c6c72752cf955e1fb40cc8648a597187459f52bfa12e34e45a48b4d969a1ff2949ca21159a2652922c1651329472e0cb9332a3930e2c7e44ff9942a27cc4e48ff9132d471e4f8830113b946fe50f87331445))) (q (q (ReplayFast.packedGroup 6 0x551e28f84170b2e126c6b7821b19de00faa77c0d10bf2115c28f909909be160c0449319082e165c24d8aed007d4f464f087d713b94e9673692cd8866547a86ec69d13fd40f652686911475079614783f903ca091a7d8cfb125493e0652689b3193a27d231dc63b033d3256416954698db20a463646678f9a1dd40e093d085b729346818a06823f13143fe40d181a2187c3b494ab2632047c6198e2a81a31f3428f80d105b61d7c3338cb721ba207c1e087a5033e1eba5c0d03d18452a069e087d713c228ec4e5934122711ebe3108a810091199e06882db0a3e1ebc736858d0ebe18847a99319168e086c14387a504da067c33384168f5f0b6c7cb80d10d5a1a943af87cd1ea64c645a387af0f4a067c28f93310c424d5c3e583f50b2e103433c826106a60d6474c93c124264e921fac621082e1684333834d04d90b6e06887cd1f0232dc1fa86190d522e0473685c50b8e23cc3b9851f0f960a7c219804929720f04081883705b635bc11c86489703147c65b859d094243221facf8101a2147c1fa819f080e325439243f581a21b047c08cb70f9a147c3108a8107ea012424d94b90782040c2ce94c31702171c14f883720020a3cac44f81a6321f3496686190a3e1f2c14f80d10d52297c73b8775077e3e04ab18433212e14f42c180e7011203849df8837050a066ca778648850b0dc414283f8a9df176437094ef0b2e126c57b8d6ea9df19ec28f84170b4210fc333834d04da09bc8ae8c712aa94efe5a493b78ffa53bca7d52cd81a21b049db840508164b3498c53b7a632147c1df8f812ac64cc406886c103821dd40e88a5f1cee176433d87cd0c424b3421f840d0b4204049db918109be1f2ca7d93570b060d3437080b904da09bc14187290956296cacf93bf1472522c4ff559f93e631c44f253bf9d722cec292959f24260d749df862b0ef2216c42988c7003a108c235850d2aa9567e4e48c7113754ede392883709a6400414493b7007d558e73685c50b8e163c10d8d6f106d0346068959f196e101cab183f4ab3f03443e685f90bf6565620286212a8103463e680d1196e56543af882707825676ab18048a07b1f5c81e55638f9a1884ab1559581a256549b1ccb721b60ef4150877326c60122acdc6190c86547c39593eeab2b034465b851f2b2a171caccc59d0b36565e0819026ab2b034465b87cd11e61dcc68a83ad2b2a4324543559581a2345428f87cd11e61dcc65b959521921672acac3ad0a3e03443e688f30ee632dc73685c506e201240818d6f0b460944119840d1ac2562666493038b0647a2664c16b199134563e688f30ee632dc41b825ba9720122068c7cd0a3e17e42fd958904b61d7c68a8049105a20a440a9561212e14f4981858305420714068558b8a2e1eda981c51f2662425c0388621015a1bae9818a5b25e2562c4f886eb13e94c0e98189ed13723ffc4d0530394b6562c978ca3b25e24c0aac5d58b13964d04155558b9ada308aab0ce6d0b8a163c10d82870a2e55841a955898bf617e43e686192a3e191caa087a703364c6457e869b8382490212dc5fb0bf21f3412d869b00921dd40e293d18c4219c212dd3d1075a147c2fd87cd212e14f42c180e701c24c64310953f0f96096c2d0834307f14f461d68e6d0b8a163c6b7821b26311a6e52f851f2b16171c99885c70f9a17e42fd851f0b0a56243f18e770bb21f34408804904921884a9f867129f60704370869b126b4a9449a89ed13e2268484389b8926b55f49e88934ab27280cac8cecf135d55f64ff8ecf13554f46292957d133e24444a589af133a4f449098c4306ba12dc2e188e706b6212aabec27d18e23ffc4dd4935ab1a563c49a957d03123242ac7cd031405563668189fe926b2c94abe827d1d72183c3088db918e2136c285815d02c624d4552558b8f9a17e42fd88372b1334543ba9318ab0f10ac28f853d0b8a14642288484ab0b07043394d159a2a0122ac1c29f263a0ddc11a8354ab0305944c840b38782040c0595573aae6363aabfc51f23d13ec634d93ff0f1a1e3ca0892ef210e3ec2abec9a719ae268aabdd10d05e155e615092f28d1f29043478d8b135955de9dc89d8aaeb188c2fc876f023d55ce0b88123024e1502ab8d183189555be30d8ce0a9d701244af94eaaadb45b41a95547876a3e0289ed13d011d46163b69184aa7f54fcaa353d3a7a6279aab5c76d0dbd232608183c10bf6013ca618523053e16744648bab1c3d4afe95f89f0aad3268c0c589baaacf1dd42288e5eaacb12ec0b84cb7877e32da075c1011c6e05c407555638ee6115433755619ed21edaaafc4cd087955761198222aab7165c24d8d6eaab3152c4ea555789ee13ec33755558a96288aaa9c597082d530ea61835684b7097c12d8670aaa328645278a4b147a3094504554f944e27344f189571335552eaa589c8aa9b507c511554b942a28e44cb895b136139ae7358a0aaa93087c38586d89dc3281439a8a0295e33c7c51e466b8cd61eda464c8c915e10bbe01d82ee8efb27dc77089b484d7550401b8af90ce105ce135877c816702cc0b98154aa8f1034aa04a8188aa2a02aa2c05300a2148c813859a85fb27c417e8fdeaa872a6424450bd8b963f9c55785cd1516087c85e494d93a225344ec55418cea257c337553f89ea13c4337553d8c3253b4291859d2a77166c08084072a41) (ReplayFast.packedGroup 6 0xa3c49a87d71db64a4c30b832f1c7524d602c87d7147e25045108a03148e3d1c70b8d4a8f4f297c52b8e5b251e4a2c9d387eb28121f5c1b38a211406291c51b8edb1aa22c642228daf1cd2185c05385d4802b0bbc2e28e6d0b921e9c29b853b002a0a7c6d592df2b064c7415f83c1077a49d40c9817100524da200ac2ef0f4e297c2e38e6d01a21ffc00a878317020ef449a4b8181a21e0c21787ff1e7624d62198be0802b0bbc2e380d10a4a24d41c883bf07820ef400a493581a20bbc2e388370f4e10bc4128731086631a23d3ca5f05de171c2e28e6d085e03445c080bf19760ef47448dab126a325c3d3864a926b0a7c66893a70fae28845018a3713ba111449a8fb11b3133465218a25140e278451d844519a236644d98fb183460a449b3819304120cb40134e8981a202fc3c187ff1c6a2f8265dc0d1017e10bc79d8e89053e36ac96f834f0116086c11a8233004e32ec7c74f3b8542436c1288ee38ece1d948644e898f061ffc74487bf2a3e2f866348ee3274e2f8402c933d14b650243eb8a21138e277461a8b191762466a782c8fb0ea53b8e521892912f228945038a4913c22f849404e89904e1cc46348e358c3a547a634cc69274e1f5c340ca2114061a0451b4c69948628945038be115192e0652f82ef1cda08942e385c50b4a03442928837251a38d41c883bf07820ef400a829f1b562e043d38a63263a01c40458a5f251e1f5c87d4b8194ae396c9c1830100b24a3c63487d7059e28fc4a08a211406291c51b80a7163255c200ad28d14b62e049c18015251e4a2c74393a706be4754a7a8049036e0aa467f810d02ba01a426a8f049c6b10bc068851f104a208c3df87c31a3e36ac1a7821b1b673cec3bd4d1fa51e4a2c8968ac50dc22b5c72d4c55985e0bc25f0c67f0d1627fa5c0d38322ea4a2a177c42f05de2bde28f95988e3b0d1457b87fc8d1f1f5c9ff42ef885e0bbc28f859b080e4cc42ce83b5212e14f47bf80e701c20a149f742ef8d1e034405f8c6d0a3e10bc2cd84070b3a4cc43b38053077e0404a9288270f860d3ca73838f05de0a1cac5468f8d1e147c217859b080e0344998928d251e1c74945468f80a6146c28f842f0b36101c2ce80d12132137c038811d077e54948d4808f01ce03949df83bf009e014c35c8a57251a1a3c5c0873112be53ac3298c4d2aee3ec4aa6952f126a1b8c9584b81904e436c3e18e3529dd1a3e5008a3f148228d43718c910a1a522c347817b1a3d206e02c8923127e280451f8a1f148228d428686e31a063e4492687950c2a3f3c39b874782ba459a217c81b01a202fc21787472631205e04582c48e8f17e43b383bf2ac110be40d80d1017e17e4217880d102e364c5c08747051a4c625c0c817101a1f0c3df881b0bf23b8c3d987270202203ea8194528e8f206c2fc80d1017e10bc40688171b261f3c6368a5f0bf617643a3841917c20a2c0244747885e1f3c40d80d1017e31b42fd85f90bb2147c99890970a7a160c07391e5011203945c08746885f206c2fd85f9085e20b4407442fa3fe4994219851f085e0a7c20587ca97c32f8402c8db30fae24d4744442f8202206c06880bf18da17ec2fc95a1054231540248811085e145c87f803eab43106440d80d1017e31b452f85fb0bf217648508eb91b6610bc28b803f26320a1c3db86e1274e3a4c4ac51ff9036034405f851f23fe425c29e858301121c9ca1b50ff850e43faa81c101025250fea2b9318a1ff364c3db881529ce43fa6d9ca43125228945038a4913c211143458db3287e2a328ffc51f2662206c06880bf18da17ec2fc85d9212e14f42c191e50112039c072874723fe2e06a81803f2a06145c8508b812a8f0a4410782430f6d540e01e950317013f963eb8935947e28845019033135d1d1e521892912f228945038a491476012433f84451b660efc3298d990e8e068c1738ae513c1206e06885f908ae24d440d858d00ad3d4e1968dbc903724d42198f5301a2147c99895470f9e206c49a85f908ae56847f29318ab43296c947928b251a0d7c9095547926a3d4c98c851f212e14f42c180e50112039c06885f908ae17ec1df861d1fca105c24d9521106e00fc35f8821032a0a0c4af82049fcb1874aa34f53926a39dc219851f212e14f42c18089277d24d60688a5f0bb224d42d285c7251e183c3eb8eda926b03447a98a57126a20343e78fe508323c1cad14fe58a3e4cc484b853d00e2160c07080e72b124e0c947928b05f635b49098fe5251956265c287f906b253be52d82a9251525663eb8a36926b53bc20580d129de4c6412487c71ea639dc2fd85f90bb2147c2c29331212e14f4038858323ca039c04480e505d624d43929383251e4a2c17d82ab1ada484c0bd928d06b24e444ac8350926b14f42c191e50f8e0bac99886b9126a20845c287f50e6253ac3708fb0926b20ac3f1933114ae1ae452f8a5b25160aa4155835902f61ff4370949f126953be0688f5314ae5624398881129de10647838e5b0c564a549ff8a35147239044ff4f079e0e1fe2a77c0d11ea656243988a5729de396c9ff87d7251d56260688a571042562420c95a12b47396c94a862b146a28e44ff8e41146d5686410958924ca040420c80d114ae147c3e58fd3069a4c6421786e10e5208fc13681a32b3f18ac51a8a39153e28daac4d31929de20dc06885f908ae)) (q (ReplayFast.packedGroup 6 0x1ccc9b6857924e61e3462181b70a0a142c9f28423118623345718863089201cc8934cf388f2171c72d8e6d044a169411e87cd26c623cc72a873119e619b43eb8a471a2b1a4451b466d8fd6308c896836726da1f5c4878971148e28dc4ee878f1e1a3ffc3364cf3847a11e42e387cd11e61dcc3988cb71cb6171428f8a4900920f040818d150b4635bc248859984221b22269c4790b8e08f400a851f0afa150c2698cf30b32372471d877a8b33005423c85c70afa384c2cc4e3b89f213bc7a34e1388f2171c72d8e6d0b4a0054611912d0fae291c51b89f129123ffc0bd89af00460a3c19792188b33295c5268a4314921ccc72d859909fe1e32679c23d08f2134c00a84790b4a17242e285c70afa295c02985191cb61c942cc8c23225a1f5c5238a3713e252240bd93908b33396c9da8a430b324f92269c0150afa171c2e28e6d0a3e1f3447987730a32134c1e081032972168c41b840d1a0e35bc800816b01c608cc1fc4c93939644e44f044d3996e012223cc51f047a167408080151ef63cea11ec4d3047a163c736829f06ee50fa11ec4d30b1e17147368015047a10e423c83ad1ade4bcc11a82390f8e192223cc4d3002a08f421c851f08f247a42c68e6d002a10e430e951f08ea015a23cc4d308f20ef4abc447989a608f400a84390a3e15f42a1858d0bf6187467080570d6a11e4679957294c337a44f044d3847a147c26985fb002a3d342be84391a7205bc14f8a61075a0dbc1a793190c3a09643e5880d07fd298628f823d09a6298464980151e9a15f421c8e65212e01c42fd85f9106e384c02448fd860e23f2709c29f077e38ea6d7c61911a1324e00a84390c3a42a2269c23d0a3e005421c90971e9a15f47bf85a12632324c20683bf1b5e10e486482590436425c28f8f4d0afa3dfc79d84d322da048c9b083f91c261ad419a4daf906e005421c90970a3e3d342be8f7f077e43241328821158204a48114c93a632005411e9261102a10e4864880d17c6425c038851f1e9a15f453082612336324c4f89079132a49140628daf21f5466e51189c9132e27cc1898165222e03144ef8daf812a3612649c51f047a298400a8f4d0afa10e484b8f7f0b4212442fd92611022203464988152192084412c826117c601c48b6861d0ffa2db437083331b5e19ec89294249b5f296c892919b0d9246fc3998daea337264c4c292ff1301449652d86b5040e08340bd8019173a0aac4df8983013e031a649c6a70c32324c7f881c11dc93a460ad8faa84bf0f0c178423da63200542159125047a207412f86d5853e4bca12fd125002a08f44088cd10bf634e4538825f103a17e484b80711cca0a7c36a8e90a24b08f43ba8265002a204440e8731224a10ac52b8cd11cb616342c785a50a3e4bcc1a987c706b2105c21f87eb22cb194c5215125847a1dd452b801510223344944912489bb1374a435125847a099400a881d219144363eb8a42a193147c29e90970afa3dfcab64cd18b8e01ec3fa87f919a20914394423da632432411e50ff8c423e1a864c58f0b8a0efcab18f6710413f96a158efb1c413ec625b84b10c1d3ea635795669f0f114420b4f47890a121c01186ba9b8718ac52b86910ce607049524ae3a53e251451d91fd1395226635d80250911134e01d84351e7508f698c83bf047a0a7c2698dab069e086ca6a44d38a3e0054a328e55053e370c72d8899077e17ec2fc803b086a05bc84b8e6500e2203c52b8e91150e2ddc1b78597069e134c12c84ff07f20bcc1948ae3148e288451b899513ba29244d794890f2a027c8924ae38fae29345218ae314753a4672a88371c77371c65dd09b2635203e31088d0847b08f471d880f002a10ac6e18e5b077e176428f853d1e76154c2be81010b424d846b78491042232ec5108e91149132ee36491bf0fae4d92407ccbb002908f671d8dc31cb60efc00a883710421f0c65d823d101e408a11eca57020200fc10d834f047a09b40d18f3b0832567a79dc51f0a7a451c84b4cbb807600f465d4e3b9b860efc00a87cd1c1e20dc28f842b08a2188433c841704c2556a6e1c899002a2e1c3fe8fe706fa0dfc65dc43527bd22661df801508b2147c29286e10e4a36dc65d82a328ca0a7c45991a906f62d4403d8e551b9e443410d8261101a00fc17887cb0956426c3108dc314ae01c487d92f90c5a22640bd81d11f1d226684d8e3b213618ac31684231196215444c8021173a3a2479d8a22973b26145ce89ce9e773a244cb88fd13e53a263998a9f0f1e089c63a4e3b9f0e287c6d7c9db11fa27ba65dc3bf19760052668c51f086a1314a4685a0997710ac9ef948d15d931a63e7916497c310cc32147bd8a1a4e1c34392731e1a194c1258c1b0886218a00acbe10f7a0054a8d957500912f86a558014970320ac75b49359f223ea23dec68f00291e9e19082ea8d1f52ac98c442f8d0a1a2c5024371946a27fc6a58a1c85df0ef479d40d18522064c107401585de171c2e28e6d085e034400a83ad06e21ef4347829f27622a1c1a7910d046a2ddc585928f1fca4e0a347c0d1085e0bbc73685c5002a1ef42e383ad06e2169494787a70f9e372415093611ae61cc43bd859309f2015c52b8e5b0d1d1ef61d680bf105a0a4c41288230eca1f0c28b91cd0f791e9e1b883c927061e9c947928b126a1874966493594be0bec1e4867b0d7e) (q (ReplayFast.packedGroup 6 0x3e146d08fe9154907162fc8457106e00542cb81010f960d0c3fe841716925392075c5fb0a4602cc3338029077e208441b80150afe39dc2ec8621050e19c4a9f8405034607142d080b701d63a6c77294fb1fbe552c3708e9b1cd64f4cabe8c252ad23242059c3bf002a02cc41b8e0f10424a3435c85630f7e0a5c68f40b381661f3440693250d7102ce73b80b3033e4eda100ca0b142a27e48268a1081670efc41087ef0a4600541008b4901661ae401e8aed047e372421e859707e90806370867b077e005452982490bb236dc08086350b422db41a98491081a08441308679251a4e0c52d8b3b00b24a2c97a86c9237e30d49848cab1e863fa453d8201014a3bfc55b835b030243340bc42018a5601c481f812e81671b8433d80150afe0efc52985fb0bb22d2401f86c10d72513c267862126ae203c20b80b707ea10fc13781ff04024b6caac95550f2a4fa428689fb2082262200ac23d002a1d6466880b31bae0052059c68f002b0054215823d05de20b4059801514e21054736829307020a7c1d684d322760ffa20ac41505de147c2cd859d047a072cacb42ef802a10ac00a80b314e2120c2e28e6d082a08f465d8c6d053e36ac17784d31b9201243b2829f1b563724024851309324c74709823b0f6d126672a80710a7213f424744838a3e10547bd851f082a167411e8ee3082a436c059829f212e01c428f853d0aa6005469c94650b3608f465d8c6d0906144c24c84f1091200fc6d584fd804a4d9c179931a8907147c2ce81030b36012423bc29f15c6126c6d5433380464512059c015085602ca136d0db016d02ce1368415002a08f419980b3105a0eb441288230eca1f0c29b8e6d09a60122199c23d002a32ec64b861d16f502ce1368415047a120c64185c91cda0bbc199876501660122199c015047a10546418e6d05de120c2e2826d0dd60ccc7368cbb0a3e012428984fd08ee47a227ec025089e122223bc5132a8e11dc81384fc890709b420a8015047a32ec28f857d15ee1714241810307821bac2d18f67104610343d184848907105411e8015197609b457b8e6d05de172463684828dd7040c1e08f67104d120e2be81710092144c24780230dd60cc403880b701d911ee2be9006850f1f3472f426d847a320c73682870b9210540e58767002a32ec636851f196e0efc86d821b104e09b43df87c30346547c6e483591ed211ec3db894f066655fc241820f1501253e2be854300e2253c011848b25e210fc6494c83882a320a7a3c023041132ee35580be882b0054215841526311b563af86ab0ce5105620a8cbb077e1b5265dc4151a7217ec00a8a7102de08f484b8cbb105a0a341da8401056e0ffa65dc415212e00545388e65279208f46368071077e0a7c65d87cf05d60bc415b8261069d105600a842b263208f400a851f082a1ac430e8ce10c8e547c2a9857d1cda425c8b6819b05163d1c41683b522793d1e7369097047a0a2c7bf8071002a0efc5b68353066609848924f3b864e008ca854415847a105473682870b1a1d9c63680150a3e0efc10d92f304da1f1c87f8417034610fc6498f2da37628da649cd991c75253e9e092f10fae4d04649494b929e3cb44a54e3ba21a28fa20ac0150a3e14f479d90970afa00e48b6811d0b42105420681a10a3e425c03880150a7a15f42a9823d0ece31b41df945721922db456087c304b209844168e7b066602fc1038e9b263538d601191b69c431a644d84e139ed23882668d4271cd908f611e8cd12aea52ba668d4ab047932be1998206990714dc00a4b0b8786481a553d36d1906260a53fd26119a1226601181c688f31a9c30c951e86ef3cc40a58826850b0cbc553423d850a08f4657829f1cda0ddc2698dc91c26012211ec01508560a1414f8caf1cda0ddc6e484d30b8a29fc11e8479002a29c40248a8327921efc20888f309de22640c9943916164c749c682f3263d37261df9454995f08f4142829f0a3e166c2ce810327de0ddc8138ae3aa4a42ea53fc23d050a147c14f85c70b3a0dec5c3859b0206513c11c834f077e409a336c7331cd2085c3644479853e147c407428588f20a1428f8dc8850b11e4709801508f210e428f82850a8601c411e853715c619b43709343195e0bec4bdc61d14fd19b611e8479002a10e429b8ae31cda169433687c309a634cc3f58359069e086c024466d847a11e400a84390a6e171c571866d0b8a39b447987310ef625ec30e821b1046547c41b867b1ade164c02b843f0fae194c51f428588f20a14709c015087218745414285802a15f411e8479087214dc2e3866d0b8a39b42e482850f7e547c23a8d331ece164c02b428591e63cc43bd897b0c3a05bc411951f106e1ad419a828495c719b42e38e6d002a10e428f8a49149a290c3998ae3136624344f08dc98f9e33ce1508cf895c71ad471a466d802a10e4353959a8a6f147c872859c89a70f04081825088f311e42e38e5b0e4a08f426984190a6e067c3368a57250d19b600a87cd11e61dccac344d388f2171c2e2823d0a3e134c679866d0f9e372415083bd10463cc43e58837200202c46b982f123820722336c4d319e6295c23c85c71cb639b411285a5002a116428f852515c647a42a9866d16d24db49d3912d28121f5c4b88a4713ba4a4c9c4813d1c2d2b8e72d8a49149a24a44bc89451476272c4cc8a4313c2) (ReplayFast.packedGroup 6 0x2a7c57281a313b2097e3e7829d04bd20461a18a57002a294c2ec805905461a04655854b087e2d0c12485c528463244621817b08320d0c52b8059002a294c2fd85f9077e1f5c3a3809514861e8c3c8cb1929311d1e1df829f0bf200541bd8b51052e317c15e87fd0202024407380e3291e121a340ca1313ce28545088a0f0dc632446218733153e44c464e878f2436232c13d93228b8b508c94687ad10364bd459282010a9632ac8b88c5116324ac43718733153e32743c7921b15ca09ec5494343868601622ccc50d088231c41fac7470c290d0e14f83f485eb111c17a9019036a30d4461890b29023c8a02cc34300b2116400a8a53049217642c285c50b3228544ba8943124e288c52389f3139229048bb854b1956111c29187d70f2229343278ef3101a33cc4ef8c35014a0856375890b14f6085434047918a46288c2238015124e250c4ba8a15049217643eb8a4d1de6203467989df15ca1bac36386548dd7111c8bb8c35014a242c53d817903021a0677f8aa30cdb41dc30745998b0a00542ec805908b20d0c2e28a53077e166433d8a6514d61a1434f892312da287c49f8a3f13de512c4d69177274e32ac5218095052e1a0428287371b42183c0b285b51326479c4ed80a50cda42e41668bb318360f4c8668a9c8cdb0f341e781f50f2205ec37095370c9516661df801506861764a118599137a244c5b489c5137e194c32a84471956068c572809509a626da2ccc0150bb2294ca118343049216645098a2113e228fca3d854b19560c34223866d128224949d68a490c1e51dca6392051f5519b65108941124a005450982490ffe16143f1886b10c2011ca3b81390b6a529a2ccc0150bb2294ca11858500b211641a185c50c4a09243368599143e247449c91bf13d22a7c684830d22e21f5c51288110a0a183c37586149023112446788d5118a2134a40815d0a52185477f94c12405166600a8a53068616142ec805908b217143369423077e2d0c2a58cab0b321a3e04a89ef153e111c0d18ae509a6273a2ccc01514a619b42ec8cab012a152c21f8b4328460efc2fd85f90fae1a3c3998a9f088e2b943d18ef3101a16623d1c837216a27822ccc52319f20a5c29187c7085a105c248859709363f9c7f783530dc21662347c30d28f617646558fe916860054a1183bf0c4a1164340868f0a0a1cdc6d0860f0dd71e4c9c383d30b6a5252347c30d1956025434085050e6e368480e879302ca0f3c4d68993059a479c4ed46818a963fa45a182490896233c46a884d28ee04e485c8efe8cdb00542ec9423077e246c5058a11153e342431ac4470346153404a8ae509a6274a2e2ca5314ae158ea118249077e13f450a8943124e288c52389f3139228e4520955528f63a9c2a68b19061a1de49f88c81012a306c24c899710c626c48f38c3513bd13f6a1184fd137a271c498891316d2504c4dc89c5138626fc89086551e1a194c8b88447195609ec8b3921b1836028c54e44fda8461ffc27e8a13124a288451b92c128f6156e9f58ea7185113f6a1184150906248450e8a350a9632ac54f8447012a2b940d189d909a71f3c6c244838dc61de4628863301d6287c8df89e91a1249348b885051836233422440eb99220614371863318a21de46218fe90a9632ac42c947b125a306c05188a511ae3ca410b873701d5105649b8a0b13ce283c50886e31c4a32446218733030a311a1a1c05906861f34353956686871f3402c83430cf6559a1a1c0150eea016422c8a5304921764a118343142a250c4938a4713e6272451c95551d4e31741868779087e4fc424c84dd13610d0e00a85d914a6508c1df87cd0eea208441b8059082a120c1a18a2113e2271c51b854b087e134c4d784dd8d5e5612269c30d0933062c79f8d7886871f34ab380150bb2120c2dc85b50f9a1dd422c86af06863a6c94a8c43179a152c49e89c313564bbc296843f0ab652ec03c86210cf2068c54e817d03b50d0e1df85230f9a1dd420c8343101d120e3e68a13137a283c8438fa9134910f62a58a0a882b01643e68775077e208441b8015253210641a183f58a46203a1a1c5230f8e114487f86790b2e126c1308fe706a50bbe52992992846183c76d80b307ea0d0c17743f5940a1174aaa43438dc65632177c3431a060bbc4dd4343940a303c51c42efab1a340c75d862d27b227ea059d3e91429016612485d9002a0efc059873110221dd41a1829714a616143fc932506b23f9c52b945d09560164946928b0d0219541b88653061a08048668b250ef245c460d88a511ae085c76a80eb8d92137431540b3877e17e42ec801501d61f3440687cf08ae0d0c14b80b305dd0d0e94787d725e90bbe52987f90fea0d641bf86e1169253bc9468a5729f2206c02c928b28124bd43d69139040221646e1423d885e0716500869d148103ae1df8821106e0a5c07580b30a4608f40e24297955e163c576423d81d617e422b83bf104220dc0598e77002a294c2ec85850c3a295c02c928d25164bd43d6881b040245c411e8fe70fde102ca99423d964a1de46288c1b11ae22943fe86e11b8618b4607818513f62814587866c838b20dc0e285a124c61f2c24883bf15da005452982490bb20a8424d8fe7007e3fbc3948353020e1b843238211251a05ec52d938316764a2c97a9423054e0aac364835b00e246fc0978c3502ae))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x209c9aa87bf0f231ad4a7695388e8f28445098a150e6629941e4893712ba283c3408c910dc6421c0c28c471d2518d62fd8015142201641df866714ca2854a558a130e66194c1df8667142a257448d8a530c6a2a7a392c4472125199e3b38829104917ee65b805980b24c6222ec5550d0a340c2948fb10a5632ac2a58ca31eb218440538447021a17541da8deb000d0ed60528447014e390c34285551d4e206c39f865485fb0d6491e42e180260b8202cd4ab00b10a5e0be8f32851b23fc53d419f86020b3202cc19f1442016414b8b28833f067c00a8a5300b209242ec82fd17d21d9c416828d017e16543dd84ff1be20ed49d6860e876b0f246558fe90a961f5c52189e1088e183c30a8ca3014e16e42ea42fd833e00545298059076a09242ec82fd08ba13742fcca470b2f1f5c52644dd879213744a08a3f275a14ac655854b0c2202ec22381332495137626e868522191376655942309a702545a187d714862a7c26e81a309a51376521879113c1117602c829790560ed41ba82970ff10bf61e48015142628545088a65042a2f8c6f742158e66283c3718c9118861e3c54f9131044e074c45d827e833f01648c08e8f042a005402c91810eea32543e68a53076a0f242ec82fd2ace17642a5843f09ba32ac5a183c90d4e1c9472d819f08ba4a949da87d7138e16dc51b89af28f60c448878ccf12a1117614f859685fb294c17e8a47275a563a17ec7750fae152c21f8fe9195609245268a071f22309428684411476185430c81331ac629842ea4215802a01648c08df080b3016422e8e8f002a016422e85f908b20bf405f8a530f06176410a85fb077e0a7c6f882491686152c6558fe92846199c9d387d713e228dc9d691710cfe4fcc81c93f08ccf02541248a4913ea290c51d9171088e19fc628866713c21f3c58582eb05e226cc1798321034643f464089988ccf19fc22380a5014e29ec4858aa30dde20422fdc61d29b2535ca6a4215802a176402c878314a611746f885f908b209242a58cab1fd2508c10a85b7185a183c3088fb109ae143c0998a8e842b0bf402c845d002a17643c18a531be22d0c2a58fe9284632ac04a843f0bf211641248a49139627d45219177088e17ec51d866713c202940538ae50429199e30e83bf0a461f3c15082f104c210b4aa983568bf719fc628877900622a8c4728a7b0a1e52ca2fcc01500b2117417e85d914a6510497a445d877e0a5c7cb42fd85fa1f3430c852323e217e42fd805905fa1a943e686192a8210140568ee485fb1f3402c866700b21f341df9111002a294c2ec8df105fa28744ff8a3b0b6e14a422e854a85fb005402c83bf0f9a44446f882fd14064eb420f930a85fb01643e683bf22222ca400a82fd0bf201641df87cd0bf6294c3b3880d2b2a1d1a406c01505fa01641df87cd1a8e294c3b387a5033e1d1e14f85d90a9610fc2cbc5230c4219e420b82610b2e0d5a17ec7cd00b20bf4333ccbb2acd0bf600a80590bf6148c33387cd077e444417e862126ad0bf6198874705fa1f5ca824747805215fc6c78171024639848a546678d5a199a1a1cfab1b15097e84389ec80b30d0c02c801514a617643a3825f143e24744b089391416288451191bf13d21a1454f8d0903460fd4594940f102a2034498829d12fe0ba44d382f30642327480e898d298233d2498c9fb143e1a149eb81970d6a24c420c9478926314b4438c07118bd0fd68b8850d039a1a1c22183f484bf1d1c1a18059002a294c2ec825f0cf624c4520842f0d1a26c40cb8b0f13be328c4388996926319ec342869d0d3e28044d68931161f1f3ca4d4931832e4e2c438c32d0046527a12fc0590e8e18941a182a3002a294c12485d904be284c4a0897113e228fc2a6854b1c7245c422383c313ba148c965425f8e8e18941a180590546005452982490bf617e42ec825f142a25d44a189f314822c642a68e3922e202541e1893113bd0f0e65180a7014a29ec43888c5010614b47d8842484bf0d0c02c801514a6176412f8b0f0a9a025412487cf053a0f0c17582f116160bcc19081a3153e27bc4c989ad22e233d40b2809d04fa076c2da8da123ba08b42384b0f8686097c00a8a530bb2153404a942316861d1c02c82490bf617e4540896b077e2c3c4068ef30f471f5c3d14b0f853e2bde2918cf892d715345a1879108b227bc9c58aed0a0a1cdc80e8793135a09bc0cb86b5065a25aa576c54d014e3fa4549c54b2122219a540ca531fd2152c2a6928d2706029c3c8894fa2e228040e684410b321ba4238425f8686016400a85d914221ccc329844712ba246c5298a9f0346153404a8ae504be274a3a3c343002a294c2ec8a5728461d1c50f891d1416288451191bf13d22874a2491711a12493478686e30a0a1e3c224827b23a51d1e00a85d90686295c529942300b20a8c12485f90b8a1a045a1854b19563fa421f80950e8e291c4f88a3f146e45c458c8ea7103627743e7829d07860bac4bf83210d761604012950092631f3c1df829f1b8e0bc441b82612351206e05380a5290a242c37a8811830618b23a3c34314ae005452985d900b20a8c340854b087e2d0c12485c508b2508c4088a4114721f5c58c8c51149a50a451c829f06f62e1c6e486e129aa18b4214817b0e8d20461a18a57002a294c2ec805905461a0465580951686508c4088a351632) (ReplayFast.packedGroup 6 0xbbc1fac3f514721a5c50242efa5320bbc50a93b314710bbe5299299001e04c4333944d05de20343b381570c1605543c6906b012a360ca7b480da9e625323b3ca591d76185ca5f850d1f5627eca3d89ba8ccf284c9f4924d141d120e30c8ca488ef101c54c8635184e12121fac69121b90dc64f28c2513d901761b894ab00ba3a3a1b8c05906e20a8440a437180b20dc44068a5b08ee017465b86670ece15aca5582490b0a24744b08939144226fc4f48a2313aa46fc342865327ae3c642418a1d0c3a1e444fd850d07ea3e34221938720223ce445d44838d0a15ac3718c25249a24bc241860715651d9e02c8cb700ba287a2fdcaaf27dd11de00a805d14150bf6646865105a1085603b82fd2755072e47c875280bb17ec00a821514a601641df8a8f00ba1d9c05f88270f7e1f040e5847715c6190c20384cd26412b8e3938719020254a223bd53b2695072ea5581cb1c7619fc79641cba95601640e587830492005471d9409163211dc4b890e9275a292451b89f1083e1084a3b9039109a54544728163283511de02c81cb08ee2b263eb89f488ef52ac71d87d7163250245a183bf00b21d9c41387c1009e09b48918783295609244bc89e1147624c44268a7b10c6239426e89cb0b2e169423b859a8b2f28ec6288979168614a4295841f00e24574287861702ae058c0b28c1b133206f44d9832d1c4d1376628877928f62a8a269cb4320e6306c118922a88af1f5c523405d842a17eca55805d1c761a142fc405d802a016410a85fb29560efc547805d0c4a294c1248e3b1592134c52389f12956292400a93ad21d225c47f48b430c4a01641df82491632115c3988a8d12be137222bd4ab12e23fa41df82492246209c4ee87c10f8624c442688cb08ae0d64800836f0fd612ac4e386f928f6545222bc4190c3a18941df805315c60d446e481210b2600fc20b84ab08ae116421244d39c76165c58c87331c82134a564c215002a17eca558a8f14a638ec7f48b4300b20efc02e862504920f2441b8823104a1f3c3988ac912e2291c4ee8b19151a19543298b0b92be1c92564ce3b151a2c642cb84d39fd22d0c7f6895f09a6153202eca530492396c52b8b431c7601741e48b0b12e243a49d68a49148e28dc21087eb0c5a4b048398ac89617165c5a18733153e1f5c4bf8a3a80bb0efc0278837104620943e187cf0e62099405b834f06b201743d1d33d13e9017652983bf0492013c0298b0b0f46194c32a8b191fd22d0c1808931198a336c02e804714f61c9444b87d7149a22fc51d4b0ba75a2924523909d146d2a3e10a94ab14cf00546f8493395fe065401f49318bce422a347c30114cd0bf62f38549014a392210ac0590bf6199c17e8215002a294c124858529560efc1b8880d13de2554499891713e627c449886850e6639043128b191a121a3c540c95f195524c65298a57076920361df882b06ea208c3e1880c876b2d0c7f48563163229844b88a3713e2271c4988d4128f615342a583b513b929867f48b430e66390454f8fed12fe27b44af854d1a824d6c4ec82cb22a125fe7f68c910dc631440ba878f03a6089c13f8e19115a51ec4a7c893031d158e7f48b4312da28fc51a89c50ac603aa333c767017e199a443c29d05d23cf41784371853e0dec40642fd8bf6016417e861d06e2206e40d842f0d0a1a343c889b09037290434e869f14021e444d6437185fa0efc02c837104ca18748d48731042a52ac2fd801514a609242c28b431fd2206c4a7897f12ea27242f385e30caa2a34a3d885d0ca6281444385490f2203ec858865f136125fe7f68fe9168618941248a8d1632257e2f3884d14f6232ca408d9b0c0e4e1c77f494f849225b451f8a41138a179c2f1947b117628043c889ad193a40743748faa91773e34a5e481b802a294c2fd82151fd22d0c17e83bf00b20dc4132861d23523bcc4058731295609242a6854b1d7222ec40d895f0caa253c39289de92bf27744e38c35198a4dda4a7c01514a608542fd94ab077e2d0c2a58eb922e2016417e83c906e21cc4779880b04ca46a430e8fe91176206c52d82490caa2a043928791133e54d480e86e9298251dc7d5481b9d7229044e289db186a206a45dc52319e5206e8b88a3f168609244a78791135a0f647d5901c86e30efc40d42fd842a0efca5583c90bf600545298249009e014c2c28a5716863fa445d873112be09948d482fd0ac62c64329843f126220443e782a1189a0bc4058936b01b6036435d9501256253fc1b8493192e2291c51b89c70bce41bc53d48118792296c5a18fe90ac6195454686531632179c4988975102124c62f383c914b63fa45a18fed008e29ec44b893113b241bc4db49319fda15247f48b4325b2331445f82f5138522fe648906f28fe063a2b1c96d147e28d4628856291770efc02c881b904e1f0c40ad461101920464ef8a3913921716a3d946e8ac728fc51a89c50bce178c3bc947b15490bf612485c508b2158a10ac5fb002a092450882fd13ce3fdc5f48be31426299410a8a148ccf20a4333908f04ba1ed4a838db48c6b2a6491c42fd8492005449b895d0c6a178c2f38047117e17ec508805929560efc3338a6505fa1d1a406cae31b922aba17ec0152956284c1df8667142a1ccc12487ff1c8227e432a880d04ca18743c889a526aa4b6403083a505f920361df80152246)) (q (ReplayFast.packedGroup 6 0xcc43478b430c4a01743ff895d09aa0d0c7f687470ece27144db8e411a122a7c0db8b0a8ecf41d47f684d516861d9c4ed8791076a1b9c3749167290a2ecc5594791a8ee12862d284a08ecf41d47f68b43126222ec1da90b90dce459c0188bb31196520429447479fda2d0c2b189310aae16e462e907d138a01dc7218a9e8ac73fb44ed8e41153e094c4af8cab02722baa2abcfed168624c41c984fd94f60ed43738ec8876b3fb45a1878f0f1a41dc8b3434380b2017400a8a5301ce296c17a83310d1e257426a8b430f061cc4399873916d225b44ed8c3528f629ec4338b210d8a0d0c1da8a0109fa209c1c89175217206ec77f8fab219a185c1e98794876b51ec61a8b4329160ed48b38d83039a15242ab434387b20d0a27ec7bf2a610ed622c948b04f60f3c77f876686631e0c00a8a1113a6299496c8201134a18743c842f5802a294c3c180e700b2161452b874705ea27bc1da8937139d0bd600a8a5b0d1e16145e687e300ba01644ae84d506620e442b18fed09fa28d44ec89c31c82342454f839315ca0bd227ec7830dc630943c78275102213f22b1c2570e66158a198ce8701d628d468589d881d73a1c83a8c9118a20cc475780410bce03ac78d495d8f06250e3bd8049127b040c1e088270f8254a42e5859c8e8f1e0c52b8a1113ce274c3a389378e6651aa073c05d00b21f34073882b0c7f208c5b5863e901b0a7440649218e723b1a488c1c32481203605787a68d1f005c009854f1271126637482790f1d11de4318a9d014a44aa198cc911d5e1a44371863318a23a1c83a82ef15461ce47a18a7a85df1b8c92690ed0f1d0ae600b8013191a24e2073c05900ba039c86d83bd05421dcc02481032985039e02c8d4f0f9a017400a82ef07220f040738ef30c32204c0248ff109aa0ae461e8331093211dc51189f313be27244bb8996893300a42bf8d8f02e2048c05b914a88ef20342bf8a5314b60cc423b868f1d0e12644928941144227744d789c72b2630d48ba8f71035639ba406c69d0d3e268a347c331005215fc4f489cf1372255c6c18987012a4b6a24cca5b0fc63a1c24c89bb1226267483a893d1d9d126652d802909321ce413a879307b6055c6c7850d0ccf05944c4449994b63a1c0148ebb093209f4818923d07b641ec1ad815702ba363c53d890f13122a8c3738ece89333a1c4d3899f1346244483a8c3514f642e477f8aa30836366a23bc91b12ba24dc5058a1313ce274c9f489f9137a269480e93a3186a3b3c39c83d90dce2a9215cc6a92a79039e00a805d00b2353c17783910782203454784590fc6294c59480e712ea250c49389f3148e277c51c89b118661a3c34c84d518a241d4614869918a21de48ba84990356510a073c2b900b2353c17783c1101a2ca400a805d07222a3c3f18a5308ee199c15180e712d2276451b892113da26ac1809075193a24f691e88b98dce1ba442340e785460e443f18a531fda34cc26a845301ce24944a089f1135e471c78690751b721bd460a40e786f60a7c648924d188605ec27f841918be0af477a80e301ce121a333c0591a9e0bbc1e0880d16520ae41c8954d0cce24f44ec892113da26ac4e193a307b240748ba8c351171199e15c80591a9e0bbc1e0880d16524ee400a805d07222a3caa68a5314b62f24619866712623fa45f1947b278227c44d78f5d059a0d6c45cc1ab1f550ae602c8d4f05de0f044068b29002a01741c88a8f0fc6294c15c89751286249c51189f3148e28e44d8868f0d32314483a8f4311720a8c614cc15184f1bbc4a54c159e36211c13883d49173291c36292a485730bbc1e0880d165211dc00a805d0722116432687e314a60ae41518c15009228744b4893d13b228dc4f689ab25de135449883010e7248f483d83db15da011c30588b90f2a1ba41b64c1585720a8c02c8d4f05de0f044068b2908ee0054529805d07222a3c3f18d3317c624944b889f1135e471c83a923d1d4e211c37a894b9d5e18b215cc0591a9e0bbc1e0880d165211dc00a8a5300ba0e445478a5b12960ae40248a1d127a276451b892113da26ac4e184d5186a1ce41ec8e6f05990ae652d8391186613545f18a21278227c44ee89af138e41d461a835b05722ec4a8a4be3988610643108a8296530174357959c951f1f8c48d895d0092284c4f38a1513a6283c18086e319221a447578b2905462a3c4d2827d247a362c83d850b108d2ca64de928522ea068c7544b0f883e323c296817b10e12a3e1bd829f14a6282c50989e7142a274c5078c9102f6253662f82bd00e20cb447e898a901b148c02e8059101a0bba40ac41b154920361e08c33002a5514aaf87ae8bf711dc7108a3888ef1a7c7fd42ef8a461f3402c82ef08ee1a9c30c91f10f22509223bc2ef0f9a016441387311046353c3f1801514a601743ff85850bf6040c310859d0b462d4420685a50fe22abc3e58353044a084423b86af101a4a6460a89751286249c4ef8a3913622724295842110b22acc0408c1b153a069c0bc447788ee3582406c45914a619ec35792992a9a3054007852b1fda3f1c7f48667156602040188c1b11962a742128185192221aa333d413282117ee3b9804885df1f3402c88270ee61cc44118d4f00ba0bbc30c8049020616742d185fb080e1fb43f88649046a0d4a177c05900ba005402481030b3a2d442d28aaf044a) (ReplayFast.packedGroup 6 0x278451d8049060224c462884d520ea096c294862f0c5614b41178eff109629ec45b83f707aa0a941b6425b809227841c88419083e281c65d8ec108a6144c723848911322662075c0d901d6096c3428e3a84b70364747801514a603640758783106e37c471d82b9168608044b889f113ba43a4250841904b60e44685425b80ba016441188250f7e1f046d942018fae0bd44f040eb8f06039e06c883700b21f345b5805d04b5036602c80d910560eb41ba88230fee1f0c8e68aaf1709036e0d18c4c81b303ac3e7805d00b2080406c82fd1445036610080eb0f9e0164073828d15ce13f400a805d14a6436c1de873109f213bc2b180d905fe10ba06cc2a1077a1f3c00a8a8d0caa28140d18c4d05e202547fc832701b2036c24684870c761aea146c05900ba1f3c14691f321d50bf68758ae723e50bbe83d8bec851b1f3c3bd91f5104d08063c180eb0f9e039c02e8059002a436c1de82a10e621dec27c84ef0ac608044df8a0b13d2287c342865503463134178809523c6263419380d901b6507c4d382fd2449080600a805d01d60ef4073878300b2436c2b1877b09aa294c177820113ce27c494687470d0a298432e89ec8403005452980e701d601743e783bd00b2436c2b182ef0e621a147f682a10fc61ffc2c282011426271c57b947b124a1a142ad8a368403005452980e701d601743e783bd0f06016486d8f310ac60bbc39886851fda1dec26a84ef09f213d41508585153e068c62682f105e602545e68201051a32ac1e1928b0e8e1a14a048a9f1fda504c4e195351cd2486c1988a7a87871a14a0482771fda51ec1da86e7290a306c44183c2840300543428783040226f420a86270161105620a8a0f0cbb1b8c734462781b2036c17ec48d0c76121a177c78300ba016486d877b09aa13d43988015142228fc4f7944b138a0a3417e82ee8ac70dec8d48b5102024f9c2abc23504450bf63c1869d14ae1d1c50042efa8f624fc4b6892304ee0ed445d82ef0dce216c8b388c70f260bf4a408d9a85fb181ca60428da8ee169457a40eb81d60a347a88a46851b03ac1468f5114450a36075828d1ea2277a146c0eb051a296c18087b913e50a3602c805d01ce03ac27e801514a60a3434782fd0d1a1a2c7a889f3140a295c17f8ef30ac60e4440981b705a6027c2ab456380ba13f4345868d0cf612844988b4312ea28144d882ff07220b340d181b50c9e153c04f899700464584196856313910bfe52b805d00b21d1c3bd82fe8aaf19ec50289b114ae265c01182ff072245d44e4832d29410bfe52b88270f7e206a17ec4a112622d0ca3682fd13e625543dc865d14f626e426e89ec85fb12844988b43002a0bf432a8cdb1ea216144ba89b114f62b947218885059e0e441e189c9053e0dec8d48b511c1a0bfa1e1d47b17510bf67a889750aae12844988b4305fa1b1c57280a5013e218c4378b430cb211142a4890b22e205e4041947d0785155e250893116860bf43638557036a0b2c2b1d0b91e4d155e5a186590a921baa27ecf5114810a3600a8f51142903ae073801514a603ac51089dd238e28fc14684a1888e189a146ca3f13e21f8c3ff8585051a0d0e0db839305990a36498897112820a3217ac7331fda2c6454f8e41168624c40db8ae514f632ac449895f0dc632448378e8881d71e0c073801514a6017402c80eb123a258449c8a0b13aa27a48df8a1f06021a1448689a7153e06dc13b894309aa0bd44df829f06f60d0c0cb8c5f057a01c4196898d02ca031404d8a7b1dfe14aa1a1c6851a1228743718c91184a3a2422488d3112d0bd64f48783237e287c3428015141609dc662893912c2247402e8f27026205741ca80491b0604ec250861084ef09ec374878e81d71e0c073801514a60bd414f837b01d6295c342869f13de276c4d6819718be0af4038832d11fa264a075c2f50f06039c00a8a5301d618945e68343057209dc4f78955251a273c3998a8d153e2c640db895f12d509de1bd829f14c600545e683430c4a0a8c3f187ff04ee1ccc5468b191fda1d9c2b1907509fa0104a3988b9076913f683a8fed12be155c0ae84fc8aaf3e141ed827b1e3509de1bd829f14c600545e6834305461e0c3f1805d00b225b44ed89431262135413b855720ea0ed437386e9108e459c1ea455786f60a7c2ab810702c641cc8ee8197253509de498896d06f60a7c15187e300b21cc439c8a7b10ce22d44298681072241d43c8923d20620db411882771d9e007a3c8c9ad032e0af4566832d13251a065a8882702021efc5a48b870b4a34d4967434386f60a7c50889e713a62a7c9aa8197129903ae17a82a30f06039c00a8a530d020ae45a180eb13de273c4f68733153e06dc4bf40eb802a0a8c3c1868106f60a7c1a184d501d60c0452e94f31a1e2762075cb430f060a8c0758e410e662a7c3b394f313b22a4473495350f1e486c13d8c788ecf1ccc7f68a9f1a1224c496c8cc5036e1c9453d833112bd03ae5a1858506f60a7c3f1896d13b628d44988c9101d605ec1c8839318be2d4453d8071023a14ac94d8eff031226b21a1c78300ba01644a14331912622fa17ac0e7002a294c02c82f50c4a0cc45a1868f068627bc4aa89cf0d0a39043998a9f163206dc5728a808687039c02c82f50f0601741a186850d3a28044a187478c3a54c21a1c0e714b6016400a8a5305ea))) (q (q (ReplayFast.packedGroup 6 0x42a2340c01513c6251c98089cd0ab628242868f910c2a24c42a58ca30882175439c83f72579156e30c86a70872191c56a909889fb005495584fd002a156c3408a7914ae17643ed892512e227742cbca3f1442157c2cb468194ae176400a8a4513c649f44be892b144e3d942cbc653088e424c32a44fd873e00542cb855b002a13f434046eb9ffe26ba340c0150c9a0f242ec8a5328461a043ed83751426277451b8a2127863ecc82080a727121bac4e3832b053e080c5ec860500e21354296841f15d91bae8b9892528f61bac37a8aa32a2a222c7a246eba47e5454363c18d15211a06529894713c6292c51e8a19144e4bac648854d10fe05ec052865d201e273232ed47b1259165e2cb8627948e00543ed8a4e8b2f005427e85d9073e165c2fcce710792171c00a87db254228dc51086e10abe48fc49887db0bf2392c26f45f99f664e245108941017215f43cf8edb1269165e2ec8015149628f423fc01513c6310c20c84df213211fc98083070116266a23fca271eca278c1e48597139a022c23f459798863ec437189e30a4a1de48438597249a1e3c28683f7246a09fa2cbcfb113c625f44958bb10b2e28242be887e8b2f14347c88e190f290e7e1cf80150b2e4aaa1cfc39f002a156c95585d9002a17e431394f113c5189e52b85d9002a294ca788a451432251c52582f585ea289a2fcc015106a171c03d8a7f1e0e42640389588873f0054973839f0b2f005441a8ef2873f00542ad8015073e4aaa26ed2e914790e7e26e839e878705745c98c3e873f005441a85d9073e1b842cb87f906f60f0c27ecd150d22189a1e1c8350ff20d6427e85f9142625044b889dd238e28dc4e383c3227117e62fc86278fb628f22fcca5b15221f6ca118a19128e0f0c4e64597802a163c5578f69047241541a98601078d158e50c93371479156e6958a4e89fb4bac9b893a925d64dc45788f1d0e6a0e5c8e391d90c55137600a92ab002a20d428f85c71e0e1fe47f38af31f1218043d744d38332191223bc7cd1aed115e3b89122885f10646cd4415a3d6367c3c643c390b20aa21a5c2fb1d9651ec75384a112622a92198c16b1b7d0bfe30c86a50cdd0bf614f82be843b10642974201a82e14a2075c827215a208a073c73f28d503664169380817f071c033405d8b4a41f202cc6230e35005600a805901b202fc3df87c11032017425293450dbd02fe05f801500b201743b788f30a4608743e3886481b3005406c87bf0f821f0c02e876f17722a247b4871b2815017602c805d00290366870801480bb0174a5640bf802a017402c80bf0ede52b205fc05d00b224f405f80490f7e1f042528fa516b902fe02c805d127a209c40f8049094a148c57a85a30fda0d2a00ac0e7002a03ac02c8bdb105a0ecc3e788271e62036405f8e3b00b2209c0d1873104021f5c5a58a4684032d2c52640bf85420ecc3e790d91899005606c8e8f002a016452980d901ce03ac6f883ad00ba080417e8457017e20b441187bf0f820cc417f8ae30c850bfe1d6882d104a1cc441187c3002a0bfc1b78a87069e0404a7091ec8663005454a42ff8b6e2e349d384a11ee61f5c4ee8a37138e24c433f86551566390a17ec01514a6036407380eb1be208041d683c900ba0bf417f836f053e2a1c1a7810123da066411142ff8b6e1f5c5c6907d1c76308c34784a11ee6277403c868508ba0bec49893ab0a92194c32c873f27f10bf62db87831cb64a6483e87d7274e1fac25089dd146e044c4988e6912a61084116951484030eb402e8059128a29245218201149a20b441188250f821d9402481032a52126c2d142018d0a0802146c9d505f626fa136c9df05f6272212dc691258103ae06c80eb01cd085642d8c1b108211dc052900a81d7005402c80eb0f9a01741d688f30ee6012408182151756543210ac59d0f92530a075c7cd0ebe20b440f40e781ce1f3c00a80d900ba016486d83bd104620dc3b2825a81cf036474780d927a2005452980d901d6039c2fc80bf14ce1e8c10a85f90ffe1a3c13685b7185a24c4295841900e23dcc3eb8a3f09420a3434689af28ce271c0cb864b0e324c72146c3010a5601c45a1917b138e0d0c180862514f6219c42688c511f61d4c6628841014a352c1688425035e12ac4d78197263909b65248a43051a09b43458747140d09b649884a112f21a3c5a1805928da29ec136839109422d0c685426d8eca209c30e87c115c6190c20c85290b4a3bfc11293c6842b1e8c9e88e3b0d1e09b410a867f12b108561808b43163216dc616852b0fae25c451b917b1d4e40e420f8d7d042a41d417e4215860216dc81c8ea712e214ac4988393042a5452136c3010d1e2d0c71d85f900b225e45248a3b094224c433f8c5128da29ec43184dd09a6272c146876504da0e4483a83d51e36089c377862c84db014446f8a3b0cfe29244bc882704da1f042cb85a51dfe16742cd822502021e82146c05d002a096e464804881cf036474787cd00b2039c3af88270782017412d867b2b39096e00a8a5301b2039c53387cd00b21d7c413839101d60ae45a1825b12e24eb452489f113ba471c83e917b20ea271c17e828d146d0bf67539039109621d41678acd014a020a12dcac914ce1f3402c875f104e0f0402e825b0d4a5672146c6190f9a30f212dc7cd00b21d7c41383c100ba1f5c5a1839112f2) (ReplayFast.packedGroup 6 0x24d60c9828f2905234e01980b7050a055c011832f01de022c45fc07110312196a23861d053a3d4a40cca5311a6180c4088a0b141a15246b545ff806602dc142815700460cbc077808b00e217642ff8e950d5e22bc5298603902218446ff8a168bff02dc142816b00c500ce05b828502d6008c19780ef0116035c1c280330bfe22fc01f8193051e520c99f86af10ca22bc40c86028bff113c031c5ff002a1812019c023065e02dc06b828502d624d4228844f0092018c49b801515de00cc0c9949e926f02dc142816b089e01241d480b7050a46445a849358046035c1c288bf007e064c80748bf8852122c24386b70a22523c26487fc90cb014c27681cf090e4884214803e90330e1441588b30f5f1fdc26885d281af0cbc04380cd82da376205bc7af01ae0cbc01180b7053a219449a8087019a20641c293e7032607dc01f83f908520ebc2278dcc903324d403880b7053a219445f87af115e025440c4935816e0a7443288bf0f5e22bc06b8095065e008c6ec92f702ae234e46988f39672285a432c0d7011614842a18907099a519205bc865016d234e52988d31f6e2892469cc8d1a7e10fc5188dff185a379430b48af802a00ca432c14f24ea2a1a40cca531022282c69f8a0c902322bc29547af81ae0cbc3d7816b1bb222fc05780230292053ca4f82b305760d423d7c0d710ca206440888bf065e008c144820d037e1eba432c8bf01ae0cbc0118087019a2194245844f009202dc144950890cb10a4861803f051e219245fc0d7065e008c35788c9117e0124229848d09de53f45b780b6917f1abc197802301ae053c0b58dd908a2021c246848b098e1e8e86186bd007d035e3d1805106de035a3d1c023065e1e8c35788c901a61e840248453117e430c46982c503c619d43e3890691a71abc5fa80b6917f1e8c3578023085222fa464c1c10512083206bc0d30f461abc3d0832f0046035c162881b0092053c3108e1107f122fe22988878a2212223d1c0d701a60cbc3d1836f058a39141d68b6107f249d40a481e3110d22e62d388b58bb6182a3d1c32f01a61e8c1b782c49133472c35a94468f470cbc04a855301a615f445c88bf02f6065c3d188b521864bdc05b814f199207dc44c48bf8f8e495c5ec817b032e22d245cc0d7065e008c14a86b72906219486187a30a2a31823d1c19702f615f40698553012a1e8c21488b911691e8e069832f00460e145ec92f70f9202dc0a78cc903ee1e8c92c48b980461adc28a87a3091122d69a48e1b0a9a00d46ed92b32a222912457cdff0b4e28c244cd27501ae0cbc01190c310ca0a5405b814f07fa2d444184865903608341fc82e3039d206e029804f0512083401b83f890330cbc0118dd9091a122c0b684c70f73430c929803e8f471e8419780230f4608343dc87af1b2e06fc408c44f00911ee614e87af839e013c05b47a3887e025414f832f17b24d246468e1b258e0fbc2b247a1865e0dbc722479182d6389a3b3c31315f5189e30c86a70c85182e2ac8d9b1ad6183c20c90f48bf31484ab7455b853e0afc79b808d048600fa27ec1750496089c0dd88af04fd11fe496852c873f1f0c3e3932a83b3076400a92e683b3189c0e68015073e07643c8439f8a3e171c2cd8553080e137a0ecc1cd03b211fc9a7932d073e28dc34885f888ff1f6c0ecc1cd265a0e7c1e48015128e25f45258a3d0d221b8c64892eb0832137c84c807108fe47ac27e84590afa289c4cd85e7060e027c88b80c70c1649343ca873903b245a227ec691002a292c37191eb0b8e324428f8a090a1a49343ca8739044e25f44a38a272662179c4e688631ffe494223fc015147a292c34881cd265a11fc1cfc0151069073631380152556156c1cf81cd09f91d1e15e87c7179d073652981cd0d0a1a743b393f70f3e1f6c1ba87468ecf005452280150ece28220e6c015039a1e4673889e285eb15ac50941cd85ea07342cbc56b1c39073617a85d9039a1f6ca118375124a280c3a38a790b2d1d1e2ec80150c321a9c3008a2127c6152c21f866f0f861d1a17ac5d9039a00544a38a4b14324b84504876705ea29123b3c01525c2176430c86a70c02289c9f1854b087e19bc3e183750e8f080ca9886048e6b24c4513471b8102043c15441cd8792005422c871b070a07343ed958f0b4a53320e6c38508b215a4a118a4b1432340c28681cd0b4a16e430a87fd0dc22d243c6879524fa1cdc39c8a450e8e266c39a8087060a49bc4da474784de251c49580b902b6009c4318c1b04f226d43548ce68e6b251c1e486810ba91c6e22c85690e361f6c7d98a131282271c76d958f039a0bec30a85a50b721a0439a92a10e821b842ea95150f2a08a45fe471b88b215a4a11892b128e292c50c9301139a340c28681cd0b4a16e430a871b0d022ec439b85d510c62ff466e822d18351a0609a8133059d156e00a92ab09fa0e7c34085d90ab61d1c34293f68e8f39c453c8fed0fb624942cb47358a1a1c6e3c687198dc24a822adc5d90c321c6473880150b8e147c3ed89c705f6156c9ed8edb254218545a481570202465c932808926051a0627e85d90d021c6c00a85530aea3ed4504471b802a278c98b8a271f6a15f4a6f4681802a13f430c871926022734340869d0ab62822340c015073e13f430c8719139a4c041e4855b141215d400a8a4b0bb21a0451347198866)) (q (ReplayFast.packedGroup 6 0x2e4e5c9880897530a7c1bd8355177e00e401e82390ba62e1a5c9c7dd0e7628ba5c5cb8b0ca92e368ed864296d70a7c1bd901523512ce674a950096530dec3fb87f916362d243918121177d15762ae8fc51e212c760b285770c2d2c2e4ff86e314052bee6e88a0e84630aac15381130462425257cc2a70c5a18bc1558113046248ea57bc70d0c363e62084c73f02112bd63e68aef8d52186433a4aed847e0a6a575cb490e461c341bf8cf695c71ab48944ad587660b9a564c39122e9221638b8c7c8213183c30894c914f6142c44288d902122a3e24a8588951300e410f8d74950320bc6694a7f987e52fca6283dc94cf187c3ab954894c328642db8a5094bb1ba47ee49ab8f861efc1948dbc93471f0c3e0808d231125fe1c28717221125de26682c3266a14ec2e949758f864fd24b8c07101164d324b6c5210a8125a67b4812d0c4625a24b5cf69025a188c3248969899a101c96b803e92cb148421985451ed219224afc6992389257600a89d713d628bc51687590b2925664b2801512f925562f285db13c600544eb494da48a27c24a1cf010eae46d24a0cec1009124fe7428a50927b13cc1334937a7c2278249ac355069e052c85148d39ce6294245fce5914352266503841f1475221e4eb839713d520c64c68cc113d12066266803e8f5306fc5f747a393ee27346b68a508f231f6c3ee8a2c8cd74d9c01f463592123264a1345118de6488a265c9e31a3a291224bc199007d11f62218a7c88eb16b4a5a43ef8c5a1e3c90d822703a646521f0cdff1462169c50b43099ed2419a159d3050a59099e0a880628483225418441e58a5a28620f1c61916de29d41d88af8823f1144070c42d0911035e01f8b491ba502de011832f119200cc14a9267290601240b580b70072090c11a824103ca337c0a7857d0127024c07440b7804600cc14a832f24ce520c05b816b007e0684228842d0912035c1988403029e04a407440d78f52189a05bc03b007a14540d084370e4e19ac2444033927a047c357803308a21442019c93d04ce00fc08f842908a224f4133803f023e0cbc01186af119202dc1f787910066038449e8267007e008c08f86af0c6a035c19788c90c420fbc7c387c10cea0acc15d81e307f2100c1db883085670cbc5cc40d7927a099c01f811f00461abc1f0845101ad099e08f86af1269047e49e80330afa0cbc0118267070a132c23e8475023e1ee401f80e1032648843d1938d2739047e1c2832f05662f643d084c3023d0ace1c2832f01c20acc14483a907f10ace07088af070a0cbc1598b9903ee0eac1fc42b3807a0e142a98049020a125c3d082b3275d1e863e387c9082d0ace0388385056602d45df8c872629132e1338385127a00cc05b832f0046132c1478289007e1e8407083e1085231841f78489081e20649d781e310ca4a741d882e690cb20ac1db83fc90330a74159949e8f4302dc19780231c4e05ac1f744cb84ce0cbc26585ff853e2f62265c93d2906064c01f832f0046083413383850066038440d85ff07dd0f861c284c909961ff2133c0b7065e0f840388e2702ae00cc2be855304ce22bc8c887a11003285c5128a310b4e2f1a3d0cdff0c222d0474b4267816e0cbc1f080711c4e05ac49e87b90046099c106828907df10a41f7804884cf02dc19783e100e2389c0b5893d0f72008c2148267006e0fbe227888684cf02dc19783e100e2389c0b587a107de078c1b78267127a1ee459e83fb113a20c413485150f6e1c249734267816e2ddc44e805304d2099c031882687df02dc1978e27058a0fbca4143e1865e008c1f086b5288e180e14e916a87c30f84019857d0aa6180c21f881910ca386c9a493a10a564e7c2db8609147629449cc8035100238ca432c93d0d6e144240cc0330afa154c00a88110169180e1f080330afa154c30180151022282c6b58a0c8c0715f42a98e1b269214ac304854a87c300cc2be855307c210fc30180151c364d24295854b0b6e4ae22ffc1e311a6073a1f0c32f00460f8435a886487c300cc1f080e1127a24dc2ff80530afa154c05b8023103222fc44e948316ee0aec288883118c90f8649e89370bfe014c019857d0aa602dc19780231132389c40c88bf0f42227459e829d07c20afa49ec0b7065e021c0b68e26926f02dc1978023126e1ad4a23829d076247046de4937816e008c197816b01d2013c019857d0aa6206445f9483113a0aec469c3b1199122fe40c826f052a180c52b80151c364d249d0852d083214ac244939f0b6e13fc9cc8792913b0cbc011889c903322bc30145ff8bfe20644578049016e008c19780e90512206c15d9482903300cc2be85530c051446197802301a2144401f45ff865e00cc2be855301c21ee42ff86038c06204475045ff80c6008c45785110c6a148c214859b09921222288c0230a2a035e2148488806702dc197802301de035c14280710116055c01985110bfe234c40c88af117d234e28880b7050a05ac011832f0d5e232402448bfa36e122ca8084c701a200fa2ffc0b7050a008c19780ef01ae022c01985ff08a2103c20688d302ae22fa469c8af0b362c748db4511926e00cc011832f016e03bc045807101ae234c00a88af14a624f4147803f0a22123c20c852d1c3524f649b8023115e035ca4181930a46113ca7e9259007d24de06b80230d5e114c2468511007e) (ReplayFast.packedGroup 6 0x152c2a785db1cb120ce1918b708f770ee4855469584fa1a540ed47b5821e17523d9d0bf13ed157613e86a11b161b842ae43ef8b4e28ca1e3c67d27d61bd41f7414b86aa0d3c0a583c68f572b0c82a47299b6e1fda332c9c9130626e430589ba8cc727dc527860b8a1a2c7225dc351239a048401f416f897605ba300c5231665145e0d18ac889d711442158484897f01240e393bc88df090c0ce4263897e28a207bc61f081a03da059c0b30c1d07f61d5834e829f098c1d5804881a711bc0a780d30e261c5414f9106829f0e141948295105e2de459a812718b1034e1948621070a034c15f8e450f9247c2069c4eb0fda0ca42378621070a021c88f80d3029e1f04291840f0cea07044038b6a829f2d243f191f10f860af4121944f2042053c0e6859a829f2dac082804f29c1034e1bc838508de0ca427580d3029e1f2429182bd03ee0fe48c88350829f0de42378033010e2d24a7283290c420e1414f82bd0f96090c331944f082d034e88f832907d62e64019832903fa034c2bf80f081a70ca4069814f1b1d13ae14f84eb0d520ca41c29065057913ae23785170486065c27587288a2f0e1419482c5010e2d4c268803f051e083c06e840288df11bc1c283290a2e49bc5a984d10f72049c59a86cf1b6d145e237837923462d4a275c4d116a511be237918721f24632237c82b06f211bc354882f06521b8428b906109d5145e305846f0fda20bc41583850fc60de41948517058a0af4a1987c90b3a500c0e645178d52090c0f485230fda1f8c30085170b35180630081cd0c3e4ef471f80488c1720ac23786af004e1aa43f6882f070a0de419486e10f821f0c3328e450cc60af4910943302f613ac2d084071212513a237c7ed105e20ac1c2837906521b8423787c10f861f4472289ab057a50cc0bd824309d6168428bc4a7289d13ae74b8ed31522287450789912082276225fc691145d11be1c2832905fa0a7c2378a8b023a187c1c287cb081e19bc366835488df11bc4178379065212fc14f86191b7912fe6db93cf0e5111be1bc803b06520a7c0488bd886f30a7c14584cf098a134431085211f0e4cc21b4ca29145a3244517428b86523a34861866a81ef1b2c33740df851603dc06f86ad0eae0a543dd84ff0e1240043838a510e160354649861f0fb228cc080836917be1b4460080b724f20d4c1c8954e86d329443ec8a3306d21694530851f0b410da652887d91466350c2d085a31cda1764970860e81bf0a2c3838a5101aa1c243708c9313c61d5c30f81d113ee1f64519810106d211bc36f822101be0d7c4e6941906f20f1a237c70714a21b84382861f0eae28f418087d914660354083878312fa24ac3689279139a44b488783f70b762a821b4c28b01aa1c1c370861f0eae324c4f189f706021c2407b86ad097e0da452887d9146604044fb86df0442037c1af89cd28320f1c23780511b2512fe14580d50e0e29443708c9313ee1f6451981010e1203dc35687ab06d2037c1af89cd2832549c1bcc15315bd037e3f58d4301bd0da63838a51094e3492145c0f70d5a1d5c30f87b3192a1d5c35680f70f6a0a4401f836914a2324c4f191ab13ee0c04145826f0f661e0c30f897d128e1b5c2748c01009203f47b2846f097e0d441ac8379025204b41ee89cd0f460594a33899b143215f42038546897f1f0c4a1446f8722053c0a283d507b60d7c0b289cd13360cb40438e2686d31d5c35680f70f6a0a443d98c930c3e1b5c25f8c0106d200fa07bc61f01ee1c1c3ab86d70d5a11bc50484eb0e0e145c51e84071f39145e01d8fe70ffa16942e88ce5143113ae07b87070eae1ab430f86d708de30043db829108e7127401f446f944e324c4f180f70e0e187c3ab86ad06d211bc4cd802315123d9451387070dae00fc93d84c1097e3a5c6a4446f8e0e1b6423787fd046e49ec84f8a3288df1c1c36b84c3151200fa1b4ca2713c600e41b4899b013e11bc3fe8da5155e286474b8caa88df00ec7f34369807200ec0118fef144e16946d28aaf143228cc74b860a81ef2944419846f0dc21c1406a870b01ee1f043e18473144e1ab414a8c9714a21f6451983691432298483e87eb00e20d64483810106aa2734701948326a10da63568295192e324c1b4842b1a72553c1c8943a88e728f450486970fb228cc2758e6d0c56106467740f794a220cc23787050e1603543568c930eae187c056866f08e61f6451985230a2e318407b45178fb228cc024840d01fe39b4275c563254d11ce35687570c3e31b40d18c9313c631e405b899b188a289a237c46f03460a543ab86ad0f6e324c4f1861f0dae289c2748f6d016e31144cd446f852a1d5c35687b7192e187c57184eb0a2e1b64239846f24ce08247ce83291c05325e3ab861f0e121edc64ac4bf0dad03fe07f85a09287187c4a14c938fa2070c3568c6c9907149495347638ec61d840244c818f9a2c3263cc4531cf531b630f900298cb256c50e4c6180a64ef4aab86ad038d311e30f8e7c8acb15f42b2832d1cba40ea61eca0f0d222852619cf47195d30b61198298985339b4a324c25830a001488e82a702263afa611c31f287236945c34c1593ee00544f54bf5865a008c35a8197294210b45f54bef8abe18425f6c6b516f52f8e30d870d17871fd432184cd17852f3ea498a14978f133c29e4bb980a60f1a5d9c41f1311)))) (q (q (q (ReplayFast.packedGroup 6 0x169448681df0f12183a084c1f10e1a4ca416e8d190e0a28c45128a4d14861a1477b81070dc21b0c4fa87dd1a7e4d7c49881090afa10e42908e56821328c45888979128a285c1f08109076907c6386932905ba346438280b914622894526862513c207c44fa8249142e0f842948d031f6210944088d3f1eb251dc7ad88c284931c1438681f1106e1b8416e8d19265234f43e782490e6230da124ca4d14861a147c0878d0ca613fc9af843f0afa10e435a848483e31c349948705144a0b745188a43149a3bdc083816d064a092404481f114a217bc1e180950afa03b20f8c08902da1f3c1d982db03e2457c02480af1b2e05543e481211f7507c616d861b03e213dc279805683e30c94031826719ee478407481e703e22f4a16dc053009e018c22b4249864a0f249948d19017228945218a31128a285c1f082db102234f45888d3f100201c41d98095026617547138249240129de0118a769aa7029c6554d199462176c51248dd910223723b5c76b14652a864208a838726219a3b5ca2f145627f439d8d188e231f545194689943e1a244d346d193ea05944cc468f8d12362a302d1850ed50f0e39d8a25174e281a1cbc17b22710b761e18397002a1c3438282dd15423bdc38786e10e222a0c00a86050d1e1f54980468f820200549b087d5271d18160808015020e18149b087d5139a0d7c4fb4605802a1b440a9868f15621812347c5a50bb2005434746d186b2176400a835306a21b443e485a10b4a1a3e52987d516761a3ca118a4f139a278c51387351a060d7c22e904111112a0e3ea8a610fd51c4600a8e0a87873bdc080871107850e5e16e870d0e0a2a8477b81010e22186c5268397142e0f0e28f8e6d16b10e5e4bc8945002a29444e589290bb2041c2b58dd31506278417d8fb31bca16942da8dbd072e0d6c6a98b7d1dfe0f0c53d4dbd92f224a408389f51b7a08b484a4dbd9396278417d950f055601c46de4de58c22183c34085051f560d6c11682f90ba92a0e08085d91505374e2ec81011ba62784541cde5156228942d28d9b1a0610645418a069ba715ac4bc8945002a2944494810705f6374c5fe89f513320aa47d980711b7a1694308860f0d0214142ea4de582020a843dd804904060eec09683570da2148c07f4dd3861a0e5c0fa8fb322ea2df41eb90b902ea05747934aa19dee040430042dd9dee0404300871115421b3477b81010e1e36ac14f9457002a080c024852305ba2ac427b8ba51bea503499a81c70c7a19cc3e94aa18c36533ca1042dd8c360a7c00a852321c62e943878ef71b5650647f5812b1c8a0b745504dd186b24bf23b5c0490ed601325b5c12b1b4a171c11a8b6a9b9b13441fe83fb024e08fc01f46838bb61a0c9594dc7916613443fb439d873a2ec440448898abe152c5f7860f02ce135c4448dc3919a112a6dfc07120a534d600a8d349b47022c459832b20ce368c6d24dbd82da465a6dac10f022e2fba6d9ca051482318c5178015256638e2671ca4d0fb2338c341c015145d0bde17b86831de136a63fc85d11711364e17580f101de337c04481709b0b0eb41fe426b82a609aa6bbc08b209535d60b186149ac71d8c339495592aa27520a2c40307f6051489d4d6193f6287451093bb1445352e4fb89b51d9a28226a3c9f10fb627da68fccb3138d292673a8d1f14911dee7e68da50e46463a132c2a1077a47e441084fb1e621dec132806106ae0dfc0824d438f22292c3ef8a32902b09cc40a8f109a731d0c9c34d35945e34be3ef8a469a3f1f7c5184d1593ce333c4c34d0f8ede1dc402443ef87de286267bc049015e0ec49004387807a00e42e9838699df3bf44c64ced9042054c40f4ce784464532668c29f06f6317c1aa811d16d5330635894d898ef31dc4d48e9b1d320a841d38cc1210a339a660ce991d3626741898981134e157c63b89a919821f4489980951a7d33061798e991d360e9c4d3855f18ee26a46608e9b1d320e9c63b82f319a133061308cc099a326a44d3855f039233061738c4d012a17bc4da4c779d323a6c6688ced19de31dc0808cc1069233da660cb7901aa33044d94cef802a26d474d8375283933b600a89b51d323a6c6688ced283912ee2688f69097533b641790d499a33a6c74c82f3074e33441508ced136623040808cf716022abc6774cf7802a33ce4da87db135d33be545834899db0bcc74c8e9b19a232ee00a8cba99cf1f644d94cd193520e9c3ec89b306ea3342669cb35104133464609191053133063eb89ae85330a841fc829904660d3a14cc2a1053209641a74cbb8faa26d2657c7d103912ece5d9898a994f187c6764ca58c3a191264cc6111d22183a3d7c7af0ff11ca61c68728992f26fc75185e5002a273264ac5db11ed31b60438f608ccf199c4f24b8d8c3a2e32630c15300c5311630c8d2e98033a7c67a4bdf810e0c8415f497792ee1ff2269c0150ba50c3e39184d282b750cc15f40c7861e0324063815b194d2ee64108b539e622cd627d80629667125c15e425d87fa100c12e829895c713dc0a88048815b1ab43e881c30c4219d43388763015a324c5714b1d864e477a571c2a11b520bc40a494c28c7318e42a24adf8c3610cc77246298ae601fc37a852d00fe0c4c88e86290ece0abc08b9042959319f4561c73d285a1e32550c051177126ae14f835492871b6427a86dc920f) (ReplayFast.packedGroup 6 0x282403d8a51149e1b84378930d147a186c331856b0aba2862331ca510de228f430d86e11412198c50c8a611a7a3104372c6a7115d198e52886f1147a18ee370855d9ec62dec4578d3c862b01ec52889f7149e2b3c51e83150dc24c3430d8bd3139a198c30d8a510df21b9437b85750d3a14344fb897d1256251c0bd8197033226d418b827d0f6615740ed873104aa266c0d18d4b0c76298468186171c4204dc272922c9a97294437c86e50dee15d44be892b128e28cc49f8d031c4217842ee922c8c77022c7369097080a106431d8a2708ce19cc2228a4497a72944186835f15b6198ea658d3c862b2b3c51e807b14a227dc3ec8a33062a27349c7835f0fae0a9c525817b0c360b74a654315959e28f403d8a4f0d3a11646a58a510fb228cc706829f062a18747a94315959e28f42ba807b149e1a7422c8d4b032e29443ec8a331c1a31c413789f712fa24ac4a380271336082410781650cc6068c18f83150b7a16ec4f191eb22ce04ec09e920a959f15d403d8a4f0d3a116452889f70c4a1f643788a3318e23abc6a58acf0ac61074a448e1317a64aba709c27b0de23b3c28685750d3a25f44958947061a0d7c8968d6d030a16f460d885b153a214c8048069003a11ac51384e30a9a179c8b34bd382f611644fb89cd053e14244cd81650cc60c542d28f82959f1bc45674b5d88963b7c211496b8a0a1cdc5e944cf8e1a2c6c4b587f480f7293c7098a3d00f6292c41a84cf12fa251c5ae8e23143215ac2948ec70a561b3c4e6820110b234061ac8d0115213b1e4fb82f3271e0c6414f837b057e266c04387ae9c472afc7de8da89c2701ec52588351f9a2c6c59483591fce27349c7877d899a2b6c7ba407b906a1b0c03d8a3d1de6350a394c7c715b101ee36189f7149e189476389cd053e0dec39487f70ff2134401f82431c2608e479b8cd123520d54179807b0722310ca198e23065a1df2763c6e30d8625f44a3830d18862a4420c8d431c460aa4038909910b22862711c3591c4628642e387f8899f293c2d28fcd147a2afc3fa87f914960d647f3837b099e27349c78c4322ae2864909851f1a852afe55f87f49d8b1bc47ff40ff8a4604b425380fe9d7f1f448d7939b05d53aee39487ae9d733bdc3224b91880e190a539c08b14e50c565c88a4e8193059418a80c89d674fec1a746898d124f5a757cc73149d027604e809914f93a8e029804f00c632da181ca270606278a159c2b30c5d05166d28f69047e0512750d09f13a13a4693e8a448cc7198c5044e898eae1b62743c6251d0619fc06f8a4495a72b4ca2b859d0b4213cc0244ad382062b4a711c0151c463a244e64e23802a1e0c1e4829f1d0e169455788351c4601c483e8a269d130054371897d128e0d74548892d0ad62acc2d28e87802a1e0c1e4835928d130563e4853c97e71abc5f94b4d900e0d4a4b2c82914910b0616089650589268e3c68795044e093c70c49778bb6179460a49658f8e25923d8c977071736941c587b092ef14844bb8b49011a3eea4bbc9a312ee18745a649a38a4215144bbc43b28551ec62e88da5169206643d882c30f8e3b5a3d8cda5033217445a4853b0f6118e63bd829f0c7236942e387ed033225dc3d84639853e14845c38b490e4202344d1931d0c721f2a05dc5790bb634fc05d8bee9d0b1bd454845018bba16a4280860e97ff1f644e0801517fd39ce39f94709cdf263c03f8a0c9aef0cb46bb4e6b8cb209543294e3f864245f2469c7e30faa38fc4694e1f81fa387a730c6ad038619ca6b1c3bb1ac5397e00a92ae9cbb106473c4e499c7e4b9a723c4350a851eb675987ac8eff0a743bf4e3f802a2922707c82d0ebe0eb47074bfb97f60c741d38b71150e38ee0a481049c4b1efc7624b758c1e184425a8b749c431cf43c292fb17a9386e4b782e89c231abc4574e0d8d5222ba705d07d0a522acc8224df18cde37be21f8d6a98c313cc6304de58bd652ca184cda9061233aa6e9cfcf1d4910567a184149b7b070c3e88a8505e133f6272824f10c530762128c1d0a1d33de0dc8d98999b1bd43634b098bd62c220f1c6a903c647da623c079055530de3168185156d30a64ec869113bd118622d84610a5120562868a4c8ae315c440a47bd8cfe1ef22acd40929090d2e2ac834a878f00bc1e3467d8cfa41ba132c01504c92046292881097bf16dc3f54377829a0dda5e9c691249923f62b78fe28acb00cc2b245558aea2e42250c555094115862b088fc96ef15b4a5b49798cfa4faa4a2c29d17bd20063ab8c468f77147c61440e78cfa039a32bc01525c117be15087ba8b5f1da4666445d8a423d2222bc31520a10f0e2b98656876b17647d84333906e2082124c5e10b4e51d20f8c5af096214a2084c70d144a04244cc856705ba28c43828a4d14861a144bc894512523bdc08386e11a3207c441b89f50da20c6467a85a91a7a2c4469f8de9013a27848b387cf19fa1e3a0f8c70d05ba34643828a25021226642b38a310c3634f48828d3f26be37a421f809513c22ddc3e783b305b6272c77e8a1703e20a8486841f18872148435a911b0c8e079caa1841682131c345128705149a290c16e8a311dee346499481f102120f240b68333144a290c4bc8929162234fc9af809515ca0922199c979128a24a450b83e108b9092634280890afa10e4199914501da151c4d9801905e6)) (q (ReplayFast.packedGroup 6 0x532ca03856b141205ec5258d030a1a0aac490861701021a042ea86fd0e6e3e32567c93f14e300545f4857b0c324e945d5819b05623c3a49fc0150d521864a7688ed01be4b9a476c01506050ac616e92e6825723b430e8015025627341588e0d05ba53b497348ed802a04ac4e682b10c3a532c0ca8aaf1c1a23b432142b1862226d2095c2f3002a04ac5678199155e0c0c2bd893f14e23da415884cd0c861efc5c64acfa4ae0b147b494ca825704ac00a8acf03322abc01f84d1099a0c0c2bd9436959f04ac1798015159e0af43e394cb05ba2d249894acf9ed21874a654a71802a36ac49fc2f3057e0b1414e819713c60c144da48ed802a23b42198a1891db106400a8c8314a121a600a85c7143215ac79747b58a46498a2bdc6a5115d15760818ad080f7298450c85b7058e169403d855d06ea28f47bc81cd0af64a823cbc5050bba183a31dc315269a286403f89cd06060e1430c87e3039a14a420c92cf0ffa15ee5a48523020216722aec303062a16942ae83850ffa1b84016455d943200b4527897d1256251c4e6855d133618a41898c2a8abb0c544e68303005a289c4958a4f0dea25f43798a1928f600c405c86e314961b843f183c90aba33ec2ed88688abb16941a483ee896f11d404c8558844f10ac2a141d998ba410a0acc4191979025e2c28e96805b293c348862506060c54548862b02f6025c08384b70a1a14142ae802d139a0e14113899b02c218440ac8e970b8e07620acc31506060e14113899b07be2862016c97d128e411c1518a09083228642bd8585005a25f44a38a271d2e35ac5f78b5d084605647348eec8af728cc2e384df0a6e15f42ec8a27133605845f7455d949e14345048107083205ec31285a50b5a16e45198a192132137c0ec9146896f041c0158a4f0d222a440bd8625079225f44a387950f1a093c25b85a5022216b42dc8615146628640ec89cd031609fc51388ab0bce33f20ecc7e3070a0de4a2f81d8896f1a443c68795049e00ac548817b079225f44a386170c1e05840ac91eb1336011c458827f1ffe27341c28227865625c41624097949e1a44548817b0c560c541e4897d1256251c113802f095612dc2588f0d1f62185c3ca91eb026e093c2ea8867008e22c413f8fff02fe0c6c0e989cd10824b4c4f1809705a1089e52786910c562a4418a83c912fa24ac4a38227031606344d18c1b0a1a1414466855d14322164496852b0c0e289c2a5854d0146112c7348f288abb143431d4227949e1a44548862b06060c544e6855d02f60e141bc89e30a4a1a444be892b128e089c1798329065626d44cd81891292216c04b88c705a2108c0e98c70844f05ec1c2837913c6149434883c912fa24ac4a382c500e2022c113899b10b6231c211850d1346252404b857a86f30a749684227870a05ec1128227031236943c789b50ffa0de41948e91058a0234a2f455d8606273418a8a4f152205ec2ae8189136a198e1948b988abb1a443158a19181e18942b189cd152225f4495885b10a60e1450c855d02f61a441e4897d125614ac33189b513460084019938d0c1a266c5bf89e28cc70e1450c855d0a5605ec4be89471292198c807899a8cc7286418d8a27013232ac30480c48abb05ec4be894700e20b14194832b136a46744cd4303862a0f24527897d125629442ae86910de20c0c50c8a610ad62f7c3168dd3045a14ac12d87968607293c18a855d14a21bc434883c912fa24ac3318a090a1a0c0c4e686e529123ffc8c189a286072944527855d0de20c54348866314123abc638824f0a1a15d43ec8a330a3e0f244a38a27291218ac20c93310b4a340c3f58617060647ac2f387b48cc72944527855d062a198c7b286f10fb228cc34894890c561064538899b060705ec513836f053e2e6416182f306520c7403889b513c60c0c04f8c6a8cc70c542ae8f6514a2293c37889cd0dca1a44316818b136a198c51346e586ce16f43f5466392fa1a44378862d031a07441e489470c56198c2588f0d1f621e542f38cfd049e4942331c4590c7714944be892b1c5115765288a3d0aba4c3433186e50c3618ea372c55d14a24c343318a190ad6298451e861b0dc2516c20c86430dca34f237ec84b026e3d52331ca510aba4c34527831514a21be437b86e10cc616941a4893e8cc728242868575147a340c30b85d91a7a34c43318a19280e42da331c1370d3a0f244be892b128e14ac038810d1096223c0b3807f01862734235836f24de0b0c27089b502f615c40d2455d94a2349451e86fd11da15745288a4f12fa251c3318a0926261a742ba850d0fae340c30d87950c8622bc706864d136a3abc8f5861704e604dc91648ed85ba4c4a37ec93f147a169497382dd069115762ae843314c1157620c84331e12286218ac07b062a28247b2855d147a1bf44768439258923b651e86638cc6294237eca09147a294420c86638fb228cc95786e50c360b74321455d949e01ec18a8a090aba3d9452889f70d221f6451988430cc618b489687eb255e05ec4e6835906c60a7c37e8a190f674e5c29546fd853e10644be892b128e29c415e899b05860bcc0b28cf500e2185c2ec91eb018a12c485b813b007a459c476466393ee29444be892b14c216dc2de85bb0cc627346668e288cc716ec2de85b708321a44504897d125629c44cd831902ca1bf4714455d862a) (ReplayFast.packedGroup 6 0x1b3c3c843efa7620fba54dc7db14590fbe1958a531a7a0e1414f8bd900e2021c1f78a9b150716945414a9ba8be350a541c52b1c090fbe1f78970928f269c34f8a2287530ea48d3825907f118f631e893b890a278249cc383258d18f61c2832b0c7a275c14f8bd9258e01c48a789d28c7b00cc14f838512722fa44ef40e581ca0c1414f803306de18f44eb893b17d20c1400a951c927700544f189df294a24e61958bd9057a021c0bd85b113b2501464889dd15162a6a31ec29f258e039418289d30b4e15ac14f832b0fb214ac4f0807117b116c65a49400890b1f644eb80150faa278a103c7c90afa081a072c29f01c90976201823f04b90e0e3e482078116089a072c033276226942b58033065603945ec89b3197600cc6bd40e580e200cc072836f27620cac15e940508de081c00a8a9b19e5081e4d28c8913510396019836f2762269419582bd057e06640388087220e187466089b101ca26b43428207115e18f44d485b10a56302c4d94207885a187406b86432a4226cc77b85b1135e26a468485231f3d0396216861d0d4e11445f8848501ca122206ec69d18e5005e0cb8329052a1acc1078207002e49bc9c68747273a009c06e8b96802f1acc0cb83830c3a2bfa009c939002624ec00b8d6a90ab3d3c0ca8da48027004c00b8015128e157c60347ad94363f6c50646658b4e282a2b6c29d0386463418f856c85731f643298a2a83f30f041a7821f06a203f401f84ab0c4611cc0a480f5040638ac00a81310d862a2c36b87f70e621d64415880b15b616946d284c9099a1f2c2078a5303f229045158a1f1aba1e5c2ed8d6b0896162474e88ce83f3016c5688a5303f2279c48d8a0d1416176c6b58cf513162b1c32a872513a507e65688a53069e087c1a880f5057214a429580710cca317c15f885503f20bc418f90a483f316045298337032e07e43d6841f176627f446ecea113f5215603882bf05e605ec0078ad101722b1c976819d0c4a47ec22c84251186232c42a801f11ba3f440ee8a9d035e01a44ea8d3f13ad23764cf89a715c226a2332ca530a52003c29586c30cca02e4563805b14b60ae454188dd13d226fc4ea8a23156633143cb8e4315420b3246ec4a115c2176c69f85891eb202a446e84949507016c4f589d71382286c6628ab3094221045418d0a8ccb294c294800f0a5616043328ef5090a475c80d8ae915c239bc4e04ae9937e333c4c64ae180b6176c2508f591a2519963328ccf1cde263464a898895b703f4a2f4ad18cf6190c52b4473843e03f42394acf809e0144759814a958f0bc4175832721492abe35b91aa81ef1b7c07b86d8954b2554aac4a979c0654ac36c4a718ad22894530cd190a9525f62df8ea48013016c0048fcb0041004602d800900222a924b1c2a5019525861ba8a8092b31a14570493f9c2a2022476c38b1f7521a614a88688e8f1ad40cb874690d30cbc4b144bb86ea1f0c5c284bb0fed175e5798fe68adb18844b7405f863e1ad4301405b8bae016c02f86150ada25642ed89608adb016c02f856c9003065c3ae41e3950a078a3d1c42b18291d7614e838525a11bf63e7829d152d18ee215853c8baf157c4b045c98092128c36b457b9d0e1a4452744b382f652221f2c29d2359053e863861080b3172450c87e31a7a4abc1e4830314c215ac31d814f0a5210641818d3d07ca28f474384b310020d2452285d700b21cc481644b3893e12ca0a7c3c9255e1f8c69e85c914320c0c530863b029e3a1c51e83e582560d220a7c3c9255e1f8c69e85c914320c0c530863b0ad614a420c814f0c3615ec321414f8b921f8c5308a190ad614ac0388529255e34f401d943d13c60dcc01c83c9060618ec3c1894712fa28f42b186fd139a0a7c64594190aba053c92e851307ca0afa37ec56b0dfe18b43f391388c7715ac495894712fa1b8416e80d5147a041c743862d0a522f7c210822d211206140ec45c98fc634f4957851f1a360c0c06a85c90b1b04045ac426baaae09aa2c5c61f1d1115b64b085e50c290ac62128edf089507662b58ab303b214a2095c2b1002a29440958303255e186c3ae8ac700920eeca8d85d90b161634abc8a19144e4a9c5748fda856304ac29182b1115e0e5e30c9356825700542b688af02562944158c61d10d104ae00a812b0c364ab2095c12b002a1f8c181412b8fc60054095863b139904ae00a812b274a2862095c01502560f244f187e30ada291431285a51256251c2c289590a4a15ac5598c5d0562397c3ae8ac7009204c4a8d85d90b1a183c30893750dba289c9539077017208442508c09000e3aac721818102f104ae00a82a30f061f8c095858512b227dc1af83970f4628621cbc01513c617241cb8afe8adb0054095858512b218642b689f7062a1e0c352886914a21bf44e687a306be28642e48adb15fd1e8e4e68a5113ee251c47687a290d32abc434951e91db15aca33456d8c3215b437e8869259d1bf600a861914a20c0c352863ba9ae39b4158864308324a9a158c015056115b600a89cd0dfa266c2d2856d0af2301450c456d8ada1a9430c8e6d0b922bfc0ca8a708adb00542b685c7060515b600a86fd1336169450c856d11da2abc2e68b49280e18ea37ec015139a278c49f89b501720f2430c812b0b4a24ac4a3858512b22b3c527869f0606171c55785cd10d22d2450c82250c4e))) (q (q (ReplayFast.packedGroup 6 0x1ad45118a1f143a122c0988cdf163a068c9398d990e7a1cfc70b84488917122c52f81270d6e137c5298e550aa6286c01185210fb2289429e85cf1b4a1f7c51087150c463714243844f081a4f32141c26f050608fc024844f1a0e13fc27484ef0f2a1b6c81a448b94be10ac5294127824e294c2908e5514be154c2458ea0824f395452f8a530aa602246ec812712d93a8601183271d4201240df8e9d007e10d424784c90a79122e72a8a5f00460c9c529855319be02bc6de8b1d143e384c0d18a1d085643c42454ea1804610ac02a4e9d841608ec10644df8aa6297c00a8a2714a6137c9a34e959d2a099c031814701e1137e21584de9bb30c9c6ec4e898c3647c217eca0d07c215ac17e4e8799164072739c1331975397e3a08a7a97af240c5eb4e439c8611da630c82118c21b5a721c26b2225210e3ec87e3123e0e4469e83ad13d60ef44eb83c1077e012426a87cd14562ecc50d413f90861f0c09f835090871f8c5248ce31c8623cc2908d3d027e0d441a987c7044201244218e5d22bd390e09f87d916c2096c4e04e2d853e4202714c053009e018a710c015097635bc1bb81049643219c59081b89bcf379c21d828a9c332cb49514e179626219a70ac0311195384e21c848b082245bc670470390be23bc3814e0d8dc627b2705c5f1096d22ee0b1815d1175215635a85d116922152702c29d1c7d377e1de957b16d929ce2908a729ba71fb49c98a8a9b971ff41238da48d071a0c5114c85931a27a464289fa9b1b2dfc8b14d858a425192160c08b065a065c16046038d660c7c3014497892e4b4a325c6491f72192a6bdc6b11e9d2c7e58f87f70b9e2cb26aac4390c362fb457b4d4b811204ba698c3db1a4b08a44234bf982ba2f525cdc86301462a72537c60b147124468d489c08f6b1f44488449b80a60c8c1d78b9a871f148453741cd802a013c0818d25039a0a7ca61815326ba2fe20e6cd250206147c69887e30b8e3e245fc87b5093648540e6838f1fce1c7c3fe4d31802a4b9c692c51f2a36129c3118f891cda087c9ac824520a9344e4e382fb13b91bb6376823084a328f49398a4481ff040c1a88251093e03fc01f438f809e147c73682231f12151482a849b1fce04a4800838e9a1b1cfca584d0ba6da0a9a25dc82b075a12ea67eccc51216194a679ca2b181227f265ec5cf1b4a2cb4775464f953a22320ecc8631119016e3278c750c5d004e009805b03b112de02d84b69977016c755409d8026016c04e49a380b6268a64cc05b002638825bac01300b62dd264ac05b0026382a645c01300b639ca2b8c05b002615c261bc013186d0e86009805b07410f1e02d83c68c53004c02d8628818f016c063451180b61442644c01300b65242612c05b1849320e0098c9898e7016c0098f4a88fb004c02d847c95f3016c57c4c6b80b6004c9164a7f802629fa625c05b1aa92a4e009805b152530b6009805b20850b5600982d488ff016c009847e8463016c11847bd80b6004c3de4c2b80b64652392c05b0e490856009805b0429080602d801304010bbe00982ee8b33016c00985988697004c02d834a8cbb004c02d865c9177004c02d88ba9837016c8a842e180b60b82156c01300b60ab233ec05b0cf93056009805b2979301e0098ec28ab3016c2ac40078026001a602c05b1c312fc602d8ef897d3004c02d8d0c8b8b004c02d85c497ab004c02d916690b3016c009885897a7004c02d8bd4925f016c009892e9793016c844430b80b60c2a5d9c01300b6342a58ac01300b62c525d5c05b0026312a423c05b108d1bfe009805b0dfd2e5e02d801322f52526009805b129124b6009805b12592dfe02d80132031028602d80a09217016c4854b5980b6404257fc05b1dfd2b96009805b1e4d175600985d494fb004c02d8a7c95c3004c7d54adb8026016c7564ab78026016c7af484580262112551c013156d21060098840953b004c54e4a7b8026016c53d48678026016c433486380b6004c431484d8026016c426485d8026016c42e40478026016c023484b80b6212a42fc05b10bd00c602d803090b7016c42d497780b62a8a446c05b1835197e02d865e8f77004c02d8e168c7b016c572460580b6390a2d8d25d1cf915764bb89e887df0dec81287ae87531694681402d805a28f21c0c015070a20ac75d425d8d5e187c302403580660cac01a801527620e041c2882b15b61ebc3fb816d04b90e0601a93b100660cac1c0807b905a00541958b41075a01ec716816b02090e06529801507c20e041b7829f075a0d3c12c903f07f1096612c8c2c8703294c00a8d191f6e00541f0838105fb14ac038836f05f90e062ed8a0c80f70dbc6c2403587de00d42be87bb070224e201ac3ef0c7a0394019832b017201ec2d8836f1b96004c02d84590792294c1518ae126fa2f243ea92b9136600d42da85b912620e74052888d010614b41d488630baa230c46f8c1b0c2a10940c48e850a1d0ea614f855d09aa3684024815707512236009805b10de21cc431888d1e892ba6086888895c314ac14f88f48b630fbc01985b11d6a25c43f68dde92e30e14a2f8f791b1916c61f78be9070a294c1958971148e284c14f900f17b205ec03880870a5616c42d28a370ffa1b84548497187de18f43ed807b94a60cac5708be9053e01ec4b88bd895c301645284adb905e25fc6c687ae9543) (ReplayFast.packedGroup 6 0x1484670857d004a13a629084390d4e18645bd811f1f0e13a4a4742e385c625ba4bdc047249d24ee39c8a7a8d831f7c4ee40f781ee12164ee80150fbe275a07bc55301ee267c360857d12aa274400a89d71dd212144f08b81139e275448a8d6b26fe10fc3e687690c3e19bc33d86ad13be14846ae8f910b322af42d286e128a11b062c1893b13b603dc4cf85530c46255400a89d5130a275c48a8d3f0be22c4423a80991a0e2e044e7907f02ca2e9c7c285a50d8227644bd87fd18fa0d643b389de92f719fc48a86e10e0e18b44ef8c310ab11b063608bec927703dc4cf801513ae1f343b4861f0b061abc6f889d4890710cc39440f781ee276449d875903a2186c38286d912f6120c4ed927113a227544aa8e3889071f34241493b81ee27645d4870d12752ea600a89d701ee27644ef8d5b0c36154c0e88955002a27544eb8d6b26fe10fc3e687691752491a6adc69f0c3607442a989150afa10e44c28e8b13aa25542f88d3f08ea02643608f630c92276c0bd8b110cbe076c0ee827304f2030468dcae10c291b063868d0681ef074400a89d70aa6245434c8d1b13be24ec5c089cf01ee15f44c2833713aa255476e8165206217c423a8cf506b218542d2945f0ffa00ec370855b193a26dc12b8ccd15c103de68d81d10c4a00544eb89d10d8203dc4ed8c6313a903de3e687690c3e394c4bd80f69a4f187c3e68e429a3724ec4148e229a0f1f644f04cd395c2185a5d4c97b0db12b9e3e78cd317b51d96352826a867b0f041df80490eca1c1c3f98ae709e60cf436d47f38e0e1efc36c833d867a1fda1f7c37b0f5e04845d440f9a05e0054594837b053e31ec3d787f307de4cd419694048003000407c4ce992ee1f6448f4cdf8c9a322c53d878d09ae0ae2636c3950d020f5a5f0c78719162f061ea813507b92eee18082a92172360c67f885b00d23e6a5bfc09b16fd29fe30683dd022e29fa5d3c5db17dd00be01785011e1a1bcc28585a90f2a183c30b824f0bc2059413f8ba1808e22c24a5c67f1ee2252a5cdc069059d042e0ab80ec81f33854212406b80d6042c07c47478e8e356421b90c2972310847f04b09909a2392539c61f0ed22ef24bdc261038d032600d80c892db3fd41fe481788aa1f3492a47bd8c3a2e423b5c655240a31d23b3cbd507b9163603c80810c9d0cc61db833089bf3a4c7348fb108462e6c461416185160582245c5210b0615021c1c32b102d0a2e1c28b811d6e2d1414f858d05164a846d2821f160233441f38b6b17b10a2e14f8eb70e1a2a2c3898e8d011a0a2c1f38c5f280a46a20b0cb451702122c75b8a5f09be05841ba858d0ed616946d28d27043e1fb43ee89fd1456263c48f87670a1a1cec58487930f7a09bc5148dcb0706065435f476b968a05841ba858d17024a8437087dd0ed5163628f85c70b1a517a3b3c37525422e842d289fd131e143482c416189be297c5c08b45139a266c4b68a3302c21b84386802c82c32e045228a09168a293c286892b09164a842d28da50b9e340c3cb8617044a087c2f081610ece1afc4da83831e2228f4016841d0f7a25dc5e94767844a2914527892b1c3205ec0ca8767147a00b4379855892db2e045a288af070600b43708d1a89bf122c5c08b4512da137c5048a45144e35946318419146642640448a8b1a3525b66d98a2289bf02e452f84df12da25ec4ff87dd070622bc4fe497b8e762e9c3ee8a1d06ea470c50d496d97022d1450092b5146a340c38689198b4a4a8226fc48b0792137c4918a01256a287c2868d030aaa04442f989190e861754099854c923315349c38f0d1ce5137e24583c90e76137ca2289fb1232153458c8e33101218f429ac25302720e8226fc73b17022d1483187dd1436171c38c80dc89172d1433d838307e9033604480cc81a70e1406987fc8707186c3868be085ef2eec03887c50a6a19246e887fc8507187493840cd865e033202ac55f00a9049e8af842b019f188c73c40559caa294c52f85530a42033c02a8e51237200d40458543083210e421a8141134e049c0bd931c8283008c1968c6d1aed049e5e08a1c81c7217c45840558856275417d80e3143a14842a180710282008c29e8e57024e123c02a84c9007e1464148802305f60aa41ac82ab02f6520c10489e903460d7c3968a25144e1c7c63d41419af2269a093c52113aa0bec0718a1d024e1adc35589a705ee287a093c5210a8601c429e89d505f6038c50e82a9055605ec0c589a71c22286c3ec8a251b4a049c38a8fa2824f384450d83591446008c33d8127048e07fc141814119be0d4a0a0c141029203c2093c21f1f45038e29084390a86395c03884de819f294c2908e5514be154c09383831ca2122c4b68439244e1ac42a18db119c2384c3e380e3019e46924b6c9a7143a062c34c831112f5122e09389a712da27a418b8a5f14a6395429083831ca2154c53985431cae01c424584df143929ce09389a714be294c72a83831ca2251c20c843919d228721c1c553202e29cc1c1808b16a925b652985211caa297c2a9896d1ca224e40458e47218525b64b68a1d024e251c5298553134e0c440c5897b9bda14846ad496d9caa049c4d38a530a42297c2a9843914e6150c72b8e5100e20c4426fc97b16923bdc747448b862e39545298071011635e4728412794be116472a8553064e008c09386b70d5e)) (q (ReplayFast.packedGroup 6 0x33c1718a2901b628342b587e307c22b748e542e3819e0bcc1e8867b0d2e19fc4fe8a2b0966275c14e918d230e188417144b386020c1c4f58033131d0f4606d8a0d0fc60f8406782f307a20c0418c89d7131e0a7425986f1145e34f41de87cf28c60bac2ec8cad143512ce2b58bdf0c5a0d640bd905c87a3036c506856b0fc60f8406782a313d60f445ef862d0a5208b449c43d1819e0bcc3f186f1145e0a5469e836f05830eb441683fa821f043c30b40db819e036c4eb8301060e049e4f593b1131d036e09389fd019e0a7406d8a2f0d3a0b041e8898e88b714343788ff318e2093c13f42c1819e0b042848a2902f638ba06dc0cf024e27f417987e30c0628a434b87d7145a324c5158a1b088a196406d8d3c828300cc2be81411b090f4606782f306320c1c4f589d71bea2e641d38dc1145205ec4a98a2a824f033c3f187d71a7a049c51783d113d625740198307131d0f4614f82f306020c644eb898f077a1594a3141278fc634f40678783024e27ac41b83010632275c4c7856523f1049e06782f31bea2e642598a28819f0bcc3f189c1061a0c4417d831313d626a44eb898f07a239d43eb8d3d074e0a846e082db12ba1f3c5158d970a42033c0938048819f286c15083a713fa1a2c6b28e410e22106451687cf0f52365c0248521019e457a1e8ca0d0fc6292450d8313131e0bec4eb831113520c344f582f30fc634f41d382a10f9e1ea45b88d97012a012465c915e879720a438b8c7b1e4a13347f34363814a242a162c301123e1a44378809b058a06d4749862d198a19640c182cd072a322c4628363213a37fc7e783d10a4a116c211436386c60f2c4bb84b10f290f4637886910f1a1cc41e8862d0306486c0028ac90faa28cc1e487e30f06247c3b589d706020b4416681390b7a15623b5c7cf0c1b0ef419943d18c1a27043488fcf07a11836378818515210f4684e86f10d2218b437886910f2a05fc4d4817b06b21bc434883d1079604fc9c689d6858b1a44378809b1d26247c3068d8b0f2a09ec1628fcf00ea4272162c6910de218b473483010ed61fa46368cdf058a253a3b5c6f1213a44b41b18c2a8c1b1a44378809b0c5a2b247498e690602247c258860d213a40e48968363185625dc5658755872a29ea306c6f10d22026c74984b10c5a39a418087e918da337c44982c50ed61e2430683dc858b1a443788ac9060233346b681151755026e348891f06021bc404d92050f1e3fcc13a82c513820d7c6b6912d18da045457042c58f061a443788a2b01361e3c3aa8275240a0b1418083c90fc618b473a88a31a791d5618083c90fc6486c09f905f072228cc3eb83611459026e515869106021bc404d87370e82136c5168a330f2a1f343aa813f0c5a0f2c0c2909d1382305c6ff47558d221bc404d84db0f2a09ec48f874114661cdc5168045058a28ac18083c90fc61e0c316862b114627041af8d6d225a216408a8fcf0eaa2eea451c2a3031e224444d81bb059a1d561c88361906e444a162c6910de236e46c584db01371f5c3ea809a827f486c166409b8d220c0437890690eaa31ac47d8681072a228c1ed82cd04fa487203ac6850c5a01540bd813f06be27041b083630faa28cc3f183590d0a247c7348ac9013628341f08d4508420b142958977131e01d44288a7b06322524838409b853e247c15e82c305e601c4045898f02ca032c06288ad0262026c8bc8b6d13ad22b657080111f9e185a09fc35913d604fc4e0888f291205ec4568379931e27ac1bc89d7060e198c4d488bf1a3924e61ac89eb1382223c3f1891f141a0f84210852b02262f22456c17b06b20b141c18a0c911f154c2ba856b0af227f45068939131d04fe342862d0faa28cc4f583ad04b63ffc1b283670d0a247c1528e691592223c09f879518e212c4455d10110b504fe7ff878304fe30143c488ab115a3f3c4318c37026204fc07a806f026604ec309488f8f1e3f1c60245f98d6a17e2422c845111d1e661de8965077a1f3c4b7879892cb1f3c4b2496fa42a2cd24b2c96510411f861de87cf0bb21e668758a488e571a6433f89a9192628aa2dfc5bf1b3612e489642df93fa00d44c742c581720a8c116891f0de21a4486289fd12fa0b144eb80350e5627ac1b1888d12ee0b7c428801f0f3236e46c58cbf0fae1f5426d8fd9035e1d523ccc97d045a212c43a8c2b000a020c3cc42c586b205ec19082c500e21e622b9c573138215ac15287998fd214aa2b9c9eb045a43144fe82c7123e0a8c01a898f0ae617044be8bc88e570b1c17d8307060227044c789eb006a303c4fe44f59452005451e44e9814e0b3c23cc13d19550bfe54787e083cf14b49bc808282e704a422c8a1913c6266c513809f0ae62a9c326954f201621fc895854f027a4244433404b8d4e18640b983c1009505ce30c86a70f9a2ef2094c6a70c322dec09487050a4210e47c386cb0f3104a635386190a4233842be84390e4e35645bd847905fe1cac1c78f7f17d611447c3808f09d21e6409481e71b4e13d41a98af502e51e6639386a708722fac22884e903ce19ca0f9c3fd03e60ffa17fc6a70c322dec38b82ff0f9a4b9a17fc4510e4e1a9c21c8beb0c322dec17f8aef0f3237da094c1291ed20e3a29bc5d91d2e39b429b47278d4e18645bd896f0e0a1c9c29084391dca02342a28f69024240824b7c6a70c32) (q (ReplayFast.packedGroup 6 0xb4e03d8a2f07d628ac0698a31019e050c16f89d7079228342b28a291bea26a40d78a1b08aa243472c89310f760b4a03dc14305be275c0938a2d06360eb450d80d900f61764651898e802f0fb400b8a2e80eb01d46c4401787d628ac0698a310286275c0938a2d07920dbc00b8e891452254c2b2817b141a0e0c1bc45658de2254c2b98bde802f050c16f89d70a42005c4988a1a818705ec4a98a28802f0dbc14f83eb002e28ac0698a31019e050c16f89d7123e28341f0852b00e20b0c15f817b06560ca44c789a90b8206bc0ed81dd04e609e40618cd287db034c1f68d3c892f0dbc14f82c3057e0ca40ce43ed824e2c3451643eb824e28b41f58a2f19020c6a1f5c0d31a7a034c1f683e1141a28c4067814313ae049c51683eb0346341471585d905c6336401a89fc87d7050c16f80d307da2834408807114361f340938a2d0ed20dbc30f80670ce210fc7ed8c8d120e176404a8035065638ac23b857f22960fac6f143ed824e28b4290831b053e2af218dc0d31a79050e0698d3d0f9e2fea069c0d302860c7418d8a33024e28b41f28a2f070a223c50d8e9705ca28ac3e8854d012a2dc2172c73b172615341c8809505c9034e18d8127145a0f945178385111e0f244eb83ed0c9a159406985a50516125a2b2c127145a0c6c519856d12e215945068a1b117e376a2b2c127145a0e142b6945f00761ff41e4888f07ca28bc18d89d707da1594046846f053e4c3a2b6c127145a169414583c9024e28b41c2888f07ca28bc18d89d707da193424b45658c9a3de42d2838b092f283450d8e9720fa24c46518d0315d22fba1f6c9d7063628cc0938a2d07ca28bc51580170e760fb466d89a887db0fb46fa8a2887db0fb40388329024e28b418d8a33002e0e14447828b173205ec31686e115062e1a1f6c3290bfd0c6e0938a2d10561b3a0a1c017028628bc33d856d13521a644bf8a28824f1b0c524838506361b0c1f683690fb605ec51988b310560e043fb81271b490fb636183ec8637125c5188b2910560c6a24bc6c31ce911561b7829f0fc60cac9d882bf141a0f8478942df8aea15e416f43ed905e2e145a283ee802f28ac00b8685145d005e515867f0d1a005c51443e5870a2a0218dc7db14650b5e038808b0ac2263a058c2d714620f941f0831b1c1e28bc05889c105420ef48fb89a91d8a1d1c51443e585420ef418d91f71352383c517869f016227043e683ed05ae28c47148a1b0bb22fbc3eb8d0302ae28b44fe861f0ed20f944c78cb1141a1c9c514818b1c5d0f9615091f7064a365c14c83e51fe20d6427989730fd50c6e1f685d91436015465482c707da17643e68a1b00aa0b5c4f5831b13821154518835f077a0a8406782f10a42070c4d48daf19aa28a222aca31123e28341f0947b23de16fc6558ab3225a2b14a3b80a9045e21e4446431b93d60ef415087cd07da0b5c50d85d9063628341f08cab19ea02543d3898e86370a843e6831b156a28b218dc2d70ac902c614e82d714621f341f68a1b0bb20ecc59e91f7012a02c46558a0c85af0fb416b89eb10560ecc573814d11810b5e1f687cd1c520ef416b82a105e205445719159233d0b5e22a82d70642263c0b282a3038626a40d183bd06361f8c1f680551436176448f8669145e1a7c13e84571f0a0f746188db5108d0b5e22a82d7038626a40d183bd06360fb471480551436247c4e08bd7092e28343348a2f0d3e09f40ed817d0316061c514861915d6192420c8d9b0a5a16d42c6466990522d1a24bc7cd0a4236bc55e88d1145219a40c5882110520da222ac3bd07da1f3402a8a1b0bb20a8465482ea86371f341f682f3063626a40e1876b13d6125c40e84548ed70ecc4158ad50cf30544573431b862e0c4418d89eb1382263c1d9882b15ce0a746cb44558f9a18848fa84550cf11d9e0bd836887db1f3448f8cb705420ef48fc90db0ee61d7c0248a2f0262286c02a876b189a0bc41798095029202bc5b6898f06b20fb44f5883702ca0dec7f389c1095644ac44f87668ed70a8486d8cb70ee601243af8a2f077a38ac51687310f9a068c0e186611352530c34f814905d60bcc3bf89c1167a27ac64e876b0dc628a23bfd0db0ebe28bc0e189a9054232dc3b980490f9a0ef471594c302920bac1798661034628b4398908714521dac4f58d4114911dae34f901d197e485c27f8019023e27f223cc13908f11d1e2908dae8e2710ec6d5471186f60c7c9c6855b02f61c4c1b446fda1a649ca301c5210c7515963eb8a308a13111432985510e7a312a259c32116a250cc62f449786020c5c18689d7135246344e044738c3e4d5a1f2c32505423afa1e8c221043e11cc665804885fb1c1c6a142e39436275c6f4898e82df1a8c346869913fa28ac0948a2882871e0c131869f0d3a26a44fe83290e8d049e11c8cd0802f005c4d440b18792049c06789a9016227f4351801b0fc605bc0bd81dd0346050a058c31d01622e620b7c31d173102c6058836f07c9050e37e8d3c81630aec05c831d053a3a340a1861d092e0664660816f075e036c8ad9137009e02c4173416f889e2d6a0a1c42b0a4205ec05c89a9145206744af823b145a188c06d844f1bc1036e18e829d075e0fe40b78143009e1dfc65782e6819f033c17987e301b626a418d831713d6049c17e40db819e0b8c51480db13ae0c046fa89ea81b7) (ReplayFast.packedGroup 6 0x383c51789a90d3e02c40cd8a31002e27045149229038e019c516419b8336286a0eac5a51b4a004c506419b83360b4c0108a2b0bfa20ac3e681d507222d1c4109113145e1cc459a8a2d06ce0de451486e305c6098c3c742e39352008451580b104de0cc41714379833617f40108a2b0f9a20ac0ea839110422cd40988b47145e005c4e080b113ae0b4c1e480d300f628342d2904128f60de21b3c19b0bfa20ac0108a2b03aa0e448898a2d0f9a20843988b47145e005c4e080b113ae0b4c1e4891f0d3e12648438a2901a601ec50685a520820c6a0eac19b0bfa0eb40ea801713820084515819b0bfa02c44eb89570f9a20ac16983c9123e2d1c4109113145e1cc4516869f0932421c51480d300f628342d2831ba8f633ea0eac0211456066c2fe80b1002e27044eb8d83117e1f3441582d313520cbc0ea8821166a05ac1ba886483ab008451585fd0162275c00b89c10abe0bec16681a31b06029c4ab87cd0792247c1db91b100c6490427b8ea9145219cc03389fd0cf61ab45168a2f18861de47c885551f6232ea0cdc017138207540cd8311063626a20cdc01713820084515805503aa1f4450d82df14660b4c3f183c9123e0d9c51787db145a187c1ba83a70542447c460834f160226a40cd83d10d3e0e0c36b854d012a0bc43308f3514520e1e0c58af88707008451581d505be28cc00b89c1223e26a43ed8a2d0dc21c347ff8a2886cf008451582df1a8607540108a2b0c3e1d5c38390490db20f4446041d59436008451582df14660b4c00b89c113ae0bec1b38b45105e0754506839107563f6c1668763087e1e440d187f31bf10d9e00b89c105f60084515805505a60b7c519839d143624c41ba83c9123e28bc3ed8a2d06ce0e0c5148263070e16943fe945f0dc2041c3638ae10c2a1e343a08ca30ba90e1e17d839d126244bc308850510c60e1c5708511206d0e1e6da810d05510e0e1698021145604a47bc83a913f90d9e169801713820084515805505f60b7c51987db145a0e7450d893106ea1f8c1e4891f141a45cc820947b06ca0d9c5148f790b4a0de6681888886cf0bec348818d15f10d965708cbb0c2907565a281d484b30ff41fc882f04b10c6e010911f14550b4e0108a2b0bb20b7c1698d4285bf20ac8c087cd0c7d0b4e2ec802114563a5c415847683ab0e1c41783750f5e2e1454084632506339a010c021146207541528a3306ea2a0454d42a5905e0dd41d684bb21d6208459a8f170f3637720eac021146219340ea8a2d0fb628cc41583ad09762ee4a8c41d5945e008451881d504fe28cc74b8b9284ff0dd441583ad0976546441087ab166907560ea8a0d14361284342856b004228c41ba801713820f2448f84790f7609fc519882b163628a432a867d04a629ea13fca1b03aa283434283c908f21eec250891f1bb61954129863d074107560108a31168a28bc326814314661cec34283c9123e195450d80551d2e42342a6863d0a6a2e4a0a1cb4506ea2e0441583ad170a1fdc6d285cf0ba208e4710412781ce0d2a069c82b197a01ee415920c80431f8c69e8021024e0b1c517805514360eb403d8a0d0c9a034c2d287d7145a03642ec8cf30a9a22fc09bc57d0c05049e517882d0792275c4ae859523f21b0c4b740d3819e0084517805514360eb403d8a0d0fc6193400b89c10792247c52487d701b22c343ac895d0bb238a43df87c30f9e328c4988cf30c1e152c2a68aab039e263c43484d7014a08444d48c1b02de496c66d8257121501ee0108a2f019e1f8c00b89c10792247c2b585b718ba01ec69e8a490fae0754295895d075a036437f8a1b0bb20a9c4988bef06ca32ea03dc5b70ad6008451787e31a7a292429483ad076a0362010c7e3002e27041e48685004228341f0856b18ba01ec2858f0b0c1e185c39e873f026e07542ea407b802e27043428021141a034c06787e307c21f5c2b58c5d123e01ec42f89a91152049c29582a51e56086492d858c824f247c2b580cf18ba2acc63982a681a70d9437c8bde80f7005c4e08021141a096c3f183e10ad614a429581d503a2317434283c9123e216c429801d0b1a216c46389771bd610946028d690d0e2f4c63840758e7a2f4a010c01713821a1403d81d11cea034c093873f0e7a0f240a183650fce1fa403a8a2900aa008428587950c2e183c13f8137174100860e88685019e247c42d8977180a214c66f8c71004227f493685f90afa263a0a1c01713821a14067807b03a239d406981270a4a0f2448f82a9054e01c40a187eb0b4a16ec4d1850d13fa0e3c5148979115636220a1c73d123e1bdc37c87e512ee01545e94127819e1b942de83670dc21bc43c282d281a701ec0e88e75002e270406786850792034c7858143024e1b942de83670dc21bc43c582d3855228a4086861b17da185c2ba89fc82870d946f941278d0a247c602824b0ca9034e342878f0d0e1b8437889fd018728a430d8bec80f739d406981a3135201ec4eb864d05420e9c3ea8a330f9e030c178867917b5034e4d4807b0d0a2a7c516865513ae0e9c32687310e7628cc3e7882101871f3c15082db039231341f183251bbd01ee06783c9035e0b3416881390f76243200bc0d31462033c0a183eb14560b4c9d880171352275c0d7898f1092286a00bc2d300f628bc00b87c307d628ac0698a31024e28b46f380c30cc5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5bc4eb90db0bb2183c71c8fb11afa40e460e416f802e27ac067856b28ee1e0c04d8a2b018627043eb8e750faa0d0c02388f90ea624344d4816f0f8a072c1afca2905731c145d741cb90c6237c53d801713d615ac67290391d4e053c0b18ce882df030c4e08ba31ce9026e0e587e31a7a02c44eb801713d605bc50683e11cea1da430f87cd0c9a3a8c02482b9145e20dc04d84771a4e28a435484be857315ac29484190c3e31e44fe8ce5145209363528f9c83971f8c69e801702de28342b583e11cea1da430f87cd078203ac88985d9106e183c3d6843f08c239ec4fe416f9cea187c3f18d3d0f9a030c4e0852123e1030e3f18d3d1cea033c00b89eb123e0d7c02a82a9018616dc2de85bb02de02c43e689d717760e4407585d90572216c4398a1b1eb2328c042416f8fc6030c1f085a5002e27ac1af80cf055201c4515816f0d1619fc4fe838f145105be515816f00aa2c6450d419b8d0a2b0a0b7c0c30fca16ec2de801713d61f8c69e8e75123e05bc39887690eb2343c5158a2f02621a145ea878e82df39d43f180c307c2033c00b89eb06be34f40b781cb03360f748ea824d10c631b44eb87cf05422ad20cdc91f018616ec2de816f0572216c43985b7002e27ac1af80cf00aa066c15442b98fc6030c1f085210b4a005c4f5835f019e0aa4038910f1f7628a20e5c0c30b7616f42db801713d60d7c067805505520a9c48f886f111a30c40cdc165010a3d6450d416f818616ec2de80cf002e27ac1af82a70fc634f448f85d90c12436c1ee91d51862275c1fb839503b1030e067801713d601541af82a70fc634f43eb8e750faa247c89686e1045e0ae40cd856d13fa0e940e589670186176486d89d718da05bc5158e2b0b5e0e4427891750346019a0b7c68b0686217402388e911f217dc54687530dee3262061c0550572005c4f580cf225a15b44fe83a506be0a9c11782a90fc634f43eb87d5123e3b9c7e08b751a061bfc061816f0686436c4eb41cb80aa0ae400b89eb019e44b42b689fd074a0d7c15487d70faa286c0e585d91dce3f04307854b1c72118406141cb8fc634f450d83c102621f5c73a87d5019e005c4f590db1c5620944eb8a2b106e0d0c3458783008e072c54643a58a06183c2f18a1a8573005c4f5835f019e0154153912d045e1f8c69e8e750faa247c39887690eb2343c5158a2f02621bc434286f728e60ae432a90cd219e218c42e8891111a22f40c890af035e0e922b6c01713d60d7c067912d0dc20aa43f18d3d123e066c2b68391077a0f048ea83d513ae259c0ae83f722ea2e6c26a90cd14f915b650d8e75002e27ac0678055225a1b8422c82a30ada1b6436b83d106be0a9c11782a902f61f8c69e891f28ee15cc3e687cf204628ac4eb8107068617042ec85e3104a218c41b888d0b7e1bec5068d7b14511706307854b09ae2dd22b9c0eb1042176441b860f0a961e0c25a949c8adb005c4f5835f019e0154153912d045e0aa43f18d3d1cea1efc30d80eb1452176484e86fb0c1e286c6cf8d7c8337066c73a4565853a3bec4a2866a89cf0c8414e8efb128a2cca25dc52113ae005c72282c3032e26a419b903313fa15f47d6405d9c7e0c844a28a0d057e2d24038805d0ff911e60d18dde88d310fc92a80671026088c48841ab802e27ac13e8c3f0d3e15ac48f817b03b607840d581af1436178c53d8863109e007c767850d242e11a46358aff0dce185c0b1801088d309ec61f869f14ba4074a3f84e503b606bc63541e18d3e0782231c29f0f9e0c841de894516da38ec175445b8dc212ac37d86f3146228bc77d8c7a83cf216c616887303cd11560ae847907ad03e641480f8881f326c0a7801f07a607821f6c08b25d90dde05887cf053a48dc1bd806116da0fb4a028c5f22f207e41bb43ed8e22308a1f5c01713d601c4045898f0af236b21dacfb108450eae1e7917487531ff43fb914d077e204c3e692550f9a205c2078405009236bc39483c106b241544134379870628bc0588ea304460ea401e803906fa1cc43fe837909a50ea630c87cd24aa088c11a84050c910e863e687690b5e4454206925487071864156c7cd1a9e1d943344005800a0c342b58f1915663f5c15643798c32005c4f58129086627f432192170d5226a21b3c61d1dad0cf63fe8b8f043e3692171c56b22e224ba169c75910521c1c63d833d10423f9c1bf87bf15e639f20cdc221194105be326857508b217646798a1a8187005c4f5830d0dc228b41af87e31466247c51580b10f9a1da42d789d7092211a45dd8c6d045e0e441c9885f12ee03ac4108a7b11f2176441b850314361e0c220874f09cd00860b7867f018626a200bc19b146239d40cd80211456005c69e80e3875a38aa00bc19b146239d40108a2b002e0b8c0718a3300aa286c3e680b1009e17643b48b1724a9005e0cd8d3d1452066c518801713820b4c0c580211456383ca448a2e85a7005c4e0819b14620b4c51480e30262176406780211456247c4d4911f13ae0b8c5198e0f14360154517910f0de21b94548862b030a3ec410a42e38336348a169c19b004228ac1318e0f1a79038e0cd8a31019e0084515801713820f2448f85fd1c522cd403180b10f9a13dc2798e0f145e0b8c514826305a6443c37881d10dca292430f825d1c9e27f425580e308b50b8e27b802124aa28aa169c0211456) (ReplayFast.packedGroup 6 0x28c41c18a2f0162275c02e89a90d52186418686430c8a05ec0ca82a706f20d641d488190ff9017e516801713d6016c4e0801f14620e0c51780b113ae01744d486a90c320c3402f86e10d8a19143c9817b032a1434153837913fa0d641d480d680bf28b400f8a31070628bc05889d700ba26a435486190f9a1e3c6388731177a27f202ec05b1382005c4f5830d123e0f6434f827d187e017436287391b16483c570405d802e27ac13e869f00b62704186891f203a327490b8a7f0dc227f40948627239e283202dc01f1462005c4f582a300b6283402e805f0ffe030c4d4831701f228bc13e814b0d3e275c067829f18be0afc0bd833703b602e40d181af14561f340b781ab165206643d68ea308d105be0a589d7018626a400b89eb01f228bc13e83170d3e007c518805d18be05ec0ed81af1456017c514940506d218b430f87691705052e06189a9002e27ac07c8a2f04fa0c5c02f805d003e28c40588a2b0d1a1f3c14e837b18be118c0bd847903b503e602f805b003e28c441486cf07de40ba061c05d003e28c4061829d063e0dec15f40c3803e28c41bd89d70186017c02e805b003e28c4151801713d60e441c9839512220a7c1bd8c5f02f6065c07c836910520fbc7cb40f98ffe007c51886c303f2088447f896709aa29ea061c05b141a005c4f5830100ba15ac00f8a310546247c14f8c5f25da065c4c78a2902ca3a9c1eb83db045241cc423405f80ba016c506856b003e28c400b89eb123e28cc6a18aa1053e0dec62f8835057e1e0c38382f3170e169429585290832017c44380c325da065c4c78a2902ca01f467a8ce51d4e185c1eb83db0bd208a41d240c3802e28cc44389d7003e28c46a1870713524cec515911502960934a02405f80b628342b5801f1462350c00b8a33154220d43838b870b4a27ac02e837b053e0afc17985290a560a8c48f831f064226a44c7816500fa33d430b880509623f5469283d680bb016c506856b003e28c400b807100ba28cc6a18aa1106a1c1c6438b8680bb01c402d8a0d0ad6007c518801713d6030c2d285b50b7201744eb83010a5a03e4514841f02de1b841bd87f9105228bc548817b053e017c15e81d1065a263c0b280cb186200220b7c071003e28c460580c281f32e1c5a4870d071a047481040c58a1a256202fc05b141a005c4f5805d13ae0c0403880c30b4a15ac00f8a311352017c06787f9057a0314414817b010e28bc4c790310d3e115c0b2886c819f007c1bd8a30818b007c51887fd057a517c5a48b790ecd017e4d4805b141a005c4f5805d13ae0c0403880c30b72169400f8a31123e0adc19b87fd0ff2021c370882928be2d24517826306d228a413e8d8b20d2062461f8ae080bb01c402d8a0d0ad6005c4f587cf016201744c79433063205940628095019e017c14e91a4819f0c7c0b7405f856e2db202ec0710186017c02d801f146203e4517801713d626a413e8317016228ac506856b0d0a0c843e7829d123e286c58c91a5012a32ac30480cf07ba28a41ac805c80bf007c518801713d602c4515805b141a15ac07c8a2f0d0a0c8403880c3123e286c58c816f012a354465589fd019e017c514416f8f9e0a740b7418f812a05be1de82ea819f16e42da86070bce2f543ca87930dea2bfc64540c380b644fc506405b803e28c400b89eb00b60e2c061808b131e0c641f580cf06ee22fa067c0c3003e28c402d8da51a862dac10f8cd08187007c518805b1b4a173c2e892df2026560a02dca1b003e28c400b89eb00b6022c046898f06320fac72c837b28be350c31c837681371f3c55a405b8a42007c5188545083223b45c38a290dc2016c131862a80b7007c518923705f9007e3f18d3d0186270414f809b145605bc3e087cf1436007c2d283e10fca016c2a284191d2628a438984ba80b71f8c00f83e1002e27ac69e816f14361f3c4eb80c305ae270200fc16f0f7e026c51580c3138239d400f805b0d1a19fc1af89a880b7007c3c187e31a7a05bc3e789d714360154067801713d624c404d8a2b06861efc06189c10fae39d43ea8b1910c6011c44888c311f21d4c4868cc50ca6195454689a9057228a481c81cb031e016c316845b0845007e27887e31a7a05bc3e789d714360154067801713d624c404d8a2b0686210c06189c1123e28bc41b8685058a209458c8a290bb2218c67a8d0319e6152c392884f131e007c5fa8cbf135113c63f18d3d02de1f3c4eb8a1b00aa033c00b89eb12621efc04d8a2b0186270473a891f0e621d644868a2f13521a1416292051e1633145468a29042a27f40cb86b5020e3ae20b7c09b1456030c4e0829f0fc634f473a80cf002e27ac48f84f102de1cc43ac8d0f145e20dc1e08685104617641018a1b00aa0d643f5920528e617020b7c4f1013628ac06189c1053e1f8c69e8e75019e005c4f5816f02620f0450d805501d620842ec8203106e33d46d58783131e12ac71c854b0c1e203422389d70a1e0d0c58444f18186270414f8e750fc62ad41f0416f813628ac3f18d3d019e005c4f5891f02de28bc41b8821103e286c02a8391077a1764a3b8bef0c1e31bc4eb816306862b820b7c16f141a030c4e0829f156a39d21d2c977237905be1d2816f00910e9606189c1053e1f8c69e8e7504420efc3118aaa82df15ac00b89eb0a5214ac3c1809b14561f8c69e84d51436)) (q (ReplayFast.packedGroup 6 0xc340028a330142247c4468783027605bc1d28de510c505be0028a330bd220247a18a1a827700146a18a33002e27ac09d89d7192628ac74b874c82770014519805b1382005c4f5830d1d2e0e7208ac9a90d6e1e0c02d89c1002e27ac18682a717ce05ec0b2898f004604541ea826f0502083c1fb832713ad045600b89eb02ba00146a18a33110e0e64649872b10c628ac8468a1a81430d7485782a9100a3f0202ec00514661f6c6a1801f1462016c4e0801713d60c3448f804b141a148471188350f061c1c0508419083a313c6d28115044a017208ac0051a86005c4f5805b1382007c518891f14661f6c0258a0d061a148471188350e0e028420c8c4f1b4a087c3f886970c5a3ffc0bd8113935202c614882468143005c0028d43003e28c448f89eb00b6270451987db0096283471188350f061a5c186862f0c56063402e8fcf0a0e44bc50d405d97e21c04857816311de0e6c1cc8f57008d012e34b8c5d1d4e303c20f8c8f19ca08bc1e1818b15fe2fc4428850d2861001600f8a3100b6270448f80051452012c5178fc305a62834516856b1d4e028402e89fd0d2e107c64787790a5a06142c640a1802e27ac02d89c1009628bc00f8a3114363f0c506856b05a628b40028a29061a247c2a7854b027617643f08d4f13ae1714515405d802e27ac02d89c1009628bc00f8a3114363f0c506856b05a628b40028a29061a247c21f879913ae30d42e28a2b0cd2145c36a404b800a28a402d89c1002e27ac186891f199a1a440258c430dc6106454881850226017408a816f111a00c4465817712d60284431873302ba28ac30a80b10f1230fc4eb41778ad615d4211416f988601547d8411580b6270400b89eb061a0d7478c82a9141a01c47e085210aa6150a050c8a511ae085ca4386c880bb005c4f5805b13820014514869100961b8c0898a91030a310c666811500ba028439888a511ae085c25786c8822b00145148691002e27ac02d89c100961b8c8f585d902262a440c290871886333453d8047114e23644508217095e1b24398873321b628ac0dd89d70f9a43dc8ba41138e7252c2050c00514521a4400b89eb00b627041868ccd123e04f402e90af0e623c34446404b800a28a434887ff003e016c4e0801713d60c3448f886b11fe012c51581130a220d748578163055251cc1ee8be1022a1e2c32980a10c25044e0258a2b123e005c4f5805b13820c3400f800514521ffc43588ff145a3334734819b14f604c40ae8d0f00ba015403acf850c22223408a883e80bb016c4e0801713d6176409d813d21b653d44eb404b923e005c4f5805b13820c3400f800514521ffc43580f91352218446d88ff145a1a4466680b10f9a275c025805d00ea27f424885750b5e017c37084af0c5503e60c58fff1ace0a9c089851080eb02c44eb87cd0ffe005c4f5805b1382007c47f886b145a00145148691061a333448f804b00ba27f42ba805f0bb238ac1c890af111a14447e7841d0979017e3078d751f9e223202ec61f0ed21f34357825d0cde0f0450d8055087e40a4715404b80b6270400b89eb061a247c282850d0a1627f4446825d215e04c41c98a7a800b1ffc00f8a31000a1b0c169870d10d623fc517804b145602c41d0404b803e28c4386861b009626a402a805f00ba14344fe8bed0d6a3104506405f803e28c4386805b1382005c4f5830d123e16943fe83591fce0a9c15484ab02f6045479a888d0d6a08bc13d948b13f90176342801713d60174307861704ea057453d8c8b214d017634287950f26015403a404b803e28c402d89c1002e27ac186891f07b209f402587fd0b4a01741ae888d0a161a3c80e873100ea2a242b58da51419017613e868528e60f745e0816315c23a1a025c3591fce0f7425581631119001600f8a3100b6270400b89eb061a247c516804b1456017402f800513521a3493580f9145e3f0c6a68885141a0d642d2856b14360a9c55984a108aa05f453e40f980b62704346926b002e27ac1ec87ff061a247c96c8733153e09f44eb901d03460bbc15087cf077a14144bd82f1178238ec65a4005945a012c515805d003e28c402d89c1002e27ac18680c3145e1a1400240c39a9a0f2c35983591b390016516804b1456017400f8a3100b6270400b89eb123e1ccc54f82770186283407c80050dce142c4ac40058ad6317431280050c9d052e7eb852881f3068c02d89c1002e27ac1868175036a0aac4eb8e6f064e3132061c05d003e28c400b89eb00b6270418685210186033e3fe83591f7e3f9a061c733003e28c4684801713d6247c2d2885513fa15d428684431176185a02fc01f1462016c4e0801713d6247c01c837f18f61ff451785a51b4a04843428733141a2db413b856b0a52275c2958fc7198a163202ec01f1462005c4f5891f0dc22d2438b8107145e1a14399819b12b22a7c13b850b111a229446b817709261b22025ca2d003e28c41c180b1145e275c02e89a901861c843918b491fce017c34e89fd0096033c3b987751c3e259a067c7cd0d3603e202fc01f1462030c5a48107002e27ac02d89c10e423f9c3708a2d070628bc05889d700ba26a43548619061a247c02f83f704f6033c0d181c105a245d409c839115c21e3439880f9900e0d4c07e88170091033e3e686750ce22bf4398813115c21e32061ca2d002e27ac02d89c1003e) (ReplayFast.packedGroup 6 0x18ac564803f272a1064431812b095622440dd82d1005631d45d58f1906ba484c50b402b80560f1c3288d6a867f016400b87d90dc203544f081751a7a54b47148826839b1b8406a8059002e1f6481e8a3b0c561b8406a8059002e1f646718a3b15221b8406a81cd0792016400b87d9144a014c02889e1207a338c51d89291a7a346402a909f1ad624c469f8fb1133210fc19f8a430f9a187c071866f097e07443578a07102a3e444d1433f944a278449480e727960d8c01a81851395073602c80170fb2289426a80530dc203544f08175207a338c69e89f515da0c0483483611486073c095825b037705ec5128a3b1252029c04f89990596366419f844506c62c540c289b31396008c196820482eb016400b87d9207a338c51d8d3d1a461b0c1c883bf07820eb402489f509aa0c04548819f02ea41a41678a25014e04ac0238c6b114236e40dd412b92522eca06ac70901aa016400b87d90dc234f409582a10f9e0ef42ca88210f4a07341b48213064e0bac1bbc09504b50da63e782a1276a36ac5b68061023a088415f81c90642377a0e6c0591a7a436c3e782a1002e1f6430f8bdd2216555c9da80491b56080a095c70b0e12016400b87d91a7a04ac3e681cd136645fc780835f887e0b7602c80170fb235ac51241cd80b2005c3ec8d3d1c1e1f343848a3b0dc2074434c93b508de0a7c6d58f8f11e618ac44c86ab14e504ae02c80170fb227843c18a3b1a461b0c52181cd02560c140d78d9924e6138c12b875311f20b4409c80468257016400b87d901aa1e0c69e8d230d8626cc09589f507260e5416e8d9924e6138c1a4c75305fb213447d42dd80b2005c3ec82cb04b714c451241cd80b2005c3ec8a430cfe278406a8d3d267626cc09589f50602067c167805902b3005c3ec81539252289402a8b190c7904ae41683ad06e60a549bd8ac080b3005402c81030202129c291812b02a6166c0ac925d06050566311942729b5054e00a812b00b204042c7834901aa0c0a095c58500b20b740958523094e188c08181010faa07346eb83490dc20354671903d0c56106420b8e79087e012447582212ad6290a095ca3b0faa13d202cc4a70a4605642d087d5025639b432b80588257180425382fc80b300540ac87d50a46129c2d0812b147a054c14f89cd125616947368a1900b2096c5cb89f682a7054c00a81590faa148c25385a10c021764311835125e625a432b8417162e289a0a9c01502b21f5429184a70b42169430086232362054c36f8d3b0442195c50c80491cba14a20acc4a70a4618042d0815906be0bf617e942686bf39b40d442fd89f6188c10f9359048a0d4c82a91a0839b04042c9862305ba073473e92dc839b0b7451d86230b26040c92e903d039a01243b6936f14861b84268872f0c56106431a41cd85ba040c92e903d1476188c2c9810109f20d7a0acc623094e056408081030b6205642c785a5002a293451285232572340c2a58a07087e24242158a9482b328942d282fd039a056450b42fd8c02188c59a8d3b05fa018a16ec1030202148c253862305ba548c9b7803f0c8201221afc90908321334315803f0dc24d620acc6010bb23f6c0ac8d9a85fb1804311801505fa438c16e94a885fb2944954875b14a24aa43118a51255234f429184a50b462ac469d8a171a7a29449548ab10a4612942d185a5144a10bc73c42138f0626644fa8319144a159c4948015000a1b4468c8cf50b5a16a42f8854d1b4235ac30a8099087e0bf45218c09074a143c61888df10c62a740d9821285fb1d7c73042d78afa384a162c38b0ff10ae60e984fc856f25b420042819616281213dc015000909deac089ec84c7058c5fc425f975a27e2126c6150c22169c9f442479342097c4f8421793d2427c4c341d59302427c4d341cb8c1e184428686668383169c4f341ab9c461fc47038da4831328746ae89fe82fb13445e3417789a2130c36d416f9b56156a064c5770191045650e8a0b0cca33944fd40b18442072202ec15d07360f5a02dc9b90f62279a010c21f0161007e6d28602802f01540028d43003e28c402d89c1002e27ac186802114521c3402e883525422c6c1ac877d1fcd044e0bd8f7480bb00146a1801713d6016c4e080211452007c518861b061a01741ac8fe7054e05ec79a8f75099a101c7338fcc80bb00146a1805b004228a402e821f003e28c4386861b16363de42d28da5141a215c294890308321acc321405d803e28c40028d430e1a186c02d89c1002e27ac18686dd0db2101c7ba864302f60a9c1ac8b1b0f3a20d2010c01713d6016c4e0801f146200146a1891f0276008441a805d030a044c08a8e23141904560c289190025044e00b8005106a350c00f8a310e2a2ab43fc801713d6016c4e0801f146204ec48f81d480bb005c0028835145e27ac02d89c1003e28c41868d01054d008600b89eb00b6270400f8a31027601744fe80051a861c1c08a84ab1d4e3f9c50687fd0b4a369410f81130042001400b89eb0afa3a5c67a898e8043016c4e0801f1462005c4f5830d0a4200146a1870719e2162c0108a2a822700146a1805b1382087c00f8a310e0e05ec0c5811282770c3441c41158f0601744fe801713d6016c4e0830d003e001451980a10fb6247c5f8888d10be3ffc45889a9022a04ec0b7839b079a218c6d08a1a82df005c4f5805b1382))) (q (q (ReplayFast.packedGroup 6 0x36604a8059002e1f6412d405786be015c06c80e500b234f401587590ed2005c3ec8a4319c61a1468781310e6224a451292730ca606d40db83630a61039602c80170fb2278415080e481b3016469e802b0eb21da431286bb1a1e0f0400b87d9024e278415087cf23ae052406c412786020bec4fa836f139503ae15389ca80e7039c67e405780b2005c3ec80570dba4d6403980d5068a0364072837700b234f40158d0f0782049c0aa8125007e049c02c80170fb2289469e802b0ed2290c3ac8ce30d0a343c1e081310e6224a46919273036e33f48b280a52796111c167842910ba105c45e87c107460f24075412780b2005c3ec8a251a7a00ac3b48a430e6224a42ec80550a961c9493940e580b2005c3ec8d3d00561da45218d0f0782278407180591a7a005c3ec89e10f9e0d64015876914861d6467186851a1e04c43b787311252348c0a880af1b022664512856724e6068c1f18b1913ea51cc431804712f622841eb923d0372057c288921a81b3016400b87d91a7a00ac3b48a430eb2338c342873105e603644f08c2f1899035602c80170fb234f401587691486343c1e0835101ea052407e803f01c6278406a89cb00de0c0418389f513324b1c01a93cb14e101be2558059002e1f645128d3d00561d6467187691486343c098873112520b749e584470852105c29088f3035249cc0db863d0c0a1534167806f00ee0f1c5ac40e38e621f3c37e40d580b2005c3ec8a251a7a00ac3b48a431a1e04c4398892905ba4f2c2238429082e148447992730c7a42c4302407380ae016400b87d91a7a00ac3b48a430eb2338c3428731053e0a843d0916500b234f40158769002e1f644f089cb0eb2338c5218929144a4f2c215812711e5015e02c80170fb234f4015876914861d6467186851a1e0f04098873112521b4c203841300ae0d3c1a98061053e03d44f089cb144a49cc0da81b722ca33f49e58363216201bc0398a1700e22aa44cc4057893a00ac3128059002e1f6469e876914861d6467186851a1e04c43b8873106b240046d589f52286272c726830d24e6068c15390cd22ca51cc9a0818b144a4f2c2238c33058e2c82015c059002e1f6469e802b00ae28ec31186d7081a035433d867f050e290a06ac0591a7a035401586230db21b5c2798063078204c400b87d9144a015410f849d007e038c2ec8057147624a46b5854d01ca1f0c3e787cd12ea080c4f08a4313960d641b98a59054e27d40c2834306c5039606a80591a7a00ac31186d904421b5c2798063028e0f0410f849d007e103400b87d900ae28ec63080e5148619bc033812b04060d641b98dab13ea20dc4e5830d0d5a4d04153412b85420d040e381ef0d5a07b41fc833281cb035401580591a7a188c36c822118c2176400b87d900aa28942a68d6b0dae13cc03183c10262099c209821101c6015c51d89290c9a2c6407289e1014a18f432a87cb053e272c17d8bb12166242a072c2a116ae0bc4563883704260722071c02b0c461b641e886d681ab188c02c80170fb234f486d89e100561b6436b83d101aa036618082fb13ea2d044e540d580b200ac36c86d707a2035469e88270f860d441ac80170fb2015c51d8e2b148619fc512822121b6073c41289e101c603944fa8b4101b20fc44e58ce31a32015489c80e703761532072c059002e1f6402b8a3b1a7a0354413882500561b6436b83d10f860d441ac8e2b148619fc51290db13c224a469186c3079231b41a18d1900aa20dc6b58b190f061c944268f0524e5038e00b87d912520b3416781b5036e029c1b18d6a81ab00ac36c80590dae088406a8d3c80af00ac30d86d7080e0164015861b0dae1b641108d3d00ae03561e084a30091015e02c80170fb234f402b90db13c200ac30d86d90dae0f4441387c30c920d440bd83592272038a02bc05700b200ac30d86d90dae34f42798063080e0f0406a87c3053e192432183330d66240a06ac0591a7a00ac30d86d90dae13cc03183c1080e005c3ec805707a20d441ac80d501c7272c24e8daa81ab005c3ec89f5061a2b6202bc0d500b2005c3ec8d3d0056186c36b86d907a2015c4f08b4113960eb441387c306a20d64800913909822b5a06ac059002e1f645128d3d0056186c36c86d707a22d044e5805713c20bec1d684f300c6101c84f899901aa0d043248643120607dc66440d58c363c0c1014057a1b630e449e8b568057016400b87d91a7a00ac77b870f0e0a042467187cd01aa0dcc07185d901ca0a849b0806105b6080c1e880631fe213dc50380570255039602c8d3d002e1f6401581091d460392095c3e11a0503963e692551bde289206ac059002e1f645128d3d00561c1408487cd0c1a3a8c00b8d3d0f9a37bc92a402b8dc2016469e80d500561f3c1de833300b234f43e780170fb22fec9da8377106500ae02c80170fb2035481e8ce314761b844f081cd067e0124015812b05e60bec18389cb13320a7c9d880e506de23cc9998a06825718ac02c80170fb22a440988a25125234f40958a4301c6346402a814d1ad634fc7d88415168202944e5865d030a06345ae8f91042904ae1e48d231cd22b2442e88bd07460b340ac82ce8057073419f80490262016400b87d90dc203544f08a2502ea40f4a8b8ce3147624a469e89f515da0d8419983011486073c3df87c10f862a447348aab043e) (ReplayFast.packedGroup 6 0xd864158b1e82a720ac0a940398072548a1afc5850ba504162c2810486af161425440178b42005a1a2c59d002d0cfe2e680168667164c00b431b8b1e005a080c101002d040e0818016860f164400b42ed8b8e005a172c5cb002d0b76252801685a7129c00b4299893e005a143c523002d096e28f8016848b23040154241966e1712109c6a10ae1080e39d8be88403398c6424003800630920feca5525f107ee10082a883df18cc61b41ed864a0a620f4d09b1739029e0538362839b0ecc57341458fda05120dfc2a11bbd06ee6bf938a83731acc4994015802a118a0dbc053102d06a63e68a72834300f470c400b801616320bac6a31ff905c60fe8ace813b2cbc04e4169801a31ca0afc6b5048102de35780b6801f00f4ac14007801e001a0acc3210ac903362be80cc82ab0a847594153870a371a0a4cf691b9904ae4158da2824b1ad444a411f86521ee207fc6a7023d03d62d38ce481bf038c06f40af86f600aa002ce9b14b60bcc06c830d0626261c00289ef038603d407e89e50aea15740578c4d13ed02be4f481c30fb627c40aa8095015e46642a8843f226903f601186af01f903d652d8e9b01b20c3400289ef03860c4c4c380f50ec60eec58e400581b20c344f480ff01b20c340028e3913c9046e3f1802a81ff0364186855c81d3166c00b40e18b3e005a002c64d01b20c3418989871d36296c179802300aa27a42ae80050cf622bc35b86b5002e27cc4f682e513ee25e42a687cf012a03842be8a771b261e8c0ab85a517dd038648b89e703820c6a002c0d9061a054c07081a301b20c3474d8313130e27a401182f301fe01447d3857d13ce03a40a489f7002a00140e088b481d303fc06c8e9b14b6144c1868313130e27a401182f300a23e9c2be89e70aba01542a5843f0542122420c8d9b0a5a16940e08071002e03a429181710236049456940ff81c23a6c52d81bf0092068c06c830d05e603fc095814913ee1f3c5a7414993e61a143268f210ca903fe06c80ff0055038606c830d1d36296c189898705e6052479d815305ce03841dd804881c30bcc52d8e9b01b20c3418989870292008c2ae89e900aa144c0ac854b087e03820acc0d9061a0c4c4c382f31d36008c1058e9d0341054e02a80950aba15344f4414980463a74106855d13d201548b090df1952479a06cce9b14b60bcc4dc8319130601544df8c9702a605240ac89bb0046057c9c78169289603644e48a6b0a9a0b9404a8e1129d20b9a0b4c6af01fa542c4a0415f94b61f3c4df8153192e0154179854d012a0a841764159937e15d464b8e39138a3a6c52d82f30a9a02540aac2a121dd054e74d8a5b0346070ca25815313761a2c5b941539d36296c0e1944b034626e418c898301b229ac0a9938f1e8219520a9c015000a296c3e78e9b13720c644c1802300aa0bcc69f809505420bac1e28fa70afa26f42d3907d1b7e2e9a0a4ca5b061a0c644c180af05e60b9c095c3bb14b5049e2d1801681ff0c3407f8015000a0b4c3ef89f081ff296c1868313130e02bc02782f3271e1f7400b87db077627c471280fe821320a48fc40d985e6296c74d802b0212049c9c78e51137e1f6c4e3870701b213fc28a912f1fce316a093c6b7004620a474a91f882133a6c01186b70afa26fc4de8109139a005445c8004821330344df8c970aa6296c74d86b71e760bcc3ee80170a9a025431180ff85421c1c87380490776040c07f82eb217a528a07ec1c3150a2fcc74e90df1b7503d63568e6108222dba075c5ab139503967b88bf081c70b4c01540d98d6e38d202cc0231d29015e30e84090c9100ae7248059002e34f43ec802b0e62343c3b487590782290c671868500ae0a843e780d918a903560f481fb1899015e02c80170fb234f401587691a1e0f04311805714760424521873113c20354071829f16c20d3c07e821f007e10c4324819701c9038e06a8059002e1f6469e802b0ed2343c3118057147604244e580e30832101c216843308624d6450388f3007e0f0c2b780fd133205a4294852d0b4a01c409740e380b2005c3ec89e11a7a00ac3b4862300ae28ec084864900b2005c3ec89cb1a7a00ac3b48a430e62038c072c90d1365038e0bd8059002e1f6451282fb1a7a00ac3b48d0f0c46015c51d810914861d64671868502621cc449482ab0ca601bc9e5807917da285a06ac059002e1f644f08d3d00561da4311805714760424521873106b2049c06a84090c9205ec48689b3032e03aa06ac059002e1f644f083591a7a00ac3b88769039e188c02b8a3b14861d6439880d51396038c07280f52002450c4869139136605ec35a8c3281eb016431180170fb2127420b843f144a4ca453040e580b2005c3ec8d3d00561da4521875919c61a14398938481c7016400b87d90c46015c51d8419085a10cc50388f307c2357a06ac059002e1f640158d3d0c46015c51d876914861d6467186850e6236ac218849d1a5901be32a8653198a06dc485405780b2005c3ec8d3d0056343c1e080570d9a03541a78769148649dc1ab80e313c2049c3ac86252a2e091401f80f50d960d7c03740d580561b2c370835f00b2005c3ec8d3d0ed2290c3ac8ce30d0a392c3d0405780ae016469e802b06be343c1e080e5069e087c36980d481cb016400b87d91a7a00ac3b48a430eb2338c34287310542278412d815324e5)) (q (ReplayFast.packedGroup 6 0x53421dac1c322310ea630c86a914ea101432143578ef61f3413d85d10b9e1fc429081b706ce10cc699835712060d4c6948105029a209a1a6c31b0ffa1874a718fe683731acc1a681010c3a1ef432181b9099a03a21a6c6b30f7a049a174c2e90f7e3d9c322864902060ccc35a840526220122174c34d0f8e0ba41a8434d8f9619241a68407024d0e8e7e687f705ca3f9a1d0c61d16c90e6e30c86a91c79097e19f825e87331ec41bd82bf057a0e06a19824c86ff1f3c30e8780821320a4084896f18710dde287860e85d30c1c67c42b5874e0d3c9ee955d07f5097e172803e849b26aca2b8556809f013c2ab817084570dec8d48b5128660afc161831f280907663fb87f505ca2cb20e5c5b907bd06a62be8b62834b530c7148344831f058c0ae81d882330dec63340c98fbe28fa014c0290dc201a414e827b14ae396c02a8b0700fa34d407985db034a063c179831f0a62243c0d486e30dea1bcc0648119147e265409c8da1096d06a66b585310bb6295c51b8a3513221ba437384471c15069614e8321031f1f3c13d818f0a6105fe3ef8a36823325343718165132d03263718995206226ba03ec9f31c1a27c2014c3bd005601a408c802900fa0a743e78521198d01f6334918d0c9a016c13d83810b4e016c02a829d058e14ac0388b55064201f406480f394421b8c50e40c98bb602ec2a68d6b1aba2e9c5e2898702ba0de203eca230176265a02dcafb142900a6034829d231a00ac37087cf19861484529817f105220ac02d84e7064220348d7956522b22e344138ff10826015c2ec8e77005215fc80280f30b4a01c429580b280b700ac03486e102fe20ac661852104f601f43138437083250ac2d28a530a52016c600898a80fb00ac03486e102fe20ac414829d19861484529827b0c3204643e781a90cf601f441385d91cca0bac17992bf01922794502898902ca0932064ca53121e03244cb89f323162852064ca530402340c2aa854b03820574220826280fb01a43e786e10056330c30c829d04f614840d4817f105620a48c6866105d20bc4179809500ae05ec15a87fd0b4a294c487825f0a560ddc03e80c9140a27ec2ed81ca819303244d0860b136103266b881a50192092c11589f30aba320a1bbc5311319097e02d898b134a097c50a41a98812190a0bfc61919861f3c58288231042190c3309352823301a437080d98c3e16bc3e7829d08261f2a04cc6910dea2402034c0990c9a0ddc4dc891304f6001406c89bb0352270c1bf867b0d561abc4e4899d192e26fc02a8d6b087e1f7c4e38067034643f434a817f1ad601a46ba8d8b203a14447a18dc280d335ac69f85050a16112c4678aa312ee01a403681630b5a36d408c437f84f631fc04c87cd04f6187c3b4866f1bde26fa1bcc4d70896233c46a88d9110202a403685890fbe12b424a41a984f6026406c89bb0d4e06a463f40d984f6036463f40eb8b5203aa131c6e90dce058c45d89771275036664b80d8835b522c06e827518d503661bb80e301b220dc4dc800513920264361864d122626fc0c1c5750d3a15540ae8d030b4a14346ba827b1dd21ffc6b584410b323054635825723b103662ba83771372038c4e4869d01321da430f87cd122609ec23b89bf192e31847c88d6b1dd21b842cc40cb8a1a15d42aa80cb1aea05741314099938a09ec0d68379012a036413d80991386271433f891324e6194c0d189bf0bb6157c3928d95136d036664b827b06fe038c4e4809913860ddc4dc80d9138a244c4df855f03060e0c099813917290e0e39f873d0cfe322c43188c5076a3a4c37a878500bd060e2af873f229e2f1412491711eb21e145708c8b1546060c548437984f614c44df40778cfe453c2b5824908920bbc46a88cd00ee21342888e6885df112446788d5154637ac426426390c6144463840d986ee036204cc27b06f202620f8d0cb24d1077e32186490d6a240a04cc9c504f602644dd81ad98c626fa008c50d0aea40743c6879304ea004422180cb0bc2219c42981ad04c605947e39430835b185c91980eb8b5a2f52008c50d0f2609d49c3901d0aea11ac2338fc71b22155430b85e10bba16b400840cb8a1a1854774826281330ddc00289b9139229ac4e2891304f603ac00c80990196267413e89bf00aa325c0ef81e11ad634fc0d68651203a327411785c105de16b409c8ae0819709ec1c183771372008c35a898316ce05944df8c971ad650d430a409981d6006413d8377137200142a980990046260c0b280cb00e226fc2c08ba70b4a0e3a075c27b06ee26e41c180eb01321ad42a989bf192e35ac45c843f137a12242be84ff1876260a04cca6b06ee26e44e480050aa6116431289c5122609ec4ce827d137e325c69f8b1103e215f44c18165120a17c467a847501323e1432f85ab0a7e211a0f8c9bf192e154c4de85810b4e453c5e2852922e207c405c838d9eb221da075c27b14d60ddc4dc89c907060e344ce89bf00aa325c6b5843f090e13fc54c8d8b203a183c5e286e116d203ac6aa89bc871b09ec35a8fa1091e132493f89bd117226fa1c1c419087226f42b58c2086ff09e44e3437981c631fa1bbc02b04f61f7c13f89c684f31f7c13d421384f2084a101c5e5040507f684d81fc84cb1f3c13241ed874e07b21b7ce55106106fe3e781be86d300f47f243638a4223b20dbc773036d) (ReplayFast.packedGroup 6 0x1a443268b7d05ae116417dc055144218ac2a58fb116b90b5e5238691124a3b842aa8d0302223f3c0bec5c31096239a077c3910fba0b240be83c905da096c3ff85d910121f6c9508375074e4ff49d886e101de13cc52f80c71692517c1fa8af11dc2291c4928edb13ba2884284862d0f2a0ae416642c985da096c3ff80af906a1fe41ac80af000a3c1c55f92131a3d05f63ff816f85da096c95093fd170a0f9c2c1854102fa05bc7bf834509e6005a160c62d141d0a561698ab8851b188c4a18289843e4d649fe83331add0a162dc85b506d6212c45b42738b6a3f1c297426d8c32355a134c2210ee21b6208dc7431cbd024e3ee82e4806f024c01b82fb00d227340778a5b0236272c1ba87fd03af1f74176415182a22aba0b5c2e52541024e01b82fb00d227340b5904f137e325c6ed8093059220220b5ce9914b60bcc01582951575046e01b82fb17fd03be01580ef006e0bec545816b067e046a0b5c069193d046e080828705a6005a07fc023291e03fa077c03705f601a46598d12806f296c74c8aa701de00dc4ef82950d66046c4f1827b105a0cc40b587171a0d05ae416829523562edc85041358f8203a208dc02b01de00dc4ef8a5b07923df438b87dd03b100de077803720ae1e0c08d93010fb6344c3ea89e10e1a255448c8d02823700ac01b905701de296c03d85a512aa340a077c0ef0055042e1c8813481df00dc82b810b04da26dc08d930101de4d6c55387db1a2625543ed87dd0fc615d448a8d030aaa16940ab804b13a605aca2f41358a1a15d434b83c9100a340c2aa8157022204d41fc826f0f2a1e4c37a86f30e860d9208dc0ef006e415c9ad8a5b04f6046c4f0882b01ea274c6d487df1a25042e0778e9914b60bcc14a810b0582278a085caa705e603bc52d8e99052a042c62c802a82d704046a5415f853203a2085d35b006e415c2ba85a50216055c30885df0b4a00dc82b802b05da3394827410b85e603bc52d8e99052a100c417802a81df00ac1ba8a5a816f0e2406b4037806e03bc9808a5b0faa0dd44f0403794b62a9c085816d1d3200dc5538955051a015452d810b02da05ac0ab80b704da03bc9808e9900460f24179935b0fb6184430a8d130b4a13fc282815f13b61abc464804908a6517c246857d126d057e39d8e3302be1532085c0b704da03bc9808a5b0792075c4ed86850e76042c9ad8055051a25542a68e33211a057e29a88088217042c5538e9914b600de0af8e990d6a02dc553802300aa0a344aa82d7006e35220ebc05503ae10fc55241d7954e3a6435780b700460bcc0eb857d1b1e0144a8041d781de2a9c74c8055016e4c0414686af00460bcc827803704d2376a085c0b7154e03bc9808e990046296c17980cd209e15ac08581d70d5e0a3455280371bb610fc134c489012a10646298e2683af03bc5538a5b1d320334827856b016e09b4980935b1852041c4db8313122a0f244ed873b12f238cc786828d12aa1534404813904a60d92085c0ef26021f743ed87d51a26278419f8f78816f2a9c74c810b05e6296c05b8717005502de09281510d6e21a414a87b70a26145405b803f273a05b41b983f88217296c74c8aa702a20bcc35b8023052a083c9ad921f1c9a380ca95810a82a321a435b829504d222743b080b68217042c4348023052a1adc107817b2a8e144c05b89db273a278441d8b8f11a5042e43482950f060f247be8bd108062abc9ce816b0ec503be0158a5b154e03bc0ab810b13a62e0413c8d12821709ec2d38ba7051903be13d80ef00e2042c8a7904e82173a6452d857d050a025402a81d7051903be74c82f31c4e0254298828c81c311243294093954e3a6400283c9017209b4827855f0126415c011854b087e1f6c68987d5006e1cec7a18743152604c449889db0d5e097424487c10832366c4f083750b4a169ca2f8407018f040400b4093a2e617942af869d0a1a3e442aa8bcd0be615340998cbb1a72175201bce99154e001417984ff153200dc028816b0a32146c01d84c90046031c0a88092818f413c553855f01de49d41394037953213fc827826d154e0bcc063803709da0a242bf90570a3a13245e2827b01c24c0471b85e502161552144c03709da13fc54c80c71d322a9c2af802301df413c1798bc504f64c042f2912f0c2a16940ab942f01c100de82784ff1532031c74c8aa7000a0bcc28c851b0092018c01e84c900460a2401b921f090203bc71b8273978a038201bc0051d3201241448aa70a36008c28c84c700c6523c54c82f30d6a0834134803704c21b6c6898e990d6a190c3df88270fb64c02063c55f012a031c17d81d792aa1532063c095192e153204ec129071e0c4404e86e11caa243c06383031caa1b843ed89b5149e2914513899b078a4a8434684991a121b9c17684470a6217c40cdc5db096d031e52587dd00560bb4950409d871e04a472a80c71496291c5108a3f132a26bc53c86850bca066c7e8878f0a9a09cc04e40c7818e1f6c52240c78622075c063431185460c4463b41d78e8a0f12063ce55121e1f6c4da8a4f144e266c0cd868d1fa22d2c3c7926b013a075c063438f878e00ac42a838f0c3a10e435a864702f629b403882ab07950f1e1e3802b10aa0e3c35a84390c3a29b47bf8aa7118200121e5c0691a3d0c0e9548302878f1ad401182d6878b3a4452743bf8642)))) (q (q (q (ReplayFast.packedGroup 6 0x75c23a83a50c2902862bd8097144e35ac495845910fe15f40fe813b0b4a2e9c08c816309ae0e947d884b50c550226513805513ee24ac00789cd0a4a1f8c17682530112266c0b280a113c60a840d28391274605c467f40a182ca027c09d889f02f9011e3ee80af05da022415c800f000a14943f1805504a60b144878047054206941c887db2586351c050894d02e30d6c0be40898afa06a42a08fe7011205c20d2c2b905da003c1848fe7086a06a42a28f7f03490c26176817102020d42023c00f000a01546a387db144227749e2854b186a0e7440480c1127e138c0238f14858b0ae40078d1e85730bb471188350e0e1ff41618fe684a70bb400785d9068a04040b8837d1fce10d429b40af8a4202ba128c25304a1075e2d4915282fb18447c2817c815f02bc15c82ed1b4a0b140eb8a09144e318c5338a44858b0ae4176825503ae0ae605782b90e0e1ff47f382c3061228245138c63148a1d5c16243098fba0b0a162c623093a1b5a161c299002e0a5614a810324b90ae61618a4b0fbe0ae2161c7dd057302bc1138b7905723f4c2a242b9844e05c41ac800f00e2085a119c5831efe0c2429e422782020c242a291490a7902be18a81d7015d03f619380fc842f351c8a08d1e840f0ae452541fd9c4606a46e98fee811f36dc04741cf92ee0b2204dcc630305022e377890080cb1f745048a27088217b42a5400f86f6003a014c217139d003e0078029011615f42908226805300a4032829d0136073a0a0c9970d0633d2032c02900ca3694311814103270a7c0fc8d0f1511050601481fd00cb00a4a2f808d061a003a014c00f046609ec91b87b10052022c2be82070282304c0bd85210a8610642fd862f02fd00a611987b1246e09ec151806503260a7401482c3057e05ec18f85fb058a169431689911a4227b2162c7b10326019414e82bf063e0b0c23787fc8327019400781930619019611987b1001e0d946d285cf0a4214ec29c8363246e0a747e48065004a188416243658ffa08cc130836384661214038827b042e0aee3ef89950ac22882119c00f039e022c2be820707da304c15d817b06c60bb429082330a850d8e0e7800f040e304c0bd808b05760fb42be94650a8e096c119c4190fba0d8a0e7c233039d0d8e51e8e830c5d073e00781cf061b148421585448613101c00b42c58d763e820e7c1cf0467169417687dd041327dc4cd809719e9073e0468171a8d22de43fe4119812e183a013c30d170d003e14f81191b4a009c0b881cf0116174417681f9020a003a013c171039e31a41048171039e14843118b3f004d05c608c8da5039e1744176823301160a7c10f800f02e20412119c1cf0232148417685a5012e07f414e8ca706de1f745048c63148907f6184883507160d920e7c11903fa073c0458da50ba20bb400782c525bd073e08c838b03fa48dc1fa85a50546073c119829d00520b0c0bd862d132227b453789fe8467073c104c1930231073e08c838b03fa48dc6d282ed0546009c0148fc90fbe0da2013c119004e48dc1c585210ba23694176829f1b922dac1b18f8f0d72073c1048233135646a4162c3c1020907f608c82ed0fba09520c9c38b0b9e369414f931d03264dca08cc2c503fa04621b4ca0313e2564452341fd8a420a74032840b2661046616287fd246e1ec408c83f50dc2122c03881fd0a42392c99842c585761fe43fe86e1058a28f45048697180618b420c817b06d10b1629087fd0ff220d45bc9331080e1f7406342bb858a0aec41a4369906a4cc48068b7884c306fc0308261100d0d9618487f11b4a0a7ca0a8f8f16d64dca1b1c29f101d0466045829f02320fb41b4819c85771c5c1c5942b06c618743fe803b007a0aec73f430d8ff22de441a430393ee0c5c4da42fb86f6464a15cc7df04b509d639e8b2284ab1f7c525413d827a4842072c26d073610ec6d292d4810b4bf4324404193e224943c180e4801b01043e78a370572016c34882a10a421f2c310800c808328dc15c805b0de61bd4492884b116e216c43982750792234c4ee91c7072652fc1ea8165010a01041b6408597360212020c30d1cb61a4437a86f30dc224946b382a9135e0d641ae87fd12ee16943cb82c9059a0bec0208275297e0d0c12a8c150f26491451f828109fe15f435784ea85f72dd416bc5e114f50b261c9875480fb0c348578bba801b18bc6218e5b0dc20ae402d8361001a01f41868029238d0ae6610827a801b28fc3798e5b0dc209ec1b0807d0572003493982c90bb62882164c1a3147e249451087250a9a53cc04a8d94845f176c392400d845e0034271873f0f0a32643c3818f0c2a16b45ac83da857309ec6b58a20823b2cb42e7813681831f7416483750fba0bb43ff85250ffa1b8408e88090fb6030422c80ef29ba291c326812916fa2bc434882fa823710ac87f40ef85da096c08840c1823a0b5c3ee82ed0ffa0b2412d852501de0304088d45f05a6031a060c7db10121b841e494dd1dc2291c49293db1db619345be869d0aaa340c3ca8157022209bc1fc82f301822774150834f1c52201a060c69d0e861a0416782cd0236175406082b9118a11b45488fb1084d04763ee82ed04b617642f280e9068a40ac176825b28be047492f42d78fba0bb412d80e90ffa131437083450ffe1f8c29288090fb604045a4945f007e2bc453c8a47044a) (ReplayFast.packedGroup 6 0xbc2062c521019e002403a8fc301120e3c094827b0c4a1f8c07585a51b4a089402a80c901f228844a391bf018a4f5a07cc5db014251dc588860f1a5e142c3ef8925135e5454381873f2a6903ae0048439001e01d40348005189d033e004807501121dec3f687ef0a4210e413d8f4d0a8a15f4038826105761212062c2a106fd0226004800f00ea01a400280890e1a02bc3b48d0f01f21f242998dfd03f102be30d8a890a42369404240898a4201d413d800d015e01d47e180890d160712044c009001e001403a8069015e03ac0678da5044a16947e1808904f615d4062891d143e288c51086e719320042044c27b01420222075c27b001a2d2408386e11f860314044c27b18c6071404440c5943e288c0628a20811315d413d85db18c634fc6b5892301122902057c075001e001400480af0a4203aa057c0090ef61fb45a48521015d03e67e18069010a03e435f8ade810b186c38687fd06b23f9c21d854500e2021207ccda508663a02075c069072e10cc627826d06ad02be219845d2292151203ac00900ea1c5c14180ae814f318c5134075801220d43bd406d8aea004439f850d034a09d400e402181ce029c2a6401f80aa09ec24287df271100262908008803b063c30b86150b5a25dc16b400d8fbe280a004c01d08b200847e1800f00d209ec0028055003e002448e89e9143a288c66686911f46003450f806d13aa0a841de8b011b4a04dc4c681650c2a01d4282889b119a03ac7ff862d1a1a06142248cf681d71b8469b406d923a0d0c02385a5005e26342be81fc805f011c0b2802f0c2a194c3c48a7e808f184430787970a16063a017c16508ea185403a8ae109ae2dfa006c451008d00260078021003a001400f80551f8609ec3ff8531012a03e43ef8b3b001a295c00489ed146a28dc588802f13b20a843e783bd05e20b6c17581a303921954193873f1322345c13b85f101d625ec1ed402f9c46152c5888725213e306c32a899107221cc42be8dd303fa1fc419e400980423f0c0068a57001e01540028b3b01f201a400e801f04f614c404a854b08b2149408c806d05421f3c1de82f105b60bac0d181c903a20c9c0048b1112f249cc04d89870be200bc0cd409b870604f40ae8b94801327bc4c980a1199a05942f8802f1b422f545ae800907ba258c317406d823200847e1800d14ae003c02a8005167603e413d801f0a9601a400e85310fc6026c0368af9139e061407380a680db003c002802104f62c4459d87df0a62116403487ff0a4a1f8c0508ccd035203dc7788cf1030a137c37985111096002446b8a9d1eb201b40f482ff0b4a07f204dce230a9610fc2988095037615f46e981fd1de233c42d28da50fe2026c4d6411980423f0c0068a57001e01540028b3b04f61f7c07c8069003a007c298809508b214944f88a3f03521b0415087cf077a0bc417581a324e61cc41c190db0be238a44ca832703910036010827b0fbe03e402a800f000a007c2a5843f00d2007429880951f861f340238a3713e21a4409d80a1001a277415083bd1b7a0bac19c89af0afa3bc2006ca3704f630d49c4857d1de226bc357802308f6540420c84d50c560034379951481f301540078005004209ec00f854b087e01a400e8531012a11647e18927147227cc3ef813b148e388c0238a5714822c4408c89970afa07f46e98ef119e216946d287f11362026e0bd8ba70c1e087c011815709fe372c07881ff0919011e75187cd08e61da430f8067183e071a00fc055001e001400e80211f8601a413d85d90aba1a0c2ed85e10bba287434887df0b0e28840238a1f003e039ca3989d506b20a8486d81f91a1d007e3488ccd123a11644318867118603e4589805f1d26112432987310d2211642928423005e2634311857d1512007a02fc5110de63264857816306ba430483540479c56046c2518d32803b00847e183f5001e01a413d87e3000a1f7c59d8183003a27b44f489e513e627c457c85311c7215547c8818513de11cc0be401d8306003c00280211f862cec13d87df003a27fc50e809b147100760c1800f000a00847e183f5167609ec3ef8a5f00d204ec02389fb144608045108ee91a0614342aa80b90b4a16b402f815d10b625dc4668853003a04fc50f8c8b002104fe239813f13a90076233846b083200748d98544827f193421f844d00ce138c0d183ab0f25011e09d8a5f1f8609ec29287e31ad614c4050843f012a011c0b88a03027e28040d489d105421f3c1de82f105b60bac0d181c917160c9c1c185f1131106a661a80a5070601ca09fc27b08e6019c4e881a3213e30d40529175180e0e4c1e68d1a808f281452392b11dd21104239897717e2277c164813f008d060e007800500423f0c1fa8b3b04f61f7c52f80690bb2157434185870bb617842ee818913f6288409d850d0c2e058c0c18a1f0022322c4bb81a58de631220c1c00f1f861ffc3268ea3157a1da430f8e2b035a2a2454b833b068e1b8414d8dca82fb04cc4f489170052273c05c80a5108a059a0b8c27b014214c46b58e39011102860b185ad174d022613d8ee90aaa060c22085990266098a023cc3504290086290800f008e4e3c51e83150f0627dc49589cd015e116402a8a270112025c3ef8a4b1c4615ec38380a108e62914588813b0232266c2be81fd19e23bc46d287f102f600844da411982ca)) (q (ReplayFast.packedGroup 6 0x28642b58a3d1d4e45c44958a27027622344668fdb0c9a1e0c08c89b5015a278c39a80d1030a44743178b030c5a149c22580450b810346513892b02760852026c08b0012010450c8a4b13ee009c07d804d144e28f4522867f0ad63a9c151917112561f8c25080d1133607244da81bd24d62234423845510c5034652284a10ad628f475391711256410409e80ea809b00240208a190ad628f4525808b01f63a9c15189f722e224ac0138a27195601344f1887f014a1cd482081c901a23a0c4da8da1129205f4165922e81f7002450c856b147a27dc01382f306060c64180899b13c602b40ac8a450cfe289c159854b0832158c21f86b70046534a045c009008228642b58a3d149627dc49580270f06022c522867f18a205c40028d1f18ba1de44bb811910a2069c513867f0ad631740cd88830ef2314442d85e7029e03ec3a48e6b24e615240d990b1108105c64fb8027001205c418183190392266a0b8ca19147a15ac5878a450cfe3144495878302e2266c0e489b5037a49ac513814f8bce12844268a7b031e239457f814e82e30a8c50c8a3d148a19fc628856b12561f8c0b281cb02e2211c4bb8a2703e22adc7b541c9853e0dec19692ed22060af404382e5257505c637792488117010451e8a4b001228644fb892b004e1e0c0b880ad1d060c0c4da808b023201344e641198ad63a9c62e8d67031600c442d807f0c5e0a9c4728853039101363e88a190ad628f408c8b0f07760ee450487630d56188402641c98a4e103a0d3c56b0d2e107c67283c30c0e50c20b8c04113ee278c1808009143215ac51e8ea71256289c39a85e301a2325c62e813b111a25dc43182c907ee45d41ed81b10c123252068c04113ee278c1808009143215ac51e8ea7149624ac013878305460a7c1bd8b0f01a23a0c4da8171034e16e40b19075029e0e4c58441a78116073c0bec301059e0b3461380a5034e079a0b8c0b90ac20cdc47a40d194121aac0e881711336008c19680d1039105c60b2809f1b1903ae0b28d311ed501063ee80408147169c2b580f506ed010698392e927da010400480270f0638743ed8a3f0e9a19fc492856b22e21f8c51093c309423a9c07589c702762fc4a8a80a305c503ae00480270f064fb402080eb1c3a15ac3ed8a3f0e9a4f0c5108ea7012a19fc8b882a102e2202432a8391034608ac19082e682e30a8c51f80270fc6200c0b882f3062e41e4881932705ca05620b8c4a1124a252ca8a884708a903ae70e87db0ad645c44928a37238e4f144ee8a3f1d4e20244a5839d0e964cec42f81708083351c97493ed02fa03ac2b593ed22e2009c3c180090fc62f2c3ed8a212786152c04a8ea7087e01044e3804b0276280c5f886ab1ffe26bc0e18d631b7901062b593ed0fb63a9c00493c3012a0a848b880270fc6461c08c837b135e0e441dc83bb0d320c5c0208049181e18b4501817b1d820b6415e40eb8c9a009c3c180ea8393440c1bd829f177e0b9433b82be81d715ac3ed8a21238e4f144ee854b01d6202208cc2a106f604620b8c18f116205c20cdcc510335057e172815e838f1c343fa8b1b025a186c36c86d7046e2bcc01f4027862a009c41a87dd157e0cfc1728fe71711071638686d90dae240c2038f74824f0b4c09341bb9656244a0d6cdc302350696675833f05ca3bec5c440eb89c603aa08dd171111a16d47ca4027804e0c5441a87dd00b9009e6a38315004e34ac52b8b2700aa06b43ed8a21146e28fc2f291710405009e18a87dd106a009c02ecfcd07460cfc5a44027906a009c19f82e51fce1fdc01f8fe7004e16940d68055062a1b8411c805d038a0a841a7811b07223c7c95b88088237046c6a3405d807e090c7f3829f0f65009e0d68835062a009c5c387fb06b24ba402a80051a8e0c5468f8b310c9a046c079805d1bb651ec0d281bb0fb6291c288821710f201e405441bb8bca2cc40fa872d073a02940c5818505a9009e0d683150dc236dc0138d4725d2046e18a80051a3e01540e2811b03a206ec22c80fd121e0c2c70441bb87ea358431981ba838b0c5402a8c0d006e351c26e902b1a563a9ca3d8ccd0d221f6c20a89dd12622eaa0ddc05507ea1e7c6958ea728f61a4c2f28598804f0dec01341ad82fa0c520d4c13b17e104f609e897b04ae09420d2c07f1c6211fc157419b8ef222320c1c5b320d905f60048e1c82e30f6c91883d68283135c26c8fda827f187c3e886af03862a1470d4137934a4a1434a411b8fb628dc37589c681e703cc5114119a35246341159405265d03e65d88c6a81ef17d46a940eb89d22ec4067c2fd0ea10316080901e81130a1c1cb4075833221c2007c3f50c5a323c14040098012003c03a808901d610e409480c50e1a3b6430d8bed03be268436c87311016343c3b88813039203dc06789ce81ef04a448689ee81d7022407589ef00ea279413d8c6313d103ae007807500d2001400480c50ed202ba062c08913e209e403a4089801e01d4034800500121dec044843902520314386861b04d202bc7ba8bed03be202c687881302f6072406780eb0f920bdc0fc857d06b2342a075cfc302521c3430d8bed08722b447ba817b00d2077c3bd80af1016343c40982690392033c39886c304f618943f18085174a16946d28483044a2cec155835d00e23eb42be80f70282075480e8c9d0a161c0a067c2a124ee) (ReplayFast.packedGroup 6 0x285430f87690f9a09ec2ed8d6b087e019c33781a3026e067c357839313f2110406540a5804e0024052804504f5029600a802700d209ec00480051baa2d0c3ef808b13e2277451b8a2106860d2a045c7df0b4e24944f88a37144233942958d9b1566176c0408421125a3f6c153835b178a216c0a09090811306341ad81f4810f177416b4061942226945e7890c808b1f7c17a4015802a00a60048a52802b009c01480450f9e0a74030870d0c362e9406c8087214a0dec00a81be810f065c02b408393de287c124807480c300a4022829d004e1f3c004837b077a005403083990966155c7148d7280ef15744f4854d0c2204cc03ac5a70a56176c6b58531178a02ec2308378808b009c01480450e1a186c1bd829f04d207e468785c8808b01140208029004e09ec1bd829f1a9a298c8a7807118be05ec0cb80c90fbe291c4ee89af0d0a06bc0ed827d13e101ce8df8688808b0104014802704f60114038914e808b3a8c62f8557235206dc69940418012284c13c8026805301d4013804101c60a8c13d8009005228e450789d90b4e14a44f6914f0312287422c85db213e0284031838c805301cc02280270082038c13d89f3229e01c4043879718be33944f289cf005215744f480890172184449889ef021a039c2ea404580e6009c02080e304f6021c672829f06f60a8c5c88b430a5609240388c5f057e05ec0458a57008a277c4aa89d513b61e5c8b88f591d0a1562022ca570a562d0c5c88ce5014a02b40228a230f2e1bd403b8c990ca501162ed909f1ad62f140508b191eb208bc041927310ea1e1402240ad99ca290450f87970dea176c0d68d6a814b295c316408b804e0dec14f81f91a1e038c13d87cd0c3e02244fd8def21ad02261bd8027053e07e43e6861f04ba064c0ce408780e6009c2d3827a80e70dec0138041053e07e400489e713a6021c0718c3d13a60c0450a891b04f6282c2ed893119ae35ac29880b3087e02940448a11013601ca044c7cd1d46097405f4087808216945c386e106f6517c004802701c630f413d8a0b0bb6328c4c5808718be05ec1604041808201d614e802700120dec1de801504550106013804110520136817837b053e34445bc933502420932020c02704f605fc013827b001234bc3ef837b053e27c450989dd238e09245c8914f0b4e01c43cb8c5f02f609345488e850dc22e1c09084d3007a06749768995129a072ca5f9514804f01d4004804d015a022c03a802700821c1c00487e3011228642d385290832034430d86431eea1acc4818af7038a250c3ce85d702a9034650c89cd0b4e14a48a7818313ee24ac3618783147a15ec5c88859035218b2067c8b9144d02b6004808900ea28648a780710b4e022c14e837b057e0c84104408b819e0104056861b00ea009c004808913ee28644f192e1139a169c29484191eea3e740bd86b303ea07141ac808a819f009c02080ad173e29a403a87070d861e0c004808913ee28644f192e1136a169c294824908323dd46228f9d02f6291433d86b1035e28240ee81db08be1194138865b0152183a056c075004e010400487e3015a00dc36187830fba24ac4fb8a19147a4b844e6914f0b4e15ec040807903f614a4496835b08422fc431640ad80ea009c020870700120dec5c3829f0b4a02b404489f714324b8467a852b133601c462f92ed280a0d5449a812102ee0d7a056c09700e902263ee80758082009c044807481171e7458d4075804e0104383808b0082009c3838295050e02b403a8b5f0c464b9203acfe706a6087c03a87fc815b1c1c14a8126815313941a440898e0e0a54044808b85ca0a1c16140898bde0a847f3835106aa0a1c1dd821f009200fc16e833f018d01d619f803e80c716d4336404d8fba4b82020c041009a1f74525404d8fbe010600480410b2e4b82020c075009a002450989f11496249401380410e2e288404485e5147e022c00289c71fb6111c2228a030e9a02a40318a7b135e229c1ec821924b62b92045cb870b4a0b9467a83bf132901d602680270f06292c0048a13278a27748e38a210bca03dc4048fdb1e862ec449f80ce809b1f6c026808b015a291451389f71256009c020871700ea00144e68c5d0942034447b8a0900c626d4346926b015229ec1ec8aff0cda25da054d4771fae1152031c6b10e2e02a41439215069a018c59a851309e61edc00b829104bd03462508c5d125617642f380a9136a1a349358a7b10ce214c1ec8aff12ee2b946cd8ccf08360a5a03ac0270e2e2e1c2d2833f05ca41f403a803e815b0224020408b809a010401387db13ee022c52289e306021c5c51387d3015a23dc50486b1050e37ec67c40ad948a278c2ec80a9136a06bc346883d099502a638b82870371022e4fb89e3004e010438b8f93188a05ec20c808b139a052c0fa408b981614a2026c00926710116471850e8083010452587df0012010451e8a4b13ee009c045804d000a27340228a45143224ac2b591710cfe066c43c8c510ef21e0c5138cab11ee128450483a50c2a05740b2818f023209044cd8749136a278c054802324e61adc19390f3188d01163268041009a27340028009143227dc2b5808b22e228f44958027144e3a9c7ed813b111a23340228e830d2e02b44f1873501a2061488e844b054e05041ac860f0b4a149c62b863081a304ec0028214808b))) (q (q (ReplayFast.packedGroup 6 0x443ee804700af000c1ba829f034a007419f82e5007e087c58089ab07ce056a023c0112522005474585fb121e000c1e487e300be011c03380571321019e82089a718ca26fa02fc9d913a626dc4c2895b133d015e4c183871301012e5fe8285199d011e487800307921f8c50789bd250a2be2021c003053e2a1c5809433092d0056001804306520054014802e808700a400a9291000602d49f68d2b008306ec01b800307921f8c3ed89dd132a271c1ce8bfd19ba2ddc1168285190500be0018385053e2e641c08bd880531f74013c027003b0a1c00e402780060cfc1728a8b007e087c146401d80060dd4088401580aa00443ed80c113ba20149c440118fba000c1ba80ee8017306463b4005800a283a004c00307921f8c03c8c47055208b41b54005942626f405a9296800700a40058003004e3534442812d0b4a0d6438b80e3002a01a4002827b00120d7c2558dd518ba2acc3ef82a7018605a44d7400b802a009c001827b0012002c4f381c10a52106400889cf0fbe01044f84011801200540138069000a09ec00589e7038227cc3cb8ab3003a27bc018801080432a8c0174011922e27a43428c1b0f7601ba005c015004e000c13d80110b4e14a420c800b00420106386861b1eea190c15083bd00850086013800b058e0054034827b0022453c03c82491dfa000c3128d2f00421a143ef804b14410086013827b003a0322005c015004e01a4002827b0022169c2948419229e01e41248efd18ba2cec00e80030c4a1ffc01086c30e1a186c7ba8ad102f60a9c1ad800b0082011c02589d4808f169c3cb835b229e01e4124834315c22b945e28617198a0f3456d40418b4e1e5c294914f00f23bf44ed80a301f200bc7e389768017009c00a8069000a000c13d80110b4e14a420c801d167600847ba817b054e0d6c386861b15a21b0c8a7807904921ffc4ef8a41068601046628a7d0a02002a020c0a900c6184430784db031d00862d38529229e01e41248efd18ba34bc3cb80c90d0a1f7c4ee834314f6218c010811b15c254542ed86171f8e12e456d83cf0f29004600a802700d200140088041008e0a9c0bd80030c361c3401387cf0542015c3e540478006009c13d83591ef20a845b681f902420412008c0030012009c13d801500d200740028b3b13a628443ef8a130e1a299450a8047054e05ec7ba8f3522aa2d2c00893550d6a27e2023c0030012009c13d801500d200740028b3b14220d0c3ef8a13142a0d641ad8f790b4a3a7c023404381aa2f5a00ec003004e1864156801c806317843408610805f21ec53d80ab20150076013827b003a000c2d38529083200bc3ef8030805f000c30c8015004e1c343b4802e806319343128a470146288200ec009004e00740018619002a009c38687690b5e101c017c26d0389000e0048a53002a0014013806904f600243f1802f00622d0c0c18003038227b44f78ea7156614a433f8c89125a08c2001c02704f600540178031000601a4021805f01c605fa02fc27b1dfa169c5598249146a0b1c51c8a57143a012e2d387970a52176c2988e3900c60b846f58006808700c400a802f0006009c034827b0fc6012c021802680972e440c18b43058e295c2d38249156614a449687df027618b45f887970ab2020a018c003004e00c4021c0e3021100c60048027002a01a40028003005e279c50a8a0f04f6246c508867f199a01b45058a0f142219fc48d87cf04f6176c298809b012a19540d18d86805f000c163802704f61934017803113da092403a8a1c806300bc00480270006193400a800500d209ec3f1803101c6022a018c64d058e01a413d80430062070403b40318ed21b0c034827b03062e445a187ff00623334446884b1106235c2d3914f04921e5c03582ff0bb2436a021c27b008627c40e089f306e2091c07e8d14808709ec32682c70062169c8a782490a52216403a8c91144100c632682c704f6092403a8a22805f00240018a0f0012005400289e7004e00bc50a88290ebe30e2017c27b003a00bc033843f1ad6282a017c1a3038604da00ecdd504f5000e00a802700121f8c0528a5301c61b0c002806904f606ec0258a570006060c00e89ed13b228e451a85a704921e5c1a18ab314f60084a898ae5008e23f40da85db05de1962010c35b054e0604551401d8006060c52b8b91003a07048a7852919122164118401d9722060c52b813b0b4e453c1248031156614a4009885911e218b438087970ab211c44ed83930362067a001ca5713ce274c5078a11142a022403680030686058c2d680a1215e0d7430b83dd0f2e0e543c4886717ee194a001c3430112000c3cb80470bc2021c4318ae100be185c3ca81ef079e0f4c5cd82a88007022403683431f9e161c446802f119a000c010807d008630fc00e878901c101f64bb8ae119161e4c30a83cf07a601f2010c0211ad5012e00280e3037601a413d80ad0306169c5598529009627b44f9892d0d222be2025c27b00d21da432680e3009628e450e80a38b4e1e5c29485db1ad6357403182b0809709242d385291566453c0c1861f0c9a06ec3618b91009624b409d888d12ee00c400588e111e223345c885a701461e5c548844b01762a92051c5a70d06288c05181410c1d02ee36186e10e021b643cb821110c606c40bc40ad800a038c0dd89e713a6283c61e8a0b01c6) (ReplayFast.packedGroup 6 0xdc0138a4b25d61b8c004803b25c200b201dca3d14961064103803b0aa614f43ef82ec8077106484386e31256000c1e487df05da14f4909857d1412143420e8011022e043a004c005139a28f40138a4b149e1a443718a91006e4bac495899b0af200ec50c8c5d18a21de4425892d116e002201dc005139a009c525803725d6106410387df05da313c0478544804f001451e803b004e00144e6806d136a00dc5278691031624ac00183c90fc62be2036c005149e1a444e680371256000c1e487e300da28649708183229e169c03c8529125a2be2036c003065e02e4361800513c600dc52783c91d7a015451380970a62025403280cd0afa008c078815707e618442d2945e80cb289c498809712562824032850d18c63e442aa8ee901f24e1c65d406b805a01fc314905a8077009c002899b0073278c00cd09f144d0046286869101ba1e545d89243180900160028011003200e401d804f80060caca68872102d500ee001832b070a0a7c80794d1049a013c01d810480af10b4313401980321f74002801700321f74002801d00060dd41d388c10542447c08080290eee2d24950825f05ca0c6c183819527aa0ba200cc0391a56015c01c87dd0032169412f8a53044a1f6c01b81bb13ba271c509934f0c1e18441ce86810e362b8200cc00306ea015c00c8039006e1f74008800507921f8c9508b490fb605b40808925138e26bc50982f5025e01c415482ab030e0a1429540198fba004400180050032049412f80230d6a0cbc01c803706ea01749508b4902da040440d812f00e21f6c4e382ab02f6083c1f48b4c80cf0cbc30c86a9050e0d140748e37080e54840b6857f24ea03b200cc03700ae15a40dd800300220cbc01c87dd000a017405a80670b4a097c3f6839b032a0a3c0d08bb5040a00643ed89c7156608f453c89dd14063b6c51f8d030f2611ac66285eb07ee11f2033c00300ae02d41ba80370ad206ec0e880390fba004400283c90fc64a843708b490fb6041c0b68101138e280c76d812f0d3a03743ca807105521d0c1148c05050a106c297406180060d6459682a7086e044a00ec70d003a000a02bc011000a1f7412d82ed1ede1f74002804385da096c950803f844e2d22019c2ed000600547bc8b2d08760a6457b4017808e010a008c011000a000c019803f10024bdc3ae831d286606643ee828704be330c00b834509e6099c71483af240100fe00880050fba00fc023c00311820a84014810102062d24950825f06660c1c10d8049089e0e8201fc7dd007e004400280438006230415080290202240c5a492a1194a192c183863726ae1afa01fc03f0022000c1918375074e230415080291b9e126c35e8222807f019c008402f8e1a0d9a008c011005e3b4a01ec07f17fa0be41ac803c802300bc0088d2a805f0014019803f00861f740018385165200bc14f83e706a250cc08092df1692097c9504043807e00cc02b403f80664a4401c93ed007d010603089d2807f1f6c0208a128073000c002870d0fba007600e825f05ca186c14482dd007100f67bc817b0b4a08747ba4033800a1ec400280110066027468f40338b061f7412d82ed0466150200ac61b0e1a000c5f680e502c1003e0018375018a0d12005c311070d0016002806b1a55001600a92e90006002c1c28005007a381400a875d02f60a7400780330085003e648800f142500f6002800b053a000c3ae8043002a00fc9744015801600f400a8004807b0014001875d070a25147028a8b28be011ca02819d0c4600f436e835f05a5011e0018385000a2514a2f809302b1010ea02802980060e9c842401580060e9c1458042801701ac974869100d6002c68f8311008d002e0018005223e01ac348800b000a000c3ee8b27002a1f6c51f93c31c6602540d1920880170014014800b1322270c507807f229e4ba402fc003074e23041508b01210a08841e8805e80171a44035803f0016011a01fc06b0d220014001911f14f21f74001832306ea0e9c4608dcf02020fe435e803f04de0b9462b878e80d70014033c003074e23041508b01210a08841e887dd00bf040c080828700922a2c01f86230dae13ec0af402980520044974401391823dfc00940298d22001400188c11efe373c009805f0052002a02fc005000623047bf80131b9e1a440148691008d00a600183a706ea0c8c88f86bd07f229e46d2826f1c024a82009c2a100060e9c58085211b4a11cc2a2842b02c1001600280291a55001601492e900520014001801300be00d480793b102f632445018c8f1425017e3488037008f2c9400183c90fc61f6c68f92c915f1004e01480050006004c01a900f276205ec00780b4802700a4002803700061a4459287dd002a02d41e487e31a3e2be40c2818d0026169414291570e3218aa00ac003065e0dd405c82ed04b603043ed810b140615f431d4005808e39c402380050fb6284c4ca94591441001600a8005053e011c00180c107222a1c71694052106023402f85d90bbe3ebc176871d01d1017e3ed89950af24e22002c047002a3a2c00183c90fc600144938a39148e26c44e492a503161bb2002c015008e000c02f800525d2347c3ed89af12b6265202fc015008e000c1ba8d1f25d21f7417687fd0fb61b8437540478022011c02bc7dd00ad011e02380150022179464b92b71416269c4ad898c808f)) (q (ReplayFast.packedGroup 6 0xb7c02a85d9000e0cbc00486af0afa0162004c00100d2000c1b086e1105609ec1fa80090fbe3b42004c0370376000c1e4850d1a06037477487950b4a16b412787f9180a0d646f940078002000c5c082df0bb2007a002c8dd131100060018005149e00241c2800b0c4a003c50c92e1002626d434f801525ee1d740388199229e0a1c12f8f790ffa330c51381e514960f145a48a451c8212641398fd1020e00040034015800a293c00989b50016278c00a8017148a4b6400e8a4a802f00540058009009e002c30c8015000a004c4da89e3060a003c9708a4f14320024495899b004a289c39a85812082027c0e585d90bc6323421f801714121a9c1879501091a097c0288053153213bc09a8ff0802f1a7c286801b02ea084c20c879525c6078200ac005002626d44f18305001e4b84527869f1432002c31280090006169c8a785290832005452281af25b2292ca4b861b1eea190c0bd86bf03ba00d44cd80bd05a1005650c92e10c4a19340518a268027002c0018df50011003e00587b10011002e0018009070a00145278a3d00164bdc038800f14324b8401686e1190e1ff2007c0030eba05ec97b83851c0a02346488a4b0c462a2ca2f8da5239208d411d894301b5002e00280030012004c01a899b001e4b8450c8a3d13c6002c4da8305149e24ac5139041013e2b3475381cb191a402c04c8b588027001400792e11432002c4da8a4f0012000c2b18a092aa214340ba899b182225c2007c005000600241c28013000a000c004800f13360cac17d400f800a00e2005c005000600241c2800b002a4b8400b800f0ff9005e50c80030b4a0cfc172811f00e214bc04880350ac50056001838500270bb43fe8f65001f1b84016400b8012000c1948005001628648a780710bfd002e00289e300160024001832905f5002e00c899a80130024005800f002e003c0058005054200a448189cd00060dd4004801314324b842d38efd0a52266c20c861d03da19240b68b488027003c0058005054200a44818009005e0952007c00b001200144e68a4f0006003c5228685002600549708047143229140e88a4f1256000c1e48a09003a143452583c50f262a7c125803a802b00cc00a9316802700144e680090026282435a80151432169c667899b0046033a00ac015071d004e0028a4f00060024005800f014e2912007c7b503c61cc450480dd0dc20ea2005c009000a2734527892b13c600dc0058a4b004e004c00789b525b229140108a1925c200f4353803f00e2015c02e800306ea2d243f6816d020204ba01fc00307921f8c15582a902f6061c142821d17d500f600280090016009c009800f149e292c4da89e3006e273496c8a4500424b8450c800306ea1a7c05c892b07922824286892114ba00f43fe85a51a06185c340803f0832106c3258cbb02f63bba01fc4670a5e138404085d4807b1a7c2868a5d1242017400183750dc22d243f680dd0f2a05b40808737025e01c41558f7703a62b94166813905a100860948042801f004c01380050016292c4f18009139a293c495800307920744197802114324b840078a45078a1a14a368a9f034600ec50481250d6a008c12f820b041a05ec13791391f161e3a01dc50d0d0e3e349c38c5d1809003e00180270026002430c86a90076049406b80b704be1ff414380ff018e13cc007403b80121aa430c8005139a00849708a190026009c0058a4b13c6293c5048a270e6a51ec01d839b0c8a097c0bd887d0ff900ee34e80b900060f24370872301ba105412f873900ce17542ec8554804f00140058a4b13c600244e68a4f1256000c1e487e31336004c01389b5066a1a7c96c8a4502e62824286817514ba106401d804b143100ee001837505da096c0b787fd0a8a2d247bf812304b20d4a013c005139a266c2bc800b13c600243128a4f125607440108a1917fa01fc17c817b045a009c52283c50d0a33141398191112e317442f40279336273450c807f0d522fac20c81e48043004c002800b1496002452782ed071e28242868021148a1c644ac402180120e3c12d82ed000600fc0724013800a0954005c009000a000c386861b0026007495085a500162864970852908323dd457b89030986250c1af93fd2299002e0028a4f006e273400989b50012007434f800b01721b0c4f18003079202bc02a80650e6204a44868a448027002c05c80090c361c3400289cd13c600dc00183c9002a2864970801d149e24ac0c1914f0b4e14a403c8797006210641368643148a2b4435a8a090a1a357430b80211bd61752005c0090c361c3401b800513c62734001899b0af200f450c8015066a14841ba80851b4a087c4a193fd03560d9c6e7823b07f100260028a4f147a009c970803b000a293c51e8691139a24ac00183c90fc6002400589b4801300145278a3d004e286497080030012004c4e6805f064a02e449583c901ea060c2d38a09027e289c04b8a4512f233ea013c005149e28f40138a4b0dc6015401640278012017c00280030026289c0048d6b0a6210fc04a8027054244cc01492090fa202c2013c003004e0584066857d023a517c53b85a502ae2e9a009c005139a266c0098a19062615e45278a3d125601aa009c005133615e45278a3d002600ee52586e30059004e00480130005009e8e8839f076a0ec48cc4009800a293c51e89cd13c6) (q (ReplayFast.packedGroup 5 0xc000800502a622cc13d800706be04845a040078012000c00080050286000c003831d160e22cc6d2823f070a20ac8c082df0f9a3c5c31084be8013000c0008005116620ac5838329075a0522003c003160e22cc0958144800b000c000882b04f6001c0028009001a002c4d88a4113be1f7c4868a470e62071a006c00310560ecc3e781cd104209fc798400b800201a40018007000a0024188805501a601ec2d2862504f60f24006804103063bf4360800b0bb601cc510400d800201a40048311000a001c001882b16362f8c03086be801715ac2948d0300c60032004c0010006001c069827b001600244ef8a23142a1a0c82089971a5e000c4158be3038e343c26781f7066100260008007000601ec00580d300aa00dc2d2862500d209ec004800f0bb63e8a007c60f0a16340c1e480b51dfa060c29486c1001b18440188167111623142124009806e000c034882b163637f426740058002000c003807b0b4a034c034882b04f6460416f8005058e0ecc00581cd0262051c15b83250b02009402a864d001201d467740098bb2282c059854b0d4e10fc59c40058002001c004827b1a5e000c000800723020b7c30c800d001e0edc002400f8f9a12fa002c00104f601a4001800701a601ec2d282df0bb2002402a860f0a1618440dd882b23021f3400680050172193431283c910421cc459a81311baa060c0518cbb134e28844a38498800b176402a8619066a340c00286110d4e055c13582b6801b000c00082df0bb2001c06980550c321f348c0807b0b4a20ac354826b2aae01240a3800d02923da41ff81f303d6191c57a8419087e14a421e400d800620ac5e14009800620ac3b481c6800f0004001882b000e00340048264801b000c00080071a821f3c41583b3104213ec8c08049029a0912003c0070002000c0a1800c800f00040348007000609ec1e4864d05be01542ec800f00221b84a7980f306c237a45e6805b18ba34bc2d3853101461bd44a8401182fe1f7c375400f8f9a000c16f918110561da430f8ced097d001e00080070017000c6a087cf10560ecc410800b16a6000c4158323076635043e7882109f6343c7588267028e052417591c107fa0d0436e84c31659002e00183231a82070c3b54007800209ec0038d2f001300240004007800e002c006c00104f600240228001006e295c593800900d209ec6ea85a7229e14a40bf800307921f8c42c8af88017001c0e88001000601a413d83c905be1764004800b0d5e1b0402a87df142628849c480231171002e01b805503760454006850d1dd23e445e28a0f13a6016c008400984fe000a003c0010006050c000800303a2) (ReplayFast.packedGroup 3 0xac002800100060f94417804c800b0014006800500062d140028007000a000c1528003001200dc00583c90fc61f7451e8a27125627344da8e831432062c2d38d9b084208c4316400d800620bc38b8ddd000500260018001105e00341ba83a711820a840148009064a373c94183ff0526088a006c00312c20002005c00f0006000400582a5144d002e0008003054a002c000800f001a0954001882f168a0f9407180df0e0e28644e68a450b4e025c9a888f702a22822005c00b0001003e3ee800d800e0002005c00306460dd41d38bd08013000c1ba82b4800f000c41781d90e3e2de412f8be48003))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h48 h58 h59 h60 h61 h64 h81 h93 h97 h107 h112 h122 h125 h188
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u33 := (R u97 Z1640 97)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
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
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u61 Z3225 61),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z996,Z4107,Z996,Z996⟩,Z1638,(R (R Z2431 u107 107) u112 112)⟩,⟨⟨Z440,Z3430,Z440,Z440⟩,Z1186,Z1842,Z2650⟩,⟨⟨(R u93 Z616 93),Z3866,(R u93 Z616 93),(R u93 Z616 93)⟩,(R u60 Z1382 60),(R u48 Z2013 48),Z2777⟩,⟨⟨Z850,Z4015,Z850,Z850⟩,Z1518,(R (R (R Z2272 u107 107) u112 112) u124 124),Z2858⟩⟩,⟨⟨⟨Z164,(R Z3259 u125 125),Z164,Z164⟩,⟨(R u93 Z1045 93),(R Z4127 u107 107),(R u93 Z1045 93),(R u93 Z1045 93)⟩,Z1710,(R u121 (R u97 Z2528 97) 121)⟩,⟨⟨Z486,Z3505,Z486,Z486⟩,(R u121 (R u93 Z1255 93) 121),(R u97 Z1889 97),Z2666⟩,⟨⟨(R u70 Z668 70),Z3925,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1404,(R u121 (R u97 Z2098 97) 121),Z2796⟩,⟨⟨(R (R Z896 u66 66) u81 81),Z4035,(R (R Z896 u66 66) u81 81),(R (R Z896 u66 66) u81 81)⟩,(R Z1555 u29 29),(R Z2327 u125 125),Z2892⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3321,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1100 70),Z4154,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1751,Z2586⟩,⟨⟨Z532,Z3613,Z532,Z532⟩,(R Z1319 u122 122),(R u70 Z1938 70),(R Z2699 u124 124)⟩,⟨⟨(R u71 Z714 71),Z3969,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u93 Z1459 93),(R Z2166 u122 122),Z2814⟩,⟨⟨Z931,Z4054,Z931,Z931⟩,(R u93 Z1576 93),Z2348,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3380,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1148 71),Z1804,Z2627⟩,⟨⟨Z566,Z3690,Z566,Z566⟩,Z1362,(R u7 Z1976 7),Z2753⟩,⟨⟨(R u48 Z752 48),(R Z3995 u107 107),(R u48 Z752 48),(R u48 Z752 48)⟩,Z1496,(R u48 Z2230 48),Z2838⟩,⟨⟨(R Z977 u148 148),Z4075,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1616,(R u48 Z2386 48),(R u61 (R Z3129 u29 29) 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1000,Z4112,Z1000,Z1000⟩,(R u97 (R u65 Z1675 65) 97),(R u48 Z2439 48)⟩,⟨⟨Z460,Z3469,Z460,Z460⟩,Z1194,Z1848,Z2654⟩,⟨⟨(R u6 Z635 6),Z3871,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1386,Z2023,Z2782⟩,⟨⟨Z858,Z4020,Z858,Z858⟩,Z1523,(R (R Z2298 u41 41) u173 173),Z2869⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3292,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u6 Z1071 6),Z4133,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u97 Z1720 97),Z2560⟩,⟨⟨Z495,Z3524,Z495,Z495⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R Z1902 u69 69),Z2677⟩,⟨⟨(R u70 Z676 70),Z3935,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1412,(R (R (R Z2138 u41 41) u58 58) u170 170),Z2802⟩,⟨⟨Z902,Z4039,Z902,Z902⟩,(R u93 Z1562 93),(R u48 Z2331 48),Z2899⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3326,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1110,Z4160,Z1110,Z1110⟩,(R Z1768 u33 33),(R Z2592 u122 122)⟩,⟨⟨(R Z552 u140 140),Z3639,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1328,(R u70 Z1946 70),(R (R Z2723 u49 49) u181 181)⟩,⟨⟨(R u71 Z723 71),Z3980,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u93 Z1466 93),Z2188,Z2819⟩,⟨⟨(R (R Z947 u67 67) u81 81),Z4059,(R (R Z947 u67 67) u81 81),(R (R Z947 u67 67) u81 81)⟩,Z1587,Z2362,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3386,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1155 71),(R Z1823 u164 164),Z2633⟩,⟨⟨Z574,Z3754,Z574,Z574⟩,Z1370,(R u71 Z1988 71),Z2757⟩,⟨⟨Z766,Z4001,Z766,Z766⟩,(R Z1502 u29 29),(R u48 Z2234 48),Z2843⟩,⟨⟨Z981,(R Z4092 u107 107),Z981,Z981⟩,Z1622,(R u48 Z2390 48),(R u61 Z3168 61)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3245,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1004,Z4117,Z1004,Z1004⟩,(R u97 (R u65 Z1682 65) 97),(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3488,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1202,Z1852,(R u60 Z2658 60)⟩,⟨⟨(R u6 Z648 6),Z3905,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u60 Z1390 60),Z2038,Z2786⟩,⟨⟨Z868,Z4025,Z868,Z868⟩,Z1534,Z2309,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3311 u112 112) u124 124),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1077 6),Z4138,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u97 Z1725 97),(R (R (R Z2566 u49 49) u58 58) u178 178)⟩,⟨⟨(R (R (R Z522 u67 67) u73 73) u107 107),Z3550,(R (R (R Z522 u67 67) u73 73) u107 107),(R (R (R Z522 u67 67) u73 73) u107 107)⟩,Z1300,(R u6 Z1918 6),Z2685⟩,⟨⟨Z686,Z3947,Z686,Z686⟩,(R Z1423 u124 124),Z2147,Z2806⟩,⟨⟨Z909,Z4044,Z909,Z909⟩,Z1566,Z2335,Z2904⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3352,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1122 7),Z4167,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u97 Z1775 97),Z2613⟩,⟨⟨Z556,Z3645,Z556,Z556⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R u70 Z1951 70),Z2736⟩,⟨⟨(R u71 Z730 71),Z3984,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R u93 Z1477 93) u125 125),(R (R Z2195 u59 59) u171 171),Z2829⟩,⟨⟨Z951,Z4065,Z951,Z951⟩,Z1598,Z2374,(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z421,Z3413,Z421,Z421⟩,Z1168,Z1827,Z2642⟩,⟨⟨Z578,Z3817,Z578,Z578⟩,Z1374,(R u71 Z1997 71),Z2764⟩,⟨⟨(R Z789 u112 112),Z4005,(R Z789 u112 112),(R Z789 u112 112)⟩,(R u93 Z1509 93),Z2238,Z2847⟩,⟨⟨Z987,Z4097,Z987,Z987⟩,Z1628,Z2395,Z3200⟩⟩⟩,⟨⟨⟨⟨Z141,Z3255,Z141,Z141⟩,⟨(R (R Z1028 u5 5) u29 29),Z4122,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,Z1693,(R u121 Z2516 121)⟩,⟨⟨Z478,Z3496,Z478,Z478⟩,Z1212,Z1880,(R u60 Z2662 60)⟩,⟨⟨(R Z656 u142 142),Z3915,(R Z656 u142 142),(R Z656 u142 142)⟩,(R u60 Z1394 60),(R Z2061 u112 112),Z2791⟩,⟨⟨Z889,Z4030,Z889,Z889⟩,Z1543,Z2320,Z2888⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3317,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1093 70),Z4149,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1733,Z2577⟩,⟨⟨Z527,Z3603,Z527,Z527⟩,Z1309,(R u6 Z1924 6),(R Z2694 u124 124)⟩,⟨⟨(R u7 Z703 7),(R Z3959 u107 107),(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1427 u124 124),Z2156,Z2810⟩,⟨⟨Z919,Z4050,Z919,Z919⟩,(R u93 Z1571 93),(R u48 Z2342 48),Z2909⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3373,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1139 71),Z1799,(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨Z561,Z3663,Z561,Z561⟩,Z1353,(R u7 Z1967 7),(R Z2748 u125 125)⟩,⟨⟨(R u48 Z743 48),Z3991,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1481,(R u60 Z2226 60),Z2834⟩,⟨⟨Z963,Z4070,Z963,Z963⟩,(R (R Z1611 u64 64) u160 160),Z2382,(R u61 (R u57 Z3111 57) 61)⟩⟩,⟨⟨⟨Z431,Z3422,Z431,Z431⟩,Z1176,Z1835,Z2646⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3824,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,Z1378,(R u71 Z2003 71),Z2768⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z4011,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,(R u93 Z1513 93),(R u60 (R u48 Z2242 48) 60),Z2854⟩,⟨⟨Z991,Z4102,Z991,Z991⟩,Z1634,Z2422,(R (R Z3207 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u61 Z3226 61),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z997,Z4108,Z997,Z997⟩,Z1639,(R Z2432 u112 112)⟩,⟨⟨Z442,Z3441,Z442,Z442⟩,Z1190,Z1843,Z2651⟩,⟨⟨(R u93 Z622 93),Z3867,(R u93 Z622 93),(R u93 Z622 93)⟩,Z1383,(R u48 Z2016 48),Z2778⟩,⟨⟨Z852,Z4016,Z852,Z852⟩,Z1519,(R (R (R Z2274 u107 107) u112 112) u124 124),Z2859⟩⟩,⟨⟨⟨Z187,(R Z3260 u125 125),Z187,Z187⟩,⟨(R (R Z1053 u69 69) u81 81),(R Z4128 u107 107),(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,(R Z1715 u33 33),(R u121 (R u97 Z2531 97) 121)⟩,⟨⟨Z487,Z3506,Z487,Z487⟩,Z1269,(R u97 Z1890 97),(R u60 Z2667 60)⟩,⟨⟨(R u70 Z670 70),Z3927,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1406,(R u121 (R u97 Z2107 97) 121),Z2797⟩,⟨⟨Z898,Z4036,Z898,Z898⟩,(R Z1558 u29 29),(R Z2328 u125 125),Z2893⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3322,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1102 70),Z4156,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1752,(R Z2588 u122 122)⟩,⟨⟨Z538,Z3632,Z538,Z538⟩,(R Z1320 u122 122),(R u70 Z1940 70),Z2700⟩,⟨⟨(R u71 Z717 71),Z3971,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u93 Z1460 93),(R Z2167 u122 122),Z2815⟩,⟨⟨Z933,Z4056,Z933,Z933⟩,Z1578,Z2354,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3382,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1150 71),Z1806,Z2628⟩,⟨⟨Z567,Z3692,Z567,Z567⟩,Z1365,(R u7 Z1977 7),Z2754⟩,⟨⟨(R u48 Z755 48),(R Z3996 u107 107),(R u48 Z755 48),(R u48 Z755 48)⟩,Z1497,(R u60 Z2231 60),Z2839⟩,⟨⟨Z978,Z4076,Z978,Z978⟩,Z1617,(R u48 Z2387 48),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3242,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1001,(R Z4113 u107 107),Z1001,Z1001⟩,(R u97 (R u65 Z1676 65) 97),(R u48 Z2444 48)⟩,⟨⟨Z463,Z3470,Z463,Z463⟩,Z1196,Z1849,(R u60 Z2655 60)⟩,⟨⟨(R u6 Z638 6),Z3872,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1387,(R u48 Z2025 48),Z2783⟩,⟨⟨Z860,Z4021,Z860,Z860⟩,Z1525,Z2303,Z2875⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3294,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1073 6),Z4134,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u97 Z1721 97),(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨Z496,Z3545,Z496,Z496⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),Z1905,Z2679⟩,⟨⟨(R u70 Z677 70),Z3937,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1413,(R (R (R Z2140 u41 41) u58 58) u170 170),Z2803⟩,⟨⟨Z903,Z4041,Z903,Z903⟩,(R u93 Z1563 93),(R u48 Z2332 48),Z2901⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3327,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1116 7),Z4161,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1769 u33 33),(R Z2593 u122 122)⟩,⟨⟨(R Z553 u140 140),Z3641,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1339,(R u70 Z1947 70),Z2729⟩,⟨⟨(R u71 Z726 71),Z3981,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u93 Z1468 93),(R (R (R Z2191 u41 41) u59 59) u171 171),Z2823⟩,⟨⟨(R (R Z948 u67 67) u81 81),Z4061,(R (R Z948 u67 67) u81 81),(R (R Z948 u67 67) u81 81)⟩,Z1589,Z2363,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3388,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1156 71),(R Z1824 u164 164),Z2639⟩,⟨⟨Z575,Z3756,Z575,Z575⟩,Z1371,(R u71 Z1991 71),Z2758⟩,⟨⟨Z771,Z4002,Z771,Z771⟩,(R Z1505 u29 29),(R u60 (R u48 Z2235 48) 60),Z2844⟩,⟨⟨Z982,Z4093,Z982,Z982⟩,Z1623,(R u48 Z2392 48),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3246,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1005,Z4118,Z1005,Z1005⟩,(R u97 (R u65 Z1684 65) 97),(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3489,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,Z1204,(R (R Z1874 u5 5) u33 33),Z2659⟩,⟨⟨(R u6 Z650 6),Z3907,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u60 Z1391 60),Z2043,Z2787⟩,⟨⟨Z882,Z4026,Z882,Z882⟩,Z1539,Z2311,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3313 u112 112) u124 124),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1086 70),Z4139,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u97 Z1727 97),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R (R (R Z524 u67 67) u73 73) u107 107),Z3551,(R (R (R Z524 u67 67) u73 73) u107 107),(R (R (R Z524 u67 67) u73 73) u107 107)⟩,Z1303,(R u6 Z1920 6),Z2686⟩,⟨⟨(R u7 Z691 7),Z3953,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1424 u124 124),Z2148,Z2807⟩,⟨⟨Z911,Z4046,Z911,Z911⟩,Z1567,Z2336,Z2906⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3353,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1127 7),Z1778,(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨Z557,Z3649,Z557,Z557⟩,(R (R Z1347 u59 59) u155 155),Z1952,Z2742⟩,⟨⟨(R u71 Z732 71),Z3986,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R u93 Z1478 93) u125 125),Z2223,Z2830⟩,⟨⟨Z952,Z4066,Z952,Z952⟩,Z1601,(R Z2377 u112 112),(R (R Z3050 u107 107) u124 124)⟩⟩,⟨⟨⟨Z424,Z3415,Z424,Z424⟩,Z1170,Z1832,Z2643⟩,⟨⟨Z579,Z3818,Z579,Z579⟩,Z1375,(R u71 Z1999 71),Z2765⟩,⟨⟨(R Z791 u112 112),Z4006,(R Z791 u112 112),(R Z791 u112 112)⟩,(R u93 Z1510 93),(R u60 Z2239 60),Z2849⟩,⟨⟨Z988,Z4098,Z988,Z988⟩,Z1629,Z2399,Z3204⟩⟩⟩,⟨⟨⟨⟨Z161,Z3256,Z161,Z161⟩,⟨(R u93 Z1032 93),(R Z4123 u107 107),(R u93 Z1032 93),(R u93 Z1032 93)⟩,Z1704,(R u121 Z2519 121)⟩,⟨⟨Z480,Z3498,Z480,Z480⟩,Z1213,(R u97 Z1883 97),Z2663⟩,⟨⟨(R u70 Z661 70),Z3917,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u60 Z1395 60),(R Z2062 u112 112),Z2792⟩,⟨⟨(R (R Z892 u66 66) u81 81),Z4031,(R (R Z892 u66 66) u81 81),(R (R Z892 u66 66) u81 81)⟩,Z1544,(R Z2323 u125 125),Z2889⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3318,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1095 70),Z4151,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1736,Z2579⟩,⟨⟨Z528,Z3608,Z528,Z528⟩,Z1312,(R u6 Z1925 6),(R Z2695 u124 124)⟩,⟨⟨(R u7 Z704 7),Z3961,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u93 Z1455 93),Z2161,Z2811⟩,⟨⟨Z921,Z4051,Z921,Z921⟩,(R u93 Z1572 93),(R u48 Z2343 48),Z2910⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3375,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1142 71),Z1800,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z563,Z3668,Z563,Z563⟩,Z1354,(R u7 Z1968 7),(R Z2750 u125 125)⟩,⟨⟨(R u48 Z746 48),Z3992,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1492,Z2227,Z2835⟩,⟨⟨(R Z973 u148 148),Z4071,(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R Z1612 u64 64) u160 160),(R u48 Z2383 48),(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨Z433,Z3424,Z433,Z433⟩,Z1178,Z1837,Z2647⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z3825,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,(R u60 Z1379 60),(R u71 Z2004 71),Z2770⟩,⟨⟨Z845,Z4012,Z845,Z845⟩,(R u93 Z1514 93),(R u60 Z2243 60),Z2855⟩,⟨⟨Z992,(R Z4103 u107 107),Z992,Z992⟩,Z1635,Z2424,(R Z3208 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u61 Z3227 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z998,Z4109,Z998,Z998⟩,(R u97 (R u65 Z1670 65) 97),(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z443,Z3443,Z443,Z443⟩,Z1191,Z1846,(R u60 Z2652 60)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3868,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R u60 Z1384 60),(R u48 Z2019 48),Z2780⟩,⟨⟨Z854,Z4017,Z854,Z854⟩,Z1520,Z2276,Z2862⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z3261 u125 125),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1057,(R Z4130 u107 107),Z1057,Z1057⟩,(R Z1716 u33 33),Z2541⟩,⟨⟨Z490,Z3517,Z490,Z490⟩,Z1286,Z1892,Z2674⟩,⟨⟨(R u70 Z673 70),Z3929,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1407,Z2117,Z2800⟩,⟨⟨Z899,Z4037,Z899,Z899⟩,(R Z1560 u29 29),Z2329,Z2896⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3323,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1103 70),Z4157,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1754,(R Z2589 u122 122)⟩,⟨⟨(R Z550 u140 140),Z3633,(R Z550 u140 140),(R Z550 u140 140)⟩,(R Z1321 u122 122),(R u70 Z1941 70),(R u61 Z2702 61)⟩,⟨⟨(R u71 Z720 71),Z3975,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u93 Z1462 93),(R Z2168 u122 122),Z2817⟩,⟨⟨Z942,Z4057,Z942,Z942⟩,Z1579,Z2360,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3384,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1152 71),Z1812,Z2629⟩,⟨⟨Z568,Z3696,Z568,Z568⟩,Z1368,(R u7 Z1978 7),Z2755⟩,⟨⟨(R u48 Z758 48),Z3997,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1499,Z2232,Z2840⟩,⟨⟨Z979,Z4090,Z979,Z979⟩,Z1618,(R u48 Z2388 48),(R u61 Z3166 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3243,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1002,Z4114,Z1002,Z1002⟩,(R u97 (R u65 Z1679 65) 97),(R u48 Z2450 48)⟩,⟨⟨Z466,Z3471,Z466,Z466⟩,Z1198,Z1850,(R u60 Z2656 60)⟩,⟨⟨(R u6 Z644 6),Z3900,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u60 Z1388 60),(R u48 Z2028 48),Z2784⟩,⟨⟨Z863,(R Z4022 u107 107),Z863,Z863⟩,Z1526,Z2304,(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3299,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1074 6),Z4135,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u97 Z1722 97),(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨Z500,Z3546,Z500,Z500⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),(R u6 Z1909 6),Z2680⟩,⟨⟨(R u70 Z679 70),Z3940,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1415,(R (R (R Z2141 u41 41) u58 58) u170 170),Z2804⟩,⟨⟨Z905,Z4042,Z905,Z905⟩,(R u93 Z1564 93),(R u48 Z2333 48),Z2902⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3328,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1118 7),Z4163,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1772 u33 33),Z2594⟩,⟨⟨Z554,Z3642,Z554,Z554⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R u70 Z1949 70),Z2730⟩,⟨⟨(R u71 Z727 71),Z3982,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u93 Z1471 93),(R (R (R Z2193 u41 41) u59 59) u171 171),Z2824⟩,⟨⟨(R Z949 u67 67),Z4062,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1590,Z2365,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3390,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1158,(R Z1825 u164 164),Z2640⟩,⟨⟨Z576,Z3810,Z576,Z576⟩,Z1372,(R u71 Z1993 71),Z2759⟩,⟨⟨Z777,Z4003,Z777,Z777⟩,(R Z1506 u29 29),(R u48 Z2236 48),Z2845⟩,⟨⟨Z984,Z4095,Z984,Z984⟩,Z1626,Z2393,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3247,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1011,Z4119,Z1011,Z1011⟩,(R u97 (R u65 Z1685 65) 97),(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨Z474,Z3491,Z474,Z474⟩,Z1207,(R (R Z1875 u5 5) u33 33),Z2660⟩,⟨⟨(R u6 Z651 6),Z3909,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1392,Z2049,Z2788⟩,⟨⟨Z884,Z4027,Z884,Z884⟩,Z1540,Z2315,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3315 u112 112) u124 124),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1089 70),Z4147,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1730,Z2568⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z3599,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1306,(R u6 Z1921 6),Z2689⟩,⟨⟨(R u7 Z694 7),Z3955,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1425 u124 124),Z2150,Z2808⟩,⟨⟨Z913,Z4047,Z913,Z913⟩,Z1569,(R u48 Z2340 48),Z2907⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3359,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R u7 Z1129 7),(R u97 Z1784 97),(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨Z558,Z3651,Z558,Z558⟩,(R (R (R Z1348 u25 25) u59 59) u155 155),Z1958,Z2745⟩,⟨⟨Z735,Z3989,Z735,Z735⟩,(R (R u93 Z1479 93) u125 125),(R u48 Z2224 48),Z2832⟩,⟨⟨Z954,(R Z4067 u107 107),Z954,Z954⟩,(R (R Z1609 u64 64) u160 160),(R Z2379 u112 112),(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨⟨Z425,Z3417,Z425,Z425⟩,Z1172,Z1833,Z2644⟩,⟨⟨Z580,Z3820,Z580,Z580⟩,Z1376,(R u71 Z2000 71),Z2766⟩,⟨⟨(R u1 Z795 1),Z4007,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u93 Z1511 93),(R u60 (R u48 Z2240 48) 60),Z2850⟩,⟨⟨Z989,Z4100,Z989,Z989⟩,Z1631,Z2401,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z162,Z3257,Z162,Z162⟩,⟨Z1034,(R Z4125 u107 107),Z1034,Z1034⟩,Z1705,(R u121 (R u97 Z2522 97) 121)⟩,⟨⟨Z481,Z3500,Z481,Z481⟩,(R u121 Z1246 121),(R u97 Z1884 97),(R u60 Z2664 60)⟩,⟨⟨(R u70 Z664 70),(R Z3919 u107 107),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1402,(R Z2063 u112 112),Z2793⟩,⟨⟨(R (R Z894 u66 66) u81 81),Z4032,(R (R Z894 u66 66) u81 81),(R (R Z894 u66 66) u81 81)⟩,Z1552,(R Z2325 u125 125),Z2890⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3319,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1097 70),Z4152,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1745 u66 66),Z2580⟩,⟨⟨Z529,Z3610,Z529,Z529⟩,(R Z1317 u122 122),(R Z1926 u166 166),(R Z2697 u124 124)⟩,⟨⟨(R u7 Z706 7),Z3965,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u93 Z1456 93),(R Z2164 u122 122),Z2812⟩,⟨⟨Z924,Z4052,Z924,Z924⟩,(R u93 Z1573 93),(R u48 Z2345 48),Z2911⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3376,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1144 71),Z1801,Z2625⟩,⟨⟨Z564,Z3670,Z564,Z564⟩,Z1355,(R u7 Z1971 7),(R Z2751 u125 125)⟩,⟨⟨(R u48 Z749 48),Z3993,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1493,(R u48 Z2228 48),Z2836⟩,⟨⟨(R Z975 u148 148),Z4072,(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R Z1613 u64 64) u160 160),(R u48 Z2384 48),(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨Z434,Z3425,Z434,Z434⟩,Z1181,Z1839,Z2648⟩,⟨⟨(R u93 Z609 93),Z3854,(R u93 Z609 93),(R u93 Z609 93)⟩,Z1380,Z2005,Z2771⟩,⟨⟨Z847,Z4013,Z847,Z847⟩,(R u93 Z1516 93),Z2264,Z2856⟩,⟨⟨Z993,Z4104,Z993,Z993⟩,Z1636,(R (R Z2429 u107 107) u112 112),(R (R Z3209 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3231,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z999,Z4111,Z999,Z999⟩,(R u97 (R u65 Z1673 65) 97),(R u48 Z2437 48)⟩,⟨⟨Z459,Z3446,Z459,Z459⟩,Z1193,Z1847,Z2653⟩,⟨⟨Z633,Z3870,Z633,Z633⟩,(R u60 Z1385 60),(R u48 Z2022 48),Z2781⟩,⟨⟨Z856,Z4019,Z856,Z856⟩,Z1522,(R u61 Z2279 61),Z2863⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z3263 u125 125),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u6 Z1069 6),(R Z4131 u107 107),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1718 u33 33),Z2557⟩,⟨⟨Z493,Z3519,Z493,Z493⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R u97 Z1895 97),Z2676⟩,⟨⟨(R u70 Z674 70),Z3931,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1409,Z2135,Z2801⟩,⟨⟨Z900,(R Z4038 u107 107),Z900,Z900⟩,(R u93 Z1561 93),(R u48 Z2330 48),Z2898⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3324,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1105,Z4158,Z1105,Z1105⟩,Z1763,(R Z2591 u122 122)⟩,⟨⟨(R Z551 u140 140),Z3635,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1322,(R u70 Z1944 70),(R u61 Z2715 61)⟩,⟨⟨(R u71 Z721 71),Z3977,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u93 Z1465 93),(R Z2169 u122 122),Z2818⟩,⟨⟨(R (R Z945 u67 67) u81 81),Z4058,(R (R Z945 u67 67) u81 81),(R (R Z945 u67 67) u81 81)⟩,Z1585,Z2361,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3385,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1153 71),(R Z1820 u164 164),Z2630⟩,⟨⟨Z569,Z3746,Z569,Z569⟩,Z1369,(R Z1979 u167 167),Z2756⟩,⟨⟨Z760,Z3998,Z760,Z760⟩,Z1500,(R u60 Z2233 60),Z2841⟩,⟨⟨Z980,Z4091,Z980,Z980⟩,Z1620,(R u48 Z2389 48),(R u61 Z3167 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3244,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1003,Z4116,Z1003,Z1003⟩,(R u97 (R u65 Z1681 65) 97),(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3472,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1200,Z1851,Z2657⟩,⟨⟨(R u6 Z647 6),Z3903,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1389,Z2034,Z2785⟩,⟨⟨Z866,Z4023,Z866,Z866⟩,Z1533,Z2306,(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3305,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1076 6),Z4136,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u97 Z1724 97),(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨Z506,Z3547,Z506,Z506⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1912 6),Z2683⟩,⟨⟨Z682,Z3945,Z682,Z682⟩,Z1418,(R (R Z2143 u58 58) u170 170),Z2805⟩,⟨⟨Z907,Z4043,Z907,Z907⟩,Z1565,Z2334,Z2903⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3351,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1120 7),Z4164,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u97 Z1773 97),Z2604⟩,⟨⟨Z555,Z3644,Z555,Z555⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R u70 Z1950 70),Z2733⟩,⟨⟨(R u71 Z729 71),Z3983,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R u93 Z1476 93) u125 125),(R (R (R Z2194 u41 41) u59 59) u171 171),Z2828⟩,⟨⟨(R (R Z950 u67 67) u81 81),Z4064,(R (R Z950 u67 67) u81 81),(R (R Z950 u67 67) u81 81)⟩,Z1595,Z2372,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3412,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,Z1163,Z1826,Z2641⟩,⟨⟨Z577,Z3816,Z577,Z577⟩,Z1373,(R u71 Z1994 71),Z2760⟩,⟨⟨(R Z787 u112 112),Z4004,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u93 Z1508 93),(R u60 Z2237 60),Z2846⟩,⟨⟨Z986,Z4096,Z986,Z986⟩,Z1627,Z2394,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3254,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1025 u5 5) u29 29),Z4121,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,(R u97 Z1687 97),(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨Z477,Z3495,Z477,Z477⟩,Z1210,(R u97 Z1879 97),(R u60 Z2661 60)⟩,⟨⟨(R u6 Z653 6),Z3913,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u60 Z1393 60),(R Z2059 u112 112),Z2790⟩,⟨⟨Z886,Z4028,Z886,Z886⟩,Z1541,Z2317,Z2886⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3316 u112 112) u124 124),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1091 70),Z4148,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1731,Z2570⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u107 107),Z3602,(R (R (R Z526 u67 67) u73 73) u107 107),(R (R (R Z526 u67 67) u73 73) u107 107)⟩,Z1307,(R u6 Z1923 6),Z2692⟩,⟨⟨(R u7 Z695 7),Z3957,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1426 u124 124),Z2154,Z2809⟩,⟨⟨Z916,Z4048,Z916,Z916⟩,Z1570,(R u48 Z2341 48),Z2908⟩⟩,⟨⟨⟨Z315,Z3372,Z315,Z315⟩,(R u7 Z1130 7),(R (R Z1797 u67 67) u107 107),(R (R Z2617 u49 49) u179 179)⟩,⟨⟨Z560,Z3661,Z560,Z560⟩,Z1350,(R u7 Z1965 7),(R Z2747 u125 125)⟩,⟨⟨Z739,Z3990,Z739,Z739⟩,(R (R u93 Z1480 93) u125 125),Z2225,Z2833⟩,⟨⟨Z957,Z4068,Z957,Z957⟩,(R (R Z1610 u64 64) u160 160),(R Z2381 u112 112),(R u61 (R u57 Z3110 57) 61)⟩⟩,⟨⟨⟨Z428,Z3420,Z428,Z428⟩,Z1174,Z1834,Z2645⟩,⟨⟨Z581,Z3823,Z581,Z581⟩,Z1377,(R u71 Z2002 71),Z2767⟩,⟨⟨(R u1 Z804 1),Z4008,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u93 Z1512 93),(R u48 Z2241 48),Z2853⟩,⟨⟨Z990,Z4101,Z990,Z990⟩,Z1633,Z2408,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z163,(R Z3258 u125 125),Z163,Z163⟩,⟨(R u93 Z1039 93),(R Z4126 u107 107),(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1707,(R u121 Z2525 121)⟩,⟨⟨Z484,Z3501,Z484,Z484⟩,(R u121 (R u93 Z1249 93) 121),Z1886,(R u60 Z2665 60)⟩,⟨⟨(R u70 Z667 70),Z3921,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1403,(R u121 Z2096 121),Z2794⟩,⟨⟨(R (R Z895 u66 66) u81 81),Z4033,(R (R Z895 u66 66) u81 81),(R (R Z895 u66 66) u81 81)⟩,Z1553,(R Z2326 u125 125),Z2891⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3320,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨(R u70 Z1099 70),Z4153,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1746,Z2583⟩,⟨⟨Z530,Z3611,Z530,Z530⟩,(R Z1318 u122 122),(R u70 Z1935 70),(R Z2698 u124 124)⟩,⟨⟨(R Z709 u143 143),Z3967,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u93 Z1457 93),Z2165,Z2813⟩,⟨⟨Z929,(R Z4053 u107 107),Z929,Z929⟩,(R u93 Z1575 93),Z2346,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3378,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1146 71),Z1803,Z2626⟩,⟨⟨Z565,Z3689,Z565,Z565⟩,Z1359,(R u7 Z1973 7),(R Z2752 u125 125)⟩,⟨⟨Z751,Z3994,Z751,Z751⟩,Z1494,(R u60 (R u48 Z2229 48) 60),Z2837⟩,⟨⟨(R Z976 u148 148),Z4073,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1614,(R u48 Z2385 48),(R u61 (R u57 Z3122 57) 61)⟩⟩,⟨⟨⟨Z437,Z3427,Z437,Z437⟩,Z1184,Z1841,(R u60 Z2649 60)⟩,⟨⟨Z610,Z3865,Z610,Z610⟩,Z1381,Z2011,Z2776⟩,⟨⟨Z849,Z4014,Z849,Z849⟩,(R u93 Z1517 93),(R (R (R Z2270 u107 107) u112 112) u124 124),Z2857⟩,⟨⟨Z995,Z4106,Z995,Z995⟩,Z1637,(R (R Z2430 u107 107) u112 112),Z3211⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
