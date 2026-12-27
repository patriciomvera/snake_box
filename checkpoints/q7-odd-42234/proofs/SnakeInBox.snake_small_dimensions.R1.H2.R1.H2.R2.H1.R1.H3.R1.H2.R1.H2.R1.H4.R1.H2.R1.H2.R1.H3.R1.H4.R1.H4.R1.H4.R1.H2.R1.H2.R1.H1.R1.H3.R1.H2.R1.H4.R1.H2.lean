import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2397982 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260715) (lf 155653) (lf 155653)) (lf 56628540137507) (lf 46734412161093) (lf 6510338079)) (node (node (lf 647175) (lf 14630821978) (lf 647175) (lf 647175)) (lf 3984766962290204688420) (lf 8560262138234951729288) (lf 130307766132933)) (node (node (lf 12282224791) (lf 15704662122) (lf 12282224791) (lf 12282224791)) (lf 101716973625493) (lf 8265082710607389065360) (lf 59930565189677)) (node (node (lf 4228112407) (lf 128657222615126) (lf 4228112407) (lf 4228112407)) (lf 68723570860061) (lf 14564384969) (lf 8389492828))) (node (node (node (lf 1597603) (lf 3195211) (lf 1597603) (lf 1597603)) (lf 8486285992611741450374) (lf 7822338331541218279556) (lf 1843297)) (node (node (lf 270353) (lf 11275395112) (lf 270353) (lf 270353)) (lf 7449485359) (lf 5436448837) (lf 495452590436827174)) (node (node (lf 972865490509791368) (lf 102266661453876) (lf 972865490509791368) (lf 972865490509791368)) (lf 279253966913847318) (lf 414379549934633028) (lf 16980484269)) (node (node (lf 10625756950164884652048) (lf 138554169589866) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1135011022429847708) (lf 423388398255423514) (lf 3162371))) (node (node (node (lf 1122439) (lf 3195245) (lf 1122439) (lf 1122439)) (lf 128105521160359) (lf 113812943986883) (lf 141302345490593)) (node (node (lf 3025491222364862709779) (lf 15033491552) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16040583343) (lf 5436465227) (lf 57731273269289)) (node (node (lf 120407194820755) (lf 125356540198966) (lf 120407194820755) (lf 120407194820755)) (lf 466999) (lf 52232775720983) (lf 16040911055)) (node (lf 11476983971) (lf 105015844192430) (lf 68725987057741) (lf 3326221))) (node (node (node (lf 630829) (lf 1187973) (lf 630829) (lf 630829)) (lf 837765199746654370) (lf 3837319124235667931144) (lf 6778806307)) (node (node (lf 117110136283283) (lf 12483436602) (lf 117110136283283) (lf 117110136283283)) (lf 3691405347) (lf 16040714439) (lf 1925227)) (node (node (lf 14832345243) (lf 123158724870216) (lf 14832345243) (lf 14832345243)) (lf 279256166205636650) (lf 1777753) (lf 1153052362329948336)) (node (lf 99517413499043) (lf 5033730115) (lf 123709890928797) (lf 3195163)))) (node (node (node (node (lf 286739) (lf 3211569) (lf 286739) (lf 286739)) (lf 88859811120685952352403462) (lf 97926090784102505085681668) (lf 6376054863)) (node (node (lf 1302673) (lf 15301910628) (lf 1302673) (lf 1302673)) (lf 15906218155) (lf 58829979639883) (lf 129757943210148)) (node (node (lf 118208171532435) (lf 100066832859176) (lf 118208171532435) (lf 118208171532435)) (lf 103366442524820) (lf 5704933395) (lf 68726792429613)) (node (node (lf 10805829783) (lf 126458467762266) (lf 10805829783) (lf 10805829783)) (lf 8389107757) (lf 15101272265) (lf 68726725247036))) (node (node (node (lf 172037) (lf 3211601) (lf 172037) (lf 172037)) (lf 26940786663461) (lf 8412670172896167501956) (lf 53332689952801)) (node (node (lf 1319057) (lf 12214919222) (lf 1319057) (lf 1319057)) (lf 4228243495) (lf 7315497029) (lf 130857454854342)) (node (node (lf 972878685320413320) (lf 119858847760436) (lf 972878685320413320) (lf 972878685320413320)) (lf 101717107859607) (lf 414379549934518292) (lf 1957999)) (node (lf 1008894837821505680) (lf 4228341791) (lf 53332555817045) (lf 3227907))) (node (node (node (lf 9740061023700435124228) (lf 3309935) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8560118009301034123428) (lf 127007486189767) (lf 141302345441489)) (node (node (lf 84672462880915) (lf 15436144742) (lf 84672462880915) (lf 84672462880915)) (lf 3288703017) (lf 5302214727) (lf 7047028777)) (node (node (lf 2214830107) (lf 109963645616186) (lf 2214830107) (lf 2214830107)) (lf 3825639465) (lf 52232641372183) (lf 1076488969238724782)) (node (lf 55528088969251) (lf 4228358193) (lf 105180088500219139439820828) (lf 3260687))) (node (node (node (lf 1679505) (lf 12080685108) (lf 1679505) (lf 1679505)) (lf 1053944579064422562) (lf 119310502125765) (lf 7181459523)) (node (node (lf 117110136348821) (lf 14228267092) (lf 117110136348821) (lf 117110136348821)) (lf 92484965266054652776169490) (lf 53331750412361) (lf 59930565173291)) (node (node (lf 12684861589) (lf 138551887888456) (lf 12684861589) (lf 12684861589)) (lf 279255615845777434) (lf 53332287348809) (lf 811059)) (node (lf 125905692598437) (lf 5570617411) (lf 139103053717661) (lf 3211553)))) (node (node (node (node (lf 1204357) (lf 3227955) (lf 1204357) (lf 1204357)) (lf 100617059377319) (lf 125907571876035) (lf 123710025195727)) (node (node (lf 1433735) (lf 15704563818) (lf 1433735) (lf 1433735)) (lf 12684992677) (lf 12175328519692063703115) (lf 1892455)) (node (node (lf 10805764245) (lf 117659019165736) (lf 10805764245) (lf 10805764245)) (lf 1499191) (lf 6107586627) (lf 16980484331)) (node (node (lf 12819095707) (lf 126458870415456) (lf 12819095707) (lf 12819095707)) (lf 103916399665325) (lf 52233044189259) (lf 1153060608667254972))) (node (node (node (lf 1220741) (lf 3277149) (lf 1220741) (lf 1220741)) (lf 57727649128485) (lf 47834058006599) (lf 436900847076114464)) (node (node (lf 1543675923) (lf 13422878792) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 15906480331) (lf 1071984270166769830)) (node (node (lf 50031738707987) (lf 128654940913716) (lf 50031738707987) (lf 50031738707987)) (lf 101167352037526) (lf 120960776315076) (lf 7449960527)) (node (lf 3422855203) (lf 516127) (lf 51133398294605) (lf 3178761))) (node (node (node (lf 237585) (lf 3219847) (lf 237585) (lf 237585)) (lf 8560118009301034107016) (lf 127008023109831) (lf 8302034753247350751392)) (node (node (lf 46732801187861) (lf 16912539772) (lf 46732801187861) (lf 46732801187861)) (lf 11879702697) (lf 7449731143) (lf 15638257865)) (node (node (lf 4093911069) (lf 123157785346106) (lf 4093911069) (lf 4093911069)) (lf 12416639145) (lf 423386749323493398) (lf 17248919761)) (node (lf 55528894308389) (lf 4094042145) (lf 123709890977997) (lf 3195157))) (node (node (node (lf 1679517) (lf 12483338298) (lf 1679517) (lf 1679517)) (lf 4094009387) (lf 114912455614601) (lf 59930162520133)) (node (node (lf 47832447049751) (lf 14630920282) (lf 47832447049751) (lf 47832447049751)) (lf 29140480991253) (lf 114912858317001) (lf 495455339820105802)) (node (node (lf 1302559) (lf 125358553464916) (lf 1302559) (lf 1302559)) (lf 4094124085) (lf 6510288981) (lf 2072795)) (node (lf 8412490009117514285188) (lf 13624729795) (lf 9298167940976408625308) (lf 3227941)))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 1335431) (lf 1335431)) (lf 127005338427555) (lf 117111747322053) (lf 122610245099727)) (node (node (lf 1695919) (lf 1187847) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 1053962173398221003) (lf 495453140528414790)) (node (node (lf 14564139159) (lf 126455112319016) (lf 14564139159) (lf 14564139159)) (lf 34638307581975) (lf 51132995624981) (lf 16980484325)) (node (node (lf 14966841503) (lf 128658162139236) (lf 14966841503) (lf 14966841503)) (lf 139100905971869) (lf 52232909905947) (lf 770110))) (node (node (node (lf 73735) (lf 3318163) (lf 73735) (lf 73735)) (lf 3837174995301750325256) (lf 56630687948871) (lf 141302345490653)) (node (node (lf 1812127763) (lf 14362402902) (lf 1812127763) (lf 1812127763)) (lf 12819226795) (lf 14832738501) (lf 57731273498697)) (node (node (lf 120407194837147) (lf 116560447045686) (lf 120407194837147) (lf 120407194837147)) (lf 3825655861) (lf 120960574849172) (lf 13503516619794991923246)) (node (lf 6644129827) (lf 4228309039) (lf 68725718605853) (lf 3195149))) (node (node (node (lf 368645) (lf 1106053) (lf 368645) (lf 368645)) (lf 58827831861283) (lf 1646665) (lf 9445746396616225063072)) (node (node (lf 12147925139) (lf 12080783412) (lf 12147925139) (lf 12147925139)) (lf 3959857203) (lf 16040730831) (lf 15638241449)) (node (node (lf 6241624093) (lf 138550948364346) (lf 6241624093) (lf 6241624093)) (lf 34638710399027) (lf 122060287959190) (lf 15638077617)) (node (lf 88255274414894044026257412) (lf 34088618950688) (lf 139103053766869) (lf 3211543))) (node (node (node (lf 385041) (lf 14228168788) (lf 385041) (lf 385041)) (lf 7315267629) (lf 128106595131529) (lf 486445941139456068)) (node (node (lf 10256777044239291965446) (lf 15302008932) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 252230719546621972) (lf 123709085556937) (lf 1071986469458493610)) (node (node (lf 6375612447) (lf 119861129461846) (lf 6375612447) (lf 6375612447)) (lf 33539064504365) (lf 119311441764553) (lf 1794235)) (node (lf 30239724216359) (lf 55530236715075) (lf 53332690001999) (lf 3309863))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 286725) (lf 286725)) (lf 88858040197222780681601030) (lf 55530505183301) (lf 6376087639)) (node (node (lf 385055) (lf 15033171973) (lf 385055) (lf 385055)) (lf 11879686315) (lf 8560262142083443769480) (lf 128108474179749)) (node (node (lf 14429708439) (lf 16912449553) (lf 14429708439) (lf 14429708439)) (lf 103915996881045) (lf 5839167571) (lf 68726792478797)) (node (node (lf 6375596055) (lf 138552827412566) (lf 6375596055) (lf 6375596055)) (lf 4094074925) (lf 123709622493385) (lf 8389492796))) (node (node (node (lf 873787397950718084) (lf 3293515) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322021408760414342) (lf 8412634141899923931268) (lf 53332690051161)) (node (node (lf 401425) (lf 12080021511) (lf 401425) (lf 401425)) (lf 3154468903) (lf 6241787981) (lf 131407277777063)) (node (node (lf 972878685320429716) (lf 109963242962996) (lf 972878685320429716) (lf 972878685320429716)) (lf 279253416822489110) (lf 414379549934632980) (lf 139104127590605)) (node (lf 10805829789) (lf 1135011022027194524) (lf 14967087323) (lf 3187075))) (node (node (node (lf 1237127) (lf 3309933) (lf 1237127) (lf 1237127)) (lf 97318121808009) (lf 118210990497987) (lf 141302345474265)) (node (node (lf 10134659219) (lf 15301640199) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 5436465223) (lf 7047258185)) (node (node (lf 120409073901723) (lf 126456051843126) (lf 120409073901723) (lf 120409073901723)) (lf 3825655849) (lf 48934106488855) (lf 16040911023)) (node (lf 93469629776035) (lf 105015844192414) (lf 68725987057693) (lf 3162383))) (node (node (node (lf 9887797121271134814212) (lf 11274616837) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1053937981860438178) (lf 3837319128084159971336) (lf 7181492323)) (node (node (lf 12147990677) (lf 13422362641) (lf 12147990677) (lf 12147990677)) (lf 3691405331) (lf 16040845519) (lf 61030211084363)) (node (node (lf 10805813397) (lf 125357748158536) (lf 10805813397) (lf 10805813397)) (lf 279256166205636634) (lf 53332287348821) (lf 1153052362061512880)) (node (lf 125905692565667) (lf 5570601027) (lf 139103322218701) (lf 3244315)))) (node (node (node (node (lf 548883) (lf 3244337) (lf 548883) (lf 548883)) (lf 96218610196643) (lf 97926681079912863791333380) (lf 6376054815)) (node (node (lf 1433745) (lf 15435874309) (lf 1433745) (lf 1433745)) (lf 11879686309) (lf 58829979607107) (lf 1062977070777794724)) (node (node (lf 118209782145171) (lf 102265856147496) (lf 118209782145171) (lf 118209782145171)) (lf 101167217803412) (lf 6107619411) (lf 13429720636300764741676)) (node (node (lf 12819112095) (lf 128657491050586) (lf 12819112095) (lf 12819112095)) (lf 8389107741) (lf 1008925627905638600) (lf 17249050861))) (node (node (node (lf 303109) (lf 3342673) (lf 303109) (lf 303109)) (lf 26940786663433) (lf 1630279) (lf 53332555735073)) (node (node (lf 1450129) (lf 12482723847) (lf 1450129) (lf 1450129)) (lf 7449468967) (lf 7315628109) (lf 130857454854310)) (node (node (lf 1269787) (lf 123157382692916) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 121510599237829) (lf 7449960551)) (node (lf 1335331) (lf 516155) (lf 53332555817037) (lf 3252619))) (node (node (node (lf 9740205138888510980100) (lf 3342703) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8560081976655523119240) (lf 127008023060679) (lf 141302345441441)) (node (node (lf 1220629) (lf 15704342535) (lf 1220629) (lf 1220629)) (lf 11215841098488869093392) (lf 6375989323) (lf 15638257893)) (node (node (lf 1946378261) (lf 116560715481146) (lf 1946378261) (lf 1946378261)) (lf 466985) (lf 423386749323591750) (lf 17248936173)) (node (lf 55528894275619) (lf 4228358177) (lf 105181121531399715726917660) (lf 3293455))) (node (node (node (lf 1286277) (lf 12214255621) (lf 1286277) (lf 1286277)) (lf 1417261) (lf 128106595147973) (lf 7181459491)) (node (node (lf 7822230220957683957892) (lf 14362001425) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1482805) (lf 53331750395977) (lf 61030076801099)) (node (node (lf 14832345237) (lf 117661971955796) (lf 14832345237) (lf 14832345237)) (lf 12819341499) (lf 6510288983) (lf 679987)) (node (lf 125906229469349) (lf 3615931174303144902723) (lf 8265136760400524181660) (lf 3277089)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (lf 127005338443943) (lf 117111747289283) (lf 123710025195679)) (node (node (lf 1695879) (lf 16912449541) (lf 1695879) (lf 1695879)) (lf 15906218149) (lf 120410282221763) (lf 61029808365639)) (node (node (lf 12416376981) (lf 119858042454056) (lf 12416376981) (lf 12416376981)) (lf 34638441930775) (lf 6107586579) (lf 15906726093)) (node (node (lf 14966579355) (lf 128657893703776) (lf 14966579355) (lf 14966579355)) (lf 103916399665309) (lf 52233044189211) (lf 7449862207))) (node (node (node (lf 1351813) (lf 3342685) (lf 1351813) (lf 1351813)) (lf 2066251531580122365960) (lf 56630151028807) (lf 436900846807679008)) (node (node (lf 1812111379) (lf 14227767303) (lf 1812111379) (lf 1812111379)) (lf 12819243183) (lf 14027432133) (lf 130857387475110)) (node (node (lf 10404224882845128286226) (lf 138550545711156) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855785096552431766) (lf 990910679573102740) (lf 7449960495)) (node (lf 6644080675) (lf 4228341815) (lf 68725718605909) (lf 3211529))) (node (node (node (lf 368657) (lf 57349) (lf 368657) (lf 368657)) (lf 1400875) (lf 7896134315035445444742) (lf 9445746397716005191840)) (node (node (lf 10182836931262867980292) (lf 11274616849) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11879686313) (lf 7449862223) (lf 15638257833)) (node (node (lf 6241394717) (lf 125356808634426) (lf 6241394717) (lf 6241394717)) (lf 12416622761) (lf 423386199232135190) (lf 17248919729)) (node (lf 55528894341157) (lf 34088887451696) (lf 139103322218715) (lf 3227925))) (node (node (node (lf 1679533) (lf 13422362629) (lf 1679533) (lf 1679533)) (lf 7315234859) (lf 119311039013061) (lf 59930162520101)) (node (node (lf 10256632915856606773254) (lf 15033171985) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 33538661720085) (lf 123709085573321) (lf 495455339820105770)) (node (node (lf 2214846491) (lf 126458065109076) (lf 2214846491) (lf 2214846491)) (lf 4094124077) (lf 5973385289) (lf 2072763)) (node (lf 1368103) (lf 111063963566275) (lf 1826911) (lf 3309861)))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (lf 127005875298467) (lf 125907840344261) (lf 122610245099679)) (node (node (lf 927837191354318982) (lf 1105937) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719403) (lf 1679437) (lf 495453140528414758)) (node (node (lf 12416360585) (lf 128654135607336) (lf 12416360585) (lf 12416360585)) (lf 279253966913945638) (lf 46734814781461) (lf 15906676941)) (node (node (lf 1318945) (lf 138553766936676) (lf 1318945) (lf 1318945)) (lf 851282596235411612) (lf 423388948615282762) (lf 7382745150))) (node (node (node (lf 188423) (lf 3342687) (lf 188423) (lf 188423)) (lf 3837174995301750308872) (lf 98530627489893313900199942) (lf 123710025212065)) (node (node (lf 3422740499) (lf 14630469639) (lf 3422740499) (lf 3422740499)) (lf 16040452267) (lf 15906480325) (lf 57731273498665)) (node (node (lf 102814874558611) (lf 117659958689846) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813353) (lf 990910679573102740) (lf 16040943847)) (node (lf 3615787041520735256611) (lf 4228309023) (lf 53332555767885) (lf 3244301))) (node (node (node (lf 630789) (lf 139269) (lf 630789) (lf 630789)) (lf 10994520702001000833058) (lf 44535120453701) (lf 6913040483)) (node (node (lf 14295408787) (lf 12214255633) (lf 14295408787) (lf 14295408787)) (lf 3557187619) (lf 13893198023) (lf 128108474212521)) (node (node (lf 10805813403) (lf 116561655005256) (lf 10805813403) (lf 10805813403)) (lf 34638710399019) (lf 118761685827734) (lf 1153052362330144976)) (node (lf 95119098552483) (lf 32989107322912) (lf 121510733455517) (lf 3227927))) (node (node (node (lf 647185) (lf 14362001413) (lf 647185) (lf 647185)) (lf 4094009381) (lf 8560262142083443769540) (lf 486445941139456036)) (node (node (lf 10671546515) (lf 15435874321) (lf 10671546515) (lf 10671546515)) (lf 270245118056103956) (lf 14027432137) (lf 1941613)) (node (node (lf 2080595991) (lf 123159664394326) (lf 2080595991) (lf 2080595991)) (lf 33539064504349) (lf 14564384981) (lf 138554170359994)) (node (lf 56628003282983) (lf 46734412128323) (lf 6510338135) (lf 3162411))))) (node (node (node (node (node (lf 155655) (lf 3326251) (lf 155655) (lf 155655)) (lf 88859811084653856798556166) (lf 55531042054213) (lf 6376087631)) (node (node (lf 647199) (lf 15033475168) (lf 647199) (lf 647199)) (lf 11611234469) (lf 8560262142083443753096) (lf 130307497435301)) (node (node (lf 14429905047) (lf 16912621692) (lf 14429905047) (lf 14429905047)) (lf 846777897163456660) (lf 6107603027) (lf 68726792478765)) (node (node (lf 6375858207) (lf 123159932829786) (lf 6375858207) (lf 6375858207)) (lf 4094074909) (lf 15101272277) (lf 8389361724))) (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (lf 8486322024707362447494) (lf 8412670170696942895236) (lf 53332690051153)) (node (node (lf 663569) (lf 12080701492) (lf 663569) (lf 663569)) (lf 4228243499) (lf 7315529805) (lf 128108608413863)) (node (node (lf 972878684649324680) (lf 116560312827956) (lf 972878684649324680) (lf 972878684649324680)) (lf 105015777091751) (lf 396363501956268052) (lf 139104127590573)) (node (lf 15100813471) (lf 1564735) (lf 999920078253801626) (lf 3195139))) (node (node (node (lf 1368199) (lf 3342701) (lf 1368199) (lf 1368199)) (lf 128104984289445) (lf 127007083520195) (lf 141302345474257)) (node (node (lf 10403094675) (lf 15301927012) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 6376005711) (lf 7047258153)) (node (node (lf 837756402579759250) (lf 128655075131446) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825639465) (lf 52232641470535) (lf 131407411994831)) (node (lf 1351717) (lf 105015844126878) (lf 68725718556749) (lf 3211535))) (node (node (node (lf 1286289) (lf 11275378728) (lf 1286289) (lf 1286289)) (lf 1053944579064430763) (lf 3837319128084159954952) (lf 6913024067)) (node (node (lf 14295474325) (lf 13422960712) (lf 14295474325) (lf 14295474325)) (lf 3959840803) (lf 8781650092566125297862) (lf 61030211084331)) (node (node (lf 12684894365) (lf 126457259802696) (lf 12684894365) (lf 12684894365)) (lf 279256166205571098) (lf 48934106603593) (lf 1153051262549885104)) (node (lf 125906229436579) (lf 6644342851) (lf 139103322218653) (lf 3277083)))) (node (node (node (node (lf 548899) (lf 3309873) (lf 548899) (lf 548899)) (lf 100616656707747) (lf 97926681115943859833552900) (lf 105784551419033653416149022)) (node (node (lf 1695889) (lf 15436128358) (lf 1695889) (lf 1695889)) (lf 12685025453) (lf 12175256455500821782594) (lf 127558718357668)) (node (node (lf 118209782210711) (lf 109962437656616) (lf 118209782210711) (lf 118209782210711)) (lf 103366241058964) (lf 5839151171) (lf 13429788191944845393964)) (node (node (lf 14966595743) (lf 138553095848026) (lf 14966595743) (lf 14966595743)) (lf 68723570810925) (lf 1794139) (lf 17249050845))) (node (node (node (lf 565253) (lf 3162451) (lf 565253) (lf 565253)) (lf 57727649128487) (lf 47833655337027) (lf 436900847076180048)) (node (node (lf 1712273) (lf 12483354682) (lf 1712273) (lf 1712273)) (lf 7449600047) (lf 13758980293) (lf 1071984270166769830)) (node (node (lf 50031738724379) (lf 125356405981236) (lf 50031738724379) (lf 50031738724379)) (lf 104465954168998) (lf 119311307415701) (lf 61030076833871)) (node (lf 2617548835) (lf 516151) (lf 68725987057755) (lf 3260675))) (node (node (node (lf 13490266249) (lf 3252619) (lf 13490266249) (lf 13490266249)) (lf 8560118005452542083208) (lf 127007486173379) (lf 141302345375905)) (node (node (lf 46731190509587) (lf 15704580202) (lf 46731190509587) (lf 46731190509587)) (lf 97318524526761) (lf 7449731147) (lf 128108608659657)) (node (node (lf 6241361947) (lf 117660227125306) (lf 6241361947) (lf 6241361947)) (lf 101717107974313) (lf 423386749323591702) (lf 17248936169)) (node (lf 29140078370853) (lf 4228325409) (lf 105181121531399715324264476) (lf 3326223))) (node (node (node (lf 1417349) (lf 12214902838) (lf 1417349) (lf 1417349)) (lf 3288703019) (lf 110514274869385) (lf 106993846205060452603936802)) (node (node (lf 1237015) (lf 14362484822) (lf 1237015) (lf 1237015)) (lf 33538661834789) (lf 12396576851988690042896) (lf 61030076801067)) (node (node (lf 14832607389) (lf 119860995244116) (lf 14832607389) (lf 14832607389)) (lf 855787295844155546) (lf 5973401673) (lf 6577340466)) (node (lf 125906229502117) (lf 13356277955) (lf 9298167940976811278492) (lf 3326241)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (lf 127005875314855) (lf 125907840311491) (lf 123710025162959)) (node (node (lf 1433759) (lf 16912523388) (lf 1433759) (lf 1433759)) (lf 15906349229) (lf 981897982156300482) (lf 61029808365607)) (node (node (lf 12416458903) (lf 123156577386536) (lf 12416458903) (lf 12416458903)) (lf 34638307680279) (lf 102157552558725185994768402) (lf 15906726061)) (node (node (lf 12819095703) (lf 138553498501216) (lf 12819095703) (lf 12819095703)) (lf 139100906021045) (lf 51133398278219) (lf 901214))) (node (node (node (lf 1613957) (lf 3162463) (lf 1613957) (lf 1613957)) (lf 3837174995301750325284) (lf 56630687899719) (lf 436899747296051232)) (node (node (lf 3422724115) (lf 14228185172) (lf 3422724115) (lf 3422724115)) (lf 16040468655) (lf 14832771277) (lf 1908841)) (node (node (lf 10404368998033204142098) (lf 102266795671606) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465886920854) (lf 120960776315028) (lf 7449927759)) (node (lf 2886000675) (lf 4228341807) (lf 51133398294557) (lf 3227913))) (node (node (node (lf 630801) (lf 1105925) (lf 630801) (lf 630801)) (lf 58827831877675) (lf 8486430125394151096454) (lf 9445746397716005126304)) (node (node (lf 10182981046450943836164) (lf 11275477032) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 797232803100295312) (lf 14027448519) (lf 128108608430249)) (node (node (lf 4093878293) (lf 126456320278586) (lf 4093878293) (lf 4093878293)) (lf 101717040857256) (lf 122609976533143) (lf 17248886993)) (node (lf 88253503491431971867082756) (lf 34088887451680) (lf 123709890977949) (lf 3277077))) (node (node (node (lf 918828892453732484) (lf 13422862408) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288703013) (lf 128107132035269) (lf 55531981545509)) (node (node (lf 10256777031044682629126) (lf 15033573472) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 270246767524986916) (lf 14027448521) (lf 486447590205374506)) (node (node (lf 2214846487) (lf 128657088397396) (lf 2214846487) (lf 2214846487)) (lf 4094124061) (lf 6510288969) (lf 1925339)) (node (lf 30239321546787) (lf 1613893) (lf 53332690034775) (lf 3162407)))) (node (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 125908377215173) (lf 1008928926708908190)) (node (node (lf 1187857) (lf 1187975) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 5167996997) (lf 468430992672604198)) (node (node (lf 14564139157) (lf 138549740404776) (lf 14564139157) (lf 14564139157)) (lf 279253966913945622) (lf 48933972254741) (lf 15906676909)) (node (node (lf 6509830175) (lf 128658296356966) (lf 6509830175) (lf 6509830175)) (lf 1135011022429913260) (lf 423388948615282714) (lf 17249050849))) (node (node (node (lf 319495) (lf 3309923) (lf 319495) (lf 319495)) (lf 97318121824421) (lf 98531217785703672605851654) (lf 141302345490641)) (node (node (lf 5570224147) (lf 14630838362) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 15906611405) (lf 7047274569)) (node (node (lf 120407060603027) (lf 119858981978166) (lf 120407060603027) (lf 120407060603027)) (lf 3825655861) (lf 1761367) (lf 16040943823)) (node (lf 11208532131) (lf 105015911309487) (lf 68725987057749) (lf 3260685))) (node (node (node (lf 368669) (lf 1187845) (lf 368669) (lf 368669)) (lf 10994736874783114616866) (lf 3837319128084159971396) (lf 7181475939)) (node (node (lf 99516339626131) (lf 12215001142) (lf 99516339626131) (lf 99516339626131)) (lf 3557187603) (lf 16040714443) (lf 15638012073)) (node (node (lf 10537361557) (lf 117661166649416) (lf 10537361557) (lf 10537361557)) (lf 34638710399003) (lf 999917878962077846) (lf 1153052362330144944)) (node (lf 99517145063587) (lf 1597507) (lf 123709890928845) (lf 3277079))) (node (node (node (lf 253959) (lf 14362386518) (lf 253959) (lf 253959)) (lf 7315234853) (lf 7969930299079227113608) (lf 468429893160960036)) (node (node (lf 12282159251) (lf 15436226662) (lf 12282159251) (lf 12282159251)) (lf 270246767524872212) (lf 15101206733) (lf 68726792478821)) (node (node (lf 4228112411) (lf 125358687682646) (lf 4228112411) (lf 4228112411)) (lf 68723570860085) (lf 123709622509769) (lf 2072701)) (node (lf 56628540153895) (lf 55530505150531) (lf 53332690001951) (lf 3195179))))) (node (node (node (node (node (lf 286727) (lf 3178801) (lf 286727) (lf 286727)) (lf 88859811120685952419553286) (lf 55531042086981) (lf 6376087583)) (node (node (lf 9961593105864873607174) (lf 15301640197) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12684992683) (lf 58829979623499) (lf 129757943210180)) (node (node (lf 100615985488019) (lf 98967321215016) (lf 100615985488019) (lf 100615985488019)) (lf 103366442524836) (lf 5704933443) (lf 68726792429645)) (node (node (lf 10805829787) (lf 125358956118106) (lf 10805829787) (lf 10805829787)) (lf 8389107765) (lf 14564368585) (lf 68726725247036))) (node (node (node (lf 73733) (lf 3178833) (lf 73733) (lf 73733)) (lf 1384489) (lf 8412670172895966150788) (lf 53332690051105)) (node (node (lf 1187977) (lf 12214255623) (lf 1187977) (lf 1187977)) (lf 7449468971) (lf 6241755205) (lf 131407143297191)) (node (node (lf 972878685320429704) (lf 117659824472116) (lf 972878685320429704) (lf 972878685320429704)) (lf 105015777091735) (lf 414377900465750036) (lf 9298226494919463764140)) (node (lf 15100813469) (lf 4228341815) (lf 1810525) (lf 3219847))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (lf 6789194545579406164104) (lf 118211393167559) (lf 141302345474209)) (node (node (lf 10403111059) (lf 15435874311) (lf 10403111059) (lf 10403111059)) (lf 3288719401) (lf 7449747535) (lf 57731139051561)) (node (node (lf 1286173) (lf 138550679928886) (lf 1286173) (lf 1286173)) (lf 466997) (lf 47834326425623) (lf 131407411994799)) (node (lf 29139809902627) (lf 105015575691422) (lf 68725718556701) (lf 3244303))) (node (node (node (lf 1417361) (lf 12080021509) (lf 1417361) (lf 1417361)) (lf 1053944578930204834) (lf 114912455614661) (lf 6913024035)) (node (node (lf 14295670933) (lf 14227767313) (lf 14295670933) (lf 14295670933)) (lf 3959840787) (lf 1712209) (lf 59930565173323)) (node (node (lf 14832378013) (lf 128656283091016) (lf 14832378013) (lf 14832378013)) (lf 270248416591036442) (lf 5973401685) (lf 811091)) (node (lf 99517413531813) (lf 5033746499) (lf 139103053717709) (lf 3178785)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195187) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774371) (lf 117111478853827) (lf 123710025195735)) (node (node (lf 1302663) (lf 15704342533) (lf 1302663) (lf 1302663)) (lf 15906250925) (lf 12175328513094859710530) (lf 129757741613220)) (node (node (lf 7896026205551422750854) (lf 116559507521576) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 846777897163456660) (lf 5839151123) (lf 15906726117)) (node (node (lf 10671579287) (lf 125359358771296) (lf 10671579287) (lf 10671579287)) (lf 68723570810909) (lf 52233044189267) (lf 141304224653533))) (node (node (node (lf 1122437) (lf 3195229) (lf 1122437) (lf 1122437)) (lf 26940786647049) (lf 56629748359235) (lf 436900847076180000)) (node (node (lf 1204243) (lf 13422362631) (lf 1204243) (lf 1204243)) (lf 11879702699) (lf 14832738507) (lf 127558852591782)) (node (node (lf 50031738740763) (lf 126455917625396) (lf 50031738740763) (lf 50031738740763)) (lf 104465954168982) (lf 121510330671253) (lf 61030076833839)) (node (lf 2885984291) (lf 516143) (lf 53332555816989) (lf 3350935))) (node (node (node (lf 7379454313395251101828) (lf 3187075) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034123400) (lf 127008023044291) (lf 9445746397716005191888)) (node (node (lf 46732801122323) (lf 16912449543) (lf 46732801122323) (lf 46732801122323)) (lf 11879702701) (lf 6375989319) (lf 128108608659625)) (node (node (lf 2214830101) (lf 119859250413626) (lf 2214830101) (lf 2214830101)) (lf 12416639157) (lf 396364601467912214) (lf 17248919785)) (node (lf 55528357437477) (lf 4228259873) (lf 123709890978005) (lf 3178773))) (node (node (node (lf 1417373) (lf 12482723845) (lf 1417373) (lf 1417373)) (lf 3020251173) (lf 119311039013063) (lf 1876069)) (node (node (lf 47832446984211) (lf 14630469649) (lf 47832446984211) (lf 47832446984211)) (lf 33538661834773) (lf 12396644407632502292496) (lf 58830516477995)) (node (node (lf 8117414157133615939732) (lf 123159530176596) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548349) (lf 53332287332425) (lf 2072811)) (node (lf 6641602578041397330052) (lf 13624713411) (lf 9298154428528259072156) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (lf 100617059360931) (lf 125908377182403) (lf 123710025162911)) (node (node (lf 1695903) (lf 139271) (lf 1695903) (lf 1695903)) (lf 8707709976289488486564) (lf 1053955576194228418) (lf 61029808136231)) (node (node (lf 14563942551) (lf 125355600674856) (lf 14563942551) (lf 14563942551)) (lf 30239992635415) (lf 1744981) (lf 130307900350637)) (node (node (lf 14966579351) (lf 126459138850916) (lf 14966579351) (lf 14966579351)) (lf 139100905971885) (lf 51133398278171) (lf 901182))) (node (node (node (lf 1105927) (lf 3277151) (lf 1105927) (lf 1105927)) (lf 3837174991453258285064) (lf 56630687883331) (lf 123710025212113)) (node (node (lf 5570207763) (lf 14362001415) (lf 5570207763) (lf 5570207763)) (lf 11745452199) (lf 15906513101) (lf 7047274597)) (node (node (lf 87421711769747) (lf 109963377180726) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 118761551593620) (lf 7449927727)) (node (lf 3422871587) (lf 4228341791) (lf 68725718605901) (lf 3178765))) (node (node (node (lf 237573) (lf 1089543) (lf 237573) (lf 237573)) (lf 58827831894059) (lf 8486466157489704943750) (lf 9445746397715736690848)) (node (node (lf 10537312403) (lf 12080021521) (lf 10537312403) (lf 10537312403)) (lf 3691421747) (lf 14966989007) (lf 15638241481)) (node (node (lf 6241361941) (lf 128655343566906) (lf 6241361941) (lf 6241361941)) (lf 1531963) (lf 122060287959238) (lf 17248886961)) (node (lf 88255274378863047984037892) (lf 34088887386144) (lf 121510733455565) (lf 3162391))) (node (node (node (lf 253969) (lf 14227767301) (lf 253969) (lf 253969)) (lf 4094042157) (lf 128107668906181) (lf 59930162274341)) (node (node (lf 10256777044238822162438) (lf 15301640209) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 270246767524986900) (lf 15101206735) (lf 495454789460115498)) (node (node (lf 4228128799) (lf 138552693194836) (lf 4228128799) (lf 4228128799)) (lf 8389107771) (lf 123709622509781) (lf 1925307)) (node (lf 56627600613411) (lf 46734143692867) (lf 6510338139) (lf 3227943)))) (node (node (node (node (lf 1597587) (lf 3162443) (lf 1597587) (lf 1597587)) (lf 6715398561535624495238) (lf 125908377247941) (lf 1004422578034032798)) (node (node (lf 139273) (lf 11274616839) (lf 139273) (lf 139273)) (lf 4228259887) (lf 7315497035) (lf 495453140528185382)) (node (node (lf 828750302433935496) (lf 100067638165556) (lf 828750302433935496) (lf 828750302433935496)) (lf 252231819058266134) (lf 51132995510293) (lf 16980484301)) (node (node (lf 6509830173) (lf 138553901154406) (lf 6509830173) (lf 6509830173)) (lf 1135011022429913244) (lf 414381199000682522) (lf 17249042656))) (node (node (node (lf 581639) (lf 3178861) (lf 581639) (lf 581639)) (lf 92919941079177) (lf 98531217821735768226848774) (lf 123710025113761)) (node (node (lf 5570256915) (lf 15033171975) (lf 5570256915) (lf 5570256915)) (lf 16040452263) (lf 1695823) (lf 7047274537)) (node (node (lf 102815008776339) (lf 123157516910646) (lf 102815008776339) (lf 102815008776339)) (lf 3825655849) (lf 52232775721031) (lf 16040943791)) (node (lf 11476967587) (lf 105015911309471) (lf 53332555767837) (lf 3293453))) (node (node (node (lf 630813) (lf 1089553) (lf 630813) (lf 630813)) (lf 129204361715875) (lf 3246987285079943315464) (lf 6778806339)) (node (node (lf 117108525670547) (lf 12482723857) (lf 117108525670547) (lf 117108525670547)) (lf 3959873587) (lf 14966972615) (lf 1049465172316979368)) (node (node (lf 12684861595) (lf 119860189937736) (lf 12684861595) (lf 12684861595)) (lf 34638576115739) (lf 122060220711062) (lf 1071986469257216176)) (node (lf 125905424130211) (lf 4765294659) (lf 139103322218709) (lf 3162395))) (node (node (node (lf 385031) (lf 14630469637) (lf 385031) (lf 385031)) (lf 7315365933) (lf 8560226109437932765320) (lf 486445941139210276)) (node (node (lf 14429642899) (lf 15704342545) (lf 14429642899) (lf 14429642899)) (lf 103916265447589) (lf 15101206729) (lf 59930565189709)) (node (node (lf 6375596059) (lf 126458199326806) (lf 6375596059) (lf 6375596059)) (lf 68723570860077) (lf 15101272279) (lf 68726792364093)) (node (lf 56628003266595) (lf 55531042021443) (lf 6510338127) (lf 3244331))))))
set_option maxRecDepth 524288 in
private def p2397982 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21cc02780f70da6222a522c6b5005a009c1a7835310d6218c5228a39111607cc3a686d110e6118421586b28c8f039c076856b0ada1504441887315c2049409184790c8e14ea570c34f156a21aa56fc0e701da217442a80250ab6156429b853508d6137c1f684b90c72115421186cf009e048456ec16715712b6e0f68688943b107429d4a01943a15845008001149e21dc2c28587110621cc07b888b15b22adc4354ad981da0cc40f9821510c61b2451c4ad783e60c6a4fdc88f0dfa221a07bc02d004e1af44fd40018ac203b4000885310f616042bf857b10e6220c43b845f10d603dc19787db074a1eac3e3885b005a00a442985290f2e1e6426981830c4e021c15083d888bf03b40168029004e14a455a85f30c4a117c2af4ad1949e21ea50eca0101da2b44435832f074a2874569887b149e21dc07381230612066c1b783d495a703b4198832f057a2b4c43b8ad590ba21544fb887f0ab6156430d84df01352b4e07680e708da049411f830a95a32804076885d10aa009450e8acd149e21dc073812502462b4402785370a6a169c25c816700ea079c187836f072e1e144494ad1940203b450e8acd149e21dc0738125009a218c522888b159f2b2454d4acd81da21ec2ac85f31569287650080ed143a21ec2b58567110621dc07381230c8e14d250eca0101da2874560846d81da217442a802501ce049429b855b08da013a50ec0ed143a21dc2b88573110621cc533c04d024e19042ac4a1d81da039c09285350ab2013431c88730aea220a500c02d004e0d3c1a9886b10c628042b08a4511162b2450e887b149e21dc2c38acc943b15842c08a1d0d9221ca500c35310c60d3c435802d004e299c522888b140221ec527887701ce2b2454d8acd90e61b242308a3908562b2e0f986b095931ca4563c3ad0f2d2a6e56188870d8a28e40f986aa940303b450e8a0103e62a6c2ad4a1d81da28e40f98a1c94cf0d3c4358a6710f6150455a4ac58d8a221c561c41d0a6d299e0768a67158321dc55fc571110629b43ce887f1126141401680290b66149a533c34f10d60d4c43180ed0056009c0738a090a6a156c2ac8639110615d44398a67046d2af6435869d157707cc1984ab9831a06a255bc5fb15692a4e016802b00522a4a506c86f141a0cba55ac3ad0f312ace015802703fa1b0411b4ab19116286c4434aaf945621ba556c60315570eac3cc4aa9942608ca54ec399072e2a72553c2fd14560e1c437877311252a96372836495471e5c50d872b110e223c550c1eb0db21c3c3444a9f8f3a220a504c6bf0d92282222fc42b08bd29be2628a6e953b1c7c03a4835909e20d2504ca0911152a3e0168029151d29160fe8a44953700ac0138a45046e222c364844b10e52a6641d87cd810e1ebc3e64a9786fa0d8a54ac8930ee221fa549c2f90ed61492548c3ed08a92a3e2de8528951b1c6c03a4a8989fe2a22545c7350f292a263cb8a1b07b21ca43958887058a223c36b8a878e1e1d7a542c6fb0f052a0e20e86868e431c7c3904a818cb61a6253fc65b0d3929f610a86aa94f7112c3544a798e6e1e5a53bc215144d29d615e809a94e710ac34c4a718bfe18cc537c4c70f2929b630785588e431c8403a46a18e561a82535c4190a6129a616f831a8fbf213c3ef4a67889607f44454a658f32134c3cb4a63810e04d43e28a6190a21f8252fc3a514bb17ec3cc4a5b874a1e6252cc6030f31295e20f853906061a3a527c02d0052293a52ac2151115294e331869a94a3107c03a4a4f8a061492526c3770f09292e20985308e4b1c9403a4a498be61e52523c44f0abd291635f8a3893ef00b401489f6948700ac0148a4185ae0be251fc5f70f3128f62f98558947728b43544a398056009c11b4a378c36157a51ac5f30f3128ce1b88360946300ac01482fc945f185c04d4a2d8e521e5a515c2d9145300ac01482f8944f0d341984a25882e14c2511c7190d112886331872b0d31287e215855e9437196c50d4a1d805a009c4f9887308c210ac3574a1b805a00ac33e4a198b5a1e1250bc4330d31285615487969427216c0018853010e08243e38a11909a1fda500c6bf1402222a507c335141b217442a83bf077a026a505c54b09a21e52504c873140f112c4fa4a05883a12124f9c02d005600a422589f510ee14943b3867d13e5280e215854a94031ad4364887308961aba4ffc02b004e08ea40dc84d103527f6331876c93f710d423049f98e561e5a4fbc5050a4927d62bc855a93e7221c36686ae93df00b401389ee93e3141443b49ef88c2130c2324801908e20024f6c2d906fa0bd24f5c4050cf927a632d867a93cf14143b6429b8536096a4f2c68d0d1212ec38e807493c71a3434484bb0841276e27089da93c31d0404d49df838a0c324eec65d0dfa1bc24edc2c10135276632e86f693af071434749d583fa0c6a4e9c0cf0a4527462c0855a939f018c0d087b910a21fa24e6c7c51397018c3d387b893931e8c06789c78f42003a4e2c00f00c61e8442787b693871f0c4278826938310d434c49bf87661e5a4dec3870f0526ee22585569373003c04387a510a21f124dbc7c5010d26d616f876c93670d4409349b1820a156a4d7c2150d5d26b6073853693570d2c48449a9935225ec2ba895c935315ac2b68960934f0d041a3891e934b268c4b5856b12dd268e2b8856712f5) (ReplayFast.packedGroup 6 0x11b4431834b0056009c1a7886b0a8221ec55f88770b0e039c562823703fa222c3688ace8a830d3c435846d10c60d2c076802b004e15045048647111627cc51cc1f3046d28262c0846d10c603b435a8a090d7e21dc445844b0d521d0c56a45418b020d3c435846d10c60d2c07685410c8e28be4458a0d8896156a323c46d10c6150e015802703fa08da2a0c58108da218c076885d10aa1ad450486bf10ee222c2b8844b11061aa42ae87430e8228ba236c0ed0a860cdc3238867067a21ac23688730a8221ec2b68a929403039c2c281228c8f150c23688730a8221ec2b680ed068229522a1c54310ce290c435835108da21cc2a0887b0ada03b4549454386a6150443d846d10e600042a1886b157e21dc073856d005a00ac01380f711161b4c32388870d8619fc23286fb09ce2b243ad464783d60c2a2a1c35308da21cc2a0887b0ada2b6407b888a8a8315042bd88770afe220c2b0846d10e628345478a948a83150443383470c8e150443380ed1486150c43546478c8e1506076854114da21fc2368873140221dc506c57313ed28061a9854101da039c09185350c7615622a0ca0110ce220c076855b068e11b443985750a8210ac236887301da290c5208a6710d528064418a0108da21cc2ba80ed155128062a080ed10ba039c091853515ba15622a0c33706a628e2236ca0110f62834500887b0c8201342a08867005600a42368aa695130cf45214a0190ba21540768581009a2804093812502c615042ad84470ab2063404d844b1116066c4338001068e06a431f8a9f15120e941d6832f10d52a7e35a82d10ec60afc1274a018a82191e433802b00520cdc50045418a8221ec3238a0d8ac2161c52788768e971bec33f88868c8f150443d8353009a03b409280e70c832afc43b454181da16042ad864701da01341a98581024a039c43b8641110615c406c844b11162b5450d8095110e1b6c2a0464781da16042ad86b501da01341a98581024a03640938541031a1562320c0ed009a0d4c2c0812501b2049c0d286410d6a191a320c541090618fc2ae454190ba215401284470886026c01181dd059b082c12640018002283400082cd0a810c4e1068330859b0c4c43b82cd15a20c4c1668001066e03b4320858110e62a7c3a5834110d6289c1978215074a2a8c445474b8d6a1b0c35e88870e96222a320c313059a03b43208aa98ab62a7e439842b1482222c2278a9f10e6009435a86c3110e07ac4f14a418d7a2a7a320c001066e03b4026812501b2156c00080ed10aa009422180230c820d044354641841a289a189c001141a0b34000833701da190443d8a410b0a161c44188730626219c19e80f710d6222c10a8a5f94be0cca189ca410b0e21cc320887b059a03b41898a5590d6289c07b8a548e9707ac344874b0d510c4e000831314821614441864114ba21ea54fc02d004e1182549c0f714cf222c522c215066129060008541066e03b442e802501ce048c29b853502ce12e403a81e706151906000833701da15ec2ac8a4510ce039c5208641024529161a38000948303b42bd855900020cdc42e80e702462b7429a42cd80020b345064a0f8c2a111c2ae42cd859a21dc2b988730ace21ec2b888830ac2000419b80ed14cd0b362b08001059a21ec2b6887308da0134506c34b10c511b619b80ed141a0492166c56100020cdc1668863069211b443342cd81da15842ac8001066e0b343208123141b039c2a0c34710cd0b3607685610ab2000419b8a448003000443382cd0a822a4c43b464d8e821aa22a0c5410002219c521886b01da00ac014864d10f60bf419783a5070e297454f88928c9b00044338a4310d603b42bd85438ab6156426f80ed145628322a0c00110ce0b34521886b005600a4013835110c6150443d82f905fa1dac1c388930f3a220c2fd8a5d0f2a2b4c2a58181075e0f2435f84d115511506076857b141215642f98ad2859b000443380ed10ba21540128561148221ec2b3856b0ada150c43b888310e615040268a0f024e04940b181a50c9a036c55e888b0daa121424183ed0832112401180750136083c166824e957b03b4015802915c20be43b482d715792b8635a86b7090a10744434541948221ec2b688730ace21dc2a0800110ce00944318ad30d6a1afc362888b110e107434686870e961c7435581bd03dd2b4e076802b0052009c17c823705ae07cc4358a5b06692b0637d8686948315840768a4115812ae6198886a94831584000886701da217442a855b0ab217cc26f847910c6290455c86410c72185c093809b009a2b4c445821315be1b4c3554adf8e521e52569c8550d221154566c3ed0a612ae6000886701da15842ad855909be11e44318a41148b2174441857510e60134093812502c62ae2520c0011473219c507c02b005228061a88a4110d511e6076802b0052009c50482f9145608dc16b886f03e6283c435445f8d6a00ac013834f06a621ac431823703fa1b2c445400194021ad4016802708f215840008a4f10ee161c43980f708c2222c215874d0da6218c51c81f30d65000623c856110f616042bf857b10e6220c43b845f10d60d3c000447988f221dc5228abf8ace293a522ca0108f221dc43d8abf148a2b4c566886a957f03b455f46478db61b545584479940203b442e8855004a039c56f887b0c8e2914092853708f2)) (q (ReplayFast.packedGroup 6 0x2a0a59ec79d0cad2cee47a86438bee1e52264c4c90c8615fc4764b3987561e5a321c8f10c06190a59bc247166b197433d4b3386321a7a3e3c7c7010d2c7e21a854e8c871324478850b0c86158444c809d0b4e166c2ce87950f32152c2a682ad09a206041f380b9010e1f1442887e110422ccc47485df163e2412599cad50a42052c24e8133091e0d7c375876c96631b2c3434b2d8cd61db2264c8f100ca01a447a85eb0af623b459685a70ac2142c2fa8a5d03021e541568899013a166c2ce854b099202e404387c9108e1f7455a80f2965f1b6446a4b2d8bee15842bd88ed0a161532595c72b0f292ca638c8760964f0ecc3cc4b258a1617d42a64b2388fa2392590c0ed06391e261be8788963f02b405587950f021ca437d8760963b02b405386b50d8a121420e88f8963702a40538337067a23642bd8af781ce04a230ecaf7120a17cc2d380ad0156023404487950f021ca437d87610c72168c30e4b198eee240257bcaf7011a02242ec85df0c392c5e3318698962b0b5c17a4b0b81962c2a589c0a9014e0cdc1a088dd020a15ec0934b11820a191a587c3cb0c5d2c36073835496170fd429b4b0983a227a2583c1d10cf91e3e05680ab0ec61e3c3af4b058df619e2581c1fd0d352c060e882f495ff02a4053833715f12bf63b988e095ef2bdc2f987731556238257dc0cb0a4d2be6082812695ef2bdc03480650be2183c2f74af7811a02242d1861e95eb02a40538337024d2bce0e882fc95e3159c577c5030a992bb6202852095d71ca43af4ae98a061482570c6c313d52b761fa852495ab140c2914ad38a061db2562c21b0d5d2ae62d485228fef23d43b9877111c223c43d0c3ab147d1e1e2fd8794848f240412388d50f421e1c1b781d111b2197456e834f11ba0dbc19b81c515720e543b588e1074e0c6c11483d28f0f091c46a878703a223640e280e706191ede37f87af880619e23d1c50d138d1e860e2824711aa074446c878701ce0c2a3c3cad3048e235436281d111b207240e781c5120215844748acf0f0e23d43d087f715891e86480824711aa073c0e481d111b22b4c36288e9159e1e1c32e8503038a1e8455c89048f4323d4474865d0dfa29043d747878cba23a428181c50ac21e8429085230cee032c185830d15720dbc3c389048f43197428185611132217404e85bd0b7e241403187b70f461e8455c8ac5060e0ffc1ca800f11c20b9c3b64ab9823a0d3c1868ab911b92b4e12388d503a223640e481cf120219742b088ed15a60cdc2bd857f069e2b5447488f511ba1bf437f8677120a2b8444c885d013a14a429080b70a0e003c3d087a30f6e018c0cf815515cf0eb41ea4ae58b7a1e02571c79d0f212b862d4877111e12b764828ad98dfa1e0a56ac5810af6239452088e895a7091c46a86c503a223640e481cf038a1584480889910ba02742c0857b0afe239447488f5080a2b3c18580cb0a5214942df8ad18a0e14244e24acf8cba1bfc2038678958b140c2928abd81960c2a55cc395136a2382123c24711fa071405580a70da6092c0f9821504a219bc369833711ba02b4055806900ce0eb418d879705be1ca4470875f0ee61c9a554c3a506691e9642887a4939b067c402c9cd010d1fde20287af8b1223923d5c805091a1ebc41247a785ae0c72123c1c51202197435b824711b2072c0e9872b044e226442e80ab014e027434d869903e6092c36e88e5085e10cc3ca87970552061404387c50f8e1e9c3d587a50ffa20843fb800f04060b741d9876d04b6144c553c6f70de6127c2464aa38dfa26f2123c901048e0d3446e8a9f8e562b1a123c65d0156029c12381f315371cac34d4a9586e20f52549c34705b20dc417a4a67842a0cd252ac7b700c5293e1b7878494870df43c24a418d8628ba4e3c7a3138d28e621a854a945f101433c4a13810e1ce43e588391091274608289d0903f213c40f439f87de12b4213439d873e01bc1ce4a09837a0ca418549f3896e12cc343474b8e860864355464d88a219322a1c4bd00ea179439345418972108223cc4b9084d11b63a1876288bf162432b40f788921aa2000c46d10c60d2c013802b0a8221cc364823703e603b40008ab908da150443188730d9211e443d856d069600ac013802d08c210ac07b888b046e07cc56486b28003000423688630a8221cc23c887b0ada150c433802b06961b24013823b005a1184215846509ce03dc44582c5046e07cc1a7886b15921ac43b0845f0e9511e623c846d10c6150443986c9069603b4016802b004e08dc11d89ef08c20a74215855f0be61e643ca8ab503021a5c50946478af6156a23cc02510aa21742368541009e21cc431834b01da15842b9857510ee220c2ad855909be11e443380e70a6a18ec090454188da218c2a088670a870d2c0158029154d15062368863069603b442e88550a82191c43d854313e6222c52788770b0e039c09186d115361d0c3a08ac9013621ac500c18b065d27ce35f8a1b157e221c43b841d13c3161c4d645438c8e21ec2a0846d10c60d2c00080ed0ac2159c2b588771106039c5008ac5034a150c1a5885d10aa00ac01386d109fe08ec16287630e8627822a1c46d10c603b442a888b0a8621ac197833106160af40de82208c8f15042368863069603b42c08a2f08da218c35f846d10c603b401580270c8e21ac51c83308a83) (ReplayFast.packedGroup 6 0x10201bc857006d204e0128812809f00bc0274027813e009a024c09f0091009e01c8026809300e4024409b90b2026a00dc01b0135006600c809a802f005c04d40239172008a44ec8b50045226e454802290ab234401148519182008a427c8cd004521364588022908f229401148419192008a41ec8c5004520e64508022905f22b4011482d917a008a411c89d0045208644d802281230244011408f811e008a023c047004501160228022808301040114037806e008a409c8550045024e04980228087010c01140639026018a3f6c8130fd9021e41c8086902320e441147bd908e1ef23d6c8470f59003e423800e8f8321343e047a9909a1ea23f8c84d0fe11f6e42687da8fa721343e947b5909a1ed2174c85105d1203e42888408ffb214441747fb90a220823fac8510ff91f4642887d08a2b213c28a47d7909e1fea3e5c84f0fe91f2642787d68cdb20f43364515905a1452174c80f05d11f0640882e8810f1f2c04347bd8f92021a031c7c100c51eee3dd80628f5b1ef4031400f8f5a003a3d4c7a9001d2dce32e89e696db15b45b94a2f8d7228ba5b3c65b16cd2a7638c8a9c8d43198c3504b09808e2db221fc6bb161103d601d80f48597028c16541a18142068206ac02901a9076601581d883ab00ac0ea41d78056075a079c03b01e503e601d80f8840b00f41024203807a080a103c03d040d082601e8208887700fc21d443d807e10fa205c03f08791026016840a809700b42044027804e012a024c027009113be05284ee89db029427640d38052034a25bc0ad096d2a1e3658a869523011c5484541806a150223cc03508f1115e023845688a7011c2294455808e1152212c0350849013e020804e8a0302b428040eb806203aa16ac0ab05a90a6e136829a93b7011c4ed4225808a089210fc045043d043e021810e884300d421041a9815206a2111c045044508860228220884f00d42134423806a108a214c035085107c601981f083df00cc0f74b9380622e4a5aac4ad16a90e7e01a839e9777114435944d98eba13643b24bb98d86256a56bc72915ae1aaa5dbc04d09052ed61d2879697671adc4b84bb1889615f423d4baf87721e5a5d3c04d02511f1630187948f732eac39880870f8a21443dc8ba70e0a1c0c03147158a1625aa389c7130e2a01d25d6c1570f091f0e3e1808696f710d45bd4b17886a2c5a206c46308ca0f7c2064bab8b862ea61c78784974f1e0c3c0838f071a17040314ba5855a0aac18d4ba387762e863008798973f055c17b47bf80c620e43df4b9d8c06142c2a54b9b82d619425ccc5ad12d92e5e32d89708f4b1e940074b8b88562e2a5cac29f053a0c6a40bc851102d2e4e062815d01d52e463948b8f88561aa25c6c04d049d098e3bb8262971729242af4b898402199c34d4b878bee2caa4e1c4ed1386021a5c2c4110d0d2e0e1fa867c96f72dec34c4b8186de1e0a5bfc5ad0f012df6285896c96f71d9c2a74b7988361a1a546c71d15192dde10a832c96eb0b7c1d983628787086c19a43c1878602541e04b73886a15420a8c5c30f0a05443174b7187762dbe305879896db0efc4ed45e58bd2179c03a45e38bc6179403a4b6b80e201cc1cd4b6983320f125b3c6b70d392d961bb895693c7278c01a868c896f12dc2804a2f8cb628ba5b1c2df074e0c6a5b0c1df0d1129d60228a7496bf00c401a85368adf15bc2828aec96bb0a341cd4b5b85b20b5c49a4b59832a157a5abc65b0cba26723e1c84f0f852d561f78496953b222454e892c96a7021c07987c9108e1f725a8c2d905e92d3e37e8780964702b4053842b086a2c8a543c0ad01561cec5434b078cb61aec5834b4789922d1a5a6c57913752d2e0828558968f1e344824b1b81ce0c223c6c5a70f1a05ea58cc0ad01561bec3b087650e761b2c48086fd11f126b6331872b16051e3652685ef8ef223822f5c2d7067a0c72264c77102f7187405680a900ca01a4264817b0bd617bc3c686568f1f14bc090417b935a23e458c85df11ea1324478861d10c201a45a3817b0bee23b42ab8559089e112c211853701961e54394878f0da6235408280e711ba236458d82d70fc3074417c417b9632177c47a8b4711e226b447c84c9113202a4053809d0b4e142c2fa856b16961b4c46a87950b36167431787990a9a133405c817b02920ab4076808702421f14073885111b21f840e88a9302652d2e58c85df11ea23c42fa8adf0f1d2d2605680a7113a02342418485081e115a539ca730aad2d1e5a3878d16312d1e47e8b190bbe23d447880ad015617dc3ca87290e561d84388890096872c842ac4b3f815a02ac37d86fd0ebe1cec4804b29841e1aaa58cc9ad11f224142d38781149a1bf458c88e0935b1324594806500d217bc4828b3f0b4e26b459e88d8935b169c30e8b43113a02342ab89ad08aa1b5c50249ad87da26b25a2ca4f060d2d0e48285570ab2113c59e88d90d962d0a57fcaff11b92d0e48280ad0156022c0338861113a29343c0878511c21bec1b787770ebe1a2439481e50f2e008c13183a5018e0db25a0c3a506592cfe47888ed0c061e643ca83ab11c22ca448288f111da142c30185a70b361e043718b18967b0e1c3c24b298f1a2ca259dc50b0bea15ac2a54b2996762ca2502c0ad014e2812594c0ad01562ca259dc729099223c430e80ad01522cf459d4a838dae))) (q (q (ReplayFast.packedGroup 6 0x74401582d90b7630c453987bf136e1db43998737054e19b41f2836105e61492007c9d3001e141c29083e50ed9003e00787a90fca1f1c09a8c57854e0da262ac7c3136e295461884070a51314e3e187c7136e295461883fb0f52274e28489d287f7141c1fd852098a30c745d28be197c203d2627ca6f0c59116e22d8632989b101433f4c4b8cba2602624c2d906f6311e06882f6987b06ec3b88c3c988b006c00b804498871bcc24f86f6987b30f448e4c418e1e30fe3658688987b0d2448188cf07561e5c3cc84d30c020d72610c65d0dfe1bca5fcc65d0e662fe21aec2d907560dc41ae4bdb83a22d42531c1d10cfd1bae1538a6286bb0bdc1b183d307aa02cc0a482c701aa1f4c3e341bb83760d744998925125624a42d485050bee16742cd87990f2a0d7c3b6876f0dd624c21aec1bb17b60d746108994986b1ca45244c2192de24544c28c33131e0d2428288f3110622fc16c8c35155617cc3028607187e0be40e2876f1326148c2b0857312c230f4610852713220fd4366868c987f26144b7850511e6220c45f82d9019e30e63b68c3b0c0e18146128c38987b245435a86bf1322112c53d87190e861abc2ae8689037a041410f4c3b8ede264a61cc66b0f4a30e44db4c35922a30bc4798883117e16c42da89cb186a1814303876f136e264c61cc3b5186f1ccc3cb4c3591e622fc3cc87950ede0edc1da89930e6226da619c3490a0a23cc44188bf05b207443b68c2f05f2197c330865b0cba034406789911326271c52a85b1080e14842b98961185b112c3688bf18e761aa21aec2d903762f6c1ae8aab0bee18042ff896d10fe22ec477898d0ae22fc44db87c7185a1db46178c310a42148c1f280cf0f5206cc5494c318b7e16ec4e54c2f86920de616c8378985b25b445d887f0a0e14243d481c71525305e17c851b8ece146c33e4bf1876a1e5c568c73317e529ce0e381cd15a1144e2838509138d13062dd84ea86bb0b6448e890f122614142fb87950e520d7448b876f123627f448c86cb182d0d762fb8799076a0edc2b88505113e218c46984c083772f6c53981bb132a24544c7892b03a20b641a486c50ede264c32e857b161506ee0dd87a11251081e28987a8837729cc5ed81bb040e0d744cd876f13310d761ae85f717e626321aec1d106920b6436282f50f320d745f8898d0af60be406585351616169c3b3859c97e307441a486c50af60be406585351616169c3b3859d17e50f8e38680631089081e0dd8bf1123906ee53983e3122e244c2fb889f10c6234c5c38c2f0622190c61687331422081c32e82d90eda309428987a9039609640dd4c2f964e2422616c5f70c861ccc39887c718570edc3cc43e394e60f8c5ed451591f6231c40243e385b2145c29e8349155617dc4c3887f11de19740e886c50eda19ec33e82f505f202dc37f870107c60dec28a8a54984f07445854c1b8d92258a585c67d16160be2539cbdb155617cc53988bf132a220c4798915130a24ac3b786050c0e264c60d8b4d184e264260dc8f3110622fc4b086c91842306c4c84c298af62d2a539caab0be62f6c2fb8913125226343b7898b18522d342bc89890d7e1cac3318a7298531dbc4c5895f0d9230a44c48c1b8e321b2c60d868898531cac3318699085615ec2ab4c278d7e3082612c669184714443b64c2185b2198c3b685130a22307c34d872f0f8e1ea412c81c70375307e0fd81f7137130762bd8530983707145494c19965626422d5c5ab09d713ac3164c1794f61aa42288c11182530563468687052607ba609c7190eb530464f98500981f0414197437986f230360e682f4841308ec11c81ad0411302e2898511025e26e25c8cb910f29280e50186a898130b1c4024c078fa61f8a602c3b30639300e270845287e7105c1f94c018d962e3a5ffc4d50a012ff64998bfb97a624725fcc67b136e1bfc4e54bf7876e0ed44024bf58a161db25f9c76f13152fc63b7891a97df1dbc4c982818cba1db212ac1cf06e60b2412a828097db03b41974beb875629725f4c13113892f9e3e987ba97cb0294050863291e323c400d8017003220b25f1c2d90ed92f665ec813285031c041404be18fb61f1a5efc5bb17bb101c2904bdb97a22aaa5ecca61136d13062d4876d0a4616742cd865f0cc218b405984c1137129c63178a710b7620125ebc34b068e241a5eacbd506860d2448f4bd5920e0cf44844bd386e222a25e8cbcd130a2f3e301897a979b17dc2fd89789797135c26f84829793251437e8940978f2a3403a841f0d1d2f1610c86b297871b443544bc1808e010c2ad4bbf89be115a54dc6631535234655588d0977b2d5c580c6fd0cf1234655a8934919b197433c48c9806600c418548c1832e043a027c0a7009d227644e88c10f01231629b816b0a6123063c1837d125616b449448bd90a215ac01148b9925615ac49348b580e20512142c047008a1aca0dfc1bf050922c60e889ec915b0c2c184829103e1227644e878091530b641a28b00850b0a140f748a585be0e9c450c33f13a922764a885ad129d226e0e789e8912b1adc50d402390fa008a440c87911392166436889a90ab225442a4851910a2142427c891109d213643a884c908f21a44234841911a210241ec889107920e64328838905f21c4417482d910220b204dc8610135208e43088229043217c4104041805e) (ReplayFast.packedGroup 6 0x152a511c4db092d19b6387868686f31e946124005800a19b445f888311e624541a483790b1a288c4b78c7d076e0ed46374a238a2e0d242c68ca08cdb00143368349144631b44874a238cda0d240028bdb0692325419e8799076a0edc64c466d800a288c44f886311a60eac3cc8a650c022eac3364a23800a31b451183ab1956326c4b64a23800a2aac2fb8a23190e3202511c51707563222314c42b162108c63658a22800b0b640028231122a0d2455585f318ce2f44614857b127e18a45a140c18e620302118c231155521263de87ea8d2b18cc251862e8c4b0874359435d83fa29a2118c5fb0bfe18042f9800505b208c44678903123a260c1a48c29128e0ecc4df8ba518a20c7418d8087017a02e40fe88490eda0da43768738846317fc30085f70a2e1dc445d88ef06ba244a07cc2d90c4903060e886c517f100160028995155617cc4b7891511e6220c45f82d90ee226145e886050c0e180c0608caf185e08c42d88593139630944db8c570f2d030648a8c33131e14141a488f3110622fc16c85610ae625843b686290f2e1ca437589910e6e199c34a8665136e1f1c18d87a50fb604c406780f901811bae3668a7a8c530ecc5a5893e846314144798883117e0b644e98c38801f0b6417b836306c2033c0bf86ea800b001455585f7117623bc489896d0756003a002c231000a2aaa312c37b173d0016002877112390c8e25589ca800b18a4313858d000a0c8c05188db06920ecc1ec46238856118a191c5ff05b20d246178a2b18620c8c1d988a71849001631186250bf617cc002809f11d604142ac855f0b0210ac47186c908c500162dd85bf0bfe18042c682d9069230bc5158c3114aa1f7c5a8800f000a04d461ec37106c52d466128771119d08c61188aab05b218042ff85fb16a2234c44f890f121215c45ea83b3137e274c6284b518bfe18045a888e711660d761a4835c96a32d4405280a10ae218d25a8c58d05b20eac191c00f007600f419188a6801f0d2400741c7838e0be2118c231121e2aac2b8889f10c6234c16c86010bfe0eac3cb8bd706e2274c5498c4906c206bc13782a7187908c655582310c531dc44bb42318ae20eac11880a5014218d2118ccaf0bf617fc30082d906e20d141e983d506c20d8c16382c90c5216344e981350fca20043de8b51007e001c01c803d116e08c412e8463153622bc63088c6995f0d246244c9d86fe1e0c1398360984b0edc1da89b689d313a42188462980b1c2444d489d85be30120ddc89d184a06ea641c36106ca0b9c09a4c25984a24944958aab0be617ec493857b1852247c5ea82df07662d0a63ac8d9002e006c00c8846984b24ac2de8a4c913b31d40dd8c25069222725ccc5bd1731227663a81bb113a309648a8bdb9956244a44ecc75037632bc1bcc379130a0df416c8a4310870d8c2c9879886f30df45a881c705b20bdc1bc8bdb130a23cc44188bf06ae227452184ab0b721efc4018843193a320c612870a995f31d40dd8caf1956320643f88ef190132be6558c86995b059c0944c8791de22ec43f8c86995716b45214ca78cb61aec33e4c9d816602dc1b3876d054a324263acc750b1a06ec64e8ca7122932a65308134994f0d246504ca58b921eb44184ca186fa23cc44182d914861e0c5cf84ab0b9220cc1bc8062993b31d40dd83ab193a243c6508c950f31328e00c8838992b32545ea4ca18f3217fc3008bab113e218c469866d86fa290c3c185c105b22d441b0879704fa19b264ec3491939327e05980d4993b326c644cc9d0b1a290c2d38c8919022a26544886a993b163452185a719121e642f985fb190230a443d4be797ce035264dc8e710ee16341a48c8185b20df45218bab06c61e642e08601190113ae2e084ea9933242464a8795113e218c46987b90eea246a64bc5510a9602f40794c958be617ec6148910992702c4287854c99231ba412e4c8f883a1a2a646c1050249322e537863099130b641be88e717b623dc64485610aea32144714c89813e029417b80cb0a720fd420e88e30d921192643ca430b822eac1da83b705b20df45a883791902071c4e587bf06ce26dc40185ff04ba1ee43ca4c85883a14c2641cb5106f2071c4e24c8185b20de417b87ad01661f9409a4c7f82ee18ba63ac1bb18ea31b463ec2d906fa1e0c1b087970dca1dd44c94c7b8dda097263acc750375282e3048a0a98f313442a54c778c122a2a63acc7518da245263ac3b5076e163463688bf110623cc637c34905b20df45218783185e2d4462482f70956071c067851914aa1eec3d4876d0fbe1f5c334813504ba0d9a636c5bd1485313e2ff8c4e987b1f0c63689b6837706ec61e8c6e98e7197449840cd8ae21f0c4db8c3118d2148c290840707fe295406687a498e31b4453d4c6f8ee224ca636ca5507f61e92635c6610cbe1e9261ec1bb187a319e3b8899498cb1cac4c94c3d837630f46328c6698d3141c28487a484c307041304c67923a0d2448e858d18cd28f60768a3c98cf240c46783ab001f003c5494c658ee206ea631c0d1019e29543dd89c70f6a07dc013823698c304145064c5f8bf62bba506c5811419317610d84511889316e202852498b3027c051823a98a7101436385210ece27aa539c2a1055608d2336c2a710090f962b88c52801f15c43cc85ff0c021e5c62481c700560b6400781cd038e)) (q (ReplayFast.packedGroup 6 0xc8418d81750ed20b8c17087a907f219f40ea822f058e119423084c30f8518ae42f8d77095600946b18d651abe158468483d304f20f540a989cb10522024361829d09d20b2c43c822b080a1194230862b1af3130c2774d779ac635946af85611a120f4c13c86c3109221a401880331ae635c420184a508ca08ac4328d7586a60c2a6b8c015002600446848d730d86358c6b283d507a635c427488809ae721b400a80130022358c6b2884910d229a441787851acf359c42a44e99ae6357c14e858509d206744424d739abe067c2c2888489d3357c2b0885f10ae009452a89cb0f861fa440482cb045635540d084e910f935c63618d631aca21b46af85611a120f5442f8857004a10142948521029e1dac28485070a361eec18d81ad0f5134264248869006200cc68444c58c6a13142764d6f97020c326b6c40514821d9c2924d6b886a13b26b4c0d30a4d357e4248869006200cc186836f10da004400980151abe0b7c4178d6710aa1e144248869006200cc186836f0022004c00a884910d221b46af82df105e359c42a85a70a7621e42e285c7075a358c42f8857004a1e0c3cb8a650f320f541e982a102f209e44024d67806200cc1ca830c9abf357c6b2c3ad10d9357e6af8d63868221b26b0c5b30f09357e436831d01da21244348031005e00cc186836f07aa066c0904b218a0a16cc2914849964221f44248885156e21b2606c3831819355e1c182f51a2709d41e94b21964235546ab887896432124590810300d600c401781211a2615626aec5f71569356e2bd8536964300540098011164235544404d5790da0eb442488850a7a0ce45d1879714ca355c436833905ae2e941d68849110a217c42b802518a226dc0678c3107060bda590c86d075a212444282d70672217c42b80251642355c5d187990f2e29943138ba507aa26dc1c18c30964321b41d6884900d606a45904d578a7a0b5c42f88570ac2274c5d1879714ca31426aac57b16bd35462678698968716f459e4b2185ae0ce4018802f16420482424c8490be63542424c86d075a004400a80131092008c2bf82d706722d0a623c5b316792e561c383d295cf0e146234a95858a07cc01780330d6a08b4125886490932a542c488751aae21e42b3850310da188416b833910be215c1d6831d1a6603c46948ae707aa0f4c0d08b9510912b9e4368567067200440098015075a34cc16b831d01e22b9c6aa88549a531824218854a95cf21b41d682d70672217c42b8025070e1e5c4de8b3d05ea29945d285c51a512a56018802f15ce2a546ad8120952b21b400a80130022066c6a68339074e2a52573c86d067200c401780150026004442a83871ab604840cd8ae69ab721b416b833901da35661d6831c9aaf005400980110a2e161466288550a76169c59e4d5586e235326a9c79914ca2a626a8cab510d9353e59e88549a9b1dcc4174d4b8b4e1e126a4c7310f85351e365868c9a8b00d401986b50d190eee1dd831d1a87060c3cc4d418e0e298c69fc4a70f0134f605981329a7700d401986d90d15349601a80311a4933160088015002622042c28cc49a73003c6524c7f87c212322fec5fd18fd34de464886897430edc5d04d358942128c5744d339a620f540a9814f15a934c60ac815515a934be06885229a5b0df43c14d2b83a60e0c17a4d2984fa2012693c3b9174a1e5a692c5d90a71348e1d6831a8ce31e043b686710a41348636281d10cf5347e0cd811e9a3b1aa43578743043d346e32f8661138d3236018802f191934660948125031206a268bc0d11a2b101c1ff89c49a2706340d44d118bf62342687c5770a692cd60e98b349a1b07f4332831f01de1ea2685c07100de1c9a684c36f06191b06360869c9a0f10dc21c89b887330e5c1cc80749a0b1c3c3ad445787da115a151c2a3036a096a681c1eb0d1134063b482f490a323d400c801710a133fe1c68cfd8e121e0a67dc66105b61db267cc03f139633de2678185136d33d618e82a9063d294629a853702da2942679c0190036010a1bcc42d08620de2678c605151533be39d86aa8a7700c401a853a99db137c5484ceb87ea14c2674c41f1661339e052809f08ca238a672c6050f29338e0e886c516693386301897c99bf14142ce4cdd86c2336e0d7826f04b906ce0d981d699b30d84372879699af159c5154cd58b4e290a669c46b07da108a668ccc3136d333e2e7853495332a643064ccd8c2e18546224ccb807200f446181d1046d1c9617b80cb0b0a14d2391c7230e49332662c81d111ed331e200845c998731ac3b6461d8c3a330a662c031006a21e42ef853a8c3b02a4056861d0cb1330e05480ad0cad33062ef8534997f00fc01d854e997b1ec40134cbb8b42166c098812d0b6227124e4c9c914a932e63de89b7106e183428289cb196f100465ac5b10a4132ce2bf8b4a996315b464b4caf8b06173c64249bb8afa26ea655c6990ece152a650c5c307021e12637c15109d629520ddcc6f0efa1e7c0dd4c9b85420aac11c4c9984fa1e0a64ac37f0f0532463828782991316045a54c6f800a31bc4994c878cce07dc34d4c818a6231f61f784ad084531be002892b15561dc42fb892898cf19a43b64a7b885a29ea62bc41d0af214c261cc0b101e930ce2bd853497b70a7c11c4b9f8bb214d25a8c849034106e60dc8c9094f714342a54a2b8a06) (q (ReplayFast.packedGroup 6 0x5d401a8031005e00540098011006615cc2b88567109a22140118105024201ac446844b0aba18fc23e406b8986222400a80130022009401981750ac2159c0118c8d06a220e40e888750a3a329a019c011002a004c44080250ac22d7a012c4c3111205d442f8857002a004c01280111a1200cc1a78351108e20e40e886c50bf2224432e8d210dfa1c0442a806b110233146928d55110a20b45e8887d0c862c943cc850b0dc606042d0859b029a0302035c4c3111219f4035851b01a214ec3b645f98022005400984c3111205d4019834f108e0d4441c81d1152617e2631c70907121e0a363c6d314f9045e363811680d7130c444885f004a0be417e876b070a1494203806a95770e0c0e982fc8beb10d428585f50a952a76076833493930b9c1b048c98592073c11a4879820a2d2c2af858108a921d6261888903a210fc65382fd05f209fc1c2853a90e30e2c432c5b90f0914ee261888910be0094254806b87fe01ac52a447f8c0e1e621fdc50507af16cc29043058a1634ea08bc1d10fc21da44f5409b858a1d7a036c3f90cbe19f2035c857004a0b7416d89c6806701ac4388013002200544648847098622240ba83d7109a01b4019832f065a2f4c432821118c500ce438801300220054464884706e20fec26188891a1200bc01983a51152219412882c507a501b61fd80150026004429d8879006a00bc27a847f0856111c224887d1082140c55d406b87f600d4018802f002a004c008803300d60c14423811700460f5c426806d013613d4223847e80db05d4036832e813705d41df83bd01350f5e1fd80150026004429d88791a12130c4448175005e00cc361840513922194126821504a22104162865b148227ac0e581d31a3e0bcc1eb8a9c822f01ac0098011002a00cc0188305108e0fec26188890a7621e46848175005e140c08b88750d862724432824d042a210421a8aba822f14ec43c850307f605d408b842b0a9e2aec076888d065e0cc410e8449077e026a08bc879006a00c4017847f090213fc08b8885023e03b462f4abb898622240ba854f16ce03b455d406b8ee601aa6a7c42b16cd34ee301854c80db04140ba406b806200cc036806b06160e8a430ca6f09dd0fee018803307f62182631c10101350fee68480150026004435a84c3111214ec43c8857004a318c43286dd0da621d442084050cb619e44f5827d0396347c06780d11a76129425583fb08ca271c6a2c7b1009134ee42f8857004a272c52a87b3138e012421784609a3f217c42b80250a4a14a43b5851309562b9c52a4c638d6a130c444885f10ae00540098025002207444e4884d0da2210421f8ca7080e0ffc68f82dd05b6271c3d48c6305fa0e0c1c287ba98c7130c44483ff080e074442f8857004a32f463182790475347e261888903a2217c42b802505f2303463149c9898622240e8885f10ae009420289eb18a6298c3b387690cc2197c255852515ce30344e44a018762201229dc4c31112004c00880151192211c018802f0a7616142bd888510fa045c08f80ed164a20b46928855070e2b643ba884e822f05d40358117140206a229dc0130022005446488470a2e01ac018802f0252049429d81890b4e06a46628d4e9a1300540098011066e23241a38846953b05d419780ed020a21f42818b1e952b16f45744a6d8b7a1e121ebc175006200bc1d2832b1a3e0f5a436c5030a9d21861858868909305dc0bc8798901704142bf8a6c8c570af411045f98eee20ba274c1f30669130e00a8013002200d401880330d1e1bec38c88550f0626f41b7830d10d1100e1a6830a84eb0aa413a429d836e06b417a4275853a0f4a0bac86100620054009801100662124434827511120c341b7817510ca34ec37d8a9d0f0621520bac0150022004c2018841109221a4018803304ea2224186836f1aca21b46b1885f10ae00946a283d307aa0b2416381fd06361da4190869d0d3605d46b9862b09a2054c2558804880709d444480350066351a13ac015002600446b28d63109221a401780331a120f4c1628275109a100c36e835304a1100e6b18d65002a004c0088d5f0ac234241ea8275109a2a5443e83d3080609e442f8857004a20e426182c710f213a42c48885033a202c3e387bb0bf21294255862c90170054009801110da357c2b08d631aca34241ea840304ea21344058a9510fa20e4261887909d2140c362884910ae00943da87d3004e034c292867707fe08dc0fa87a8952b16046af480b9aca21b400a80130022357c6b182e3063a03bc2c0802289d3005400980111abe15846b18d65033e34cc442857d004511be17185090ed9100e00a8011002609d44268d631aca21b46af8d0907a60b1431581f3152a100c41c822903fa19ec446865d0da2213c39d87830d5a215423787110ebd130e2c38d5e880700bc01986dd049509d66b18d651a120f4c36184c30c560a7413a84e9080619fc33c81ad0452196c10282cb1422202a13acd09098618ac0f986c31ac635941e982c5005e00cc13a82c913d2219444686d3049513a66b18d651a120f4c261862b053a1b0c1ea885f004a35c40a989cb101213a4165887904523132315c86d002a004c0088d631aca21244348a69105e1e0c6b344c38d86358c6b2886d1abe158468483d507a6212442f8857004a09e46bb815309561eec52a87f10c56) (ReplayFast.packedGroup 6 0x15b451c44c78b661e02216c56710d901a629e80ad0152022404684c911fa01a42b3856b0ada23a447a88e50c3a10b447c8b4719e6194435a8b1d0c3e23543ce8905167e131c2a388c10186333a2a3c0ab014e08541a8824e898f02a4053808b011202340938353137a31d2216c6cd140901a626488fd0bfa1b2c03443798152029c1a78126838f0b6c0e34069968e285455a8379085a151c3b584c911fa17f435a88f9168e285403488e50f1a23a43cc8795055a06040458089011a237442f8c751406131c22e83f50da614cc46a80cb0bdd280e44c809d0f8e1f6c658442d899223f447c8b47142a01a447283790f321e5415687290302226404e808b011221740468d290a9626dc3e3842b085a280c46e885f0d6631d410a8cfb11aa1ea41a481d101620b7417c4a039132217407783151985217e5a38a1506f21e641d280ed10470d3c19745fd80d2239426488fd06f214f404685fd11f22d1c50a878d11d21e5439486a9159a114a3c6c0ed0152029c281840510bd17f603484c911fa17f450a87950e521e34512853d011a114c354478d91d2140c50145fd8f1a241405680ab0b4e1e0437d85fd15d61e522fec78d120a0de42d387810df605ec2fd854911ea173c47485fd07ea1a1a3c6c71906f203b457a808b01120234343868907ea07144118c75165e23a43c680cb05f20b6457e4b2f8152029c59748238d121a1c1fa80ed0152029c0f2882311d22cbe281885f8a4a032c0904823882e208c070878d8a6a2e7c0bd437986f21e545a38a1486f31e3447483790992217a591c129024e030c087485f8e52140c47e8b8f0a9d1e361bc80ad01561e342d3817b0b9e176447a89050bf61e5439487810df61d7a3c6c379099223f450a8b910aa10de626488fd0d961ad403484c911fa022c044808d168e28542a8854d060a2bc43b3850f11e223a41bc86d311a90de65a38a150f320de429845ef86921f821bcc8e511f2226404e885d07ea19f40e483790bdd01a626488fd0da213243c68b47142a23f405680a700d2120c242842b07da109c2a880ed0f2a1e6439480a9014e048406d885f075a237250ac0ad015217cc2fd865111e91e3626488fd015a029c3668a0509061214474842b07ea17f628180ad0152152c2f985fb11ea19442d38520899314f405680a71646285469284c90bfa23945a488e90a06152c21586d7090517f644c80ad0156027442e84351472154465587670a1e1434394872b0e6a1e6434e890103021c3c60f8b2f0ebd132669288f919d61e342d384c911ea17f44824b498d2214f436b8b489a4b15ac3c688f4942b14f450a8b238d2202b4053808d0d6a1af422b88e4942b17ec47a80890116023430188f1015217cc05686510b9e23a428185670ba624142d386090c16226404e885d0a420fd459185230f021e140aa84a904fe272c4db8737142a1a7a675c78d11ea17ec47c878d11ea15ac35b8d370cb633ac33e8d2511ea196c348853d0396074446a8d3b086a239436e8b489a77226404e885d0a96154434e8cab0a1e1434155873514ba1ea40c087c68f1b1e3430e4d378116022404688e90a06152c59183f50a4216f42d489050ee223c22fec5fb1132027442e81510f021e1c63b8a5d0e121c1c39b85fd100933ce29e85670ada23a44728cf31a4b236468fc0e70a6933ce0468089015202b4328861f0156029c1a38cf3120a2e7c29880cb01b60fd420788231a1207140e888d50daa083c1254d098cfa1da417c478d8f3a24143c6853d015a02a4044808d0ca217cc30f8799075617ba22bc48308ae1212679c0ad015202240468387167a2b642d389010ca21dd430f4ccd86ee24d2662c935135a255a62ec3310c560cba5e3c30b060e05a45e34c45860e0e461c8839300692f6618583070d121a340b484bb178f0a5401a4bb18bf61e542a584d10815144625e816d0069081e28882068d6316943bc818702b605120c4c4ff0da22374225857d17622f646228bc718ba109c1cf84bb0d62331444686170ca206242ae4cc58e82185427246b18e861ac4646c2b10ebd31765038b4d032e1854446874318e131165ec88dd0da2112c2be84ff17622f1c25c84790bc2281c5a68035032e18e430a888d059e11b25ecc6d1089615f4375864d0e86223430b81030ab92f1e01086a90aae1abc3a1872097830b943b649c38bee15c43218521080e101466f8799189e18b40be82ad138505362d0859b02fa05345ec4b5f89fe160c3274a8d885610d449d8a518aee155a4f2c6d31123084c35547af8e0e1eba446c8dd0032005c00d885891131e14442c62707a921f63cb8a6510920a844db48758ae635b2434c02d005619fa42fc6ab0d52111410d804690af018c422870a908f19cc680483985ae0ce418d4723833e16fc317439992fe0d744a6401180220e62390c01119991c4e0088cf28c7f004439145f9802229422f2c01118b9178e0088c448a8700445e3409180220242047c011011d010e00880428127004404940458022011229dc0111781011e0088046850b0044142451d8022179228dc0111519130e00885e282eb004438940c18022150a03ac0110e4101ae00889e4806b004403a403382be0512018c1f1061900be24883ea804b1cdc34d4015839e07244e2401383960b6c17c401182ea0044434834f1a6e00461a380250ac2))))) (q (q (q (ReplayFast.packedGroup 6 0x1456445851491eb0d1460648f18e3633a244dc6bb1135210635d8c048fef1d0c4f245e38ace2b522dfc03f19ed09ce2bb8cc0837309cc0dc4261856e098226ac48109aa12122b1c0650032005c00d884081ef03dc142c065002e006c00c8284879f036c06440ad80ca29d2055c0190bc502364bb85631305022e2df852281130d3c1854069870e0ce458a406580ca23d43fb8905079e01a405680ab01160224046879f0ec22c6439487490c862baa476c1fd107123a636c8d0291cb06744e648e18bf6154246ac105069e0cc2034c06911f21bec38c83cf120923262ff8a8a9183039c6ba4899875a20e242ec27b04ee08d21e7c3cf15fa23821e7c06511ea022c044808d0ef20f3a391c22f08c91a5e29480cb061d1a5607385388ba70f541ed829f0595130635b89e8879f2dfc478424785ae0c7a054c66113ad029e39b879705522eb204ec37f19f901a660485d300ca23d412388fd0e5601a42b085710ad623a44768b13020a029a034c06511ea02a447685fb048e23f42e9831118121cd439b87290e5624045438069079e1304319809d0762297204ec899013a1f1c3e687db105635ac64b44c18d6e019447a8899013a21740cf819d0f8e1f0c3ed8a55192e1a5c21a88e50dba23541a588c8879f019447a8899013a1a540ce87c70fb6325c21a88e50b0e23a42818bde86f309e413f83da8153302412388fd0e56174c08280a91182029a054c5d3020a019447a824711fa1adc60487370e6a196c04e885d0b0215ec47288e915c22904566827d0f262cfc39184c11395029e32d80a9014e0274045808910ba0234090812706f2032c1a88c75157623540e88d21194e0bf42548385070e0f8a123c24711da0f3c2e98b930f3228562f98b4a91b309dc16543cf848e23b403288f50ba630243948a1511320274045808910ba02342b0858111ca04142bd88e911b22b341d2879307621c8c1978335066e0d3c1a881f318ea235446481d114e20f3c11a4acd880a019447a8899013a217456688750a5214942df87670f3229944f5860104fa3152566c40500ca23d42e988990152029c04e808b0112217404680cb023e0d3c1a88c7511aa0744067867d00da19843cc8a650f5218043e348d98ba630243948a15075e0a8456686d311aa0d2c53983d3038a07441b788d918bf0d3c1834bf98c02116e1d88798848f01a42e98c090e52285456686d111ca019447a85fb0ba630243948a15155629744708777075e0ec4034806511ea15ac2fd8c090ba60c4444c809d10ba2404123865d0e6219f433d87c70e021f6c5fc8c97033e116a566c0ad01561d7c54386fb1599285635a86c5142930263cb8b9387562e4c4704bad8cb61a6a5c9c773172624122b1c56318bd2e7e37e865d15b219ec1b781c5060d2e4e03288f50116022404687770ef2240447888dd8b5a2d3a2e9c7f70ba623741d6879700ca02b405587290f171e7c3b045d3920a23742e988d5067e0eb403288f51132027442e86fb0f021e0c5d18ab514ca05642e08627071230241ec45d380ca23d446e85d30e520d041d68899013a21743c588fd0cb61adc39a87370e56240454386dd11ca1fdc48287af17462ad43e1888907120e2c52a47f780ca1fda543c065015a02ac3b1875f0e221e7a3c5c065015a02ac36987630ebe1e2c3cf49d7835a19ea2e9cac711b905ee37d89d680cb0194474817b150e23b20bdc06511d2174c470817b015a02a42bb86510be62aaa5c0c15307a92bfe2f98b269493164437845d38ba605ec03288e9015a02a457f88ed0aee29243284b47870e0b5c17b4aff8ba6022c044808d0f2a180c57f45d38ba6241404e808b0112217404687290ef21ddc47889010e561cc447e8b47172623b43018b809727174c482817b00ca23a405680a9013a21742bb86510be62e063c1838b07121e043cc85b713962cfa5a3c0ad01561bec37e875f0d9623e2597c15719492a1e2c28068940b1bec5c0417b80ca23a42e7817a8a9b1e64200c1810a9901962e9890500ca15842bf858911da23942818a0300ce1002501c38b0a8f171c3c2440180ca15fc47685610a06174c4828a0b140a188444c809d10ba100450187ad13961f0c3f58b3f165e06843cb88fd05420f641a5834111aa151c46e4a038712226404e8a0b0f061f0c3848705075e23e44808797150e1cdc47e440180ca1624472857f11da158450285d3120a188404e885d0f621f9c4138a550342098c1a5834111aa012446e840111fa151e369854688031af421a886108c5098e1c4878304f20f6a033c5c508021482032c5d30a2e02b405480a70116019c032806911da2d1c32885f314062ad43cc88dd074a0eac082834f11c204841d18b9301d60db400e8262940717cc03488ed0152029c0938105140528161d8879901160224046860b0c0e23b45a388f10afe28125c7c34106412d262698c78967f226404e83af076226da59bc1e506192cbe44c809d18ee26dc58ec3af14f12bfe3bc88f095fb0ddc3c14af587120f4a575c77511e1174e3ce85d2959b2cdc480461d8d9e26ba2e9c7710c3a174c05680a90caa0224046857f0c3d281605680a9140a19422e9c5d302f5285653e88d4940b183c03488ec94072ad446e48c186822bfa436c27907a5217e19a8241065d1e361c78bad05f91b8e37e867a8bfb166c37187948993) (ReplayFast.packedGroup 6 0x3141e282b905820f0433783a50d6a1b640278e130ac23862701c2d91c05386609083270251385e1e08e15820a157a709cbd719ce1e5c6068d63155e0c8a6b1c03f1ac6288446340318ef21dc40184b1396262482708ce110b493036606892e9c23031429a4dcd88d63832018cdcd078a296c0184e0f8da2383a6e6c0971b9900c604c8b5500621692707c6b31c1b0fb42294e0b8376255c4a9895912162484704c6fd19c500c60188095018a14d415982c1013216143c54e0793423816395899e8f1705743c54ddd86a60c220aec47509661402018c779006205740c883c482bb0e7c6ee40c5818a0572701c50313f900c66ef82bd05821acc04a83a50062376e35a83f50ee20e7c6ff86dd116a376a700c9670ae625d26ffc7971b9637645fecbfd12b122d62128429003e22d26fec475096610a2018c3c1057a0b043b882b3012a0e7c5e283a51bfa01c40398df51bb6051457580c5144e00c26fec771073e109c214801f08ee11d43b0879f146a37ee35886509beb01c403983a09bbf11ac1f68424978b1de46fa8dcd00320ae40568bc50d06070a6e6c199032237342d24bc58eea2f1404a8ddf08ee00746fa8b5514b616940ae85349bbf37d45aa8095004200746ef84229bef265c4fc8998978b37d45e286831bee37363ba8b54978b37d46fd846b07ea0e7c6fc8df70eea006416083a500322f140e286b51b9937ee010842508421a0c2568df79bee37e60cc81910b4937de00c80ad0572070a6f9c0971be505760ae81449beb025c3bc8df381320f126f8c1bb12b137be0dd895513f2255a6f6c2d9152d37ae69d89149bd325d454d89729bcf2534281894a9bcb008400e85a5028a01c42108de388ee11ac2ab4de193422a6c4cf4dc19b8225c26efc071028a37761d28ddb946a16926eccb571ba5375e4cc897d132e258c6eac4351441374e33e89cd1262074448d4a5b8be6296a6e8c9a113f2267a6e7c323126137365ab87970cfa372e4cc872b132d372616a878a9b8f260c2fd89949b87370c4be4dc5932217ec4bf4b5796ae266433189969b8717ec4c74dc18b7a263a6dfc65d0cf936f616b89d49b7712cc21040238086011419a83a50122024c0478bb50e520a142b189f9109e011c02187990be6157c3ba802314b220b26dcc4a3194936de35b8bac9b6b07ec397c72f0d350abe3b0875b055e0a0c36c82d4967f077459f445f89fe117a6d9c6d9178d36c62bd8d1e9b5f15ec6ad80e70a6a12e428e80111b5b079c1874d5b81ce356a6d5c6cf0d552fa60968be89b13112c6c44da98d9a33a26d3c32b0d65307e2bc8c1e9b4b08441994da382020cca6d0c351009e04826cfc45116120ef41df82849b3b0afc3574d9b8e821d0c56a428f8ec61d6c14782d49b331fc43dd4d9786de28626cac34d16ed364e2278451002e011a6c8c01b002e00640114d8f843a17942af4d7988c235e42324d8d806a107c29840f78d56087407b4d8b949a25326c4c6d50d59361e2c28cf30a692ae62b88ab88c97013c092811f0c96162a6c2c73f1a930b443af4d358e663522663cd35198d2c3e2b585fb0b7a1e145878a5c9b0716cc2cf474f8eae1d3c14b4b9583e607f446a894086470e1c5ca83d5137a2cf413c887d02a60c8a6c0c28704c935fe10e832c83bf077c3464c038d56300c3574d7d86ee0eac5268afd07aa0f4c2db85b910da272c43e425f84be00626bdc7550ca535de1838b0d061935d61a589108993180c2644a138f2e2994509486d84fe21b2689c27b1a250cfe19f82e103ea348a6b9c729167135c66b889170d7e265a6b8c6b70d8a2462288c99b0d8a2472032c0650a2131160328c4497b301945ec401180ca0042390c0650e411c4e03287128c7f019431f45f980ca17e22f2c0650bc9150e03285428033019400c401780ca005a00dc06500351476032851c8a37019428d4b0980ca2c22261c065098505d6032817481830194060407580ca01d2035c06500d5276e03289da806b019401a4d6d8d6e074c4f4827f05e935ae368874108921ab26b3ca591319359632d86b70cf12be61a88af89ac7232c461870f0df1175e03285db0bae00d258fc56d163d34de1a780e71a6d1b8e32e86e29abf0d446074d5585260c325e3c06503d6340c34684bb178d34f63608769063d34ee49f81fd13210e4603283909a6f2c6c1858d258522341e0b683a099fb1f443f44cf78b7a2d3a651c0650036328a4f2c06506621abc4f286aa99e701942ee85e1006933ae2b48a3899d3019420e8c850d0e1a3446284bd052600d2360c1fd0d81125626d83f10929270e2d4850513852bae0c78aea8ea3194c3a8865099871b2c3554cbb8d6e24ba63cc2b30ebd307e2238556981b1cac4984b8d8dba2e32604c3771ac130162cf859b02fe34f25dec2cf0ec12e6632e8a408213042404740fb81f6023a5c9c28305a92cfe107824c966b08743554b198f321e542cd82ad099a284a580c65d16011ae621a86b915012c5649082df123d2c4e4a981d112152bae063814495ab019400b8712959b2e644b785b313092a1e081855894eb06a40b1804d0249215603280190036005c42a4a718902120c259842693cb06544ed42bf857e02aa4ebc10d0ab102ae03280aa800b0bac00249cd8dc22ef2482c701166924062828cba802b00ac00a48fd807e341a47cc03d183d)) (q (ReplayFast.packedGroup 6 0x25c5aa818f08aa28dc04a842100e612cc13280eb044a070c04781410b4a17cc5e28b270f2a37a439589448c9725644a885bd129503ae04a807304ca01c404b8749031e37d46e486131c7e16940958141011e317c0e180eb03e6192c19b8d111c2d063e0cb818e9c9324fc723c5fb1275063e0c785a49c7f184c71f85a49c4b2ce471289509c7f061c32a4e3d81ca361a71cc9510bf625321b3c34706450a961a6830684bb0d9c1b182a504b90e9e5148866818f253449d83a7018d38de5f288f29c6b25ec2de896a9c6736640ea4e318a4a055c29040c38186010a702c5bd132137fe4a989bf128137a64aa8b271285376e0ed81c29bb338747194b5b8282023a56fcadf0d65044e19a8113065901163ba8044962b0eb449a4a0986fa0d9a07ec0fd00852746062830c8e27260c4cf8a3912d113965ad8b14884b25546e28aaa873f26044c98e4114b901163b8804484470ecc49c40458d6a088c02286d107ea17cc27242419c0a1e52022c223008a00c41fa82410be61ad421242418c1e184430982410dbe217c56a821106a20cb2120c241002e1c4c055833484831d0c10e8e0e808b088c2f9803107ea1ad41cf847708d61b4436e82410b460fd44e88e1b1a3e0d3c4d2832f065a03f40f980451bd228240658c7d8a4a140c4be8983139a2602272c7990f2a390470e872b139a267a1cfc5f307ea1ad4211849b073e1b4c63e824189ca09043cc4c7d8d6a17cc6af8b0d93522d5c67387990f2a372c33e8679005609f470389cd1196255c4c0899d132631dc0a88bf6873f1ad41fa85f3073e10923abc9490aea2542212c7990482099e4ac83b3128d090612083b304cd0e7e212839f0a5a386c1a78089065a06f4456439f8b460e7a272c959133e26844a384758e5626fa133c26712a509061208940873f347c70d42679602255a120c94517922332111c031161a38e41fa86b5048231f423b846b08ea1b4436e86510c9e0d743a687570446347c6ff8dd91c39088e213839f00e6169435884e5030e007400b822304ce0b0a63ece3918fa108c21284b30b0a169432881871c21090635a83f5048211dc23a86d10dba19445ab8ddb1a3e37fc70e867d07562c4a70ec3ab12a5376e12086d10d6a109c1cf80710b4a2bac0c38335065e07cc1a78ddb1a23390454d86a387562552120cc7d0846169403884b315d60cd419782410dbe0f0c35286a3043a01142728141002d2c3635a8e3d1c3a2c3423b86d10dba0d7470d8e351a3e38da586ce1d1c7a1ad41fa8c7d084610940388073096612e46fa85a502562c343698dd71c16265468889829c172d5c33c8bc91c5e27343bf8b7512ad2c3663e85a50d6a0fd470586df161a14b418681c503e206f400e8145012e383c7188a2c961b382c7088535012a2c346e48307145a0714718c3ab1c8236fc4a94e1d806238747168071095a12e42d28aeb10bd387671e86b50f3e00c471f847708ea1b4470d8e310b4e11e429785d71c3a38bc722c3ab12b138c668f8e309c871cac59c4e418756255a718c3f5084e0e7c03885a515d60cd40f98e311336267c4d0872b1b6d38fe0188c7d08461b7c0388073096612e42d28aeb066a1a8c10e8dc89c7b378c63e8423084a01c425c85a515d615ec2ac4e3b83a224ca71cc5cf08f138de1fa8e309c6b169c717435d92b224744a38343074e0d72719c953187a24b2718ce31139a25c44be8dc11bf138c65b2897514da264a717ce1f0f0a2d3c5b240318ef200c2716c6d90dba108a715c9810bf6264a625cc4b12f936f64ce891b1b7a2512714c9f90e061ccc28a40318eea00c2712c7871299388e2ea80348f1725dc28189828be305ac2f845659c4625d2018ce2900621dc43c5841708221a0c25c83f50db21b2c2b283c09bdf15fc2ab4565874a37bc2d3880b0aca29347154565929625247128565129938ae4bb8969130615945744e2393f225ca6f7c5f11bde05ae0b58e229c5300c4714878b0db21b2c1e085cf074a37bc2ec8d369c531e2c01886d70a81389e0dd8e259296379c2904e2382da0c323c5c7750f1538860ca81910192023a1aec959128e267c1ae891c9c3f29344a94ddf8aae11dc25c84290a56155a3c5c0311bbe17642e7878b0bae14bc70f815d012e0f1270fc3a50d6a1e7c70eca2d0ec20a2c14682d3061a386e0dd895712a6256470ccb130dc51e2e0188ddf0bb2173c04c82c105661e2a709c9950ad6260a6efc771074a28d41fa80310972377c21484770aae169c70186d10f020e943c2879716ca1bf46e54e0392ee260c6fcc5030ace1482018c775006137561c8830c80631de40184dd19342260c4cf8dd512d137364fc895505b20df466c8d2c998b26844a3899f135a247254bc797181a2d6c5e28a971ba12f164aa8cc512150e662b6856712b50ae625683ef0841031e49d8399122100c652d8df9078a02645aa8bc505660ae415e83c100621a0c2d287711b9a105c20f8091018e04f41988035052e0d3c1ce4df9812e2d546fc4dcd878200c45e283a5078a026416082bd16aa16940958e03003e031c1988e131b9a1acc19b834f1c2f1e5c6068c3d10de22ac46f832312b130f616c8c3c9c27157c23586cb08a9380e1e2809916aa169406282bd05821a0c1fa80910d6205141f6841102be1acc1868e171c2625644d089771306267c70189329c27) (ReplayFast.packedGroup 6 0x331e5e28cc7126224bc48f89ad120d331e6638b0d961a2672663c225161b0eac6e64b018f0233124e8c969086a260a476c3bf077a00623accbd71cae393c3ac48b58f3237144fc8e2a8eb336f449847578bae14e23aac0190036005c6c8856d10991d3e2e88e228e9b07b46ea46b19cba15c472a442997ae10a232ac79914ca1e5c4fc873711fe232c44789a112ce260448d8e01140610d4305834b198e1f0c52a83890a8721b43c141199416145208ac32d066a046408a875888531e5c60683a313f223ec463888b0646267a1d1c8ff1196223c19189a0828b267c48e894711da24ca095c8491c51007e14883a2803b1dc41b2812b003e12e41fa86b50eea1de400e83ed0d96377c21485cf028911de383878088531b4421443658ee20fd423b8365003e169c25c812b0852378c3bc854288ef1dc423b45f192ae255454f893488ef1dd41b28779003a1044341812b003e1ad436c83f50b4e150c1f685570afe12e42f884768a87380c52685428b47243c0fe89388a572cf449843ef9bf225d21b2c01f0a5604ac25c83ef06ca334c2ab44e99cae394a1f7c01f0b9e17642d383f50d6a0d943ba8779003a103c6e887811bae1c1c37e8e2b16190d9620b8e4684d329344a8418f92ca15cc4b9412b8b46007a075c93f0b7a24e2019ce35132500c6488897f135a24ea00fce471cb21dc43ba877900620fd435a8269003e1b5c6f18144803f0fbc3b880210eea1de42d2801f07da0fd435a80eb02561b4c019818f146e05163aa839f1bde1e645808dc28067051403781f10066386a095c6b507ea1dc42d2812b09d2063c51b836489d30fd406288b50a6a15ec6e88dd7139a0e7a075c3ef0ee200843ba87790b4a0fb400f86b50d06105c36586d908ee00cc04a818f044228dc19a80ea806700cc4e8447787da0fd40dd864b0eae13a470a8e2684d3391c00f83ef1cb21ac43ac84771cb2391c00f83ef0d621d642b0877104d2169409580210eea1de41f6803107ea1ad43a78097012a063c51b8d7b0da6382c6fe84290caa01cc6fa874d03e2383c71f821f1bb20cbc19b8e4d19ce232c4478e411b9e2682705c5850eb137be70e8b011c8935ee0c785a502561dc41fa83648eb335ec328474f8b4a1de40628145116a01bc6c343658d6a1b7c6e8885f1c16375a134ce471cb20fb46f780311c8e007c01083ef1cb21dd43bc86830822105436586d90ee2169409586b10d6a385c04a8139031e09a41108035066a33143a7836f0f062f141d5836516722dd437289448e9f0a5c3a787589c2f04ac35a8033018a0c345eb8e171bf6390468886a3162e0eac4a647598eb2195272cc7711cb1397e1a7832c9cb31de43ba8e590d6a0fd451a8e1d1c8a2c047204e5d92b615d44b74e5b89561e0a72cc5f30d96358a72bc7950f321cac7254e558ae625824d5c3411355135e26b84e30ec1394e55a894499d71a743b38cea9ca32464395891a9c9f0eb44a24e4d9b7e233437e8e3b9c762472725c3ad1285391e3bc801c9bef25041d68df69c7f0c3408e83069c6b16f44ba4e11838a19fa702c0a71009050e0a186130b4937ae4b9856712fd31f64b8897d0ace31f26f2c9650ada25fa546c99712322f4c49745419c6a260a022ce05133d00763b880450d96007402286830dae1b642a0852f0b9e2a3269bc42b14412a362d38a8d03762f561578958951b169c186836f0f0a34dc1ae475592b2260c5f589948a87252c6fc894c855f1e141bb8b3d124101c61bb83871241008e0808ad4803b1dc402286b50eea007436b86cb0db2008c03882af0eaa36c4274c1bb17890abe15780eb978a03ac112872b153626fc3ca8e471bd50abe6e48bc5198a0abc4ce8943125e0ecc6e642af844a28844fc872b07661e5449b85f3151908964ab891b114a2512038c6b50eea011436586d900461b5c15c8071178a2f5411283ab0b4a04ac70b4071808a1b5c011801d08420ae43418df5055d008e02286cb0db21b5c00e87750062008c038875509d206ec4ab89550e561e542f98c2889d31dd402286d70d961b640118031003a36c40384425869624721cec9911c862542038c0710be6183c10b81bb12ae2cac4aa4217869e303a038c42100e20ae46f285a515d6157c19a845501320882011c0450d9600743ba803109d2008c1cf8e250e561092011cdc9073a1a0c2c2853501ca036c2a180230226085c0e080ab0e9e13dc308864e9bf70eac4a44dc98b0a347a62fc15307b52a564d0898113262a544ba44e9808a1b5c21086cb0db21dd4341803118be108403882b917ae13a42f98d638f2a1e64688cd111c8113a635a85a502562bac70b8e410d461cac33184e90d35317e6fa8c5e9a231cac3514a9789be11523aac60f0aee38445aa84db0aad0f3e4aa8d2d125d0abe46885f313a21692112c5f311a105762f985a4828306ec4a840eb9b8a37a200ec095008a1b643658775012e2d540c786d708aa28dc35a868301d60074112874902821694309815d0f3e0abc0e183cf011d050604a82250256050404781c31b0235dc54b83ab178909964ab8a9b12a9007604a86cb0db2025c5aa818f00620cd4110801d038207cc3a486d702e219bc1fa86b504ca05746e489a904d6339c6b1839f1c4a2a6c69a888b133e25944c88dc518dd099630986b104ca1d542c2865284cb184c2c28dfa81d7))) (q (q (ReplayFast.packedGroup 6 0x2d5c1138e2f03aa0b964b9897511ce21dc1ac41d583aa21a452088e312ca0d644b341d58b8e0fa437e877f11fe223c4ce896712ae29543dd82e9014e27ac3eb87f119b60754172836098fb31a47184c5d8dfa1c1c47f888f12ce25d470084050b8e272c610c7b310522eb60248d7897032d3c3c2896712ea380449889eb080a0bcc2944a0192a221bc45588df14022552582c04908c92bd65268954945f267c4b48a2f12ed29b632d89bd068e2cf43838ca50d021e4c0c283af0d3227042678a9894530c8c21dc3af087510e639a84390d31286e5d588049403195463180a70f55278605080a307b1273600b8ca2853f209c276423594e61e5c14f82a904691eae2ff8601136e272c3acc5c30eaf0e2c3c246f7895619e2340c38b17021e1232ac7071a7e35922a3c03f007a1a72174c65b07d2029c50d8793030a2eb434c803d099e0ba454c40cd8eea03322a2c2c915e9073e2548780822b0e3c2a340cd82561b7c35a8b57022a073c4cc80cd0a8a0d944f044778b8211da1b2c6b507ea2c141b24545923626744cc8b570ee225d44d087990f2a1cdc545888f119623fc42083e90877280c50040cd839e26740958999022a2d5c36f8771134217cc48d86b5019a19544c985fb130210ec1a18544887717cc32a89930bf626041f7891b0d6a15e421d85459852251221dc1fd0d3a0c8421580ed0ab90fbe3bc8e40819b029c42085f3111e232c47f897507d2033419b8343128a0fbc53282e9191226021f7c88f119623fc1d28793181e1a644c084cf05d3182c2b389b7139609962e38d310f0903364ba83e9014e210444788cb11fe16345018265139629944db80cd0c160ba44c043e9880e1c1c33c42e9928a2994501888f119623fc4e589b70c02202c4c940cd83fa0cfc34e83210a92060c066426592ea223c46588ff0f261a641328cf9080e17141f741cf82561ad41748919132e0fa421d888b118e23ec37189cd169e2b640e784a702b229543ca8799076234d21f4c99716ae1ad42c683e908771dc44cf43e98dfa222c47d86e3139a2d3c56c827b0392129c0ac87bf00c6200c412830113ba1bd4399837704b50c062658c7e85d3045409586df0d6a1cac17483010f2a1dc44698863123a0d6637189cd169e2b6451080a713f209ec253815919f10c065ab84590ee227e4510872b1b6e07dc0fe81fb0f2a0bac2c68493030a133c01e85bf0f8e1fd440d83e90eda0d64180806104b630821f4c4cf0a8a0fa421d449396721de446f435986ae0d6456c8e4486031fec3fa849285d31dc409589170e5604545ab86df0d6a163417487950602370c32ac5830b9e347a174c2eb08b225c44cd88c311ee221c3958b570f2a28846da89ad190e27e426785bf030a205c63487c70eda206c32a82e911fa0d645368a988cab25c44cd800b016a10ec29e85e318fa171420441158ee204522ebc2d70ed9124e174800b091a1bc437b8701054510a615186f686031e5434c842b0be6175a132c7950d32321c3cb84cf030a03360668a9884830744371411582562d5c35a858d08520454481899f13362684722891d0482381c4998a9b144238ec1ab83af120a348426785bf0cfa1bfc3fa87fb07be0a8c24689d8822b1ad4095842917ae2d5c36f8493022a23fc465888f13322674498891b0a56374c05383b119fe35041c381d10b4e0fd417e80cb02ae14cc4e58579136e31dc4c041158926163435a812b04ca10a41d286df06021cac54d8a210f2a07cc21585f30bae1de47178e250b4e04522ebc5790aad124e35a812b17ae124c180872b167204ac35a8bd7092610a43bc8e191c39124e5ab89991262246c4ba852b1ba60e1c0e8851f05f90c064978aa3132d09962148b571bee1d641d58e4f1c9633146e980a70dc61e4c37e8a9b14422d3c56c83df094e09ec0d689dd0de6133c3d5825a844b175c34a415d929215cc4a5412b94521dc43bc87750d021ad436c86d7044a0574347871d0a361d5c095415d83da07943bc87750256175c3ab8539006a0c0462e8aeb0186124c0ae8d62825709943b887790eea310c68885651ac6299432a899f123226741bb8afd14060d2c382812b07a91956532872b0e6e195447f88cb111e26845b28e011236259c29e8afd149a280c1a5886d0b7a0f544248cb898872554395895684cb2ce43bc877512aa255c4a48265162e07cc46a894c844b08946624a298db21dc43bc87750d6a10a436b8a291c892f6e59c894a978b2ce44904b7b8cca1a620bdcd2d02f627b2599c56d086a2ccc5bd475781d21d5a277c7cd105613ba586c37d05b20d82580c6671a1924260fd8bda89df118423184a109dd11d62e78dc886ff0dfc1c0835b18862fda112cbc508ea08944ce894305be0d0c1d9831b121233643c14909933a250c4df88c711f60b7c23a8343077634d41d98c9d11160e045868a55160217142d385c112e6372469d4225844a26b43958a21153627e443588db126e2c5c219842f076e24ec47c82e713fa14246ad85a28d031a041b244759232246c23a8908961b23ec463888b133a250c38182df077626fc69a8a54945328a44908c0d167128a6663858d1af606ec5218d2d0c4212ac5868a291c86246a514c37d05b20eac617834913f21e5c3cc8a65145203e447f88cb1a7135ee4a4895512ae1cac5108795162e10ac2f98e151299) (ReplayFast.packedGroup 6 0x2b540558a2682e71b3c681414982e605245a8484f8036005c00c884e9d4b06841ec4ea392ea159c4c04ea187e2114a603cc0701a53a7e38e875e9d3b1b2c3544e9b858a0f62705ce0b1321387e6e08e1e9c1f005c70741c18382087a74cca9312493a5e16b8ad2803b071400e4dab842a36aa411c10110453a5601f803b085a22da749c94b0ae22542748c36f05ed3a3e03581e900693a361b989ca944f31d451389cc9d1700ec5a94da5866e36945eb4e8993221af44b04e879cd22594742c6c3132d3a0e4ba897115b225da740c65d15a52f4e5e989309cff2524589865d15c1084e36a82129cfb0b141ed42cf809a092a124c51b1505082e16786dd0416076c1244e7b86a201341684e7991ae33244694e77809a115a6aac0651aa92a064cd8a81133d077e36d81de9ceb07943474e73894e12843164e71934219744cd46b992f61ae44c74e6f85a6079c1284e6d9cc224ca735c1e30d1139a635b86bd12c5399e169825105261d7a732c353178d398e4cd89331a4224725fece2f17fa266a730cc3d12b1397636186c5121939661c382f69caf111423d421384261ab272ac1670a692a36546895491231d1c4484e5388a638aa726c74b0031391e1d689469c7f137c27186a89c6b0ad415886aa85770adc15d86aa93b738ac05689db0d55383e00d80191c1d38ae35782bf0d51137626e84db0d5138a635584e10d5d34c669889649c4f0eb45e44e23851a1d9270dc02118290f3e1e7893a9c3321241ea4d119a2225ca70bc88f119623fc4024e15910e230c47b88049c1f011c021855e85a30b44108824e9c172544702c93f114a2452701c7650eb60ad416a4dfd8dfa24c26fbc7850f0600cc37e8dc09bdf0ef41df80ab06610c4e08283129bc70b8c3d44b798e362de26efc06f03da01aa622c391188a0c240f680e300690076347801d0d112dee21b8b7a9bb31ec452a8027039a08ea6e9c3ad06720c8a6e8c7cf01a536d63b184b7896e1d72426c017003600644264bb78b1213fc5db43a9875230f2045c0d101151ee639987b896671af45994daf8c4200126d0c3531b5d360e2828d82801f134c0074bb18ad62ec243ec0a310f934f60fe8d3c97031adc0534a2f8cc636d2504cda1024517d62c28b808bcb0d3c517456985b2282224ec5690be9071e1a481c6860308742f24295893a0c02032c29500c9373e05080a307b537362fd8b2a9b7b1d9426c85008f47143c3d14d7b83ca2f626bcc28b0ec934fe0f289e29a7712f425a8764957b071455e42238446252a69cc72b130134c639589669a231cac4ba4d0d8682251237bc4a70ded342e496865b125d339e0d3865099b30ddc4a9418b831606540934a698b7a25ca2d1c94b0b4629a449c4cc792ee159c4c148fb91f606444714cb98e02226a18bc69d062e1db2019c03313412f4e5e9891a994738bc3258dc100661bf457e4c7f86fa22a263ec0ff008531763b58ae6982f392c3cb4b8181ca333a575c347125d29b62c4835301c6069c5d34a2f9696235460786190c3602b2178c2f10cf9286e03188330b9528060b18165061102de05b80d490bf14240694851967a169c29945f18b0e347a258c42b14fd0f3e281893886ff006c4284365982e1db21acc40519cd0ba63d98b04818b1dc406242e586e20d1c1e942a3929a0b64493429792a20b6449540c5818a1dd43bc8d6284df143c3b6425382a6174a112c7090cf6075613d8782835b2aac4904191814a027c475843508c504ae3d7876700cd03361788524818b04ac06686dd044e1ad42c6877516ae031447b88c3132e372c4b1899913362a6c51089f90552133c2df842f030a1f1c3fa87fb14222a9c0da820307660a8c38282710f0503163ba812b16ae033436e82270d6a163406288cf1206267c4d089691c0e2a6c51089f90552133c2df842f030a1f1c3fa87fb14222a9c0da820307660a8c380826f0cf503160d68775025603345ab85f30d6a0d940ea86fb1a161e042d382250e4e12c42d2877915d614e4062819110be0dfa112c6fb0f0608941298779052d094e3bc893106fa255a112c77905d107561b286b50b1a1de4129822503aa1bf414bc3cf0dfa21a456c872b06b227e4379835b11bd075636e8957013a0752129c6b50dba1de42c6826b05a60ba40ea86fd0dc62b640e2836f052e094c3798c0d0f2637320eac6b511fe232c447899d12ce24c432a80a703aa1ad417242e984d6079c17486fd15b20dbc152837f95fa17c2174c8ff1196223c4ce89570caa029c23a8c7f0bfe1804650880485cb223c46588ff0a2e188453641d598fe17fc3008a1a835b1dd40958b57019a1b7435a858d035a221c47b88c3132e372c4b18999133625c454d8a21162e27e415484cf085e06142df8a990fea1fec2de8ae50f0a1c14381837f091a10a20d6c12b0eea2d5c06686dd0d6a16343bc81d51126233c481899f134225a44bb8959145e2a6c51089f915c2101456785730e0206b20eacb57044e0b945c08b5705ca0fa40ea86b1140231fc2ff8601194233dc5728a8f11fe232c4ce87091c09075617582e516ae089c31082e90dc62b645a7827b03a90ba631082e516ae259c5708a4104fa0ba25c0cb8118fa16f44b38931148233fc62e4c7f9322264c44188f306b131f637e88691482238c1ac8964835b0aa40d684cf19f231f461242e985d6)) (q (ReplayFast.packedGroup 6 0x368e0738d1898cb31944c84d9190b21ab2670c44f0d510c0e0b4829106060e6a639c90b05b2241a408c3ab129d0326064808e820f31cc4964043820e010a26ccce1130d0ad626c82b50d110a5646f88ab010d096e265825b10062044043860705292de636b8b789b1b246c37e89169acf199c3b681b70d392b8e2ef8ae29a9b17ec4934cad81c632b269fc0211a7d0ad615a8cc185160b52611c0e3184532f63b9894a89fb1e742618e030f2213f40084c23869e0c225f3c93912d60eb452c40dd81ba023a4f9c9f31c052f862338dba965b2cb41834bbb89be065c00b4b59842a1b4c4f28b7696671b4c583c34d13892be61a88da295ab201c2e9473f9c521abc6018e0d1c351cf639e873f002d2aa655d82f900260bf416e83851a290ff63d283fd13951d163a28bba94eb0e945bb40df81be023a1dac737076a1e5a51ec775092a1be23aac6651845076e0ed87551bb51d1e22282c3881e11ea10cc0170432097c3a382c2944f113c503c5570c2a27d62ad86690aad277e6798d8c939b03a42f085348a5b14b42ab41f1852607c2484c6cf178d22f610781c281271d1c00b409183322d62047c08f0126024400b488d8f02359c4c14881842a1b4c67748598e861d0400b48558e42157a427c449178521364db87cd1396212c32a8738907b253416f893a905f14c429a841901d200d2416c57f0ab11b9e32686e70aad208637d8a82902728f444e453b8b12013429d478f8dae33a234dc71911d118ee0de821e8ac7039c0c6c585198103fe36c8e648157110c07f40478396002400982f502aa2f9a01bc04d1696041457c818d14e9006e0818a0680331e541568798802f005c055801900362b5401b80470ac5133e2e282858e061e02023c0470e520a12023c83d0f2d00de00d8019002e2b54055803710b22aa4023437f9ce61482023c01b002e00644fc884f008e364452c882c808f1e642f98e0e806f011c4e6834b0d7e006400d8017104200dc0fe83ad0642348c3b482e3156a0dfc3cb869d0a92060c39b8be0878f1f7407a437f95161cd4267869e804b1da416d82dd0f5223e401287c6863f07f41a186bf0d361da418f831b0302199434f8c87166603bc47e89c7197a24220a4c59f093e1e02023c01b0032005c56a80ab107a006c00c8017006e204c410878f10aa0d9c1138047144e0f1a023c78f10aa1e5c02385630e6e299431d801b0032005c4108037110222341a0837f105e0b7c1bb83d502920d8a1bfc84d06fd22063c788550036006400b8821102600dc56a80ab06660cdc1a6832318e9213642689f9008e158a426c01b0032005c56a80ab107b0e941d68ec08f1f006c00c80170f1e0eac6a6478f808e158c4fc8ec4808f006400d8017008e02ac3698a2d0d591d56141824a8c7718ec00d8019002e2b540558ab50f322aa442c463b8be617ec7078d908a7713fc36e848288fb03940d3812086ff1ddc42740418ac2006400d8017008222042b3878e8083158400c801b002e011c56a80410ab63b1a020c37f0ac2006c00c8017008214ec45e40418ac2006400d8017008e010431d847d0a761d5223ec4ff08f91e3e29d8d908c77158c3c783f50ac2006400d8017008e010456a85a70bba177c297863b1c5a21542ae89cd0eaa1b5c41e878506de0e1c63a89df194d1e3e1fa85610036006400b8d1f18ea1e3c3aa86d70dba20f458389cc8f1f006400d8017008e2b54323437f8032006c00b804715aa0dfc42687550ae6191c440463b8c761e3a1bfc5610032006c00b804700822b5424184ff06fe22f42b889f511013b1e00c801b002e011c0208755117a13fc36884829d8b1dbc4274ec38d9a1ab2633c50d18cd20b63ba882c9d830cd442c4db5885615726cdc57d08961572087c585144903fe2c0804d06a6040c07f810f008d360e6da8ec1051d1b9e2278559096f040c07f8e4d008511b62368e350e8612da334c555032e38aa296ce3f1c56065c2ad43f7941a31c40818d9a85df14146b087810a4209fc0aa84a914aa1eb403187d5103221141fb86e701a60bbc29686690ed91b9e00580b50ce210221fbc5050a4212a420283f70e1614b406980b501661db43738d828a5b148425489d30a5a271a760c50100e60b52746c3751d193afe6b58ad49d773aec4bd4ebd81d6251a75dc9830b5a1de44bc4eb992f6140c4b74ccd999a251a5becb7d1d4e25aa58ac3ab16293ade4a9895915b2255a5e4cbc9128d3ad64c3898d0dfa262a759cb210a4a3ac64b4840513353abe1d6893c96fb3a9c5be446d9c6a11b20d4c09905a9068e08081a301c6047a0c3c165030e06a2756cb39162a1e5a5a9cd0113d52cb60f6803495df00844dcc1bd180510be217843313712af6566898d132a16a44bb49e785ae279a334cd1b0cd21c2a296ccfb05b62cb43854469957a1492229c4690842114c2968d0e892f137424b440b8f9a20742818aef0a962d4c005840a9d571b6c7324ea98db62f1a608cea71822148a753c5050a0625e2087c02103ba35ec1668019021e111c5384c11959a16a44c6410f8086043c5a7c1dd041a09324e2cb77042a2792176c6e30396241432e8b4f15b21bdc176838f0eda1eec1038ca48ecb02d40aa89c488e738d43af42b589b21a1c04c82b508e61d6a26cc68709b21d94239c47318212d7e2ac81031c1d2d463ce8b5e944f) (q (ReplayFast.packedGroup 6 0x363421280690c422dbc02b8dfd064a01e416383af07b21a043cb85450e66223c4e7432580d210345b784eb064a1d5c776440d8ada1df4218840d1dc113ae383870313310c965b780690ada1df425584eb1d6a10347768a0306491036507832588ea3b9202bcb6f00d21884364856d167a33242558325075e13ac02b8a0f1a5227bc3b58e5911ea2cba02bcb3d09561b246648ccb070e1f0c7768815104e015c501878d02a621840e883db045e1032275c4ab0a1616e45058eec864b2cf4255877d0d020e8c53287970e663bb20a1c1430d8d084e192844f09d61a9c08683c3042604343be82171bfa0e1c1d58eb7027e03243bc80db1d6a358477246a789d61a9c192421389d60c9410986a78602041419a42138efa1e642f982130ef23ad42fb86a599660212109c4eb021a0cd410a8d8d065e0cdc53281711c5e1a043bf84ab042513ae192845102861df41d286a7002e0efc42786d30d4a363421284eb058e35443bf83d2909f0c943be84510d4e005c0cc814301e61164427821519661e7c6c1484f82861aaa353c3a502860a6410e83bd0d5613ae369877d084a050c3408d5114ca1dfc2558e191dd9136630a8617002d0c961928edd01090fbe36982150d590c96079857502861df4082855f0c4a17cc7798151003213ac3cc8eb5076216b46278eec832b0064776414390b2050c773810d032a021430b855f10b2050c773810d1de906563be885902863b9c08687290c863ad45da8a3682871df429e872909b21bf43cb87c507de3ad2079cee301e6046e3a0884e81e73b8c079877d088a1b4435487291c5631847738787010a13fc2c4819508f61d1c1fa8b551dca37e42d385b302863ad2079cee301e6046a0cac17118c23b9c3be8195084a363471784ab0efe1df475b8aab07561824340821387a60b1c776411b8da22b140ca811b01b20d3c456411b84260c943688ac5032a37f4353832f066a087400b8a7109fe16240d2848302361df45fe85a70ca2064c0644a718efa021459e85ad19463ad406d8b5b01911a9e6308ee7074a31e452e8084864b0c946f7832e864b1b445628325066a087400b813f0192047408d80db14e10c9619283bf1b2103ce77182130efa06542128d8d0da21bec21580f309fe36ec1a78dfd18f20f0c19a821d0d4e005c3af82d505060a3477b813f06d93bde1c38ef70dfa22a44ab4ef79186221c47b8e1d064531e62c484ff0da21bec63c83bf1ded31e642c8c79002d3bde0d281990ca2370e2d382ae9b7710ac079858909fe084c368832f0662086c0568dbb034a0efc32881230b4e036415740f38426318477381951b1a0214188856b1b86297466b81510aa2152c1d2803b017a00040c080f30a1a0cbc3ec834f0fa21e946fe80d5038d3bd63948bb58d4e2ed419a42138da2084c22484450202393407e4213820221645e141958df60d4410a8d6b0da22ddc5228195002e216415982d1042611c43af44d98f2e1e5426c87791c393a1677a86fd119623fc4ce8e8512ad3bd646188f7132e254c742c3b5153139a67348e849de7186c30c80169de3265c37e899c9ddf1de475a482d820620b2775c13f16b61dea71bc3511c6d12de2278451096d38de0828a4480d315b46e1808502a213ac0348c4f1ddd0216775898e80d31df46e1856d0efe37dc25585a71c6e1e542e18eef010a29bc3988a0b0862223c4cc850f0aa21c2436187bb08ba1f6c1fa867701e61a540348dfc9ddf00645b78eed9dda26643848e169ddb1c1437e8e149b8714f42fd8dc31dd71bf44c94ee98dfa1c2447f880513391536305854c9dcf260437e897c9dcb25d437e89709dc7259c37e89629dc32e7475a4425884a0d2c6c64dfd9bfa24b26a8ccc31c5d23962bb84510aad1296316862f094a2392251c4b908450cb654587351aa10ba64f2832c80c3018425584a31d82298c1744b05880a1b0c2b987670cfa29040e881d30396144c3d88a55094a2c1276fc6cf01893b762bf89b09db70cf416b83ba9a2f1cd450b445b8c0e116a4e9c5e30a42274c68b4ed983021e620f7c1bd03dd2c0e4ea876916053b5e076855298df318c2fd8c6f16de1f0a76ac1cb1d8a33ea769c6f717b93b462b3894c9d9f134c15087c28e43235465982110e41366e30b81031b35073e2e281cf1bf13b3650184cf14aa10ec69a879695ab054c56a48058caa2e044024b6f87622dba56fc3af0f2d15562f9855515bd2c8630088490c5d0bbe1778b209d970d44764c581006d3b1e16e80cf05f13b163b3876b06c93b06635867b0cf2072c1fe4e738af233a2732c44b0afa281a72bc9df1cd6036a021c0431c5304dc0644da58b0a14d451280da938b0d444e2400f9892003a69ec77d1a79304628b8c1099471df4651476580521d9265bc573196d2d466d289a681c3177c5a8408f81c2023a09dc13b011d04de09b808e827f04fc047410b8216023a06bc0d7011d036e06d808e81b3036404740af815e023a65bc505196d386e20e88c4943b03942f08a1c936701344d94e0f81e22bc26edc3ad123d363e0f281c2818f29640634d3d95fa192a09ec13d011d2c064c18cd712ed283e281856714151b062088e56868715f4507431f86860c7c69e86c101e21d9c3b48b0116922e943e34c2781ce022219dc2d70cb60cec35d8c2693b7276c7148e3f0656363a6ddc19913b5) (ReplayFast.packedGroup 6 0x144029837d05b227b417b817b038a032c1fa841f082e1a2461f8d0f1c5a145447588d3086a15b43e541b9948616cc47785bd11e60df416c81b90a06146447582f710160cf446d41b99002234c16c837d0b6634b437d88ef0b7a23cc3b681b9019e0bdc17d833d038a19cc46d88f710163b7c475868b0ace2b720dcc2d90eda34b403c807700a2205c3f187ff026a06e42b4481785b21db402987f1152606ce33981b2900316cc696807900ee01441be82d906920eac17b8b0d1bda033c28c81350eda1f9440081b88f971b2423047a7980a149a390c8d50c56303a353c3d70d291a963308bc0804735fc011832e8d1f036c29b440d8e0610322fcc29102d200d227cc4f9083612122f2c1091c51163e15d807385aa01cc51e41e383c600d2297c0e7061513ae04c80950c3d132e40b8408892310ac5ce446988d219f223ac3ff0cf90e361c68c991a0110a61d78c36884b116c3e18d3519c90c2e18581ed0bf20c2215dc2bb17261d7a1ebc51d072e14740f6830d0a3a07b42f4863f0a5e1a3a1d1cabd0f090c4e506858108961bac36681030aae138c6ce42ef946a157a166c3130e41084e2dc87ba81570b7c5b9409b8b660bba034c3531b4501260248ee300d2015c5ab877d01361ad406286dd065a3ad46c6845b10e20f5a04dc0491dc60b3404284ff00d2015c5ab86fb0efa02ac6c684251ae2084c19683d7076221243cb83d90e52026a109c77d07161e142dc8eb507460eac10940ab859a021423a80aa87470b34042877d0d0211d421242cd80d22c7427588c917f21d6477640ab80d22c7402b8b5713f613ac05586b7133223dc6e5870513f22cac59c83b1059a29547768cf90fae132c21486a0859b01a405586b7133227e470e877d07161e142dc8eee8157089c034805716ae0cb40558069163a27ec27589e10d0221b44e58eed101206564248194815702ac11382cd1bfa015c5ab8069065a2c740248ee309d6389c1d883f91dda1d6404242cd80ae2d5c034832d0a8e2c744fd84eb070e2cf46e7836707623bb43e1805d15a902ae034877d06a20d4c5e48e271bfa2a7c1d140418886111c02685610156049409380d9034a0774166804088eb0124771877d066e0d041a38bc91bfa0fe60268b4f09fe16245db848507da036407e81248587110c16143258c2a307a0c8c61713ad01263be80490ae63b942ba808513f60fe403b807d07620d9c3cc8dfd0c0e0c92024c1910efa012422c80571cd201a45ab89fb0a8e0fe403b83b110921e5c1b389f90f32372c6fe86070c023ad4042880b08ea343477283d5080a1dfc29043f980d21df458e845900ae39a45ab8d170a8e064429e84eb1dda01441c58a030f0a3b942dc85c31d6a021454c860f0aee2d2c27441918092116402b8e6900d22d5c4fd84eb1dce15b421a8cbf0eda31dc0c88d670286375c5108b6f163e2e744db80bb0ff61e9424883f907d5050e34e82ab0d31012602b8b5700d2116473480490a8e27ec2758d170bca2c740a1878504fe0e2c776807707621e642f987ab0d49050e3be804902861dfc2c786210af637da2c7c77d00d2116402b8e6916ae012468b858f1d6a1a9c2f2475787623862024c45900ae39a40348b5713f63b9c2b684350a1a143c0c8854713821a741558dcb1a2e2dbc63788f90f8e13bc3da80488287050c2f2c77d08b2015c7348bc906821dac0348b5709d6389c68b8a9f0776349c340886d1c2d050e2f2877d02863b9428285bd1d6a1a9e4058084828717943bf853d0d4e1d5c0a1845900ae39a46e78b5700d2151c4fd8d171afa358c1d588891c323a123abc45900ae1df473485e500d22d5c68b8eef0b1f13ac2dc858f00321e641d88eec8bcb1df43ab8bc90bca3ad42828ee50f0a0dbc1c38dfd0f1b0d3c58d46a788b2015c1a38dfd16961a9c6ad45e58f0a0e1c2f28dfc8eaf1dac22c80571cd201a45ab89fb06821e141c58547153e0cb41dd8ee913311a9e67689b08863036c092440d8e0a2cac4fc8cf914410f5e02b8b5700d2151c4fd84eb1dda3ba45178998845716e45d440699de2015e3be805717920d04713868100d1065616583d880d3015c71384eb14ca01a403b80791dd901a602b8e270efa2f241a0806910da0652034c0571c4e1e5c394877d17922ad45328069010a0d04275822b1dda2dbc30381831dce3ad43d38c711bfa3b8c2b98ee50b9e36c2115c0571c4e1e5c394877d17922ad42f98069010a0a6439982ab107237f41158ee318e23b9c2b38a591dca0c9623a8eb4845701a4042845907ae15b4700804111ca3b9a0cac4eb00d227ec4e587e90efa015c5e48e270f2e0d040ca808305423a920cac77d00ae2f2455a85f31c4e2994034808506821a444fd84eb1dda2dbc424818307763b9c1ec8b8f05c60b840ca89bb1dc5065601e8a5513961f2c4e38829040a2184364822b08c60f7c2324069832a1df402b8bc90c420d0403441958efa015c5e48325032a3bba192c56b0ae215d41928ee71dca3b8c00dc01b10b10f5e2b0856d1dce185c54341958bee16b40a88c4f03290c962b585751dce31c477140698efa015c5e4814305be0ecc04286911a4e01a20cac4eb17460652079c505080a0f5a034ca650f3213ac3008eed00a23284079806884271de40a1c95701e71bf44a940699196284a02bc2131dce1df407984eb0286)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f5c14a8cdb07560ddc1b0451983d62302262c33706960d0444f88a7059a1e7a249c77711950d6601e803f092622fc3ce8359119e02fc3bb88aa8927188401f803d0f3e1196350876f11950e6664781e90a390c6618c88bb0a1600ec01f86030aa50d6635088ca863300ec01f8319117e15ac4704319807600fc1ac88af063210b44594359807a00ec01f86bd0d3a1d9c58f4319807a00fc657831596ce230a12ec347114505ee1708de281df24e42b3893a814b007457880ef141e1e6400c831519a1028e1cc895d0ae625aa050cd4d125501ee34683ed13c501e62e28bdc80ef15e470d405387ae14e420f8011061901460d28658803b007446d83ad00a2278200ec01d00a2014c46f88d706321dcc4814053803a235c02883711b9d007600e88d3069a014c1ac88f300a2028c05080a50c660f641d282170bf623aa02ac34d1d51014e00e88d300a623ac2b5856711e6027c47340538ac20074469834d059a23cc2ba805280a30074469833704ba23cc1a088db00a215842b5857511d6014e01b88e280a3097447980a1014a05ec1a388d70682236c12e8337003a234c03d807900ee0154028805311aa085428a84650d7a3b24471446580ee01e4029807b00a2015400e88d30682236c1a388d711aa085428a81f3042e0e9412e88f3153623fc51f851884bb09741a088da84bb0cdc12e8359068e235a1acc01d11a60b3404f846506b223dc5e3801d11a61ad436788fa88cb007446986dd003a0fe4469435991ce238c3618358813f039c04f425d866e00744698341068e236c46b82cd11d6159c12e88e7013f23040f38d86803b0d2c05180a107b201dc03c805300f6014402a801d0a2a028c04f86bf08ca240c11c81fd11b607cc1d283191cbe235a232c07700f2014c03d805100aa007428a87730ede237c7218e1686330e1c6e74233882e1a9a049c40f0a610076049801d038a014c02a807700f201ec0288e150d8a08ca049c09311c61b2400e81c504670d2c62c40938126089c00e86cd0d5e2f0c39487430c76318447587950c06124c47740938126112c4758da90ac2160c47985fb17c9024e473844b11d6140c2b3801d16f2111421581c50146027c04988d703da079401a80dd069608cc2a781f301da11146618e2910b1024e22588eb0a06159c215801d038a028c04f83490466153c0f980ed19861ca43cb83a506320cd446d401d80a601ec02a807900a201dc0498e17098a235c2cb89031c1223dc26288d70b2e240c3658c3f0d1a1bec23286c9003911961fa86fb098a235c2cb890308ca0076471841d11ce007446f87810b661de44774465813e029423285730aea239c08788f28b2f131446b834900a601ec02a807900a201dc1188e1503a21b1462c456981c601aa262c34b098a0c1c1a788db075a2782262c36f1b9d12b602487808127024c3b78903069612b447b870f0cda30fc1fa81c518b21b244718c2d150623ac47384c51bf112b6051834b013e1b140498568892b1c3c336873b0eea1be4256849517e115a611c81f319dd024e1a58092898b16cc28c40938d961ad411380a3013e39e411c809303e6236c368856911c615b446a88ea81271b2c35a82271cf231640e28093098915a635a809f014a1cec36886b30c46238a262c30d06de1ddc46f87750ede0b7c47789030766210c3c2409381961ad462c80a3013e08e40f986cb044e39e4029805500ee01e403d80511c2a024c07388e7098a19dc29285050a331dd447744c590ea1b44471409384ba23ac3a280e711ce15cc2b888e311e6112c6cd80930d6509762b380e711cd084e45d87c5116d075e7038a8083671314317417d82fa16e42db87be82fb1e143c0838b0e0e1efa09ac03519e629aa087c51b0e3a38f207cc5e100d502fe05f837d0f0a0bac6d78bd7000a084c0d940bf86fa1e1411380bf068e03e205fcd2d06fa1e142558a930056007416c810f0eda0eac1be878515262c346f681af0b2e2a4c696827d06fa1e14255801d00561efc40187bb0fe21eb43f282d903ae2b6412e80bf026a020c0be868a836703e416c801d152600ac1be87851a5a12ac087876d04fa188417b8519194a06cc2b488b284272a4c696827d06fa1e14255802b003a0b6463f83ab069237b417b80f910ae1ba428c872483672a4c696827d06fa1e14255802b003a06cc10947ff823e048c2c4804e8e4b165c65246e99a5a0b643b683ab0dd22c322fac7d301a906ce1be87850b7234b4255801d05b206cc2fa468b99b62c322fac10f0ed915a61be87850b4e0b6439242fb8cb625f20dcc6bd162d06ce2cb8207035e15a2087c27d1b3206ca00ec37d05b2043c065805500a201e403d805300ee007470a82fb0396225c42d8d2d0f0a2b6402486730eda1dd44778597040e1ffc12e410f868e0df408788ef143223cc02a805100f201ec0298077003a38540dc88e705b227b42fa876d0a16200447545f58ce634b2087c01d1a5a1dd4024401d8372239c1be82d90d1623bc69687850df6169c08788f3003a14d42b080a1014a15ec0bdc8eb0bf618ca00ec0cb003a0bea087c37d0d161e142d38d2d0df606e447388ef02f60d244698edf0b0a043c2fa8e57199d05ee1be87850b4e34b437d817a90033354687468b9a5a1bec52185a70b5a23cc1a3817b8372239c54188e3013e01ec03c807700aa) (ReplayFast.packedGroup 6 0x216e253885290af09ec429c1590aa1213e0248782909b1c143818314908731f42ac4839895e1192417c9891472257a414cb9712e50bee17d897e902f124c18a4679880a27ac33c827d0f7505f6231831482f721ec4c187ab124d0016002817a814b0014052401d803a05f2402c01d10ad2006002801d16090186002801d00c11fce00e8db88137001400e809a881b007420647f1800a00746a944a5800a00742524425800a007421247ef803a00144e947e5803a001476047d7803a001476747cd803a001440247cb800a0074766425b800a007412d47c7803a3a321fec01d000a0ff2023c01d008d10be002801d085d1f0e00e800515511efe002801d10991d96002801d0ec9009600e800500490d9e00e800506cd102e002801d08151ef6002801d1a290bb600e800505d91eee00e8e328f73007474547a3800a1e8a1f1c01d07c51eb600e8dd88f5700740028dd28f53007450d47a5800a00745144745803a001454c443b800a007421d4725803a00143d544ef803a0014277471d803a001450946e9800a00745f44323803a001419146cf800a346a359c005003a34d2357c005003a2c6234fc01d000a270a0a6c005003a0532103c005040d1a3e002887c802b001400e80148b7f00742df468d800a0074480468b803a23f232bc01d19f1188e0028c688a2700142894615803a30c22f1c00518d5003e00e8005001d0f96002801d07c9165e00e800518a91576002801d1849154e00e800517ed154600e8ca48a9f001400e8c508a8f00143d244c5800a007460544af800a1ea2249c005138d11c6002801d136d1196002801d0f8d118e00e80050f851186002801d0f99117e002801d0f79021e002801d010d0df600e87ac86b300743df4063803a018a18fc01d0f750c6600e89ca862b007452a42ef803a23e214ac01d000a1ee2138cc0d0f2d097669e87808473397460d8916842725c42b9896280af015c3c041d98df212bc51e41118da2399207bccf30b0620ba05cc01d000a15b421a831e80ff33cc687407d81b231f4091403f803a001416f89bf164e0ecc44e8d270776134c6288087017a02e4401876d16ea0da41388c7a807b260c2f189768077141455c40398df62dfa01bc61511c90016002807d114d001601d889f069603dc45b8039117e00dc2bb8191113e00144638b1100fe041418083350d96276a01cc0f7116e001446380390aea3184457403981ee22dc01d889f069600144638039007e01fc63088af042600f207bc0f7117e15ac0ec40f78076227c1a580f7022201fa109c1c50f960fd46a34111806e0014463834b007200fc2c28111115e00f40e287cb07ea1b2c462806a822300dc2c280051b52231a01ec03d00721b2411b40f78076227c1a58005118e00dc2b0856d115e36a403fc037007a00e446186c5199608dc45181c5184d00ee00288c7007636ac3948e371672084c3bc88aa8077230c00288c700760d44522403b80fe22bc3618037007200ec01f8105116e15b4230846303b215445ce83f509ce22fc2f988bb0b0a173c32881110a6501fe00288c7042a1b5403f844906a22794011407f800a231c36a89ae806f00dc44f88b3000a231c01e803b1d2a38dc03f4037806e1b1446186c9115e22cc00288c706263a5203dc85901ed00de4598e95069622cc00288c7007a00e411b81c5006e229c03d88a3199608c44678b43188e22fc40588ba80f708e44558039007a08dc0e28005118e22cc01f83ab0f2e1ca463888af0ae61f2c20288c31d3a1b2c03d4239806e229c10b8005118e0e941de83bf002e114442c8da705dd00de01e803683bf1b5422585810a59076601d803f11c1001600288a7068200f400288a7006f00ec1d68320800f18546594005800a077c44f4005806e22bc35e8005000e00f401c803f08c61a8453f869f09ce232c46187290e1e1b643ad4037800a0c6445b81050b0200dc1a1825d0472076444f88c31366069400b8cb306fa17cc1ac4037863222dc2c081df113e0d4401b41df800a0d2c11c4005863222dc01e8561062a0a5422f88bf0ae222cc588841d0886356c34788a303be001467488ab0d6a1ddc54d88ca88bf0a5418c88b7020a001c1a18465002e069430b845e88cb0c6445b8561062a0a541be8a1506b10df635a86bf1cf6227a1acc007007a2a6c3ca88cb0e5213fc36b8d04852b158418c88b70d2200f445786bd0aea15cc45f88b318522c4430a8a911ab614c445185a70bbe233c3c28a9b06fa0a5218ac03d007e0c5212ec337063222dc0828007068609740d28617024e195c238855c84bb0c6445b8105002e097410b8b5084bb02b446a825c84731afc003803d007200fc11c86a114fe1a7c16288cb11861ca4387875d0ec21b5c45784e708c50a5624988aa800f001c467803d007e11920ecc03d007e2d9a003c03d007e2d9c3be835911460c6445b84c5003a0d6445188c300fa229c00388b30efa00f401c8853007e1e7c0ec8a030a8e1a843b388cb0e1e1dd447488bb113e16cc6b084c7046e21741b78857038a0c342548afa83b30d644518319116e1afc44f8081869a0b3203ec03d007601f2003c77d06b2228c18c88b7098a001a03fc8a700fb0eb45c74007807e00f45b388c306b2228c040807f0072001c03e8519113e1afc11c82370a8e0b243b4866303b2232c3f787f30eee)) (q (ReplayFast.packedGroup 6 0x1152149c0b3029604ca126c45b003211c2110c977132a2af42b74199833206820e0ca6f03810786367867c8383118c14f419988be1faa0c0c4df06620664056413b827603220b3c2b7038105060de822082271fd42384089819e034440b408592c21ae44c8404b934626a422c80890ad6220c04288b902ce044c1ee8561134a0504541898f081e14dc06581d10d8a17bc3b482db05ba348433e8493095220540254141934a044c4d4840f0ac2231437d8167010a22e4044856b0a3605d44c78ce31325044e0b38085117202242b589a9134a158408981410302384c0f0851b02ea263c704899283c3060425e86fb0b4e01bc07281e10f1225420f0cac30eee1c9a0c0c5e900e9050608985a7010a02242b58141052e1dcc0f041418226059c04288b9011215ac4d489a50ac205040c08993049a384c7048a83131d09362ec89850a1614dc20e8281131d06063b78167010a22e4044856b134a26a470983491506263c45881808283021445c8167011215ac4d289a9019603940a04113934a093406d89a501ca032c0b38085117202242b589a9022624fc16b81418bde09244c74113810a059c044856b1352089c0a089910d7e06ec4a88293074a044c0f98a9b04a10a4e4fc82518eee264a0a0c21b022635ac4768140849b02242b589a513521584299841d131e093432e8167044e02242b58993010a06ec0c0424d82ce021445c80890ad626944d485610a6610744c781d10d8a2e0a123c0491379076e36e84fb0909059e044856b0ac2269448a816703b614c2090c12102b60322120c35101fa0cc20edc9a503b626a420c803501ca02242b58561122a059c29a41db8ac226a44d280890ad624540b38c85009a021445c89a30482384c29a853107ea103c06d81db0eee083e05f895083b7263c48a8049041e091c0ed420f841e35944c842479326220c35a82ec84831dc4044856b130a1dcc5568950841b2aac4a84167811215ac4d2816706a224fc10685d9130a142c4d48399131e021445c82d717dd08362d381e1810a078445c4167935201342b089a502ce346410680cb0b4e090436e82d304a1090604288b9068e02242b581c5167a384c17c8773052d083604288b90b4e269428e81e1967a384a0b3c0e502ce2e9a042c0890ad626944d48561010a2454034c04d06a601a42f84085934a26a42f889a501ce158429b85a7011215ac4d489a501ce0fd420e8419131e1b140428e1300220c340e2867d0cba30ea042c781149a02140c0c77712a102264d289a90ac202240c088b91a3e039c29b85a707ea107420c81e113060904488820d038a37546c54241809a0d4c034ccad00d108364be86c50cfa29341068c4a83c325f4073853707ea00441868ddd038a244436282410cf9060649d82d7067a1e3c4be818112221b140e881e113062c2c120c76f189507863c78181122225f405f8e090499062e1ac880c8303062c0c080cb03c1060636e83f512761e3c4be824112fe0bec35b867d038a078429a82f30b4e06040f982cf05a614743c2898283030cf435b82d70d3a36dc18d8247174a13440c08c3904971f6c23242418a6a169c120851d0675090636a804d12760904169824b05262b243af84670d5907860f0893a8863112427a848286772cf44c141e185ae0cf436e8419067600d407285350bd239644c1418b92760b5c19e878f12fa14dc06581e1009a14c4462818b090a12d401a833b85a6013419e82d705f20714125824183e622620f0c7e11221062e49d878f12fa1b743688911067625fa044c9a5135215840c5808911721e3c488897b03c21dcc6d7894c83c325f43628983017e2534120843082db0e1c17e8d01019619f41fa88508113158468f834f0a5e039c58d8089115a14dc0b681e1083200d2218c777130109364c0820d8eee25320c5c9a90dba09344d289a90ac2062c106424d935226942b080e51caa20ea106c04d06a2093c00b8211049a00d420c8485096a14c20c5c9a9009a0d444d28561031604045338af9024a25fc67481f3041a25f406d840f1a9e1202127c04d06a213c401a84d5081e093410680fd08610936126828b049d13c620c84f1090920ee1a88ba6867f17dc2f98bcd12da30a449e422d90760d2c1d88b6f10920cfc3cc879707b20f543bf81830e522384190831d03e608b40fe82290ed2262433d8cc3130d23861d88b6f0f3217cc4708978867f0d2c1d8854510fe280c4bc83230f32060c42483d506ee253c471837d0faa0c542f9833f11c332cc49e433f86960cfc18e851305c6034c291483b8696280c31088e10c1a1d1441d82c7075e1fb475248e195561e644a788e111c7133c46f48e190fe10ec1c487830e0a237e3bb898a91b71f5c1ec43f98dba0fe246bc1f30e52330a469c4651422080a467c1a501f60482465c9b90d11231e3658494916f1f5c18a401b803631c238fc71f0f21206e36b8e72851f2ffc147463f90361192247c8b7091d0e6636d85e90c7e0e62461c3531b5922fe04785349177026404a8e52916f1fec23843f3889e0fca0d4ce031b7a06a428048b3810e2034165432986520322457c06f1d3e0a2c035430b81ce0d3c2bd830a91571b64453c34d178d0196032853891471ddc4ac489d81da227244fc64d10b22cd400b48978b0e14ca43ec773129d21d64c1857713292186445872b111d) (ReplayFast.packedGroup 6 0x24a44b688e7075608741ba83d5033616141a7809f009e2bda037c96d00de26343b9894f106e158c494406f875a0d0410e895f12da21fc037868106ce1e5c55a89290e5212fc22e87810df611ec36186bd09d6261c61f898888f725b41a0806f08f60eb43408ab510fe0d9c49487970e5212fc22e8781071207b437d887f0cde361c074803511d2126c478891311ca201222ec38906de25b4679821d12be188443f877f10a61fcc24d84a7006a03a4687830d12f207142b684eb0cfe11744c3842b086a15244c48b8f0d962b2a275c6c311da261c0f58912897f0eb41a0862110fe1e142a184ea88f70eb41a0862110fe253c23d82df06ee3274275406f897e0ddc037894e897f12fc13583ad0682188443f84eb8d02396c2a8406f862208744af806f12d912fe188821d12be25b423d878500df0dbc1c3892900de261c36181ed8eee12fa037c06f0a3607b44748d7688f729344a741e98db607a210ec21d131225b42c184ff09d6261c36b841d090a11ec476804d122511ee36b841d0cda262c27f85831a6e11ea275c19312da03844c688b1043a2624310887f0d6e196c275858f0f061e1438487070aa21a043bb88108b1f18840c9896d01c2263410e89890d6e196c275837709b913ae337887f131612b43718ad90dee215a10ec96d03261ae410e80e10da2263427588811d6a26f45838928897f261c3108c63097d13ae0c9896d01c2263436884ff043a1ae44c38621122623b463184bf0e762fc459a84eb0df6163c3af44eb95fa137225fc98710fe262c02484ad15b2216c466421d8da224f41a0896d0d72261c0c98b4d12f2188443f821d097e263427f8eaf16e21e5c63186810e5213ac37d87070ebe0df416287eb1d4913ae489893d131a21fc3d5892918c63abc4b688ed0c4222343c1885306de129c7088d76897f064c070421d83260874070898c843b24f443f87ab013e24a20c9c5f3186a087433b84bf0fb6262441789870da213fc275897914b6318c55a8b6f003224f4479896d0b061d1c5e184df1776005c1e18335065e064c06d832891e725e443f8ea70ace280c3c7482f92f21ae44b68c0119ad1f6e2f98aab165623ca049c093117d12fe33b88b1043a25e42f9887f12be15b455a8b6f003229ec25f8929070e1f6c4c4882f0d7a10d454587670a1e1a74177829d853a234a3edc5f30cee08744bc895f156a12fc49489bd1556253c3ca801916de30d43ed873111bd1f6e348846508c21f6c4258cb10e7210ac3708e9d009112fe2f98677043a25e44af8ab5127a1e5400c8b6f14b630d447f86911b2a244c364834f004612fc26f84611d3a212c4c38b9f0e7123fe4af856d14f621fc4c4882f16da1af421a8a8b0ece143c076869d03e60bbc199834d122519de33b898c8c7b239c49445558eba18f43af421d89b2296c2f987950f323abc408877713161cac4c4821d0aaa0cd233bc5f30ee619da47ec9130d6a1b2436286bf12be261c4c484ff0e3208c46bc8e0291f71ddc02448f9830a0aa43a248f789fe1b5c3ad48f391be253a477c773131923b636486bf0d8a257c4c486b9130d23964d6898891c71c1c18c48e186de238a458c8b111c22394473896c91d7292c45f48e78696027c48948e591620cdc47388e51b66261a472c8e51162238447382270a2e188419b887f059a25e45be856707f2257c20286c31bf238c42e28c6306323082470c8e111cf0d2c48948e381ce107c47148e191ca22c4473898711c21df455e81eb149e0a92473c98511c225b43be8abd19ee262c52684dc91c32384472c3411279238e6a5853891c30cdc45888e312be22ac4c386c3173e262c47084dc91c701a445848e19162261419b887f173e328404e898b174222044c488b98cb60cb43e640698b0e01a2458c3471251226626c8cb2815302a4170831a906f0dc416c8357068e204459c8aab14ca0f541e988490fae0a843e7845f106e226430682f7001e30f40cf8c9e91331f5433b4851900e0b2a3eac347129e0b641b882f71022182c1e983d5187a053c34780b3195119de555894e8ce721fc13e837d0faa0c5433b86730a2614943b6883b816a1f8240bc667095d20562e28a4d11c6253a078c0f1063a061457847e18a4a38c4069478f9416073c0be4789967a25da35cc6cd0b0e33a2356c85919850196032830886570cac4f245f594b2249a2f4c73b0ebd16c632d8a7f0286234a0a4c5b70291156e20f86a68a67298414944fd8e3208c436581ed09f913d64f8820689e313c42db85b310ee0c62278c87f12da171418c44dd8eee253a0bbc3d302ee0f6a26ac6fb0e221c644c58b99130d124e2be8492892b125439d82ba887710ec18a83190f2e1f5c3f48ea483fb07f45c744d18716317a25ec1a107b5124e22586d1158a289c085855a87bb0d041d6888515690d161138d7107ba265c1758a8d092612ac1a281d111160e1c38482f51a020bf416d82dd0cfa055c3de85f5063d0f764cb83dd03a20d146808d2087bb0e1c1b883dd133d124e3b9899e890f0b5c67a44498eee26721eec77312a90e6624385b10b3507d65b181f5007d0d2635b886d1a2627a20f4c1e9191d0a162e08284867b33fc18a433b870e2cf43c182fb0b72213217dc45b19e2118a179c3ad12710b3e26e8ea0816302c418e4127834a040409342b7805a00a4293429f8042))) (q (q (ReplayFast.packedGroup 6 0x139e4ac8bfb13350b3e16786a887470e8c6d844dd8dba39da265c6dd009a162422b44bf96ae1bcc48d89991a4224c224dc0490611120606b80c88877118442543d19306012c6e3854a8747356c25c84e7118236841c88d2486e7320437c436d8eea01ba19fc8bb043d0c7e06f85e486132dfc3c183871255007e0df801f06d90a16678824c845b2c5451f407d868e34aa037c06f045a262a037c07d12520c7c4c6806f130a21fc137c387068e2cf43c185c30b821c14191831917f20ebc21d422d845a137211ac68b05ba09ba101c4a907c502f605e854e836b080c0da800d154d04760828b4b0abe113c6cf8c0f066a0f0c08e8329027e0c0203ec22d129e1dcc03e40b1816a02c20c9c7c908c630e4155832080fb0c2449e83411d5e0bac037898510fe26340c9896d157a15c4572881516421a0403e8785071229941b9419380de26141848eaf131a064c49e8341045a253c43f80e71b62356c2d384b90722375427381c5122623b43cc8785071208d4392828511bd0c26116894f069e0cfc622831f131a0c24470878c86130c7c4c6834f045a253c19f8c45093619bc1848913069601bc4c2887f12da2af42b88b0f15ca2c844bc8217074a280c627854506e71f2c402433f845a253c3b983091226261c362834f045a253c4c68b9f11bd0c261a7831105d601bc4c2830903d6261c18f8bf900fa145c034833f0f320e9410b8b7711fe25e203ec98d00de01f218fc22d10f90c261a788c106120c1a03ecabd00fa1e12184c22d129e01bc1b7839507462632116c06f106e24a418f898d045a0d041a5893d12262aac2f98bd1020a23542af8a7703e61dbc21589890d42262a116c31f131a01bc4c28837125208b42b885750ad625b44af80690be2244c2f380110f1a07d449e422d890201bc4c2883712520c7c4c683ab10fe132c4b68b2116722aac52e822d007e24f41a78309033e128424d826d07a60dcc25f831484db0eac34783d114c20c641368c8289430d3c0088c2316590c261ea83d90c6a0dbc1b983750fae0c2418a80cb094214a2116c98700de26145558bd10be60eac52e8b3909022c8441b8929063e263401f893d020a2354275834f045a2624278c21b115a291c06c44eb91aa07cc0828a771312287c5b3403f94ca0b7c01f80090a9d132e18f898d00de261441b89290756145c5558a5d17a20cfc6d081f5122512061d5879900de261422183730b4e20dc49483ab10fe2f4430085ff0c4e2ce41ec82a108e218546d8896c88870eac4428aaa863f0eac037898511620ddc44487988477132c23841c98ece19d429241b3863e1ef43e987e080fb01bc4c2896d0ae221fc566838907161e04383831f0fa601f40d5c52110be14a203ec92900de26143c081c912260d4c1c4887f07161c1c031882b063e1f4c18a877d0ae20fd420283ff12be06cc02686dd033608ec0d5800901a630442c0807d0886120211dc7810e0e144c33887650a4507261c4887f07161c1c031882b063e1ed4458806f130a15c4362823b039219ca11dcc530366009c1e8823a89cf039c6ee44d585ba12ba21dc43b0bfe11c2104c027041110ee14a879487730ee453c421d8e0a32520c9c06f130a29744bc41799a4e1c72041c46505ce12ba037c083127a064c10e898b02f201bc43f8979141e2dbc3e58389192108763bb817900de280c4588517129e20441bb821c85e3012457e4193832632ca166c5130eda0b743de819585e214920bcc98d02f2020c49e806f0a2e0cdc1a58347122624a434d83f9059a261c3b7895f01463a9c4c584050d861974234417982f21dcc40841798c421e5c394817912f22b443f88849032a2624116c9f917e50656041893d0f3a01bc249895f0ae613541ec83d5058a0dbc3b0875d0f22139c35a86cb0da6169c4c3891318a610143914183821a157a0bcc79715a201bc041893d0ace34cc3ce8b6f0f2e1ca4532887f08c605e43b9876f129e262c39589890d8e244c47e84fd130e0954567831482f31e6449487730fa9020e037862106220d041d68083131a1dcc3b7894f1d5a262c16f8b630e522a7c39983bb03e626243f88cc315a619744c34083875a0d0403785170c4221fc5018ab514ca08741c4808316e2073c21d408380de145c1a081791252060c1d68a03043a0e245328ab50c4221fc1168815062a0c6441a88090c1a020c0ca421d87aa1e0c1e9878510da13c4347418380de15cc4af856712f20d0431083ad0f2e2ad43948c7113122c743f8884903060f640fe8b8f058a244c0f98353171905e641b894f11de21fc3d5406f92da05e403741c794ae0e420bcc3470c7901be4b68179130e01bc49e81c7122622ac4948837129e1dcc4c6821d12be064c310887f18520d444bc856d16de0c8c1d283af16ee262435e8c7708bb10d4114c4631a8a13ba0e3c179130e01bc49e896d038e24a40f6c585069e14ba0e3c21d12be05e44c3862110fe20dc4a78773131a2cf44de83230df612ac1d783b1038e15442e4837910661fb40d041c7870e1b2443f84d102ae396417e81c70ed20b740e28229187e2624217869c82f305e44a7821d12be1b0c22e866f03d911760bc88ef129d05e6037893d12da188441b892911ce11740bc836f0f1912fe3598bf282f30eac5328aab16720f541e981790542066223dc65d0f6d1176037893d106e) (ReplayFast.packedGroup 6 0x14c28e85d90bbe047c073878d072e106429e8773045a24fc48a81f512a110663b98b150481014e3b7805284b317dc6b140538f1a37240298258848328fc52c897a80a736c402980c104822f3c27442598ee6030458a822d1106263c4c98951127e197416f8b27158e1db430386050b321ccc1b4846504b2081a209cb15147e319475642418bee13a211fc0e70831061e4758034823f1b7c2f385630d4e0cdc61380e70f1a1b540ee8539082603f40648187023e08fc12046d58dbe179c2b18db10d4e1b54372c34b122a24445f5890a8833106444b46df8d4e00443c642458eb61d8412286de872f0e5c46146a7935636842b183370d4e1b6e58a879906823922353c395163510060c2840086bf1dac1af859c85470a8c1b1894c8d070df441846538dea1bcc398848c8c9309641b446459402146a228c4510d51161e2c385308c5b15fc31645d18afe13642e888428c7f2164354462d89b22d7a312ca0f16e211c230bc7990bee03022fcc777124117b6339892089e7013436d84f30b122e9c5e58b9a80ff277c072807e8ba315fc513457b8b5a19ca2b5c50b0ad61f1400c854d17622d2431f446b85d62f5a11ec2490aee289411e445389fe1d843ad828d0dba0b520b4c79d0f2215dc139853102d23b74548813509fe11ac7114097812e043430b855f08a6194a22bc6cb09ee025404b86c705aa1d743af84ff0c92064422b44f790b21b1c59a801709ee33043af40438d9609244788233187e0a442fc803500fe2bbc60188bb0086085416a801710b213dc3af455b802e216431244818aee14c40c8801710b2120444f862519a60af45b54519869e311225cc6cb1af230fa250c0190849120e322875c89031b2c44f44579662383474e43f18ba2175401a43d78906138422b41398272084219fc3f11445095e1b18361025e04b43728257062a1e6c3028462853f0fd4598416b853e157a0b0cd5b082e15ec6ad8d1f097217b40b5816103ca120211ecb11152e30a20f7c8af0ebe08f40f741ff8cc62a6c5c4843903fe06d2119c4170d0d014e35c851901ce156c11986a707ae014c61984a103ca1a0c19f8c0289db13b431646bb8f2e1ccc5fc8a6508e11a8623887fb0cba2764553800d07ce288435086bb11a51be635987968c33186c30c801689e30d3c10b82bd11aa04145b484f08dab0e543c6419d833e06740be46cd86c20da43e3812f08e109d633182750e5d1606331872d142d09262c082488d8301c46b046ad815a1ab20c0c105136206045a542e98da20ba234ec21b05d10af646a82bd042d19de0d385d50ca119d63058ed916d9187e34e814311a600243dc406180b60182001c2db000512563658494865714147594327864e0caa0d1c34f034516362c6861e8bdb16342f644998b1a1dea09ec58d093101be09e806e8bb7176c0374139827201ba2ecc5d900dd186e30d806e8c27184c03746118c2201ba307c60f00dd17562ea806e8ba3174403745cf8b9e01ba30cc61900dd19ce3bc806e894f00842278d1c80c3129c030404793fe1eb2020c3530081000e0018046892b1c3c24a46718042232a327c8690fc918f601687c288db026423642218b1a0882127c587049d18d62bd86e688a70fb42294615934a2a52275c4eb134918362b98aec826b160c09a46018db23a3a1ccc5050731022601480888be30d3c39043f9869e0fe21fec02d07f9172601687bc8b4b00ac3dd44318da210c219cc339168d0b0e2bc82c28b03161c50e456f8d9a1b0223ec58508f9137e2d4856e89b71b7473d41898926062220dc71715b50cce30b882c85a30fb45f04127809a162409382d086632f5c1988a750f2d0cc64d387290d8d0b4610a804d05a102861a380a084971dbc6b142118b4a01ba060c77100dd02865eb89a7066e084449380a10666092c1988923009a0304168c6d5148a0b4475f43318422249c199841a842324ac5eb89a71d962f5c4d383311246357c5eb89a7066e04145228aeb0d7a0e94108842b144224c451f836c84232f5c4d38211020a157c7798a3f00dd0cc64d3833117ad106e49589a7066e14f4050841b125e2f5c4d3833714ea1e6220dcb6d01da297a199c92b0a7a02845eb89a703e60854575833312461af421a8cea86672f5c4d382150181092e4d38101066e0ccc1a389a7077e06b2062c6bd086a32ac65887350e6e092a060c9a717ae1b7473d804d15d60cdc062841b09b6049c27f8bb70f3a31d427084df0eb6304c733864f0e22030226dc9a717ae03143b98ecb125635340d6441b8b021624050876f165624c2062c9a7018a248420d81ad075601bc2f98a590f42249c659892a818b1ddc062441b8eea03120adccb309b2084419840c5934e03140ad8cb30be630343ca40c5818a01bc4958931170e2baa0adc0c5181a249c3e2806e818b24c42a58aeb17ae269c19b8c0d0b92249c2f880c50372248a062c0c5009a2edc27f858908ae121430884db09c20fd4733874f0b4a19440ad8035083601246b2892c8be3249c6e6892a8b9304144058ecb12461af45c58a208b1f2a0c20e8587118a146a2a5c34712650b0627082bf0e920b0419a4331820a0d4419845498f3e1d6a2a2c10b0669120663e848085670acc19a4543805a21dc6fc887a8a6f24cc2d6892a8947023c45f84a30a6d14be4c8899f0b5a2bd2275cecb0d61)) (q (ReplayFast.packedGroup 6 0x25e365879d0e322cc406080070ee6101c11881c5081e14141fa84f70a42169c3c883a905220e6c22b81650e522ce43e280971299103e74c894a87cf25fc138c4db113101d63b980c100ea0004005c00b04e1060610b834f0301002e0058d6286c3159c4be86b712fd0cc628285b51a5d0c3635b8a2080eb00040038773018201d4198849307ce141471b830d1332254c4968e1d16720dc416c8be30dda0d82186c505081e2ce45e9865d0e662f8c186440f9cfe255a1f3c87712ea25c44a589250cba0eac5ed87310e662f8c5498c3d03961312198c00100ea1dcc59984f084ab141422d820d025b1a9453287970cba1ccc359876d08ca11c417384af0f8e0ffc1e98e31119a09e418a4075800204b406087730d2209541f38bd7066238741d5807512410f9e10a8331074a0eac4a68603153a2bc2198c50514b2249c6258be312990956003831a825b00040608773025a25f470e8a58825b0304003877306361414188812d1c820eac1d883af129a180c1408af10f2a02ec39887b8825b001c3b980c116660c6c52c850510f626046258911129a1b143b682550d4a2b3c1738b3908b6299439986b308ca0c54257812d0b6a122c08f431b92962ab44b5430d8a0a24b44988107124610943b684050ae6316c3e7883a80eb0ebc1d8850500ea26042b38603141606743ca40758cba01d436281d11a421c0437f8ed50cfa0ffc044863c80eb19741d785051222218c569860305ba283c03a824c818f0cdc19840018ede0002007c45b02f100060008773162a0c6c18680c7001e000406087730a7a2c5422d8ead007e310a186c0010ee62c54186831b928a27e44a1430d80022d5c3b9800701822c542b28ead0a0a26d462140018ee62c540078001018e08c420381c509ca044448f8a931269044675688d706350006060800702221394000894112722dcc4a240019d5a1ca463880008223030400381110002250449c8945126a24dc282865d0ae62b843068c5b0f3207142c980cb061a0dbc5208aa51d5900061a086911d5a2344532845b07ce1da46ac8d2700021c7432e86ed12e2254c4b18cb70d990f9e1a083e70a0a1db416f89571292254c437815d0e66101465b8ae108e238c4689831887cf25d44a5873305be11943b684f50b3219221d4cb6b0e3d02ae65d892c801f1dbc055800f018f269c34d89aa801f0ea40558773162a001c2b287991d5a310c0638271001e3032063c7730d36031c06043a981561dcc36580c107ce0ea2203c69b09f90ea658a83a880a31c643ce8561014613fc47b84b910b2130c02843e7866e269c5e389aa87532964756893b107a2b5a007c371001d02ae00380c10ee62c543cc860312d625f449d8981015625321cac60f19650de66af83bd11310a5e14b87988607056c5eb42cb83420de215fc3d911b20f52151c4a909562ba214bc00f16710a1e1ff8838819b1db406689ea84e718843f842598b6a053c291420d8a0a101c65a41f58c16383a078c0f1174a06720f7c76905ae0b8437b8678833b10ec39c400b8be632ca003c77300160304003876f045905a616d84d48023355c165400b8022001c00586b90e3223c411881c502d21dcc0608a930d9625442fb87950e521aac3548bff03dd05a6008800712561dcc49083ab0c2d04be09783a88017004400381690ee6002c060819d041a2344630876f04b106b621585b0833b17cc2fb8b4d052e263c4a8892b0a3a264432d876d0b3230f20a6cc2d125d002e008800701421dcc0b48459009603040e18241073a2abc70e851d055a1e4c555845b129a2cec2858b4919f6002c0ce856a80eb33ec03a814c8017002c1f3814c833b196c11a41698022001c3b980c102d208340ce87a11291067600880070ee603040b4820d0aea1e840d685ab10de254c361819d0ede255a0cec0190f2a12844828731062a06742d7862e831b23440b4c0a10bee220c14b898f12a224ac28e837106c60b941ea81310b321a3c2f18be281c3263c361896080eb122c2a34043956a24fa003c18d0086001c13985df09260c940b480e500e9001e2bb85df0a6209cc3b989b1000e03941f6845500ea120457140438ee61dbc0c680c101c207d438c8ae3008609c2070c0c10b0a1e742ef80e109fe19640d381a500ea1634571809909c6114a0fac0c10bbe161429883f503e909c66b18603129a25fc69c8b388497248c493892f047f142c26441f580221dcc3b7818d038607d43cc87951bf6387472087290d8619746df81d1047e1b1c125423f922231cc5fa41f58c062534625837107562f8c2cc82a28387249c30181ac831b177c008858503ea1e743b980e109fe19640d381a500ea2b8c2c3839b16ba0a1c148840f031a135c3b080db057e070a0fac5df047e30cc072807515c61dcc008830306de032c58a876f09ca269c0fa823105ee09c20fac0110ee6177c61980e500ea2b8c5b58c1d134e108c0fa83ed123e248444e8646847f1dcc58a8011018216142ef85f50a6a07d63b9801109ca269c06580e500ea3a4457140539bb617d2008c0530022179c11f8db10ac626a40fa834f072a030412083a50a3a17dc2ec8aab129917665f68b248a3b0eac4a841f580a60e5458a80110bce36c42b181f4883306c42d2439d8f8a1e542fb897a872f1dcc116c259073a264a0fac2410181047e3b5859e80a7) (q (ReplayFast.packedGroup 6 0xe1c0cd8e7c87d33b540f041f9956233fc0fc82cd8cb6195419687a483f307e44bf41ad8002152c000800b133e196c35b89830f16331c0ea8ed50eda10e42a6802585ae009411381ad0a750096000865b1126247471d84750049078667f811507d20b3418a41d58002002c499886703aa248c2b984d503c10756000892d001624bc0ea893310ce12c448f83b90caa07841b68d61098e09fc50182fb062912c6000857d125e02ac685892d10ce24cc20cc10500ea16cc3c08709065a116c50187cc847319f46b2827d08310786000892d125e24cc0558b810caa342c4338049181a12b426087830f2e1e5434c85c704f6195a0eac0011266219c49384530ace31dc132854d0f9a1c240ea84c080170004005806192ee249426d80bf0985002e000800b09620d1c030857303c20fdc08b896912c621cc036890c83c30004030856709620d1c0058cc712fa21ec0368911110205ec077406d8d8a074476a8cff022a350476383150b920782030c4b1068e002c03083f7022e08e403680bf09ae12c41a3806107ee002c08b823900da02fc1fb81170eee2524589807116a501b6000899b12d23ac476a806c822f1cec369889116521742036c001123a38ec08b8a6313d6314c0368d01095609fc04444e38a9a1e3a030c0610016060426a42a383f208363d5893a83f3073c0e9ca0f0f49018600084b1068e002c4c1899b0f160a8c4a382d703f225a475886c31bf233ec3b685250cbe034406780610112074c680827f0cfd07e6000800b09620d1c1518947133611640fc84f5041a0db20fcc00105ae266c4498511123a38ec3b68ec70d9e178c3d88027046e07e431242a38002266c44986e11102144448e8e3b092225a408b89eb189a034442382a304fe0f8a248c73b06da12445e144b189c60004499886709aa002e00084b1001615842b984ed07ee25a44b18e0100921974690890d0da614b425b84c700e913b600085671d46331c551897c801712c41a384ed048e002a27ec1950135002e000857f134239c400586d31c6e14b44a384b713ce01d63078558801700044cd88930a22247403a800b0ce62562276c4ed048e12c2276c0010962260c4d08e710f1600042a580011336188427684f51d6225a436180cc89eb000474b8947024f0d4409344ed8002266c4498511123a38ec0058d2105021bfc38082db0fde19f43d4851f02b22bca258c4b109c7159c2b9892707ee248a258c4b1124e114c0008933126224b44338a0f0a9a318c3e544df817e252a26dc00112ee0e1c74144d78eee254a26ac09b06d912c60008933009212c426389230993183c4dd44c585da02fc4ba84c38eee252a258c001125a24cc02481071481123e00082471335122e6318b6f141e1f2a244c67312a501d632e8ed500ea2f8a243c1bb124112062fd8b9119ad081e23282070e89050615e814111a902962818ba30149115e4a9894b1482252222ac53d137e00fe1d9803e87330b643018be318ce0cc461783990cd61a3418c86e909121bbc2ae836888a7249428189268827141438a43e58fb211c407a848685f31d5440b876c841b1da4106807d19f6197c0e4c08903920be21bfc34d12110dd62d480058bee141459086af000a14842cd801919e20f84247429f868208c2069c73b19850306016865b0d6e0cb476a80d308ca03041f2429788c61f3c2b888950d6e196c2cb831510be3b4a142c371052d08c649c8571127d08b60cf837507a9034e32d86b711923b543b6862308e103060e9847502d102be1dd87f0800f2e8401f40018ede0002002c5bb06fd00060028001000e030420980af0ac21ac44d2843b09d6041418980d30ae2245463289910d7e1e542f98db51441034e229896e815f1dcc06080050e3200040038285015e16a42828521053e08b2057c0010ee614744a889930182001c0028413050a141438c822d1672116c12082310d962cc439486b3038a0fd43558ce10f9e2a4c2908525043602bc2da80d2850b25bc3d0894a823b16a42fb828508b62984282811c88a734443214413818200140008773162a104c51f893f12a20d0416f8110887b25bc6ae8938887725d42b8899287531ca4600439b87520af430c411d8a460a4c66f4005818200040028795000e116c555811d131e25c44cc85a90ae21414398839b0a4504760608001000a001c08e89750d3e264a08ec0190f2a1094398882708760e6408e85a90ae2137c276443b9556001c65e440f97f21db405dc0bb0f71101e60c8992872f0704319411d80022aac08e4005800203041cb80c10bee00040038993000a2ce408ec77312a100162fb896f0a0a263c32e860312f6181c30285f30e521e4c39986b308c211943e7881d023a24fc2eb8004823b263c4b78407081e04741a58e371229103e63086b0880f263c36280e1122a08546c4411d9106095408e8950800b1a444b788830a0a19743b6846f000a0ffc24583eb087a15cc3f043a991aa04140f984b10abd022e3808d130cf500b662e808a805700b4014802b1a12219a1cdccdf0a6609320caca8910cd060655f887a80031dbc000416585b20dc466e8a92812f15fc0c04075959e241462485130629014616e85c90329002e0e885050cba0a0416d82dd120a19f419885c88003000403a80510ee6002c06040518e32001c11886cb09ee025c2b0819100a1) (ReplayFast.packedGroup 6 0x251a083c50b0c0617f4357402b8002003401581f8818301740e682c911ea0bf41ed82dd034233f406a40a58ada142c052840114b1011e05f84d68057003401589bd008d01b622d806c808f0004015800d1cc639c43bb84e680570034023804900561b1405f805280571c1c38480bf045600ac1ac8319062a20343f487df070e0c8c59e845b075e16b423886050f2a133406081a10ba503060e88af305ea0a4c3b585a0808f0004006800b0a2e224c288891d1c76139c1ab845b0182011c044801d033e00942fb86310c5e00642ba81c08183017c25484ab093e19f468487670cc2197c602859f0fc602cc257404780021c04023401d8002116c449801d01120e144238af305ea19f405a814b029e1dac16d811f07aa16741f083af0c0a20e2044c00108b6224c1f1831500db1acc56f8424803b000444980250039014e3bb890a808f1ddc4d0402582ae056417e401d8d061732006c00d000224cc00a8024801b011c113800d125a002c0008ddb123e219c49986910112318c0298ab50f2e00742bb85f30ff215640768b8f063a0aac0db8204808f0304483814300da0004499892d0f061b143c088670016145c310804706da041a0a1c001002a24ca066c3b3077605e2060c001125a241c362800d10ce24cc348800b00a6376c631808908b600dc532868107ee18b449182990e3a118c32e87af062901b63398486801b00044968933001a1b1436189071246220403682f10bd901b600089331102049c24d400d800224b4433893318c601b411388811262041c02484ad0dc62b6437b8159062a169440f800d036206bc3b686530b2a1bd2036c92d0d2201b42438673011300044958bf9126614dc2fb8643147e23743c28019033a0f2c645406d800224b4499800b00da1e043c180710ce600040ac893300e2241c63188670d2216dc22d801d06320c543fc8089124602944938577006e064400b8299084a1ddc49840a5805a1acc3e240898f660c4434884590926249c52c83af07920822036c001126624b400580490dfa01b41b6407989fe1b4415d406d8d22116c0368923005a249c2bb80370322005c14c87770e3a0eac490406d89261ddc0e1406196fe19ca023c1590cf61bdc13d8550805b15b42858a590f8a153469482ad0339009657e85ec802b0db4024400b8002018400580a10002002c00a899b1b82263c023892c802b002c01286b1002a00b40368b4301c100b6000889312d23ac44ca86c3005a3b544008c5b17be03343b4865f00fa0222036ccff00da00ac1f4406d8ed201e200ac0011266219c49589230b7a2b94202860d1642012438487070f0a1d9c3b585090a0e2b842948c4f02aa1f3418c8015125e11c44838d271102247a012c00b01420004012806080cf16b41b640258002002c0338025133637044c7804798da254c022c777095900960058067004a00042b88883132a01b448a84eb0f5608c2012c00b00ce01140238cff004a0e9c03c83e90d6e2d0c4c840478002224c4cf8995163a2fe406040458002002c0338045137a33fc0248c2d008e01e456985411679011e6168181022a33fc3b582db05ba172429081430545011600086910016019c22c8893008a0294023404580021da43b582d7128e318400089951b8e260c0468019141e103a012c001022a33fc3b4876b05b60b7401285c90d6e011429040798ece198403c40a583be00044ca8dc70f16260c00c80a5141e153420540798cbe01e40e4404780020e9c4ca8511123a38ec76a85ef05ea0d947628ec701a2197c5ef86cf008e09dc044414398c20004248854080cf00044998867125624b457285bd0ae22c8402487090f0a313c1c58b0f0f9a0534493405194422a6c4fc82a90d15009676a876d19fe0454028400b801600944b880010c4221dc492897712e61adc26240638b66150c04d40258002002c0ea8025110e266c03189630ae6019c04d857f0c1e2d2c0f0406780023a1c4cd89630ae6265c443897d0a0610d463b854d00ce050c1a3838d0f49050e0a1815a80c7002c0ea802500c507e64cd80bf09ae123a0d6c5b30ce5018e000899b110e018c4be81ad03c31eac4a041ad800215f44cd8105188e01d2031c00108b2266c4cb88870a06159c08a81ad0cca199c1a381cf071a018c0448819081214920d6c5030ace15344cb8c77110e2c740adc5030eda0b7416d8e97046a1ee421640258c42002c0ea80251d0e0b340fc865b035a3a1c558815b03c215842b9811519fe3a1c558865b065a1f3476d8419126d056e76a89a702b611aa0fcc88b12ca15cc20281f90ece198432f8c5b025633fc04442cd80023a1c310889312d23ac44cf865b03f315cc57081d103960334400851300be1ec44138bac835b3a1c05181ad03f2196c74381151562078467d8503100225720fcc97f111625942818405022a183462d85c5019e0334367833c835b00043c589691d62267c32d80cc804b075400581ad004a0b3435b86c5111607e2166c00b03aa06b4012834700162ac467f806d059a07e629e891907ce1eac4a140258002267c000865b0d6e224c29e83471daa0cb4012876d0a0a1424311860f1912251c76d83e4804b000432d832d0b120b5c0128947020a116c03a41ad83aa0d1c2c484ff001606b40fc86b51ae2013429d84dd090a0f5c5e58441084e11e425d86510ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x21c23087f9104a05e409d892f1192089c188877712623034331818c82f324ac0a5892100e2110c15740618006070403b806100fa02dc02e86bd11922c745fc80871006046409d80b7044e0c443bb81c90cc606d2030c06102f204ec441815682771ddc27485f70ce5037e2bd8b3c80c3000c0e08077017e0c4411380670eee06140ed841f082e018436c8b611b7a042c169803501be04ea0c2c99118ca101c744899312c21e5c52981850b020e1c13a829c83b71b6434380618df60182033c86f12a209bc59e806712ad01de36c841d0af2315c03b851b03d2323c01a81db048634ea1aec9f906da07221adc9f903910d6627f86dd009a13741278bcb19cd0d163598baf08c500060008eea82c300040b0433d8002126219cc00116010cae0008548863b000429742f180022f5200fc001003d0886000822085db00043c4417b800205ea16ec00113a100f6000803c85b7000469242cd8002391a15dc00106550a8e0008eb0853300043c542938002333213dc0011d7509de0008ebc84cf0004738425b80023782129c0011cc1091e0008e6c84630004683420d8002331a019c001006505160008144841300046e34205800237c2101c0011c0d07fe000871283f7000466241f98002192a0fbc00106b90786000826683af000430a41d5800239120e8c0011be907360008510811b000404641cb8002224a0e4c00113410706000879e833f00044a3414b800224ca05ec00112ed02de000899e80fb00044ca405d800225a2029c0011305011e00083a08057000439340258002266a00ec0011239004e0008958801b1c244714009967a26f42558c7716de2c742388463101e1f9c385805d0595000e00080090006266c00680131b962d5c4cc80490f2a29243c040138002000c4cd8047125900260008003133600ac496400380020074006800b0a2e00244cf892f000600044cf8387111626443c2834507ba0d9c48c8943074a357a004c01d001a002c35b8ab100021adc32d8009126624ac1128bf90eb222e2004c0010d6e029c32d832d004a26545fc8471002600244c180531b9a1434287807d0a8d004e35b80a70cb60cb45fc8463100e11c4407846500ba017c1c2819f0ba6074421f8ca705ea1c340b483df1441002635b80a70cb60cb45fc84710fa2145c0048d6d15760b7406a40098d6e029c32d832d17f211c43e88517016e002406a8012816f14f435b80a70cb60cb423887d108ca145c0a5876b016e17bc0e083ad0f2e02f42f541c1800207044a3414b80020c643b682d705ba05a44a3864f07fa2c4424f842b07d504660008e4513f2052a012c119071e1e140c581d10049046635b865b044a22e41d8836680331ddc6064003911626446e2804b12fe054423b8cff00320c5408c80030f4504662a68118838318a42d841b58002267c19684651422118441289a11c0e06365c381b51535014e32d876d19f60b7400088931306012c1e8854d0d150076029801d001a063435b8ab1044e062e35b80a70caa196c11281b710920ec4340818b057d06de35b865b065a029c45c8087071620341298784831b014c006892f070e02fc56c844912a905b60aa8165870221920aac09d0d6e196c19686550f9a154c23f4053800200344cf865b0d6e24cc00e82270c42002c053805306da0004370865b0d6e0cb4053893308b6021c4018777029501f6000865b0d6e224c16d81cb002601f417a89e90cfa055410140538002267c4498e071342075c3ca8797085617cc0c285bf0ff6014c4c188750aad014e196846514221f140ff8234803b00740b2818d001a35c455880bf001606dc0e080530aee05b20e0c65b065a029c0e0858502d9070667f891116de2cf43e6846310a213420b6c1d102d906de48c8345167906360b2818d0bf1065617d88710629063600e800d1a1635c4497832d1702241c420886702ca1b841ab8071178a0eac3ab86810f7d00be3b582e70a9a1a2c2308471173a2094017854682cb007400686210016145c0b2804916ae35c4690886305da246a0b2c049001a24bc4988907181a36dc3ca84bf03f607dc6b2889b0f0627743cb835b04b50076000800d133e196c71d891d126635c4310800b0a2e398c00e80010dc2267c48e8e3b194e12a449988a30002224c0b28c2f07c50076000899f194e12a432d832d014e224c70381d713421e543cb8c871972061411a801d0e89060616c8a3282cb0dec454414b800225647228164821316dc3c040298766204c3cc400d821200a40a58673001a01c4427888102f32c540adc19506cd055e49f83ad0645053e4a88aaf1c7209bc4688881073d052e08482270052003408fc673002300044ac8e4505b20dc459c8aab05ca1d5c15087d7100e0042084c029001a042400a89bc82130004006867309cd00ae05f84888053047c015800d0052126c4408777031900a600580290aee091c3698a270e762fc44488b291b2613640848558805326f40248881029600a419c886a829b1eac49b414b937a0124440814b0c0608320a5c77711a1050e28586030f8a282c2a680190339047e015800b0002050c4c180010da6047c4ca8d5d147e190c4a383a50e5208546708b290a89047e3698577023d050e000850b0c061f1452c8729074a391c10a83ef066a10ac76b411f823e17cc373411f80021e5455a87290d8e) (ReplayFast.packedGroup 6 0x394433814b125e2484083c3ab149a1a042db8087810e2bf2072c01101ca072c05b801303aa0b64123812f19e20ed4555859902620be423240e580ee004407280710032000c68780cb047a139417b40e5817e0356437894b02ba026a03bc019000619bc12480e500ee052c490807101a901de072801900ee0042067c05303aa296203bc589000609243108077019e004a072c0190006092400880e502962484604892481cb000c00c857d0022030c05f80cf85b2092436b84ff016e075405e83710a0a0b941ea82c5033619444fe81c90e1e1cf42aa40c38006092400986c112950046339801100321884001866f019e219c0a58921018601c41d580d50a2e1e0c34082af10da12ac2a840d58756249c0a58867124a073c2b387830d020354436880481ab052c10e892710ce249422981cf141e09942a6878f0aa630da067c0110032000c06780d500a6004c0ea837115562ce45b782d905ca0f543eb87e70c4203940d08ae70179035606780190022000c03880d501cb23c42e78585021e14d461f8da501ca078a06ac36d01a302fc437894b129a255c0e787830e0a074a067c0190022030e00186cb00eb15fc50384b700e900e627f84ca802319cc00880390032030c0a580bd0026075414240c380e2030c4338925125e248449384530756159c3408783076a21b427140c38c4201de05f807112aa21bc4a6894b039e0bc463b87830b8e1e9413c826302ee2c740cc401180720064001866f002201c403b8867124a24bc49083ab0d0229343c185c5010f21b44fc880480ef006401c801100ee0db405f807112aa21bc4a4894b1886255c17887830d7a198c2e287050d3210cc3d240118c1e052c00882271966051203bc077125e24841d5836d13f224c203bc07100720db403b8087017e1e0c08a8aaf12aa242c4ab8b1d0d7e103203bc36d0032183c03880190afa000c36b80bf0f06156462186fb0d0e01dc7568411021500e6339803880771afc35e890c8073006400182490c4219bc01d803910ce052c490892700e20abc3c18b6f07560f54255868104da0f4a01cc0cf00721b8406140cf816e0174029801303aa004416e83b516de0b9435e856d18ee2a4c11784ee818702fc4aa80091299019e08780771b4900ee00c85cf000615dc687860f1966139458a803b00ce01dc061892f120e228448f40c382b607da03bc6d916c1019e28d81630ea100ee2e78577144a183c68780c30ab100e605f89551292253462181b912ad006601c892b00fa00ec00c8c4712dd006601d803900fa24ac1c388830032000c03380df13261e1421485b9084a213418440678006006401d8039110601f449581c100ce01dc1ce87291b56055a03bc6b90d9623c4300807d070e19343bb846d027a005c1f9831f150a2d82033c03900ed00ee09d80398032000c03380390bee03540a580bd0ae200ec2d48b2101a2033c66f87a1189e04cc530824c81ab1a442d6810701aa2cf408ec8670136249201cc00300321ae4478806703821b2c2fb80391aba1e540cf87291b562cd41478e9c8073000c00c86b911e2019c0e086cb0d22041c326850100722dfc37d84b91c0500e62fb86cb00720472083c5ad00962c845bf8b3d020e249a01cc6cb11e2180432687770fee04f400b83f3063e00e45b0411d91a21e543948a7c80cf047c08e811f037619cc0338486823f053c0bc814b044e047a0bcc673055e05e42de8086829f089c0a7811f0295053e00c81850ce605e405f814e830b000c36587f70c3218d2084c84d02120c5209dc07d125602fc3398950823b06ec339801281bf231c0df8c4081ab0c4c358401981be06ec00c80030cde035408e892b00fa06344a8411d800619bc00c80df01aa06ec2b8813b040a047405b4145859a051209dc5710309035606a896e81bf006406f813b00fa25bc495818d835a2cf209dc0030032037c337813b01aa061405b8357023b0474339408d9192014c1048299011a2adc51587950d26103a0c2c0030cde16f45728a8f16421e14627827f168624bc5018b1d0f96118c40287cf095206aa06ac925017a21dc4b982ed137a2eac464838704de2c745fc85c108c620143e7827d05fa0bd405a80d4827715c42758925017a0e1c49c83dd0f09037e06f892b00fa220c28e832281bf089c0bc8087002216f4157408789be02f203bc92b041e01f200cc0190376000c3378077010e037c4c8892b00fa220c4bd8915163a2dbc00486bf0cc61cac5108c870469037e025877702762fe40c688c9163a117c3ee80df116a0eb40c28967130210d42fd8c9681bf107436b80de831b222c497826f1339037e06f81859b9a249c43d826e81bf24c456089bc810f00640dd8077010e2644495807d11062c74339833b04a1021e00c81bb00ee000c3bb881b010e02dc0e48b870ce5021e33985f70b5a1e542958c0d10c20a546988575164101de009807110de25544a8890b0d7e1e142e185ad0f062c74206836d12ad01863bb813a8033018403b892b124e05e400c878680ef0184113807702761ddc0084077810e018405f807701be2a240ab8777116a09bc72740df844e0c443bb80df030901de038895100ee28641b6408780c2000c36c841d0cda021c09dc0b704122cac0e44087904226f203bcc431c4901860e0800300ee0184491892b125e1af44648b1d17f2)) (q (ReplayFast.packedGroup 6 0xfc6ff41278aee00a44a140f98006001c2bb811d021a27340c8834d01f21ad4743813509fe0c940f382c3002e100c105808e81f32ac41bb8a4d15fa0eac1e983d50b7216dc43680f8823b089c06b410d8006001c06fc5cf1b91001e29e80df000e043408e8d711562049c4cb8917114a2502093c09d024e26444a18de908ee32845d082df1a4e17fc0be4127813a01c4702411d9ae22ac44aa8935121625444a98841174623243ac87cc800f004c03e819f03c2001c3cb410d844e035c0868003022701a4743410f86ee26442218a4c821b0ddc06f8b15149a1a045588afd07a60f5443684ab01f30c6434740df81be02dc012807d0cb61adc05380e500262e841888227036a1e841b640df81be03960018141184d037e11380d706ee036c3c285ad0b7226444418155131d036e00a8afc81af2554437818b12a5031e17580028187113407e40bf876e11fa05cc9370ae624e2055cb7f0f0216cc4b740678eee072201cc64110f5002e3058c2a8007000c4d380c701ae02e4493892f00ce188400189a706222f5c1a5800b0186248c21a86bd0ada19d405f8609163a08a2005c00306962f5c06b80b9124e24bc0338621134e0c44005892d015600e449184350ada19d405f8609170208a201cc58500721b7412785e106b102fe2b680be81af0d1c00140c58096082402980b700ba02fe33a80c48173019c0018303134d0286321872b06e901c66508ba11171019e0508002803f16b44b74011933a223c4c0894512ce02e448d40098dc22012001c00300ce039400880090033014c1668a58801304c427e80ef0ace05ea001c0710012019c07280030022006400f86910006028c05f80530f8a0ea45ce40bf823a0e1c08989bd045628c430181430942213200fc6cb017e13fc08d85890ade01ec08083bf07860cd4011813f0652035c00f806a817f29f430e835116122dda038c0e500ce0024008800300e203e40e180030d96037c39f821b182a0fd420980a3017e072c06d801281f31b2c4e240718012006400184ff024e125403380e50022070c03880ce81a32964029407180e2034206dc053017a07241cc801c817f02fc49289270b6637e2033c0e50006002400c80db00ce0d5435c804f021a069407c410d91e21b2c42c85851646069c28d806b006a39ac14588af0906369206dc00301ca002400c86cb0d7216140878233187e19c407e84f701b6069450440f9812a1ae4365804f01f218ec39f40f98b0a1b2c03580f9032e11f2072c0030032002408680e5026504c609889248267000c365864d10b2005c7158e4d0dd633843fb8e35026604ee365875f05a22cc2099c71b08423052086c6cb0c9a043404a862c81f31b2c61f80f90ea10436365864d002e38d442c810f0aaa18d205fc0bf10de026c4a540e5812a1b2c326862c80ef198c3c086f10b222caa004c011003201dc004812f04960e1c072888b12fe25946f28b3d0f0616e40a180a510990396310838704562cf44de8a3108b62c7417d85b70fce0b2c18a400980ee004400c80030cde11641248009029624bc49289270b66180c0e78a591bf2335c1d783b101c900261248009039602dc02980bd0c06296463b83390f2a0ebc1d884370d2611940b48ad28013092409d82490c4219bc623896b0f8a1cac00440c38dae13fc2c480390a7601341a884e109f2399c01a81a709e5019e00c8067000501de00c833300ed030608683bf065d01de03b801102660304433814b125e248c35e8b1d018624946b08cb707120652061c92f00321ddc60689310f2a28842f980c28183004400c80030182222c05b83870f0a169c2d9832312e608f472540c1827a04cc03b80110032188400180c10396017400e8145163a116c17d87e7029a02f42b98cb706620c541c182c90979030631080c10afe01fc13583870f0a16dc5188b1d032905362bf807f021e2c446148105047a1ddc16084d90c6e18e45de413d80220064001814d111602dc0a7816302790536099807700220064001814d163a116c17d87e7100e089c310837900ce0b340cf80bd057e0b5c57381a082c7058c11e414d80060de4033813109fa15cc439814c80cf019c0b1c5dd0bc21802099c07706ae004400c8003049204cc433814b125e24940adc5b30a0a1e143c0838907162c74678845b02af065423884a9093e29843d341338032000c12480110266053e05b813b988e25ca099c003003200440998077027600740a286bf020a0d0c00b83bd066a07cc3bb825a8277000c00c80110266092431080c1988e21dc48783870f0a16dc58e845b01820652099c2490dae13fc138853b088e005c099813b111602dc09ece4b064504ee09d82cd06b504ee623813082671c3c6c2413190ee1eac49c41078146041c089823f10e6026c4ad411390f6026c4b541079116026c4b940d58eee07ea061c42b14a101de03b81710022030c06a81cb029602dc0ea82d90eaa2a4c0c08253076a33c40d78131107103560618011000619bc06a8867020e24ba06ac0bf018701dc00880190026248443780c301aa04542bb8191162a0c8a03bc01100ee044c0a54119914a067a089c0b700260ed4678811908b6044a08fc9550d7a2522072cc77086e08ea03bcdc3002201dc072824b023e04be05b8053047e017208fc0bf022b25544a6823f1291039600880030cde) (q (ReplayFast.packedGroup 6 0x2cd43ae875b05aa13ec1418a3c81e3037c0e080070da2112c6168ca304ba187437d82b50a59037e00386d101af000c35c806901ce0d3c34e88ac815f1b4439d88c70e1e19b40b38ec308ce0caa043cdc90005016e07f800280b336cc001405593ee026a028cafd098e252a01fc00301ce309c3c682911b0d003e04f8002800f000c01f800f03aa004c003805900a202f452c80530a0a02dc0e58055003a028467889f9017e0ed459c81c908c611c4394870f00b601742b98cb70f8e0f541e982c904b20c5202dc0030dae13fc336841b0d121d7c20881e505aa0ac408582b280b3000c01f800f0026001c0288003155a0c2c029405580062a841018b38807f003c0ea803e80a307dc55082031d5900fe1ae80b6801f015402c8b15007e25544a182df06ee222c007899d0f0a1e0c10e85b704ad003e370800e807f0154003805100b6021c33786e1007d016e02d805180b22c5402a8007015e021c001866f0e1e2a84541805110d621cc5598862815f016449a80af18862b1a057c00300b224d44378b1500aa001c3878aa11506242c01d8949012722840fe8b030ed21dac17082e3062e1cdc22d842e80b30154003805912aa04340498c0912e5024e5568a4d12fe169c11e4077868602b202cc00300b2015400388ab00ee021e1d5808715fa293467889f9017e0ed443684ab1c2d01de02a886f1886255c48580770d7e1c143818a2f0329016602a80070cde1b8402c805b007f0eac1bb80871ac22bf45268877007d016e02a886f02b6252a02cc0070dc201543378cf108b62c7423088450126049c57e805900b61c2a049c0030e1e2a0c185811480ab02bc02a80d712aa25cc4a180df133a024c4bf8c17039e07d43988733010e087428a409381ae015404986210a7a04ca06fc0d712aa01544a182df015e25cc58a80930c421b840998ead14ca03c206bc10f00ab01544aa86a306ee222c1b6899d0f06021c42687970eae1aca02ac0550d7e1ad4003836d0262229c001405580aa02bc01c836d0126188405780070cde037c06b8d6318ee1cac3318a21153627e43058bdb16f614fc1548461099e0994412840d091a1bc202ac0930c42001c29e836d01be1af435f8055023e34c459c405580060db402a81319216394459c40df800e19bc6b180d70cc62a6c4fc832d11f1035e7208957111e0142049c007015e043406b80df162a09744fc86fb012623a400140939c16024c2de878506da2d9206fc003000e0db4057825d1ac61bec2f9821711aa322408288e91be605ac31540af8006037c057412787560142057c10d015e043e58a80070cde1e5c1b68c4310c20142086c10f12a902be05780d79c4a1cac1b6839e815f000c1858006814302f403e8571014100ee01d89650d922462049c9730446168a005c78506de05041834007800e002c0098b39019e0432005c00b132e254c4438e1d00a329340438afd13f200fe43684ab1009002e003800b11162554351897f06ee293409380870886027457e8a590e0e1542005c0070cb61adc5588225170200fc02f816d00e2014400580871171017e4a68de71296280c5b785670f1d00fe00186b70cb62e041128ab1000e00fc0b6807100a2002c45c83810f0a169c6e4805e810f0eac340405f8a3a1a02028c97b06ee0eac3ab8272807f000c35b865b044a2ac4003894d16de22e41c587850b4e170c6e48950805f1db435286b70cb610e4173854d1da60ed40288287005d002600185830125001e004800700be2c5401f899712a6221c043403f8012017c58a800701ae00fc4458130807f002402f80d7162a001c29e86b7156202745c0803f00e2049c05740d7962a255443789350d6e035c42081fd0d02350c45c408387660b7c0418b26826725544a183b305be37a4041cd2714ca020a057c93904460b7c057408387761d12004c00900bf009405b86b70cb6001c05e801303960ed419681d51672080c02f8d6507fe0db428280bf0d4a020c3b6405f818e009405b86b71672080c4fc865b065a0ed405e81cb10da0db428280bf05f61a943b684710f9e20fc17385470e1a0ffc02f86f71ad100260038009132e254c4438e1d010f25c452686810b8a021a004c0070012222c4aa86a3026325cc093c377149a1a042e2809d15562ce43ab88b707a5002632d86b7170208945588655001206541ca4009818e001c00480b70026009403e80bd076a2e8446481d5045a0d2414b410d86da080a004c007021a35c455880471c3e000c32d825d0e0e1c245c0832d0012046612e895103f23a4c39284a4821b001c11380471c3e1adc70f804701cb2ac40c54047932229a457a400982da0e6a003c009000e02dc009801d01ca0462003c047001235c455880070a7a234408e810d007e250c57a83770b262dd208ec0df000504366b88ab112aa242c4a9865501f32e044208194808f0394004c007001202dc012865b0d6e004c0e586210a7a0ed41968047033e0b7c5938b6307761db41008206808f000c01286b70cb60cb400983b50aee273407c8227054a0dbc0ea80470eae0f4c13588b281f3000c0f381dd19e6061a004c00301f2001c2bb811d021a27340938e87026a09ac58a8131110e293457e85b90b6e0024024413186ee1adc4a182df0261049e55880f9000e0474086853d007e049a098cad9001d00fe05f816d1282) (ReplayFast.packedGroup 6 0x1e0a003c6d7170900160aa89908003001c0028087067a00240038005002600b40018007000a00a404380090d960254009837f03aa00dc3cc85f316721ca459a806f00020fc41ca80dd0a360b3c0af821080df1b2c0e082090c9a360a01bc003010e1b2c04a88f1006a03a42ed8539082e01bc10d8b370e9636046c74029800e0014004801303aa00a452c80531ae61baa014c0090026001c0028029005b067c16f81d5022100a635c80bd0d9602545bc803506da01ec0148053090201f40878b39067e042a014c44b0c36060a002c0090026072c0038691004a0754002805d0d862ce45558729005202f41518573005a32dc05f850504aa183471880790e3a164c0cf82ab05420a9c36383d306d2007442e876901122902016c0070012004c0ea8025000a01743618029017a0a8c2b9802d0c421a4401b819f05be01e47408082806f001c004801303aa0094002805d0d8600a405e82a30ae600b40e5839500a60a645b7836d03922b3c096402d817a2aac01281cb00fa08245fc822d08aa067c01681c904ce1aec567808b063100b60018bf915562ce434886e111021c7400e82c714e60f4c1ec81c506de189c1a78696805300240098025000a017436181d5000e00b408e80cf0aee00a40cf8037067900b65328aab004a072c03e85f717f208b41b681c904ce022c23d802c800b00240ea8013000e01d405780bd000a2964029818915fe26ea057c07500120754003801b01a101d600481d5004a004c0038691015e02f406984c9041a0a6403a84c900a62dbc01281cb01be0db40e681c904ce3b4c09640d38012004c0038b3915561ca46388208815f00240ea8007023a006c104879880eb067c16f828100f10016282802500fa15c42fb85a9000a28fc32e835f0ed9017e28285710bee16a42fe8004805b0c542a986f88013001c0168087067a00b400480af000e1b2c04380d304ba1e0c1b78b6500ea00e406e82931d5a1ca43998cc303e62d8c1c4805e81bb000c0008c230a35000600186cb1a7e2cc415c800081a7000c0168009015e001c3658d3f010e025437d817316620ae40648001162a000c59881730d961e5c3948d1d19860b44646821e80031b2c04a83f1187e2cc427b8613021e084401a8415000103260e089f3035102be064802d015e001a064c003000e00b400486cb012a021c478803501d2176c29c841700de079459b8a05187d01be03780c9092e084471f8669032e394a057c33d010f1b2c04a88c704c2034a016c02d0012021c047c0490f062d941bb89530cba115a043c02d009200243c18b65095a021c66c80030b4e23341fa8694810f0ddc4a486c312a500b61b686e10012001c34880af005a028c047402d80120db405786e1000e1a4406e802d149a169c043402d929200b44a640dd809609041ce80dd055a16b45fc8c4f033902be1b68009015e03cc57e86e1000e1a4452680bf0b661dfc5ed83ab15560f4c26982a1033903ce0ae8949129603cc4a940af800e0db4370869101fe2c5405785771d5a2344532845b0be606742ac82ab054203b4190829307a502be58a86e1147e02ba07fc003000e2204278403780061cec2bb8037139a06440ba855b089e128c12f81d906e503ee4ad802d12d503764bd802d12c1005e00181750e761b4c3fb864d1652338400b80dd0bc903c628280cd856e026a00fc5b3003d02be0038691127e01e44a840ad8be61d4204cc003042e235410d80ad01b2388203cc2df0199002603c86fb000e00241fb80fb000602bc27f80f100120454003807907ee162404c86fb021a146c2b781a701c617543c1836f02de2cdc03740998df6026407dc0ff0f010266001817501c6069c38786fb0782001c33b85d50c26184432c8753043207c46b74079800e02bc08a807300121b441fb8079021a02566ef800280f3000c0578589000e0fdc08a8073001213fc368810d16f22cc461f856f006a0fd40f2811f082602542d380790a421e141bb894a80f3293403c40958006069c06c8651012a0b543af885901f604dc09182ff02dd025604c80950b19047e33b86130c2221642398016821b01243c1810d16c901e6768894a80e713fc368873b0bd22fc403c8e3500e5045605780070da2045408f8127800613fc2c48eab06a601347378485097600aa08fc003022a02bc5368174822b02bc00380f7800613fc368858906a6013429d8b3f0862111408a80d9119d023e0a180ff1b15002600380af01e20024047833d0239023e00184ff0da2023c2f480f7051a0a2c6bb408f8006160c4e681748013000c00380af09fe1b442c1874701e23ab4394800919e6079c169875f0512355445e808e80131b445948008822b21646a48016821f0fc43098138821b00e457e894b129a122c4a940ff8b660c6a078c003000e02bc27f86d10b120d3c03d869d012a0694411810116d2048c32880d90b4e11142b78bf10959037e0018215069a0ba2057c003000e1b4406f8b1501e2043c01c825d01fe1bec08681731662377c5bc80af07ea00d40eb814711a229941bb884d1c921d5c1a2410f81e2037c0038c2d19461bac3948eac81e3037c07880070d72043607f8b150482036a07fce3911a103c600d800681bf000c0e080070da2037c078825d0df603fc651837f1662377c70184671c4a042e3948e9c81ff1b4439d888117e2)))) (q (q (ReplayFast.packedGroup 6 0xeb45bb821701890056002807d001e01d4003c2cd147d00160078015000a000c04f80071d0e01bc28285b3019a000c04f80a3022e12b2003c003013e089c01080070052015400186d3013e24e41d68ab514b217cc035896a800f000c010809f044e028c003821318c600ac08b8049095a380443485b900da0422015c21301ca063a010c003013e020402c8106800b0054007802100061b7427f8589009a12141fa802b013e001403283fa8043000c04f86dd09fe162402684850a760fb423c802b07f2089c01080299562026c4b8893912e6116c6318341036d008600186dd06a601347378a6d006a13fc2c48485097614ec1f6802b07f2027c01b8071177e03bc1eb8651075a1d7c0cd8e9a802b00a4010800f002a00bc070806f00be2b92017c00f0052005411380010eee00ca00ac00306a6005458d836f00021e142d6827b0c06010a014c0210382003c02c8029003e1ac407880468053000c0008059184e1e3400a836f07221e0c01487850df616b41228729010900860078021000601a400f8227005e03c4025829f0ae2220c4c781df00810086001800f00d2116411384eb00b23b2c031802080f300ac29d80b708560c3203ac00300fa01a405e857100b23b2c05b82090f320ebc046406f977225c2035c57f0dcd0196001802b013e001401b836080b32ccc0014033818e01243c184ad07160e246e080eb00660d041d680a90cba1b8c37b85a4808f3a1c3588ab112e2256c4b7882912e6318c23b8d1717f2029c3e6872502a101060c58990805f000c034822710ee25c44b789390682062c4b981df156e25aa010c87712e225bc4b589730bf6062c3cc8655079a0ec41d78396802f0174110800f8ce60002003c04100e100165d989728003000c0008337000a00844d58909000200840028017005e26ac028800f0056001a017c003000226ac0158051066e045c0078909011d00ae00186d314da03dc0ba8126802f00040108b15000a070436d8003005e00044d58337121228b400186d319c22ca406c801703a2377200bc6d3008e1d8c3ad82d3002e00aa023c4510a0100be00089ab03be1b6a014c003096a12cc34a4023820612dc31f402180060014000833716b2008401486cb012a35ec017804f008e008c3568327034a068c3ff851b006a036420a8b30808f000c3658d7b0e8237cc74e80c3065d00be00186cb1af613fc2c4807b0ade069408080d9024500a60008337000a00bc5ac8021007e00b40238007800e00a2023c003066e1b442c4811b00f61a7401181a502020e9409180d9088a28ea010c003000a000419b802f16b20084365809517b2011c02780c90a36191434280e3025201942c540478d9600b46ba80d7008d0086001802f00020cdc0028b59005a35d402380e70f1a309c45681d105b6008410d82e908461a52023c34b008d00be001800500020cdc60782bd1be62da40828a470131001e05180050d2203cc01c8165013625ac4ad897101f6029404e8108800b000419b800513562c54003806b00de01640008071068224d44a1886b127625041e789390cb600ba038c34101dd01be001809f135501ae36d8000800f000c00089ab066e001c2bf806f0db207ac6818ddf0ad20c3c0358231034e02b43cc406f8002001c4d58051001e01041a0893510d624e404d80da808326ac01b8341017100de001853b0dba0102003c00100a2001c01b40518682067a01bc00106820a4c13b8784800f000400a89aa800b0004002803700a235d401f806f005a000c0008079066e01c403a86b500761afc6bd8ddf16f2242c01a80e3034e1ffc07e80070df62bf203ac00100e201e43208c7706962c7448780750136243400186d709fe16245bc836d1bbe358c01a85f30ced01c600080790c8201c203cc34b123101c60008c7706962dbc58e890b121e245c2388afd04ca0032037cd750ace0d2c4874051812e000a01bc003000a0c440008337044e00dc05b809f07f2020402c80bd00ba014c16e80251d0e31dc33a842d0cb6187a01bc00300a200dc113800500020cdc1fc80591d0e01c4083806e80e3031c051803912aa265c4b2897312fe1a8c1bb8b39013a04ac2818a0f04ca2dbc28a86a503660a9c4e4406f81462c74037897112fa258c507807480df031c58e80a300020cdc32d8655065a01bc1d58377155601c403a896b04e6280c202817f04720d8a03ac62116de1172038cc630072028c4ad895d04ca2dbc45c406f8006252c6f38949080a11a2028c0030102001201bc003013e0012016c34b00390016002802d006d011e48a8b0f121d00de3728000805b000c2f882bd042e00846f98b6910f1002600f8b44800b001403e81d50012297402940098006001400080b7066e3b2c15e88d5042e01740f983c50d7a02442158a7f00b20092002c001066e00b4025803700060024455811300062ac40028d970f1900b60048001066e005402c802d1d963a1a016c01f15620c740288e1f04d21c243838cf1014e01c408c400980020cdc00484eb005a00de01b8059008e1adc70f40378006011c71280370e56387c550839e806f097401c865b0e121c1c053832d023201c44bd896f1d7200ba016c00900020cdc765805900530db40474009800622ac00440158746000a009c79900c6180c4b54005931e25440b280048013000c3c6836f002a) (ReplayFast.packedGroup 5 0x1462002c0c7000a002c012802d002602f4006804f00ba0a8c2b9801700360b340cf8a650f2e003c22d85050576296471880b10326374200dc0bd00ba15cc188800f08b60aec06580290afe014c5078a590c060c141d78c930f7100360058013017a0094002802d003a0734006801b059a067c5328799001e116c00c860307ee02dc58e865b03fa117c23783c68037116405e800106ae0c44010804b016e083414c8053163a196c505854d08c61194769876d0f62009c015801b01760c12015c0c700a6083405e81cb007a2ba405a83ff05de1f040d88236803702dc58e84710ffa1fd4188862100020d5c2e5877702b2054c0e4820307b6321c14d86a08027000c0058025000a073400080e70026013c02e801b0b0a047401482cd14b2014c29a8d5b0bba0fd46ea81c50eee099c33e402980060d3c09280ed020a014c2b683048037002c002800100fa006c1668a3f0ce5006e001807d01ce0d3c61388ad037a23540298b4114b9004e0058005039a0004339800d006e0b3452c805300360352006c003000219cc005807d147e0e94166821700420182005c00d000a002c4d5802f0c42000400780450b6616e42db887712e224e4631845b06fa0c541d68ab50fd61e5c0d088da801b000c017800100523722005c00d005e001400780010056002c3bb80568017000c01f834f0016004a015c003007e0d3c00085b30b7216dc020887712e21a44631831500da03ec46a8105057a030410d830110a900360178005001e00ac0238459001a0fdc01985b317cd003600189ab1ae2010400987810a7a012455886e1001a245c4cb8941172a116c1dc8cf1075a348c5c7804d88be0b8c1e3400d93561e1413f845b0716003445c87b31c96246438e802719361e5a023c003005e16240738001005214d2015c00f005e00140008021006e012c009cd710082150c023809b0f0a004c4b8897307120ec4015404b80060d3c46a8c0f020a030403b4047808235c46f585430f021e141c5827f08b62c7445c819512e2073c4be40418b6616dc43b890f12e203e44b940378006309c3c68291072604d2019c7810df601cc02440218042000a017c001001e00bc00780010066011401ac0030b4e16b46d8893f075a0902019c00300021e341b78777109d00be47d80aa80570e2c45c40298b4e0112010c6d100f600561df8822800b000c113800f000a072c0128015013e02f4282802100ba0a8c36185730c1a38c4292845b00520144166819f14b21e5c53280b103de153a014c003013e02f4282808100b2014c30181fe8043000400a8005004a01e4033401580060014007835300fa005451f83a5059a)) (q (ReplayFast.packedGroup 4 0x4c00a80171a7e007c5f380a300a9007e00186cb00b619342bf84a70ba2008c4fa80d90e8638d4090851b0275005e00186cb1bbe039c6c3401580061b2c1a7851917b21c6c00a84f68027000c00280090d96377c007800d0002016c06486fb0e36004628c80ab006a1e02004c00f001a0004002805b0cde002400b801300361ddc00884e90c0600c2009c9ab002621dc487895b127225cc17980928037000c2bf80e71ab601fc20f874c802f000c004800f001a0004002805b069e07b40838141181e0dac18340098006003c0068001000a002400d81610eee005a00dc6b1003e03c421e40098006000402d85190e360024083878d06de352c0e3400980060d3c0b081410011005e27488b5075a3922006c003001e00340028eab0002002c2c7866f002e00e45f3809b098e358400980ef0df609fc1d6845b00e629943e58ea2802f000c0028eab0002002c4d5800f0b1e19bc29e83f70026243c49c897308b60eb41dc89d519e201340fe4013818e00041ab85050b660adc2638d6104fe116c501801314ca1f2c40281490952127c2938c050166301a009ca0308b6131c6b0827f0a0a16cc15b800106ae0ebc7258cf102ad0036002858f000219cc00f800b0f0a1e0413f843d0a0a03c402f82b70086116c30287cb0eee10ea005c00316f2) (q (ReplayFast.packedGroup 3 0x16c00e853d08b62c74678845f0fba0034166819f03fa228417180f4801b000c0048001000a016c003801b0016017405e8573001e14142bf804f0a3200a42f8871b01962b7473a400b8002001402d8009003a02dc35f800b01a9001e00180090002001402d807d001e17dc00680b70d96025400380c90e3614641668798800f00240028001001e01f40058006801b000c03e80a10b1e058402e849d00a50026001800d0002001402d804f00121ad401d8011002a005c69f801f014600e4339809b17cd004600180050002016c00680090d6a025406486fb0e360044339400980060034000800500b6013c00780090d96) (ReplayFast.packedGroup 1 0x60004002805b0012001c007800b0d96005400b801907ee013c69f801e8017003c004800b025e002405b800f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2397982 : (runProg 6 (evenMask 217) (s2397982,get4 s2397982 0) p2397982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  intro h32 h58 h59 h60 h63 h64 h76 h120 h125 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u96 := (R u32 Z1587 32)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2397982 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,(R u1 Z5 1),(R u1 Z5 1)⟩,Z913,Z1704,(R u63 Z2392 63)⟩,⟨⟨(R u7 Z294 7),Z3922,(R u7 Z294 7),(R u7 Z294 7)⟩,(R Z1079 u150 150),Z1849,Z2579⟩,⟨⟨(R u76 Z506 76),Z4006,(R u76 Z506 76),(R u76 Z506 76)⟩,Z1309,Z2059,Z2760⟩,⟨⟨(R u7 Z703 7),Z4127,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1491,(R u76 Z2258 76),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3663,(R u65 Z33 65),(R u65 Z33 65)⟩,Z947,Z1741,Z2435⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3946,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1120 7),(R u6 Z1918 6),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u76 Z575 76),Z4049,(R u76 Z575 76),(R u76 Z575 76)⟩,(R (R Z1347 u59 59) u155 155),(R (R Z2138 u58 58) u170 170),(R u120 Z2794 120)⟩,⟨⟨(R Z761 u12 12),Z4160,(R Z761 u12 12),(R Z761 u12 12)⟩,(R Z1531 u96 96),(R (R Z2302 u61 61) u173 173),Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3811,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z986,Z1773,Z2471⟩,⟨⟨(R Z391 u137 137),Z3964,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1156 71),(R u7 Z1962 7),Z2657⟩,⟨⟨Z619,Z4070,Z619,Z619⟩,(R u60 (R u32 Z1382 32) 60),Z2177,(R u120 Z2838 120)⟩,⟨(R u65 Z830 65),(R (R Z1582 u96 96) u127 127),Z2343,Z3380⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3902,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1051 u69 69),(R Z1823 u164 164),(R u57 Z2497 57)⟩,⟨⟨Z457,Z3988,Z457,Z457⟩,(R u57 Z1231 57),(R u71 Z2003 71),Z2700⟩,⟨⟨(R u70 Z668 70),Z4105,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1450 u61 61) u157 157),Z2223,(R u120 Z2909 120)⟩,⟨Z876,(R u1 Z1647 1),Z2368,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R u1 Z15 1),(R u1 Z15 1)⟩,Z924,Z1715,(R u63 Z2399 63)⟩,⟨⟨(R u71 Z301 71),Z3926,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1093 70),Z1866,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z513,Z4033,Z513,Z513⟩,(R (R Z1318 u89 89) u122 122),(R u57 Z2074 57),Z2771⟩,⟨⟨(R u71 Z717 71),Z4134,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1496 32),(R u76 Z2267 76),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3690,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z952,Z1745,Z2444⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3950,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1127 7),(R u6 Z1924 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u76 Z579 76),Z4054,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1356,(R (R Z2143 u58 58) u170 170),Z2806⟩,⟨(R Z789 u96 96),(R u32 Z1537 32),Z2330,Z3321⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3824,(R Z162 u12 12),(R Z162 u12 12)⟩,Z999,Z1778,Z2478⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3968,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u32 Z1174 32),(R u7 Z1971 7),(R u60 Z2667 60)⟩,⟨⟨(R u6 Z635 6),Z4078,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u60 Z1390 60),Z2188,(R Z2858 u127 127)⟩,⟨Z849,(R u32 Z1589 32),Z2351,Z3386⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3908,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1056 u69 69),Z1827,(R u57 Z2505 57)⟩,⟨⟨Z466,Z3994,Z466,Z466⟩,Z1237,Z2016,Z2707⟩,⟨⟨(R u70 Z676 70),Z4111,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1454 u61 61) u157 157),Z2228,(R u57 Z2927 57)⟩,⟨Z884,(R u1 Z1655 1),Z2374,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3557,(R u65 Z21 65),(R u65 Z21 65)⟩,Z929,Z1722,Z2410⟩,⟨⟨(R u71 Z309 71),Z3930,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1100 70),(R Z1876 u5 5),Z2594⟩,⟨⟨(R u76 Z554 76),Z4038,(R u76 Z554 76),(R u76 Z554 76)⟩,Z1322,(R u57 Z2081 57),(R u120 Z2781 120)⟩,⟨⟨(R u71 Z726 71),Z4141,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1512,Z2278,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3746,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z964,Z1751,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u1 Z370 1),Z3956,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1142 71),(R u70 Z1941 70),(R Z2645 u123 123)⟩,⟨⟨Z599,Z4058,Z599,Z599⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2164 u105 105) u122 122),(R u63 Z2820 63)⟩,⟨(R u1 Z800 1),(R u63 (R u32 Z1544 32) 63),Z2334,Z3351⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3868,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1003,Z1789,Z2483⟩,⟨⟨Z440,Z3976,Z440,Z440⟩,(R u120 Z1196 120),(R u7 Z1977 7),(R u120 Z2679 120)⟩,⟨⟨(R u6 Z647 6),Z4082,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u76 Z1409 76),(R (R Z2195 u59 59) u171 171),(R u120 Z2899 120)⟩,⟨Z860,(R u32 Z1601 32),Z2357,Z3413⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3912,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1065 6),Z1832,Z2547⟩,⟨⟨Z493,Z3998,Z493,Z493⟩,Z1277,Z2038,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z686,Z4116,Z686,Z686⟩,(R u32 Z1482 32),(R u60 Z2235 60),(R u125 (R u121 Z3137 121) 125)⟩,⟨Z894,(R u65 Z1679 65),Z2381,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R u65 Z26 65),(R u65 Z26 65)⟩,Z937,Z1730,Z2419⟩,⟨⟨(R u71 Z313 71),Z3940,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1110,(R Z1902 u69 69),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u76 Z563 76),Z4042,(R u76 Z563 76),(R u76 Z563 76)⟩,Z1339,Z2124,(R u120 Z2790 120)⟩,⟨⟨(R u71 Z732 71),Z4148,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1526,Z2289,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z976 u148 148),Z1763,Z2464⟩,⟨⟨(R u1 Z379 1),Z3960,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1150 71),(R u70 Z1949 70),Z2650⟩,⟨⟨Z610,Z4066,Z610,Z610⟩,(R u32 Z1376 32),(R (R Z2168 u105 105) u122 122),(R Z2829 u56 56)⟩,⟨(R u1 Z811 1),(R u63 Z1552 63),Z2339,Z3373⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3898,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1022,Z1799,Z2487⟩,⟨⟨(R u76 Z450 76),Z3984,(R u76 Z450 76),(R u76 Z450 76)⟩,(R u57 Z1223 57),(R u71 Z1994 71),(R u120 Z2686 120)⟩,⟨⟨(R u6 Z653 6),Z4088,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1429,(R (R Z2219 u105 105) u123 123),(R u120 Z2904 120)⟩,⟨Z870,(R (R (R u32 Z1612 32) u64 64) u160 160),Z2361,Z3424⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3918,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1073 6),Z1841,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z499 u12 12),Z4002,(R Z499 u12 12),(R Z499 u12 12)⟩,(R (R Z1293 u58 58) u154 154),Z2048,(R Z2749 u113 113)⟩,⟨⟨(R u7 Z695 7),Z4123,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1486,Z2251,(R u125 (R u121 Z3150 121) 125)⟩,⟨Z903,Z1696,Z2387,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R u1 Z6 1),(R u1 Z6 1)⟩,Z919,Z1705,(R u63 Z2394 63)⟩,⟨⟨(R u7 Z295 7),Z3923,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1086 70),Z1850,Z2583⟩,⟨⟨(R u76 Z507 76),Z4011,(R u76 Z507 76),(R u76 Z507 76)⟩,Z1312,(R u57 Z2067 57),Z2761⟩,⟨⟨(R u7 Z704 7),Z4130,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1492 32),Z2260,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3668,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z948,Z1742,Z2436⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3947,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1122 7),(R u6 Z1920 6),Z2627⟩,⟨⟨(R u76 Z576 76),Z4051,(R u76 Z576 76),(R u76 Z576 76)⟩,(R (R Z1348 u59 59) u155 155),(R (R Z2140 u58 58) u170 170),Z2796⟩,⟨(R u76 Z766 76),(R Z1533 u96 96),(R u125 Z2305 125),Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3816,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z989,Z1774,Z2473⟩,⟨⟨(R u65 Z396 65),Z3965,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1158,(R u7 Z1965 7),(R u60 Z2661 60)⟩,⟨⟨Z622,Z4071,Z622,Z622⟩,(R u60 Z1384 60),Z2179,(R u120 Z2839 120)⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1583 u96 96) u127 127),Z2345,Z3382⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3905,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1053 u69 69),(R Z1824 u164 164),(R u57 Z2499 57)⟩,⟨⟨(R u76 Z459 76),Z3991,(R u76 Z459 76),(R u76 Z459 76)⟩,(R u57 Z1232 57),(R u71 Z2004 71),Z2703⟩,⟨⟨(R u70 Z670 70),Z4106,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1451 u61 61) u157 157),Z2224,(R u120 Z2910 120)⟩,⟨Z878,(R u1 Z1649 1),Z2369,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,(R u1 Z16 1),(R u1 Z16 1)⟩,Z925,Z1716,(R u63 Z2401 63)⟩,⟨⟨(R u71 Z302 71),Z3927,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1095 70),Z1869,(R Z2590 u113 113)⟩,⟨⟨Z516,Z4034,Z516,Z516⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2076 57),(R Z2776 u56 56)⟩,⟨⟨(R u71 Z720 71),Z4135,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1497 32),(R Z2270 u124 124),(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3696,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z957,Z1746,Z2450⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3951,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1129 7),(R u6 Z1925 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z580,Z4055,Z580,Z580⟩,Z1365,Z2154,(R u63 Z2817 63)⟩,⟨Z792,(R u63 (R u32 Z1538 32) 63),Z2331,Z3322⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3825,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1000,Z1780,Z2480⟩,⟨⟨Z421,Z3969,Z421,Z421⟩,(R Z1186 u56 56),(R u7 Z1973 7),(R u120 Z2674 120)⟩,⟨⟨(R u6 Z638 6),Z4079,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u60 (R u32 Z1393 32) 60),(R (R Z2191 u59 59) u171 171),(R u120 Z2887 120)⟩,⟨Z854,(R u32 Z1590 32),Z2353,Z3388⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3909,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1057,Z1828,(R u57 Z2506 57)⟩,⟨⟨Z472,Z3995,Z472,Z472⟩,Z1269,Z2022,Z2712⟩,⟨⟨(R u70 Z677 70),Z4113,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u125 Z1458 125),(R u60 Z2229 60),(R u57 Z2928 57)⟩,⟨Z886,(R Z1661 u161 161),Z2377,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,Z931,Z1724,Z2412⟩,⟨⟨(R u71 Z310 71),Z3935,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1102 70),Z1883,Z2606⟩,⟨⟨(R u76 Z556 76),Z4039,(R u76 Z556 76),(R u76 Z556 76)⟩,Z1328,(R u57 Z2083 57),(R u120 Z2782 120)⟩,⟨⟨(R u71 Z727 71),Z4142,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1513,Z2280,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3749,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z972 u148 148),Z1752,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u1 Z373 1),Z3957,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1144 71),(R u70 Z1944 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z601 u5 5),Z4061,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1373 u123 123),(R Z2165 u105 105),(R u63 Z2821 63)⟩,⟨(R u1 Z802 1),(R u63 Z1547 63),Z2335,Z3352⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3895,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1004,Z1794,Z2484⟩,⟨⟨(R Z442 u12 12),Z3981,(R Z442 u12 12),(R Z442 u12 12)⟩,(R u120 Z1202 120),(R u7 Z1978 7),(R u120 Z2680 120)⟩,⟨⟨(R u6 Z648 6),Z4083,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u76 Z1415 76),(R (R Z2196 u59 59) u171 171),(R u120 Z2900 120)⟩,⟨Z863,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2358,Z3415⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3915,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1067 6),Z1836,Z2548⟩,⟨⟨(R Z495 u12 12),Z3999,(R Z495 u12 12),(R Z495 u12 12)⟩,Z1286,Z2042,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u7 Z688 7),Z4117,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1483 32),(R u60 Z2237 60),(R u125 (R u121 Z3138 121) 125)⟩,⟨Z898,(R (R Z1687 u105 105) u113 113),Z2382,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,Z939,Z1731,Z2421⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3941,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1113 7),Z1905,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u76 Z567 76),Z4043,(R u76 Z567 76),(R u76 Z567 76)⟩,(R (R Z1344 u59 59) u155 155),Z2126,(R u120 Z2791 120)⟩,⟨⟨Z739,Z4151,Z739,Z739⟩,(R Z1528 u96 96),(R (R Z2297 u61 61) u173 173),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3757,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z977 u148 148),Z1768,Z2465⟩,⟨⟨(R u1 Z382 1),Z3961,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1152 71),(R u70 Z1950 70),Z2651⟩,⟨⟨Z612,Z4067,Z612,Z612⟩,Z1377,(R Z2169 u122 122),(R u120 Z2833 120)⟩,⟨(R Z814 u145 145),(R u63 Z1553 63),Z2340,Z3375⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3899,(R u6 Z260 6),(R u6 Z260 6)⟩,(R Z1025 u5 5),Z1800,(R u57 Z2490 57)⟩,⟨⟨(R u76 Z451 76),Z3985,(R u76 Z451 76),(R u76 Z451 76)⟩,(R u57 Z1225 57),(R u71 Z1997 71),Z2689⟩,⟨⟨(R u70 Z661 70),Z4102,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1430,(R (R Z2220 u105 105) u123 123),(R u120 Z2906 120)⟩,⟨Z872,(R (R (R u32 Z1613 32) u64 64) u160 160),Z2362,Z3425⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3919,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1074 6),Z1846,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u76 Z501 76),Z4003,(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R Z1294 u58 58) u154 154),(R u120 Z2049 120),Z2753⟩,⟨⟨(R u7 Z697 7),Z4124,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1487,(R u76 Z2253 76),(R (R u125 Z3155 125) u127 127)⟩,⟨Z905,Z1698,(R u63 Z2388 63),Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3525,(R u1 Z9 1),(R u1 Z9 1)⟩,Z921,Z1707,(R u63 Z2396 63)⟩,⟨⟨(R u7 Z296 7),Z3924,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1089 70),Z1851,Z2586⟩,⟨⟨(R u76 Z510 76),Z4012,(R u76 Z510 76),(R u76 Z510 76)⟩,(R Z1316 u89 89),(R u57 Z2070 57),Z2762⟩,⟨⟨(R u7 Z706 7),Z4132,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1493 32),(R u76 Z2262 76),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z35,Z3670,Z35,Z35⟩,Z949,Z1743,Z2437⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3948,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1124 7),(R u6 Z1921 6),Z2630⟩,⟨⟨(R u76 Z577 76),Z4052,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1353,(R (R Z2141 u58 58) u170 170),Z2797⟩,⟨(R u76 Z772 76),Z1534,(R Z2324 u105 105),Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3817,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z990,Z1775,Z2475⟩,⟨⟨(R u65 Z399 65),Z3966,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1163,(R u7 Z1967 7),(R u60 Z2662 60)⟩,⟨⟨(R Z627 u69 69),Z4072,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1386 32),Z2181,Z2844⟩,⟨Z845,(R (R Z1584 u96 96) u127 127),Z2346,Z3384⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3906,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1054 u69 69),(R Z1825 u164 164),(R u57 Z2502 57)⟩,⟨⟨(R u76 Z460 76),Z3992,(R u76 Z460 76),(R u76 Z460 76)⟩,(R u57 Z1234 57),Z2005,Z2704⟩,⟨⟨(R u70 Z673 70),Z4107,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1452 u61 61) u157 157),Z2225,(R u120 Z2911 120)⟩,⟨Z880,(R u1 Z1650 1),Z2371,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,(R u1 Z17 1),(R u1 Z17 1)⟩,Z926,Z1718,Z2404⟩,⟨⟨(R u71 Z303 71),Z3928,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1097 70),(R Z1874 u5 5),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z519,Z4036,Z519,Z519⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2078 57),(R Z2777 u56 56)⟩,⟨⟨(R u71 Z721 71),Z4138,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1499,Z2276,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3697,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z958,Z1748,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3952,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1130 7),(R u70 Z1938 70),(R Z2643 u113 113)⟩,⟨⟨Z590,Z4056,Z590,Z590⟩,(R (R Z1370 u89 89) u123 123),Z2158,Z2818⟩,⟨(R u1 Z795 1),(R u63 (R u32 Z1541 32) 63),Z2332,Z3323⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3854,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1001,Z1784,Z2481⟩,⟨⟨Z428,Z3970,Z428,Z428⟩,Z1190,(R u7 Z1974 7),Z2676⟩,⟨⟨(R u6 Z642 6),Z4080,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1403,(R (R Z2193 u59 59) u171 171),(R u120 Z2890 120)⟩,⟨Z856,(R u32 Z1593 32),Z2355,Z3390⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3910,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1060 6),Z1829,Z2511⟩,⟨⟨Z474,Z3996,Z474,Z474⟩,Z1274,(R Z2034 u56 56),Z2713⟩,⟨⟨(R u70 Z679 70),Z4114,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1475 u89 89),(R u60 Z2231 60),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z889,(R u65 Z1670 65),Z2379,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,Z933,Z1725,Z2413⟩,⟨⟨(R u71 Z311 71),Z3936,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1103 70),(R Z1900 u69 69),Z2607⟩,⟨⟨(R u76 Z559 76),Z4040,(R u76 Z559 76),(R u76 Z559 76)⟩,Z1334,Z2086,(R u120 Z2783 120)⟩,⟨⟨(R u71 Z729 71),Z4145,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1514,Z2281,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3750,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z973 u148 148),Z1754,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u1 Z376 1),Z3958,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1146 71),(R u70 Z1946 70),Z2647⟩,⟨⟨(R Z602 u5 5),Z4063,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2166 u105 105) u122 122),(R u63 Z2823 63)⟩,⟨(R u1 Z804 1),(R u63 Z1549 63),Z2336,Z3353⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3896,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1013,Z1795,Z2485⟩,⟨⟨(R Z443 u12 12),Z3982,(R Z443 u12 12),(R Z443 u12 12)⟩,(R Z1210 u96 96),(R u71 Z1991 71),Z2683⟩,⟨⟨(R u6 Z650 6),Z4084,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1423 u96 96) u124 124),Z2214,(R u120 Z2902 120)⟩,⟨Z866,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2359,Z3417⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3916,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1069 6),Z1837,Z2551⟩,⟨⟨(R Z496 u12 12),Z4000,(R Z496 u12 12),(R Z496 u12 12)⟩,(R (R Z1291 u58 58) u154 154),(R u120 Z2043 120),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u7 Z691 7),Z4118,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1484 32),(R u60 Z2240 60),(R u125 (R u121 Z3148 121) 125)⟩,⟨Z900,Z1693,Z2383,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,Z942,Z1733,(R Z2432 u127 127)⟩,⟨⟨Z315,Z3942,Z315,Z315⟩,(R u7 Z1116 7),(R u6 Z1912 6),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u76 Z569 76),Z4046,(R u76 Z569 76),(R u76 Z569 76)⟩,(R (R Z1345 u59 59) u155 155),Z2132,(R u120 Z2792 120)⟩,⟨⟨(R u32 Z749 32),Z4153,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1529 u96 96),(R (R Z2299 u61 61) u173 173),(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3773,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z978,Z1769,Z2469⟩,⟨⟨(R u1 Z383 1),Z3962,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1153 71),(R u70 Z1951 70),(R u60 Z2655 60)⟩,⟨⟨Z613,Z4068,Z613,Z613⟩,(R u60 Z1379 60),Z2170,(R u120 Z2835 120)⟩,⟨(R u65 Z821 65),Z1571,Z2341,Z3376⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3900,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1027 u5 5),(R Z1820 u164 164),(R u57 Z2493 57)⟩,⟨⟨Z453,Z3986,Z453,Z453⟩,(R u57 Z1226 57),(R u71 Z2000 71),(R u120 Z2692 120)⟩,⟨⟨(R u70 Z664 70),Z4103,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1431,(R Z2221 u123 123),(R u120 Z2907 120)⟩,⟨Z873,Z1640,Z2366,Z3427⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3920,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u6 Z1076 6),Z1847,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u76 Z503 76),Z4004,(R u76 Z503 76),(R u76 Z503 76)⟩,(R (R Z1295 u58 58) u154 154),(R u120 Z2051 120),Z2758⟩,⟨⟨(R u7 Z700 7),Z4125,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1488,Z2254,Z3158⟩,⟨Z907,Z1699,Z2389,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3545,(R u1 Z10 1),(R u1 Z10 1)⟩,Z923,Z1710,(R u63 Z2398 63)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3925,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1091 70),Z1860,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z512,Z4032,Z512,Z512⟩,(R (R Z1317 u89 89) u122 122),(R u57 Z2072 57),Z2770⟩,⟨⟨(R u71 Z714 71),Z4133,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1494 32),(R u76 Z2264 76),(R (R (R Z3182 u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3689,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z951,Z1744,Z2439⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3949,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1126 7),(R u6 Z1923 6),Z2639⟩,⟨⟨(R u76 Z578 76),Z4053,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1354,(R (R Z2142 u58 58) u170 170),Z2804⟩,⟨(R u76 Z778 76),(R u32 Z1535 32),Z2329,Z3320⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z998,Z1777,Z2477⟩,⟨⟨(R u65 Z405 65),Z3967,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1168 32),(R u7 Z1968 7),Z2663⟩,⟨⟨Z633,Z4075,Z633,Z633⟩,(R u60 (R u32 Z1388 32) 60),Z2185,Z2845⟩,⟨Z847,(R (R Z1585 u96 96) u127 127),Z2348,Z3385⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3907,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1055 u69 69),Z1826,(R u57 Z2503 57)⟩,⟨⟨(R u76 Z463 76),Z3993,(R u76 Z463 76),(R u76 Z463 76)⟩,(R u57 Z1235 57),Z2011,Z2706⟩,⟨⟨(R u70 Z674 70),Z4108,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1453 u61 61) u157 157),(R u60 Z2226 60),(R u57 Z2926 57)⟩,⟨Z882,(R u1 Z1653 1),Z2372,Z3469⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3555,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z928,Z1721,Z2409⟩,⟨⟨(R u71 Z308 71),Z3929,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1099 70),(R Z1875 u5 5),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z526,Z4037,Z526,Z526⟩,(R Z1321 u122 122),(R u57 Z2080 57),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z723 71),Z4140,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1500,Z2277,Z3198⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3743,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z963,Z1749,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z368,Z3955,Z368,Z368⟩,(R u71 Z1139 71),(R u70 Z1940 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z596,Z4057,Z596,Z596⟩,(R (R Z1371 u89 89) u123 123),Z2161,Z2819⟩,⟨(R u1 Z798 1),(R u63 (R u32 Z1543 32) 63),Z2333,Z3328⟩⟩,⟨⟨⟨Z190,Z3866,Z190,Z190⟩,Z1002,Z1786,Z2482⟩,⟨⟨Z431,Z3975,Z431,Z431⟩,(R u120 Z1193 120),(R u7 Z1976 7),Z2677⟩,⟨⟨(R u6 Z644 6),Z4081,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u76 Z1404 76),(R (R Z2194 u59 59) u171 171),(R u120 Z2896 120)⟩,⟨Z858,(R u32 Z1595 32),Z2356,Z3412⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3911,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1063 6),Z1830,Z2541⟩,⟨⟨Z490,Z3997,Z490,Z490⟩,Z1275,(R Z2035 u56 56),Z2719⟩,⟨⟨Z682,Z4115,Z682,Z682⟩,Z1481,Z2234,(R u125 (R u121 Z3136 121) 125)⟩,⟨Z892,(R u65 Z1673 65),Z2380,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,Z935,Z1727,Z2415⟩,⟨⟨(R u71 Z312 71),Z3939,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1105,(R Z1901 u69 69),Z2613⟩,⟨⟨(R u76 Z560 76),Z4041,(R u76 Z560 76),(R u76 Z560 76)⟩,Z1336,Z2117,Z2786⟩,⟨⟨(R u71 Z730 71),Z4147,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1525,Z2283,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨Z88,Z3754,Z88,Z88⟩,(R Z975 u148 148),Z1760,Z2463⟩,⟨⟨(R u1 Z377 1),Z3959,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1148 71),(R u70 Z1947 70),(R u60 Z2649 60)⟩,⟨⟨Z607,Z4065,Z607,Z607⟩,Z1375,(R (R Z2167 u105 105) u122 122),(R u63 Z2824 63)⟩,⟨(R u1 Z806 1),(R u63 Z1550 63),Z2337,Z3372⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3897,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1019,Z1798,Z2486⟩,⟨⟨(R u76 Z448 76),Z3983,(R u76 Z448 76),(R u76 Z448 76)⟩,(R u57 Z1220 57),(R u71 Z1993 71),(R u120 Z2685 120)⟩,⟨⟨(R u6 Z651 6),Z4085,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1428,(R (R Z2217 u105 105) u123 123),(R u120 Z2903 120)⟩,⟨Z868,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2360,Z3422⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3917,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1071 6),Z1839,Z2560⟩,⟨⟨(R Z498 u12 12),Z4001,(R Z498 u12 12),(R Z498 u12 12)⟩,(R (R Z1292 u58 58) u154 154),(R u120 Z2045 120),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u7 Z694 7),Z4121,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1485 32),Z2250,(R u125 (R u121 Z3149 121) 125)⟩,⟨Z902,Z1695,(R u63 Z2385 63),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3661,(R u65 Z32 65),(R u65 Z32 65)⟩,Z945,Z1736,(R Z2434 u127 127)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3945,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1118 7),(R u6 Z1915 6),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u76 Z574 76),Z4048,(R u76 Z574 76),(R u76 Z574 76)⟩,(R (R Z1346 u59 59) u155 155),Z2135,(R u120 Z2793 120)⟩,⟨⟨(R u32 Z755 32),Z4156,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1530 u96 96),(R (R Z2301 u61 61) u173 173),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3810,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z980,Z1771,Z2470⟩,⟨⟨(R u1 Z386 1),Z3963,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1155 71),Z1958,(R u60 Z2656 60)⟩,⟨⟨Z618,Z4069,Z618,Z618⟩,(R u32 Z1380 32),Z2175,(R u120 Z2836 120)⟩,⟨(R u65 Z824 65),Z1572,Z2342,Z3378⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3901,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1043,(R Z1821 u164 164),(R u57 Z2496 57)⟩,⟨⟨Z454,Z3987,Z454,Z454⟩,(R u57 Z1229 57),(R u71 Z2002 71),(R Z2697 u124 124)⟩,⟨⟨(R u70 Z667 70),Z4104,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1440,(R (R Z2222 u105 105) u123 123),(R u120 Z2908 120)⟩,⟨Z875,(R u1 Z1644 1),Z2367,Z3441⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3921,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u6 Z1077 6),Z1848,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u76 Z504 76),Z4005,(R u76 Z504 76),(R u76 Z504 76)⟩,Z1306,(R u120 Z2054 120),Z2759⟩,⟨⟨(R u7 Z701 7),Z4126,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1490,(R u76 Z2256 76),Z3178⟩,⟨Z911,Z1701,(R u63 Z2390 63),Z3521⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2397982 ok2397982)
