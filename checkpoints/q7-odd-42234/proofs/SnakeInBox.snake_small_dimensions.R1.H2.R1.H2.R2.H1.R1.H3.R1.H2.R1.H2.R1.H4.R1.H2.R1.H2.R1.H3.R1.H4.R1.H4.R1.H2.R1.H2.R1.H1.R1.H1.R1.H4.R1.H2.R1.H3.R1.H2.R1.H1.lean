import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s2314595 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139104127639725) (lf 286725) (lf 286725)) (node (lf 3615787041520735256611) (lf 14362402902) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 4228341807) (lf 6510288969)) (node (node (lf 647185) (lf 68726792364093) (lf 647185) (lf 647185)) (node (lf 128104447402121) (lf 102265856147496) (lf 128104447402121) (lf 128104447402121)) (lf 125907840344261) (lf 139103053766861)) (node (node (lf 84023517546408279848181766) (lf 3244303) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819243183) (lf 15705309280) (lf 12819243183) (lf 12819243183)) (lf 1663051) (lf 141302345490653)) (node (node (lf 6241361947) (lf 3178861) (lf 6241361947) (lf 6241361947)) (lf 3825655849) (lf 101553310987325458780586000) (lf 62129454243881))) (node (node (node (lf 873787397950718084) (lf 13503521126143398363182) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 16912539772) (lf 95119098552483) (lf 95119098552483)) (lf 105015911309487) (lf 136904298930377)) (node (node (lf 1187857) (lf 2089087) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 123157516910646) (lf 102816082665643) (lf 102816082665643)) (lf 98530627489893313900199942) (lf 53332690001951)) (node (node (lf 18143619768329) (lf 3277089) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030849705) (lf 16108044400) (lf 132503030849705) (lf 132503030849705)) (lf 5436448843) (lf 9445746397715736690848)) (node (node (lf 14832607389) (lf 139269) (lf 14832607389) (lf 14832607389)) (lf 136901614297257) (lf 745555) (lf 128108608659657))) (node (node (node (lf 1237127) (lf 132507057856721) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 14630920282) (lf 56628540203047) (lf 56628540203047)) (lf 4094042145) (lf 423388948615282714)) (node (node (lf 5570224147) (lf 141304358904033) (lf 5570224147) (lf 5570224147)) (node (lf 7315234859) (lf 136351925076026) (lf 7315234859) (lf 7315234859)) (lf 8486466154191170060422) (lf 140202833862875)) (node (node (lf 101715631349897) (lf 3211569) (lf 101715631349897) (lf 101715631349897)) (lf 4094058517) (lf 15906513101) (lf 468429893160960036)) (node (node (lf 14966595743) (lf 14630469637) (lf 14966595743) (lf 14966595743)) (lf 103916399583387) (lf 48384015106068) (lf 132506789159081))) (node (node (node (lf 368669) (lf 2072825) (lf 368669) (lf 368669)) (node (lf 8486322024707362447494) (lf 17046839422) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 13624713411) (lf 6241869901)) (node (node (lf 86321931657363) (lf 3285391) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906349229) (lf 126458199326806) (lf 15906349229) (lf 15906349229)) (lf 128107132035271) (lf 9371954918371161194654)) (node (node (lf 102815008792731) (lf 3244363) (lf 102815008792731) (lf 102815008792731)) (lf 279253966913847318) (lf 14027448523) (lf 468430992672604198)) (node (node (lf 87046200935750735069642768) (lf 17046683653) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570860061) (lf 122060287959238) (lf 62129722662957)))) (node (node (node (node (lf 548883) (lf 139104396091565) (lf 548883) (lf 548883)) (node (lf 93469629776035) (lf 15033491552) (lf 93469629776035) (lf 93469629776035)) (lf 4228309023) (lf 5973286937)) (node (node (lf 647215) (lf 68726725247036) (lf 647215) (lf 647215)) (node (lf 101716705222793) (lf 123156577386536) (lf 101716705222793) (lf 101716705222793)) (lf 1026932878448541828) (lf 1135030266232520908)) (node (node (lf 100615985504407) (lf 3162391) (lf 100615985504407) (lf 100615985504407)) (node (lf 855780697969082534) (lf 139653010145376) (lf 855780697969082534) (lf 855780697969082534)) (lf 120410416455883) (lf 123710025113761)) (node (node (lf 4093878293) (lf 3162479) (lf 4093878293) (lf 4093878293)) (lf 66524279136281) (lf 123709085573321) (lf 66528037642341))) (node (node (node (lf 303109) (lf 62129856946257) (lf 303109) (lf 303109)) (node (lf 1026913085091496068) (lf 10201735192) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 140200551866527) (lf 1117015867454570696)) (node (node (lf 663569) (lf 8523595838) (lf 663569) (lf 663569)) (node (lf 129205167038635) (lf 131953610063926) (lf 129205167038635) (lf 129205167038635)) (lf 113812943986883) (lf 69825364451415)) (node (node (lf 3246879176145877778452) (lf 3309861) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 1080961228892078224) (lf 136355548954736) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 5436448837) (lf 6778806307)) (node (node (lf 2214846487) (lf 10200743941) (lf 2214846487) (lf 2214846487)) (lf 136351858475176) (lf 5839151171) (lf 132506789404841))) (node (node (node (lf 79790579942186610048679940) (lf 141303419314353) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 15302008932) (lf 96218610196643) (lf 96218610196643)) (lf 34088618950688) (lf 122610379350219)) (node (node (lf 10403094675) (lf 141303956250849) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 119860189937736) (lf 4094009381) (lf 4094009381)) (lf 44535120453701) (lf 123710025162911)) (node (node (lf 7969822186296669536392) (lf 3350935) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 32989107339300) (lf 8707854109071898132676) (lf 15638241445)) (node (node (lf 12819095703) (lf 15301640197) (lf 12819095703) (lf 12819095703)) (lf 855787295844155546) (lf 52232641470535) (lf 9150634525732254580904))) (node (node (node (lf 1286289) (lf 2039929) (lf 1286289) (lf 1286289)) (node (lf 26940786663433) (lf 109961363914776) (lf 26940786663433) (lf 26940786663433)) (lf 4899512387) (lf 68725718605853)) (node (node (lf 1237015) (lf 3178761) (lf 1237015) (lf 1237015)) (node (lf 3288719399) (lf 138552827412566) (lf 3288719399) (lf 3288719399)) (lf 128106595147913) (lf 1843297)) (node (node (lf 120409073885339) (lf 3211601) (lf 120409073885339) (lf 120409073885339)) (lf 101717107859607) (lf 14966972619) (lf 15571148966)) (node (node (lf 725166411895472272) (lf 1187975) (lf 725166411895472272) (lf 725166411895472272)) (lf 8389107757) (lf 122060220711062) (lf 68726792429613)))) (node (node (node (node (lf 1335429) (lf 9298240007367613317292) (lf 1335429) (lf 1335429)) (node (lf 3020202019) (lf 15436144742) (lf 3020202019) (lf 3020202019)) (lf 34638576148527) (lf 66526963769369)) (node (node (lf 1695889) (lf 17249050813) (lf 1695889) (lf 1695889)) (node (lf 8560081976655523119240) (lf 131952670539816) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56629748359235) (lf 1135030266232406172)) (node (node (lf 118209782145171) (lf 3326231) (lf 118209782145171) (lf 118209782145171)) (node (lf 7583703087) (lf 136354743648356) (lf 7583703087) (lf 7583703087)) (lf 129207314784459) (lf 141302345474209)) (node (node (lf 10537361557) (lf 3342703) (lf 10537361557) (lf 10537361557)) (lf 3825541145) (lf 132505178579145) (lf 66527500738601))) (node (node (node (lf 1351813) (lf 62129722695729) (lf 1351813) (lf 1351813)) (node (lf 30239321546787) (lf 12215001142) (lf 30239321546787) (lf 30239321546787)) (lf 1144019321196298414) (lf 1117015867454455960)) (node (node (lf 1712273) (lf 17181958334) (lf 1712273) (lf 1712273)) (node (lf 129205167022243) (lf 109963645616186) (lf 129205167022243) (lf 129205167022243)) (lf 127007486189767) (lf 69825364418639)) (node (node (lf 119307280507029) (lf 3309863) (lf 119307280507029) (lf 119307280507029)) (node (lf 417811) (lf 139654620758136) (lf 417811) (lf 417811)) (lf 7315497029) (lf 1876069)) (node (node (lf 4228112411) (lf 12214255621) (lf 4228112411) (lf 4228112411)) (lf 2287666513556575436826) (lf 6241804357) (lf 136905372803301))) (node (node (node (lf 6198790635083801870468) (lf 1085497268139327664) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338443943) (lf 1917073) (lf 127005338443943) (lf 127005338443943)) (lf 5033730115) (lf 122060556427466)) (node (node (lf 1677893651) (lf 1157564758855909600) (lf 1677893651) (lf 1677893651)) (node (lf 11611234469) (lf 15705112648) (lf 11611234469) (lf 11611234469)) (lf 3246987285079943315464) (lf 140202699612375)) (node (node (lf 50031738724379) (lf 3342661) (lf 50031738724379) (lf 50031738724379)) (lf 32989107224596) (lf 6376005711) (lf 1892455)) (node (node (lf 1318945) (lf 1916933) (lf 1318945) (lf 1318945)) (lf 499771) (lf 423386749323591702) (lf 15839617226))) (node (node (node (lf 1417349) (lf 16712016089) (lf 1417349) (lf 1417349)) (node (lf 3837174995301750325284) (lf 125354526933016) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 6778560579) (lf 68725987057741)) (node (node (lf 47830836387863) (lf 3178765) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243499) (lf 126458467762266) (lf 4228243499) (lf 4228243499)) (lf 128107668971721) (lf 53332689952801)) (node (node (lf 120409073868947) (lf 3162463) (lf 120409073868947) (lf 120409073868947)) (lf 101167352037526) (lf 44535523156041) (lf 15503769766)) (node (node (lf 2617548835) (lf 11275395112) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 8120901719) (lf 132507057873125)))) (node (node (node (node (lf 1597575) (lf 69826572574799) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 16107233392) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705567) (lf 123709622509721)) (node (node (lf 1433759) (lf 16980484285) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 102266795671606) (lf 1400875) (lf 1400875)) (lf 47834057990211) (lf 69825498701915)) (node (node (lf 7896026205551422750854) (lf 3277083) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7583703081) (lf 131956831289446) (lf 7583703081) (lf 7583703081)) (lf 129207314768067) (lf 9445746397716005191888)) (node (node (lf 12684894365) (lf 57349) (lf 12684894365) (lf 12684894365)) (lf 8120639529) (lf 8855378520966094717072) (lf 62129453998121))) (node (node (node (lf 188423) (lf 508967238280806448) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 13422960712) (lf 56628540153895) (lf 56628540153895)) (lf 4228358193) (lf 52233044189211)) (node (node (lf 3422724115) (lf 141304359002353) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 125356808634426) (lf 1417261) (lf 1417261)) (lf 127008023044291) (lf 105785658228184424395685918)) (node (node (lf 101715094462601) (lf 3244331) (lf 101715094462601) (lf 101715094462601)) (lf 3959840803) (lf 14832738507) (lf 55531981545509)) (node (node (lf 6375858207) (lf 13422362629) (lf 6375858207) (lf 6375858207)) (lf 270248416591036442) (lf 5973254165) (lf 136904835899561))) (node (node (node (lf 368657) (lf 811091) (lf 368657) (lf 368657)) (node (lf 127005875298467) (lf 16644186232) (lf 127005875298467) (lf 127005875298467)) (lf 6644359235) (lf 122060489179290)) (node (node (lf 1946361877) (lf 3195139) (lf 1946361877) (lf 1946361877)) (node (lf 12685025453) (lf 139651399532616) (lf 12685025453) (lf 12685025453)) (lf 114912455614661) (lf 140202699579599)) (node (node (lf 10404224882845128286226) (lf 3260743) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638307581975) (lf 7449731147) (lf 56631493189671)) (node (node (lf 2214830105) (lf 16643981317) (lf 2214830105) (lf 2214830105)) (lf 4094124077) (lf 122610110881991) (lf 15772237994))) (node (node (node (lf 1679533) (lf 141303956185273) (lf 1679533) (lf 1679533)) (node (lf 128104447402149) (lf 136349643374616) (lf 128104447402149) (lf 128104447402149)) (lf 6778626117) (lf 105181121531399715726917660)) (node (node (lf 47832446984211) (lf 3293453) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449600047) (lf 138553095848026) (lf 7449600047) (lf 7449600047)) (lf 8560226109437932765320) (lf 436900847076114464)) (node (node (lf 1286173) (lf 3318163) (lf 1286173) (lf 1286173)) (lf 466999) (lf 53331750395977) (lf 57731273498697)) (node (node (lf 2886000675) (lf 12483354682) (lf 2886000675) (lf 2886000675)) (lf 138551150198940) (lf 53332287348761) (lf 139104127639781))))) (node (node (node (node (node (lf 548869) (lf 132507057823949) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 14630469639) (lf 11208532131) (lf 11208532131)) (lf 4228341791) (lf 8120967257)) (node (node (lf 385031) (lf 8389492828) (lf 385031) (lf 385031)) (node (lf 128104984289445) (lf 109962437656616) (lf 128104984289445) (lf 128104984289445)) (lf 918844288368394372) (lf 139103053766813)) (node (node (lf 84023517546408279781031942) (lf 3260687) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11745452199) (lf 131956428636256) (lf 11745452199) (lf 11745452199)) (lf 1486230763086635074) (lf 123710025179345)) (node (node (lf 2214830101) (lf 3195245) (lf 2214830101) (lf 2214830101)) (lf 3825655833) (lf 101553901283135817486237712) (lf 66527500755017))) (node (node (node (lf 1089541) (lf 13503584177088541343790) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 17046683655) (lf 125905424130211) (lf 125905424130211)) (lf 105015911309471) (lf 123709622395033)) (node (node (lf 139273) (lf 69826438225983) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 125356540198966) (lf 129204361732267) (lf 129204361732267)) (lf 98531217785703672605851654) (lf 69825498701903)) (node (node (lf 48930482233367) (lf 3178789) (lf 48930482233367) (lf 48930482233367)) (node (lf 132503030833321) (lf 16644915320) (lf 132503030833321) (lf 132503030833321)) (lf 5167996997) (lf 9445746396616225063072)) (node (node (lf 8117414157133615939732) (lf 1187845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297241) (lf 680003) (lf 128108608659625))) (node (node (node (lf 1368199) (lf 141303419347121) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 15033171985) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 34088887451696) (lf 423388948615217178)) (node (node (lf 5570256915) (lf 141304224751857) (lf 5570256915) (lf 5570256915)) (node (lf 3288703013) (lf 138550948364346) (lf 3288703013) (lf 3288703013)) (lf 8486466157489772093574) (lf 123710025195679)) (node (node (lf 6789122479188201341064) (lf 3260721) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3422855189) (lf 14832738501) (lf 486445941139210276)) (node (node (lf 10671579287) (lf 14630821978) (lf 10671579287) (lf 10671579287)) (lf 105015911211163) (lf 50583038361620) (lf 136904835670185))) (node (node (node (lf 630813) (lf 2040037) (lf 630813) (lf 630813)) (node (lf 8486322024707295297670) (lf 92369177608216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13624729795) (lf 8389369947)) (node (node (lf 83572884127876) (lf 3293443) (lf 83572884127876) (lf 83572884127876)) (node (lf 8707709976289488486564) (lf 15705227350) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 114912455614601) (lf 9371954918371161129118)) (node (node (lf 120407194837147) (lf 3260747) (lf 120407194837147) (lf 120407194837147)) (lf 279253416822489110) (lf 14027448519) (lf 495453140528185382)) (node (node (lf 123705863954589) (lf 17046741118) (lf 123705863954589) (lf 123705863954589)) (lf 499757) (lf 122060287959190) (lf 68727060930637)))) (node (node (node (node (lf 548899) (lf 9298240007368016167116) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 15301640199) (lf 1351717) (lf 1351717)) (lf 8523341879) (lf 8120901657)) (node (node (lf 9961593105864873607174) (lf 68726725247036) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521225897) (lf 125355600674856) (lf 128105521225897) (lf 128105521225897)) (lf 1026932878649892996) (lf 1008927827197264028)) (node (node (lf 118208171548823) (lf 3211543) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450033) (lf 126459138850916) (lf 1450033) (lf 1450033)) (lf 129206509478091) (lf 141302345490593)) (node (node (lf 6241361941) (lf 3211631) (lf 6241361941) (lf 6241361941)) (lf 466985) (lf 132505178595529) (lf 62129454227529))) (node (node (node (lf 565253) (lf 62129856946225) (lf 565253) (lf 565253)) (node (lf 1026915284114751620) (lf 11274616849) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 140200551833775) (lf 1117015867454570648)) (node (node (lf 1187977) (lf 69826371108926) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 136351656640566) (lf 102816082649251) (lf 102816082649251)) (lf 118210990497987) (lf 52232909938719)) (node (node (lf 3246879172297385738248) (lf 3162407) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 450611) (lf 138554572243056) (lf 450611) (lf 450611)) (lf 6241787981) (lf 6913024067)) (node (node (lf 4228128799) (lf 10201636888) (lf 4228128799) (lf 4228128799)) (lf 136351858475160) (lf 5839151123) (lf 136904835915977))) (node (node (node (lf 79791760533807327459983364) (lf 141303419117745) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100616656707747) (lf 15435874321) (lf 100616656707747) (lf 100616656707747)) (lf 32989107322912) (lf 122610379350171)) (node (node (lf 10403111059) (lf 1157564759124410608) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 123158724870216) (lf 7315234853) (lf 7315234853)) (lf 48933703852103) (lf 140202833862863)) (node (node (lf 7969822190145161576584) (lf 3178821) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 32989107339284) (lf 1695823) (lf 128108474179749)) (node (node (lf 14966579351) (lf 15301910628) (lf 14966579351) (lf 14966579351)) (lf 103366643761306) (lf 52232641372183) (lf 9150666052579047833768))) (node (node (node (lf 1417361) (lf 17249018089) (lf 1417361) (lf 1417361)) (node (lf 57727649128487) (lf 117657945423896) (lf 57727649128487) (lf 57727649128487)) (lf 55530236715075) (lf 6510321741)) (node (node (lf 30238247673875) (lf 3211529) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228259887) (lf 139652339056726) (lf 4228259887) (lf 4228259887)) (lf 128107132035269) (lf 53332690051153)) (node (node (lf 102815008776339) (lf 3342673) (lf 102815008776339) (lf 102815008776339)) (lf 105015642742935) (lf 14966972615) (lf 127558852591782)) (node (node (lf 1008894837821505680) (lf 10200743943) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8389107741) (lf 1777753) (lf 13429734148748914294828)))) (node (node (node (node (lf 1597573) (lf 69826572574823) (lf 1597573) (lf 1597573)) (node (lf 55528357404707) (lf 1916935) (lf 55528357404707) (lf 55528357404707)) (lf 34638576148511) (lf 66526426767385)) (node (node (lf 1302663) (lf 141304224653533) (lf 1302663) (lf 1302663)) (node (lf 8560118005452542083208) (lf 136350717116456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 47834058006599) (lf 1826911)) (node (node (lf 118209782210711) (lf 3162395) (lf 118209782210711) (lf 118209782210711)) (node (lf 3288703017) (lf 138553766936676) (lf 3288703017) (lf 3288703017)) (lf 120410416439491) (lf 141302345441489)) (node (node (lf 12684861595) (lf 3252619) (lf 12684861595) (lf 12684861595)) (lf 8120639529) (lf 132506252353741) (lf 57731139051561))) (node (node (node (lf 1613957) (lf 62129722499121) (lf 1613957) (lf 1613957)) (node (lf 56627600613411) (lf 12482723857) (lf 56627600613411) (lf 56627600613411)) (lf 1144019321196298398) (lf 1794139)) (node (node (lf 1204243) (lf 140754602934462) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 117660227125306) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023060679) (lf 69825364418591)) (node (node (lf 88520954929289) (lf 3326247) (lf 88520954929289) (lf 88520954929289)) (node (lf 3959873587) (lf 139654889193596) (lf 3959873587) (lf 3959873587)) (lf 7315628109) (lf 57731139264549)) (node (node (lf 6375596059) (lf 12214902838) (lf 6375596059) (lf 6375596059)) (lf 279256166205636650) (lf 6241804309) (lf 132506789388489))) (node (node (node (lf 7379382255801213173892) (lf 1153054011597390000) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875314855) (lf 16107044881) (lf 127005875314855) (lf 127005875314855)) (lf 6644342851) (lf 999920078253801626)) (node (node (lf 1677893651) (lf 1157563659344281824) (lf 1677893651) (lf 1677893651)) (node (lf 12684992683) (lf 131954818023496) (lf 12684992683) (lf 12684992683)) (lf 3837319124235667931144) (lf 122610245099679)) (node (node (lf 32437673615379) (lf 3162439) (lf 32437673615379) (lf 32437673615379)) (lf 1499191) (lf 7449747535) (lf 61029942616103)) (node (node (lf 2214846489) (lf 1917061) (lf 2214846489) (lf 2214846489)) (lf 4094124077) (lf 396364601467912214) (lf 15839617194))) (node (node (node (lf 1679493) (lf 16712016057) (lf 1679493) (lf 1679493)) (node (lf 3837174991453258285064) (lf 126454038577176) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 5167980613) (lf 68725987057693)) (node (node (lf 47832447000599) (lf 3195149) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449468971) (lf 15705260122) (lf 7449468971) (lf 7449468971)) (lf 128107668906121) (lf 53332555735073)) (node (node (lf 837756402579759250) (lf 3211615) (lf 837756402579759250) (lf 837756402579759250)) (lf 855785096552431766) (lf 53331750412361) (lf 1908841)) (node (node (lf 2885984291) (lf 12214255623) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 5973401625) (lf 139104396091627)))) (node (node (node (node (lf 1335443) (lf 69826572574767) (lf 1335443) (lf 1335443)) (node (lf 6778331173) (lf 16643981319) (lf 6778331173) (lf 6778331173)) (lf 69823216672815) (lf 136903762043081)) (node (node (lf 1695903) (lf 16980353213) (lf 1695903) (lf 1695903)) (node (lf 25841543503907) (lf 109963377180726) (lf 25841543503907) (lf 25841543503907)) (lf 56630151012419) (lf 53332690034719)) (node (node (lf 1253401) (lf 3178785) (lf 1253401) (lf 1253401)) (node (lf 91882494582086001678942224) (lf 136354877866086) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 981897982156300482) (lf 8302034753247350751392)) (node (node (lf 14832378013) (lf 1105925) (lf 14832378013) (lf 14832378013)) (lf 8120639513) (lf 8855446076609906966672) (lf 66527500509225))) (node (node (node (lf 319495) (lf 508967238012370992) (lf 319495) (lf 319495)) (node (lf 30239724199971) (lf 14362001425) (lf 30239724199971) (lf 30239724199971)) (lf 4228358177) (lf 51133398278171)) (node (node (lf 5570207763) (lf 141304359002337) (lf 5570207763) (lf 5570207763)) (node (lf 3288703019) (lf 126456320278586) (lf 3288703019) (lf 3288703019)) (lf 127008023109831) (lf 105785658223678075989245982)) (node (node (lf 119309428007063) (lf 3260715) (lf 119309428007063) (lf 119309428007063)) (lf 3959840787) (lf 15906480331) (lf 59930162274341)) (node (node (lf 10805829787) (lf 13422862408) (lf 10805829787) (lf 10805829787)) (lf 279255615845777434) (lf 6241689621) (lf 128108474212521))) (node (node (node (lf 630801) (lf 811059) (lf 630801) (lf 630801)) (node (lf 127005875364007) (lf 16912449553) (lf 127005875364007) (lf 127005875364007)) (lf 6644392003) (lf 1810525)) (node (node (lf 1946361877) (lf 3219847) (lf 1946361877) (lf 1946361877)) (node (lf 15906250925) (lf 119861129461846) (lf 15906250925) (lf 15906250925)) (lf 128106595147973) (lf 140202699579551)) (node (node (lf 10404368998033204142098) (lf 3342663) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 279253966913945638) (lf 6375989319) (lf 61029808136231)) (node (node (lf 53328528777241) (lf 16644087928) (lf 53328528777241) (lf 53328528777241)) (lf 4094124061) (lf 122610110881943) (lf 1941613))) (node (node (node (lf 918828892453732484) (lf 141303956054201) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222823) (lf 138548666662936) (lf 101716705222823) (lf 101716705222823)) (lf 97926681079912863791333380) (lf 123709890977997)) (node (node (lf 47832447049751) (lf 3326221) (lf 47832447049751) (lf 47832447049751)) (node (lf 4058562945784431853606) (lf 139652607492186) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 8560262138234951729288) (lf 436900846807679008)) (node (node (lf 2214830107) (lf 3342687) (lf 2214830107) (lf 2214830107)) (lf 3825655849) (lf 62127843418185) (lf 57731273498665)) (node (node (lf 3422871587) (lf 13422362631) (lf 3422871587) (lf 3422871587)) (lf 138551150084252) (lf 66526426882121) (lf 130307900350669))))) (node (node (node (node (node (lf 286727) (lf 132507057823917) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 14630838362) (lf 11476967587) (lf 11476967587)) (lf 8523341883) (lf 6510288921)) (node (node (lf 385055) (lf 8389492796) (lf 385055) (lf 385055)) (node (lf 101716168319113) (lf 117659019165736) (lf 101716168319113) (lf 101716168319113)) (lf 8412634141899923931268) (lf 139103322218701)) (node (node (lf 100615582834835) (lf 3293455) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226795) (lf 136354475212896) (lf 12819226795) (lf 12819226795)) (lf 1486237360290627659) (lf 141302345490649)) (node (node (lf 4093911069) (lf 3309933) (lf 4093911069) (lf 4093911069)) (lf 8120639543) (lf 101553901350691461298487312) (lf 66527500754985))) (node (node (node (lf 73733) (lf 13503584176538181550126) (lf 73733) (lf 73733)) (node (lf 125905692598437) (lf 17046757502) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866551) (lf 136904298930329)) (node (node (lf 270353) (lf 8523726942) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 126456051843126) (lf 102815948431523) (lf 102815948431523)) (lf 98531217821735768226848774) (lf 69825498701855)) (node (node (lf 48932092846103) (lf 3195173) (lf 48932092846103) (lf 48932092846103)) (node (lf 797232803100295312) (lf 16913350780) (lf 797232803100295312) (lf 797232803100295312)) (lf 6241755211) (lf 6913040483)) (node (node (lf 1302559) (lf 1089553) (lf 1302559) (lf 1302559)) (lf 136901614182553) (lf 679955) (lf 136905372803303))) (node (node (node (lf 1630343) (lf 132507057660081) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 15033573472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 34088887451680) (lf 414381199000682522)) (node (node (lf 3025491222364862709779) (lf 141304224751841) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 4094042157) (lf 139650460008506) (lf 4094042157) (lf 4094042157)) (lf 8486466157489704943750) (lf 123710025162959)) (node (node (lf 7969714099905612644488) (lf 3309873) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825508373) (lf 15906480325) (lf 15906709733)) (node (node (lf 12819095707) (lf 15033171973) (lf 12819095707) (lf 12819095707)) (lf 104466222637226) (lf 50583441014804) (lf 9150666052579048063176))) (node (node (node (lf 630829) (lf 2072805) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 100065759117336) (lf 1384489) (lf 1384489)) (lf 111063963566275) (lf 6241869853)) (node (node (lf 85771907383428) (lf 3326211) (lf 85771907383428) (lf 85771907383428)) (node (lf 1433647) (lf 131955757547606) (lf 1433647) (lf 1433647)) (lf 128107668906183) (lf 9371954918370892693662)) (node (node (lf 102814874558611) (lf 3342667) (lf 102814874558611) (lf 102814874558611)) (lf 105015777091751) (lf 14966989007) (lf 128108608413863)) (node (node (lf 123705863954585) (lf 1187847) (lf 123705863954585) (lf 123705863954585)) (lf 499741) (lf 118761685827734) (lf 68727060930605)))) (node (node (node (node (lf 9518817198302440767492) (lf 9298240007368016167084) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2751766563) (lf 15301927012) (lf 2751766563) (lf 2751766563)) (lf 8523341871) (lf 66526963769417)) (node (node (lf 1302673) (lf 17249050861) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 126455112319016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1630279) (lf 1135030266232520860)) (node (node (lf 118209782161559) (lf 3227927) (lf 118209782161559) (lf 118209782161559)) (node (lf 3288719401) (lf 15705342052) (lf 3288719401) (lf 3288719401)) (lf 120410282221763) (lf 141302345474265)) (node (node (lf 6241624093) (lf 3285391) (lf 6241624093) (lf 6241624093)) (lf 466969) (lf 132506252353743) (lf 62129454227497))) (node (node (node (lf 1122437) (lf 62129856913457) (lf 1122437) (lf 1122437)) (node (lf 1026915284316102788) (lf 11275477032) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 140200551833759) (lf 1117012018962432152)) (node (node (lf 1319057) (lf 141304358756543) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 138550679928886) (lf 129204361715875) (lf 129204361715875)) (lf 127007083520195) (lf 69825364451407)) (node (node (lf 3246879176145877778440) (lf 3211559) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 483379) (lf 139654083887216) (lf 483379) (lf 483379)) (lf 7315529805) (lf 6913024035)) (node (node (lf 6375612447) (lf 11274616837) (lf 6375612447) (lf 6375612447)) (lf 136351858360472) (lf 6107586627) (lf 136904835915945))) (node (node (node (lf 79791760605864921497911300) (lf 1153054011597586640) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127004935774371) (lf 15436226662) (lf 127004935774371) (lf 127004935774371)) (lf 1597507) (lf 121510733373595)) (node (node (lf 84672462880915) (lf 1157564759124410592) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315365933) (lf 125357748158536) (lf 7315365933) (lf 7315365933)) (lf 44535120437257) (lf 140202833862815)) (node (node (lf 7969822190145161560200) (lf 3195205) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 30789681315860) (lf 5436465227) (lf 15906676901)) (node (node (lf 14966841503) (lf 15435874309) (lf 14966841503) (lf 14966841503)) (lf 104466155389082) (lf 423386749323591750) (lf 9150666052578913616040))) (node (node (node (lf 1679505) (lf 17249018073) (lf 1679505) (lf 1679505)) (node (lf 26940786647049) (lf 119856968712216) (lf 26940786647049) (lf 26940786647049)) (lf 5167947843) (lf 8389402717)) (node (node (lf 47830433718291) (lf 3227913) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449485359) (lf 123159932829786) (lf 7449485359) (lf 7449485359)) (lf 128107668906181) (lf 53332690051105)) (node (node (lf 120407194820755) (lf 3277149) (lf 120407194820755) (lf 120407194820755)) (lf 104465954168998) (lf 999913480378728646) (lf 127558852591782)) (node (node (lf 1008894837821472912) (lf 10201653272) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8389107757) (lf 6510288983) (lf 13429788193594314162220)))) (node (node (node (node (lf 1204359) (lf 62129856897103) (lf 1204359) (lf 1204359)) (node (lf 6778298403) (lf 1917063) (lf 6778298403) (lf 6778298403)) (lf 69823216705591) (lf 123709622509769)) (node (node (lf 1433735) (lf 141304224522429) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123400) (lf 138549740404776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630151028807) (lf 53332690034775)) (node (node (lf 6715326495144419672198) (lf 3195163) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62125695672361) (lf 139653278580836) (lf 62125695672361) (lf 62125695672361)) (lf 129206509461699) (lf 141302345441441)) (node (node (lf 14832345243) (lf 3187075) (lf 14832345243) (lf 14832345243)) (lf 8120639513) (lf 132506252353737) (lf 66528037642313))) (node (node (node (lf 1105927) (lf 508967238281003088) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 12483436602) (lf 30239724216359) (lf 30239724216359)) (lf 1144019321196232862) (lf 52233044189267)) (node (node (lf 1543675923) (lf 17114579134) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 119859250413626) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118211393151171) (lf 105784551419033653416149022)) (node (node (lf 101715631349911) (lf 3162411) (lf 101715631349911) (lf 101715631349911)) (lf 3691405347) (lf 14027432139) (lf 59930162520133)) (node (node (lf 4228112407) (lf 12482723845) (lf 4228112407) (lf 4228112407)) (lf 279256166205636634) (lf 5570600981) (lf 132506789388457))) (node (node (node (lf 7379454313395251101828) (lf 1153054011328954544) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059360931) (lf 16107315312) (lf 100617059360931) (lf 100617059360931)) (lf 5033746499) (lf 122060556427418)) (node (node (lf 1946329107) (lf 3162371) (lf 1946329107) (lf 1946329107)) (node (lf 15906218155) (lf 136352864600136) (lf 15906218155) (lf 15906218155)) (lf 3837319128084159971336) (lf 140202699612367)) (node (node (lf 50031738740763) (lf 3211591) (lf 50031738740763) (lf 50031738740763)) (lf 34638307680279) (lf 5302214727) (lf 61029808365639)) (node (node (lf 53328528793625) (lf 16107044869) (lf 53328528793625) (lf 53328528793625)) (lf 4094124061) (lf 423386749323493398) (lf 129758144315562))) (node (node (node (lf 1417373) (lf 16711884985) (lf 1417373) (lf 1417373)) (node (lf 3837174995301750325256) (lf 15704719384) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 55530505183301) (lf 8389369933)) (node (node (lf 30238650327059) (lf 3244301) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228243495) (lf 131956025983066) (lf 4228243495) (lf 4228243495)) (lf 8560262142083443769540) (lf 436900847076180048)) (node (node (lf 981871590655615122) (lf 3244383) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465886920854) (lf 62127843434569) (lf 62129454243941)) (node (node (lf 3422855203) (lf 12214919222) (lf 3422855203) (lf 3422855203)) (lf 103916332482716) (lf 53332287348809) (lf 132507057873101)))) (node (node (node (node (lf 1597587) (lf 69826438291535) (lf 1597587) (lf 1597587)) (node (lf 6778363941) (lf 16644104312) (lf 6778363941) (lf 6778363941)) (lf 69823216672799) (lf 119311441666201)) (node (node (lf 1695919) (lf 139104127525053) (lf 1695919) (lf 1695919)) (node (lf 1342097980676988962) (lf 117659958689846) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 56630687883331) (lf 53332690001999)) (node (node (lf 18143619768341) (lf 3211553) (lf 18143619768341) (lf 18143619768341)) (node (lf 97318524526761) (lf 138553901154406) (lf 97318524526761) (lf 97318524526761)) (lf 1053955576194228418) (lf 9445746397716005191840)) (node (node (lf 12684861589) (lf 1089543) (lf 12684861589) (lf 12684861589)) (lf 66524279021593) (lf 8855446076609906933904) (lf 132506789404901))) (node (node (node (lf 581639) (lf 508966138500743216) (lf 581639) (lf 581639)) (node (lf 56628003266595) (lf 14362484822) (lf 56628003266595) (lf 56628003266595)) (lf 4228325425) (lf 423388948615282762)) (node (node (lf 1812127763) (lf 141304358969585) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 15704997946) (lf 3020251173) (lf 3020251173)) (lf 7896134315035445444742) (lf 123710025195735)) (node (node (lf 101715094446217) (lf 3309867) (lf 101715094446217) (lf 101715094446217)) (lf 3825623061) (lf 14027432133) (lf 486445941139456068)) (node (node (lf 10805829783) (lf 14362001413) (lf 10805829783) (lf 10805829783)) (lf 105016045559979) (lf 50583441129540) (lf 136905372803273))) (node (node (node (lf 237573) (lf 679987) (lf 237573) (lf 237573)) (node (lf 6715398561535624495238) (lf 16912621692) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 3615931174303144902723) (lf 6510321755)) (node (node (lf 204821) (lf 3227907) (lf 204821) (lf 204821)) (node (lf 12684992677) (lf 123159664394326) (lf 12684992677) (lf 12684992677)) (lf 110514274869385) (lf 9371954918371161194702)) (node (node (lf 10404369013426501156891) (lf 3162443) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 279253966913945622) (lf 7449731143) (lf 495453140528414790)) (node (node (lf 6509830173) (lf 16912449541) (lf 6509830173) (lf 6509830173)) (lf 8389107771) (lf 119311441649815) (lf 68727060930661))) (node (node (node (lf 253969) (lf 1153058409375531192) (lf 253969) (lf 253969)) (node (lf 97318121824393) (lf 139648178307096) (lf 97318121824393) (lf 97318121824393)) (lf 112713432342723) (lf 139103322218715)) (node (node (lf 84022336846697872777953286) (lf 3162383) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702699) (lf 125359358771296) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443769480) (lf 436899747296051232)) (node (node (lf 1946378261) (lf 3228003) (lf 1946378261) (lf 1946378261)) (lf 3825655833) (lf 62128917192781) (lf 66528037642343)) (node (node (lf 6644097059) (lf 13422878792) (lf 6644097059) (lf 6644097059)) (lf 1564735) (lf 48934106505241) (lf 130307900350637))))) (node (node (node (node (node (lf 286739) (lf 139104396091597) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 15033171975) (lf 11476983971) (lf 11476983971)) (lf 4228309039) (lf 8120901705)) (node (node (lf 647199) (lf 8389361724) (lf 647199) (lf 647199)) (node (lf 128105521160357) (lf 119858042454056) (lf 128105521160357) (lf 128105521160357)) (lf 1026930679425286276) (lf 139103322218653)) (node (node (lf 118207768879251) (lf 3326223) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 138553498501216) (lf 12819226791) (lf 12819226791)) (lf 113813212455107) (lf 141302345490641)) (node (node (lf 6241394717) (lf 3342701) (lf 6241394717) (lf 6241394717)) (lf 66524279136297) (lf 114912858317001) (lf 57731273269289))) (node (node (node (lf 172037) (lf 1974385) (lf 172037) (lf 172037)) (node (lf 774711505958748292) (lf 10200743953) (lf 774711505958748292) (lf 774711505958748292)) (lf 140200551866543) (lf 136903761928345)) (node (node (lf 401425) (lf 8523726910) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 15704965174) (lf 129204227498147) (lf 129204227498147)) (lf 98531217821735768159698950) (lf 52232909938767)) (node (node (lf 18143619751945) (lf 3227941) (lf 18143619751945) (lf 18143619751945)) (node (lf 1080961229026328720) (lf 17047568510) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 7315497035) (lf 6778806339)) (node (node (lf 2214846491) (lf 1187973) (lf 2214846491) (lf 2214846491)) (lf 101717040758936) (lf 6107619411) (lf 132506789404873))) (node (node (node (lf 40134926082057) (lf 141303419314385) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952352403462) (lf 15301640209) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 34088887386144) (lf 423388398255423514)) (node (node (lf 10134659219) (lf 141304224686305) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 117661166649416) (lf 7315267629) (lf 7315267629)) (lf 1646665) (lf 140202833862871)) (node (node (lf 7969822190145161576596) (lf 3309887) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4093943829) (lf 15906611405) (lf 15638241477)) (node (node (lf 14966579355) (lf 15033475168) (lf 14966579355) (lf 14966579355)) (lf 104466222637210) (lf 1761367) (lf 9150666052579048063144))) (node (node (node (lf 9887797121271134814212) (lf 16913465572) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 102264782405656) (lf 26940786663461) (lf 26940786663461)) (lf 1613893) (lf 68725718605901)) (node (node (lf 85772108734596) (lf 3350935) (lf 85772108734596) (lf 85772108734596)) (node (lf 3288719403) (lf 136353804124246) (lf 3288719403) (lf 3288719403)) (lf 119310502125705) (lf 9371950412022486253726)) (node (node (lf 120407060603027) (lf 3178833) (lf 120407060603027) (lf 120407060603027)) (lf 105015777091735) (lf 13893198023) (lf 15571148998)) (node (node (lf 123705863938201) (lf 1105937) (lf 123705863938201) (lf 123705863938201)) (lf 1024061) (lf 999917878962077846) (lf 68726792429645)))) (node (node (node (node (lf 1204357) (lf 9298226494919463764140) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 15435874311) (lf 55528088969251) (lf 55528088969251)) (lf 8523341855) (lf 53332287234073)) (node (node (lf 1433745) (lf 17249050845) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123428) (lf 15704850472) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 47833655337027) (lf 1135028616763637916)) (node (node (lf 118208171532435) (lf 3277079) (lf 118208171532435) (lf 118208171532435)) (node (lf 62125695688745) (lf 131956697071716) (lf 62125695688745) (lf 62125695688745)) (lf 129206375243971) (lf 141302345474257)) (node (node (lf 10805813403) (lf 3309935) (lf 10805813403) (lf 10805813403)) (lf 991289) (lf 123709085556937) (lf 66527500738633))) (node (node (node (lf 1220741) (lf 62129856716849) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 12214255633) (lf 1368103) (lf 1368103)) (lf 860289795624386718) (lf 9150593986187843141784)) (node (node (lf 1450129) (lf 17181958366) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 139650191573046) (lf 129205167055019) (lf 129205167055019)) (lf 118211393167559) (lf 69825364451359)) (node (node (lf 3246879176145877762056) (lf 3227943) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 417827) (lf 138555109113976) (lf 417827) (lf 417827)) (lf 6241755205) (lf 13060754226330580041762)) (node (node (lf 2080595991) (lf 11275378728) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 6107586579) (lf 128108608430249))) (node (node (node (lf 110512261243017) (lf 1153054011597586608) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059377319) (lf 1916945) (lf 100617059377319) (lf 100617059377319)) (lf 4765294659) (lf 122610245001371)) (node (node (lf 1220629) (lf 1157564759124345056) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 126457259802696) (lf 11879686315) (lf 11879686315)) (lf 3837319128084159971396) (lf 122610245099727)) (node (node (lf 1269787) (lf 3227973) (lf 1269787) (lf 1269787)) (lf 32988704571412) (lf 5436465223) (lf 1062977070777794724)) (node (node (lf 8191210140627843104918) (lf 15436128358) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1548349) (lf 3468384250458863616022) (lf 130307900137643))) (node (node (node (lf 1286277) (lf 17249018041) (lf 1286277) (lf 1286277)) (node (lf 2066251531580122365960) (lf 123155503644696) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 55530505150531) (lf 6510321693)) (node (node (lf 30238650343447) (lf 3260681) (lf 30238650343447) (lf 30238650343447)) (node (lf 3154468903) (lf 125358956118106) (lf 3154468903) (lf 3154468903)) (lf 128106595131529) (lf 53332690018337)) (node (node (lf 120409073901723) (lf 3342685) (lf 120409073901723) (lf 120409073901723)) (lf 104465954168982) (lf 1712209) (lf 127558852591782)) (node (node (lf 1335331) (lf 11274616839) (lf 1335331) (lf 1335331)) (lf 8389107741) (lf 5973401673) (lf 13429788191944442740780)))) (node (node (node (node (lf 1335431) (lf 62129856897071) (lf 1335431) (lf 1335431)) (node (lf 3020234789) (lf 16107044871) (lf 3020234789) (lf 3020234789)) (lf 69823216705583) (lf 136904298930391)) (node (node (lf 1695879) (lf 16980484317) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034107016) (lf 139649252048936) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630687899719) (lf 53332690034767)) (node (node (lf 7895918115861830975622) (lf 3244315) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7583703085) (lf 15705358438) (lf 7583703085) (lf 7583703085)) (lf 129207314800843) (lf 141302345375905)) (node (node (lf 10805813397) (lf 3219847) (lf 10805813397) (lf 10805813397)) (lf 3825541145) (lf 8265082710607389065360) (lf 66528037642281))) (node (node (node (lf 73735) (lf 508967238281003056) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 13422362641) (lf 56628003282983) (lf 56628003282983)) (lf 1144019320927797406) (lf 52233044189259)) (node (node (lf 1812111379) (lf 141304359002361) (lf 1812111379) (lf 1812111379)) (node (lf 1053944578930204834) (lf 123157785346106) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127007486173379) (lf 105785658228184424664121374)) (node (node (lf 119307817394327) (lf 3195179) (lf 119307817394327) (lf 119307817394327)) (lf 3691405331) (lf 13758980293) (lf 59930162520101)) (node (node (lf 6375596055) (lf 12483338298) (lf 6375596055) (lf 6375596055)) (lf 279256166205571098) (lf 6241853461) (lf 136904835899593))) (node (node (node (lf 237585) (lf 9445818463007429755056) (lf 237585) (lf 237585)) (node (lf 127005338427555) (lf 16643981329) (lf 127005338427555) (lf 127005338427555)) (lf 5570617411) (lf 120960977551514)) (node (node (lf 172051) (lf 3187075) (lf 172051) (lf 172051)) (node (lf 11879686309) (lf 138551887888456) (lf 11879686309) (lf 11879686309)) (lf 3837319128084159954952) (lf 140202699612319)) (node (node (lf 50031738707987) (lf 3227975) (lf 50031738707987) (lf 50031738707987)) (lf 30239992635415) (lf 6375989323) (lf 61029808365607)) (node (node (lf 6509830175) (lf 16107217008) (lf 6509830175) (lf 6509830175)) (lf 8389107771) (lf 423386199232135190) (lf 129758144315562))) (node (node (node (lf 1679517) (lf 141303956185305) (lf 1679517) (lf 1679517)) (node (lf 3837174995301750308872) (lf 131951596797976) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 6778593349) (lf 8389369885)) (node (node (lf 47830836371475) (lf 3260685) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449468967) (lf 136354072559706) (lf 7449468967) (lf 7449468967)) (lf 7969930299079227113608) (lf 436900847076180000)) (node (node (lf 981886983952621714) (lf 3277151) (lf 981886983952621714) (lf 981886983952621714)) (lf 1515577) (lf 62128917192783) (lf 66527500755045)) (node (node (lf 6644080675) (lf 12482723847) (lf 6644080675) (lf 6644080675)) (lf 138551150198956) (lf 66526963769431) (lf 132507057873069)))) (node (node (node (node (lf 1597603) (lf 69826438291503) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 16912449543) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 96114251522628260181950494) (lf 136903762043033)) (node (node (lf 927837191354318982) (lf 1153060608667254972) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1342104577880981547) (lf 119858981978166) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 56630687948871) (lf 69825498701911)) (node (node (lf 31337759301653) (lf 3244321) (lf 31337759301653) (lf 31337759301653)) (node (lf 132503030849709) (lf 139653412798566) (lf 132503030849709) (lf 132503030849709)) (lf 1679437) (lf 9445746397716005126304)) (node (node (lf 14832345237) (lf 1106053) (lf 14832345237) (lf 14832345237)) (lf 101717107875993) (lf 712787) (lf 136904835916005))) (node (node (node (lf 1122439) (lf 141303419347177) (lf 1122439) (lf 1122439)) (node (lf 56628540137507) (lf 14630469649) (lf 56628540137507) (lf 56628540137507)) (lf 4228259873) (lf 3468402267056396386330)) (node (node (lf 3422740499) (lf 141304358969569) (lf 3422740499) (lf 3422740499)) (node (lf 4094009387) (lf 131953878499386) (lf 4094009387) (lf 4094009387)) (lf 8486430125394151096454) (lf 123710025195727)) (node (node (lf 119309428007061) (lf 3178801) (lf 119309428007061) (lf 119309428007061)) (lf 4094058533) (lf 14832771277) (lf 486445941139456036)) (node (node (lf 12819112095) (lf 14362386518) (lf 12819112095) (lf 12819112095)) (lf 105016045559963) (lf 50583441129492) (lf 136905372803241))) (node (node (node (lf 630789) (lf 6577340466) (lf 630789) (lf 630789)) (node (lf 8486285992611741450374) (lf 17046683665) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13356277955) (lf 68725987057755)) (node (node (lf 237589) (lf 3260675) (lf 237589) (lf 237589)) (node (lf 15906218149) (lf 125358687682646) (lf 15906218149) (lf 15906218149)) (lf 119311039013063) (lf 8265145767599913156766)) (node (node (lf 87421711769747) (lf 3195211) (lf 87421711769747) (lf 87421711769747)) (lf 252231819058266134) (lf 7449862223) (lf 495453140528414758)) (node (node (lf 6509830169) (lf 16912523388) (lf 6509830169) (lf 6509830169)) (lf 68723570860077) (lf 122609976533143) (lf 62129722662989))) (node (node (node (lf 385041) (lf 2072701) (lf 385041) (lf 385041)) (node (lf 128105521160359) (lf 100066832859176) (lf 128105521160359) (lf 128105521160359)) (lf 125907571876035) (lf 123709890977949)) (node (node (lf 84023517438318590189256710) (lf 3211535) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702695) (lf 126458870415456) (lf 11879702695) (lf 11879702695)) (lf 8560262142083443753096) (lf 123710025212121)) (node (node (lf 4093878299) (lf 3309923) (lf 4093878299) (lf 4093878299)) (lf 8120639543) (lf 62128917192777) (lf 62129454243913)) (node (node (lf 6644129827) (lf 14362001415) (lf 6644129827) (lf 6644129827)) (lf 4228341815) (lf 66526426882073) (lf 139104127639757))))))
set_option maxRecDepth 524288 in
private def p2314595 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x181c60a4be397c626f46128c1519362f8e60a8be1135a0e645fe80e9024a26a430e8c150c06271462189c10b4231dc5f089ad07323214434802b0052009c0128c9d18a20ea44ea859517be170c13989b50cb608bc5f186c50e3131de60a8be1135a1dcc3c28c571399302e3d3876897c3329460a838f17c217ac5fe4be1982a0e3c63b80e918162f844d84ca78d26321a652c9bd192e3052651c37f181531de09289a90052009c1bb8c76990b30541c78c8499431dcc3b64c9f8d8a12bc2f34c85990a2ff25f0c5e50bc615ac0748be0990b30546428c9b8be226f2642c5eb182a04944d480e90c06181c4e289b9190a326c02789ad193a1e1463389cc993b03a40148027004a0d34139832b045e0dc44d84c9b82961c2c2f14c8581d2310c4e08c9b135a168460a802b004e170c33189dd118e321264dc125135200a40138c77873e31da64cc22f0ee1325e2f88c24992b12343b84c8f845e0d6a642cc5113a9320e20588a698a300a40128797190930564ec8c8f18a2320c60a4c93845e0dc260ac377024a26a443e88610bd6189460a4c51991e27641bb8379136231444de886310c227244ee8c93138a23245b289d4992717b46124c51824a26a407489a31336187c6284c8390c2277443189c90ee600ac0148c830e861f744ea4c918d3e321a647cc8f13b12f865ef89b517c20dba647c86113ba0f9c6454c8d90262292645c029004e0d42644c3e717d9321e20588a8990b0c6413b4c838ee61e943d88bfa990308bc3b14c17892e1d72092c125182e27641ca8bfd8052009c1a6885d17f931262a88c4892e326544b8490792f6239e04588e7120d31fe455844918fb20bc37d4c7b87ba0ed263cc57f0df5305e60b81251849314e2d386950c8131161fe836e982f26f409280e9188a305c1bb8c5306fa26c2622c9bd024a311460bc617182e271263bcc09136131d660589b098e721bc1b74c15938a30544ee4c71891a1a4c2f34c158056009c60a4bf78d262fda622c9bd024a03a46388c45138931c6013802503be04ba092c5f3024931ae0b883cc824b04946354803900601ea61bc7f110a104964de80e9024a30dc4d84c6f903a229261bcc3718de273261bc5eb0bca12cc61b4c6f8bd6314c1d089ad10c627243bd8bf0824b04946054c6d87ce1112635c60b13b131a635188aa98cf12cc2f24c41900e3102632c72510bd318e4098c618e4a1d7262fc7250ec13176129876898b710941e34c598db222ba62bc4b30ecd315640f88a698a7268c4cd8c518bc617941b8836f039a15ac627c307013d3136246875c98971a8c37d8c498aa62292623c6150bc531165e489c118871af42f14c41901201ea61fc6c7116530f625985e698770f3c1e34c3986660d6a489c995122530de30489b8986b073421b4c339152157c4534c318116056c47f8915932e2452617c7dd0eea2efa616c69f115130ae1fe88a8985317342ae88a4984f20644524c258056009c60f4c238b1a214a610c3e706a1307e2cf85c0983b0f5c4434c1b8d9e306628b8658982f00ac013886113ba305633685c498271a4c4524c1184a60dd2607c25306e1303634988a8981700a40138c0986560d32603c6991151301636985e898070f441d94c0187420dc25ffc5190cb12ff601580270b812fee4e48bf113992fe62bf84d697ef12342f44bf59026229a5f8c72517e12fce42c85c097e300ac014874097df1b442f448e191c2056a5f6c65f110d2fae24a875c97d3235c49a829c97cf0bdc4534be587fa0dd24d0c9a1000226640458247120224be4c9892e97c70dd45f0c9a31336108c210809e97bf0cb45ed4bdd90ba17025edc029004e0d325ecc49f0b9a2f5e2af875c97ab218c4e44bd389661db25e8c029004a09da5e7c90112af264c4ab4bcb81162f2c47f4bcd8b4e1a9c24f85cc9797236c49b829c979300ac01385a10b8124ee01580251791238648c88e112760a725e4c4d30a9e135a5e3c98d12752f1619683dd06912f0e39585a910bd2f0623b8740977f1c9439f4bbd85621f625ddc24d0f5a1db25dcc8bd115d2ede29d8656976b08e43af4bb385420f225d8c8b9115d2ebe07d80f916a52eb64328afc975710a45d4c6db11692e9e067834c974b0f1c0e68654974705c432a4ba188e21cf25cfc0f306b92e7623b85ef0b792e6e11c835a9733151c3e84b97911e22ba5cac8b911612e4e46c800c96e7003410e8b7297231a0403d4b8f884e0f325c6c3f316d92e2e3e987d905c214ec03d4b89860e08225c3c861160d2e1610582089707019c0f088f3132e24725c0c8ff16ff019c46d88f296fb235c06b8b7b91aa00325bcc5190fad2dde06f8b75801a2dce03388d5132a23c25b8c7890e7d2dbe47e899512cd2db640087ff00f52dae28b8b698daa19425b3c415114d2d963ee8b6387ce22125b0c56b0bbe1b925afc4b30bc12d7623b8aca96b712a45acc51308c92d5e44788b296ab0f0c32a4b53847e09045a8c00d011623644cb88fe969f23fc0454b4d819e03325a5c4610fa12d261cf814a968f04342f24b4589662d0e129876c96832d0456e860d158d2d062fb85fb15952cfe54d85fb15392cf659e8b1116361dd45944b3d967a2c2c3be8b0e967b1ddc3c48b1896772b7c2fb8afc966f2cdc59cc6030be22b7259bcae70bda2c1259ac02f019206440b9808d00f5) (ReplayFast.packedGroup 6 0x17ac2468c63096628e43ca8db898c712346dd8a4d0efa1bfc6314b939b761bfc5c98a4d0efa35742468c63911e318c6ca4d5d8dfe1a2c6dd85eb0bd203a40868a2902fe19f46ae8a44972705fc6dd867d148a1a2c2f586ff172618740868a390bd21e542bf848d1b1535e623b84ce972705fc34588691b7619f43188a290bd6196c1ca8865149203746a785c510ba119c1a68b931af1370600e84b9022a17a26dfc7250fba32ca6dec4770b891a2e3458dbb94ba368e32d8cb68d17368c53086ff02fe19f452286030d1617842468c63149a12cc51c8db98afe362e6c584ce98c7318c4ae4db781960f1a6d1c6ff02fe19f452285e301d2368c0868a31070a0cac1ae8b5787fa2d5a6d1cda3145136960ef8d4c9b4703a46ccc6031abb077c1cd8d4d81ba04a2345c7951aba28e20bfc6ff016202b4034806d0cb629040bf868b0d1e1c844638d99112a224c52a8a611a9a28f46d188a7012201b44098d4b149a369428d4db58eba36ce24685e09b6335f42f14daf8eea318a6a9c5f51aa536b605880af0fb621426d5c8c91ae229526d4c24d0ed1369e02382729a8f0ff42028d469abb02c405587730efa357427e4d4d8d52169c6a64da387fa368a6d2c4b90bc1368e0468069080a28d41e381750196178a6d0c4971b3f15fc2674d9d8c0e16f26ccc8bb0e413626463872082ff2904034806d0cb636240bf8a3d0c2a1a3c51c85a11b3225726cdc405114d36662f58d169b2f1fe4528417f9482362438686ff02fe1aa46cac8af14c1364e1ac87629b231d8442d835a9b1f0d745d7835a920324040454d8d892e174a0bfcd891482169c2f5865b02fe34342de8d3b0c4628e46c5c47712bb2194524417f9482169c2f585cd0142268c32d8a5d1106221c31e86410a4e05fc166855508aa019c478899512ba140a6c4c06900da1a2a6c3c0b1015e1dcc42a4d858f6a28b26c1c4550a05360600e81711a0535fe27b8a389afb03a41ae4d7b8fba1cf26bcc21b145935de21288b09aeb1f6c4294d738fb6220a6b8c7dd110535be1eb8a349adb02b4055810d0746052a6b5c3fd06b535a62bf860d0de9359e19583489acb22e43804d6388761bda6b0c6111a4d227610d8bbe8dff01b403486ff113a1b1c368868a9a8b086c3a04d438f4a215244ecd45113a01b40348d430d15357e3ed873c9abb12cc5264bcf89422f3c0454d5b816202ac25987ab0c3613f26acc6051a4d355e06e834c9aab18046a9c57f0de9354610d8348913b22745304d4f8c1632f26a6c63d0a02352a44ec6ff0d7a29042d08d450d26196c320863d1152053c28083fd080a28d41e3889d1a971f445284d49821a052a6a2c6ff00da01a434886bd0d1d1bfe048808d1a8a1bfc3724d47878e28d26a2c06d00d2351434886c10d1d351604680910dfe1b7c6a1c64914a2225c3e84d41891a1732698c59f197d1c0668d8a508dff28f432d80ad01561bfc3808d3114b217c469fcd0d1a7b033c0a28d3b81ba28a269cc0ad01560ddc1cd8d37829628a2698ca3d01561c040568d31029628a42f98d358cb6330a698c701147a196c05680ab06ee34a45148145074a033c6988a2c9a67086c1a64d3190c2218c52e8a4907ce086c1a84d2f863209d2693c1df0ded1c0634987011a4e2912696c86114b1349e51e85ed1a4b03a4690470181d228f42cf86930e02349452c47018cb61c0451e8d271a5728a4694c5f31985349e05680ab00d2269c6938105074603940a64d2781d202b4055808d13d228c408c832b018e05341bb835d07fa102c4588a609a4b17c42e84d238be234862cf85d09a3f03cc2e84d1d81d2174268dc0b1015e1fcc4294d19863220da68bc4770b793456360871e9a27167c2de4d11815e02ac1d08cac9a1f123427c4d0d8b3e16fa685c1d50df5342612c87709a0f09643b64d058a3a1942681c51d0cb1340628e865699ff1a7c4524bf988ee2fe267ec33306b933ee2bf883c99f302bc05583a1052d33de24b876099eb099c2214cf388ea1cf2678c46b091e134a677c5a911ad33b61ff835c99d70cec42f4ce98b82339e3378ce58b4616945ba426d84da04ba671c9e51346028406980db16e93386195835e81b3076406c812899bf00344968cdd932e23625c9c0b101561ebc25984f891b7236c2388b9297032e040454cdb891a174a66cc2c90586112a66bc57f106933560eb84090891334e06c834a983f037460f4cd187a21112667c38f065a0f441a44ccd975e28c2665c3c5146933263d78766998f23c40334cbb816202bc3b9878919753316349871e9987167c65e4cc18f1e32ca5bdc33111af235c5bd4cbf892e173265ec0dd0b7d32ee42b8a5499731e2452a4cb787ce221a65ac0dd069532ce23b873c931f022c410890512f2263a658c0dd04360e441a64caf932a25721fcc4610a6e12221fbc3f900ea0fda656c253052932ae12b8768995312ec3b34ca58a86120a64ec4b90ecd326e57e861715bd32162a1848898ef011c0974c5198a22b3c3c98a8c98a31de43bd8a82982b178c26f85e897231a0c5c84bfd896a11925f1c56110a92f863118720934312c43b3493b97c630544dc893b137a17ec612493b97fa30545f089ad17c626e43cd839901d200ac014802504e609dc49d84d305d212345e489c10bd21a4c36889e11152229464381b50eb626825fecbe31372)) (q (ReplayFast.packedGroup 6 0x2c42cc40e3805e038a072c02f01c90c960578324865302bc19441e9815a07a20f6c0ad03d9014601f805080a700fc0294b6183962d8208ac0410229045e020811684c3010c130425d8086097208cc0410231120e019848281cf00bc0734327815e0c9a116c031045907ae05681ea84c7010c131425f8086097a244c033091112160198484891700cc245422b806208aa114c0310451089e01882269c8300bc72049898a6e26221fcc03307f13a5e30b85e091ab1c94395872d001a087c46a899512453a562ff8d1e9d270b3c1934e9183be0e342224e8f83421a44746c07907f53a2e25d87709d13159442a4e87991e1da2742c5170ca13a0e28b87d09d03013c27e4e7f8c2a178273ec04f029939ee3e786569cf3071c1e34e778fea1fdc03d4e7585520f1247ec8fd011539ce28587d09ce30b5415a4e6f8d8222ca736c4971c3539ae16583489cd319cc733c3ef110d399617c82f706b5398e20e8e618d4a22a272fc3ef110e39760c5834a91f3019c4bc88f89cb71aa472cc5a70b99395e42c873c9cab067c38d4e53909e150442a4e37865603cc71b4e518d7a1782727c4b3199139364758cdd99ba00324a7c993129d392e128876c9c930bac174835a9c8f0f3c1e24e4590ba347a4a6c9971299390e3e1862710f93906064819101c938fe102822a9c7b013c0a14e3b840e0f1271cc48d0ecd38de1be835e9c6b013c313814a9c6715942f04e31847e1cb43af4e2f910a1f6c3a74e2d8f86186c43e4e2b8b062dbe5b7808a9c531a644524e2785620f12712c6d11169388e0c783c69c37386c3ae4e218fe21fcc4334e1f8cbe220a70ec51508c9386e42c85d29c330f341e281931715203643288d290072014401480b901601e44064953932a254a70bc72510261d7a70ac25306d9384e3c68d189c230ccc20a83b4886709641ba4431886602642184e0f892e1752706c0f30ba9382e3398887030a1bda704c41d1c0f1acc4544e0581e617f42e94687897a158c42846858d0a1a1c03d4e038cba1a646b04285850e0a1427f4e018d3a1bec6ffc54f0b9937f603b807907e937ee2f68d129bf31ddc3b04df787ae2af26fac5410b2d37ce3928cb29be30ccc6f7c3ff06b537b62d0885e9bd711dc5644c4f8086313a6f4c4271161379e23b8ad09bcb0c8442a4de395622adc55a8de18c02168468b4ddf865a0cac54c4ddd885a1b6c4594ddb943a027a6e9c1c90bd12d5e3928b1691fb265447e498988c2147247fc6950b9923ce46988ae91b3293408f8a5d1b762964524868b0cb6167c2f885bd08ee28e444187dd14aa1e9c6d6429b932a262208fca4905361bfc6dd817f0cfa2914526868b0b3e171c59b80b10156196c2de88d908ce11dc514862b147213dc27f848d0f5e1e9c2df85d30b9a28b452a811d023e1a7c53088b507fa371246cc68b02fe167c2e38dbb0cfa2cdc522865b0b7a119c23c847708e216fc46c869f11fe298246cc0cf147229344f280b1015a02ac05089a30b9a174437a86f7091a03a405a854f030613e40a184a30f5e0ddc4aa8a2d132e23cc46c8067001a085c1f1832f069123fe37f8b9685371a2c0bf859f0b8e36ec33e8b37148a296452486ff13ca02844d1865b0eee1c946e9862b02360a6c2de84710b7e1d745ec87610ba6173417b8baf016a1a84478c08b01fa240c4c6890e85371a2c246817f1b76171c33e865b0dfe29645228b371ba618a43158a490b3e02c405585bd08ce11e427c85bf053629846b2865b0d1636ec0bf867d148a171c59b859f0dfe29646e9862b0c52123452487770b7a11e405580b108ce13e42df829b14c2127424f87250ea2279405780a1134629543e38b570ba21a8447f875f045e037c6ee828d04161cfc3f0806711e2265447e808b062220ec3788dda9bbb279405089a3073e28c406b8b529bb708bc392877713ca02bc05580a113460a34105873f0fc220cc03388f1132a23f404582f5199b0e3c22448ff8eee279405089a3102e022c47f899711e6333437e8829105e2efc6ed80df00cd376e16484471bb30ff445a4ccd8142268c37881dd00ce1f8418b883c96af033c6dd817f0cfa2914345849d093e171c59b86ff13ca02b405580a11346196c07485cb016a050c37b8377073e075c518832b16a62d5c1ad429b819e2964524849d093e1c943bb875113ca02b405580a113461a7c2e886f50dee03a405a81d703ba050c14d8a550f8e204c1cf8ccd0ebd0a6e263872513ca02844d188270f82160c516896712d226544cb88d511fa23cc006808b00ce08cc10a832f053608026ebc32d0691374e5248dd314c21c943bb87510b3e171c4f280b101560284046806913d2268c04885bd08ce11dc2388d7f147213dc5ec87610ba6131411780e9175e00742318a310cb205cc6eac42506e9374e2cf869f0b7a119c6bf85cc9ba322dc4574dcf86562e7a6e6c319107935fe05880ab091a125c6bf4dcb8eea1cf261bc0b1015e30da6e4c86314912e762cf8b9c9b8f167c68b468b8d1629646ddc8611b75371618c84489b871c943bd8d448d171a2c6dd4db986561c061bf835c8d1728f43458a55111e1c026c5c3fd114d357607485e89a0723044574c63803a032c6814b9394520434518468b972628c46dd86ff0d1617a4074888f06fe0cac1ae83fd1166102c530468b82fe36ec33e8a450d16) (ReplayFast.packedGroup 6 0x3c7e75b8b329e3b17b42f78aca9e370ccc1c0835a9e330c345c04f1786320e2c2214f15882a0d726f1c79f0ecd1b7636e83af1bc53c4e187883a9e23106420b8b809e1f14842814f0d81d20dba785c15716e93c162bf84d49dcf02a405286fa9bc7378c1fe88af1dcd3be63208ef90c79257e48c895f0a053bfe5208019002a005c4be4efd9382280c51f8a8715ee086c1c98ef29def11ec00689509dd711642a785bf0b7a035c26485291e093b9e76c8ef71dce22a47754efb865a217a77bced911522b12773ced91dee3bd477388a916293b9e77f88a91df62c226f1cee711663b6477e8ab7136a27dc55c8ab5156619742d085ed1bc616f468686410c7a131c23880df01ae3be2772cee502b13be62e685d11df206bc42f8159065e237448b417b835202f40bd81589e1311c42514f0790c22cca77cc7250e523be277ecefd10c22c4a782c47b1296254c46b872d09453c0e48689009dfb3bf477a4f0190c22a5277ecefd1dee3bfe2f68b869dfb3b6477b8b871df719742d0832d10be2f242de8d0d0c7a1c94393872908ee035c2e68ef9807a1554251800d12b53bde4308ae89deb218457c4ef3865a217c1a68dd70e4e1ca406f80d707b2235c6638ef18cd63bbe23c85bc9dcf22cc7734eed9db62b02773ceeb1db22cdc7738eeb1db23ada775ced9166e2cc458a8b0913c2288c52f8a97158a2bac57d821b0b4e19741c9832d0b7a217c23c84710b7e0d243208729016e05f41ec8b749dd31c9c2814ee7956e27dc5198ab5156619742d08e290b7e190431e85d111521bd437b8183016e06bc0ac854d05f23b9648a8b4e9dc7197442f85bf0c8218f439387290dea02dc2a68b509dc324d42814edf8dee312c3358b809dbb0e4c1bf8a7e9db70f445084ed99db23b6c57686a915b93b6e34c869f15b53b665848aeb0d2a2bea76bcb050cbe2bda76ac6d90db60062769c5650ad613f2768c3ff07ae110a767c2b11c313b362be857717013b2e0e381749d930e7402382769d8f2c543c88a969d8b095c3b84ec395562b047588b309d8339dc3e84ebf813a15a43ec8a0505653af63d387669d77011402085e48b3b15942ce4eb98ad61312759ceb31d6f10144544eb5838e05ca759cc8715313a867508b209d63105445446e181321b9236ec6e101361b72757c09701261b92756c83f0fa13aae0e581169d533aa4755860d0c2629ba755cacb0c2229a2754cb0514f2183c56a4ea783960462752c78d0f2e2c4202ac0ab00a93a8e7518a7f0706298a751c39707022992750c7dd16193a7e4ed8a5900f53a7653680f3153d3a6e088836e9d330b3c3e94e9392fa197c4f34e3f80ee05ca512c04500861dc2510c7d1140a2042500c2051401287610d8bc494332a8c1d18a70942b331c0d488fc94230cb41c58d50941b0ffc1c08442941314642324a058fa20b543ec4a0185a2089a4fcc33307fe0e045cd49f584322efa4f8c5ef1a6100864eb802093db26fc4fc49e9936627d24efc9df13e1279e4e389ec9387276c4f449a793c6279a4cdc9d31335265e4dd8996932b26ac4ca4993939e264a4c6c9cb1319260e4d7898292ff26dc4bf497d938625f204fc9a7013d25e64d3897892c726944b1403f805a00fa01ac99d00692526011894893fb00c471f499f85fa3a4a02ac02d00a90146016805080a700b4029404b8146012a024c0a300910136051804c809700dc0254049806e0122026c0370099027e4cf809e8033006404f4017802e027a00ac015013d008650c802093f3280401049f593ea00824f8ca21004127b6504802093d3287401049e7944a00824cdca150041265e4fe8020932b27b40104993942200824c6ca0d0041260e4f8802092ff27e4010497d940a00824bcc9e90041258e4f38020812b0254010409381260082022c0450041010e0218020807f00fc0104035806a00824a4c99b0041025e04b80208083010401040679292019a006c949001924464a4891092672524499408b92f2022a471c97911c523de4c688f691cb263447248df931a237a4afc98d12c525664c68958928726344a148ef931a23ba397c9930e5d23764c988dc924f264c493490d93262432476c99311d924de4cb8982926b265c4af492b932e24da492c997124924264ca8934920b26544954903932a2422397c97d0e5d23ee4bf872e8117241404548f79206022a033c8fb00cd23d647a806691cb23dc033400d91ca0032471c8e30019237e46f800c91bb23740064e0f8bf6383a6f9c7791be52ebe01c8bae96a700ec5a94687808a1a1a6dfc77f1b7d370600c8dc091ab00a446a4df98e4a37e206cc38d01b1390e1d28e429c2f1dd470b4e35874a38d244ec77b1139361e45c8d8681ff00e407f431b814e0c6a0f0c0a503c1087e014821e820700e408140fd807203f2080c0390201091601d8244848700ec12142478076091a250c03d0941129e01e84a6894b00f425244a3807a128a23dc02b08f516060548580809700940254049804a01222c2c0a90b09160e0548582809b00940264e3f85a238fa749c0af1d2537d60588df49adb187c6b64c378f3a30da68dc8b91a3532960198ca49a231eb46884c85806632122cec0b10b39131602284c4897b011425e44c1808a1302261c045098512fe02284be890f00cc2434055807e01522cbc0b10b2d166e058859a8b33))) (q (q (ReplayFast.packedGroup 6 0xf447ca8ccf1f020ecc0f982bd05e63ef2821c04909a90d161a28eb6a0830a643e943458d260d1482184052082411605480a50df9410e2f58603207a2cda820c69f0d260cb482083db207e0ecc1da8b2f14f22b9c14c814f021a195432c85e911261a0423185670fa61472820c6a30d4a0cb41e8838b08860ecc1da830d062618cc7ca815b12322f1c47b8005800a0a7281fc3931f0140f62f1810d14f140ee1ef888505820eca789c81b1e2540e620c8417169d40de3f489f49e2b0ccc78a503581d2178a819c5350b2d40c61eb81df088940be23984d6a05b3e8423b87e7041e33942de502b876a18e4454502995da409e3318c1ca04b29c45518adf159a319c585502390c6282a0d7c1af017a056a810c1b5035604b280fc1b90d3a2d3a80ec7250ef61d027fec1b11ff9406e178829ca03324540ad5017802e260a80ac0171385328e65189b09e5b19c4796501383e60af414e5011920603f2807c5d50b9a030407e500d816a16ac2e8500b841a0a72804c027004a04940955007821a0522802cdd707b2400e1068b74a00316ac05e85d09fff28743f54ffd865a0f641a588e5016e3fd648c815a868b0d147fa8ffb9fb22c227fcc1ab0ded3fde4318b149feb0d142028fd91fdd3fce4898cc69fe323f460e86750cee0f646634fef865a3fb61ee888507661f6c14c87d316013fae30f8f369fd308bc70b4fe78c4e1eac43e4fe590c62bf2614c6b118513f8e2ae85cc9fc31ac46374fdf90c62a2a7eec393065a0f7460e88851eba375c7c0834b0a66083406b8cc7122624240ad8fdb853a0ee27ecc66d18393f5e7de8f918d463e427dec8fd1f7a2d3a7eac0db025d3f4e23b8fd1891a133a7e7c60311fa2d3c7af8fc30b7e16f423c8471198e035466e4fcd88ee134a7e5c4771f8616f27e4c60311fa2d3c7af8fc91f8616fa7e4c0db01a63ef6663846d19b92eb625987708dbb1ca43938cdc868b0d145838a8907a20e2c7b78bac868b1b741a28fbd16653f1e2028fb69f8b3d7c7a18fc38b46169466e4fc191fa2d3c48088dd198e3d7c2364fbf840e0aca7deca9507163ef268ecc2d0b3e17b434f83fd1a3a0dba7deca950c663ef45978f559db63d527deca5b143e10147ddc8fb199d0d161a286dc9f73037c06b8cc711ea235c7c6c8ed0466012c1394345868a3e327dbc3d11d213ed62cf8aea9f1b2a5c7c6886116613ec61ff8aae9f1b0e4c52f8a2313c23bcc7b1434590c23e347d88a931dba21947da83451151319e0868c66868b2a2c1ca8a630c061a4c34f8a85021a17a42f1848d0c3a2a0c3c78477099e1bac2de85c510b20d145e04fb5872a298c301837707fa0dbc074810d150a3ece34f8d209f630e2c7c64faf9f5a09642f486cf1ef9319e30e8c669f5b096425d8f7c9f57239c480895b121a03f406b84a31f5311dc2e04fa78146029c13b4fa5829e19527d0c4770f2616f442c8bc09f2f0bb417b82709ea3180c7cb48fb8c0622a435186a5114e3e041068029065a3e8410b820d043600a4196866b1ebe3d4447c8b4f10be207c17988fb08a60ecc1a385c09f4721945234fa19f2a3e842d185bd08a6217a7d0c8df11ba2464480815b05e60eea7cfc5bf0b8a3d2423c8cc69f3b227c32a8f9b879e3e3a7ccc8fd169e331c7af84790b893e5e47e8901169e331c7af846d1f2a2372779c603065a086c3c885b51de53e562d280d70b7d11b62d1846d0b793e3e0a783b49f1b0f446eb86331f1e101445383d11d6e1a8c352832d043621945058a471f193e4e196834b01ae286c52b8f0386ba399478180fe9f23312437a4f8f865a18cc51589ef080a0f4445388a90d4a1a8c7c6cf8106960ed41d980d7186135b65188a291ada28f27c5c4770e853e265f48cc69f0f0a9c3e94f8587a23e0e0eb84449f030cb41ed8f7f81be0d2a7bec019002a010a5b0c37516c21dc27bdc04704e93de648a892b053a0ee405b815a9eef08bc1384f758af23dce02384d69ee31f7c2be88349e83086c392889d103e3d027b7c21b1bad3dae10d87429dc72cac4098b1c98630bcc6184b878ad2262236ec6dd1dc62c1c5c38f6b16093db63968b509ed72bb45448f69975a0e4c2d08a43138a281c196821b0f22217c7ae834d0e4e1ca439280df01ae2bfc46b8cc70cc211e42de87430c0e1f7c5658b031ecf12cc75e4b879dc62e1a7b2caff10262c0a77ec4670b813b8e77189e11446297c54b8b3315f616844308b310726180c77e8f6390ca2c527a9c5290df93bf610d8ef29dc73b8c7a98eb70d323bf27b0c86515dd3d7e337866b16fd3d761c983d9865a0f6277ecefd1eb72bbc7acc86515f13bf61c9860310d20cb410d87911dfa16d61a688590b6a1d027a9cf5315f23d5e34c8eb69eab218c5894f539d6e1a647a74f51841a085c6724f4f90c22bda7a6c65d1e9716847a14f498b46169446b4f478cd63cb2771c32d152a2a1c4308a931dc63d164328a8a9dc71a6445484170832180c2d089ef135a28ac7714f438c0a32f27a0c741169e14c45bf4f3f8fda019c4c34f3d9496283c5c04f3b8f362b3279cc04703be04b279bc10d0bc53cd62d6885e9e6708dc1198b509e6315bc37a4f2f91fa252a796c5790de93cae18c84429e5304341b743d987b23c9e10b83489e4b09dc13a81f1048d3c8e4a9894a9e431bd4590857f15a11b7676c86dd10ca) (ReplayFast.packedGroup 6 0x10147f84fffa0260eca7f8c8a913de26b451583dd065a307485486750cee2dfc1da90d3186606cc5a74fdb8f122a2a7b4c1f7043d00167808f691d6e3ffc202800497ab1e347ed4005871628747bc8a1d17aa307433b90a90cea23e449e83dd065a3fc41d990d3000940f606e812a9fff294c4ea838b07ba307444286750cee0f6447c89851ffd3f6e3ee883c9ef3218c5234f699e023bcc7bc90fd1ed2276450d8a571fb640f41c88a790c322b9c35986b120e140f67b4903d14ae286c4ec83dd065a43dc35890fe9fb73f6c87e8f6906f62aac1c88a790d263cdc57386b30d62295c50d89d920e30f7460e888521521f8c33b8b7f21b93f6e7ed90fd1ed240f652b8a1b13b23fc61ee832d076a434c61981b31fe13f6e87e8f691fb60e4453c8c1d215210545558a571436276434990f50d623cdc5734fdba1fa3da41ec84151556295c50d89d90d260f741968c1d110a39743f18f110d622b9c7fe903c9ed30f7419683930f2e307444290a920e60d248698e5d0fb61f8c1068f69076641c44534f699cba0cb41ee90731146435c6638f69121218e47ed4f799e0243f44548f79213d43fe7fe8ae70c3229e27bcc3931ef222a287ec3dd1652275452983931ede3d7460e88851cba43e6299906d91f241b284fc9d91436295c87c4f79882e105420c88a51026427c8138f78a1f7196c60e509f9032204c1ec832d17b6105c20a83dd0f2e30744428e5d0fc620ac47a8f11125e00dc79245b78b3e035c2db909ea1f3229440c90f7983a42a487ac6770cea3c4282cc5f120d13de65e2820d07b24164123892d065a0f741a58c1d1cba3de282cc0a3014e295c7a2c79704e93c067a290591e0143ce1888442a1e30e3465a50ef8e56217a876c4db08be1212483c9070d6941667a2886120b22caa875c4630ace12f2874c61715c5439e4528813162d41ee4308b2a9e8b41ec54a8a2b13de2a4c54884051152434c6198f4517970f441968ccf07660ed410a821d1795439606b86dca1c7259c2c050e18d921b147be50df819e170286ecb4f207242ba86dc82b04e1436601b803b1416086c13950d78152029c41d50d5815a02c4345871ea1a7105c85750d19f4e086c52350cf88e6133a866c6dd10bd432e86580ad01621bfc39150cb815a02c439050c9807a00e42e950c78b024316033896a96fb2df466350b988f21f7c7b5507b87163adc85c907aa18723dc5a789770d6a16845bf90c188e642fe33085bca17b186479b4bcb83662f2a83dc38b065a2ca450b8a53080a0f441ec907b199d42ee2fd900ea173101485c507b876a41ec1d950b987a23caa85bcedb15dd42d606e85c096bf18545af50b38cda32da858c75d10b21732857c81b114d42b633887e3110542ae7058f2d198d42a61ef90a78fca2212852c2ed05ee09d2851c2cb110942864c88820a13f03f42e8509d86760ed21cbc39703be1122640c48d1901426e30e8f36a1331f8441b5097841e3f2284ac72d04661d7a849c4610a6e1212779c3451ff63bca848c5a10c793bce1a28b3310c23bca847c497099d42363ef87e1211723b447a4ef3868a2a5c52f8a2313c22c24598839321163bcc58a508b868a219459950898afa14c441a50878b4216f2842c48f20ed42060ee818b0ded41ae05a80fe868b0d1483590811511420e82b81e0a1033b6c7f2507f865a3ff283ec1ff05393da647c893d07ba0cb47b4507b9866229c10681b305e62f2a83cc59f1a8141ae7ec906a9ffb0e4465a4f69978a3ff47b450778b52173283ac3150fca20da839c02700520d3a838c29910360a7449e88f90fa6293a837c0a91d9941b64c287eaa0d70d14780834510c23d52834c59f0b99419e3d58c56a0cb116425150638fa2224c32850618c362d7a82cc40520530f4478b4fef816e0eea7eed0590ca10d161a28fdd1fb22c127eec34520c227145218a89205218cc7f78419082e3f72830cfd90689417e2be86f48a4b19042928646a0bb08bc64a505b808e134a82cc1c70cad415e47b8920a0ab1bec29586f6a0a7096c3b8505184aa0db2827c7671615411e2ae84cea01700f401b8f0513f53eee11c8c389cbb0cb472e4f69a0160ee21a2c345160e2c1475b8a891f762bb47b48ed8a07f1e8462b4fbb95120e4c5218a070c6640fc20288a718660f446184f938e521c9c2998b7498630cb41a583b50766035c0d98c30868b0d1475b8699140628fc5438af7080a3eea1a2c3451f263ada72ec3db1cb93f5e2998b7e9f271a4c32d832d0caa053c20288fb87a20ed21a2c3451d6e0cb435286a30d3e23ec51589ad13de2a4c53f86031dba10545b38f951e0630e473280dd1e862d3c1a681f11f8523ee7c986330c0a411447d8aab082a3eda47dc6a30d4a411c20b88fa9f273e4c05480a514ae180c37e4f938d3e1a8c35286331fae2aac20a837b16ce0f447c94fd7865a10147dd803900760d8c4f94fbb87263eea1a2c3451fae3ada826c20d06993f5e1968fd71526412e1ca80dd07a20d2a669c32d07b6334a7ebc605208a3f5c7db5049a0820eca47dc0dd07221a8c352832d208e020c47d834c9faf0e447c086a50d46105c82389d9143603743028391065a3e541ec834d041a3f5a823c0dd0c0a0e441968f5d17be0d341068fc9007200dc0954345868a2a4c75b860313de26b4515832d0d4a1a8c20288a7071e)) (q (ReplayFast.packedGroup 6 0x1ccc1a4834d199e0f8c1f280d71f2611e423888f911ea24f446e91c108ee26ea8e0c72913660cac1bc80130022003c8c58021243215bc8e0829f040208bc11f89cf0f5e1da290cc033005a004c008800f09ee13fc24687af132608fc6fc4f93934a26740118d130e863e4c3a051ef8026004400791ef0f1e275c8c589968e6726cc195859f0e66217a8c5c033005a1f048c54733842a08744d983790be209942cf86bb065626944ce8033005a004c0088023001e1ce439287270e6e1ccc2e089cf01be035c66e88d711d6331c02491bf09ae265c3d784ff09f6165424680210ba617348d78835036e157c5a751cd805e00b40078149029a06f408c46bb93660cac1bc80130022003c35d921b13bd454e8808cdc8d7726cc1bc80130022003c90c89c30d76271c91280dd0c16454c1fe840b0876278c09488bb01e630fc4f6515390ca272c4d9832b01ba0de40098011001e48644e186bb138e47341a6821b135e0854305922507ca0f8c08d83ab134a2674016802300620d741ad80e901e603ac11789ed05260a343b9830b08920484914897d0b4219848a985c0a4531af462185e90c2a12347e689baa44f22a46198906a44b0cac65a51cd8026004400792191386037430591cd0d76271c0078011002626cc1bc832b2432270c90d89df0cfa182c06e811b0b7e167c4f686bd0caa442491289970c2a310a912cdbd23d9488e65b89de8d77004c008800f2432270c4d9811b07560cac1bc802d006218440ef86bb06b61124117830b051a260c134921f81ba04ba35dc9b3080e26944ce84090026004400792191386488c6b0861103be1bf42a888f712ee102c90f8f430b421aea911c00f0022004c4d9840b13c60ff490f865d13da38944be5221916e22c290fc9b301e617e40ef83791a9948761f19112a4370f9c65a5219801e0044009886113be0f9c4d9921786560de465a52158fba222a6dec6091b7945a60098011001e1ef43d59168a427185c2f152119f862d3a907c25d0ee1483610b8b7ea4170f3c904c65b110d481e47480dd0095107620e835d036e22a2902c52f1105480e05b8158a403440c5a751ff878a0c0c15a51fd87da429a8fdc4750a56133a8fcc033005a165430a84fea3ef00cc01887b50e9d133609784cd0b0547d60a783c6a3e716848ca51f18e72217a8f7c78923db21944e551eb8a661d0a8f4c86113bd479e0098011001e185c3128621137e26544dd91e588ee44da8f1c6751105478672e8c30a3bf0abc04f4ff98d423fe28eec0fb0ba1476e7ec89dea3b31b5c32851d782de19528eac04d0255474e1e7889ea21b03748864f8588063e128bdc0e9021a45ea8e8c4191cc1473e1ca8cb4a39b25f48e5c5a10b7d31a640c8c68a393206435888aaa38f17c468651c58892061422151c3917622ba8e0c3111cca20ea8dfc5290a56344a2b8c9ab138e26944ce802f005a008c0e881e1028a246c48e862311fa2dfc2b889baa37b46ec2228187030634328ddc18d031234328dcc61d0bc546de1178071005a00c4172823504820c9c4d789cf0f5e0a428dac83b087e1bf28d9c8190d4622928d8c2151f8546be1888e65106d46b63588c26a3571a546a951a98fa6266a8d3c3dd110946961ff89b6a34708741f18348a3430b2c5c0519f88363994453519d855e1f4a091c1d101d200bc01685eb024605144d5519b88160d6a8ccd18f1105465e7a4919590be464e39c85c0a32316ec1a6518f90be1cd42de518d8fe2274a8c5c59509fd462625989cea30f1e4410d873ea30b1b2c5d8514fa29a453c0f55183a00e27b28c0c0e922ff07440a1517d83a211128bdcd23137d45e632a897ca2ef1c9c39488d6a2eb01c4016803105260a5c17f8326a2e7004c008800f0f4a1efc8b8c9931b86260a8b7c31904e145b64098836a00f00bc0169006a2d345a4010516b8e522dd28acc7b122b2272a506c319141945a68888992a2cf167c2f98d1ea2cb1aa464351638fe61f428b0c5ed1985457e17c8b80a2bb1d840788f32a2b71f7401051598026004400787bf1aa2260a8abc0df22ab11e48a9c47116e945460e2842ea29f06fc459514d838207aa8a5c7e907d2222a8a4c7fd0ff601ea8a3c2390e560d7c07c88dca28b01dc03a880e9c0b125c70251438f7a13fa8a0c49d093e2d4289fc43b025144f61fe83c6a2771a4c2e651398fe2213289bc59f0be642d289ac59509f944ce22f84c4a2631654391512f81e629f2896c21b152d44ae1e382d3079944a618c87971075449e1ae9103081223f2892c88511060fac1f4852b218d448e39f912190b60d2288fc1c103d1447621283c4a237291400b801513cd446632a8659034214e403d4b73842a2dca88bc3ed0fd2221288ac729065e217a888c7250eea204c888875ca22700f488a5111902622942ad9113007a229c88881b90eea1c943ee90d7106a23f4473896712b61cf42ad844f0a52128434f8580a22b2dfc883511390261dd439287dd106a132439e511185ea385a887c0ef16a544361ee834aa2171b6445a510983860452883c55b220b06e45a7510386ba0bd41af51018b52123c2e950ff84a60e8414950fd81a20cc41a550f78f76013c27d50f5802e006402050dd8d5a31ba7b7c3931edd427e30985fd15cd41ce10d8477203941c605480a309ae28da7f8c5a10c813c0678080051522) (ReplayFast.packedGroup 6 0x187c108826b021617ac4d98379138e3e54017802d02860ea4132832b1efe18744dd81a50b8e0d74091835a89a309ac91f8ba9085223bc4f1412382460f8c2684ba993660f1c1e7924308162ea44f152438d76084413589b306f20cac4e3834b01ae0d240d285c7134a008c8d2835d0886074407f82c302463d7c4854ba9975209aa91fc6bb13560844135810b00de00bc016923ea34b26cc1bc80130022003c22291ef079e469291fc145229a178a135c9b304d6278c205821100de07ac35d89ab06560de4017802d06ba03a40a288ef9366102c10889c70b8e1aec1bc8e63114e30cc91f88eea4831ea43b4523f93660de41958e65081608444e386bb134a26740118f03169e035c7af83e3069525661f18f5e91df171c19589a5133a17ac7ca8e63114e30cc781426b842209ac007801300221b444be89c70cba23bc4ed8861244523be10889c7001e004c008826b0da225f4349806f03d61aec4d5865d0c061bd42b78959137635a44eb88ef244548f61e3923b916e0fea91cc32b246b0de4676508b855e0f324acc033005e00b430e81450bbe13da477c21104d61b6404f806f03d622e46f488b1136e0ff41e8892484d748d4108806f03d648ec6ec923907ca0f8c35d89ab0422271c4d9832b06f22694017802d004621a430188ef06ba0d6c074826b028a050c30e83a9137609942f4848d10ca272c23b84cf09a615e4845804891df21a42e38211138e1aec4d589b306560de44d2802f005a008c301835d06b6112407481d7028a050c30e83a91376099426880070b4a035c7ca85c1069a19ac23b88f5124e087a268c9a5133a008c07f890b121e3d7c5bf88ef12b215e47a3847308da012466e84d1047e156c253523b842201bc0f58dd912493f2e2ad875c924b171c10889c70d7626cc1958379134a008c1ae8349069611142218123058602d40eb8f5f121603fa091c211138e26cc1bc844503ae110c2e386bb13560cac4ce802f005a008c0748123028a050c30f861d075226ec1328f9501fe242c1a4835b124a0b0c0f88fcb043d48d610889c700260044007922fa166277a914c32b06f20d72108d23513c6003c0098011042227b43638dd913660cac1bc800f0022004c91789df0d7626ac10889ed1afa0f9c30c802f005a48a291ac00f0022004c91789df07ce1aec4d5821113da18644d9832b06f200bc016840b06ba03a4914522fa45e278c91a8693190e26ca91ac9b3245e278c205832b06f235f491a523990c2276a91bc3030fa548d635d89ab001e004c008821113da18642f1523383fa48c64978244a45f003c0098011042227b48d0c6c723850846108886123412e3e1578b8ea34308448d089e3117e01c403780130022003c4ef83fb245e26cc03780130022003c1fe83ff12fe22cc1e386c11d9548be1f382112342278c45f800f0d7626ac2e3862513660de4017802d088a07440a28ea7245b32dc32d871ca343004c008800f0d7626ac108862500e201bc8d089df07f61aec4d589b308160f9c915c379005e00b48e69229a2fa0512906c663196d46864308210a0af101c48fc23506b51cce1f38442891f0ad41e542119366171c37486bb13560cac1bc80130022003c4e187330c4626ec82b89e323423dfc8fd8211080e392422481e1123a247c476848ea3f70cac1bc840901f60d72108c9b306f20cac0098011001e270c2f885c70d7626ac399862320ae278c8d08f7f1376167c4d2899d042223ac5a784930b9a174c2a880f9099e135423b847308d201244e5900306920f9c8f6c86513bd400e4d2899d00463e4e10b9002842326cc1bc832b0026004400789c30be2171c35d89ab0e66188c82b89e323423dfc4dd859f134a2674011848f11d223b447e84930b9a174c2a880f9099e11cc23488f519ba0f8c10883489eff0f947bf448f8be2167c4d280130022008c007848f07ce0f8c4ef8b7f08e6170406b83471f2647b28d0c9bb00261dcc3c18795139e275c3b384bd205f1b2c681448f8be20d2c1a480d7134a2674011848f19ba08341088049205d123e4d2802308d2123c68984cf09a614ac906804886b32674011835903e2454a135c30b045e00b4018877304d60a444d750578d7626ac39986231376004c008800f138617c42cf89b30dd20cac1bc89a5133a102c1ae91bd01f648948d08445088607847249056a34326cc2cf85f106f2489400780110026102c8de832b06ba03ec8d089df01f226944ce802307c647ec5a78b7f08e617041a3886513961e3c36e8bc0a44b1ac424985cca3f70f8c0078011002626cc1bc85f1081646f4195835d01f646844ef80f906b61aec4d2899d00463924732823b089222ac0f085cb1236247443288d716fe272c236878f23f546864d9840b06560de44d2899d00460f9c4538b63196e0d246198e650cea4682817cb7f237e40ba90cc1d1028947be1bc83ff19a147364d985c706560de40098011001e03a408c81c306ba07241ff91a5878e25fa399c0130022003c4d985c70d7626ac195837900e201bc017802d0e66272c43289df07f60f9c8e6814501d204640e1835d03920f1c8d251cd8d7626ac4d9837900de004c008800f03a2079422283fd07fe102c4bf89e3078e05d48e0c6c111691cce35d89ab0b8e47341d480130022003c4e1873110ce47bc2f889b306560de44d2899d0046)))) (q (q (q (ReplayFast.packedGroup 6 0x23f41e383c50a9605bc181809ea2f3400c0098011001e218c4e1886513be15c4091837506da03a48fb89e3245626fc2f88d210d261a7c8bc89c7022e04ec09a88cb245948ae0078011002621944ef900302460db41bb837510c615c40108731134a008c086899501ba47f491586770cea23d449383e7243648641a8832f04ca087a917c1ab035a22a2915c0130022003c4329222a3ef400c0918375002600440078863138621944ef91f7021a265406e860b042225f43689003116947de0098011001e218c4e1900302460dd407489bf235317c48ed8d20a2f3004c008800f10c6270c2f8886513be048c08481c3132a037466182110cb645e2801c3fd002600440078863138621944ef85710042400c1c783e723523cac4c151a980e24634091802d006245d41b28290a31b0c04193500387fa38060098011001e218c4e1886513be15c4010838f07ce110c2228319062e07444d787a30f76264c4dd900313da46344ca921b21fa0764197885d0022003c00980dd10c6270c303886513be26944ce80231a9e38042e0518d824600bc016810d2319400e0098011001e218c4e186070ae2008443289df07ce0e3c2218319135e11140e88317024600bc016859f237a125c2e980e9200626ac8c6c39f0285400e2cf80130022003c43189c30c0e0e3c43289df134a267401180dd2436330c07685c1065e380633a8e008ae3004c008800f10c6270c43289df024626940198023006248fc4c9922b200626fc2cf85f107ce46343a791f70ee61ecc4c189bb092e32fc2e981b701d248bc8d4837506e20ff41d68443088a46f408d8313061a15c40f084cf123a11cc5bf51a98026003c008825f060646a2917c0130022003c432922ea007400c915c0130022003c431838f1385400e9158013001e004443289df024600cc01883e7231a1d3c8fb87b3130626ec5b18cb70a6619dc3368663138e25f4924899501ba3ff487e835110ba400c23485c0a493043430c8c42a48f109445a522b8026004400788632456270a91fc03300621e748c6874ea47b10ac216809ea4770c1c12f522b8c0e180c4cb89c70f6647e290ec33110bd33d60098011001e260c4348123045e48641fe8cf4a433048c1b68375239b04341d64cf5884a26dc1e88cf5199d469617a91a4a36f07ec0f88348a34b0ba42215181866e453e2d2885ea0af077c6b086fd0aa2160a700c46916e92fce23b8bf31981331624b8582991f193c3e84ba99066112a4d9c1d11989256623885bc924b196c38c426b8cc6221a108c5a10cc616fa091c123137e08444e3826b13c632444d948ef88161dbe1958379191d1aee409876286b30c642bf883a84d708440078013002209ac4bf83590ede1aec4d5802f005a23bc0a28875028523be1ac800f024626fc038806f02323a9c0e491cd247622ca3b7c07100de07ac0df81bb247a453a1acc00f002600441358211138e270c4d98123137e17dc1bc876f11de415c19589a5133a008c2cf8f7f12b20d7c69085d3234a407c4928ba901ae344c1ac8473243a0d224acc123137e167c0078013002209ac4bf8211138e270c4d985f706f21dbc47783fd20ae47ec35d89ab065626944ce806f005e00b401180e9028a48ac0e881eb0376380437b83c7169e0f3c4ac8f5e91df26cc10886bb13560cac1bc806f005e00b41ae80e911de051282bc9b30d7626ac1958379005e00b42038e492206112407492188edf26cc09189bf0422271c0098011001e270c1bc86bb13560cac3b782650752460482b89b306f20cac09189bf0422271c2fb8f271efe47ec4d2899d00462d3c7a88f5f16fe08c48df835b24561bd28c0c59f0bee00bc016869d1c0246046914f2787c63c9a3b7c123042218a44d989bf138e004c008800f138617dc1bc832b135e48fc2038e4906b6110c1178241236e0f9c4e789df0ede1a4c5d8523f935e26cc1bc832b024626fc10889c70026004400789c30bee3dfc31491fb04d625fc038802d006248fc1ae835b01f208bc922924703e208fc1a489cf079e0f9c3d789df05221dbc3498bb1133e0c9c21383c48edf1ebc2cf85cd091a1dba923c59f0bee26944ce80231ea21a742e6914119bf126466f8244a48b0f8c1a492438586110a91fc123042218a426389b3065626fc4e380130022003c4e185f70b3e47ec13589a5133a008c1fe91a501f248ac2e6848d247e264c8a0859f0e5a217a91fc9c7006600b40098011001e1ebc27c856f0dea19744be88b50dae1b54725809ea4570ff48edc693116946964d983790656048c4df8211138e17dc7bf859f23f626944ce802306be34842e98695203e1a7448a890102ba255c0628ba91a26113c5a984a29753269401186ed1ebe0f8c4acccd9069124962fb89a500460d2c4ac8d0c818b035c06248ef83a207ac0df81bb234913461f281dd088909ae135807100de0ebc1fa83d113660ffc09189bf0d7648ac4d5426b8422271c0098011001e09ac43091da84d726cc1bc83d11bae048c4df83ff187207c411791fb06563dfc10889c70bda167c4d2899d005a004c0088023001e00c44e1862908860c2c1618e4904ce3d444d7869d052217343d7849f1325048e4d98123136e0ffc1e891ef03a22492091c9b3002600440078211138e09ac26881c5038e06ec0b7897d0cba048c20588b513c5048e35d89ab247e) (ReplayFast.packedGroup 6 0x149c282505b8ef6125c23b905a984315c44e5821b0026004400788611842277a7dcc123002600440078983006243fc7dc89db074649ca7dcc5711396004c008800f1306086c3bd872521fe461c80e8eab24e214c42388fb9136e479a939c99501ba49c62b889cb0436227480e8351069a0b341f2926ca4df0fac3348886a4db15c44e589a5004614c4935c471136e331a934c11306e9499e06e8350a4a74444010523d8cda220a91bd23704bd47e63368d289fa33f442f0518981ba36f28bfc6630b7945662d392669a67086c699885b178138063368d709bb30c2c42849bb88d61c9c3a049b7933a008c1988713865e235a018c03122fe26ea018c0130022003c8ac89c31c0226dc8ba8983024600c44f18dd9137e167c389848d0ba649a407489cf06de12c491e4713802600440078021063215c44e58789006600b403984f909f615bc41e87db1336462491e859b0e2622c28c4c12300e2004404e85650ac222d43ea8425056537660098011001e008418c8033005a01cc8c484f909f6185430e89c70b3626541cb85651bb146262b889cb0246004c008800f091a12bc259923d13260db41178df88063004c008800f22b2270c70089b7004245d44c18571139647e424680311b5e46244f651f9806600b427c856f2252204c3b389ce8063167c0098011001e26dc01085711396048c2468daf0ba6273c07484b106de493c01851f78ade13e24dbd1f9136e0044007801307a20cb42b889cb21fe048c8bf899724a600c41b7836d1db60d2c4d780dd049e47dc4d54031936e0044007801307a238048ac89c30ae2272c87f802d00620ff47b789af052e49961858442a47b48f409152539c02004c008800f22b2270c019802d0b1613e424684af096226fc4c9859f24d147e67008033005a004c008800f24a627b48bf899723f2271c932924f0b1612bc27c5265a1fe048c932836ea49f048c2118421013d45fe70080130022003c8ac89c321fe15c44e58123005a00c43c784771d5626bc1498253052e264c185872519822f0410a821d240e03741a389ab22fe493a929c011001e004c0188e0122b2270c2b889cb21fe048c016859f24a626ec3c78eab135e0a4c1298993092e49a2929c0130022003c8ac89c30b3e38040919253091a174c93480e9139e0dbc1b8825b0962108c04f52538026004400789c30b8e048c019802f005a13e427d85950b1618ac92989c7028603a4084917b1f66027c34989e3084222d2934c5711396048c2e98df9192703a464952678d521742932c1230026004400780e9021a36944ca525f83be04a2925cc490b0947de084809e9c0343fc0098011001e1dcc2b889cb133a008c70089d723ee26bc3e087a91376264c23b87250e7a2f041658215240e035c06e80df249614b4299846d09ae235c4748048a49726944ce802316fe331c47588d7009212442695207934a267401185c10b8a21747a485331efe331a8fbc7730ae2272c4d2899d00260044011800f04363aac4cb87a71326227480e847908e2479c198832f11ae23747dc835107c60f9447a4fb98ae2272c2388479043626944ce802301ba481c7dc82c704ed479e2b889cb043626944ce8023069a3c9c06e8fb89d5715c44e5821b134a2674011847717823e847b5885910b61ca439385330b823dfc7938b7c9c0343fc0098011001e45643b985711396048c4138e0113061f1c10d83191db609c44bf822f06da108c21091f7013d380641390ff002600440079159138615c40918e0113261f148f3924b06da15c44e58123001e08bc1278e1713c622d434981cb22f6027c36c8eaaa3cf004c0078011104e38044c985711396048c038802f005a00c41fe918d051a08bc1b58e1713c610944db832d07a232d422289ab03a238f2700c12300e200b40188e00a2b3004c008800f23d2497c4e38011001e004c8ac9173919249940105159a1fe497c4e3915913c615c44e580130022003c8b989970c4245a443e5173a4be271c2b889cb23ce15c44e5847710fa49948b989d6a4cb15c45b289caa2b30044007801307ce15c44e588bf24c626dc19691e710fa45645b28020a4c735dc09152618cda37ea92ec66d24b9497e008800f002642cc8f4525da43621747a14c4581d2311292dc40f1701496635488a8a4af22e445952558b4e1a542e85253824601bc09b81eb037e0dba928c1230c3e401a927c12306de03a408689bf0b3e3632926c66d1a2543fe1bb838f13b6048c037802f005a00c4926838b071a26bc4d590ff05260dac0a18149037e18940f5524d8022003c009924d0716260a926c123071e276c1bb836d06de093c008800f0026048c1c689ab10c204244ef809f16c632dc3ed866313363a0c4be50ff8ae2272c009800f002243fc4c987bf0f8600844dd8dbf23d143fe091802d00621eb487f51dfa006477a925c36f024548fe2cf885ea45b19b4443522b821a18642f2517f824600bc01683fd06d645fc22351f782460dc43b880e9091a12ec4df91798b3e174a700c2531c2a4634146457180260044007886513be15c44f18e01196d400e36a88b49c03400c0078011002621944ef866d0cc6271c8e0897c8ae301c4037886507f645e480180130022003c4ef8571004226944ce8033004600c45b18cb723fa1f6c3f186770cc61d3c663897d1c02103c202840d12fe)) (q (ReplayFast.packedGroup 6 0x37466185c10cb6119c5b9871f00e23bfc34980ed0b9a276c68749d7891a29045b98a450cda2974335866f0b3e17c41c789e5016202ac05089a313c6170451c8467089e13e43b989d70be20e3c5208b730b3e1704522866b0cde02844d18331069a0d2c164806712a247c423d49e39a1a167c2e0865b08ee29245b08a4116e6291433689e296e702c40568d1496c308444f1c86514b91bfe036806b00d23a7c4e98091011a023c77f85a70dfe1a4c2f585c7016202ac3168a2901ba17342e880ed13b63bf427c49db81ba131c2d3838f13ca02844d187731a9e198433285c1089e275e4eb83cf113e21943ed8a490062027c5168bbf0f5e29324ebc9e50142268c1a58351065e027c77b49d3812202340478eff0b4e1a4c2f58d40939f06840ca83c893971aa445249c78a6e146a4dfc19302e526de16882b2934b003c4d249af86fe359a4d5c551220926964098a2513252676359840f11551c2634f86f48ae30f9c445409f88f211c45b9406f97b21274282845c80671c94037803300e6027a091c5d30ab61742019cbbf13ea00ca04fcf33169e09c41638b7e80e708dc7cb875e80e317444d9812880df0864019c20f16e900c62cf85c10436004c238834d06a2216c19891bb0e7e237416688f4805f03741ca8351041638ba016d283198d008e007804300820cac19689e91baa25fa009c215065e0d32008c0dd1a65003e01185eb00260044007802d06ee0e3c4ed807100de265c4e3838b00e626ba016c0230bd6048c019802f005a004c008800f0062270c303860b0c0617c44cb89ab138e27b40868145013e273c25985e70e1213da04fc5711396004c008800f0062270c011860b1356048c2f585f113da401c1cf8983043649c42dc901c8063008c2f5812300260044007806f138e00c44d783a100e2265c039d18b0f8645d2037c1230026004400786050bda26ac4f683a324a100c62b889cb004617ac0098011001e00c443089df00de21f4038899722d2278c50e926312fd01c62f581230026004400786090bde460c4d5406f8026004400791728063048c0098011001e0e8c4ca80dd1841008e4e9800f002600442b889cb024600c44db89ab073e260c10d83a31386333c4bf8fb9139e008c1b2924f0ee21da425885671d961f32011c00f002600442b889cb024600c44db89ab073e260c10d83a3138643fc667897f16c201bc03987db1d06467404f8fb9139e048c4db89ab0026003c00890ff00620e8c4e1857113960e7c4c187911d56265c63389bf00e2278c10d8ccf12fe26944ce8023034a04240b78375078e073c11783cf03a2079493b827106a2271c18680df0d3e3b7a039c57113961e4410d89a5133a008c39f874310b61ca43938f2706920d341f2847916f901be0078013002215c44e58123006226dc4d5839f1306086c1d189c321fe1e44667897f00de01cc67a83c702ea026c084851b13ae0dd2765c7d10fb61fcc5b189de99eb003c009801112fa048c01889b713560e8c4e1807113c643fc2b889cb073e260c3c8821b079e0d441a4885b230e1d0476586a913da486406f8cf524d93b2e2b889cb002600440078123006226dc4d583a3138601c44f1839f130643fc10d834910b6461c3ed885d06a202e44be8ccf134a267403988a9081e10343e885010a3618f4323854b03163b925b0c00f002600442b889cb024600c44db89ab073e260c10d83a3138643fc667897f00de01cc5b08ecb078e0f3c1a4885b230e1f6c3e885690a352d8634980130022003c0918031136e26ac1d189c300e215c44e5839f1306086c87f8791199e25fc7dc89cf16c20f3c1a8834910b6461c3a0917b01be49b41ba8cf5845e49da5b0c5711396086c09180130022003c1e283c7055e071c327809f0d7e2d844ebc7d1045e1f6c1388b630632277c3f989d680e3003c00980110ae2272c0918031136e26ac1cf898304360e8c4e18ccf12fe01c4037842519ea275c45888b511720fec88e8c5b1d96071c4e98123084a477a67ac00f002600442b889cb024600c44db89ab073e260c10d83a3138643fc3c88ccf12fe10947dc89cf063209c41178cf50ee20dd44df88b5091a03a434985d4a50b19b437e526b917622c2903c1c3022d47ce3d48c5c936f03742b889cb21fe4a0c4db4d338f2634ca4dbc0dd0ae2272c87f89b7043615c44e589a500460d341a8885d07ca170423c926a936f3ee44e7803121fe048c0098011001e26bc1d089c3135e03742b889cb134a00cc01680130022008c00789b7069a3dfc10a91f308f211dc2388b7f132e4a1447587af13da0134259812f09f6077c30a89c6a3e7048c12985711396004c008800f0b82481c42c859f0e7a33044f6877317a6265a7dcc03121fe15c44e58123002600440078fb904ca0e7c4ca80dd250626dc1a6800f0026004409180311f720e844e1839f132a15c44e590ff04ca037494189b71efe486c3bb8725134a267401182151f3e47cc903873ca3e715c44e589a5004611e423b8b7f11ca23ac4b6804d025e077c8f98678936f03742b889cb134a008c42e85c108f211dc23889b711d2331c02681d9025d4a164d2899d0046331c5bf88d711d603b48ea528387c608741a852818b4e23fa93fc6d30bc549f625f85e8a4f703a41ba52798d82340a93bc313043209c293ac12d04d21122939c73d23cf) (ReplayFast.packedGroup 6 0x34fc789879d14aa309c86687a3145a1dcc46c89e501424a9407880471202206c18788ab05ea09d2952c0fd036a06a46e250cd991e293469f8f130f3a29543d18a2d11b203a42ea8a3913ca02b405580a1134603cc07d80f91452051406790cd254a4214613929f16a14a9646c80e9015602b40798a29028a033c951cff92543196c68650cd870e433294fc41b103622aa866c33520993c4e46c85d514723c4c524435593ca268c07c835521993c4e07484771e2534fe6478a4d1a7e3fe42cf8e390b9934fe46c80e90cb602b40558d3e9e2702b4055859f1a7a170246cc8d9191e3c4a946c14d0296031c08c4f138b3e29346c2ce390ba523666478a4d11b21e7452a87a3145a1dcc2ea8a3913ca0284047808d134602442cf85d122b2174c0918fb30d663fe477f8a450cb619f42de8a5d08e613244438883059a46ec5bf8f13169d236664788d91ff2348a2eacc8f149a279405880ab1346131c6c28a4911b23fe494f87730f5e1e9c5168a55251a17542e888a5091a21642d585a9103213dc251846712aa1d041078cdca51b323c5268d85253e1ebc51680ad015603a49468d3786ee0e7469b528d81d229343d38a550f5e28b43b988d91ff2292405880ad01564a345148145254628c407d80f92542119c83c84f6a543033c95085c0a54702ac0568145019e1ebc516877301624a8c27b846704364a5a946c0e9149a1e9c52a87af145a1dcc46c8ff91492131c05880ab00da03cc07880ed14624a8c27b8467254212242e6844d149a279405089a3114a22a440c8771045e4a32951c76518560dd2950c9e50142268c42c85a9114a1d0440d8819041e2d4294fcd85253b02c4055806d09fa13fc94dc45f09113fe605880ad0d261a7c38d8a449b0b323c52680b101561e8427e84ff091a119c2cf80b1015a1734349869f148a35fe38d865b0b79323e2e380b101564a746bf85f1191e361451c859f0b9a123427e87b3191a29526c2c9e5016202bc05089a3092e32fc2ea90b110b216ac2d48813103a22a43b08a5514a206d43f88f331b0a2142647c5f114924a6c647865b023e29147fc8a5c9aff171c6bf929d8ea202c405580910ee61e0c94a8a389aff1a7c522808d011e02443548eff015a1a4c058871b0b3e17c433e8a5d0cb61ac435989e50142268c2de84671afe16fc4418887031214c41668b7f169e207c3b182f5114d4a6e5248c8f148a1a7c5248c8f148a17dc2e388a10122023494d4c8f991e432a94dc6e5011e0234048859f0b9a35fc23383f90b7a197494cc6511dfd3fe634f89e50142268c705888319fe3f8461687e90fce207c7fc8b80a52f1d0442d834c991f21a43bb8c8ea52b13f489984fe991f1c942e38731016202b40558c8f14ba047c463871b14aa1a4c4098daf1156123424b8d7f081628e423384fd0e82085494a4c8f914202c4056808d00d601a4048887f16c632dc1fd87db0cb6294438d86930dce22a46478d46a52b1d4439889e5016202b4050811f118e1c6c52a87c70d26204c70b8daf04ca22ac4ce849f081a4a4e045893104854a463fd87d0a51f0f5c54c51498f464522946c4a312aa256c66e88e7041e0bac1384d178c0e345a91dc37124760dba945c2b10fad4a26473899097130b7c5c48d14a50f109c45a527185d642ba1f0c883110e1f8c1f08cc6a2bb42c42e685d5103a21642d485ab22b949b6165834300ce217c4c392638e6e1faa928c4690b760d441a582cb03ea0cc45ba524f8a8e068403d52198d8a15b28f8c33910bd38ae34c86031c5216f423c84771fe222a47c886f503620be47154ee58c8e18f40d881811dc9477e3d4918b84a21da2679c7e719e5460e79686f50dee15cc0c28b80a2f728c400b8015003227a28bac8870dda11128b9c8a7186648bc1768b4ea2d32b0c6f78aaca2931ea44084bf38c0e2fca89dc02b00521d0a882c769220a1d9a88cc4ad008944162568259008943fe8c0833511b943d639b9120a1c317b46c349959452005c00c8015132941de1958c64a00f0cac1bc835a9f7315f433587089b0f077433786f696e722ec5b94cb99b0e32e27d7c31717013eb622790769efb0f3c2254cf58bd60ddc13284c716c228a430e839f147a33d451849db8e6202bc05589db1efa29343bb8df9045e0a4410589fd177e1f6c3e98a509efb0ddc2f58c570ed2317451e822f14620cac1ad83fd116a167c89d49db891a276c3b38a4c93b71ddc4ed400f801e4462767c00f21c13b2e00790f49d83003c8a44ebb801e3eb2757c00f1ef93aae0078fae9d3f003c7674095801e025273bc00f1d5d38be0078ec08127003c0494041801e010204bc00f012d010e00780429c33003c75d4045801e0112512c00f1449200e00788028d0b003c3424d15801e3862687c00f1ced31060078c409723003c5c8407b801e01ea5c5c00f17152db60078b6c971b003c5c64cf58656167c3d78c651499276e2f5837710ca29243928265098e276c45d8a4516c228a430e839f147a28c4610c59f16fb0cac42f4b6193ca02844d18a4181ba077c0099283025e3f14475804c93b721945248725011e023404888af11620ff44ed8a3d0c2a1b4430e8a451dfe3d3451449db8bd60ddc43489e50142268c2e3859f17b201c424e862b073e28c41958d8e80e3432c2cf85f1071e02c405680ab011e023404886231452))) (q (q (ReplayFast.packedGroup 6 0x160435b83110b9a12349659129107628b43b9877d259b2d0c52652cb85f222d46b7c443084a35ba882cbcb00e2297451485f310d2023404780911a56198c77f865b0b3e171c4f280a114c2232c2ea91530e0a18b49658ff91b562d3c4538a4d05da1e9c221910507ae2e8c51a52cb945201c452e8d2b0cea19dc05089a316fe0fa444292c98596499a8afc85b0b3e27944d1875d0ebe12740fd847b11ba02e42e0515381e21acc2e850cd80e2297490d8a289fc7157c7f14ff993ca0284206840f169d3eae1cd921a9b5727940508fe1169e352e2068c549a5734ac5e5c07114ba02c4056808f011a024451e868b1796296430b871b0d7a3bfc3318d4b1b91365e3ed87d09a9701c452e8dab2199338e42c87270e52338c2e04c2788ee1e3c6608bf3110a220c3a187270e5219d41648ce2979728a4305868b147a01c452e89e5016202b4050808f011a268c0488bcb0c2a1c6c34986c70d7a298477f86630b4216fc06d85bd04d6220c7f8863d114a22a42918c26979728e45148bcb00e2297430589e50142268c1f38bdd196e2d8c239867724a1346e2d08cbb8cc6353a613c2cd036215648af402f87ce00ba5e5c395145125761f4844288b306dc0d68d4c82ff15442af883480e3257403888c7118a296445d80ad02fe02c461386930e3617ac22c8a3d0c3228a430a8a390e6211dc4468bcb079e2f7222cc071015a05fc05888c514b222ec4638c270d261c6c2f58a6110ca292452a86b10d661ba44f280a11346167c65d8bcb079e0e3c22c811b0c464b2451c840d081611dc88a8b4f1202170448680d701fa454a22cc071118a296446388bb184e219465d8bcb015a05fc05886930e3617ac524838f079e171c4f280a1134628a431690fd01ba2f74263845906a132ee446807088b3116404f4b73a326355a4f1c40b173d116622c80d88dff1464328407190c2296437f87db2196278c5248071147a186430a8a29147203745f944598b3e17ac4f280a1134628e43118a2901da037466185c106a2004c238809f043633740c388eb06ab0134097407180e229844308a590dfe1f6c05880ad02fe1c7c34990cb0bd621945288a490fe629543c492cb06aa1cfc19f923e86ab167c2e685d113ca02844d1872508b22294454881b103206d45a786dd06aa03b47d5407190c201c452c49e39b2e1bfa4e9c31908951bfe6968cbb00e321a405880ad02fe1c7c34990cb0bd602ac047808d01222dcc7fc886514a23bfc2d38d1b00e21bfc4e98a390ba232fc4f180e9149a033c960814299772194530817f113e0f3c05880ad0e3e02bc5248cbb1a961af451e88532597432c2f580b1015a05fc38f86931492167c2e6848d13ca02ac05089a314aa4b2c233847708f228e431184f914520e5406e8031145a22943d7881314994b2e2f5859f0b9a123469180e910d202b405585c117ba033c51481430c4628e465f8a4d25831dc43b3827f0f99352e86585eb02fe227c1e780b1015a1c7c04680910dce186430a8a29147211dc5ee4bcb82fe2924047808d01222f2c77f8d4b0d26227c4638c269a9705fc53080b1015a1c6c38f85eb118e309c3548a3d0c3218545148a390b4211dc85a4bcb82fe298495f889f0e0a231c6138a5114aa2f2c32a86510a32366c51a817112f20ac46c583c4979705fc3498a4914a22794050855f1146206c6a587d30a3219545e58a3502e24b02964c9e50142110c22291bd0622420a963c91b03c1309e5308c2712b94afe05880ad257e1c6a0bfc67d02fd4b163cb8d18a587317451652bf8d7a175451e4c27984e34e66438a30984f295469c85eb13ca02841a992bf147a22a4206840f2586046c3118a39184e167c691847712021704486900d01f94b0e51e83fd0bd621a42cf8d230b9a03a424688a5102629343b88253075a0dba95fcd390bd61c1430c8615145228e44548a510e62047c047808d01220ff42068405081e28d495f8eff0ca21954448851902e20f14960c2b112f14afe23b89e50142268c2d088a50b82367440c80db01a619845a786dd16fe1f846604d398e62047c3c480b1015a1c6c2ea8a3d0d7a2e4c64388a9114a28c41fe8813149a34e41ba822f04a628b495ec319043609c269cc08d00d204440ba88911a8d2e4e1c28d3907362e4a95dc78f17812ea65d486fa97bb0e5465a80dd17b94ae64158446a56f0b1c22152b5831a0d2a959c37504fe0dba958c22f05214abe0b883caa55b11dc51c52ab8fba2952954c9e50142268c47a8cc711ba242419792a7853e0802951c08f011a02443368663148a1b0477f52998d261a5494c52a18cc6220a86ac1710cad35d605880af1ae9433630b90ca9ff328f436390d49e2704640a24d3f87ce0d2a69ec0ad015602349464d378be245e2647ca5d11b31f6c5b145d58be21752397c0af0156094c1cf82948bab175451c872f210a3fe464792a08e5f236407480ad015634f43974c8f91b203a405580ad019e05145148d351ff11cbe9518d3f11b203a46478a4d1e261e8c5168d370e6227944d190cd209a237439785ab017e217a866cc8f149a34fc789879d14aa309c46c80e90f4628b469b92a7219a4136197904ca54f279405080f712024a9640d840d1155433646c80e9191e293469f8f130f4628b469b89e51346337448590cc9a6f02b40558d36a19b175451c8c8f149a) (ReplayFast.packedGroup 6 0x297261bca3100e2291451e869f0b3e17b461b8d1f145130de0388a45147a17b42cf83a51a7a189c51c8071148a1a7c65f85cd149a12343d68766966b061c222472f87ce0cac1a5462d8b4e1aa465f4447915206d42e8407180e229743168d390bd618643118a3d1472167c2db8d47088d16de1f58677110d111e3168d390c3228f42f5859f088e29840388a5d1a6a29646148b3502361ba44f280a1134616dc61b88e516fe23f44908ff91b5607844538a4d10360bb452a844907320e145168a310f521cba61bc3e913ca0284614888511fa1fa43f2840d1492294452a88a7186e207c52645b78b6e18b469c86231472186451e85eb088e298469a8a59166a01c452e811b0dd202844d188e91236259c66381e107d2350c1cc8385145a01245188dc9149a385439783fd0f52295418b915e9b931e0c24b888509aa1f949254d4387d22214163844a8b6f18b469c8619147a167c2f5844714c22cd40388a5d06ee30a42db840b114e46f46a14d478cea11cc2de4d4393ca02844d18cb7065619d47329245170116de0388a5d0c5a111c5308b351a6a296469c85eb0c3228f43118a390b6e1a4c2cf83771852046c37489e5016202b405089a314620e7c516879b07ce32dc5b1865b0cee19d4928871f0b82232c06b882724da0d241978d43114e11147cb90829a87279405089a3081a3fe44808cdd121a03f488045b78b3e0ddc614811b13ca02844d18c8711521034480890d07ce32dc5b185b70cee19d492885c09a73111c5308d3514b201c431680b1015a02ac03580690baa28f4345871b0d26321c4548a31021a05141fd8e411a8d2cd62238a61081e34d452c8b35115134d6056862d0c4a111c5308dbb01621c6c3498cc3074634e2661c0ad015601a40a6814b018e039259ac44714c218b4047808d01221acc3578a3d0d163bfc30c92be888f18b408d807114ba330c46088bf14aa29646a18d350b3e372433b86630cea4a8c59a8a4d20b6348c2e98123091a432c0dc81ad088e0c645168771045e094c51890cd870a0d82223c4470892466445a50cb91421ba486686b712e222d41fe915ea0b7330c6a1807114ba18b469a88bf14b2230452a8dc9254619d433b859f02361ba405089a320b63f8c45a83fd219643348fe88e512420784223844923330f5c1c28a35084a28c28afc07114ba1ba405089a31236331c0f083e9088d43364f280a113463ebe1888faea1970ff407d81a91462109451a83d72572221282dcb35149a330c6a1807114ba18b469a88bf14b2230452a80ad1b92196c05892a30e36188c51c87950cc619d433b859f1142046c37480a1134635bc66388f511ca25c4476892120b617342468493219603ec0da81a91462433418c8a2d04a61dc2866c8371102111a865c07114ba1ba44f280a103c223f41888837116a22041fe8446a0b71e540db85cb0d6e15d426a9129009135be3f28317106d2cd66618d4300e229743168d35117e29644608a55015a372432d80b125461c6c3118a390f2a198c2cf88a10dd227944d18497197e174c0db8d6f0eba2cd4396872b0b82133c05a8551001a433259ac4970f2a167c2e980e90cea19dc4f280a1134611a459a8a3101f238c446b91fd198d35be4f280a11fc6205c8824b35811a023c04886631dfe4a8c32d8b35145a0c641cc88b507fa35ba59ac0ad01560e7c0a192cb00d601b459a86549b9301c465b8a5c8edf1dbc3b44d35947a186469a4d43998622fc52c85eb0be234d605880ad147a1a2c363871a998701c452e8cb700e2297405880ad0cb64a8c38f4bcb816202bc6a14831a33211ea316c831179628a42f980b1015a18b469a871e8c5b18b45308a29179617cc0388a5d2546330a316c83121962f2c2e380b1015e372452a885310aa1f6c82d862d0f4e1f043d98a4d145a2274524505b979628a42f986210f621efc3d28a39149228b482d8a4c9b9328a45e585f30b3e01c452e9153185220c44f280b1015a02844d18cc323fa196c33b867516fe1c7c5a78693254934ae1c1832b13c520c64188a5900e229745b1807114ba232452a87dd1b9120c6514839b00e2297469586750cc619dc5e5859f145217cc37489e50142268c4188a3101e6347c2e9812322be0fa40338cc711ea25ec893885b21fe127493a8085080e1adc5f38360a4eb02844f289a3198e449c19a88f912622dfc8898b4f06c2074c93a8244a59f206c20d88a6a2bf03cc0918d1f00e2297437488850142268c8af82c700ce2dfc4bd92cf0d6e074c2048444a59f2794050840b259b45cc222515f93ca0284221840708161024882c8e7219b25ec35b4831979601c452e8a290be621a4046808f012234ac3318eff0cea19dc32d859f0b8e02c405680a1134643348828087011230a47f18a6111821b0452a871b23fa18b403388f916fe23d44a8894711d620c41f3844306a60cb420f4831898e216c2f98319145a013496788850fba20c49698a4922be12343dd92cca59f110496752d38fba20c4524875d0f764b4662e8a4ca59f17cc90f52cb884a0dba882cbcb00e2297451485f310d2023404780911a56198c77f86750cee196c2cf85c7016202b405089a3220a23043608a550e3618b426391fd16fe23ac96580f103a6174409681b91b8a0132965c08d011e024477f86c1114201c452e86e913ca02844b48973169e)) (q (ReplayFast.packedGroup 6 0x295440f881d1142279405880af01421f6c69c8853119a21fc6cc87ed19f6260447e8cf98d4a361a339c071148a29644bc8a4d172628a40ef839b0d16204c52a881f103a228405880af0ce603a40948cf90fb6214c466887f1a7234ec6ccc2c7059a112a69dc071148a279405087ed19f6260484086a511f934e6299852d0df933ee05089a31e7d33e61cd8071148a077c3bb87250142268c5df873d19b211dc2dd80db08f2431482b467380e2291452c8979149a2e4c51481df0ce21a2c528881314aa207445080a11346178c2f28693091a358437d8df90a5608bc67c87db0fe62974339888511523fe41f48b7e99f3332404887d11b561f041d6837097271a2c4bc8a4d10262964338810d19f62e4c67c4cfb8ce204340388a4514b225e452687770d16207c40e87250142268c30e8a39257633047cc82cb11463fe46c38f4716fd33e639280ad015602844d181450296033c1cf9283145a086c8c3901d06a214c41f283e71e7d25e652c868b0ce2228467c8da5147a34e45c98cfb12f2206c52a8a5119921ea48ba8a2c99f701c43018a4492f3369451e8a591a7225e43388cf9172636642f284b3147249447cc8d3a93230b1418d49799b4a28f452c8d391726101451a840f0d16228c0388a450ce233e43a889e50142268c6c389791d9a28e423b8f471dbe239c47e8991198e0b2c1618cfb10413b7e2b990469d9b01c452286710d1633e44f280a1134612cc62b8f670ee21ebc52a822f145a206493b820f1f9d25e64bc8a390966315c7b387710f5e2954117916f145925e60388a45011e0234048847717823e2c42c885b0fb6463c2e08a510cba033c77f87d30fa20ac428c89791d9a04440664d399b4a28f40388a4514b219c43458cf913ca02844d185eb212e28e48658a29021a34e47cc83fd1146103c6c3836f06ea0ddc1cf822f145a49dc10d8edf087e09c27ccc47700e229144f280a1134649745f985c50b8219bc42c88a918662f0435282cb1f31497623b8071148a19c44f280ad015602844d180cf02860e7c516821b01ae1d044dd8729115230cc46e86a51201494623b8071148a279405089a30b8a17043378859115230cc5e086a50dda33647cc4d3994b219c43458cf91142206c52a8d390f5228b41cc917584363e5a865ca591b4a28f484b8071023618c284bc071148a19c43458cf913ca02844d184b318ae3d9c30e87710f5e2954514822f145a206440d839b06320e5c93b8271081e425a6d2c071148a2964338868b0e62171c34f85d51b4a295440c881b219645d408d862aa2eb28e40388a450bee1a7c3388cf90142268c2cf8d871f72173424687670ee21ebc1178a2d07320c6493b827516fe23ac02550cb94aa01c45228a590bee171c1a989e50142131c2bf862f0df6046c0eb8901121a403c24687670ee2094c3e64da594b2175403885c7114234e43d386289a7333245284cf98ee61e44961468b8ce21a2c3b990cb14b21e443bb92d114592d163b9873100d62d1452c8da5149a1dec51683a119f234e41154da5968a29646888d5b145a1e4c51c4b458ee61e443bb878f145a29345a28a388d1701c45228cff0d1622926ccc071148a03a40868da514511a2e0388a450ce2229c2028a35219629641fe8a3d0d16023c04680910d261a6477f86550ca205c48ba80e9021a366451451998e4a1d7a8bac5e906ea1234231822f0ec625e42198a4ca2bf0e3492e50cb80e229144308fb3a166297278cc7dd14aa1e946d64dbb8bda3eca665c7e1198d230e392877b176919c63988671023e230c518808f1142023421b8071148a02446e48eff190e294434986510caa146482d87d311323bcc6654c8f8816401a63fc40b186f08e48034671946201c452288a1016202bc047808d0122297433890cb0fba29544288853119a21dc6dd87a50f7a37246488c871dfe28f434986511b561782338ca5d1462230c5168381081601c452289e50142268c3ed8883110a398c6438c33031a19c437683e91e321122461c0b1015e30dc52a8c7f14b21efc42a88511186323a865cb6314b934e605780ab052e080c14a4cf3815e02ac035886f052e0a54101822a98ff28c40388a45192201c45228a31186e295469c838510d2102c45089e50142268c3458c7f149a1c943bb881d103e294466487c11472432c52e8cf31cc6321c47e917507d20fac66350cb811a023c0488071148a28c46e48eff0fe61f443e9851920b6329c32a505b811a01a4766801b056205ca766c08f00d625e40b882b29b931a646434dab88c612fa664c071016202bc42a88510fe6233263fc8a100e202c405787a910aa214444688cc986f0994518840b00e229144f280a1134630dc52c83850f1231a4664861103be31fc224831112022d3c4978d39102620ac195835d233603ac12286dd1a7b07c439f4d39990628c2664c40b14b201c452286031a7228f434f859f0baa17344558629091a204c6648a4c9a7309942e38d391472229c4098e4f149931fe20586a503ae31fa69cc071148a180c63487890afe11dc26b84cf009223a447589531a722fd42534d3988ee01c452286030142268c3938457137633042de82cb1ebd30de61b8d3914520e9430f8cc29a7328c42058071148a279405089a30c0a077c1c18c870d461a942228449058a0c445a78f5f0dfa0f947664d3590c2) (q (ReplayFast.packedGroup 6 0x37e2671c0cf011e02bc055806914620cac1a6820b052e0a343d7826300360392613c06d145202b40558e3d029a03a42f5861d147a3484349826d1b292e4e1ff8cfc96c329640388a450c1a0d5452a857f0e62047c03689e50142268c23b838f09ae1a2c3ed87e1113e0f3c87a8bc10436085402488e911d63d245a2cf5f0b791a2e23b806d13ca268c6608f6b17e61ca4393804901ae3932058c0b114a919c63ee8d7514a918ae32783c6861f111422582eb063501b60368a5504da29846b2830e86ab09b46b28a60861f01b452a830f149a1c941368a6114ba0d5445e8d7501621dcc3de92ad0e7902c605880af10a90d560388a450cda1814036830f023602844d1809114b229440ea87db0fd21f9c3e88d610d2616dc5bf896920ae131c23b8dab0c62344c2f08a3c83ab01c491e8a4480db01c45228b931a5a0e6c0388a45061e2934308872513ca02844d180dd002601b451c8cc108ee36f43ef87e119d101b60388a45061e2934308806d098e075444e8b6083ab131c0388a45061e18444348731104e02c405587db14a21f441fc84f90f8e09945b0406d80e229141878a4d0c2209b45308731023e1dd4392809100da12343b0875d05ee2054528862b0ce2131c25581d50fb61f4c69e87d083ab0c3c5268071148a184406e801313ca02844d1889d177e08747e28fc911d607541aa4671949a1c940488a391b56365c660462b947a167c2468071148a023c0468091147a13142e68463253115ce72b85bc861f1a2c51c8573061e29646ad8a3d0c5628b46888e37146118ae1368a61061e29643388a55168a0e4410d878d1aae216c39f430f81ba01c452286050d1628e42b9811b0e6221a41ca862b0ee61ebc3d38a2d14aa086c85c929706a2355c1388471058a216c42e832d06620c3c2df866f255118ae03880b1015601b43b38c57095a18ac24484fe97973efc3e9468b80e229143458a550afe077c30786fb0d2609b45308573116a0ff45e5900714612f2e0388a450d1629542bf81df0c1e1bec349826d14c233cc45a468b84da29843388a59179622e452e868b145a1ea46d68c268d171a2c5e5826d14c219c452c839b00e229140ef88b914ba183c2b9804724ee04bc0388a450c1e279405089a301b619b48168882979709b4530867114b21a2c0388a450c1e15cc05880af10aa214c3d487db145a0e7402382730432330423b8f7519c51a2e1368a610f1e1e2c52c8a550ce322f45e54573845e15cc3b987688ae71a2c518837d00e229143388a390c1e08bc3b88769091a34ec3d48a2d046208d402384d509a615cc2358d6d1a9a04b26b6c9e50142268c07780eb16a1353603881df148934f628d86d120b6195269dc671147201c4522860f14aa15fc1178fd30ee133ee3948d3c99f34a244124b459e3234d2345c67114721a2c52c8d11145a011c3c98071148a183c11787710ed212343d28f0514a91a2e1368a61073619c451c8071148a183c11781df0d160dd40748d4c8d1701c46798a448ce308bc3388a3100e229141368a610d1629643088771168a03a41ba8cf387fa10947db8a34968b12cc51e859f19e519c6338822f01e62d12338c37d045e01c4522867110ba1a2c52c86110ee233ce24684b30ba628f2338c22f0ce12d165d68a3c8ce30d741fe867114b21a2e3d587688ce309b45308071148a184445a87710d2612342598e0d147918be46b866f198d133640f88a705ea4662136c731016202bc338868b04da13346888a4d102629543df8cf310a91336516862f147a09b43458731016202ac03684cd149a204c52a8b451472186c3de9143253613f25a2c26d0d161334526881314aa02c40578df30fb6214c4358850899b19c41a9826d0c5e35b451e8b45099a01c452290671472011c23b8f7309a615fc2468a5519931e943b34cc584161f6c39f497983be31e2317c071148a18bc514826d22c219b469a4673822e48ea317c67104da13340388a450c5e29343398a5512f22e4e7008a5c92f32184136467380e229143d28767091a1a7c834462f84da01c4522869f0b8e1a2c05880ab01221d444098a5513e228e431387bd0bab450c89984fc899b01c452285ed06a601c452286051ad909b60388a4514b2180c0388a4514b225e452688a10d1629444098a551992207c40e867106a62794050826d147a1a7c2ea84cd0ce61bec5c9811b0c5e131c2c18967198a23f25c9c071148a09b451e869f14b225e4526867106a61a2c40e881f102629544508a511992133433986fb172633162078c2c97272794050890111ce24344b58cc5201d19ce3bb8071148a279405089a303ba077c0eb890111fa2434663900f0eb6125c51c87c1145a0e6493b44cd80e229142cf8ef084db01c45228a5912f229343bb8725172628a40ef8cfb0e7a09b42978f5284db01c45228a5912f229343bb8b9314520e6c0ef8cfb177e3364345881f103a204c4f280a11346133435288a3011623f42248445128a331c18d818904d913360388a4514b225e45268777172628a41cd81df19f62efc66c86730d16207440980a113461bec2668b7f12d2160c2638630899b25e4526872500e2291452c877719f61cf45c98a2907361a2c40f881d102627940508cf916de077c37d9081099933e60388cf9148933ee0388a4514b225e45268b931452077c1cd868b1026) (ReplayFast.packedGroup 6 0x10bc04e83050fa61f6c44e8a950f7e37946fa8e43196a29ea6dbc3fd10c210b421584251a9a2b0c1e8832d115e15a41d98b2505321f626bac861163a359c5838b2b1b6e2ab472388b110c236f457483fd084a2b0c4578fb70d2629ec6d68d749c8f218458e8d67160e2cac6db8aad10c62c4c54a88b1084a3b6c5614dcf885622c26decc5919ea22c26dbc86310c22c4c1958db715d2373c6de8a9506f635426e7cc5910c2391c6e78d4d1c1b10a47064e479bd238361e88ac29b7b21844318b131b6e2ba462c8e0d1bd236f2706c86110c62c4c6e78d4d085236f66de8ac29b9f2184459910b0db635326dec3ff1f6e29ec30f8e4315ae180423b857f1b7a12342f280e9247136f63ba84ce9b6f22bc2f6859f0d26173424f849d0d2636b456b85ed0b3e1dd43928a5b13ba347c6908a7b175e390c3af8a9506f6086c86d889c9b5b17b46984dab95ae459c53d8e431b4b227454a4d978db2365625785e09acf218458e88bf1ab6359c4574d759c862b5a6b6cedb1529359e4308d3b15d2167c4318b130e4a1b2c0e68d4d0856109c6b2cddf10bd356e45f88b09a9b01a400b8019002a277a69ec4fb09fa14f42444d3b917e344269acfb714f534b63ed87d11d41344636388ae99fb22fc4574cf580d210b421581d5002e006400a8e191d9621d41b84cf3809e0a52674c1130bc504c6034813099c701a436d8ed5002e00548bd804300820dd266bc8591dd532e63ee889c800b09940024c4f91423c024f1c38313c51a361be8dce8d131a2403b868c989b169c77c4c2790b643fa5fcc78b19ad2f763058bdc800b2284002409f8052027a5dac78517692f2e01e9140868b22841a24ba780763cca283c50725212986196910c94bb273479e4a59871a486a52ac38b1e4d29463c690b8949b18047a349f58ef627d2524c79b1d9129163bd9036935702a44d54a3d807a441a51cc2c120f928d61818fbe9463159c6d549b7840a26da516c0cb221128a60348017002a00644c949e58fba469a4edc38b143926864d086708d17032c903467180d2005400c8017144917765568861155509b65498253163507560348c4e8263005c7574091809609da038cb331b762ba2034c071148a01a40488a48823f0f9c068c3791acd02c649b8b4e815f221c37b82cd245e460a055c0d106990286212836c812321947d9408f803a05ca046c3d7141901b63518c6e80d7133c3758cbe80d301a452e806b03a901a6430806880d701a403586711a6901ae034826d14c222dc45e92ab14b901a61368a61016232e40368a29014202ac518888d14a201ac0868069147901ae047806b06de0dc42128bca80d302c41368a61197229640368a2914a201c45228603112202ac5188731023e023c0468069012203a408292551a463bfc34986550ca205cc28c905b223902b62fb9254815709b453080b119721a2c1ff8a3507fa22e452a80af145a0c6452c838506a60284098806d145202b4055808d0656086c13889af069a08bc11c83cf019e29340a1814d0ee236dc2ee81188d1702bc5168a59070a02840368a29015a02ac195821b13b502be057822f14b20e14050806d145202b4055832b06be03a40a180cf184d02be3458a350142296439880af01560a34105832b13ca0ff44fe8e47135d279605580af01420a341058a59070a01b451480ad13b70d740748ba702851a2e52c8385014202bc05583ff06660d6c117828d0416333a050c06d145201c452280ad01560ddc0508a3513ca28c419983ff06ba03a45fc8a2d07a247bc1a581dd019e05144ed868b14712fe613283a893cb01b4514839f1db628b2050c37714b204c41368a61016232e445c8a5500da28a40508a31073e1094516821b063209c4117837501d204348d48a3c81430d4c1bb8a5902621cc419583a904ca3dfc5fc868b14724a743d78a4d0142338a4d1cc4d09ed0286392832b04da29840588cb914b204c47bf88b914aa01b451489e5015a02ac05089a30fbe1f8461388f5198e033c06b814501d20d7c893823f102a2374661c49b0eb91a2e52c8071148a180c058826d14c232e445c8a55026201b405089a308ee15fc26b868b211a01225fcc32b04da29840588cb914b204c41bb8f7f00e2291430183530752099445c8a5500da02844d18c2719861f7c3f08b7f11d601244ed8bf91471276e1368a61197229640388a4519ea276a65cca5d07ce01c49168a4486ab0ac43e9413194b209b45308071148a1dcc3c48cb914aa29746d6923c8163296409887730f1202c2098c13106a92d86129810d06e10d560388a4514ba19c491e413194b22d8451c8131145a0d5452a826d14c20e3c10d806d145233a418c8edb146209c451a822f084a0dd445980e9021a1a4c6918a3c826301b45148131073e28c4674c38f06aa29541958731023e279405089a31efe33a444f83cf135e0d2c10e821519861f7c39b8cc71e92217a674c32b1efe1f6c671cc27198701c4522860313ca02844d180d7198615cc23c8471013e26bc39f83e322d5330e06b8071148a279405089a30cd616ec3a1873d043a08543938b74984f3dfc0388a450c06279405089a300264a0c1a68f9f0cd6465c6634131871e1cc408f8c270262338a4ebc24b06d904c61368a61019e01b45148071148a330c301861d026228f41b88d0d045e094c32e8a4d13ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ab44524be987fe2fa298fc2ad002d4c763b887690f4212f298dc40507654c6612c824b0f954c5e423871ca62b1e844d0531387e60fc403d5311892e1aa4564498f914e30cc4c752b7859a4ada921c2c924854c3e1c083350462466a986c3c325a12e265c48a8b0f0a2c2a5c4c7770f222a32034c0691711493e034924e801f01a40074ecf80d23b3a765c0691d953b060348ec09d7701a475d4eab80d23aaa74fc0691d3d38be0348e2e802f01a400b401580d2005200cc06900313b560348ed4900701a4401468580d21a1268ac0691a29343e0348d0e988301a46204b9180d22e42028c06900a1014e034805280f701a403d4b8b80d22e2a5b6c06916d92e360348b8ca6174c24589886116214c264328863165d4c1e2d185a516a54c1603483c5078e0aa40b4807aa6071ddc10e8bbf059a0d22980c7a725ff12c43b552fd95f2496459952fb80d204c400a8019002e4be6022876aa5ef1c943bb873c9a930e7c6a452f58bf63632979c2dd04554bc61cf8f28a5df0e3487e501580d2006480a4ddb80d21b5436b8ddaa5db33745bf832f14a94bae2058b2c97d30e145f452e98e3a1c8429f8598a5cf0ffc5f452e580d22db43e952e38bc217a430e8114a5c301a403d8b910a1a194280bc0690032405a96fc65917de194496ec1951e614b6e06381149cf3073473c52d98bea32fa96bc40b1155426618b9098a5ab01a400b8015003225fa969c3ff070a363a968c30505654b2e11c87870ec14b0e2b384630a354afe33f8654a573007c28a82b4a55b01a4288807b0cfe058c32a52ab8f5a1da25e9c7af17a54aa60888374a54b1c7438f86150b3138ae714865d0b42204c7154f3183863cc290cc4bb0b1a4862951c72519814a763ce87689af3181c3c78d78a5371e843b45299918e2132948c169079549d615487d2a4db0c04428525f8d8a3652679c7c119e549760e69251838a195291cc9051245486e1f483170885481e1f58b351115480e2bd8475099d46a666388fd065646ba5f4c3d7066632dc8d390a918720ed41d985330302331c8d281f917d1465e322863d0366480a8c7c7c110ad460e14c82e2a2d7167c87f515f821e024a8a0c1c9019944ce3368d72a24f1f6c2b7884c8bab1754886c06905120142884c41718a9441e1d28e7ca1ff0ccc42f50db909a432e2b0903286c710541998362a18b21c44358718a173072c0e6836ea12f0b3c192508d8f4a40da83ec8750529416e30d8a30a0af0934149504784b61da281bc1cd0ed21d9c816c56b03a93fe616e83c49fa701a428c851102d205c403d8b8901293f462f78cbe8ab322a4452863d05f215644c74fc584ae08227dfc51909793ece8a184fd08be32127cfc4971f331de46304f758f7a188427a4f738a7214727a9c5ed0d2a1bd2793cabf15722a0465c8aba9e032ae410d8a809d5f0de41c58a7e9acf07242174d2d8cb219440ca817299eb218c43085e10bc622bc4358f271b623abc69685671462118c27f88b50392075467a8eeb060a0c046b38107009e3864104822d00f20b7c780851c9acf01a42f084630ace178c457886f10d6218c4308d6700a228b400d828f0caa08ac29c8f4780ea1a4279ecc1d1e672afc3ee8ab89e63032c0b94f2791fe3c666ba8cb69e0b0e0c1ff90309e0322d43e981c9060a3baa6cfc78b08ee18046cf4ef98ef21dd45694eeb80d200547654edf860a1f626e5c7251b953b3657f915f14e535d6336866315d9359e0348ecb1c32045467a90509a5b01a42f1886b11fe218c4308db11d5e196432881c30196065432d8e8f0d2205cc2a38d2d1ace13fc25784ab1dbe3b2a6b3c8ff10c6359c3e88b0c9acf35c458c8d259be62b4a47fc86310c22c4c58e8d67160e35d445e886d16561dd469288ff15ae180423b857f1b7a3f445744b778b4608545bb48ff90c2359c6ba88bd163a3494583886b10da23fc57c8eaf10c636c427a84ff1dd6159c23184c50bc63c0432a81c30196353401f8ef900ee01e40b983fb1d993be60e18d4d0196147445a8ef9084e204403a81729e0321b42f18861117a218c29c86910a3a01d44088ef9916a1f4c0e483051a993bae32c8651032a1a442a387d116493b7e01f8ecd884e3b2615583c49d5f3a2432c8651032a14fc3484e898ac214d42cd4dbd8bda1dd424b84771b3d36c61fc86590ca206542a1869091ff218432e88ff0bc22ba434a89f115ae17b46fd84671e6213d247fc5a1091a36c45568dbd15d217b447f4dbd8b42197479b8e889b6312341958379116a0ff46de86951b6136f619583fd06f236f46d8cdb115d136f62d085ed0b9934964318861162621bc583872510d222b469286d90da21b6c6a68af90b4236f41b78b7d0bb936f62d0865d01d236f4744cf4314f536f679485dd24722b0c6db8b249a4b1a4c4308b0715d217b46928dbc9caf093c1b64e4d81ba0e3492f4e4783d607b40cb804f029136f64318861162621a41b78de50bb936de03482af1a2936ae0ce83fa9aeb21846b38b1d1aea22c443088691b6e17746de8daa9bcb167c83b4dbd9c1a0ff41e88ac3084e353445786930db215a4574868d14f627c45928ad7140a1ef472183251d1136ae4308b2510d2218c4308b131b6e17745dc81cd1b5635346f48dbc9b571a4c4308863162631642b48ae90fa21f6c4f88daa9b7b2ee40e6832b06f2) (ReplayFast.packedGroup 6 0x46dc994545b962e204c59054598bd2178430f8a2ca8af17c499f5455989e2b0aa29cabb10262afaa28cac1189e2cc2a27cac3189e2ccaa26cc4f1565512e56c85ef15d526a680489a891f70cb447d4367828a0d9c0a65449a88a511e6278abca88b3bcc5625443865a412aa20cac514fa2cc41968faaa87f0274217543d9312118404b543b86fe2abaa1cc49718c150de1bf8aa6a86b1b3ca19c019002a3862a18c4b5008950be26d942e8e071c0c3828852a85f117c25e542d8196045aa15c3e71e2d50a65688a8f161a004453a54259c3239da9f3d3e7113d483e3d6920ea8130054010474b8c022b72047c74b011e50241fc9428a8130fe4a048b692845023e04783f907fa109ca125427871e0de4555408f87f2023ca139429a7861942a13c3f928122da471f8656a84b2e143284e3f8032005471f8488a84700640c8c0151335023e1fc86570322194404793c29bfb064c798408f813222b444f8dfd0326023c244419187f21944a119424819303240c8542587f219449e183070d82119c3b9942527962c94750873d247a2bf2a12cd7b0ee1508e18093ef10a60ff44568b84a8433a84442541fa2222ca2a0ec60715a1506e243848b003a38fa9f7c4eb0a7a122a6bdc4db08be121a2ecc5d909792e1634993b08e9735ec9f78b850e96506400b816f039a194c1aa8988a8330c1ca0bc2ab041150562138429002d2e169f78d7b003e119c1fc848709b619440e680171d8a2e12a09cea116492e160e68017055607545c253e7877e195a5c2d28b170a4f9a9f7c74727dd504645488a7278e204c9e9540f9582473c533540d860a1f4aa05ca9716620e4c54b8b1f17362aba9f7c01f09120fe403b93eea7cf1dcc9f353efa7de50260e681c50ca54fbe00d93eea80f10b42158016a80b500c7798ac515722aec8888abe832306440b954039de62b0aa00cb4115aa2b9c2fa8b04a7ff0cb463d4d7b8e8e35ea9fec5f115c54fee0a4814b032e03929fccabf16063edc53b53f78b3e2b929facef315794fce2cf8ab2a7e313b426d85e09af735ec04d83f90036007c244807727df05cc32b53eda7964f7a9f5c2e327d3082c9f3d3cb0e822c329f2c7bd0f62121a6bdc7471af6007c233877307f2121c3d387c125164f829f1c74116254f869e58b0d27bf351454753dd952e351458a53db864a233442953d99642439c59353d796262c746e18a94a7ab2ccc574869f160d4f069e08adea7a72bfc34f8ae0a7a32a5c58a8cb9163d4f1e5968ae50d3e2c0a6bdcd7b10c64f1a9e7c49715a14f3658c849715a54f1e6bd83f9278d4f2e5ab8b0ca78f4a2c9e353c9961217b457553c790c24ece9d98b249af71d1c6bd53c595ce1a7c58253c38d260ff49d84b3b96762c429d8c8a9164d35ee9d8846707f235ea9e0c69f15f935ee94586510cae1b3c35f83bf1af6234444f4d7b964a1dcc6bd53bf8cda2bf26bdcea1166e4efc580866d0b7a21642cf8d7b15bd4efe91e8b02a77b29d460f8ae2a7774eec2f685f314dd4eee56e860514d54ec63a393b0a7730cac1ad53b7871e4ed61958b9aa7673a845b153b18daa4ebe1fc8650a75b1d1c24453ab87e601ea9d4c53d09054e9e0b4819d07954e965a9835aa4a7494c4c653a380f64e862888e2ea73f0c1c21b539d8386032c08c539b963a198c578427384360e2c13953998eee46629cbc6030be22c2435e8aeaa72b06dc09653938d921b149a9c01726a52dde5e08f950b8a2ddc2de539190a6213417e82cf0f6a0c929c7cd130b7a168456d4be18b2a2f829c6c5a70d2a17dc2e6538b821e17a24a3c5e10bc612ec0858eea883f251c20f53898fba387a9c3c303270b22343e94f0b8f461da20a8c1511e153cae1cc8f2aa7070fe427c53818db61b64098537f820a0eb29bec067130e1fba9bdc86515bd4de621686cd11694d0e0e383cd1cf20b4c15a4ed59daa1b649a188ad19c64dde12d92a986ea4aa42ef8ec4a6873b5436c86db116210ac3384ed59daa006c9a788b5085610b49a24ed5916a10ac2169343268a19c404b8ed506d70dac3b8537582de28a29b9d09b14e54dc64a2830ea6df10ac2168018a6db093c1b95363873e4d8a9b5c6cb23854da62159367849e0dd276ac019096a3b529b2c25317a54d8e216810906e54d8628c87d0a6bf12e4022535d8032266a954c37525524d5c020535b8c16181c5345359897610842118670a6af12e43b853558602214a9a9c0150032269a9a8d243062609da7eac1d91fa94d3e08885e8a69b3bac1b8534b90aa213416d8324a693249c47a5347885a22d29a2c4b909760054022534384b23a2c00b5341833207a299fc019002a005c4f6533d889a140a99dccb7076a3e9632d8fa4a6730a5414982d7064d04ae1ce80470255369e1ce8da6a66f1da412d89a0a66b158c25e533384b610ac1b6533180aa18a40a44ed59daa17a2956c6c325594cbe1908850a47307c417782bd2471433e8df90ce9ac717dc34f866d110e358c616532d8cc61912424c849107e0b8a995c6550ca205a4288807aa6530f9c8d28443069249141339239848a48e410f4fd788161d5c453473387ce1ccc2228b63196e0b1c8b981871fad4c9e1d183a100a139d61f88e74987f22ec61f532587360e14532511f8e46447c38c4f538cba3d4a991cae510262b82815c3dd065a40ac60e53219032)) (q (ReplayFast.packedGroup 6 0x61c225437382623bac1b955399f6a1702a9bcc4f157d54d60658040aa673bcc55b4fb19f622b12a98cac30cda2adaa97c405157554b69e28b30aa5718bc59354f3a9e62292a94ccff1601549e9c887d2aa1b2c7c56c950d15d5549698f8208aa474b5475b93528827377c5628b2d16662abca6c8413016e0d2a6fec6bd0caa37f42f35521a9a21b4c32a551f8d86534432a551d8a2e1afc32849898caa195c36a8988aa370ecc0d8815aaa330eac1465517a39e29d2a8ac72b2009544e54489d31605544641d82c7106951dea3b8ae70be629e2a87c9d31519406e1dc901b0769543624b87629feb00540b394e4882742a4442888707720ecc299841311ca3fd2a85c3dd07fe0ecaa84c3a9028549365928ae3249a2c02a83c07502ce025415955059dce290aa81c9f9155554065818ab7148627149738aa0a9ff19b456e54fd87fe2aa2a7dc5c1031616f2a7cc3191515518e1998aaaa7eb19c47628a2486533214194809b1fba262428893aca77b03e45e553af914a519a1b3cae727ea2aaa194d4630651031e0638040865332141b3808f275e1a4c19486c10d7e1af44c48657277a53de3e394bb29694ef634984891c7e01dc79894bd29690ca664293af0d260d9c19487c509da13bc24483f900ee195ca5793bd27b150bea2d88a4a77b3cc423386d127794fd68b38a78a77b2cdc0f58bdf828a4ef2194c329090e1ebc9fa4329990a4ebc3498367011e1b5436889890cae52bca1784670ee612242438e3f00ee01e428f84ed09de1ebc798832903d63b140a282b70612096c7518abd166e2b8c5ef8b011dce53dc60f8a70a9ef284c5478a7501ba00c2a7ac66d15fd5396a72807aa9e753cc4098aa91d622afaa79cabb1d622a92929c0151a9a28a400b925326a553c61bf834aa9df00546a68a29002e263401087dd25ed53b65748c1f14f553ae4098cfea9d3088410454e7983a2afaa72c2a30fa505b60b68092a9c722d474186d70ee21f4c1818670a97752eca16c24f06da0dd41cf942ca9c309443b8546f879e504ca3754df9546444455454dd8f82121aa6dc40b153153665628b3329af0f741dc54d5a63e1f4aa69c2a70fad0d9ea318366a9933f74288809929a219540e586c3019a53249ed54d182c605b4a64807aa6ff0dd41b6937f008152be32894af0cad533e84987d0a99b005480b92d5202a2634a65c3dd1edd53267c38092a98f2ba458e8cbf15ad53161ff8aac8c5f2b8c580862f1859530e1b7836d0082095477554af838e03221b3c367295e2c9c34994c18c5e4ec2a5fca6b0bf629a2a5ec25b06e952ee00a8ecb02620dd2a5ad4b5164d52e631788a8a96f2c143028a78a96352c445454b5a9624ec2a59cac3082a2ab2a58caa7082a2af2a57cc85275d52b62028ab8a94f1014561462f880a2af21b3c08f172a121c27684eb294e18bc3e08366a9531b5436b9480a94f1b0446093e3990a1c621b3c367293647665618b2f152a2ab41c383ff1f7518be0478b95011e0d9c3b984870f8213b426d949d2796119c642848907f24764328865700ee147c36081731e6202cc1ba822f29362c4c4ee8a1f14b62c1c58e8b2f152a2ba49f18df928e20864107849d0c5d526e6fb922d16010d9e3d38486811f1d1ca4d8b4b06ce023c2a1865b09161ef4430946ca8f71afc2b643678e8e0d9aa34c30506020b8a247c421091d0d9ea4d8b4b011e150c24584ed2936117ca34865b08ce51ec1b394a9294e4fac5c883f1086e0c142f0864b0795529e21094a727d552a6a4e93eb95c651c45914367811e0d9c9f4c65b28d94f0e21386d500310d9ea4d846128d2023c9e18b9106ce19ce15487d686cf4f0ca34808f17221a0c33e854309161f043d384ef09da4fbca4d845f08c2119ca3d83f1295a1dcc9f494a9086e007c00e842303d603941b383ad0ce54fa6182830127d54f0e047854309161e9ca34949b08c2117c9f784670ee64f0c6d886590cfe05bc1e183bf00f62de49f4884926aa15b400c53c3a8d2526c230845f27de52b45a593c2a95b109c21480190daa15b2242c7b50f821212a55c69f160151ee0e6947aa76b2c5c54793b5154d502e557832b281552a6a538437039207342f354a78846178436794a5802e50d2a51c6d1115d52865748aad293f1a3453d549d8da21782a4dc08f29331d1c642549787861962a34c74728d1525660e8ac0a9270e1c5cd5475803a1464a3a4ffd952e3ff453e54918cfe01eaa47c59f15d1523619691cea9172acc0798a66a8ef182c2f88a6aa8d351a40479477291319243e854878392071406680929f772b0c5568b1d1f762a52a42c69f15c5520e5618aad163a27e454a54818032005c0c8547f8ee24f2aa3ecb070bee2ba2a3dc09b038a262432c546f910a2c92a34c08f08ce0fe4642801d28d251bc32c93c30cfa196c3688861166e344c571546f811e32149f783f907fa51bc5c29476a8f337dc4435477811e32141fc801d28eb51a432c547395d22cbca38c59f0be216f2a37c01d28d2196c32c81cd115a1b5400c830110a651b6a09946b91062c92a34c195038a05ca9e8d3d11659023e3a3808ea8c30054a304e859d0a0052047d463011d519e5629465865a0d2aa0fcb1116622cbca0f8b1aa8c70fe43e8408f8e8e023aa30cc0d134d50f65d1943d0ca1517e00a856921a9517686a899aa653) (ReplayFast.packedGroup 6 0x506c27684ef08fa136c36a86d10d8238fc5c2877104b60d9c1e88abc970b2cdc3e394bb273a2f7a26dc4671fba195ca0d847d09b618ac3d794488c571a4c9ec44db8d261afc35e8b2729ee1ebca23447d8ee61e9c26d431d87fe2ae2140cb2504f3504c6fb888481630a2c230865702d218ac00e80e50e8e1f447ee869308be007c047846701621b5436886c100322e5413c94e10ee245343e6822906060bfc12d84ed09de11f41b3958300f509e65ca87c50f8e11f403d83f1063a09e2058c28b08c2195c3a387d11fba117c00f808f08ce2e1403c847d01621f148ff83cf27de05a48a687cd0f8a007407282810d9e4d9a140c7cd0f8a1a4c37286292a2e094c1408366a7df0a2c22f8461170a1d1c23e80b10f8a1f347ee86bf26cf538400c5093856a0c0c3b840b185162e1403c84610c561d1c9f787d11fba117c00f808f01621ea48ff90930ee20bfc4488852a127224484951ffa3fe1dc25c2c28b08c2195c0b4862b0e8e3f74047807b09160fc444f83c50542006435f8b8511a13aa60748d22970b1e9c058c82705161184315874710fe1f447ee808f08ce1dccac3851f08fa1f240588019280a1b945c28ea926cd5016349940481631a4c2a586cf0d7e2cdc59180b115b22c7c0358b089d534bc40748ea92b132c047268a74970b2c9c553840b1709561e14584610e8e1f44233877309b6122aac2c3e71aa1560e1e782e2ab03558c593557388162aaaab8cc8715455546410829b215553be1278308a9bb181c56554058d7a4f9659193ad95a22c5c571941d1a6109e6150827905c5424e00c8325065118ae3a3886689d70a841e243298aca214a145c28b280a1942145c28b011e0ca4243c86b1161121645e8de886530a2c19495510d2612149ec432989d60ca4a02943c890b4f94145c28b090e0ca404793ad0e8e1214a6e8467287a14dc98994c927c245c4a7744eb8fa2023c194862b27591216194828b29ba13ac2428537287913aea6e808f06520a2c9d694c90e8e121c3e484eb21255326945864f2acd424e233943d0a6e4c4ca64917121255326a1e864f079a0aa4157807b033a424ca64945ea9bb0a2c194808f0fa214dc98253e1a87a193cab38693079a0aa4157807b033a53749f0945ea9bb264c0108c8d134d52a631587d0a87b195c1e087d6a7c3072c06651718dae05c45c7945ea12745c44c6428b85161d1ca6e909281634f2c4549071161a1d0439e82cb114a0be450987ed081e02c2849c747090e2e1e3b9898988ce4f8226dc7c127c10a2e243874713120ca4a1e808f21262e1c7ee94a90516227c1e28e3b13fa505c35f88d085170ca404784870e8e50f44c49093170e195c0b4801b0f8a3f7407283c1079e1a4c26d84ef09da1f1c233828b03d655c41b386cf0bca005c51682491cfa0a1ca0b557184960db414382088517006c07286930d7e1af400b94bb04924e74184828b27f607a41b354a988ce2c94a1083cf078a0aac00b86cf2ae1424eab982a50f8e53a412594e2931350f43a38329011e26240b7958129521f048498b69002e0aac1248321061152a6ac08329287a1d1c0479583172a26240b494a905560f141e783fb063e0c2412a9578ab07023c45a5581865226240b4816f287a006c3a38487011e119c3e387c509da13bc26d949d116a1a4c36a86c1002e0aac1e283cf03d60394a5d8367a73a05141b38bdd14e955ce32886550a6e05a403d5319aae64c64a71cb27299f516ca2ed565114d50f6194943d170e5172243c329011e121c741919d0e8e533ca7182b1002e55f60b783cca99f1e9ca6754e3890e538c3a38329275a1a4cabe8021134e55fe4d288a4a75b194429b93acaafb0fe486a54e39d06023ca7184db1c4a12f2abdc69326a6321c8bd557996462c345478aa7043626baabbc3c5079e5082a8bc56b0ee1121e3a38329011e122424383f91af601dc03c84ed09de1ebc86a8fdd0ca20394116899b2aea1afc3b88d091c760f3c0f583a9029a2a9c1959517164555d6a0b8257002d55ce1528208aae31afcaad427984f20c22ab7c21b152955b61958aa6aad74bac554556988162a924e9cb23071e2c844e98a8eaacf0ac41e6556588162a9aab1cc87154d55865808cff15c5557e00b8255282d53be4e18095012e024ca77555d82de1b0c329555b966e4932a0bd417002d556656785fb15c1555e553840b088950163a383f886530ca443094048dc302743705555812a025c049925291872c745898b2b152a2ab440988c2aa9f444455c554984b60db265cccb9152d50163a395490652121c3de87c30f5650141948747090e1eac3e187bd09da122403b83f927de3214aa4808f0fa25554aa7836f1e62195aaaad4472aa72b1458f8a9713f22abaaa7c8790746447aaa4d54f2a9155463cf87ab090d553e4308328aa9b2c2c76d8a8caa972a2c4fc8aa2aa93023c19484670e8e121c6bd84ed0f86527473795491e3b3c7455b8dfb15653c7678e8cb71bf62ba2aa4ce6f2a623c743368d6d9ada2c4a78ecb0715fa276c544474b9e3a1d2c56354ffa9fe2ba2aa3cb2b0cda2c0aa7ad4f5163939be45f8e6e86531d1c19455459026366a6d0cb1d15d22cac5838da115ad550ea3c8b24aa83011c0f0406b8c062bac7da9471092e01aaa9fc6bd0ca152fe0da8b4ea13f52fc84f85ff158d54f62028ab0aa77))) (q (q (ReplayFast.packedGroup 6 0x269c4cd8e8313a650340e6935293db50340e694c09327045c96c89931d061f44324851913a650340e68a2928be005c01088131825274e3e885190c9214449f094a893274b644c98116933705c4a308ba30cb249d4a0685110a2e01eca58801493270d544c98b1d1656204c45383fd28c24d844ef499386aa264c6d18ba293273a0c3e88519008a024c04a8041132600843e985e910260aa44f6932b19fe511c88d4117822e2c9a13fc4ab08c9045e96c945b27b6362c08b42258caa19440b4850d00f5045e5918749022e274c96c945b0ee6502c0b4816f00f609fc11283c504120f3c1178249002e1424328865b0a7e15b424688870ec62c72112c16900f605bc15580170a12089213fc16900f6518413f83c5079e2c944cd850d17f909fe0b4807b056a025428682259b82194208bc9d30f764b640478225263244ac0b8816f29ba0f3c1e082d9022e09fc0218b2528b6517412783730a262ff69048650822f516c184945d25660db47658041073e144c5fe8116a9bb44ac0b781710ee60f141508b2529ba4acc76580410a26368c32854dd82de05c4a2d88a528b6229c0dc8b2121ae284c4e88b17283a266c553844d00324b3c718854b0a26240432888dd0cb63e52a30c171174644ac1e38659288e068429c869093a74b644e993db8d2650ba4e9d2d927b6274ca0dc16f281744aca0d53dba8b6362a4e9c74925b21cc43e5945b011e362c4e9941b02d201ec9ed940b2abe538aa05d45b0b0e14242a4856d288e12bcab053dba8b6362ca0d940b27b5506e00783c6a8170b94263945b02e205a404a807b089a147c286865108ca511c255955b08f62534a1788a7149e284c580901f15c54f6e9ed82b518d5274ea2d8d8b0f96023ca0582a1078a232c1e78b250f96274c65b922d03a2196c58084f18e3e13c438e540ba8b6362c895817127b60a9400b83c5079e232c59289d3196e48b40e8865b0ca2158438f8b00a7b74d745adcb5b012d4b663da87b3015e3a0c8ce93db26a62c7c56c940b0d261b0c3698b0915d63ed496c540b9d0646749a9816f281619541e3912b03424e8aa05c3fd0846502a9edd41b015e1ecc3da8693233a1f4c15482b104be518436186d31cf250049ed948f298d4f6e1e7919d1d06221c32d943d0a22165c9ed54619d0646743e982b100323baca3083fd06ea55eaa0dc0af28365372a58c1c9296153765978e83233a53040b794c59b461952a60c015202952c60cf80cca933167c97a541b815e467474187b3283652645a094af02de195493a9446a95f005c00c8015267e17ec4cb5499a93205bc32a86590cb614646d18b1d15ae2ba424b8d0d0b3e34dc06794c701d203349ea89df1f0e4ab2a4cca29002e006400a933f132e167c65f869f22361f4c1549491a88e4caaa39c37513d1512625f85e0a88f19eca48541b8f6649f4741919d027605bc32c8a310bc217a408586309ff33fe4113527d9d0649f4a06813b03921f4495fca310bd149f66db813b02de4afc89593a282770064775927c815f2c9c057813b0d261ecc9f240af82761a4c3d986bd16463ad445488a505f2541450989d1164a2b44580866d015e48f2a02c513012d4f3e28980189e8f01e47a34eb58c06537209dc7b302763ad459293cf27df42cc58453cfa79e2c9459193172a52228c9d65317a9fe32da75ac13b0f6637043288a310bd21784318810d1d6a3f5e58490b316653ad65919565071e4d9a09dcdc10f661ed498b93cf07fa2c9c5918773071e4d9c7eb813b045e2c5c57193ad11463ad209dc36d06ea0eb409d813506cd3f5e1c793672ac655a44518ae31d6a2b445538fd7182d4f3e591838f164e4d9e5278a1313a21ccc59253179b821ecca9f8a310f6a17a42f080e90bd618645918ad1151e29d406e812aa1db2c7454a8b2f276e2ab278ec2dd07f537066d18b24931319640b882a50542011425a8747803205bc32c44ed996e2c921fcc5e10c323702047c08f10c22622058d47115c1023e3a383f90162150c047848b09da43b432d84670bc21f449f54989931202c43a383f90cb61f44aa149898162150c3a38f1d13120fe4047865b1b6219fc03d867328d93c7605885430e8e023c24584ed21da196c23385e11e3949362028fb0a3ff0154a844f1d996e51ca75ad3cf0ec538fea628ac28517011402085e6811f0a2c05886490d263ad404786d11c7e02c42a187470915023e145886123fe023c1458e6f0162192c2a1865b08ce1a440d0874709161f0c1e38f1ca3ff1d1c75a828b016219243498543091638fe3e88e3e9d6b0a2c058854313131ec43de848a8c5732dc583428b9d6a4934368808f0162192c8ff8b9105162f7c5d9898908be18ac3498b2720a652c2926c0b11d6a196c23393ea93133ad405885430ee61d1c24587a70f8226225d9c3f1176547fe058854323fe1a440d08eb50c961a4c047924d0da22c9c1e394c0a49b47fc75a8b3708ce49328ffceb50162196c23386bd27d53ad65a5828ba93202c60588861051538fe3d593d897bf1b3c369801889b71afc361801885170a2c23084db0fa21d1c9d94b878cda2a825c2c66d160113be7b58a8e89b702c43d287b1051611843e887bf170d11f62f785f314d102c61458461016219421b3d3170e3502c6145845f08c2007404784670d2602c432b8fdd0fa252bc75a818f0e8e) (ReplayFast.packedGroup 6 0x55eea6c8906aae71a4c0578b7b0f92219c0dd955b2ac33bcc55c555b8fe613c415483f116f24abc4c68e271d0646741e581c5002d13c65c8932a83771fcc33e88c70b2a227c27887190332188c32a81bb03d1550e288854892bb0c4c4ae552992ae5102a8ac06716fe25ac5a78583245e1bea6afc77308ce357c047550d8b6e496aa84d2b713e9536635985f1169e2dfc33b94d8a9c71a947e754d9a376221aa20c00b046612843b0500588f21f9c39e45c99ebe077437e44578ab6172422b84a096f702bc9e588270ee6401443f8a4f142627445868b1728762a3a4c0c3930fda26044c288f901be41345bd834ca877086c1c9874108e2461c298807328762074a26840f288151361c988fd13021fb40309303066200caa20d2b70fda26044c288fd11f248bc1f28444a877086c1c9874108e201cc84a875d0ebe2294453855b037228f45d38fc324394f7e311939583764b3e0c781e8a1df165430a8718a087511c38c4f41903a3d02802cb250ee602bc1c793cb161a2a3c65b93df07ce086c7c4c5bb06a139b608884ab008902be43280ae8f9749740ea441195523cac53f41178d861952057c7cb1f121eec2088b33022e2b140578b2d163e288c4f08a5f0ee62c9c19690052152469c60e87db0fc6410c7368817102a1f4c14c94d9296206c40c08b809cdb2b6458f8aeb166217eca868c931cd9410e1cf9440a00b045c3e58b271f1210445998ac5234e30743ed865b26c23a0c3e885112a4254249a9940d25653e263e58117015e2c7c54b8b33158a2cb45988a2313c2297c196839307ba0d2c06f80d7110a30743f185b321de4012208c0af0f962cb45998117158a2c7c2088265155e0ccc5988a2328760f741a589af2152307406b85b311aa217a208c1170f9602bc59886330821104e33b8675198d10465968ac516662abc54b838721522c7c1998b9b0822278452f8c1d07ba469c5e28e5d0fc608347c484129ffb101439947cb8f962c6c0578b291026045c771cd9b1581386e0828040976b1cac3ae47cb822e02bc7fe87cb0f76513c6278773098e1eec5da9537136a28cc55d8813114a1a4c8fe88a707fa1d149ca8bcf289a33fc2f88ab71dba0dd40748e1b0fa2144428b8cb70cb619dca8f8eeb05ca19d48894edda9ba1f4a5e7d50909cb17a427285e2976b54dc6ef8edd189e27dc5198abb15022a644098bb504724b3c20e88a50e560d7c3b185cb0ab62f3a3e5cffd015e045c3e5904329c6101477155098222044c02094ff9d065352771c32d1dc553de0ca8658a9c71dcc5588abb157e204c3a293610c0e229c45283fd0d264acc0748e6d15660444089897f1a5a145ca6a53958dfe4d8432d8d72a08702bc3e582651ffa045c3b993951bbe3b8ca598415082e27cc4d88a2f15522a9454d90a910260f748d38c1d0c0e473c33b88a50a663c4447a9113189223b48214ee3914e3b8c9edc3dd234e1f6c8245395822e02bc55d8abf153247864098c829b2717ec24b8d931cd93ff608b80af157a516c6cd40af822e02bc5998ac50f662b643da8a9716622c7c51189e114be3bcc19683dd07264784303834b1f023ff406b92491f6a217c6a39514a3c32a5c1c98ac5163e2abc11c8fb118710f660b38654815f045c05787f107b2478459744d391ce25ac26951e195820cb41ee90f9880a41227ddc18b21f10f6608b80af0fe23a0c3d987b50ee60f625fbc1b727b50f663198bf7272a3eec1ec8a4b141e2c7454683dd183a10141c988a7115230cc8f043d986a618cc1ec89ef14562a545418a8507ba30741968fe129c61f4c14c94b10772228c81c81811c1e24540d754e3892e229c60b8763082e1064396929287b3366c40e881f0fa60a6420288a9065a0e4c1ec94b117b60ecc1dd8a1f14b62b5c57483db0366125c2fd90cf170153761039236a9630f7419683b2a95317ec6984fbb8fa60a6476e8ddf080a0ecc1ee8fbaa72b26d44fb8a3315862ac455d8a8115660e4c24b85fb272a4fcc2e688a30e654e561c98fe10bf6125c60b8e6d114a1d8c42d872b036e2e9c05a8d3e97ef18cc2e38bf7143e296c58e8ac3152a2b5ca01840507261ba47dd924914f6184c02388a7115230cc40f8907245e4e529a7d1cf14e52fde5fb94a91de61af43e8851914624d3c2f4811329aa0102a54c7d30fa2146451894a90d7a5012a54d34f0bd225fc089931ea80b54c465b4bf7a80a2fdc55d54059de61af43e88a310bc217a430c93e1945a43ec32a4bf79bbe3b742e389f714662a0454c8239173610741af841b01d22fdc40e87d111ee1464518890f0bca30142f494d50d7a25fc31880b3023603fa5fbc0e9114a2fdc3b153db835a04b2269c4d309aa14a42c241178e8a045a9dbc7cf07954ed645488a52ad6204cab452d9a8b6229a80ad573166137063368b0897fb4ed456b4b5588521094213801525b11d2628e90d484c31ecc3da811717fa1d249db83fd084e109421482612632370480a86d516aa08229dbc8b50da21a4c9f253b58cda2b2a98cd45f1745405680a935ca5b30ff421384291b814056a028b689b8345ec5149015276e405a5fec7b5022e2ff4a238e8f1b820ff4212942727693b2e36a88ae9b830f1c32588b497fb49e47a349d395ae125c574411790ca045a4cdc4230842005a4c9c3cd061205bc00b4117a5b2045c1aa899326c2)) (q (ReplayFast.packedGroup 6 0x195425f81930bd249f479854498bd63ad433e951d0dfe5122ad2c0a9014628ec24b84d4ab471f04a9e88a8ab4315742a98d78a6e3022c0c39370ab3f16dc10a8cc71e92217c1a185c0824f164c093559d8fb6469a5bbc47716ed33962e285bd01be3392acdc2a9255e08844e15599868e1712acbc883234e54c2acac71f031e1952ac9cb13277e3072ac8c67520d90a9e60e8ab68443088415382e2ab0f012426b557b983a25faab9c51914094a8e5898b1d25462b5a945c511251554a60cf807a93cf19b44f34fcf842a3f3a8a0d46122820052a8ac5191d0646743a3550d80ee4e8aa6cc1690cb151368ce80169ddb0b8c957820b04424aec4cb4c3782d21952058c0b1015e30dc3ed8b111526227458d4c37816230dc591459192d2164261bc0b1015e2a4c5888eed015e1f24058943b011e4dcca268c371e1207342108e8329815136058943b015e1f240479373186e51347844c3795262c6c5559015186d525e27883f105524abc7c389c2a8bf3a7c9b089c2a89b108c21094c10a2e525c3ea544182e2518460d83cd0da60abc00a543b815e219a7c4c7331a171034a8649ad80ce2dfc4b589ac96f7207424f875c935b2d3c2c18d0a926f108c21094c08b232d3c2c181d70df109fe28c827e8377461c5404129814a029c22440b196f602bc3e480b102522a3458585910fe6023c9b981bb11520ff47798f09157506ee3f9867d118e06ec44f86c30d7e0f3c7b78a29233a2aea2c8c9cd141e292c2638827163a24dc28f87f50a2216440478549024e196c57f86031c1648f445288a91f2226b249bcb1d0ee624da4d6c7e905f2545249bc3991d6e2aec45483fd260a0f3c442888721ea086c7c48740825302c40578b7b0f9204a43f9808f26e624dc4d6521da6261fcc44f93051d063ab48ce955b24ba535428c945f131926b645483fd1e1252b249bc7f3011e4dcc26388270ee624dc90e8a890c0626b2942c015202d26b65448a2b13de26b439288a518de22a440f83fd250a19ac33795151de60ae4540807b07e64c1290ec9370ee648729d5c725230e0e641a48a55203a0f942988f3ea6eb153c3ae521d8e4a2fc4ac1897324394dce3f985110b221a042a452858dee1bd491788fd12ce160c23c852d0e794876392887f104e50ea784d3051cea4eaa49bc7f30cfa231c2ca889f10a61f4c17e82d9064904a605880af16f61f242638827025227245238a0b162624dc57e93bf0c06382c91e8887114a31bc37a82cd103e14b4a8a49379516209c3748595024e282c52383991d6e229455c881d103e16dc45483fd081e2d3c47e893712364c141e78885110e19d43f582171b320d44410c0dd03c104a60588821152a28ac4f789ad114a207440f9117025222a253fc9670b0525cea8286031485208605780b110421dcc86848218ee61c94ac18bf1104e2084522943a90431dcc41382370e4a560c5f88c6f115250ec094d2052a1902c60578b7b0f921a4cab980b1037604a41758ef315750bae3f984f105520fc4741919d26ea0f2a094c693037604a41758ef315010bae3f984f105520fc49578e83233a0f2c0b7901682530e4c094420f83be184469c86fd0a524bda094c77321a21dcc11b87252b062fc434981bb098e083c0308065057227d410c82c7203a09dc23882eb0d461a94301803311fa1694474804b01a616fc376885f017e04a2175cef309e22ada107c7730d2606ec3f984c72a523bcc55b927509e1061673a8b90816355cc34980af16f61f2426388270ee629fc5258a0f139a2a3458e80b115fe53d49e9923d0d461a9430188870fce1fa40c2820f05d60e1c1ce937315490bae7cb88a705d60bd4138420f841e1cec2e285bd031233920c2ca0f149623f40c28a5c81630e6405841278fea023cac340b18dd227345078a4b0d26131c41387730c6616dc88b80b10b8e410c5529569114e30cc41080851cca1ad442d812712e520864838821083a262c42d8127a00a2dfa058d1170b6e27345078a4b15c21ac435985f10b3e02c45bf94d9123a2554186840d0892229c0f082f704ea049c09085c11e1234da058c4790cea02c253fd573015e2dec3e48773243a26b44f78a2b152a29fc5449205247a13343f4958e94ff4a143b984cd240a1ba451589ef135a1a4c3198385222e29fcabd90431866536454252858dd228ac4f789ad104e1dcc31984cd240a16dc88b957b11f22dfc6198945169e0c6c0d68448a087165430a8c43022656443fb883f20854876a209573015e48743e4418592ce06142c186fca43b1dcc11b87252b062fc42638827243a296c58386a30d4a54a403289f504321d04238944ca43b4a1452292050ee608dc392958317e2131c31995292af630cc90e55918bc2178c25784ab022253541455529846e1c94ac18bf10d3e1a8c35294e32a522402942c0a9014a290c3019284ab1f1a8c3528b4f1cd22dfaa20c0af0f925104ab94237846e207c8cc558d8a661cf2ac5c2a900f5561e3fa85110cf6152259ac3eb166a221a902c7e7240a4bdaa20c7730e4a560c5f8882721a250ec3b987252882560e01e803b0ec1510631986e9148a55ec6198725200a13345f884c7243b53643929005148a2fc410d85b70e822dfc66388f508e22554a208f49243a2372abdc725200a13345f888a3037246643ae803b0ab655ea868c39321a1) (ReplayFast.packedGroup 6 0x181c59390e51612211c33583be900f01ac44580b12626201c1f983f125c22e445d189a725162c9a035c88b016202bc58a8b31163e1dcc4048b091b82410c32a8651288a2c9c3e087f30dfe3a0c2888ad9146211dc03585e90fa65344798931f2a0d410e05880af162a2c7c3928b310cb62e4415c884796121dcc3018ac51446278452f838f288a0f441968f951db6333c7c087c1239e027c10a8ad92362211c6724dc1911602c46e08b269013231c4044dc18fe6460ca8a8b911b822102445c0b121f2222c8214dc18c9a05c4a6989a691172ccc1e78b27241649ec3ed82e1111652446e0527b964e1bfc5d189a723ae53fa905d20b166543e687c9043815e02c458a8b33158a469c3f487e7164e32dc58f87251662288c4f08a5f0b6e19b46638b0920862b6430384772b3e4aea90ec007067207cc1d983b90806056a821ccaf0e4a288c4f087730c661f0454b89f9155e410c5758fb50be248fc5ec833b0672141446b8471093a117287cc0b121f22c9c8c1cba30dfe269c1588e27079607140b48d0f29fd43e632d8f9d996e2cca420c2a9079516d633e93131132164c04793550a92193c1e682fd10a5049e2da8126901319f444f884110123102673d29102d227b618283c6901319f4aca4127824e1fcc03d889f032619522dac809113e0b4c3e942eb8032446a09bc5b510bd02c61758b23015e0baca1d80b1026e2c343e087732796209c58b869315a221fc5f89583149e50749d692bb19821af41658b01149a27b209bc2eb015e2c341758137162d0efe196821516ee339c42f4137a3060bac09b8773015e02c43e0943b21f24f2c13284772576330416594b90fb62af44e88a4f10fe209c7ce83bf16013e764e88a13149e231c1968f9d2362228c20b8a3d0eb9460e17580b10f822b4209bc2eb026e2c5a4f6c7ed16ee261433788f8826f50ec3b980af01621f0417590f927961f0413288270ee62b4409b8bf110fe293c58092bb19820b2c1dfc9ed0cde19ac79f4137918e30dc6208655113e05bc1e79313077e164c38f871903a207a409b92b3284e555a87cc2650cb62e4433e82b927962c3458b89ed95a23ad4ac18bf108ee41c42de885d08ee17145808b7701ba46c4423c57906cf23acac342eba8760d9c17590f923061fcc047927b13da1444aa190d5108e4f9ca2f49ed8fe64c4c9828e8313d943e605882eb06ce50ec87c91839d6e2b0287cd18309e10bae1b3943b016202bc17590f91dda1fcc93d921d274301dc9d0527b9722192433950f9a1f24f1492d50f98f824f143b990f9278a1af435f86c31152548c759949707fa093c93d5497ab46383c75b8ab2a78b22a41fe8f091cea543293ed313113d0bae1b3943b016202bc175955b1ddb3adc55c42eb9dda0bac92dceb715753bb63b987c121ca3bb487cc8a9114a207c63787252b062fc475b8eb51562330495d82cb21f13bb63928eeca1f3541455b8a4d1b0e496a1b3d43b0fe61a4c1b3927d278a19f446386ff113e0f3ca4b8ac1065a43e293ec0af06ce2c4458d943b0d261fcc05887c124fa1bfc32a86510a2228c4a6894ff1386032c2f4527d8d262e448c18ac11b361a4c5c8867d160a1a94351872514ae286c40f8b4f23062b043e08ad508ee286c4ec8773065a46c642f91b10e81460e19187f32a2a0fc4acd4367815e50ec34980b10f820d9c8c193c10cfa049c90e95aaa3072c2c349927d23061a4caad95ab957252b4ad451838d26556c55c9183242352b4453518397220ae457e86a50d46282c5238265104e228c40f808b128a0c6c5a2c3d1071e110a1b3c6930f821dcc5a283670ee61f045a28693230643949e951838d2643943b987c123064842a9ec32d156551261968ab6a4232fc439292112a7a229c3ae91992b4a50e417a8add257628f410e95aca3071a4c87287c10ee6196c8c1953d08ee51c2872c7f30cfa231c093889f0caa064c03d903985a62e2a1b3c5eb213e500433e88c7024e0d9c38c81e703ca163403d94af05464b925a2c6932892171c5a28a0f139a2b3c23b927d15fe1a8c81c88590e4e17042de86eb1af2129c8728954a0731a9435184770d260bac55d89cd141e292c3f988272576330416595af114e40e47af95aaab5f283c52586931146263c17282f32b5e1bfc32a86510a22145ca688a28ab5f196c2de85c510ba0d1c1d94b458d261c94a24958317e2171c319927d2a7a460c90888a70eba46640dc82f50ab656bc23b92bb198241c40f882cb169e3f0c5a252118d2619540a7953d0e4a3bb4ac18bf11146157c40f92110d4a11dc95d8cc120e20b2c5a795ad9ebe56b2908c8fb156d460ea9e86930e4a3bb4ac18bf10cb6460c453875d233206e417a855b08ee4aec83885bd03e24842ad7ca43120d460e5c883230cb61c94ac187f30c66228c2af881f23061a94822865b0e4a560c5a795ad8e4a560c5f88477257656ae8d885bca3072adc521890708ee4aec0d985bd041621741da83bb079e460aa9ec6930e4a3bb4ac18a3715962ac435186a52a7a0cb442f95a91146105c3ae88e712b6115aad4c6552b4f053c47d553d95622e44ad3953d114d569e15c86a50d4628dc392958317e221fc413881f11ce2d3c4ad8987065a217c22b8fc318be07c467d87410a621fb2776c7f32a2a13c41f8832305523bb293ec7f30cfa231ca8e889f0dfe)))) (q (q (q (ReplayFast.packedGroup 6 0x4143e380c71642516c027943b1346366c2c78717a6262af2082c0c7162e02bc03587c70ee61f1406393cb164250ec08288d10e2e1f6ca2d804f106e0c2c39f820b1c2e08bc146839f06ee4b340308ee307ca061caab4ee3a8ca4e645b885eb0c3a00ec0148ee28e2f227c32d868117220ae458b8b21009e516c3b9939900762fc438b85eb0c3a3b8e5808ae30d3e1c244ce8d87115610348374717934615bc2cd856516023654301870915c504160638105162e1f6c03580c729a62c82082d43b0cfa031c44f8b1700d602bc3e387c5018e2c84311943b0cfa013c6d789a3091a1c5c38386550bc239040a68145073e4e72063d43b015e01ac3e280c716362ca40828e3d171a37f271ec8131dc537f604793130d021444945954321aa138423289c2820b01ac0638b291636204ca1d810511a20fd45b6868304423b8a1fac06b16522c6c409943b113e525c771410580d62ca458d8813287619f40828b6d10023b8c0b4932b0d7e1b0ca608287855e0f2a082d43b0cfa01ac05787c5011e4b849b0951d2a3e53048ce93dd1581031ea1d80c7113201ac082955b018e0f3c05787c50f8e013ca1d86331d061f4474485112626561c1438fe91bfa0fd40cc8193033a003c73e8e3d039618743724dfd85ba0b6414642879026013c1cf89a31b36187455b8a9915661a7c96b4105818e50ec44c80af00d61f14311955b018e0f3c08287c7009e50ec3b98633011e4b849899587102637f41fa81e7033a05340a2839f01d2366c1438a98ab0f292c507952f15760e3c196834b01be54226fec8130e4a0b6416e8bf121ae385c6d7822f091a0a346fe839f1b362acc54c8b7b093a102c5d78db8aab7031ca1d806b0ee62264a91c7d105064c6e28893129f1f4b8498994a8818f0414a1d806b0ee6031c468889f0fb62db40bc822105064b34a978abb1f1e0e3c1e8917ca59b02bc03587c5098e1f1c13287731cf71c94409873f00524bdc86b8837106a560c70b8daf05860ba42948cfb0a9e113c663890512a6235c47e8243094203dc143c40b1b710a0e96683d1157d08860b48e7b2521031e082943b015e01ac3e287c704420a0c14381e7018e1f6c98d94d31f1f54bc55d838f07a20cb41a580cf1f1e068aa69c0af00d61f1431187c7009e51964098773106a15bc4d1531b83ce01d4311804f26561afc361931a93471dcc39288131abe268a98fc14b251a3bac2109304818f0a1c0f380770c46013c9b0951d2a3e4c6c063839f263e4f7455d531f90260ab66cd8c831531031e0a5814d1dd6031c15687d2a63701dc67393051dd62d2421b428796da4d84a8e87d10a2201eca8f94e305c60a6415482a326364b52141c0af00d61f1ca1d87c50c46013c3b9820b13fa0a1c97281e7029a033c9d387d30fb62efc55d838f07a25192110c87f0ee618cc5298a1716321c941c78221050601dc0bc931f0fb61cfc97b821d29a62afc20283d12a13366c75b8c331861534e0f3807502f2275452986e90c6605a499581a30d7a033c57285f108f24394686531fa6c23a0c9ee951f157e0d548ce940885072db43e893dd0a222afc03d82a929c60b8a110c773041627f41418ccf177e2afc3ed92af16f200849488221251601ea082d43b015e01ac3e287c70ee62e44341867d05724e5c08283cf07e20b64966950906ee0e7c6ef8bdb29a64c7aa84c04f051a4b34a698fe91b362aeaa69d4d3259b294c4ea8a1716322afc392838f080a0cb409b885f042a3f0c9668b44820b4e5c035943b0cfa2e4440082b90d0602bc3e287c7009e1dcca4b94a929a6538c11082e3020a0a341bb839f1bbe2f6c98fd0d71b3627dc55d8ab7153246642058e3125ae090498f410580d650ec5c8880126c219f405787c50f8e1dcc11780430606098ca448bcf020a4acc1fe919927a622aaa71c99f25c9534e40992e515760a6498dc3d1065a4c6aa54d3dd157d525e5c8945f900249d29eec405278b0f441969048a72f50ec34180af13fa4b9298fcc6929c54b862c79542a527160441a527b8b760d2a404c8090e35482e57f861114e546c61a18740a307444458150f98d7a39fa872c067208725bc33c4dc1914e217c17a81fb252533ae158820891172cacaa28ac2901313842f0480794ce551453b45b5996e29ea058cae522222ba2035c0af01622c5458f87250b6a1f0456c8b3100d6201c4048b091982209c43f8693149a4aec16589e114be4e5c6c38f3e90134e5c34986bd1a622baa2dac0af016201ac40385b5288a02c40578b31100e1f2454b83990ee62c5458f87251abe21fc51189e114be209c9ee821b230e14c42388b27101226041fe950890134dcc78445b5952e2c5458f86bf0d864d4c463867d113a3b6c3ed8ac50b6a227a403c0af01622c5458f872516622ccc40387c115b22024584860d0cda11dc95d9599110d211e42990330fa9202605888070f822b64035869316622c7c35e94a915d5201e05787c9098e02c454b8b3300d62c5458f8b31104e1dcc522880716121a4c39289e114be4e5c802866d1b0e1bd45bf89690b06154c9ba480796661af45758b150e4a2cc43b99397162a401454b8b310732288c4f08a5f27ba32dc2dd8030877f3d2467588d680d702c40578b15163e1c94445806b100e2b141e78b31071e0cb47b78a9726062b143b98ccf0f822b6451189e114be) (ReplayFast.packedGroup 6 0x1c945968a2314be1dcc1c78d5f00de1f6c5b6822116e24bdc0bc8ac507a2519c2d1c0d7013d01be5848b151446278452f84c704ca01bc53e8611148101be0278b2d163e2c2458a87251446278452f86330c06168c44f83cf0fa21404744851126262b14a33832d1f02333c06b9303013e09fc10a87df19ca331c2d98caf11ae01bc22e8aeb091a187427b45a3965a2c7c51189e114be196c5c894971f2a0ae45628f81199e027c13f82150b0f1f7c67240c7805a2c9c01680af162a2c7c392806b1662288c52f943b0f8a1dcc06387db16da05e413f8331229d031e1c780c714fa161c06e8ac507a2519a063cb2d163e0e3c3748b151446278452f887f0ee618cc08d80c7158a0cb41e88ccf1f024c0ca3380d704fe027c3ef8b7f00ce24744b7867928e22bac9248aaf23de48d41fac1a903c100b6057802d161a00b4057806b0f8e1f14a1d83f516162c3c40988d11b362ae41109497113e4c6ca1e43f5961a0fd45858b0f1026366c55c82210b0f19f404792e10b0e4c4c2d193611d0613121facb0f161619f4409804f0c46366c55c80c70ffe2db44008b8d03ce4cac34986bd0d7e1b0c96b931f073e2a8a063c67d011e4b8498985a3260a4d84741951f233a10dc92484c4805b00b40638b2287b718141c68573177e3d0c7ca809f059321747bf40c7805a2c6c035943b0592031a13fc72504fd0b265948e3d04432db4341822084ff2efc04f873c818f031c035802d16522c6ca1d80af0f8a23441fa8dfd1c79076e573812f8b3e3bea063c02d163601ac59480c7287604bc40081db15ce2db40bc87db0dd229e452b89d910fe1dcc31987250e7a11e41c680dd1a524a0c87241db8d7a13c471e412fa87619f40168b1b00d61c9406380af0f8a023c970858715ce167c9b08e832a3e5304a068f090e2d00b60ed8b170ee6076c0638a7300d62c6405787c70f8a131ca1d802d025e0b2457f8b6d072a2c644e68a0f14960374009827f04422aea164cb6d02f229cc4e68a0f14961f6c43f86330dd20e5406e860b0506216442d8b7285072dc439e821d0591076e3b980af00d61f1c3e284c7018e00b43ed83db1642516c39282651cf6076c337828283b71c940ed805700ba018c5df92f7106e20d4ac18daf1c2e0854174854f0b02113c4b3890512a6235c47e824309420cc422bc3850812363a1edc773015e01ac3e387c5098e50ec01687db04ca2db40bc8e7b08ae01ac05787c50f8e50ec063802d0e4a1dcc263812f16da0f6c110cb8d0441115e03580af0f8a50ec063802d0fb62db40bc84c70ee61ba422b81db90262fc45df92f721ae20d46d7821d0a52076a22bc6e910fe1dcc3198a5313aa285c53b8bbf25ee087430582c988f2027c03390431f29076e2a790c6825f099432d8b9110024f2c141812e805b031c057806b0f8e09943e28773005a4f2c58b84c705922c8470b958317e229d4580839503b60374009945b21ae439c96c91b30dd61a9417a95111f910b265908a751b5e385c305848d21f22b8c5bd859f22a6284c527945b299e0d4c6e042839642076e5f895831b5e29d41ca80dd1a9e004c7e190e712aa115a016c08f018e50ec057806b0f8a131c3e38265005a29cc1ca812f03b62b842ff82c90e0a2bfc58c89cd141e292c1418abb065a48fc394827e85934b8460f859f05062aec1968efb0e72355a141d313260a503492e8e831451076e057806b0f8e09943e284c72876031c0168a73025e161c3e8851103b509fe1ca832d23a2434c66991b3239e355c1648f5083b72bfc4688fc7113e4c4c55d412f94e60e544e68a0f1496196c5c8867d05722bfc90580dd1a9e004c2e28fc31e9211e44758cc7009a076c097402d8ee602bc03587c50f8e0994a1d80c7011e0a0c13f802d0e0b14443e8402d805a234444f83cf2a464c4c4098807291a2adc559869f132500b639294772b0600b41e79313100e3e3c4098e1721ae523455993f3281e26745bd832b1b8100b6392958317e24d84741951f098a168c40394a9102636bc86b8395114a4f742ad8ab325aa26746948c1f0b96037417288fd0a5e036401645a3a6c2547c741889f233a49d400b931909e200fc382870709ed0f6e52989d5142e29dc5818abf072a182c06e832d10be04dc1a585a30b4a085410e83db11ba027c47a866b0b8909fe057806b0f8a023c13f943b0506031c3b9858711a2227ca9187d110261444a909313182620224c9ca6709e603749d748098caa139406589be8b0f023c13f92e10d7a1854a8f8655259e2022141c0c7287601ac14187250cfa1a0432d9497100e34a42c38fc7156513ce1ca8a6687830aa49574283a876031c057806b0f8a1dcc9cb94970506204c1e084f31c2e08bc609806b287602bc3e2808f04fe1a0c3e38bcf29c654621e0d48900d602bc3e283c109d217821e0c0af00d61f143b9943b292e0a0c33e868107811c5e77d8ac08b0f2b74a08859f07fa3bec7848ab6878336bc4d1848d1c66166a082c171012d031e0638b23018e2c5c082943b113201ac77188d1020a02bc3e387c5018e50eca2d8b21273208bc6cd871728b6013c5808abd07821874571869f1b7622ac07483fd256655921e0d3131b5e1234047945b0ee6268c2b78e890b0e20ec9f390d50cae1944232830b0782264ca1247178d021c5a771c0c7162e02bc03587c50c46)) (q (ReplayFast.packedGroup 6 0x452863c91d03c13e1e1fe8f2a969b0f9c79547018a2e3f2413cd4470ca106ee01682790e8a3a0c86388b50fa21f4ca0685110a320a640dd8ac31a9a1c0419694d12236072470694271f0e0d2c5a68092837700b445a83fd228e06eca68911b039219547c3865b012630740668ab3019e471a8a3d4b125a9446ea2392ad0ca1318e0658c630cb214e432a50f9895e5272863c073218d439ea6a8ff50129431e479802c9f93145c50248098b3e319213cc279115e00b2270c517144109e613c8b13005a3f24561807310121f142708ae90b3e2c743928efb1585410e19992d28e034de42158d4c89c318542f180e9116a0ff40dd8d4d08562ab4199870084f301cc82184e104f1410e58c8b0b13ca2aea7f4c1230d6d13860168fc9101201cc45a84e11fd1405e0df81c902953fa645a90171392291c5878ab9196e2fa432d8aa30dfe4de42158fe8a02f1c9479e865b0dfe405c7f4842b207227945cc503996ca2afa80bcf3d0cb649427f4d2d51a62469a270c0730f8a00b430a81bb09ca527477584e10856368c32a871b1e62079c5164f3d9e7a220a7e4c07311a537f64f293be9b5b19540e184e49a63005400b915b13192e669fb90ff15512dce2888b989683196c441480980e6202414049938cb651aa404c073070f145c7418a210a8e1942130cd2915d101ce0398261163600b41c387b30da21b04a008ae70d2634c456a4387805a2ec401688af04c22cbc01688c121662c12169d5031635098603987b3005a0b4c43282610d261b5436b86d10d824eb43d987f11bfa513400c933f223600545148dad132d098603982d3005a491c3d987b50ee60e1c457883f04c10e1e3f892872a2a1f4c74182b110122124a57933f002a28a48bd8963006a265c4c18949092e08e41c3859f1a6e32fc0db92cb0ec6216c39691471cca157c4804849885251840494809975604ea169c07310ca00b440486c100e61ecc368869310924eb43f893a105a6549a424c02d101201cc3d986d10d261ed441f88ad275a1b043688b410dae1b5434987d30fa2535414c94dd0a32264c403884916e632dc9bf8ddf2a162e1a404c07310ca00b445a802d101222ba7c7c1b722093b8e29c86589d0b0f7496a480980e61ed4016883f11822024592802d00e61ed441f88c1293620261fe8e83281a1f4c14c8e8510124762742ccb7296254c273dc427172938f6325912a9bfb46746878169171d363e28b8dc129ee2daa039c02d1b1e2e54039802d1b1e37f46ed8b231c671fcca064dfd976200b26e0cd0f1d05363e016927900e6357e58290b3165d2fc621594c0908f4f2c5718abd22d62a9a093c5f115d101ce0168bf12946049c41387731abe1a4c36088471b1e131c3e080728b23005c00c898c80e70e3c4b993cb161a2c5c50989d116022a3c5718bcf0436361c2cf887f275640740398bd91de20cc4238803125da16ec2c84d8f805a2fc46af86932946049c9d64d5f805a2fc44574ce5970a32da669c01d0a3930663b0835710bd2fc601688b91182049c5e7c4ed170b2e145924b75951e2d5610d8cce92df34c456f484995762acc55893f3197d211ea518b36901310b46a641bb8da207240e281bb0cb11c5ea4d8b248e0b16ec3a0464997ee011c18d41bb89ca4afa093c1270fee00b40dd86490d825242324c02d024e20fc0dd8d0f02d22e3c3f987db115e1b5436b864922e200646a6801713ce15c2324c6d70daa196c7478649078e2ef421393c3109111d62138e9f012906ee38281271a1e05e4016883f29461fcc3ed877316d622bc34986d70d8211d43e081bb234e1c5c8ec41bb95722aec39281ba88eb5004a828b6313ba287c58e8b1315862b5ca638ae90e4a1cfc97b838f065a4c0c2d485ab042a11d45ba4705805a049c41f87f30fb6196c76588af0dae1c143e08cb710121c5e6e78d4c8e0b32dc9514173aa0e05ca169c8af0daa165a093c96f0e0a1f040168b550e2e049c76588af11621b5ca7f8847113e1f4c16992d0908f2e4434083230b2e214a093c02d0d8219f40934717805a2d5438287c1179e22bc36a86d729fe4d8438b80150642214c4238597054654325e7c02d16aa26fa5b9cd3116392d5601688b910cd25be38287c1005a219c5ca88b9084e10a44df94ff1d6a25ba4dfc6c1115d212600a92228e0b00b4424870510ce2e445ca87d324ba53fc968470590921f24047802d0e0a22e49b98b9124f91c16424802d16e64e8c0b489bf0daa2d540168bcf137e45c436b86d5071e1c141e787d3055e006480b898d004635425e7d4ff0852559a382c02d118226fc36a86d722e222b41e282af00321c146a64b73805a511c7478b731d962d565aa88b096e75434016807b02d226fc4569304937f00b445a8c1916a921260168075109222e445787d10c9240e444f4849805a49e493a8f8704520fdc4248ecb115e22c436b94690032268e00a8716909300b493c8f4724ea0fdc7c3822910920a8c4d186d50dae353400c94cc93471bfc45a871724a23a124c9cad717fa32da4b7c429294622bc76586932786005499f8a291a62265a404c88323b1201e98b8ae88e2f277c382c9e7196d0ba60838040818f22b49868658815f0cb4562406f902e4664174883680d71f7c6638013069a3d2439d85c0805b00b406380af00d62cc4a1d87c50f8e23445938b15163e) (ReplayFast.packedGroup 6 0x281c5218ab71612101469a908f14de3fac55090fb86f21cca847c38d0e6534d669a82a7854e42cc5618b33294e56a27e3d4f51f8d34d657e8ab715fe453c56e462b8e4a11dc3bc908f224e1cf22c5c3fd18590a9e32d858b054e18aa2c5c65b1f8d0a9e153865b0b1621b443790050bc635f429c8691033e066c98d8ef3065a39f469a87b91665162e1538f470cb602c4436886f1b624c6c8b88ef321f6013c8a184fb0b16212c2628297003e08aa9d5ca7d1f3b0cb452c47b994b229f2153c7b9016221f432d82a726363bcc1d28d351f391ee632d8fc70cb61ee430f82a7259b4b3498dccb715854b3665b93ab16651ee632d87b9259a0a9e1538b06a59b43ec7219171996e4586574916114f543ee8598ae927aa27c456b47b98bd6196c87d861b0c3e1ee287dc65b1de62acc56291710c4e34a45334d35880a32dc69a4fc7996e2c723dccef30f722ae23c3c787151505ce06e8a74816305cc43080b09f33044491d4f27aad64fe2658ca97196229f25cccab9162a2bf47e38a708f733bcc5408ab114ce11dc658885d0b791ec65718dbb160102c6058817319fa2e62058c7b101622c7c55d81731e4e2c2c3dc8c4e9e4f02c458e8abb0f6236864f28b18973302c44b7cabb163a53d460e44e59dd600549fd40b182e6218c3d88173016213944b792cd0f86520c9708f2713ca43ea4b7c4e51bbe1ec40b9896f0f862e6454a8aad06f608e48b44b9982e61f0c97081731bbe2e643ee87250f8648fc44e8a8497331c945cc8abe92df02c40b987b10ee625bc5898cfd1b4125be3d880b102e633f44b744e5816205cc3d884e519fa3e62951d2a313ca50ac54052a3957e3b6c548527b802a2632272c173259a139430d81110226178425784ab115e3bac1458879085641427cccf990f8649ec6b6cd6d158549ee79e87c321f61f744f295310ae143ee55f89db15213e663b9931b12df25bc79ed3bf196d25be79e87dd13ca37cc55840b182e64a8c3e187b10ee625bc90580b124f63e649cb90fb24f13e66862951d0b3132ce659914f15c902c69cb8b2728b62c34058911115a64f347cc496f82e64a8c3e187b10ee625bc4389004a5471ec465c4cb38e4a44443ee8cb315b1488e32a8651146251625fecbfd251636fe9518b1497fb49e49fb9223161d25be4b7931b17fa551c6df93be99734fb4a279279189e32e458a53edaa6e2cb2692d413164a349458653e79656204c59953c3961e204c58a53af95862ccc58393ab94f64e86a538fb6a72f2cac5898ad716662ba44099438a6e7098453d531f8a8e20424b7c96f26373684589496f92de2cb46b88b14a61b2bac6948a7ca5c3552c55c52cda59a05ca96ec01728114b4e2b085350b314b368028877115d349659391111a494b2e23b8ad8a547204c908528ba22236fc56c527b8a2219ec3285279948a2b12928d40d086936865838ae90bda2b5c23b8da08b2300542c84f3daa8e3cf2522d54f157d25be3a58a45159a4f044b74a45914202c48888ad3278e27c23d8ca4502e61ec43df8b77aa9a2aea522c1730f622ee45228b150e4a2b143de8b7724163ed477d4b7782e61ec45dc8a45162a1ef456c847716662b143df8a97161219b419683dd196235446fd8a7d06f62bac7f58aae948b29140b987b116261c943de8ac316ee482c91ac12f15d12dde522817315862ee43df8ef2948b05cc3d887bf148a27245058a47151652b41c58732948b05cc3de8b7724161efc91a89b514662acc54093f313ee2ac42f78477148a0e2c2de8fe10cea3e2291ac7bf07ba453c508ca111509488e3928efa96ef2ddc91a517195662ac49118ab6a00b45c42f14b7782e62ee43df87bd0ee63bcc4da8a33150227dc55b95311562291439290050c022dda91ac1730f622ee43df9560a4471a7c4f8520b8c2e310c8b8c5e1146235f20ddc47727d90646216940726de06420b9c17303762c8a6bec65125ba19620ddc1bb10ca35f2873c66d292935f60b98b2f158200b46be86ff16d619543288511234e1f6c8734d7d82e6368c5974bf18dfe05b432a4b9787fe3eda0ddc17303762c8a2d1c0df0b451f1607c835c837705cc0168b970dfe2dac32a86510a22439c0b9802d172e2dac5f887db158201cc8e181bb15560ffc1998b1b16221f1452b8a1b0ee6509c6be8ae7166e0f44199872522e249ec39e51719a1a035c8b850e7a9a2439ca604d7d9afa13928b8cd0d01be09fa7e7c909202506ee9a381ba972f2fc45cb802c97e305cc588807316522cbc3ee91a7158106ee5f888b482e700b40dd91c310ca05ca6cbcccf1579211e8b88abc85cf2b8c5cf8a7482e701cc3e28173037600b445788b5111e497432a865105ce3fd442384e51e62032c03b92e309561472173c02d037622bc44788b507fa01cc0b987c50ee636b41738b37157a0cb49e58b0d16422c5c5278a1313a22c045718b450b3e0e3c667924517b20c447c28fce85cf139408682e701d2365c8e8c5eb2b1145c61ff8aa69feb026ca1f4dad885622d2470cccf25a90b9e2728dad1dd5069e221844505ce069c4704173837600b445788b5111e223483186550dfe2dac92e87d30a223fd4a6a8172a2d714bcac6515b87fe45ea8a9cab915762024559514f8e4a04ba7d2cb2122522a3a0ddc1bb164a00b40dd88b507fa2af463dc32d28f23e9463d51478c32))) (q (q (ReplayFast.packedGroup 6 0x2b0aa33c7f128193c7e68193170d26519c4308f1ea8cf4c5c47f546585b2214aa26cf9504fd4c5e43f931720b550fe4318ab8a86b1efc427531790fe3bec2cf9316a4f333843ac85d29a070a9c58d8d0310fe49e4a1a514f8c46079438e4d03854e50d459782a716362c8c3928ac11436295c4ec8d03165216dc396872b0e4a42a48a748398abe154441c514f87a20cb465b86752875340e1538b111582453c3f88d0327ba2cc2740c6230b2a3a02a1dccc711ea235c49380d706960d3c1c5821ea873100c47d514f854e2b0458d94350e4a2c44432914ea86b0a9c0edc1db158150b606f866f0b7d50ae778940516fe3d7ca08c0df0b7d50163f0821d177d3d063bd8f4087c342a41f04d938f06364a4bcc60f12f13e6600d8f98a8031b4ca1a537788564dda095c6130255369e3cd8da6a68707349a1532d8b424cb2062c33101894fb6a5188b118b222bc36d93eca7f322fc45786c10d9622c40e693ed83aa1dc433883050fb2503429d92c2a74b0d7407d80f9274946a689d91a880671dec019406b8fc201aa520c38d148100c661280309863157c61849ad9dce26b2892c0a922494f8620590faa28305c48a05173814e45ca66bc03d19ad433e2f790cea46b17b491a406f8eea01ba1fcc4b907f14f3604c942ca4a70064929534381324d0a7e9c7cf1fa533d669d8cf499c71b646714069856201a2266c77709993ee62f68fb8847b1cb411e4d31803234c26c7c6d51b1d08de3bd8236986f1a0c61b52038f16480a726c6051c994b7e36892de818b16940624eab84b63aaa9dfc32d29ad4eaea3a86fe9eeb16547ba504d8726413275dc25b1d7549361d7924ca7271b048e1509f90d2427a2ecc56b0bb14ae63639392938f027495c446188c2271a927c2e1249d4b865bf8cc7169e08f446b42c385860b2c66c86f110793e0e2018f82a59f333c1c78f85065a1df41e8834b01be035c4ff8a3b137a460c9bd8cc38efa4c0c13f82150fbe3d4466388151986235a966c0df0cde471a951c0a5014e112a93cc725261548d606f866f1a19482e35091f783ae1bda11ec817047a1d7a8c1c817234a1d7a8b8c815169d453e7ce8b04a20f103440f88aaa0ff2194586505ba80a2b0a7fec7f11d053ece3bb8ef126063cfc13f4f9d9fb22cba793c32d14b20f448e78b2e854f21841534cef99de2afa737c5e320b617a2736c48d23ed36fe0798dba9b43186c2f18e6d0bc133be20293f8996b3edc53e4cb199622c52153c863054d32ce59993ab1589307e2d58cee97fb189c8834b778c4a28661d2887c94230f4419690f08c573fd445a43918336073a153c2a7072218ac67e8e97091a185c2f18b13163a02c45088809241528465998daf16552026464859516ee21f2315c391163a0a9c05888091666222c5748b13163a23242ea8ad70bde18aa2eac8c90c4221f479385d4901323fc1c8c2a719fa0e445fe880916162c549e18d9a90132024153920b0722368440482a71d2e12ac25786170bc60e440588a11117e28647f58e6f0222044c145925329860954180830519720a54a7484e3288e1c6c96786549433279459689d5142e294c55494fd21f5284640482a70c2e178c1c880b110fa34ec7378cb91c864f8223eca7308fa2b3c23b8c1e90130e44153880916162c3c56f8a190c42284445f8dbe94332c2c1c882a7143222fc58a93c32421286655c83d7161602c443e8cb306a60e8450c4cb386ee2ae455192e106660c741d28f9c90130e44153880917fb2aec67e927890130e446d0880907220a9c77c8a11117e32ca508c391115e2ff2404c3911b420a9c31083911012284445f8cb49cdf0e8465c4cb587ba50848d387db0fba52a45964a1187220a9c058887d074232e473783fd254520261c8880913ca2b921c8c391054e23240588a110c2e178c905859516ef3c9c3908719033606f40f44a11854e0e440588a1107420e8c65a8ab91502299c0088b769433286483f8a8a996b0e4450883a306ee2ee465a4a11854e0e441bb8a1115724fcc54c8fb3074a377cac28a809f672acc55d80b114ce38145bbcab10c421752508c39106ee28445528ae107fe0ccc5cf8a73074a2dda508c39114222a8c1ff83331f660e944fc8a8a9f670ddc56f8f9d973e29c2508c39110120f5c7ce83a514213e7654e83ff13fe28ec4de8a6b1772423c5754f27919216545f0871902823eca2eac8c90b2a1c8438c819b03d2026c2ea88549013377c4044391854e02c47938ab9119221f43108ab108ee185c559862514ce17ac60f401187220042793c2a70162232443e86250c2e18842f58bb91e4e3e744e68a0f149629cc58f952f211d3c9e4e48a0b148e29c47938b149f3b32d41c68a690c5629aa65ac32d19692e661ff8b989e4f10148474cb587ba2f6c65a8a7d13d6289c7fe4b9986660e0c5cf42a7973223fc1534e0195763e745394b99973242cc57e8d3596ca2c0a5cccbb9054f0a9c7008fc7224e2e645618b33294e34d465c4b9999720e841d28ddf1e4e2e6488887b89c033f1c05882a7224e233c43e8e0115862c4c59994a70e4a3edc91a861f14f5380605882a7224e233c43e8e010c36187c5cc928b2a8e4b32700c2a71c02449e5838afd15fe460c5844e01a24e2cb47008b14a24f19b4893911129cd449e9e18cff15bd34d67db83a514f50a9e1538b07138a) (ReplayFast.packedGroup 6 0x3bcc55b8ab112f2299a7b9c6591ee619523dcc32b0f7143562f18d9518c64bca104c20910c2218c8939413247a2c927f5c3a11c5934966928b168bb71b3c36985db02623002520c60514813dc658b889d151d395e36786d329492fe62108e568b9317842f1846307b728b432c42638842108c92942098412218c1ed887f224e12142e4861b1fd6098caaa8bf921aa3fac2f18d9525e6042c7758355261a19447e9865485bb0b741164bf9890a186c5fc930d29ce178c6ca86510caa044c7e98eea8b93218c1ed887f224e1214a6b85c92aaa3dc486ac6cf0da6005c89994c89ee312141aa930d0caa19440b785171fa604ea2e4c48510c60f6c7b894d7041221fca208171183621d425f94df27a2172434993b48b9312140b88c1b244617a49c585c89ee3218c1ed887f224e12141318f7121a9539e36786d32abe538e16f822c850b1784518865084c7218c1ed94d7090908261ed887f119e218c24282630c36390c71683a129ae3fac70c82b125e61b3c3698017049253a410494c9102215042a28284a9935034a6452f38bc63654a1181149fd751040b88c1b25e61b4c7f58014a5e705c460d85e31746508c2e4d30d233a3baa131c3db10c621fc89384850b92014ca6b8f712aaa4354a208171183621d443894df04c627f497992aea9bf0444210842302620dc2a6bc87f0a324d8498686ff17be0abc3ec54cd878a500617083faa1ab5554a208171183612fc2f085e50da63bac7f5c2af281a4abc461c2e1176d17261ed887f10c6449c242861f074a230c2e48f71a2660d52461c51926c24c3437f86571fba2f7c7208199028e177c504854509151726a6b955487b7218c24283db10c2449c5898b1d13ba2ccc52d8a1f1656230c54a877527ce22743ed85dd14f618142e48ad717f312149b083550c3655546d09401084251022eecfeb021a0e8c79486cf133648ea1edc863090a21a45fc8861224e233c5898b1d13ba2ccc52d8a1f165629ec3ba93e7071a18140ef85c915ae38b41d08f71276a177435286a3081652a45a783db1d224adca664895912a4c4c28890d4a9bb07541b854d98082010c1b84bf9874a21844678b13163a27745998a5b143e2cac716877527ce2b5c89386010b9315fc5fc87df0fc21722a6bc10702e2179460d84bea9a74f9c452531f8a2e195a944c171086e005498c83c7249e3a0a424c475002e505442448c391862cca5dbc811263e2eda6eac1311dd637548bd48239dce1bd42a992891045407e1f38817254615c441588290fca1f8c22186f516fe432480f54cf87c641ba063c0c70fb153361f28b7ea98744ac15a54af86322a5aa54c40706221122a35c57f1f5e20ea5dac49d176909de4748cc70096085c13b539da73a05229e4c40717951bae0b483cc890b218c24245c990760c4437586a50d462d3c2e48fae8dd71bac37d505583ae1bea375c8ab087e20ea1edc775106a1bac1ed49ad83be41544d6527b8656102c1bc93a4890b21842425099862220da5c7c429109111d623a8171171d21260b7956710913ee621394150852006493d484981321b5c4248f3d8a321d1a23ac2af08ea14643ec4d358daa400c28b8b690cb23d1c98f83c30fa9121624288691a6a2ba45838b1d13ba287c52d88ff26164f9c5958b3327aa43842f6859f0eea173424f8fb9220e267447e9099198d34d679e8485216634d2986cf47263d458673c912b1b56033275cc8a907fa3a7a6e0c5a306911216430880710c23ae424285650ad615a443481db179e370474181690fb6195c32d8b63160e2c7498591611be62b5c31387bd09ea119c6fd4eb990c2121443481db179e162e28b94d91b811216242886110d2076c2c586e50dc239e40e381cb039a3a3c1e6912b0cae0fec03b819d019a3ae22c5c861090a21a40ed9423261a4f242c5949d179d162e0988eeb05d64cfc2c58374a793508c9a9949d164d4c3643481db10c2508c98693c9293a2b8c2cf956d28d552768ce87f71a1e4cac7478ce6a8d74f2c42f53c985d64cfc648917aa61b2184242886903b62c7c5758b0926a64f2458a8b330cda343498680cf291a06645fe8ad9164e51ac6f9419983d60664673548d962a2c7c54b8b27113a51ae3ed919ca84702640b786550cb214e47478f470d220f2c0cf91411d73296428e801f0569296628c82b101251216430886903b6121445e8ecb17721a4c36b80151452006400b933f007e008c52c8eb913e2265c3de86271a794ef6a0a842928454db6a6f8aaca1cf03ec9de4263852e0a4c17f82629a0729c468f8aa283b725bc68181db0d822b043498eb71661076e4b78b1b03b61c945888b0510ca439c59741db92de076a92dd1fb200e173411f8bca9ddb0e7c9b64e339c662e524b7cd0312de51ac36086931dda496c58f4eed8d261b043928ff710c63bb2a35d48d28d5525e3df8a18a91b340c4b786c10d2652345598ac510c2525c4f88ab0a92f2b0ca4b88631489525e56188d9287d52564f88ad0a2631884898548d9a0625bc3608693025e3adc5755489a1e229f2a1fc8c90f7a16544265435a1e229c278fc321286925be78f886112de1c94430943f0e4a218cac9548390aa37d66fa884ea8eb005400c801710c6263252cc99514b23532a35cae1025e2aeaa34c8bd11614c5e2d9834a932f005400c8017132d3c7e98b8f1f10c2)) (q (ReplayFast.packedGroup 6 0xe84a5d93cd13ae12a4aaa426390c62184072826309c2395c6f987c3a7a22044170c2e114423f4c2c544e180f219ec99544c1874a4fea131c0e510c2218c26084e104c6547432d94471ae649d2270c0e510c2045c431940b02d21384a8e85170cf6511c98294010ce513866db92528983039443088630982098c270951c89832184072811700d2218ca058e41098236943ed8edd06ea38d41b644c18c421f0c1d094bb10fa0dbca8e871117fa1a2a034c86110c6039403486930d7e1b0c7cc9253276a14f4a17406990c2218c679806928262d8a034c0e510c2218c03489a70982130c27086fe934f395c76f8df327a2122c157881105be0b845049419255e269a72bd4611d3e395a034c0e510c2218c08b80690cfe511c15484e104c639bca0087d289c319ec27052899a1e1f528ebd1452999446e944843685131ef414488549dbf19ec288955d1dbe10da6f9c4370d8605bc8eb8df322354f46a069275086e511c361932aa75f2bac557868d14f94a2e599928b15594b6696c8b269b4b2c746d28b12a517102c94544a98b1212a49e7947a98a31b0c67246eb94021bac78e478798a21e1c566539785320c223c3c787161546268c486250e314e2e34986bf0d864cfc4cb89f114514db619282cf05b20f129a6c2df04554bce275807a844b511c1125291a80213aa945d49f15d14a261808854a4471fc48ce51898e3e4e5432a513397460aac15082250129449e99f935322f634ac4ca50d585523b043eb4f99963e2bac7da944b197e2b62600c3a1180207541b74f3d95c6525458b4e918b3e2a72737d4470782389c72b4069974654749958e57002e01a48ce49a793be27a44a4803512c64f844d34e57aaaa146437f867b144138d61d1868a9c0348bc2224df3a4ea0aa492783ca9a4b516c6414cf3963a2c4c77c8cf299eb2abc9b68aa499e74e5c58e4ce5890a05bca3095670125121604c809b1e79045e0b784232256511c08b40e5890a039467288bd294533963688cf510da528a65ac09b28452f7e098934c93db086c09b49ad93a2284c5278b80915727245058a471701181602280410bd10dce1be8d5683332c74a7a888281cb0394153869310c20664a5a837316c632dc3ed9531249a4104a5843739d662cca0ccc86101ca0664a0190b32a6504ee08683a302750666430848501ca0a9c36986cf07420dcc127836d03320dc408685dda9364eba0ccc37303324ebc46c940c86e710d41b942098642093c14a4199821a04eea6e8f2881cb1214072886110c622ac09d86cf0da61ee434985dd033104ee455886110c6121409d861b0412181465a48ab90c2082409d84850c362f3c29e8e570c09162e4f683ca83332c7454a8c7f155904ee0728209090a2184431858b196a04ec34986cf0da606643dcd48d26a506660cc85dda16609222c5c0e5041212142ee858b10c62184672828a8b172184242813b0d9e1b4c29e8e5717be005c00a887529b114f62108db6851729ec5898a9500222b5a124cc87154106665898ad708ee4f5a072c209090a162c0cc828b10c2092c5998aaf04921ee436786d301c90a2e0cc84850412162c430824b0a7a34945994199890a08242c5828b04960924349956281cb186c1d2804f09ca0c840cc8cf31c6a05341818107274e0392124c8610c3643546ca85e10bc60e94a1184ab020e3bac70c8321049233ca145c4850412162c30d84c710c2092c29e84e90c0a1b4c8598a7b155a0a2c20582b129fe3a4468783cf25211816a4e8d950bc6508c775453d90c2186c1d2804f0a7a52746ca942309c914f602786cf0da613946db832103aa33ca125c61b074214f41258bf91b2a17260898eea8517209c58e89dd14f62ab450f860508163a441e783e307ca0a2c3499107115620744d6428b8bc61724145810f28824a2418292ae8b170824430858b10c62c5458f8ad91be61f6c59384850276467474186d326a534963dc8aae8bb72e14443458b8b16218c10488610bb632d69e58b25154e2ede19583e706f225e642f9317110d176e3df8861090a21a409d86cf0da63f1c4bc83a509d242cc2ed497992f242cc17588d9233925e69858ad71a9a1c943bc84771b6e0c840ea828f04161d0209dd49d0275176e41389dd14f62c4c5568ad714b6176c392840b0ef211dc335866f1d220f8c79f873c8bb729ec589918915ad162e242820907422fe4430853d02762f3a125c53d074230042f48e6f06de092c32c842303aa05c4a18453d87422fe429e8e568277162ca11813a8b3725ac2c1453d87422fe42ed44fb845e082c14843db8bc2178c51883da89d327145038a43160e2a84537840b211d0a3627e84fb0a7a166a104c4e9051a08244bc955289d30a3410482a70d2613a45db94f3196933be205835c996b2b147d88cb5161132e655b8a6f19630f448784bb79c86218446744e990c2218c274897984120a9c349828d276913a658f8b2d16664a2c58a428d8412121443088cf051a25e4a0184e91c02218c65c44e98c3604341d18cb10bca13a443e4979890a2edc30f828d04120a9c3498978976f0a3402a8209054e1a4c2428cb112f3218c4bc428d90c2233c2428209054e1b4c36783a110c63fac9298d25049e0dc4086805306da0c14180940d0fb20a3416f864f176d32c608683a31f324fea4bcc979158a0cb4658497999de) (q (ReplayFast.packedGroup 6 0x5c41538ba2829b01a40a687a5030a14fc65584e901361da412c8436973b126446b4b5980ee3a32502cb070bda2ba24e7d007154114fe034814d0f4a13a40dd87670cb212dc08244e9829a21840c280690f4a273a232cf470d220ad40d092ae85c3145c5de414d90c205341708464891f0a941e542e190c63a0c28b930d0ca10a9e7718d80829b21840348a050f3e1eb40a682a7003e01a4a119575045a01e47a38d04854f01a4502879f0f5a053443080692846005caba94e3233905364308069140a1eac3cf82e1164e06143d68055091e05bc0b48e410ce207540f584210ee221c4439848d029a0a9c274448f80d2061450282e110c2196432a85391e8e3a3c28e848f08c614fc90742e180d21eac3cf8861030a2d640b7817107860b8437f930d16f12d6603487ab0f3e21840c286590caa14e428c930d0d2250340cf914101260b8630282e0940b21840c28069139f32d44c4c1d50ed11a1e0cf858b228114fe1838770830b01a40c287a50d0e32a429f4687830a2184a3080690f4a14fc04d809d0ed226843b384b7012e09341038e3b079a05a43d2936d28021a1a43ad3d50b9a2ba229fc0690f4a14fc655941b002d14fe430946100d21e944b7892510ea118c3a3865902d21da434882ff0a8e14fc428496f80864be2492c6510ece118c0224875999201a2407ce8f079120261538b008f7312dc5ac44c390c64fa2232c863276506160348863030a130c4309461261a36c43dc809b09763a0c2f085e908ca187c08a88711a0d1ee6034818510c251844318db109864c343dc846528463a3c764867088cb3d1c512935f08ca14e43489093139d1ee6a308ce5233a1e1e00c80170c09130e5d18655098612ec37594591a121812261cba30caa21840b4816f0ce244cc1e28f1d2aea4d7c2f088710ecd0e9e78e9574830b0e9c04e809b00d206143d589a0830b0e9c04e809b10c601a4430940b02d239040f584c3030a3d1c74783c5056a081c3b487ad10e221cc02a814d06da0a22261c3a70136502c0b481eb1c822184a30886300d2130c3758651012e159c0dd8bbb1a1221c414480551e250616741818526191bae04e809b279e1942326c32b154513b656c8a9714fa004458a44c397461bfc74f8096874f01a4430946128460e9c3d584c31d1e0f14338876705564462261c069074e1eaca05816910c2508ca3086710ece44cc2568045078a3c747e243a790c2508ca05816903d6218c03483a7261a3a3c27683c50ce20c0c955864d0ed10e9e4309423281605a40f5946110c601a41d386510ce244cc1e28f1d2aea2894231876709861936438887300aa552494682888bab5184672919d0032005c02293f489db51840348ce5233a006417044c38f5a392a1d3d46100d2339437f93f51d3e0112170c4bd27e90a9e5908ad11b3e2c32145c76904ae081cabe92fa85133a8ca14424b95be2c549e090688377159c3b3406980d2039408bc6c119f901a6072886900d225bc35e82a680d3039403486bd0c2e178c431811703761ef440441bb80d2039430b86bd022e36542f1824b1dd606ec431886105120ff496c84e129220b8493a428999ea1af472b93cb176e2c92125c16f0392502a0ddc8611b42092c089899b2abe280437583c4822f039403486bd1d2e28c430b8285288e262433f865b10c2045c94484ec822f039403486bd1d2e28c430b8285288e196c4318861140a51b2034c0e500d2232408b86bf0d8606ec14586210f7a165443e929522360a241d38141226238f4a23428b8376039408b86c30d7e1a4c431828b27161ee4ab18c2b1b6d0a2e0dd80e5022e1b0c35f869300d2232443188610f7e098c02991270642130c145911b273e164c1488f1f05be203a145c7bf10c6218414591451e3d130e6db83fd11524eba0ddc0e5022e1afc03488c9037618843de859510fa4c9c94a41bb81ca045c35f86c309524e2c29e842110c62b440dd8377074650a20ddc36f01d206ea254c4a917f9045e4308bf9022e130c593945d1d5e560445193668987045c072886300d2130c4308bf911921efc13180530baa193433f94470646213c16f940105aa0a441e5816f273d193613187bf119219540b79395086e4e7c38e832120f9175613187bf1192218c430940b02de05a49ca828b224e16348c48721288e21d4191829705be213a145c321109e394c948880e822f03944318069098623245f181170b1a0a2c6d1858d013a2324862934a8517218c43088690516175431289248bab4c2c56b8b9d15d1130e3de85d4822f21844318bf901ca045ca40842128c2502c03488c909861e1c60093950d1621d4390871d06ea164c326825509161194021478797c62fe40728117290210841d19051247603a44318ad103771e1c0dd8adf1616167c2f78d8c97c7039408b806911921efc254826317fa16345f193950e3e511c191885497c7195432c944706462f8a600d40b0d160dba5feceeb18012fe603480e513af52443e1c2a90fee1f4a131c8c90f7e2dda034c0e500d21a4c13193d889530e845fc426390c61b0c43086bf24a614f415782631dbe1f0a131c3c5079a05a432794010fa101a6430886304c601a425489a7965a204658a8b65166512a66928cf480d3098c03483fd25b101a60728861022e218c131806928165184254886310c2504c7b88b0c8953) (ReplayFast.packedGroup 6 0x360455d4e978a5e14a437a4e8d8f5e462a673cce725e539de46988b09cdf1ebc1474e57971e530271ec6ff0ca2195428881631a1e534271dc2fd0fa5363658c8abb145236346e78aa49c6b1df43c18ad29be710245a94db18eee1e0c5664da5871e34fa6d0c323052e0b7c4284d8d939a292c5f48b1c9b030f7458e4d73960e3edc5614d319a62146425e877103aa0c0c458883f0fa534c63ec8ead060a22c2692c7951599341645a862b131134063c58b1099eb2cac68c8a9499e72e645564cb5a8f22cac5838d6915ad31ae5b18c5191f62b0a3dcc7b9003130063c7879115052fe61288f0a97c712b427a4bbb9afa14747b980771e612ede36a880a9717077c5384a25865a2af24ebc6d50dae00624c9c015003200fa43dc1f3016e069a43cd15b25a921ce3d292fa901f130c0dd8658901712f43b347478a3234b2243cabf18722aa2050c14d0142119636b8429283502860a68069022e121c1a9842501421d1c00e817108ca0f1c36a88b11baa22dc23a86e08143109412c80a110161da23a3c14d090e10941a980690e8e21ec36a8dd52666202e43c88b08e8f121c1a9814d00d21d1c36a90471ba9121e0a6880b0daa203c4398015084e121a43ac01f002e12f47624873829a202c368811900d2203c3d587ad00aa1e7c36a8671084e11d4458887710f21daa407c14d10161b54034828b101e005421384e885175054145480f90c6053440586d500d2203c45b8de91325203e08b814d10161b444eb81190daa01a44c9842708ea02543b388b108c61da413c825100aa203c4398288901f203c32b487382d23904439914d10e9275e0a6880b0daa01a44928993803225ba492c095118712b43b3480b822e05349438465101621ac457487b80d21e7c08b846500d205349438671029a01a404b87b91ba236c2232c14d250e006c0b88ba3002a196428b85091ba21192405c8630e8e005c034814d0ece12ec08c8769049a2684170880b115d21d643d814290e705a472081eb0289202e02a886d10de1dae9fd82888e8f0534034896f0e8e1d264c488b48e8f12dc3b34117822e0532380c25b0ed51b865ac8e8f0e91122e04c83a6890b32ac00b43c18a86122a114cd31110505360a6806904521e9443084c30782007c65580170d8605bc0e68e792ace1212270ca0510e912167478b591a010f06034814d04521e942618861090a1d9c3e193a302d20f0436184e08bab102c556453f953a3a442e643c193120f0497d448580d2053411493430f4a130c4308989090a25bc00a84e984f231aa242c7a50986262400e8019090a09e415388c910c6475c42744c38ad61d9a114c86104510aae57293f70b9908a60a682ab10c608a40b781cd2ace4eca114c14d04520aac43180170baa4eca155c06904520534155879f0a7e13a42ea867102de130c04985191fba4c343e8453f80d20aac3cf8229029a13a429f85d5a33a0abc3ec864f1186162a29fc6c30ce113a603482ab0f3e4eca242c6e526be1d9a155c2ab04520534034848509d21b943b3898928824d7a274c485055601a40a6816f09c30734261896f0a323f7474783c68987072c0e69160890b0aac114814d00d21d9c24280990dc209e44c48c6b26bd12160348229029a19c40b781cd074f530c1e642ab80d208a40a686c30ece26241d383c110c60aaa1e0c2af0fb231ac28c8044874f1b0c26d801512dd0aae0348229029a1b0c4c4867104f255dc59242a785fe1da213cc3030ed108a64308069029a15ac6f19517013a026c11482e104b210dc153422980d205342b58de30ece15a435f809d013621c41148e8314424c342a293190f725092114c6cf0d7e027404d880b011e1ee473b9319030b3d1c74782b5255d05360a68069030a08a43d288c90b1a06ec42a884d05b609e2153d46f1c7508a60c2814d04520a9c328856121890a9e0c2814d10c2218c38093e8854312ec74b4229829a218403481850e0206ec2618650830b053403482290f4a275c0c2801f1956005c112c16f1ee506160a6806904521e944eb818512de089415382a10e8e118c15542a18f4a0264150898907890aae0348cc904510a9e03482290f4a05344eb8185124a25bc11288c905b2493c42742298452007c0a68861054e01a443194131ee605bcaba82ab0f5a1eac11680790b32264c86242ab803e3dcc0b78017055621844c483c5003e2d6428e86510cb219fc0b783a6845305341538069030a08a4171d35f1d2d08a611483c100d21eac3d68055029a21ac438887325d212141718e41273a4e52171d40b0b160b8a242c48509c2502a1e0c0690f5605344308b590b320f3c15390c50cb60f02270c36d2a9205bc098448588420b8e0df867084530a9c0a6886100d21d9c0c28045124a118c32d94470e8e08a43b4806884530a8417f825110c6202c11482e3079e0f064438b24854f053403482a707821eac74f949110d621c497481bf002e55d416f919c87830a9c158814d10c201a4a488075078226240b78b8b07950f0667285d505be55d2153c069054e1eac3cf814d10c21384a488599090a13a45d183c1002a493c8ce44e989d22892242d49100ea218404c848518a2024c8a081bf01ce21ac3128720854f0534430806909c25244153898928c217544b787fd09d3146451042a7829a524403a82a9090a024c5c583c0830b))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b923acc48d007a10ac1a9897308ea0b9469180e91e3a1d645b7849f14120e3c1e8832d1f0a473c4784a098b3e02cc80680950b82119c5044b6f9a4603a401e835305ca2c641c783d1065a28447c2834b14e6403477688f1151a15dc2ae91288eb3348c074803d06a625cc1728aff2892127c1c783d119720d2c8e78eed201a544c0d488f0855725cc155906915c226f44ff8add0a7f361c1c783d1065a333c7c2834b01ae4dec3928cc28513023c3688b37032e1a4c23a81db12e64fcc55b89b513ee2afc55d8ab3051217446c3849d10ca2ae439294051de248fc66380bf0e25094612886930da20b94047847503b625cc115853f13aa2b9458c8aa929fa127c24e838506664e9229fc6930da20b94047847503b625cc115853f15c22b7454e838507fe30e43ac92ce8a7f00f434986d105ca023c23a81db12e608ac61284870a7e27e624f849d2086348c6ef838f07a2473c1a58f850dc34034478453f8d26361c6918c2505ca2a941c283ff066630e407c80fb09f700f41e89245205246dc66f8f50890f00f457f8aa1093e127482142518d261b44172808f08ea076c4b9822b055641a429f8ae1137a27fc56e838507fe0ccc4fc8c3906ba361c11f833307fe0e141e880d106963e1492280b51ea2235440a875c84574fcc4da8abb15662a642e685d101f203ec5e5872d066a48fa0cbc6d1166e065c0478251091a38cc368822a84a31b5c36a86d10ece3af469841978da22cdc349819711a622c41838771091a07aa0cbc4870da22ca4047847515822cdc36a84fb04b61dc40cb8b1104a23b6c549425184b61dc42468251160913ee3688ae70b3e11d4560869309f509468c582511e161ebc58885839b3e2b5227dcae7155617341ff848d0ee253841178f1b1525121e04786d1166e11d434984fb157e0aac246877120a608bca7e8aa9070a121a27dc08f0da22cdc23a869309f610ac1838771091a41a4144853f0dc22b7227dc08f0da22cdc23a86d5116213ec56e8ab30dc22a7412d85828dc31b4436a838507fe30e411785838ee21da40cb848d15be367c56382b78f5e0ada27dc08f0d2641a424693870ee10c265408f0122dd065e3fc929b26c212f2047c08f032e01a48469468832f023c368819700e60c242c181db0dc2201c5598ae11172373c54e8ddf07a20ffc8e7949314d62a3c0278ccf200e0c8427d46e18b061b8438b49258cda361c90588fd07d2331a370c1970da2160c0ed808f166e0b9434988b90b3e373c4e88a4f162e2af45538d2307fe03e492d458396461b445718693011e209c3688b370b3e0c2426382e520d2348c864897316021b8433692610dea1bdc74b854f0b0606a45b746e1811e39ec59246299b622b3c271c78f16150c2659186930da24eb40cbc6d50da21b5c04781970f3a1d9c4c48b95091a2cdc115c69303d741a44034197811e1b540cb8f1f195624940f5822b157a2c345ba8b22856f2b9c5aa8a84845732ac19082510c9e08ac7b882911cde0eac271842b1dc60adc428422b93fa08ac18482df115a213a144cb3727e6173455941eb803a109c0b88b950dc2162a0cbc08f23be2e140cb842b172a1c5a0cbc3a90512015436886290dae1b5494681eb031e065c03b819b2662195c6698ea6970b109c5ca8866811f023c4318b21011e02840348b0d157a2e142ce8a8e970b0c641e8838b143a110c59283fd2441203655b85ed156516763d6918a89d316ac42e83851be64e92109c49d01f603e49708bcb0fc2084c39f408f9646023c59041199ebe2dfc8df86f4811f023c08c877d162d046634986d1166e023c08c82e516022b8c58b92cd071e21942cf8b01142627445c28b250dea482c80f8d6f20dd0a2e185939682332cdc59e80f785ca2c844b989d114262c045718b0d162e4b342cf90691a46501424f8ef1093a331c4d680f7222a235a047cb230232023c36886d70daa0a2c94d81d5101a22c2145c693166e25cc58082e513a2284c5718b0d157a333c2cf92cd20d20e3c1e8832d042a08747788cc716fe3e141a58b4f01ae2e7208cc4271162234c4328b23084e023c36a81190ee60a2c274892482332c8434986d1166e25cc0478119160219ac5098ae3161a167c2e6848d0b3a2a3c327c7af1c9516761c7821b063200c413885bb045e51fc3a04119884e22c446986d1166e4fac233869316021bd42b7859d111a193a047c6d10d26023c08c93ad03b5046636886930232196c59b8f2116011dae5698cc1161d046636a86d1011e1a4c08c88d31162373c1fe8307284e1dc425e84630cae053c6288b232a0232d46358881245904665d988650da2462c02a86d70c521da45db825b003a04641d4876a976721943e682510ee20b562468808856f0b5415b408f884e1b4434988b111a6167404793e48c9738d45678795163116765c8864b1765023e04784271162234c13c88910789023e2138e77084e22c42ce9051011e193e67385490c9e22442c54ce7a626339a828c427111a22c23a4c099013a1d2243cc37510f138ee4218e3a9fa704b45134fc584a64bfa757ceaf0cb13e6621488b49ee30944798c04f05213c7e3d380729e3b10ac12a837484130e7c02782089e270ea40a34ee3864253ba76fc79115213b76589901d15293b2604d85171a593b161d5828e9d5f159c2318f729d472cac1ee8abe9b03) (ReplayFast.packedGroup 6 0x23c457828901320274492c88d29a90a263a388b5115e0c14144940c8e8f02643a380948b3722bc182938483d72adc55c8d9f1561023e0468dad0da207ac046859b013202745808abd286e2a9c19983ff06ba03a45f785e3011e12fc30e8fb714e9023e00e808e8b3707ac3688099013a023445a83070b362eec5f7848d0966219440448758f1234920f5c0f715c5065e2138e2481ef171c0cb80f703b611d459140f78b8e065c07b8b37011a18cc3688dad1f8e07ac370d0b3156e2a8419983ff1fd907ae2cf85c705ca296c4ee8a1f160e2b0c5568333070a0ffc6f7835d045646f411f80f9179607ac34e88fd11ee1b8448c8cc7101b06bc1e946d1811a4a1a350cb1709f71ddc586448795fe1df458142838ba60d5c3b0422b8d4247720cbc0f70b8e023447992870e2e22d41838099013a1d246058d3081ef02345d88865032e171c07b81db0b3e2cdc172808d114218cc59e8c25219236b4141822b14a62c6455f8aa9070a0ccc6f7848707b21732115c63305ca171c59b819701ee076c59e808d1b5a21fc11544878d3a0ffc82180090da10b0e612880d169d0a0e2cf90c9184a2bfc5218ab715fa121c39285cd1a6e2f647c7422b984a13ec141822b0586029451791ef14650b0e34e86a1071e377c2cf90c9184a171c8a98b4f1f02333ca1582c315463d4411f8dee8457167c86485c72a0a17344fc822a85070e3c2cf90c9184a290c55b8afd1542121c3928f8107fe1d74141883990562d1227dc38f1bbe167c5258aff15762a941ff8def23f63e043e286d109f6173207bc4751646219423a859f0b8e065c59b82e5167a4f2c61290c901ee2c5c5ec85918b3e293c5808b21161a1a84a158b4e89d3023445a40f78b8e03da208ce8927050f6624e849f09d22ebc2e841978b8e023445a830701324a1c2cd8305115e2ec459b81970b2210445608b2910720f6459148398d3a1a841728a1b14ae2d3c04e85c7060e4c74588842b15560ff404c809510ea3a345498381143627642cf8ef11019104634e86a1013a171c183931d0b3e10ac1fe82e50c66104405986d115522a644f989b1145e2a8c5a78ef1071e20368de86d68da31a74350859f070a309486491bd025223dc5a788fd1232056c368833318720f4c3708cc687a70f4c22182bb07611b86032866b1f7a07c466746d782523ebc5bf83d308851b4655f8ab90f123bc436e8b7f05861f8439f4411813a171c183931d0b3e10ac1fe875105ca026404a8771131207bc43a848d0ee6131c7468d37007224ec3688a99145e2a8c2088b4f1de246ec36ac3d316fd1b4601c859f070a03e407991bd0252022c5a78901126223b402586d1187209149a88f5f1f791b460948ab915023bc49a88b7e8b37007404787708b23171c0468b370b3e22d41838d410ee1065e2cf85c7011a22d42158305060e0ff44578bb1250e2cdc5828aa1156e2c0c199838506ba03ec3b8848d0b9a065c58083d98fa60a26972889307b1065e0469287116a0c1c3b88a43140e0c143a882e50132027445089890ee6023c25e8e8d16022a243e983190fb620e467c8836811f118c696408d8daa1b5c04689d70262005400b8045011e1dc4034408f8dae1b54046801713ae005417586d1267e1a4c6ed808f051235344f381971baa3f6496a4197945217b400b8015008a258c4a480350b3e00fc2df92611a4627c4834900d1b0e1bd490584671f5a3a5c4cb849f0ade13e43b980730042065c77b847b047a3cba144c08d0daa1b5c0478a291bb6005c4eb801512c6252401a82eb0da24cfc349828906a6375496a8119865a17b4870838f07a23e0c8e7834b1a4641a406b849f11e203f4200890b248a0462144c87f0daa1b5c368933f0bda005c4eb801512c6252401a859f0d2645ec144837f065650b469180f910ca3ecc2c842898daa1b5c368933f0bda005c4eb801512c6252401a859f0d26348c83488650b2250b40cb421390ca16420cbc0f9093e127407d8b530efa17b42cf87251de2084c40b9198811f023436b86d50ce10236368808f08ea065c0348289116222dc2cd808d0e96203450287ab04f256743e9459b80d20a24458825b10d61da2046c59b0d261b440478475032e01a41449469116222dc370808d2a8e32da046c0690b3a42cc0464759807223c2046caa1011a2a22370cab7156654c483c8abf0ece1eac6a98ab08b37023c0cb8289116222dc368869315d241e41448069116222dc2ce84751bc635b2144c0690dae1b543688307060a26243b887d90f563efa128c59f10be1cb483490e71a45065e3688251100e1a4c36882e5011e11d459b819703b6094436a86d70512166c1a98fc70dc207ac01e848d093e348c0748f1d12e628243ac835305ca0e3c7938f8511e11d6678e842b160e469c3ed9369246e0dd2370cab72a62358451989f703d6127c6868d2324161b822cdc807104e0b942cd8fc703d600f424f849d184a25cc3ac459b956e27dc5198abb158654c40f5849f092e498490586f511ce3a5c2cd4289966e0b944698dcf1b1a07ac01e8807093e1274612897305121d66821853f955a0aae5c38cb68513309455b8abf158654c46c3926124161bd474b906f124a429a128c08f1c66065c1288865167909463688197166e0a2404782510d2611d436881db12e60b94155803d0eb22b844de8add0a7e)) (q (ReplayFast.packedGroup 6 0xf441d841158a7e04640468115115e1bac2b38bef0bc203a408691d0822b14fc08c809b011e04542178e24822b045429f809b0232023416a83db095e4b8c5d1888f29450f6e31883da85ab14fc08c82d50c3a43e216ac119154e104c1fe82d517de0f060748db885ab02345d882d4822b14fc08c910b09762fbc1b58119011a14fc25d8bef1d96026c047862b078204544478ba2878312ec2f08bef1762026c083861d07821f343b3465388ce171229fc53f0f0e02340478119056e1b845c788b507fa4eac0e481c517de195425f865b0ca616d62da8cb71ae51f16305860314dd1e1e29f808d011e046415b86e1171e22d45c383fd039206fc0e288f31ece178c32c86550c621444348819f107e47fc11792408dc30464046808f056e2e142094653821646e20f5c1eb157d14fe0468119011e0adc20981c9038a3abc5f744139c4a046215bc0150f0d046604681190ca60adc58281db115e14fc28b8e831f92104c3ec87db165228d43b8848d09622b54370923d165d1b866cf86e08a7f0464329808d056e076c45a83fd15822c1459b808f170e2aac199853f27b62cba29fcb87116a53040e283fd1582196428086e115560ccc573859f284e48d43e2853e8dc321fc985453f87a20d241a58a57143627647788edb1526131410e82150b46196c6638bf111ae45dc1268c9508b913166e085bc8827145c3ec8fc91d5a28d43b442b7811a046432982b72006145c7e487d925a2006c76442b7811a023c08c89a3056d0f86854841307c10ade15b8653166e18cc40384c51f8e1b845838ac3155a0e1429f49a3856e194c45a93ab280e10b44d1480d902e282229fc59f184a14fc50282e704560ccc1ff8def025246f41ae8241047e2d3c07c8915101a3f02262c2b70ca60464047808d116a22bc1fe93ab11a613143b4822f107d264e19993da907f377c1c791692166273a262c7a70f5220fc25e87d30ee2081e103825c856f046415b808d0a2e418c45742b7898a023404782b7268e4cfa15bc865098a2b7c04681190ca62b7454e8bb115ca0adc5708725259e2aca15bcab3066622d49d583851bde08bc3b88769056e12f2274cccf1575131608c865309d202340478b8701622ec445a93ab13ae501c21684c5002a28a4696886505d600544c9898d082236f44cb4b87916a10b433844e989d202340478653085e2e16457888f24b90f4e199835d01f2237c2c8891902b60f4a5bac2e11f3253025b4c353084a400c6728dd48ca7194c08c808d16d2363c4794b6989d210a4329808f05d610a48598d4c8ce72dcc34846538232023c046865305c219cc7cc933e85c30b84457465386a610948018e751e1237545c8851102de194a339c865011a3e6408c808f116a22bc33982e10b3e023c7dc907722f519ce7cc80c714520b8628b8b6909e2224c33940c7916a10a445786710a2e0b847e480c696df0ccc55e48479ae22c322c8c8f5198e237442380f922050ee60ad83b8823304645e742c3954e06465f48abc82332c8c046811917622c8208ccae305862dbc5ba8b1706a6023404781910a962c0455e8a4f166e30943be8875071e0f4408c8865104e4f2c8c185908323064445a4b7596de023492342d1866248fa15ac2d105692dbe1618ae3154e0cac43293cb247d0b9e24f82e696bb435c6128837106a46fc7d74a0984824662161c08d17620b0c59049d7885a501c9b7940885872c8c43282c28e93094c78542c3871e0b0c3a4808f13ae520455e8b0d1db628445478a7504a64d8a502c03d007245e44ff49f981fa048a4ebc749011a22d41fe8abd166e04a42a58b0113a2284c5718b0d199e46f410a832d1f0a49145a283111ea1211e47e88d701f2048a161c865011a2ec459082c316450b9e34e906885871d240468bb1011a18ac04782c3157a0f44abc87af071e377c4238abd154e0b9c6678b451872013c105830b256121d601e8039101334dc4ff47b9863a2a8a161caa72902069416183ff15790b0e59b84e716020e3c805812915c62af44048b0d15a2167c5a284931de20c441614749811a491c432808d17622c845918875011a2ec427484290e921ee455383fd15c6167c59b838f192e2c0411590c9259a0cacabc8a8f1f4a0d6c1f1823520dd21d60468bb116422c8c27484290e921ee459b808f161a0e3c1fe93bd0a962b8cabc8aa7151e46f48fd83e30656294473289ac8f73023c3d789a08e9302345d8874905aa1d9a3a4c08f011a2ec427487cd0e92195432d93eb1bce2c323a4c42902e21d241e0c8af0782025c12687710ace1bae447865087831bac1e087b88e9310a4a0a935c8e8f1b445948edf161d1b467528fdb1525166e2738b29161e1e3c56944e790ea340456a44df95aa11dc58840f796ba2bf2047c08f00d202340508099116a22bc215886b1a09023e0478d5f011e023407b8ae709be166c71244df811e2c8a144c603156d023e14489d701ee023c4038e2528ce0234368808f0512275c07b88071c4a22bc3a48fc701620c0404c809d20b6137c8d387db29fe1f4442887472066305406594c489bf3894457874901624eac180830707fa36b404e8aad1626476419987250eee0e141ae80e917de178c25f84e709be0a44662932e93cf0ccc38b47498e9220fca0649d7811a023c479471787ae4cea144c6d10e2e023e04686d11762) (ReplayFast.packedGroup 6 0x1c94395872d196e19d41a482cb0b05069e00c92dc82a7023c0638153032301cc3608dad0232069c08982b682a701cc360808f018e22ec065819105aa0f4c196838f10ea0f5c03986c11b5a1ba44508633196e42a42db92a30cb61bfc25f81a502a626f41f0891312120d2c1a480d7243a056c80d4153a152167c2f88c9702a512fe8548875002a005c99f89490b3e17c40a9c15307c10f4e03986c11b5a04643748a2915c2167c19681a5149627341eb885f234e42a43c385b70fba2dfc47a891d124e13a41c78fab03ee087c0f082652a1d0b5603986c1117636b49bc8d4c83f30c5c1658836835f46fc3158834832336b49bc92d4823322d42158b86819701cc360847516d1031e03988bb1182023c06382d50196064459540cb80e6230445d80c70d8218cc08c81a71afa14640d78aad153207e465b91a70cb61f6c32a94d5019627a20fcc0730d82070ca6241af80e6230445d80c70c6604640d3832b070a03a41ae83fd1c49069e03986c118862fbc30a870d0dfe12fa08cc6e911420f4c08c8a9d15322a944f989b1145e3a442f883d721520f842db8ddf02a725c4484891310be1cac39688d7203606bc80081531fd104660d383330231069e1c2811907ae0ffc8548def19da2cd41d983b503f202f40d34119936a27dc5198ab302322aea1e9caad163a2ba40938a5b13ba287c561877d0b3e0ffc1c28333237a45a41ae8241047e03ec07c8bcb20d244147f1817f176a0f4c315c5310a6651c216ac08f00e6230445d80c70d8222d41fe82d5157e2cac4c98aa885ab023c03988c11176031c36088b507fa0b5431586e100e6230445d80c71bbe18ac03986c1116a0ff49ed80730d8218ac1c288b507fa0d740748c430c323eac533462b80e61b0445a83fd11762ab45618385066633b40748c430e1a19540a78c5085ab023c03988c11176031c36088b527560ff437482d50c561b8654c8ddf27b518ae03986e9011e22ec46080c70d8222d41fe93ab05aa0cac03986c1116a0ff431593db156518ae1c280730d8222d49d583fd0dd2167c2f8862b06b62e7c07d822f27b643240948771263a3ccc9038769091a12f43b985cd0f5e05fc29f8a8085ab2ab4574812714b6287c56183850b3e0ccc5cc916919da46f411780fb0ee21da424684bd0b9a1ebc54a853f1fc6154489440c780e61b0423a80c710922e3c6a680191dd60054514917b12c6252401a8021008a2fbc08c933e858746fc2c04119a3fa0462047cb23011e0a0e4df8072832f01cc360871682331df41c287870505023e161808f05aa065c0a78119157a38941fe93fe823301cc0cb86c102e205bc15b86e102322a9c2b38e252a7e0ff438683c18782178a3eac0730d8243e480246e180e61b0492342d580e6230416186c105aa27445278b21157a37dca1085b70f0e0f8485488f51226249c3ea86e1151d1f563988abd0c6609946cb921d043d1b867c388b488cb05fc6ff883485ab0b0c2328b17071e2b8c03988c116421df45278a1313a21b048fe87870506491c55342838b6e17c42cf88f505aa309c42d849d050511969fe846500e61b0492388c1058627445098a4f16422a9c571943700e61b0445a83fd237a167c2a586e90dc21e1e3f191e28dc3486c5bf891d0dc11bae8928dcc8dc304a431580fb01e63ebc339c1e1089118ae2e9905d06c1119604784652901160e1e88f812875158e03986c1116a0ff4561874920522a5229fc319046a420c224408f80e61b0404788ae88af1f6c44242c3964a4e4c039408f811e2c8a0cbc0730d821954757870d0bc1023e03986c11b5a01cc45d88c1011e2c940c889d1149e0b0a0c8cabf29fa01cc3608abf13ce2aa2047c197011d046603986c117de451c2f0408f80e61b046d68b2300e622ec4608119032226f451d8ab315ca023c5744191964a2a9c64b8a4f03222c8216ac59f0be248fc395872d0b22021c22b4119884e4704039408f97d22a72046c59f06fe4c0c9668ef105ce08ac5c0407380e6218c039808d00d20b5445788b517720464050808f070e45446b3853f0caa178c2b188770ed114fe03980a1011e023403482d5116a04645dc838722a214fc3d587690caa158e7a3930d146a1f4a1c3c387170d14fe039808d00d20b5445780a1116a4eac29f84bd10d61d9a16ac07310c60b5229fc0a10c550b5604682d5115d104e720814687b733cc53d43b188c612f2170c7ad18b90b5608c8073117a0284140411990c201ce03982d515822c147ce807305aa2c1408c808d10fe0f6c5d88b290dc2145c96f848d095e160c98542d580e6023c04683b105aa0f6c1708e5685ab0ec40398119011e0f6c72b85171836400c69a8bbd02d205c41e182d513850f6e0398b22876301cc047808d16ea2c8a0f5c80510a10456a4d8c5080e7023429f811900e604540f58c1b16d63b240b3867283d701cc08a808d023238941fe8abd18f62c92039c08d248e045429f808d03d601cc170cffd11e501ce08c81eb00e62fbc0748e2507fa36e455341858f3a1d9a039c1150a7e0464047808d095e159c25d84b50ac623cc328865900e63d1c6528169030a200c3a7885104460c9216acd0f16f107ae08a8866830b023c0468097030a2e8a08ac8650a7e04640468bb1022a145c62c8c1b16d6400c17092df029e224c1fe848d095e1f5414c81eb065a))) (q (q (ReplayFast.packedGroup 6 0x3bac67684c1132933b60398eff19cb21c499f886102323532650c017002a00646508dd512fe3b6ca3a415582aa50e2650c671145208a417588bf0472401c1fe88b092df0d7c1b08337066a4f223dbc6a9191908a6114828d8ce228a2114cca1132e1ba45ef801700320054022803f04520a344b780731dfe32844cb865d0c4e2654438933f0b4e3d0a114cca1132e1edc3a8896f00e61ba45ef88ff0032005c00a8e93045125be6508997002e005400c8bdf00424d4c4b78a29102633924b7c7ab12dd3396438933f19fe4d4a650c017002a00645ef80210afe21c499f8f5312fa01cc9a9869f2afd21c665088711942185c1758017003200545ef802125f601a477f865d10c235346b894749943005ca194bdf99422f7c8bd933f002e006400a8045007e33944cb8ce705d613942cf8ced0c4e26546df935300e633cc77f4ced802e006400a8045007e33944cb87bd19d9328667289970f7a005c00c8015008a00fc6504cf38d2a347a672c0170032005467287a500d23bfc431898d23d2168423b84e522fd339600b8019002a218c4c6847709ca339477f85a110c245fc6a64ce5802e006400a804502621db40344ca18c3633b25efc017003200546728bdf074232844ca80dd071a011401f8cf3267e21cc0348cf719ce186c37185e099ef4a144cb8d3328e933ce00b8019002a32844ca804527ea005c00c801500d23bfc679866323d133ce06e84e51a19339e3108cf299cb32844ca838d0032005c00a8873117a35dc4bf8a6111fd328600c8017002a0e8ca6c44e58bd6005c00c8015007e339c99f85f3132a139400b8015003200fc02285eb19ca339c99f85ed05d617bc4cb8cf3004217cc4ca8ca106ee0e8c1d2917b250a0c6467b87b70f562634514821b047209c267bcce5002e006400a8ce7267e00fc02285eb0bde33b44cb4cf38f7a44d2673c0190bd6005400b8e1899cb005c00a80190bd63864a2b94c089ef165427b4ca18bd6005c00c8015008a00fc3b98ca11452339ca6087830efa3392673cce7132e17ac00b8019002a011401f877319db218c69e4ce7994228a43bc9474994300540988017003201146504ce5834e265c27e85950c060baa411c6f50dee208c5a7857d122a24d40bd85030c7d337e3fe92748c0b006400b8015115230b43498605267d334e66a94a9299e112a5dbcbb7160d332e24b8dae987b185461e4baf81f22ebc3b18761102e3db2662c66d1665330e5b5908715f130568b48ac306662ab2083d483182a4d2a020c10b020e12140204cb993860a9c6fa4cb58bbe1d9a06dc0db0b7d32c634c8d54995721741ca834a992b4a5404d8ed303371c64390819b03d131f6195885f1b720d6c2d785ad221d31ee51f807314bd20c62d0826b110616f416681890a62331c0338951130e31ec41883410dca217a418c009017220c263dc5a10b7a14c423b87ea98d7002405b932d1fe2155c2814c518d3e1a545578073153d30562cb807906491b56593807315e50f561ea86d498172ccc34c8af897e31d9c5f7d2c30fa12f3e72289e2977b117c3b34bb7955a2ccc6e48af89767167c56e4b9d9f6a01cc25f4b91a51e2ab25c7c4bd266a2e1e04e934a970b3ec492694da96f330e4a45836096eb3a7456d4b6b95ae11dc5894b698b262132504c40b153d279e5358d2715b9275e9268c3893870a9c42a49bf8d92484a4d1d4d31665125611c8495102a1d8a4c9d12b1b560f1a479caaf0e5e2cca449cabf157236bc55d488f81e617e492a4877a2ee21ae3ef8cca9093037430485c0907f124424a8b50900f113c25048059aea2be432e8b068fab3cdc1b8836f0d921b140ea4717865637b2386c85f222a0d4419888d707ca331a372d1770fd51b860dd851c8dbf28d43ec46c18396160a34ec8e712b6167c69085cd11e20024251462b895a11fc27c45838dbe01cc37244e98be213a22b1c073005911d625f84750b7d13a62e084bf8b42167c56d43d38d2a0f4a23acd750cba2be2055c395066202aa1e9c5f11bf64e3437a84671cd90e1e19282fd06020f1216ac5e302160ada147c28310fa218c4308b1516660a3c4648b6516590a3e0a68ac510c23fec599428387420a0c0a68aaf06560e9453e8cb115890a0e57d8861241a2cca0cbc09f0b810646122892d1262337404585a90d3a12642e6415380e62ad208cc6631a5104163018b00819706ac0d4835c8163075c63e8cd4811f4b2c58a4073811e218c039808f01421b0403493f910c22ee4140408f811e02c408c80cb158201cc9c98105165d046614180b100e622ec0a9808f0d82065c08c819103b5065e05880731176054c5608aab06660ffc0cb8b2e82a702c404784751cad031e3fb8e99109d02c6141808f00e6230445d80c7019602c455f8b2b020b04148d340b1811e031c0588b63020b1f6c74140b180e60274065809b200610bc28b88bb1182041405887d50e1a54fa058c0cb00e622ec1c78ac3065a01cc45d88c1013a032c04d86c1200610bc0828b1d15d202c456183fd0efa287c1e890f106920d2c8148b45248a29ec10580d7152a0c2c46a839f052e0a3c027822f19ee2b5a082c0cb013a01cc3608563070d032e28b80730d822ef4a4886592ae60412063c0731176230404786c1018e032c08c819102a62b9455f8b2b16320e3c19683d713aa285c5298885247e) (ReplayFast.packedGroup 6 0x46f486781e1198e0c4c224422980464d4c454869317be005c00c8015022e530401092850f0a13940119353114e08a43ad885d10b60d8430282eb103e2fd40d38c3311521d440228963007e252401a92590d6634dc4be8b4f11ee02fc0168935121e2e9c07e8397132e165427c934b08ce231ca38845d1a9a19d42824397808e134a114c1172982216c01092850f0a008c9a987610032005400b8c331152258c4a48035072e4cfc24e86b304510e5e01189a526a50d8608b94c100424a141cc878509ca008c9a98017003200540228963129200d4775823908164c3c1b0919b10b6217419b8c8708da229c3b086930b9606dc40f933f169e23dc2f38cdd121e124422780ff132e185417585bd072e0c4c7af4495822e53042db8021250a0e4c00c8017002a258c01a897f1d0a1014815950888db31bc40e855b0ec508a642d832f066223745d38901103e1d7a011c019002e0054114898d0e4a045ca608021250a1e141c9802313d908a600c8017002a47b40398eff0cc608a400b8019002a01cc77f84e5022e530401092850f0a09ac10881890cc6220c166894912c616842de853111f226146638caf122623d44a78731075e37548cb845108f61fac24a850285b7205c41142298032005400b957a84270b6c1934021822e53042728557070a00849a980731dfe11b432e82eb0cca19842d0821304ca006400b801512c6252401a8023200e36e492288f5124e08a41a685c103e2087c04f847701f2265c438933e845300849a980731dfe11b43328019002e00544a489630cc2084c08b94c10aae0e14011924516fe250448e8db90cc6277c32e82eb1176196c13280dd0b760fd42228449079e0d1c724889f063621943ed82290e8626322abc02126a601cc77f85a1022e530410982650032005c00a80351baa25fc1c7802307a2217c470834b248a19c406b8bfc88db00849a980731dfe168408b94c10426139400c8017002a258c4a48035047611b46ea897f071e008c1e885bf01be217c26285bd11c2491431e845303ee148ca1d446d80424d4c00c8017002a008c146802126a6045ca608385047601cc77f85a10426139400c8017002a258c4a480351efe16f442f863d08a61cb439292450a4621e4a1d423b80424d4c0398eff0b42045ca60821309ca006400b8015007e3bac11d89e91baa25fc1c7802307a2473c2df8995019e0e7c8be81428477005c00c8015196e277c010935300e63bfc2d081172982084c272896312920d4c1c285bf0b7a08ec4bf842f17260ccc61c81b7016a217c338845314522d4c3538697267e30fc175423b822e5304272838500424d4c0398eff0b4216fc10983af08da11142218183035a08ec92180d0847700849a980731dfe168408b94c109ca16f41c282130032005c00a8963129200d42ab823b198e23d448988fd232e39242288c268aaf00849a980731dfe168400c8017002a258c4a486a70aae1a5c99f919705d6246443888e508e6265a236c3af07c61394010935300e63bfc2d0811729820e142df81890b7a084c00c8017002a258c4a4803510f211cc11d89970d4e1a5c99f887105d508ee2d085bd08da148c3229197016e06cc48b891511ba2d3c613823b06b521e62df81890b7a258c4a48035198e008c8038f9510be07f422988d6842700849a980731dfe084c9068d4c8427045ca60802126a621e46ea838518fa4cfc1fe8c3f09ca01cc00c8017002a008c1758eff129200d47bf865d042610ec21c86f70dfa1a4c6699257034d084e010935300e63bfc2d08117298221e46ea838518fa4cfc1fe8c3f09ca0bac32e85bf0032005c00a802312c600d4262821290f30ff4775813110f131f60109353002e006400a8c7d12fe37542038409051a00849a98dd50032005c00a8023022e53041c780731dfe169c2728963129200d442f872b0e5a2f345a78cdd194303e493c4c7d87fa3bac098837522b52ff646a8a288043006400b80151dd604c4650802097a714cc9648cc68edb169c3548ee51b061732010c019002e005401a894912c6045ca6080211a9a16be1c7873280433bac00c8017026200542d789e917ca005c00a80190eda008402281310ee22fd4514476d8b5e3bac00c8017026200546728bfd05d6045ca6088a10eda52043f9838f19da3bfc92c8bd28b5f2ff417581172982228400c8017002a258c4a48035070a102c3388a29290247840d387f30656401c6dc88a7103a1d4c3ab875b19da3bfc63e9259083a30642d78f0299db231c33e802d113e213c1e7926497fb2ff400c8017002a3bac0988c87115233965f289e899430ff4205947297fb1a4c34f8bdf856e4cfa5e9d33f134b22a44c1c693056d0afe1dd8e11057e0a723b6c0170032005402281310f521db2438c01700320054022803f1dd604c430a85e70d264ae45e98a290982323401044c18b2a1f0427e4229822e530400b8019002a011409887730efa1db4514411789824d4c00b801500322f7c0108eeb0262045c4f489a51b160dd208bc871267e13049a9840b022e496477f4117802a005c00c8bdf04520bac4c184c126a6045c627897e93072ff48bd822905d6005c00a8019007e3bac4c18995074a18949fd4983865613049a9887113c64cfa260c22905d601cc77f84c10c4a33944ca44c18032005c00a8ca11306006400b8015007e)) (q (ReplayFast.packedGroup 6 0x1a414087ad1b5201a42ee86170d7a310c15082e28bbb01cc0a688610bb90a0603487ad00e60a0462e862f14fa023c631d13715d518be53a8aa71a562b8a140c86118c60a0403487ad00e6053431786211192165443e876904f62152631c073029a32ca140c073029a218414042a18542318a43bc0d710ed33fe205844299ef299c5588a8100222ae2679c7e522d933b653d8f43160d2e5e53d8aad160e2e5c5614ce5860a414c1d887d899a722c445781cd0b0600fc75f856b1a11298e5318477109133162d08aee996b2a742d38a9e98fb2c545628c599db62a5a61bd185172a373c0d34bfd880a2ad25f8c0cd00892f9645881cd115d2f7e1ea909d19b92e9651989f701152e8e31187228f331cb442f81fb0ec1194e62c8dcf1bba005227cc65309f11b360e6858289b313649d446cb8d961b321acc79906b105463f181508d9b1b3400a41cb8ad6072c00a4a59927e0c3a514d2ad1fb927b6941834d00260d4419883e522a91c363bd88f51f1a4552055c38b04361dec392889d0e824a0c1a6853108e22174386406b8c1603741ca87e1015617045ee885d00d502ae06e839500261cec0558351031a45524f4c1bf037a0dd24efc775102a4dd441a49a58e4a1ca41224035813600d2237ccdd08de2dfa4d1c7c10c0914ee3e987d90a76146a4cbc8af116237a40e68014932b0f9c93349938842422a3c6c3190f1a09c24c6c09b013a10d24c1c65d15f525fe3ba940492fb0d0c2e1496395a63784587443787960f140e2843692bf482c37a81590a9a257a0bdcff302f525262148427002923ce36d8014804315fc01048e18fe62bca1b9c32b06e5225637f8ba30089212e4d18b1c908b39044c9484385620f2a278cffd0fe2488c3e187d10fa600549d18a59174613c40cf91408fef1cac79a47f58972179465a85e08bfb427c5738a790bfa2b523e2c60b14ed1c563e294b68a6f4d6c53c860915a9025604a8aee897b44ec4e441e38cc62b6a04bc5e90bc612cc31840958f122bd2049c1cd1ba501160498097012a0052021c043161201143ed87f3166633144414045808a2ccc02193ee808b1ea4022884f06420c8c42687d30fa214d42b0807b002a1da43b38a3525864c4c73c8c36808b47cc55787a91662078c3f987d30fa2477c3b48767037608bc1268463008a005425e8079146a05ac448832b070a35ac1e344bd8f52078c3f987d30fa21da43b3824d23be06ec00a84bd045e47cc5578b31070a01eca2f8df1158912f6231804500ee01d40af92c3146a1a0c44a8ba483c7010c46641438fea214429a87d080871ea459881430086078c3fa859310a1078e5988143118e010c59987a923be12f43ed8b41118e1ea402191df097a1f6c3fb8d0f0ece14dc00a951d03c514de47081e302c7058c32b44bd90a21c3c383858d002a38f45f841e39666043e9508afa808747cc55788c70f52212c42183230642010c3858715021e01ec0f181e7002a29f46548e8315d62bec2d385ff01e63612087c3210f521da43b3827d0fa214dc28781bb09fe005425e81bd0bc5010e1908323108a01ec0218e730029010e3d4876901360c8c42293a315f601ec190830b23e62abc1c28b330f52093413e8ed10fa22b1429c85370a1e010c0b58767021e17ac38d84ff1d9e12f2087c043013623cc08780cd019e0842479c48d15d612f42d384ff0c4644bc2e9484586461ea403b884512c61f42422c321002a3a0c03b87a917e1050e8f98aaf0f522cc44a4830b06460c841c2857100f6050c00a84370b1a21343ed87f316663b44562884511e6130c38f48f383ce4d049ca83c6908b2d0459941438f52050c3b445718fea2da20a1d1f312920c8419187a9049a09ec13e81430fe61a143e987d1109a227c51a85352625050e5988aaf070a08bc599897d0fb6343c42281e3028615c4575865b1d9e1c7a0a1caaf11e6338406780e901e6050c53e497d8fa2213429a896292931ea4598884f1ca621542c691df002a25243fb87d912c723843b349498f5221542c6884f0fb6343c2ca87f1162a1fcc8ef801515b21fdc8f98aaf0ed22ccc1178a3502c20e14660885b110a0d6c1e7913c91c34ab4961406b831a01aa444c66315f521e63318af690e33b3c2f448238d522be2307c4b11d79149e2958dcc88b717442e680fd010e128a160c3b5076618f444481ff08b6149c16081508c0b3cc476244c195660ccc54e425d8c46013c2604203840609722abc42b085a3f1400a44e5809e3cdc0868d490382391a236c073060a50343ec87fb25850e5e01c803b19c227ca1b0c8a505f222a2175c5f70ded0af600a86cb115d0a362d086a91fa108a6415844a834f10b400a4131a16e2a1a08bcd0315bd00fe7fa88b0806b027421b402d9df21d7a010c1df0c1e1bf200cc2bd20522d141889013127a24e447189270e4e087a00ac28d0032005c00a8eeb02620d844f48be50041008e74b85bc8043008c9a988a9114e08a44c1933f00421d5491f40218ea2008c08b8015002e0064a60935317ea22a44538c330c0a08a44c1933f24b225f4016881f12c600d43598b4f05d6069c01f89490042265c2ca92950c4648fc69b89950e5a1cac0768cdc8043008c9a9811729820084942878509ca229c40f8c330032005c00a803512c622a45fa860513064cfc35988f7124223f44a483970732) (ReplayFast.packedGroup 6 0x51f400b8687160e1fc408d8af915d2169c5958731100a16f46b48e971f5a11ec23a9255201a482c808894a87b31fe400b8af910c62cbc3f88ec103ce05e43ed86e902362ba42d38b2b163a1df452d8a1f13ba1cc40938bcd0f6e2ccc1ec8aad0f02348c4f894c70b9a03a4311849d10962a5467a81a1102e46fc2c087cf12d206d40d487fa9097013c5a447fb96fe0c5c66647cf9a46169c5a788f1129a40342e085bf0cc211ea3c0caad179a169c3be8a5b143e277434986ab16ba205c45a9247169e0ff456183390ba61e64478800902ae02d45ef86610b7d0ce624e875510be0ce419d8cdc87b32ba40938b1d0efa2f342d38a5b143e27741c286ff16ba205c48088ed07b21e0469b875b12dd1e065e685a70b962ebc3958c1887b30e1458e877d024e046c5748a5b13ba348c4f894c70b9a03a40258623091a0f646978a95009e43dc0a2846721bd1bfe35586b781f6348a343caf9160e1a5457445d59816212a283c8a51d6e514a26dc40f1f5d10462088a76893f175459943df93aa285c5298b2b165a104453b8aa925d6423a15ecb0703be29ea12bc1612acd076e6e7842d057906be45f8d5b0852109c15e41a18f0237320cccc8d1639059e59993e7114d005e00780172611058e8c589a0801f01cc3fc87f102c6003c3fe87fb002e513c8a48c5d15862ccca598aad06fe30e41178f0a802f005c3fc800f0fb6565a0b1c0730ff21fc400b800f0fb6066446c888b166502c6a238a28802f02c44318073002e1fe43f8800f1d8205e43ed81630076059c0d08ae9137a2bac51d8ae715c22acc3be8813114a05fc3c390a91e22229a0d0c7db0fe21fe4760817900e6003c00b80b102c600ec0b386e90c66076c2cf85f1192e06845628b3318f62c7c3c390a907c21df45bf897112d2095c0bf86b7036e174ca4c81ae84af41a44f8849f035f1d6c94941a1992e17c42cf803b1852068455d8b1d1496434c3c390a914ba3c4470341a18be2167c6148c9700761df44098bf5191a435c0d78835106e06e417a88fd1202259c663892f0b020c546c984970f32090a0b3c9d514a62cac5968b19157e2b947f0888507be220c884867502ce331a0b1c7f90fe2003c3ed816316563a8c44241679e22381c47e416382c6005c3fc8b1d001e1f6c6c0888482c7218c03987f9001e3b040bc87db02c626d45198ac115862b143be8813114a22143c388370ec6229c16292712225058e43180730fb61fc43fc86330dd2469c5998a1f14b62cbc9f3877d106a22940bf8763114e434c20c890711fa17c48df849721c503362a787628163218c3fe944700e63b043fd87f90fe21af4a8e8655031e232c95240178162033428b8163002e095c3a2876882c703343fe92ac819b02c400d87fd288e003ca9f87d9146a033404d86bf1a59033600f931c81631ff4a2380b1008a1bfc26d85190fb21d1413c40b180e6218c3fe9447001e3b040b386552a3a1a4c35e86c3002a1d143b39047091a02c482c8ec281632bac54e8eb11565003e431800f0d263b040b480730ffa02c435e94470d861afc00a82af0cae14642c58d1513264e9c1e781d502c62cc45758aaf0342011475480cc8343505c10589ae82c7003c0588ec102d21ff4a2386570d26058a058c0b1001e3b043ed888502d20f3c3ed8c3b039a2d0498f819f8b1600520b1c7cf18560f32058c7f90fe2003c7608b2b160e2cbc52d8a1f00e62ccc4ee869302f2180c0cf8163155a0dfc94f81a108160f8c96b8c691ebe02c45a741a186561bdc37a80cb299d058e0b4819f079e210c3498162833f1a4c0b4850703422ab40b1c16318364c7c574865b033e348ca388d6901d2119c56b80cd16b5068652d8a1f00e62ccc4ee81790d0d058e0b48993002a39e421181a1079a1f3c0b14687871e102c19580d1253e401c6348445248a07c40eb8f508a0f559c15881cd0fb215a44cd81d5282e2ab410580d0801f3b040b487fd0a0e003c42145079d8205a45ff87fd0ff222542838045249e1a1a283c8950a2e19640ca817100f6141c0224c9f8b3e17c46144be38cea0f9c7c488fd1b32246c5e981e088ff11fc5f14c518c2a327a5bbc85d133f180c2df480f90b2220c2d8873c8c5f171c37486950c5e4f1a3ebc3ed1cd622123eac10d0fa91c463498f368c5f01cc57a44138e4a37b2208c411196e41ea208c4130822198c83d45df87021cca2eec4251ab510460348af4829b10445968b6307ce1f6c1358af5029a218c55f93dd1d41104e2088b2d14a6285c4ea88611656483457a814d2a6e0b849f08aa8882341ec20893f916411046581841115ca17b4039887f15ea2cac581865f14a6285c4ea883108e91046430841308222cac209807315ea22fc6448b02882704ec5548b2d14a6285c4ea92eb06f21ccc83d4411a7da2c8209dc3a30c3e3cdc5a3813b1d36104209dc61f168e12ec79b81cd027510469af85df08650c9e0e6898884270a5c149899f05fe0c9c10980790fae4b0c20842e383ba1bea0a3c379071a299208acaa118a22a72064c0690f5a167462e8073029a01a43d6828105c60054064886100e6203c0a7811481931eb41d2862516ee1afc0dd880f0ca235f40648711028d0b8e14083a500d21eb4171862503ca1b0c3b38eaf0386104a171c07305020a840a680732a5504565c281148543187c085927e8503)))) (q (q (q (ReplayFast.packedGroup 6 0x21ac23886d10a7e235a368c33101ae0d3229fcac310ca445455c445b90ca2ae44308ac10f1226d451989f710b61c941a68abb01ae094c8bb886b1f161da43d78ab08063219455c886115821e243018a99136a28cc4fb821b0726294429f8ac5026e50b437286d1156600c434f8dbb01ae116c36e91b3185a0d84a5f445b94a20e4c10d8789230e4aec3a087e110d611c4386890312a6116a09bc85910ba04da368c3931572086c3c488270c0626d451989f7285a1b9453386d115623e2c699887717811b961c9821b1aae353c42d806b230d1b46086861d18ce179424688928a7f0e4c5288a99136a28cc4fb8073156a16842918ab705121974a168f4d1f4216f47ca84710a7e2acc1b28abb12fe1c3229fc6951899148e45d837383b6373c36588b286132b0c195886115820e4c13288650da23c0455c89b5146627dc2918a51069a0dcc0c480d706122dc47b58f8b0e520b168bb9155058a09da184cac304ca2194780886115820e4c195834d01ae1b442918189157226d451989f70fc221ac1849177046245543a0452390ca3c044d7452191623fd419388ae899724c4122446f8dba1cfc39e821508dd132626484cb0b790e061c0853e811b17c404644e19f0230c226dc8a109c1000e00186e4891722849da446d86f233fa22cc72513bd00b6392802c87b30d4c4eb436586a63b5219cc60706710b9e1c68994851f01cc14742db8c1a31e214bc5ed05cd05c60b5848a82cb1dd4406404582ca01120afc15f008905ae0b580448223044402240e181c20112071c171008902ce0598044803b00740714175803a05d20bbc01d02ed006e00d817484772a546d38ad68033182c85a401790c63b043fc87f10fb62cac5978b1d0efa00641b280170c06182c3038b0714f62b5c11d8a9519ea0c649f383d907fa0b6c876423b83ce013c6a48aad03421b1c45a83fd206a48a20d0cb3327ce127c45340178ff2218c5978b1d00320d9400b8af90b421fc42e38b2b0efa296c50f87db052e198411583390b7a068441e883515ae119c54a831127ce205440987bb07b2116445788d30dd2136c290823b034a239c4bd86b8847708ec23685e08a43162425784f489b7168433085bd0a4618f222cc6930d8e3a5c58343d989b64f9a14bc7f90fe2218c5978b1d00320d9400b8ec102f21f6c1ec829708b20ff426dc8b511621b1c46944598ff21fc45958863165e2c743be87db106e205440b8ec1071e006452d8a1f13ba05e4224844305b62ab41f18a1524510b6e3f887f9165e194c46986c7248e2d1456142978fb61fc43fc8ec102f2005c5978b2b07b22be42d08a5b143e277418b88f5124e0a5c40a8faf08b21a4c16d44598ff2005c57c85a108ea2c1c36382db9b661fe43f88b2b116a0ff418c83170efa1cc43cc821f05b6333c56142dba48e2ab41c28d910eae2df214bc7f90fe22cac52d8a1f13ba3b040bc87310fb62cbc00b8af9062e23d422c8faf0efa20d42b7806712d625942d082970d261a6c0d98b070b020b6c0f3871b0cb616f426d864485b71fe43f88b2b062e0c4453d839b05b50a5e3fc87f11656296c50f89dd1d8205e439887db165e005c57c831711ea11647d7877d106a15bc033896b12ca0c6454a830b07b211d458385810d8e131c45a85210cb61c6c0f38053052d14862d085bd0c7a136e234850288eb19748fb44598efa20d44a785a10aea05fc2a6854f0eba1cb4395864708f6237405b85c087b32cac3be8af914b6287c4ee8b3327ce059c86e84db106d0d963fc87f1165e2cac3be801715f2296c50f89dd1d8205e43ed85eb06ca2ccc9f3816721ba20d441b840f04563eba1b2c7f90fe22cbc00b83650c2a1874583880511a629ec6b08693115d0d963fc87f11656005c56b83650d261b1c58388051aa90d963fc8b2f002e2be43f88b2b0efa17ac56b83390ffa1f6c45788b511a6463430c805306ca0a5c67a43658ff22cbc53d839b0fe21ff48c683fd16560d940e9844906320a5c54a43658ff21fc45958815102e0ff452d8a1f13ba3b040bc8b4f1f5e2dfc1f184428673168486042978e9a1d1414b829106ca0eaa16dc7f914f6171c52d8a1f13ba3b040bc8459218508ae2d086610a5216f200cc7f915d2218c597822b14f617fc00b8af90b4e1fc45958b1d0efa3b043ed8bcd00322ab41c48e9501e61aac2e98a7b01e6296c50f89dd02f225bc3ad8b5c80331fe43f88b2b163a005c57c8863165e2ba4760822b0f6e2ccc53d85ff0b4e1df452d8a1f13ba05e43ed8bcd003217442e986930d562d7440b9247169e0ce456140198ff22ba41158a7b01da218c597801715f22c743f88b2b0b4e287c4ee82db07fa4bf42128ac307a23bec1968ccf07661cb400c42db8ff22ba41158a7b01da03c40748863165e17fc00b8af9163a2f3416d86e90b4e1fc4595877d14b6287c4ee87db0f6e2ccc23a8835106e2ed41888b4f19ba1cb460b875d0b96239c4b583d888eb2c745e686e90b4e296c50f8817116a239c34986cb12d632fc1ec81a126d22a521ecc5810a4214ac31e42db8ff2005c583822b14f63d3457c422b88ea1fe44318b2f07b251f400b8687160e1fc457c8ae90b4e2cac58e877d14b6287c4ee8ec102f21f6c6e49281179a4954115849d20862c1c57c9281093a2f342d38a5b143e201416d8b5c88eb1fe44318b2f07b2) (ReplayFast.packedGroup 6 0x2194111832115860a4426e802e83132af4a92820b29aa1f6c3a68bbf1571054e562878115762b04413877d1026229434985e11e6e123453388930eba219442d8fab1585021e04386c7115e22ec5a48ac2810f25bc0398ab5006208f4339878115820a2455b80310b422b0c32f8353136a28cc4fb85bf1062021c3c38e1f17da1a4c0a9869b059a06242f18b7f01d22d3c6ef9102847b00c41a98ab70f022b044da8a3313ee21fc4328ddf15720a241bf87250eee168432e85bd0b7e3e5423c80df0b4609fc98188f922aa3cfc49e823f047a4a9a4b7c073156a17ac30a861d156e299c32e85a119790e2662b83888ce71e041bf8ac08a431ce48c843e9a38e16f47ca915687130fa41a98389157221946ef8ac3196e198c55a80730ce50e26559838915861e0456083531bbe19cc0398521156a1d9c45d848d271a2ada339c78115820e141a98b851d0d0e263c08ac115660e141a989b5146627dc43f85b7174a01cc5628b850712358c4b78e09055a3acc3fd811b11ca331c49083ef0ce52e963c08ac1156617c44da8a3313ee2ad43318d710e190fa655983e915861ff65ad8ac510ca2ae40188781158226d451989f7058a1ff44638abe8ffb167c1c787fc96b700c42918a9887d32acc1f48ac5169301cc9068ab487d300c43c08ac1071e1fec64f8877169216dc37489b5146627dc2068d0b07d222145f18886969326d451989f70e652d060da88a894b34fb466946cd8ad21b323c0c86115861e0465b4a298d4a41523c0c86115861e045144a35896639423c0c3530f0128a63318ab500e62b144da8a3313ee2a645c290fa942b076c6ad49dfa22e1a7c855887711f9275e9068ac293371c946b24995810e2b0a4bdc215026e4452128c5f1136a28cc54c8ddf04a1252e9248a66885f30dc3f98b95281a2f94217478ba2d63bba232cfe308c9054e351869702a62b121f7c55f05da23f210cc78b0fc208647c54087936a168432e85bf110e06242de88830a6228cc1668cc7195e244c31e84510b42190431e8c6b02b2021c281438995862b0453383890b8e522c51989f71a461acc35883ef169e106c5f38b7887df2b0453389b51466252c1f78ab892df102c1f492b71109252e2cf85f111b61fec88b8b7e91b719dc06d43ef9582299c1c485c729160d4c4da8a3313ee21945618ddf0ff6503c69183ed07de1acc3588b7f24011fee33a94710a62220a24ac2b9157a3ff40588494858b1e0456080310dd226d451989f70f9e2b141c782c510ca2b0c1f38885196e19dc64f88db0b5d0b164a58abb15321e0456087fb071e209c8f98ab90b8e26d451989f715023c043c8896f07ce0f8c1f293f30be21b4488a82c522aa47ac2de496f8f220d4489091870e8214c406f85bb196e0b124a5c78115821f3c562838f00621ba44a588f10f0a2ae43928b7b10ee2272478c86511e122763c28265136a28cc4fb8ab91e021c9411b889d0e822d3c29880ab0da211c406f92ec92cb4dc444a494d830e29624a5c78115821f3c562838f00621ba42cf85f111e2219455c87250eee2f643928877222a217c1988d4b136a28cc5d28bcb1262090c6fc48f1958a26d451989f7158632dc2d78b630b6e3f8446dc877081a2f8a44ad205099a2e023fdc7810f9e2b0455f838f0b8e4fcc56289b5146627dc3fd8ac310ca2ae43fec88b0f1217c464f9115101a21dc5a787fd00c61f7c23c846f01ae1702445c7e107c608748908b7090ef103c703480d9036103445347fd96fe3dfca7d833111b51fee56289b5146627dc8fe8787193e3e223e7c03106e62a623e5c6cb115d1e063e58781153221845618663156a01a4170865b006223243d287cf0746189443e47cf8f4a2324431805119ee339c3108595226212c438c89c303824b523e5c86126351e064308ac310c640e455c46e3874604ec30f810d1e5201a42f28f370ad6073437147758da64b52187c6a5245e1bda018c30f00611c364188210861f42cc55b4031956e2a64561886510c22ae4560860300620c3c5408f010f220e4c09b8ef1285a0b161c987910da226d451989f707a611dc38680dd0eea1cfc39482c522411dd623884770da226d451989f71e7e0b3416383490e2609da386c393209a0d341a8915510b60b348c343d387261e447b587411e7e0b3487a430f957e2b0c55b88611582180c4328ab9061e2b140398ab50b4219742df80dd14ce3784558870d0f82013c1e98ab2861f2b0c4308ac1071e2b0c4308ab704ca219455c89b5146627dc1878775156634741cf8a6723ca29023bac86115822adc450860310ca2ae438684770b7a006432d865d14ce2ad41cf810d25e20dc44c687ca8e1b099455b89b5146627dc5588a4114ce116e1cf861d09c90c3e5608abf10b221749f98f7f061e04dc95d877715623d9c55d430fa7e6169442e8ac104ca180c4da8a3313ee087410a809f1f863d244a08cc70cd617141a3940f061e4bc41fe9173088500c65618ab710c22b044328ab9153226d451989f70f1200c4386845b10b221742d28137042a3d247bf809f10d61cf2386c861071e2b0222dcac310ca2ae44308ac10c0650b4540845b0e1a0cc406b91948e1b28cc5618865157221845608603285a26d4778845b043a331c4fb9177032e14fe1a1885e88b72b0c4328ab910c22b043c489b5146627dc22d8b710e82)) (q (ReplayFast.packedGroup 6 0xf9c5868f6f15791c4e75086230b2a1e9c3ed871324da0052389c3e703ca0734904871a8d8323241d18fe689f314fc27c8ae31d421e9c58086c107460dbc7ec898908461e02360c71316011a2e5688a750d161b02389cb23271a2bcc0398b2729564162360c4f915c647e4580468b94ea3a843ed868b0d8250fc59146c18d263a842ca848d0a7e13e457187a70fb617fc42688c1164e22a42e683fd0b4e0dd4579825b0d860052345cea10b2a1b940288a75091a13e457183670f4e1f6c3458b23109a2144460830b164e17fc2cf85d320b2236c07886b10ff6125420684490886047444085be8d17165431088c90e9914fe27c8ae31d421e9c3ed853f091a12c4256871314ea1a2c3a18b23287e1b023a6d3e322851b060748ae316021b042fc8f7315e61a542d385ce8e8703a42ff91788e2704242428e1a8a7f3af475044f99d421e9c2598d070a7e3a8437287a70966319c0288a750bd2179434985eb0c2a2c0433686f50ade037427c46e5a3e63a82339caf30cc616842de84771619138e6d884e28c0b1b4c36780148b8b1e9445e8dcf177222c4426842d0aca21ca2d8cef30f0114fe64e81108a5712e425d8113090a0442279c39f16c1010625c84bb008113762fd94ab160254147058f2d09e63e4426e44f390fe22042ed44dd8bf622941b088a91d42209c24a81b51c1e2c343f489d12aa1125658687e91359111e58687e9149e225458b43898d66111a1b3c38b151d05d60ba81c3003505d6a9a81c302e90c2625d85e0858b0c8c8c74087998e21ac10e8742806331bc40e8fca805f13344b2400f8f022b044da8a3313ee00bc55886070062003c4328ab90f1e11dc05885bd0032170406b8251058a27dc51989b5005e2ac43c08ac10c0e00c4007886515721e3c23b80b10b7a00642e080d704a221fc10e92bb0e861c943f082cd15762afc1e989af010d0b166639177050b14fc3a0425180ca14cc295846f1ed60d9a058c4770f1e181c42c87411982086c10e82151e9223a466385330a5a171426b80dd0091003e5618cb715862d8c142878110ce196ca988ac30cc62ad412880dd14ce003c55980730cea1cc405889b5006228cc47c898506a61e043f5882711960b12058c7db00e62b1415c87e5157e2af424a951d26c202c4a3387d329aa0c0c70d8374850b1e04433865b2a622b0c3318ab504a20374533800f156601cc562867500622b044da8a3313ee2a646ef837f193e10748cf8b4f0fae2dfa007c02f0f022b04a9f86bd2492186432a8c43050a17840e183f90ace2eeca9a800f29a909461288b63158509465618663156a1e044338ac1005e2ac430387db110209442d283310b820d3c1a5846704160e4c3a78a8105231e8c2b14251957a1f6c5618663156a4d8444086752a6200c40178ab1136a28cc4fb825108d216c41488309071223d446e832f10be07dc1a743898fb60ae416580b106a253fc1bb87d31c364b441b7430980621e0456089b5146627dc53384f3281e1c4c5e942918f022b0454c8ddf29e109463c08ac1005e2ac43038bdd0b82299c42e93f324920d2c1bf8a98806300c455c88650b6e2b0a018c781158200bc558860708ee0a4412880308523037c1bf832b256a1712128c781005e2ac423b80df1582181c54c85c10b8a16849f9818d156a32ac4a5423d86fe0cac20e4189903a2faa0a9c40b0b5d021e54091f3153100be0a9802f010e2aec3d38abf0f5e2a043d08ab90ee61e0456089b5146627dc780839310ce04dc43f86e50612299c6338a9882a700bc0438abb0f4e2afc3d78a810f421e04559886710fe0c243fe4087805e062454087c1157e1eec55c87810ea2158c55a823d158a021c0a98ab31586169c148423d805e1f0455f87bb0f021d442b18ab50f6e224c4098a45156612344528ac30d2639fc11e41898f0200bc3a88563156a2b041c9838906a600c40c487b304a22b1486e889d07831abc20788a8831300bc3c082650ea2158c0c48ab4871300bc3c082650ea2158c55a8389031306243e343898f022b041c987731532377c5cd823904ca1ecc7808349087209c20a9c781005e1d442b18ab50b42219455c872516fa2d6a017c153158600bc55983891576219455c872527e62df43fe41538f0221fc433815307122aec01786e907822acc3c08ac1071e23c21e0c073156a0f040c48ab8878300bc5598073156a169c0a9838915761cc43928b7d16b62b0c1288abf05233ccc392885f185e0cfc442425191821f3a0a9c02f15660e2455d878115822adc2fb8153158a01cc55a8695047a26520a9c78115822adc01883530d3e0d84128402f805e054c432905a82a70e2455d8087005e00c41a98b85156e131c55c81530c3a299c3c08ac106a626d451989f71bbe524c52041538f022b041c48abb010e2b140178031156e2ae455e8dc9156a0d4c5c28673190620744098abf02a61fcc6ef87d31d06401c6dc949313fa08bc0748a810c0a178c17e877482a71e0456089b5146627dc5619117166a398c44a402f87122aec0438ac50f022b0430a802f06a62e147598693078100be54c861507122aec0438153157e16541c48abb010e2b1401786930d7a52e455a81890f0209564338e212531062643289d6805f18541c48abb0f022b046ca85e10bc63cdc255811314ce044496a825503121ddc3c28ab91502) (ReplayFast.packedGroup 6 0x4f2c1cd81892b06184c4e8853f1d42209c5278b0d16fe22542668941081e074c45486490891111e03b85930a86447a21dc43b08834834579443b802201a2049c07301250f2636c88f28603346c53a426980224f2c112958313a2111a112c011162d024e56886070ce5020e2d3885e8023020c5918ea100222a9c0498b270f4a55943b740939d42020c59187a50fb622f442680931602110445e88af0aca265a049cea101062c8c3d287db117a213c15387ca8107024c0418b271d422c040398af302f6198ca3c417b918203ce6f487ca8107004455383852aca2cd400895650a7e30cc041807d00fe1252041c0112aca2a9c1c280f3256e020a079cea101e62b447b393fc81e7131ca0e40838a7e3a84413809313a22dfc4b4924b123a331c4b8891300222a9c64386932aca30cc4538b01070a05ec0428083233e0bdc176885d06660cdc19a8b0d219a110c22488d702b203a444081e1024203cc57186b5187a191456884510f1e135a0bdc011154e321c34995651866024c58083850ea2274429f8ea1104e125443b922f036e10745718449219a0cdc19a817b16be2b420bdc03b198e2dfc48288d712d20914925879b04d2135422784d68127004455383850a7e024c112817b164e55946488e63190e2cd44538c3315c61a4c24a82e505ee005486684bb1ab905ee04983af0c0614fc0398af30cbe221c82282cd07d60c0457186950b4e495437b8641127605ea180c53f00e62bcc180869b00222a9c301865f110e0fac34b849501063a8404982250d264a1c33884bb116a0ff482288270ece1ea45478235219a24ec3864301812601cc3018af30cbe0044553888707d60f3c7508225070a14fc37a86f70ade075c21d83c9002a0c042a584bb0ada12543b385010f5218f4547885d123d0f2629f82e50b1612540a7854d0c85024e0088aa70dd20e14a3c80930cbe1b52112c011154e180c2958ae30b8a29d4085809b17562c9c1e48c8715e61a4c60284b9044917160088aa70c0614ac57181a5070a14fc78281df157a2eac593956518962cd422488a705da1252295cc91164e01cc579865f0d2a169ca3c88870c8210a41e791f487931a6432f8e0b1f220f2226ed1df0029024e0088aa7157a0ccc20a8b010ea2467c04943c98a7e398c345412d8656467a049cc33115214fc75088270d4a125402b8a13131d00460498ae3025a2c9c1e4853f0dca2a3c1b3801116461e6c26e86e910ee14ac03f830d081a112459a88a712ba0bdc13a89d1008e2e0a295cc9f10ee14fc2958e67092914fe3f38b0c8a5721dc2998c9f09f316dc24a42118ad6159c32840118dca04b41e48ea10f4a0844823801509f21e040088ef289f3084475087a50792131c04986e509f2411c00a801f0fb6108c3d2904726da0e9c42781c318e513e63d2880a84233a843d287671d421e94372809315c604b459383c9098e123425b8b8f11922c04a558ef30bea39643c080a115e504b60498ae307923a843ed807315e604b41fe842d0856109400a854b0b8a2c8c1088743091a15ac45788c1271a2c02108c5fb0b4e2a3c1b384f90d561744a3c81a911021112096c07315e63a8445888c10167322458040938a7e024c59388b506a64ddc6714093812612e429f812d022610cc059840502e22af2096c0b30a7e024c25d848d07923a8475d801506ea0db417280e90a5604341bb87730f4a1ea453a8b23151e184c023812b09aa04b4810852d18920842059c53f012612ec24683c91d4202cc75d801506ea0db417280e90a5604341bb87730f4a1ea453a8b23151e184c023812b09aa30cc454812d0a5a2fdc108c183092902ce04984b90a7e044c1ba8253151e10cc05984bb079222a43498701044a05ac5798bf10d32033c1088b008e0314fc089837504a62a3c1b783771866069427cd479166a220429984f88a7f024c25d8ea107fa1c0400a842d08462c9c38187a9151e0d9c29f830d28f222042214703812621fc25d8701002a10b459381c50846073408983fd09720f242638ea10ed2094c12c8a8f01662fc406782111602041c22088cc8423044c2f185eb034a171c1a986e9217a26fc53a8b230256040c4868211186622a44ba86b48e030ff4172825b0856108459387690a7f3a843d48367166a51e461988810a66380424a44419fb21e02180c693002a1b649d840938fb63a84220836b06022c042f4809307fa1dc48298eab270214fa180c0930bd21794362870306020052220c701160211042f490530e271b14364801488833a843a18a8f07921c04580836719922c8c684922b14ea184c3cd804701d2044c088812d0ee2414c117801504ea4864220851304d62bca380cea10e02332459147019d421d0c1b38a8f07920d4c3068713164e1c042f4905319c51d0e3d48b428e270f243068a8f06ce1c042f490530d26181470583611e5a22a4579840f0cbe3e4424a470181d2043479c8a748d170d8424a453f964e301c5794011898e015400881090c4a0e8c0f2814a80232a3c53a801116190f267508ad10c1e2b4475087a711863a8456887a7079214fc38080148a7f14fc3728367151e2c3450e8abc8a7f3a843d38d07084605c227cc443061a12521e4cad10a7e1b945478ea10f4e1f6c246868b09f216543608b230e2610cc1ba825b002a214419282cf05b21d0c0b583c88e87))) (q (q (ReplayFast.packedGroup 6 0x38542b6caaf07b246941224221a4ba494209bc8d116622cb45848a5f13c2288c1108865162a1e241c78603111615b42de8565042a04da2b6cb0916620e3c2b68b2d162a222c3018f950f12297c4f08a2312f645522b6c0df16ee3dfa2b2c5870ae5158e42e832f22aa16f2110c65b1306158c44f8221164d158e9898b270a221ffc340943c8a8f04341ba825b002a151630c809289db1aa457144818b1e120427f44ab9b8a2a12087c10f091321847eb444785821f4a183c0a1032b30743c0410f952e043c59688c9060e111c4318b1504361e9443e819510c22ccc27683a3023e2aba223cb1f032a2a5c4318b15011e370a183c1950c4a218c276410f9fee3c1c3ee810f234e1e02087c7dd0142043a0cac863027221844d34141878a10dc1838768827b0f142118421002904e63de88c90b2a04f409c8545109904e609e84470c421ef4464887d027244c40a081e719ce117ca1f8803091104e609e86210f7a232443e84470b2a00fc4318c85177a117c0348ce7027205042f28721170e158a09ec7bd1192165409e89c3269504f63de88c90b2a188443e844722860504391854710c63dd4390856b027204f41d18861007e01a4961868f00ea0654426822d228a158c25586c917e2446cab386df2a49158e37380992695151e2a3884c8a9b027404c86e6888f165446487bd0c42014467384ff08be111c431848881e303c40768b50885b150c82389a110de10b485c88b4864f374419392208a8722c481b88ae8a7f15ac6e8452b8ece12ec2f188b503922622282cb2110c22c94282866315e602843c088632826469a282c861164a218c42344fb8cba258a271d3e716390a0630b861f01ca35d405085b081cb35d4072865b0502138a27cc7ad0b3a32a427c42818f5a218c8ef8ca9050213e63028e3d0029138e43f8d7501421e04aa388631bf91256238874088fb1cc44348ec70eee010c58f443b87da428c890437d8f5e32b2175c7af18b90b0613c909710a109a6308869524aa047417541db915e22c421383c8835f22ec079403f90c600fa0c4c81722e105463318a9e807f22fc0798781007e01cc45081510312218469d88ff116222bc5ce83dd07fa1a4c0d78725141e27345258af127360b020d7c8a1173a217a0c4c8bf01e6377c2ee832d0f0105460a893f9117e22bc3658dcf154d05460a893f9117e22c445790370f5a2a3a0a8c37b10c200fc9fc81af0f022874592403f917e28540a8817b02a22184589807315de076c45f8d3b007e2b7c08c8a71292e06243d288b1064e2ee20c4ca8b0f022a8c1bc8189161505460a88869261505461f381af0f7205449fc942082a32c3c0d78781215201cc577864d1392282c5238b0b04d2217c395872d11f605445b1426980e633120edcd5b117e076c13493f9035e356c553849508fa0df421d449584d24fe4874447d84d24fe43128a748877377c1fe8b9e84d3228430b8b9d0c4218942f586e904d22b1c53580dd1f52218c64d42699ab609a421586cb19f909a6431861711422e74310862504d22b345858aa31c0a29c21b3d0ff153509a6310862508fa185c4508b9d035e266a112c0dd14d9062611c8df0805f1ef42ca862110ae21f48868c948023004421d8b22802309a424a8011279608940178b892b060624593807315e62744750882706ce1336331870c892b14fc03e807f010212521b3c189164e3a8430185f116022b8c4608d1081670c2c429402f83122c9c0398af301663a840178ad10f82062459387db0b2a2304426426983122c9c039926f15e50626434822500224f2c0c487730ac600c457983c124de09a20c4c02f15a23a842668b010b2a089400893cb0fb606241b38b890b6e00c4134840f245e37642244189871e0622266c2251a9614fc036846b1cd21252235c40f1cc1062611284fb04ca00449e582250062560c6a589d10a7e3a8441383e7196e4a8c2d7840f092a23f4030894c81271b24674402f88762c8c303846b01262c9c017843b16460624207922f11522c3435786a515e62c042668a75249250dc2228477110216f2266c093164e10ec5918189081e2c343f4839b166a13320c4c22508762c8c0498b271a96131c00884e32796062429f84f888d7024c593802f098e004421d8b2309c608949e589d10a7e2b8c2fd84972192217c7f095a50f320b34586887725ea396c5a780bf126a3374282846b08b9024e263843b01262c8a017c02f0a550b363b082f70eb900be00893cb044a10ec59184c709c600bcac189d10a7e06242b28d4b0a86221c16683eb092a01f420788a9099a1a4cac78a75217a2c022a1c87f1102150c37485da8a8710ec5918225098e004427193cb005e06242a68af31102352c2b295830b8e2c049248a750736150c951890709a7103c700402f898e004421d8b2309c608949e589d11d42209c57185fb092e169c2d485ab15e601ccad29583182e1d8459382f7161a062443b87e913be2e9c44a890109a60fac476888700920e6c017452b964e01cc295456588762c8c263801109c62a9c1c2885d044a4f2c29f9565031210748cf8b35256e26b22a6c53f0cd218d41b088a9081e12522a1c43b1646184c44084c70022138c95193cb044a560c4e88ea1104e062458688a90fd2103c266802f03b2062c63b452b8b422bca266c225098e004421d8b2309c6) (ReplayFast.packedGroup 6 0x1392244c38f045a28ac05380a3014a3b9c2448a3b08920ff4978858e8b5b03a47e9458fa43e289a244c6950d3e31ea23ec60b144d106686b822d1456028c05488131496094c3b88c5d091a1ebc26a8a368773148c52f42f1946e1e3c17843078be228ea147c515002908b603e807f00b2020402b805b045a29741838a570f0a0a3c52d839910ca22ac10d8fa6860f0a3c16fc86114b50a3e1c5828387ce4a8a116c08100fe01f402d805700b208b44d6426f8cb6227a116c30714b6029c040807f00fa016c02b80a900b208b4529826f17aa22aa137c22d14a60a0c4318a57051e029c05183931e8908b616f822d05060994040807f00fa016c02b805904de1fc43a787671696136416042df80b2016c03e807f0102015c1ee826f91561064117821b014e028c1c5826e845b099450083b9045a0b7c3e9441985061da21dcc26514020ee452983dd8fe21f4a1dcc20b0772218c52b43b987261e5c7d34307860e3e8a1a7c86114ad0c1e4308a570f220e6414180a7014609d4147c22f0ed1031e3f987d3109e031c17e83248507020403f807d00b6015c02c8773050622ac14790d114ad0bc623b9070851f1dcc3d287ab10c2294c51b8a5b0fba11dc7b5428385061e7c52b8773014e028c1c98c9904e90a0e3d08a370f3e1dcc2468a570c0e028c05484d4846711f43c48b2c83e742541198c5f0aba12820c0c0c31589043e0f9810f0912218459983e70c42060418341f390c6043c047848910c22044596826303e629f430b8c6283e7122408788c90505060603487ad051d053630a8a34800700a447c8985198e08347a480d710be000c7c940c3802217d40618b3103020f74196858f06960d3c54b8f5d299600a4178814d234e3eec44341818bea00440618b3104ca06041c783b883634bdc58f41818bea030c0088b3107ba221c1c78e5c8187469c1ee88870a660d3c165802905e20534196840529624ffc0f9818111f226140d8885f0c76030a0d8c2cb24c5056e2d9885e81870d3c8d382cb07ba221c299814d005223e449e88e512320cb480d80c302b602140d88626882f00445308a78882300a447288f50422246446e885f0b5a056a1dcc32d029a0d3c01483dd110e469c2998211262e217a1a7c32d07ba0d3c01382f1029a469c443853303160ee4398906d065a17d4008903b199e101459843e182222fc21dcc32d07ba0d3c44385b3065a0f741a78dd700220ee41c78b1087730f74443818b234e14cc013814d065a445c88a88e511f2246449e901b0cc61042178c14d0022105c4ec85f5104e0f8448489130b6e2cc481383dd110e469c196800505e20d3c2d980d70822217c1dc83b4882f409c20b42f18052469c3ee83dd110e14cc8fe814d065a239447c8211123224a449e885f043e0bc40618418882f105c01491a70fba0f74443853323fa053419685b707c223e4489890912520bc4208834b0726087c003841983e6546a208c5b707ba221c8d3832d0b66035c42f815b0362104220bc3dd071e375a1dcc417083228e41dc4411a9624ffc2088a388beb05341ee832d234e221c29985f5071e2f6c5e2834b1cba0b2c47288f9123224f417880b70c6a09ac0ad4635810a100c313d01329610bc61ee832d076a4efc17890128beb0f74008888700e621e22ecc66315dd126e3928ade8523286c4ec8b5084230b2c9a486048023084400883dd05220c1e1358afa85071efc141887c8523084443f803f05210846431801107ba01cc08780690f5a0a3c108849b16290846039810f019216743d6830723e61d9c5578211242e4d4c53e8fdd1c7a189c28c85d8893727945964411810a056a148c805183900465b184050fb652c414c82910e621f4c00842918522209c65b840527fe06045b18533065a40ec0a6841117b641b2208c29107ba0cb47ec84110936218ca1a449b84c63f92208c38b1fbd0a4665b840527fe06045b1853329620cb481d814d07ba0a4401380b711f2331c49e8913241a16cc0ad80851472217a148c34b069e0e2c1c6802903e6104447c8b650935053660e866d0cc6290c51f829114ae01a42fa80dd144e3de40a68edb1455053613189e5029917d6034808100fe01f402d80a500ae01641ee832d069e218c455821b14560b848f78a2e8523198c51f866d14860f7419691cf144e0a442cf85b314760d2c924837f145d0a462fa8a2b065a0f7433191cf144e469c3ed8869147e19b4521885f0c6a035c1a5834f06fe082c39b8a2f148e49241488a3b0e9e17c477e4635865a217c8d3807f00fa015c31a89171272056c51c93be8c6b0cb442f8059124e333c302c7371ed117d63318c7b234e01fc03e805707ba0cb41c98405069652c49ff80d70b66056c42f8919178e28e22eec0731405176e23d8f23094517168cb85c28b63180c7ca85bd285a4552183c65b00e621841838b328b570b8403445a9a33a00522c7c10f152e0e4c598458786822dda2bbc5770d2e1bd22b6c603161104de09b8fd688eb1a6c23a42218e5247c209bc13716622c24a22838f015e088224dc929043d088656283d11662473c53e834b01ae3d8c5628b311f0a3e04667860304ca0f445968a5f13c2288c3c4888b042a027c59385650cb619ac7af8983198e24b446b91770e7a1f6c110849b163e161c1cf856c8937460c0c4875d09363d422c3c2650ea2)) (q (ReplayFast.packedGroup 6 0x187c4f981c113de0dec3c990d883831eb450c419590c2218c50f815f141e070450b819514060a844f780c91b4613e2150c8631416057c50787a505e21e4c15042f190c6282c139c03b006e09ca0cac1951912281a150cc5713f5070650f886314161f740ca923d140d065646488c5142e287c4318b651415057e0e0815f032a27fc17882a114161de43bd89fb13de3fac7218147072d0bc60e095830e4a408a16fc8b1115e50341e442a190c6070650d838f143606544ff81c11446057c0e3865313e5071e01d81c6838307044f9837f007607044f981c7807233820e0c2a1032a27fc1418275140e07041fe81c725e227ba13ac6c52179070613a89fb0f06070401d803d1426402c62f8c07142e282c7fe8a0285430a840e389ee854309d44fd87830382057c01d8037007a0a8450384d52016317c2b78a171426282c3f887b510990a860ca89ff0506043430c90bd01261a4c00a8c2b1dd909d60ca89ff05060a8413a8a0b217a1a4c16f42a1850606544ff861d038e13944f741c783820e640e341c18382180c50341c1850606544ff85eb03820a8438882df82be22945098813142e16543d991388543181c4fd41c1807600f40e04275807a00ec6fc41c78f0a057c01d8037007a09d40e38c5f0616285c5098a0b0fe2213c42987b313f615bc26a428393d6182c1ca827d806e00e481e415f84fa288c0398a0302be286c01d803d1bf2282c432920d143d09f6450815f143606544ff81c71426285c13e87771416219450f80c313ee23341f3826b14061af4278427d82be286c0e3803d0076266462f95831416219450f80570b6e0e3c65b8b63087656420e3c03b007a1df435d415f90c6282c0e38a2304fa057c50b427d90c2232450f90b3140d071e4318a0b00e622dc01f88bd1406287c5039389142d06560ca8a030b4e00e401e81c71436175c116c6a90d2a043c01f8a06832b0654109ca1b038f00e401e8d36838337e450541958ea201a20afd11102bd05b62e385ef1409057e4308a1e8297114477041438be22a7208cc98d19ca10d208ac5f10c0e2b1a072c2b1055205ac0b0850f00f502a604c809b027a10da051d2c3144102064118ae8802300443c0405b8f5a1d9c430802105c2043c3d6805b01021da411780a301424a2c6478a9d14ca046454f40a38f022e1400894a08103016c2ce87ad097212ec62b801500a6020405186c90c2e26fc8af81bd049a4ba4437933881470b8401088610146201465b8bb6814702845cb83e701ca221a040c59d002a0b8443080210f5a1da4126915f137e020405086d309f205b42188b7307221a42040c86122be26fc62b8805176e02042f1886d0146057c7178d0f21b5028e5f880e700ee165c46c884c8103218481b81c717e221140ca405b891a0b84010859d0f5a0e943b4822f049a016c1318081193a4d1430f82a10216178c0e381c117e2052c070827d1c5e050c961408190c2043c0408011196e1e040508d7480b7218408783df00b6218443180a301421e040088aad06f237c2051c0a315f22ab48b28ae880b7016c9a240a3996e2d942ec4081a91e136a02dc8610c3e042c43e89bf119d00862ce87ad00e600fc3b38769091a093405180a900420e940408863022a016c4fe934d0fa50456039803f100a32dc3a58ae90d0e41a2040c8bd0a8500863d680a90b3a0b843b480a3045e084c0108ae91c6e2ab2010c2130f5a0b843b4822f0b3a028c039802115b638dc54f4021842600fc3d682e10b3a028c010811515422a7432f81df0bf21bda010c03f00e602041098383007e1eb42ce80a30cbe223c9dd89e70d2622d45dc83fd15ca008456389a1085240c43c04213807e1eb43b3848d0b3a028c0398a6b14de29b434a93bb1cb102a63b3853f064d028e1e493ed10da14aa040c861160e01fe4028cb680fb0f244a3405b809e084a02cc6751ddd009602b8025006e2e0202bc0a314ae0d3c02b8069147d015e1788a5b0cc6015c1418d291475015e1788a5b00fa01fc02c808100ae016c1a78a5d0146295c1168a2b144e02a452f83071486098c20c8a528153028c52b834f00d228fc1418a3b015200fc1dc42838146295c16f848906ee0a0a244c0a314ae0d3c0348a3f0912290c32e8861196e296a244c4890146295c03e807f00b2020402b805b069e297401f88c51192297c52d8a5310c6444445544898146295c03e807f00b2020402b805b069e29741168a2b1c5a218c51b88ab00d228fc23e8a43007e185c52f887d0f7e2184529911114b511f632e8de0883344447bc43b99ea6290a1a7c0a314ae08b451582e1145e0bc452d83e706f24a8a183c2f12166296a178c0a3069d04a61fe93b8814f03a461e40a3871e04a4051828314b5028e0518a2f014e0ffc2058a33035e297a094c0a3145e029c1fe840b14be22d43498972814f0e3c09440a5808a01ea051c38f014e0294183844907fa0bc41168a2b014602941b68375073e16b2178c2f10772294a178c07d00fe0164040805700b608b4515838f060e0a0c52d848910d221944558a4f05e209563e0859504a90ee603e807f00b2020402b805b045a28ac1298a5d071e0c1c1418a5b09121df420c83b8860f0c1c23e8489071e08b4515810d0a8a42f436280151dda0ff40944489845a28ac52184890bd6184430685f7144e28dc51d84e5873e) (q (ReplayFast.packedGroup 6 0x42920e1c5950c461c8438c81330cb613dc233938e805f3bd40c9803f10fe20140178af510c635c4577402f805e2a1c4318aef0436218457c8193117a22c44ed8781084a047c54f41938326043c0178a8710d227047a78af917fa0e2c2fa41938f7e2bb4087802f10c62bbc4308af90386177c5b28af511922d8c3ed81930846108400a858d28ca05b20c9c86115f2043c579802f150e218c57787bf15da2d9457a88c916c61f6c0e185df03262114578813920e62b220c9c2d926da0fec0c989928387218457c810f0bbe1efc576883f119200bc579886115f22d8c3ed81c30846108400a858d0f8605b20e1c8c91c4e0f141e382a9055e0e1c422825f06ea070c6118014908b1e94427483f90c22be44318aef16ca2bd22efc02f150e270454f8a090bbd20c640c83828f7f1ba4430828180fe2be2017c861005e20fc578402f9062201401f810f15f2218c57789c122222bd43df88c9005e2b6c140887d07422112017c831100a00fc0878af910c62bbc8888af51192098c3a885c7108e2b2446c802e908f20c4402803f021e2be44318aef22222bd413191e514d921163228a9e907f016c579483190c232dc57c4823901a015a408ca011ff11b3645886cd0fa1202e3f887b50fa215844264583813a02642c1480986ee24bc121462f8c5e2b92010c02116490da61b48bf08fff3994372442b891a06120d3c42b034d1ff61a790e28fd732a482380148faf3cac54547cf8f9e00522ffca730bfe2b823e7c423074d1f1e5988b1527322c7a3dcc81721311ede99283488f5b058c42f479f960a2b9ca96869500e62bda3c7c3e71c191de660c85d28eeb2bc465f8ac8874b0e9448c476f9736084a3b6c1d701fd126e24d8ae08ec30e4413e4057869e09f201bc9bd0c8a2ba2001c03700ae000a208c03700ae1042148c0570521084602b82108eb3015c83645b1806e015c2d8456580ae00dc2b2456380ae00dc2b140b1806e015c0584153806e015c0a94251806e015c12844cd806e015c26640f1806e015c078408780ae021a3a6c03700ae489a1f4c057006e0fa20c4c03700ae06223a5c057006e2f8a1e9c05707a511be02b803708dd0fbe02b803707dd1cce02b80371129177e02b80370bbd1c3601b80570e190f5602b83d480d700dc02b806a8e23015c4354703806e015ca2640ab806e015c0554701806e015c41f46f780ae00dc4f646e580ae00dc67c45af80ae00dc2d746df80ae00dc3b6469d806e015c34e46dd806e015c8aa4191806e015c0c8419780ae00dc0cb46d780ae2f4a2c8c03700ae164236ac0370dad0e0602b80370701131602b80370989023601b805701191b0601b8b5c8d77015c9d246b580ae1d6234dc037183d1a4601b805728751a2e01b805728d519ce01b8ef68ce3015c79f465f80ae4df213bc05704ed192602b927a8c8b015c01b93e08c8700dc02b8fae877f00dc1df45a380ae00dc2d1463580ae439213fc057006e09fa313c03700ae290230bc03700ae3e22306c03700ae2602304c057006e241a2fcc03700ae342a2fbc057006e263a2fac057006e1cca2f9c03722ed177602b8be88bb3015c97345d780ae00dc8d445cf80ae4c1a2acc03700ae15622d6c057006e4bb22cec057006e38aa2cbc03700ae3b922c7c037184d151602b803722b9150e01b9172813f00dc02b809e8067015c01b80328a7f00dc4d5452b80ae28f227cc057215513c602b8bca89cb015c88944e1806e3f0a26dc0371e91122602b8f5e88a300dc36e443580ae00dc270443180ae00dc7a04419806e015c7a84415806e41ba1efc03700ae3c0a1dcc03711c5003601b800c874b00dc46f4397806e33721c9c03711b90e4601b88d6870700dc02b8b4e86ef00dc02b8900869f015c01b88fc864f00dc02b88e6860f00dc02b88f6811700dc02b808a85e3015c47242bf80ae23e2033c05700cd0a8602b88f48507015c5bf427d80ae331a139c037189908b602b8ba6842700dc46a41c780ae2d4a0e0c263027106566008f3b151505b642993550649058ea318ac082bf1ebc0b140bd80ae00dc1998b671d62105478a919f083a157c781808b017a24f415f403d8c3a178201dc95b094500e62d0865d133d00de0b68a1b050600dc4f78195144605b450d815f141e00ec01c81c109e627cc20590cc806f00dc0b68a1b0f3627ec3cb8a1702be283c01c803d1ece20220e0c16d10ea286a01bc16d143621d40b68a1b0726071c4f990d9006e27ac4328a1f216648345039249140500de0b68a1b006e00e4305903c832b07044f7819513fe05b450d815f141e0e4c1b28396838307045038073140619740b68a1b032a27fc2d0815f141e353c4f584f313e60dfc1cb41c1832a27fc0b68a1b02be283c01b803d0d8e2d7c4fd860703821dcc3d18fcd141507060ca89ff02be283c3638b5f13f605b450d821313d60e540e042138c32462c03e41c182da286c303827c832b084c0b6c039007a06544ff816d140e167c2f681c082db06544ff803f1446057c507816d13f600ec01c803d0b3e28142eb85f30d5227ac50180a113ee323c4f982e10d82313a0b6c19502da27fa0e0c5cf1b7608b42ee8a22832b06544f7815f141e419c4fd886314161e4c1394195832a27ac0af8a0f20ce27ec01b803905c2051c304903c832b057c507819520ce27ec4318a0b0276) (ReplayFast.packedGroup 6 0x2a1c18d8191134624fc3a8869b0ee9069e45c88b1034e0ff40178af711722ad41c783d108860c2c47083288c3700bc57b87910eee2a1c8f98af08bdb1cb41c945d796be2b2202cc02f15ee1e242f885ed0fba203c02c838508ca222c1c287890bae0cac2ea45ed8cee46ec90a45d581f60d742b7c1b91a4515ae61487fb00ad157e532904b1531071678587a10ece2fe498a81c910ca218ca1381c5095a157c06784291bbe1e3c1a5455f849a2fc22aec2230f46415a20fc08b083d0b363928c5f059a2022293c4150df50ca61948bb08a0b076c3f986cd115d12a65d888b10e8615ac0d3446d8482101c1ad442d8cc6270433a828282b71024065844482a300bc57b82f50cee19d44e0887f11021f940ad815105064e6c49683eb0efa26bc1a49121065e460c121875e82a3056c3ee8aef005e2bdc17a8a870f4626bc62e815082b719dc4e086750fca0a8449387dd005e2bdc17a8211043e0cbc0ad8d3e87d720ac0c481ab888606ac22543b18cee19d44e0885f042222120fac2e7005e2bdc30580dd0b7e19dc4e0867523fa0a8449385c103ea002c23882f5043d07d606e860b0b7e19dc33a839523fa09f41f3834b21fa07d41c843458c2a0d12160c2c107b90e8e11c90cc85eb2d341cc831907d61e5c1d88bd10cda21fc402865b074641d48948d1904fa0a0c2b78881123a25a422581d10356078421688a51112198c30582f50a9e15d48348ac915b61b1c30a871a85eb0bd41a7442d92d214fc2a882f585ea0e742c043eb87d654ea1d1c79707320ec418c8bd1074606ac1f3844a87631f8c29343a385f20ff433183a3069e47f413e43a390fe20142af88190aba222482c88b50d8e2b6a1d0c283218d0e761ce8f7a868b12cc3d38d070fea04442f241c18b2a0702170c777256e490c5df41c1918e188c39181d103ce3104429889f06163df20ddc3c121ba0d3a0d0c1bb0761064e18b8cf2829b02d41ae40a18fa6425c429401180220284906802e8273140c8cb40c9a6ee0f22051c5ed20d2309466b8f5280d302dc0be815880b74964571403f94c62a0a010c0210192016c034803f038204e483382e1251500fe03480a3029a1d2c01f414d80d20324010869320c24f52051c0690192419ca47403f819200fc0108b33160e01a43a8814d15d20d1456180a10146064a0a6c05b00d23d9c06440a3898e17b44e583610712321c7f1869c807f0084583803f032620147a540698146016c06488c90c421ef443e802100d2064c2d0886316262c74392813907422df455640a381462ba40348021160e302c40281930b422ccc6768c87155a01c461683a31889028e0348021160e302c40281930b422ccc7a18c8714f61b8c556405b8192008402d80a3160e419c03485d48147032402d861b0042218c589814d0326168405181a105c22c740498c65065a2b0c92f84a88343032402d80210342419c58e40a380b6032483380c90042218c589956f16562a5402d814d032616844ee8b1d222a3b74040c97f14a211c426580aa80b702040508021289e016c034408180422ccc04080a315d10dee80e85b90155028e0108193166603244318c871d6e272c4548aad1586138c28283fd1d721eac3b39047095a028c4d08b5904c705ac1e3421988f21984689413b87820d841c140c9819211b41d188631626098c02a956f0276086430f810d1e522d1c79b8371202e40b210cc42d15ae00845998ae9010217bc4f89069163a1234664413b90c62c4c56b8a950f2603242368021085a064c2d08b6b13ba2cac1bd813b15d217bc52887411376086439485ab899617021bdc46d00422b5c216819306f6189406483a316662c7414685aa84c7032423683a3004210b40c98ad716660b8458e826306f60a3431285ab8faa2ba2131c46d085a032456b802104c62c1c60589f10dc62ba2236c021085a064c2d0886316d62b5c4248a7a885b218c58980c90b562a540508edb0f010dee2168b2a80b7218c02d40c981920dec3a58a9486f703240108b33155a218c58989dd0ec202840c9849f06f62cac18c8c87215e11b435786ad07c60f941c18a5105050dee3d28769045e0dec195802123362cca3b0cf550f011aee35d81e081932ab40108069032616844318b1320ee2c7202dc05b01911d2e02d8b248e43312439047338be61d02390c34f14fd1aee183892089631604033896a807f008401f8b32885b2c1c4028c0b1aa905360a68068807f02849d08780804323fc010803f0d762c9421680730ed21d9c25884ad0a76081e18182068d7700fc3d588fe807f2b5c01f8b070c0201cc4028863198518be378844a8bbf18bc58144cb81ae037c3b043b98772132a27bc7f70d7513d66bc8829198113a61c28aa8896b12d470e43878186003a14ac90d06ed0a4e14982d7052908262db8cb70e962d8a0e1c8770b6e167c2f88c29196e16bc5b1840d0e9504ce09981c115ee1654311839f009e1f0474082091096052427f81e5019e119c00a84af09d22b6a099c1c115ee03a40868adb097e17c40998a870f82336c740413383822bdc56d85f1097e03a42ca862303862bbc69185d30f661a4c24684f509fa119c0998d7e838712fc56d80e903822bdc3c889c1104e131c08d8d37091a048c2e886930732070c46088c715f62be488b88770ff616dc39985f9054217dc45388ed0096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a0c297847104fa03c406c419b80062a7c05b886515de0ff4017805915ee42f40cd811306ea17a41b7822f091a0eb46fc825315e1066e57a8003153e231c61b8afb016e2ff44328aef00b242f41128013081e10341fe819b0ec23bfa0cdc02f15ee29b430580591382152c2c683830336138430a8deb0b8102de0018a9f15ea231c61b8afb00b21ba405b8adb04aa1d340d28af30fe602ec55a919d22c6517c15b86850a1649f212ac003153e2bd44638c3715f601641728d4b15e22bcc3f991f322c602842c9858d25863bfc08985e8816f2bd40018a9f118e30dc57d88a7115209541768af308861fcc1e7889f0d0a1f0c05b425584de2bd40018a9f118e30dc57d8877114e22a443285f715de00bc57b8af50be246f44e082e1086237e45798a8704aa4c42137c02f15ea000c54f8af7118e30dc57d8c3310ee0ddc49785f1237a167c45389c110ca2bbc88a824710120b842184175888a22142218887256e10b42a14003865600bc57b838515ea1ba44e080bb156a000c57c88c710ca2bbc0bd8afb081605d4564860711c211dc7bf924501620bd413785bc82eb02ec55a817b15f6102c4328aef118e0cac0178af7070a0d4c02c89c10b2a05d4914924501d2311c56d84bf16ea188c38c865b0d0a225c1f482c5261e2a1a0bac595118e01640178af70bd617c43058d890e322b6c53681e703ca226c92f85e3056e05d42c543b1814e48a2001c3e7065600bc57b8385196e221433b86750e5e03442d982cb00060ec21b9c813235a125c60b87630e5a202208ed229065611141a5815b023a02d40f0846f12390bd6914832b079e4c4c222834b02b6147c08e818307410a2e5048bf481e700bc57b8adb138212fc2f885b70ad501660798afb005e2bdc02c861f0f462b6c0e1c9c10dd2070a106c327214101660178af7071e0a2c1068a9f15f200bc57b80f315f6016441387a315b61a6c34989c110ca2bbc25f90591a461234074874306ea08bc17a8ac90eea421423b84c328e253ec2e09137150e403410d92771ed6094430642f580b200bc0798865118e1e8c2a6859515e61fcc12a80a0851700bc57b87a30be22b6a106c0f3194e2bea079c56915f200bc02c8af701e62a7c1c286cb0d3608340bd8ab4841b0ffc14540f380b2033e460837280b301641fd8afb0d961a6c06788bb15f2030c3c840cf9b9e2bea02cc3fb15f62bd434d805915de2d949358af880b31a4c3d18af507f62bec3658a9f00b22b2456d802f15ee17ec1c28795210a0b944e084bf20b2348c3ba848d092603ec07c8bf906ee1dc45438393045e0c64106827080b30fec54f86e715f200bc57b89c115ea0e1457d85d9156a1e8c56d8693097e17c48b390591a4629b424680e90c4603cc383870b00b22a1c17a85bf019e3c4a02cc62300b2013c57787bb09f91b9e1fd8afb0ad31a6c93543fb87f62bc43498c8d15e9130e0178af720b2348c24680e90ece1dc4959822f191e2a7a1fdc61f07f62be457a802f15ee1e8c56d869320b212342618c87153d130e3b88865045e094c5778a8704361e321fdc8a115ea1e8c56d86931d6e20344548877114a46b455a8af31412204c183834f15e2248434d8d15055200bc57a87a30dd227041fd86e70ad2545c26187d104a61dcc3a287db150e1f3426386ea87f7187c43f86e9138239e41e783fb110a221c0bc82290dae07823d1c69b0d261c4c3638afb1d6e1e423c9c84f0e0e2142145c33307ae37c476883b3045e0a2a3c8cab50ec336dc579469b8d260ff43b0869b084e1e3e05d8ab48e8700bc57b87910eee2a1c3a18af08ec322a457d474b87ce401c19593288e6f562c3e946fd80621822371c5950f662132072c7d1014b0abc15480e5002a142c4e380a48d371b2c57d869318550dae7458d0906d621c2312c2f11241187e017838f15ed184638990bc8a4f10241c1443f8d96234a208d23106ed0b6e36e873c832300bc3018af682630d4c543822501ae0e7c9788e1515b62bc440982130ebe2dec09840bb875e030c57c862517fa0ffc57d8a9f0a4602ea098c1f1101102ee0c883af0c4a2ff457d83ff153e04c41fe91db017504c60178af70f2e187c54340bb81862be44328aed0c4a0ffc54f8401080600bc57b838f065a0f441a58ccf0322270457781311ede085410e82db030610fc20a883d0e221f7c39b890910be406c05d841085b72bb40178af713820b6c29386111591149e84085268c232bb40178af71672184422d8a6c8c4b0f440178af7071e1114196834b0306491466783b310f623ea0c8c3d1075e00bc57b838f03222bec5fe81a79b3610d475b419195ea0ebc312869303222bb436381a715b5189657a80c317622be2310c83b106e0b2c29682828c3f209c0178af70efa02543a48af08653122437e41a7956a030c57c81a70d262ec405b4267927e0c6a05bc02f15ee0e3c55a832d07a20d2c57d8bfd0d66110c22288fb0306150c05b9018834f2ad40618af903223adc5768afb118e10bc5794191956a099c0c880c315f23adc0d38afa84cf171c0178af7156a0f441c7832d104e030c667834b15f23adc7c28afb034e2a7c1ff8df1172649142218fb704ce469405a80ff0636250c4874191805e2bdc37483d1153e0ffc1998385104e270456d8b391f06333c1a58df1248a110c105900d045e07c413391a50616) (ReplayFast.packedGroup 6 0x2ad41e781c303e90a061e7822581762ad40face27078e03941e241c387ca0f8c0178af7071e2be405d8ab513820ff42128a9f0656401c914846d047e070c299827d0cbe1c940e5c4db10bd070e21384291dfe152c2128a9f00062bb44e081c305060e0c0db81d719aa20cc37c41c38fbe3d820e0caf5032322e4282417586620e4a03fc87f000601fa0a8c00303222bb2098c75f0ec61cac250411f860e25da064c41b18a902de88e9247055e0f2203ec05900fa000c0648583016e047c1ba81cb0ee1047e1298a87045e02dc0178af70c3e2e5457a8797063209c410d8f60816f000c03e8425115a2964579407da48e1e3a02cc2810007016405d8ab50262491c05d8ab5026201640019287016e05d4536861900f9000e0988059116a054454f802f15ee0e3c00180590262470c57c872f01ae047c1f3832b15e20ff490d876f12f105d654f832b005e2bdc09880591f56470c57c4151826200bc57b800301762ad405b8059035e2be41f390bd14da089465581f4826305440988af082a3054405b805916bd04c605b81510c2a2bec098800300b2204c6da802f15ee016405b800302ea2a7c0a88afb188e42f4536860b10b607045fa415182a2000c0178af713822b2403081c282a300bc57b8003071e32dc0a88b6280c3181c1c7806107ca3dfc06f835110ba0cbc19885c10b7e11dc23481870722112c4918319043d097e409885b065e0cc440687010eb9070e57c89c1005e2bdc374800302622b247b0819b871e222c0cd41c1805e2bdc1c780b701d204345368225227e473a0bacafb005e2bdc001838f13820d4c0a9832b08163dfc1ae80e902ea0a2c578417595f202dc02c8b5f02ea2b220cdc60708ee02c400c85c11b3a035c128863482eb00bc57b80b700b2270443285e315de186423b80b1003229b2098c0b7000601640178af70efa1e542eb8af081e71cfc6609243096102de0798af91ec204c40178af7071e02dc0018adb0be246f407984bf0dd227044458635222a0fa2098c131153e00bc57b838f016e000c56d85f1237a12fc41389c100ca05d4577809514a21f7c23c9115150e159400c92f70b822bc406b8c5d04a21ebc564417581e63d62098c02f15ee0e3c05b800315b617c48de80f315f21ba4914868d065603e4922813102ea0fd40cd891c82eb00bc57b800301e62be40988adb071e02dc1959245245203e48fd85f1237a52a40ba8afb23920e0c0cdc865104e00bc57b89c115de02543ef846e82eb00bc57b800315b60e3c2f88131237e02dc91480f923f646f40798af9097e209c450886515de02543ef827f08ca1b9441a4131805e2bdc0018adb071e02dc19592450d1a47ec2f891bd01e62be402c86e913820a0c48e81e10892190c8e491c315f503ce05b802f15ee2b6c2f884bf00061ba44e0861f237a486c0798a9f24521fec0fa8c6d0c4a0fd2079c131000602dc30f8adb24362bec43b880d01e504c602c80c3248e2ad205bc0b70006209c017813111960ff402c88b4826706d42b7413190ca02dc45d8afb081e1034205887f005e2bdc0018adb0c3e17c425f86e913822bbc098888b0fbe0824141863512160e0c6948f9513f104c605b88bb15f6103c2068a09005e2bdc0018adb0c3e0ff42f884bf104e27045778095111611940988383237610e414191bf107902de30f83fd00b205d40e18133016e2be40178af700062b6c1fe85f1097e209c37489c1141210342078bfd10ca4c4c57780950a3e222c09890f50412066c0e091c71f2a158c2624209a9f6037c39d86f6826300bc57b800315b6222c2f884bf13821194891834f02620dda0e1c133016e2be40178af700062b6c1fe85f1097e209c02c89c10386227c45987db15f62824206840f10ca2bbc04a8465069e0ddc44591230263085410d813104dd070e05b8af907fa01640e14133816e2be41fe80590266070e34288b307fa2bec5fe8e7515e504ce56d802f15ee000c099947108720f3c05b8af907fa17c425f882700b21ba444f87db11662bec206840f10ca2bbc04a847708f211943fe883c82670ff402c813302eb22cc57d4133879e02dc57c865b113e1f6c21c802f15ee2b6c00185f1237612fc41386e913821034207886515de0254232883d069e46fc0e08086816f0f9c443800302a22212001caf500062a7c05b80cf15f502de5798af500062a7c15b8aef058a2bc405b861f005e1ba457b89c10b6e05d41f38cb716c619d43ac82cb03861e0c5648133044a0d420e1cb63058e0f9c21d8d4b035600c4104417582ea0bd41fe8003153e2bd415b8aef058a1fc43e88e9f1b6e097c1ba81c315b60444089828e838700bc57b80b70c3e070a17ac02f15ee02dc4e085ae82eb02dc2db861f156a2ff41eb8174858b1fc43ce91f3030a0b042c98bee856f00bc0018a9f00b22bdc15b85f10c162b6c85e8a6c856f02dc1f38af50c3e000c54f89c1196e221433b86750fd209f430d90f512f6136c42f83310dba09568d885c0816f2be430f80b6838316ec9418634833716f43a0821d0c6902de0018a9f15ea231c61b8afb005e2bdc4e080b7081a103c4328aef03362b6c25f85f1193e44541bb834f121a095408d826f01ae03f41c9847122024e3c564865b038109be2f891c725061704297847104fa0e4c1988f7e84ab00bc57b85f1138229b41128d29226e)) (q (ReplayFast.packedGroup 6 0x45c55c8adf0d4e0ccc27b41c98e4a004442f87ad16f21304199835725ea2ac20c8c85f06ce32fc26041778ea20cac27b849b10bd007600e88c102ee519c3e54177803a2304458401d8fe21f4428080730006228441382e3003a05dc0c88b9d100a07b40e488b483db01cc40288a1173a2ce4001842519461c34343863c83931a4c31e417783921ecc0bb82e3003a0f743f8807310ca003c45a880528ce26dc60e874f051e2ba20e4c7f10fa2007486582e30a020f74413939111722ce40398003114220145ce81c90d0e16f4015870c82ef1fc43e885010d2621940e4401d8fe21f4428083dd05be22e400e8177060a22d434981c980e6000c402909082ef1fc41ee87d102ee0ba403983c9136e22d40f68461002a1d3c0e4879d257d07b645a87f107ba1f440bb85671fea04342f4417797560d54157801507920b6a00ec7f105be22e43e883dd00e6007445a946702ee109421483c3077a00540f685670a1617a4344873725b6068a0bbc01d116a0ff43f882df117201cc40285b4803b1fc416f88b90fa20f7403986db07921b6445681ed055e38ec151830305ea1ecc42886890a6a146c03d83f7003a05dc0d142f5a19621443da8011075a003c1b68805183a2e5a171c2e30fe20b7c00888b9165e01cc78c42e38fe21f44280886505c50ba63d980730c3a0ba429a85612586118487b8a010e9d0ba630e885105fa0b3c192804f09fa13fc257846085c70044039800315ce169c3cf8b2f1dae18f216dc5150ace0ba42f442d1964a01cc22042c580222cda15bc8110e9d0ad6008886681cb03943e9429f802222c421f88b4851f119ca38428b80222c8a140c65d1aa9008676d8a8e802321840088020844b01cc001420f8cba32c2102d1c5089230cc1e086ba82a3081415a410f813602643e74103a1ba04ea060c64306f2112ca5483e300ad02ee3c08ac080fb043c5984059871e468a017c6f505c645ac13e400380b200bc57b838f017601f40018aed08d6040c578806d1a960e0c4958f610e4a03040a8832f042a0804981829e82a301f40178af7018227040018aed08d6040c5788d4b1ec21c946fc877700da0e0c0a8820f10be0cc41cb844f04a9083e4e084e083eb0b4427840c1805e2bdc0818af11ec21ddc0018aed00fa11ac6a5806d06ee24340a8887f138203044548c87114a32343ad820f03ea202456d8545201d083e3bb8725071e0cbc009821519f64c0c84087410a6219c2060c02f15ee040c5788f610eee0e3c4bd800315da01f434f88a11db200bc57b810315e23d843bb872508d6352c0368377125e0e0c1a7838f138205340fa84d1114e09f43ad843122d6090c107832b2452306406083de83eb08bc017800315da01f40818af11a9601b423583fd1412102c404837506da09948e6414d8eee1c941c7930305c2087419888a30e820e5c2278c6082073d8403e88a10006040c76c8adb029a102c206802f15ee2bb4235838f1382348c25f8c9f222a0d3c1bb826f121a035c0e1c0dd01f9040e03e814d141202ec55a83fd02a221fc0178af7071e000c57689c1020629b408692f106ea2a1c633822f159204fc349886515de086c3c6821b1b0e293423b83d28207171c03e814d081610340a8800315da11ac4e081df18960e0c1bb890d1c9a07047ca810281b30f9406c92ef02050706726848902060f8c977414d80062bb403e80bb156a30b44548adb0d26053454f813f14da000c576802f036904fe0868f370bd212e49ac8f2906ea10cc09f836902d63aea0dac11b1c9a03a404b414d805e01f40018aed11521a4c6168adb245203a404b807d005e2bdc1c7800315da0cac922812d185a229c61984d108d6270408d83df000e106205cc0b9029902de6198333017a001c1ef40958e4e129a03fc859232501f657d807f15f202dc57881b5005e2bdc0018aed01762ad403e8a9f065607d457a89c10e6202541c78f7f1116070c4bd81c109b61c420fac00303222bca0e1c38f1efe1e24445897b038221642d282da838325ec301885f1de216c439385210b5506d603f8f5a816f01fc57c802f15ee000c57680bb156a0e3c57d89c115e607040c88af50efa1ee405b83fd084a134454f832b2452401c92282250efa030407a885f082a1d5c41a40b780062bec0178af701762ad403f8af915e6064457a877d0382070c05b83e505021fe457787250e7e0cfc42f85a504fd02de001802f15ee2bb405d8ab503222bd43be838f0f7227040fa885d065e0cc41958a9f248e02dc3498adb167217342e884f103ae06d422241f5805e2bdc001838f01762ad40c88af50efa0d2c0fa80d7044b09fc7b041f581762ad40bc8b6d03e9070e03f8af915f6224445841c195e601fc57c800301762ad457d81c1005e2bdc0018aed01762ad41c789c10efa070c11283fd084e10a421284d10886111495b8eff153e0c4441581d70a9638c420c41cb85963dfc13e865f0e4a08540e5422595e6070c112828b116a070c0178af700062bb41c7834905960d2c05d8ab515f24c4c28f8af313821a4c1478adb16722f0c80690810542197c10a8392851f02ec55a83f307920abc972428b805e2bdc05d8ab5071e1df442d885d065e0cc41959183153e491c349828b1b6e0f22145c00315da00bc57b89c115b62ce42e68ba903ae13c2112c7db0449070e3ed8af30176) (ReplayFast.packedGroup 6 0xea409a8ba285af414c00a409d813a1634429884d05b21ea41924185813a026c3ce9315030a1d2442884b7064a0b5c652874e80f301e403a856e8c771e743f546338a6e151403d443782de15842b442cf859e0c7c21b46318d2615a2315cf9b0ad114e623085690a721b82312c015090a09e407183cc8c4314b429987088c3f22e46bb461b88d630cc1c141518132054405443dd8cde037c1ee85c28c1b04fc08694bd03b918168ef842104b60ea41b645ff81ba0e347bf8d57002609f439d84db0b81146604b80e91c990b7e16f85e083bb158c28c801483af07740eb80568bfb0f6c1c591f306d10ede1e783b68bb3127483445d794ee077c581423b847629ea2e8cae920b20bf22dad18b053d045e45d936b022e22c22d9c0e919320d7a294c54f0b4e128c4aa895b126a244407e90011e1e18fa0a5c52903ae1bcc3788383029618f2253c8b9094e2ec22d5c1d52539169612c8768845715448df822b0c11166e41b852d107516460f385450e35097e3598b411c1d078e42c81e281471a5405142518efe097a02fc05f04a102060158080811b0cac046400b8ef6002a160c79d058103961aa80e4895322e4254458380ea43522b7c6330d1d006e319801a8a3718cc28d40038cae000a2b4c6550005038e07180028a27144c00145678d06000a0b4c169000505be0b780028a1b143400145658d02000a2b1c6d30005158636180028aaf1afc001454d8d7a000a2a2c67f000514ee33e80028a6f19ec00145178a2e000a28cc6cf0005142628480028a23146400144c58a22000a0f1c85b03c5028e32e80a284a314bc128427799161b5a0f9cbd104ed002e00581f286ff13141a5412d86fe04b2160c7f1058114d6014862088df44ec23743dd80561bda125c09d197101861ee824a80bb0174030423b84760bf2290c38f1115132e3b583048107020c162439d8f360e72092c027099503c609280f08a2b00ac36e450b805619ca01ec6d90079071628581c4842300a4108447f8f4211fa285c7af0aad14163d0862a89ff185492f40a58562029227ecca306ad13a627483048287050c18544f785961812119c23300f9139e3e28304808700740214487890e0d9a144c2890175137e1c782a2824f049c17e44d9871e01f222fc45f09b106fe0df934089870e3c1b444bf992e0d5a149c04f0f5e0a4a253cdcf0791118e328800288c3196400142958f06125c85890bb103a207c14a437d88460dba1b8d49100050a4e129837d0526463470a424fa17a1c4c127837088af0e3c17e4371821a0e7c1b841b58efa1d7a0ccc1991655004600881b4889f00443a3444180221f1a21fc0110f3d04de008813682c700440b140978022025a148c0110521010e0088042886300442cd442f802214da216c0110e29109e00884de8837004427343fb802224da169c01105a50fde00890ec87d3004480a43dd80222cea1edc011284d0f5e008941e87870044a3b43bd80224dfa1d6c01128a109b6008826c8757004496043a980220eb21bcc01111950da60088a9286cf004458243578022276219fc01111a10cde00883aa866b00441d4430b80222aaa182c01116510c0e00888cc85fb004459742f58022234a174c01115a90b8e0088ae685bf004431842db802229e2151c01116350a3e0088b10845b00443e641ed80221f220e6c011167906860088d5e824311ac1b0834e819f1c9438b408380221c5422d8eb4807b12bc01e407383421d9a00ec073003a0ad2039c7f3117201cc5d882df0d9901ce460808300e622c2041c8c102f610ba039c17b002201cc0018083118234440678ff5022e2b842d38abb154a0ccc58d801d16162c744e683fd07ae0e1409086cb002a06940df81cd110a2cd43f487e710be078e39387290b2107360088b1b0bfe2f84aac4121810623040678ff5022e2aec58e83d701062c7422b940c822f01cc45781cd0d96075418287710fb2118c29d40838022230468880cf003a01cc001902f12920484413801d019e23041fe902f129210bc0418595022e1dcc3bb885516262ae4551830b070a3b4208bc827003a033c46083fd205e252421780830b2a34440398003022e26d45618ab315322ae42d383850e4a2cd442f8335066e078c441914b0fb61f9c13e884d07221f0424e8a8118320e8a0f1d02f1292045c460842f1586072603986630005045e460902f129210bc688807303922ba40f181168393209c00e80cf11820ff48178949085e020c03980030b4e072432d81ed0cc60f6a0f6c5951182188c391871903ce1b2c6879354839307241998c1d18ca2c4a0e4caad1722221a0a3c7c1009e188c94a40839a22020a08bcc1d15d1020e0088073000622840a38121010636c40e48b9d022d07263a8885b09361c944e48acd0bf606465e684f6822f064408b836715610646260885e822f17ec24b87788107004408b811b15462aac5c88cb5167e2a6454d8a9d0e4a111424b808303224bd46fc81ad06761a9c8d286b4828f00440398003028e2ab455589b1167e13320a3c385002201cc001812182c62b9c58885a718c9045e0a3801103da17f40e4811715462aac4d88b911532299454d87251b62111424b819101064bd40d681211bf20884353833b059a33c411641c9953a072456f41ed90ba169c5748ab307ae221c31d83b4822f00442fe81c91392))) (q (q (ReplayFast.packedGroup 6 0xc6426b8cc117e60124069845081b7206c40c869b102610c414e80db071e06320d9c6e90e9906361a98377125e23b41a785c70dd206cc4dc8ab10e9a16841108247030610bc305824f009634bc54141838b42172c1ea86d5088a19940c185be81b70e3c193896b069e171c37481b313722b3c38485a111521a4c09f842f14d2172c0ec86ab031a036a355c7110b91172e2d08479217d17262c0864310790a7640c881b06ee24bc34d834f10261ba414e838f0b8e10c40d98ab1159e2a6c199874d0b421b9a14ec3db1032206c1bb892f069e1a6c2e3881308621ba40d98acf1536517c37085a106561b9a0d9c60708ee1d342d08bc9067253ec141871124863e2a0d1c6d7035a204c21881a303662b7c92c870915723adc349828721d61722143cb0b209e1dc411ac253045906ce36b81ad0862068c11a828710ee2acc75b81b311f50a1e1e08708846b068c40d88190dd221fc34d8287071e04542e5892b069e045425f859f24b246f4388819b1562088436a806508f20a742e082350e790a1e08a86e9050e172e3978ac6850f496438441a3822a206437481a309821a6c14389c915722b3456f8aa306663adc1c285cb19dd1306355838509811aae43b8a9c89831acc260841c850f045440d88190d360ddc497828715622b1c54d833317320e146f8923f237a0e044d24287850e0e1454e8a9913621aaa143c34f0e5e12fc38686ab1531068e08a828715be2a8c92c945f0a76132c346869307e62f3c0d18a70850f1cec1e081a528be132c346855707e605a414380148d671acc35b473b822a206c40c86e90e762b1c3a1d25928be3034265473b87b621fc39784bf237a49640cd472f88ee0d3c4de874d0e2b168419c94fb010d1c3625f859f237a3ea438880b90e171144660468d96da1a32384d45f099615842ab853d00291b9e1ad885f1d0e2694132822c8dc3153426541a383ce068a265c53b0b921314288931300f60c840b48842835b21941c7887f0dd21b8455f86cd15a630cc6cd88a9161e132c2e386f90dce06b466846f98de6366a265cad30c0e30cc6cd8b0f08ee22a443f8ae5237a51c435984cb0e4a1bd610686f385da2d12370c6d70dc20ff4207956b081a39d4379886515a61ba458784770dea1be4383c8a51892156c6bc46f98b8e1ba4193896b0df2182445246f9961e11dc37485a1067216146bc848d24561bde00c8a768deb181c43f8ae527ee4894a3889cb29f60c1c4b686790a3e4c4c287807a8de70ff473a868510fe228c74f886515a62c3c23b95a1011608344c2872525ee27c495d87db05962b943f683390a9a1afc19046e18dae1b84432838f114e2b4c58795a10dd221fc37985c70de21b9c172881f05da0bdc3898b19088604fc1e78a77073a2a441298e8b26ae005409e84230562098a379cad3161e11dc303887f15ca1b2c8de94710a76132c39288a916321a4c2e4851121d6342419046e189d22aa4432887f0dc2229c2e38b0f15a61ba443f86eb0de2568437346f1834a0f042a6853b0db615a433f84c502d200545b694e48dd72c3c56982ed1cca471442d885d0996345a373c477011608344c292f705c21fb419c874c8dc32b4c58784770c0e2b949fb9225237a51c4265885b0e4a1b8445344cb961e10c456989d52576132c8b592430ce11b862ea8e6504191b761ea81d88b9746f42e590cf0da91aae23b8c33101a1e542cf887729f617040458383069e1c4449e8f8b1982404c11ac85b1fde1142065c3851be20ccc18c9129141a08d4224857507aa032c1c141a98d5606a469146d78dae0a2a36dc54d0b911b5e36b907e8db311a40ba46d796422b443ca8b2713a21ba443f805d0a42066c19c83c12642208a362c58122511ae61c180d7072d0d0e1a18fa88c632aeca9788fb1d6e053c3184175865e05d22cbc40121e507de0fb8213001a0e5c18c8987031220dc2cd87ee88ab2b9458c8aa90d8a064208fc11f0d71002600484550b2d143e0b483c689db0dd412983a8854b143c3e84003898a0394001429389da52e20e7c39f052504660848118806b108c0e7401b80f64c4c152801b078a153401a851d08c51b4e5848405156d1b3e059844281db03b436f46cd965a101455f41d9888611140e981d889274c8456c8aeb09261a9c72c46cb965a496457246c5a9fa2afa247c9cb114a1a6456e401b854a123c054801a8ce71a5434c8aea8a27144c33941b183622c52361c3cf2626110c222851f03b307643214527880e149a142c7890fc21f7c4e882250b421704a7d827d01ae17cc14246bf8a221f421e4d19d0791090671882410e560e4a120ce310ebe1d7412087008d031a0417e46bd8c32467416a467b8c320b52111c223049a33aa2c1c5170b0619ea34dc81b10611a3634687d08d1f1f443e1868d898a01ea16ac71305a91a2600e828a86131b1418440fb81f603e4148468798ca0a8a0d1c1691086068c070851100051a0e02087668d03030c05d45998e3e15062a085988cff145c2314589809e1eec2c486231cfa3b4c72a467d82d215a233dc6330a2e19ce2ab84628cdf131423146598a2e1f4232bc77d22d919560b480028ca33c348ac45c98a76118a2b7c65b239614ea192d5490b920dba190c0e30ad10bfe2ca8853109a0b643e08324826b231c2ca8853118e16549aa832105fe1654463837506da) (ReplayFast.packedGroup 6 0x278437480cb0336172c2d08fa929f602bc04380d70be637b2065cac50802100c0478b15165a2b64303879513c22e74a7d80ff0b96021c249834e805b00040428ac5011e2c545968ad90f2a032c58f81b10e4a4aec41c8c61005a12440f889e1077e017438840f5870a37c2077c7251f3e125c27a40cb80020214562808f162a2cb456c86070f2a27843748751027a03d40658aaf0336172c2d094fb015e2d141e88ccf010e0c447e783b28197181c3ca89e1070a0ccc6f880ef0b9616840658fa929f6088442f80b90e4e17cc1dc8711235d03be1c28b9301d237c4199860713c214ec2a685690bd2178c0a7848d0c320ed41dd8d79240629f41ea82ef0aea03bc1c140f58dd20004042813d158a023c58a8b2d15b2181c4f095a101ea2abc0cd85cb0b4253ec5a281550c85066e562854d217a02bc1e8948881eb56843a88385066637c45c98e65045e20943728771131603d4246845109e904f6562808f162a2cb456c860713c22e74a7d80ff0b962d140aa84930c8503fe58a8b2d15b21e544f0887f033502561c283331cca175437240858002023c58a8b2d15b2181c36b8085033e1d4404a83fd027a12c42e585a101fe345400c82af0c2229f207fc7950c0e53ec7d485c713c22abc1c2840708120cac043801901ae240c48285f301fe4aec1af81f10436091209ec095011e2c5456c86070f2a27843748b9d15d654e4a7d8133017a172c26c8521226e021c06b849305e217cc3218921257607841a3844a812b023c58a8ad9027a02520cfcb15165a2b64303879513c22c7c0d8872518c200b43f087df2576124402e827d03e2136c0928fa8827b181c3ca89e10962172c2d08fa929f604f4043801901ae17cc53e92bb049e44b209ec7950c0e53ec7d485c713c22abc1c280b924520cac0438019120617cc07f92bb068e056a04ac08f162a2b64303879513c21ba45ce8aeb2a7253ec05e85cb09b2148489b808701ae0bc42f9892125760d1c22281a903c102160478b1515b2181c4f095a1010a0ff417c8095027a2c7c0d887250fc21f7c27a848d00ba0a0c2938aaf245639d453e86e10b42006209ec6070f2a27843a881ad104a1c2414d8714812b0be44f08b9d15d653ec09986e5069e1c4497b408595b22c54ad0808f0c0e1e5409e8085012a2c7c0d888170e4a1f843ef882b105213d426b848d245629f41cd91c50892074c01240958b8e5684303879513c21d4438485cb0b423ea4a7d84d9010e035c4a985f3012a4aec1a38442810b023c58a8ad915d6067c56c8b15173a181c047879529f62bacad089e10dd21d4405e85cb036e021418884d90a4244dc1d08448836f209414d8086827b2c54ad08aaf027a06b458f872509ea1d6c80341ad955e0e14303879513c21d44a2f86e10b96017419580871cca0a6c412413d962a2bac09e819f963e06c424b88291af104f61c295a10ea202f437f86e50656399205ed45f017a1a342b0855707e605a40cf400190ca000420281ad0dae06dc007813d0862102c1fe81d9085e181c5668a9b049e0434541838f06ea0c6410d8f7683b30ff4207840d081604f421886e9097239d437088a5048e2f243568acd06ee0c9c1a781d90b960e3c4b584710d5605d47bf42479cea10c4370824717920ce415888a52642094402e8693115642f41f194348973102c206840f15462a6c23b81d90963153405e41b78002101400786d7035a00041fe840f081604f440988190d3610341a78307121e0c9c4b588a30b8e10c437482b1036e26e454d87091b6e1c4c85e842f14d2172c06c86aa85633a7c5518b0b050e12e425d8111064a151c27641b78c0e24d448a840d081e0d3c20283fd08ee39d437085a11792172c7d494fb00d21c443238ee9198104f6218840b081a101420783fd022a04f40db8ab9156626d40d18ab0853b0ddc0ba923e834711dc2cf81a2836f06dc563829d153506de08a81b71cea091c56f829d93961c22123c47703b2304c26541d98b422f242e588a529f61ab41a786430e2220da0dbcaa3153a26c47488477034746b4a7d834f031b1c44360413d822a204c40c88a30d360d3c48a8935031a068c55c8ab3136a2ac49f9813c83470ff438481a3159a2b1c2e5869d01da34820d1c5a11d3e0ce40d187d10a0243ac323828700d23ea20d1cb6d171a0f1c0a78045267a191a0c6c11515462a7454d89b11d2204f623b8fa929f64034388870a8003219400088a681b71b0432187e101a712c441d40bda8be132a024c01502de15a2000c1ad0dae068c00080bd00920f04378854d0a762ae4ad38568817b0e641cd8385151629c41278aa2809306b434d86d7034600045668813161627242e3881b1032012414384b9097602f455c81b306720f543eb81d9049e29c205ec9c911521a4c09f8a710d8604f415782b1002a108c13140498d3627242e3881b10322a8c0248ab9036602dc19c86dc80932724a2f86e10672193402e9245050500062e384310dd221fc06d83c10de2153429d8569029e48bc00090bd085e02f41c784491352012205ec8fb1561012640c881300910006378887f1d6606dc1ed800115623c5454d40018c0e48bc2e3881910261ba40008449009302544aa895300910256417882b1af2025466040018b8e00044d89009017a26d2024c8e9078201248e2819a809311dc303882f1056)) (q (ReplayFast.packedGroup 6 0xa8c00082eb075903ee18581630176088442f8cef0e4e03ea07ac0d708a10216076800101ea484404281cd027a06cc559954515c106ce25f8d9b10ee272c40691ad048e2aea0c6c1d300c61b12042c0851b362aca042c4c70dd2366c43b88a5114e17c455f89b50d6210343c4834f11d2259c0c680630b0244a441d8a81009a10f47ea808481eb03b400081b315be4f0c585859f0be22c3c40d8819157252b426386e910ee3adc34d834f064e246c4ad80f5089e20b41758aa3070a0ccc91f90650ba646f44f183f5089103d60458931161617c44e480f507aa3cac54582eb15460e148de86d481eb2c2c2cf85f103b208ac41e8dcd29f20bac551833301ea217c0fe8244836703b40d99323097e21dc28386a90d6206dc40984df010f1ac440d834f114617c48de8711010d06de2cf8abf1632088440f87250706217c49a833b09e20e5c238845d23ce4bda0d9c0ed000206dc57281b307320e1454282eb153906ce5598405103620644de86e903861a6c0d981830c1602dc1028a9d06320bac54241c395661014260922f05d612aa0dbc4bf10ee06dc40c881b069e0e3c2f8859f0386021a0dbc8770ea22afc36686f30bed03b607682e303f606da10cc38d07b60e2c10c82da84df1f8406941b7836e01ba069c59b01a509461c1834f05061c4423c8dca848f0e0c49a83770e4a167c88a885f03ea05d4238927308b907ee07682e3060a01bc00088131032206c0fd80bc84870f6c1c582eb06d108660e783688413206c40c869b069e245400284790cc2149403485c283f71aa4151859f051e0f0492c813b07d20bac227836904360e2c0d6c357222a1b442288495052103b603780ed035a06dc56f41d98a6214cc68941cb8be22ed44ce859f193e20341c1837702ea217c7bf872d0d820e5c3688f950a66072a0d6c0ed035a01bc00084c703b20e3c4de8789114a229c406897b081e102c0fd8ae109364e6401888090436020480e41fb8a421e243a880bd0b424c841c1832706ee256c25281f110b611447bf86d101ae0a0c39c86610b8507c62d0885f02ea11c422e87410c6e25f20ecc001098e1ba425f899d0b3e17c43c48c9f101a0d3c1bb8967031a018ca7d858108e220d439a817510bd074e0fd824281db06b41d7806f0002131c4098819103603b456f859f017a1aa482c83c124b200ee1938009007503b640d8819102603b457089cd09be17c42cf8877010e0d3c0e1c2090e2103b63c4881b1032204c1d784c7017a16841e0869b011624d449880ed137a0e3c88a81c3150a086c3688451092a0e5a0e1c26505d609146478a9c81db0f042f892590d52102c10c8d2301da1a720d6c06f15ca4fdc1c781ad036f272c05e41ad961e2b942f88fe313aa445443b81ad1632207c39281f5069e0c1c1bb8c2110be34dc487826f0662070a0d8c557002906b63a880bd041a1034365419f8b460d2a0cdc71316bd04f66cd8abe810b0ab46cd81cf14cd01be5938001010a066c0e6806f05162fec5908b0d162e36bc8f0848d154e01ac9158a7480d71f7c3f0860b00d617fc42e8d4e80df0004042819b098e2c84145813d04ca516c0e693cb0b8e2c3458b8b7127320854037873d1b5e11648f084710942090c499895a833712cc08c828b071e2c845868a8f031f086c64c878c827b113c590828b071e2c3454784ef0a42461c10d8a5108e2216c3948125069904662598b5f0c9e1c4a042cae3164e1ba4000808505160e3c5908b0d051612fc2cf85f10fc21f7c1048c9f101a21dc4d640ff88e205d2042c28b010a2c9a065c4710be20cc40ba851506ee04cc8de408595c62c842638b0d0f12032c2f8859f106e20d44ce8311237e0212065c4bf016b0e3c043c7890a42167c40d881912f621dc34d8377069e09bc06f80d708dd021623287fc800b259c355400190ca0004182807d05d20d5c36b8431051e001404283fd07d2103c202840d017639d437080870546204c2d08c65065e0cc43808c60810b0004182807d010a2fd4151408580021b5c05a80bb278a000405a80bb07a201f43a88005051e109c218830505d21b5c4008b6d1e2e1a141b480cb010a17ac217830903ce093c2a0830b194e1c6a065c6d710021a145b6854d0ad219fc446818f0b31021637485a1010a093c85a82da816b1b5c3a8800500020a3c2138431060a0ba437484b1010e02142f5842f016a0c2435e40b596da079c4008685061215044468722810f02d4043919d06aa039438983c7027e4c4c1f980e7054a0f8205ac42107f612ec1b540858b4201f41ab830b07b60cac042873d190e16f43f087df0d5e1ab433285ff0c86203410240858e521c9c0168c33101a0f049148d33016a0a42016cc33101a0f042088c8e800b0004147830500fa0ba436b82e3000a0ff41f48405017600b404387d121d60214039408796da2e3471383c7078a058402282af002a12dc3b3808587563854116400580020ba4171828f060a01f4002802d99960a8a002c00105c601f492c80010dae01f41828431084e0a3c171874301760eb4002802d0fbe1f8417482e30bde167c1ab86e910fe170406f86350b7900b639e807d05c61d0c171807d226e0b6c0168253073e303c08c836c805b46b418587270e5202ec43b880d06ee03ec49789a506c500064328085005a2e14000808f162a2cb456c86070f2a) (ReplayFast.packedGroup 6 0xea005c38d07160b6c12783688003002c182807d000201bc009806301da0a8c40980651b3602ea032c28f01da0a8c1828065096216846328725065e02f40408d44817b0d4c70b832f016f0f0486e880d1011018e005830b07d20c1403e80010026229c03e8813054623bc5d6400b871e002a016c0b714e5002e000801300ca18540168063162a03a40768b1f0016318424680bd01e715342f040bd8e4a1684057885e8017018c000806f002603a40768b1f162a002c0328615098e02f429d854d0db615a4049867f1e6e178c28893950222249438e40e98002004c0168063158a2abc6f8822f17262c5430a8bad163e1c940748ac50666217c2d080a78a9a178a031c02d0002004c0058063014e52b45fa80ed1615029e30a80a71b36229434980ed1b66224a053c065101a1ba4409881901da2aec5fd952f014e0f0434d81830c1608145398319016f093c54640a78a7618c2031cb851d660ab45fa869300c62ae45518b0b014e2e4a031cbf500ca30cc40685c70dd22d7c55d8bfb154a0ccc20e874d0d3602dc3058182805b0004037801300ca002c37484b1005a278458a85a100c62c7c39280f902323184246922b14fa182c0358d4f01fe172c22c8835106e1994977843901e5046658f8b150962019426380bd902e1c942d089e10b8e1ba442f897b066202f407f8a7d049e2a5c18c80ab068206aa07fc5a100d6353c332827e81f300b458a806f0026018c58f8aaf019e12c205ec8150b42062408f8005072e1994238864102fa170a031c02d162a0004009800b096604640c78a96805b01bc00984b10002019400585c7098e1ba499083c1101a0ddc4768957017a00b40318b0b27862fd409883fd045e0db41ba80e9021a29c41d4860b01ba09948ea406386a62fec406932107820d3c4b38377125e0e0c26386e900c622942d080ff0e4a03e470b40ff8b421a4c4ab85c7094a03fa031cbfb264220341e0837712ae0e0c49a83af0b8e131c3748813094a1684091820900c61994320863d02fa140c23885c2824716845fd869301ff07c422886d1217a1ce400c8a72805b171c0168aa323c22c2a016c48b17f6203499083c1069e259c1bb892f005a229c20595690e4a385c2d080f9800a063442f402d97f64c8440683c106ee255c1c1881311461294552832b12f607c47bf9229191e00b422880eb070102f60098001017a03b62599053033502f60098001017a55c4551869308160ec205ec00100de004c08c84b300160194258880d26420f041a78967070624541d784c70dd21dc410387d325ca1f643ed81790a0212f42e485a108f219842e2400b871e2c3c59680010026002c3668abf0b8e1ba475b869316be2c6405e922f19a102f639288a7103e1d342d08efa8017004c037800109620194005854b0d5a22a463783fd2ad62c64633811907520c92032c1cd0232113a005c00b00de004c25885a1161e171c00084c7114a1a4c35788a725d610341bb892f12ae2d7c58c872518c2466442f88071b86074a005cb0f13aa004c0378001098e021403286f1017a2c6440f838306ee0d3c48d800b09ce093c54880d584360dea005c9570de212c42d08b0f13aa171c37485cb01f22a4400580ed29f6199423885bf01aa0e4a076cb0f13aa03b4141811b13ea07846cc40f98962168412780ed961e1c944ea86f701fe217a05ec001002602145878751023208348ba8a90810b1dcc62b81cc80cb2aa4ab58b0f0002004c30a806f0de2021458c80bd00ca2a4206dc4491322111205ec3a3047203a462f8c71091502163a8812d04190196554956b13aa046458c8725200e0cac2e7885e8027021426c8013010a01f458a8b2d0f122bac2f88b9d00021ba403280bd08ca048c3f087df019603b48948a9701b62c7c3928bd881db153c2a8905881b701f459689e1039e01ac53e40cb958a01f42f889e1170a2abc8de8b99050624741fa91ee817b021458a801300ca2b1403e8b2d15d617c44f08001098e1ba405e81a5080646f406d8a9702be2c7c39280ca81b71e24709831904dd02f603e87890be2278426386e91f02025606d87df0d81019603e8b2d15d617c45ce80011fc602f404a4005869e09440328004817b2b1405e8b1f0e4a2bac065c0af247d02f61758c58812b2b1403e85f113c22e1455791bd066602542ea8e6505c20942009c08509b2021458a8b2d15d62e74037800101da004c55780bd163e110403e878915d617c44bf8725173a2f644f084c70dd2032c18891a507ca034a05ec07d165a1e242f889e10002131c37480bd027a172c07c80db0a961a9c232812320b21f6c074854f233a44a400a8a970846304207cc07d034a04cc0af94ae802700040378085165a2c540768aeb173a0ebc03e8b2d0f1217c44f08001098e1ba405e86ff0b9604f406d86a708ca048c82c87e10e2203e42aa849903c6244c1c88159042a004c382863e827b02f403e866501be471a076c07d15d617c45ce8fe301da2abc09e8b1f102e1c9403e878915d617c45ce8fe30a42032e03e8aeb0be22e744f0923f222a032c8d89538827b01f43c48751017a0bac54b8319026645d43724133826606a422440ed80fa03b407dcde5163d03b63a880bd0dfe1b9420382f7200d021607680850176366c04282e301da0c1440982a30002090c182881b1032204c2cf828f01f6)))) (q (q (q (ReplayFast.packedGroup 6 0x27a40de92b306de09ec42b4081800200b43f980a080b70b8c3f9919d023e00fc15188c7113e0bfc31682e8807f03e405d8405065a033a016c28b000f006c4328007162a00b42f8860b00b62bac53e8ac5049e3162016c03f000e00044328b15046613644f087f30036231c413887f01022b1405783d11f023b6ca448059152e47cc1278b1f15d600b40ec86708103000401f800709b2219458a823313c21fcc463882710fe0ebc07c811f163e16842e580ed0e4a00b433882b900b24a0c10e868517821d0444f8ad908ce11c42dd93130b2a05d42a489170a02465a016c7250e7e1cf413f87030b460cc432d91d30695001e000803f000e181c040802d00b7000401f87f300b6028693a868480b71fcc8ce85eb118e016a040c001007e219400d88c701f247cc06387a7001e2b345aa8a82800f000400d803f01d2001c016c827005a0f040408d4b21ba0e0c495800f080a027619683d11ffe333a040d52f15761be42fb402d8fe6231c00784051d6e1a4c820809c800f0e3c08f8865005a1fcc8ce88c701020ff473a8685113e4c4c2c980a10b26147c1e78d4b078243741c18935069e2f242d083af06a60994076827d001202cc56f8e5b13961b7c3aa800703e902ce389824f0e3e29c40e880dd19b20d42004c377070644543bb8059029a0b340048174805b219408f85a10fe646744638b0b09be44542e5808101da02cc1fe889f079e4c4c2c980ff005a028207fc0dd25de065c1a8402d84ca00b45398ae1073e1942074c001007e1fcc3a880f90fa60a640078001007e1fcc4638827080a3adc6cd8c330d2602741e086f4813b14ec2b4889f029e0eda02dc89f2626164c38c871305fe045201fcb2710ca027402d803f0b424f2c512885e813b00fc00d8001013a03a431480fb8c2a03ea074c01b000202741c7805b007e03a42f5860715a203ee04988c70b2a13fc00a842101f61c8c09a8c411132388a07dc685113613aa074c3c10b424f2c42f86e9161a2c5c2e5833101da00c46a5827f135a0c1c9418d991242208204ec38f007e1a8402d803f0002168407485952796217c5fd832f06622c3404e93fd00020f042d088c70b9602cc44f83cf0d9e10345718b1709e2396a076c5a10cca5042074cae30d523cf2059c65b0d0a15bc2de82b908e2049204ec7db18821cfc39e8179013d016e00d8001118e14ec02d854d0ad242f49ca871f0b26027429d88c7016649f202dc05b013b14eca5c86930ad2003c0a7840511f5016e29d8001007e006c46380b301d2227c989809d01c60f3c02d40e383da2da204ec53b118e02cc44f93130b2603a40768557026a005202dc59301c60e3c2c9805b07fa02743498f3c813b15a423185092975016e45489b3088900fe00d8001007e47cc586802180422af201fc09d118e00fc1fe805b01f603fc1d4860506da0c94389936d04b216341d38853272a225c38f40ff84ea151a02dc09d007e1d44413840d081e168457185f10d5230a410688a4807f0e3c2d08751104e016c1a283c1114e30cc454869323e642f40ca8b0d007e086c7cb820c81f71ea412992690fd50276463853b01d247cc059889f07e24c4c04e82dd0b262da4aaf82d702da1d946bd83bd0a1a1522059c0e90a76310444c81690b1606c42b4401b8002006c1f480b310ca0c2c19580cf054603ec05d83d101760c2c19587f3209103ee1478725065637b408f40e38f822132067c7f301f21f4c05d8299180502ce145801b800202cc07d80e310ca006c5578b1f019e2c5200dc001016603ec071801b07b6209c07f8b851bbe046455184131549046607982ad19de0d6c3ad87570ea6168460c40ff81c60f6c3f988c7233a1c4c07f8aa313622a942d087770e4a020442f83fd081e10340188e7506ee1a140ba90ef08e22a6c3a08607068503fe1ed840b01031fcc46387c30d0a020207dc00100361fcc07c87d3170a0a640078ddf180503ce1e080ca8037219455380fb000202cc071801b279603ca07dc01b170a00045938aa71bbe0f6c3a88827083a032a079c5a116de217a00dcb2700022194059801b01c62a9c9e5871681c7231c29d854d0db615a48778a3101e617a430c8a2c80370004059801b154e102c3a883db104e0f0419580cba33e17da00dc001118e14ec2a680e90ad20fe40b480e30036164c38c871f0c3207a2059c86501660f6c37480ff01f62e146ef8119162a2e745758aaf163e491491482330e4a17c43c580ca823300041ed8ddf17b62e1461988a90d26046492c8a9d15c216840bb41198fe6231c29d889f0c56003a07dc0ff02322c5457580fb155d047e3f988c70a76000c93e4119800202cc3f9919d118e03fc08c83fd2ad239d4342889f2626000c17f840b15360a3454e4119800202cc07f88a90d261f0c2659259153a126c38b40ff800202cc413875101f22e1407f804318f903fe1568c331bbe0f6c260820d05da467c22183d1153103e63f988c7233a1f0c342889f2626164c2b887a9014103b638c871f27be15a2074c53b086d02ce59383db2ac6559445380b3157a0a4c05ec3d1086902ce00083db11521a4c02d88c70a7615a40b48c410103227c1e793130886164c059400190ca0002037d2f108421842032c1570425018e3be81ca80770cac2f88c210fee1cb46508392802716843548c8d20b2327c43b88a9101a) (ReplayFast.packedGroup 6 0x2af401581dd04b61084954405b80361d44003882715c622941b0846b193e0832016cdbb247e02fc07e40258382356200dcb0d007e006c1c7802513a22c5c3bb805e804b0e3c4e88b170eee016a00dc01b0d26001c00080251b36517455e802b827e025c3028113002a3d9c25d82de804b1d4400d803f0d4a1a8c3498007104e0004451820d05da04b40088b45154e29d409f8abc8037521401f4007804a000409b88a5000e00940008367003604dc34986991b3602ec014802b0ace19f2015c01b16da1cda014c5650cdd00964328007051e0c14000813710260094151836707b608641c5838d05d20da413682db0c021dc4279848d05c610fc8344025800204dc00d8007004a006c0038305000204dc40982a3103620641b38c87061600a41fe8405081e02ec015865d005a16847a182db18ce3554174402d86ce197416282e30b3e3d0c6e3869c8057517c34683f30a1d00a600088a9026d0096182881906ce0d5c21f86990d4a228c014869b01760f44221844509a21b54416882b0dde1bb423c8572800f219401281cd000204dc43f838f17f600ac0168061000e2c2c45286a50d46180c04a88a71a9602040354095859250b2040c66b0afa46d2035c8ab0c8654441f1862e800f21fc0008137004a0e3c01581cd005a01843018bfb000d018601581cd17f62c3c58c88a500bf1c94301875d12f6229c6a5852b09c20534a168ef109c900b643f8001026e00941c7802b039a2fec301802d1026001c585402d800204dc012887f00360e3c01581cd17f62c3c58c859d103a207c016805b1d6e00a455f405b903e207435288a312f613441708418805b1674572846b048d00ae0e68bfb16062bfc7b28afd101a25ec392939917ea00c4452806312fe103c205860904a202dc06f80aa804b21940124029a8be1a342b383f302d215a42c581dc804b017c00d8001026e009401580291b362ae4714802d00b614f40ee405b827e1464538402d99062a8a014c05f00d6000409b8789071e00a41c780808057000409b802500be01ac01593c1114900ae0008137071e00b2012c05f0c0601ac00d875100020cfc09b802506a6021c1c780610b8e00ac4e480951d6e2ae4050805b062e0f8c221844b07fa077c5c58d15027e0abc812828103b9028640c8120812b206c34986a511461a6c008892b14e2027409f8ab88057206c40c8603012a1f843ef882914521a6c05a80298056009c0149296812b180c89d800680c31d440168adf2782018475b848d15720a1ca2f84c700261a342b383f302d219549db889e805b180c0598006804b01ac00081371036206402f8603014200b4551840b070a1934647924509a208bc5d6877108622b34246857f099e13545148473004900b6000813700be180c04a89b10059025640d881908160e1404a87e10fbe20ac22484fd03ad02860358001026e017c0508aa319222b7a050c0b3000204dc40d881900be180c05087e10fbe20a4514869b016b075c19440b3897e26f2050c789000204dc02f913b012a02d454e40958f1244ec1c280818c06001a035c05f161e275400d8001026e01ac6cd8abf01020e3c0508095086213ec569847708d625ec453870707fa1034306838309c21bda050d56b114d020609b85df114901ae02f8b0f0ea2006c000813700d6020404a84fb15a656841c7846b041a0b9420682ed0df207742248abf027e175a04acbad18ae12cc12d825918ce29dc70181dd0bd24fc40898111096a0052040c00100be180c58789d50ea204dc43f956b155213a404a822f05ee1dc45d6848d15a635e4ad080810af2083495b86a51b0e19c204acaa90002323c09b4081961e275426386eb014101ae02f860313aa000409b887f0bbe2b949fb806b010e020431090691b0e0e3c24686710ee20b2c163822f04a609c454840878ee6317422740818c062c3c4ea87511de241a47f18d87091a1dc43b3822f04a62a441168399098e49dc1418955094641945d0406baad622a202fc865000204dc58189c500362bf404088a7114a1b4c20586931542021c02f806b027e29ba02fd2c500be2a249b28aca810f229c1fe8e75081e20343c489c516722b7424781a3193e02540bc868c810300045818afd0f1204dc0408087016603dc75a8acb00be20a4267848d0ee208d43b340b38f122eb4175822f15120e6495e405f8f12181c23b857319822fcc42c885b0e521c9c0c580590032049406b805e810f206c40c8afd138a1d4459c8bb315ba21dc1938383069e256c4b580b30e2253ec23b847101ee128c175906915120e6404340b38f1202cc56582eb15120b0c6e640b3938a330407a8fa881030004581813710362bf44e28aa10492102c1c28081016608bc3b88bad091a2b2c6bc8829014102ce00089ce8143131c5f98cc10172216442d8451125a1b9a040c385138a2ce45d98add0712021a00dc01b0515016e6c3827d0cd6417a01fc001160100b61c78006803721940008137071e2c04586860316422744003c7890a42203423591b312f60e0c20c84e128590006000801b000e01f40168865051e00fc02d80bb065a0f440408edb06d2093c87882da810302ec1518725025e0b8a02dc001000e01f4016803f10ca1fcc00d88c7233a020444f80a105c6016c2f782ff05d10286463889f2626164c07d8713217a038c38f9341037e)) (q (ReplayFast.packedGroup 6 0x3bea001c03300020e3c11288a1000a00740e68bfb035e377c0218c3f07fa37b40018aa316162ae45cd9245199e019447d40038e4a000c58c4043839a2fec5ce845510be126c0018aa316160c740c840038e521c9c3928aa515760f441ff80031be1001600091a100664f2c00086e9044a22845ce800502f63592002c1cd17f603b45908aa7161a2b8c58b80ef0dfe05945e680048067000445d8d11006600042f8811715c500ce00088bb1a22000411285a1022e06bc55e8ddf24d63fd41fe88bb00662ec45f2869303aa217c5718d4128fd00ce1c78b0d07a2377c0198aa716420a140cf89ae80670f446ef86e916421e2427e834b154e037c290811c80370894147847d05d1002623a80078cba16f42df8695271a02b47a982691f5a132429440038666165c50683b502ae0ee2000c87f0002001c001801b00120d9c03e86990b4219747a182db00660b1430082e91ece116c151836907164c2c3bd821b046e16841e090dd035a040a019c87f261601f41b3835700663d5c05d4033875e197434c83c1004b3e5401240098036001c00080091d6a0b147b38865010600be5c48bfb0c062bf454480d515fd0026000801b0006001c004886516123d3453e85a10cba16f401c80d701da11d44f08b15011e172c2d18471199e2b1401780258b4216f42389115074a0092017cb09071e00e406b89e10d2619cc34b802b08b62c7c0198a96801321fc00080070006006c4328009104e3d5c0174009938a2bf41e085a1222a03b40048f950b7e16f428a85a308e2016466783932892245c02180248013002420288fb0c723ada004c38f0b9603b42d083c1138a0d4c4138ab700860d84454805f15fe437408182830012087494185bb07a5017e4528361104e1d441068c9f2b422b747b38aca8087172c07685a1222a0f044e286930d5a1aa456e802b15fe352c0dd8383029a09f2017c65d0d321684187802e8037219400d402f807e156200dc003000e006c000887f005e0d9c03e8dc9061500be1ed8827005e27845848b15155e15b42d080390cba08cc19580df01ae0dfc2de809f07c611e4338827d0be61cfa017c827005e010c6438060808755c412485a10b3a19741878558805f0f6c413869915fa2a842d0832b0816217c39280f28007219400140298d461a942e7808a8007006c003802f0052010c00180bb1d6e01f2021c02f00020d9c03e8007003600a400180bb080a3edc16d828f0d2610fc0868f370bd21874021838b06d247cc02f4043800602ec1e8807d080a010c02fca312b4e1182021c00301760cb48f98d5106d100a6017807d07d222a4017830b06560f6c1f4807d00020d9c00d8007104e1a4c21f86a50052017c02180bb05a60f441d984431b360bcc15d83ef04cd010e3f980e526262104021405f800e006c3f98001012e3d9c3e987d10176432c77987a923be36a44288323056500a63498028805f001c00d802f0006209c000887f00d227845848b150ada2b14119805f163e0e3ca2280af00b23dfc1e8834b2912035c13f86711de22e74058845b15b101a6003801b005e01a40018405001d01a6003801b005e000c034806b001e442404e861a80d7001c00d802f000600041c7806b157602361e881a680d7000c02f800e80d300bc00080070036000c55b88a91b360e3c05e405fa3e63bca001c7f301ca017c2b2800280bf264c98983c70796108c154801500f6145c2b38654808700a42b4856700f500be0038001005e3ad4162856d0b8e3d9c03083850816010c14483330c062bfc064805e8087000401780610ada102c02140618c062a82021c01b000200bc00380b50ad900be00d8007000201845848b15155e010c58f8725070a08cc4f0882710fe0cac04a9303230225ec42f806904fe138426d86710a5a149c017855b17ad01a61c2832b06b608fc5cd835d08da023498180950e4a460442f827f09c202c43388d391216189c3b640438036001c0008043012e5112030c007104e000405080ab170a0184156846b186601a440f838300d60276495809c81171a8c35283070116243c4a280db03be1bb483585be8157006c00380a100020e3c27e80ab08d602d4ab4840d081601b41bb8383154602543bb872512f6138420c885f043a12540ba40b58fe622a434986bf06aa0c842b3868e81572bf45508aff0e4a102c6a5823d18421d32050c001000e006c3f988270ea21f4c14c8097170a377c1c782ad014211ac2fb8e6505da2d1454c40a198062ada04bc01b000e1fcc3e884c50d7e03948ce83550d1e4c4c1e38c350ace0c82035ca99157226d41c28725019222a435186a50c360b841bb848900d6217c2e7919a80d721744ac858e80d32a9455d838506663ac435280ca80c32bf45508ab715fe0e141998725019248fc02fc41d0e99008e3358022807f197434c810307822454012c5a10049006e432828b00362c9a012c5bf00d23fc200dcb0d004a00041e0801b000e209c58085a10cba16742ac4025961a017c2e38001003600fc9e5956316022c5c883877713a2180c6c38eb706a611ac018830706ee0e0c1c78919121e00944bd815d02021064062821d092a0e4a02fc001003600fc00388272796558c5808b17220e180c1a98ae30f62167c14b89f11de2016e235885f0e4202fc37d81df0d6900fe00d803f2ac6001c0008eb700b6) (ReplayFast.packedGroup 6 0x1c603580708107041407a4071932602940694029825a00a402dd3ef016d00a641380cb029a00a457f80b9138a0f9c02d80911a96134c58080b9196e198c33b86750cb60f9c44289c500661cc4413806b10161d644c980d308760b2c0068add176648fc36886930b9a0cbc278405b938a02e40418645154100a6413814d0c0642cc05e802f104e352c01183af007e032c132803300d6202c014402380da02c4079810300e2324483489f1114a008c3aa805a8053352c1d7803f01a2171c0698105019222a4195835b005248a2069c993003600540698423078d05360a680b9138a1b4c2fa414d84ca42cc045414baaca16ba03cc0c3018d00060008078827b000411d4139800216d209ac0010ba104c60008456825f00040cc412d80020682094c0011c7d049e00082d08247000414f411f80024c6a01bc001006d047600089d28233000427141178002059a088c00105790416000849e82070004a47410180022d6207fc00119e903f6000937281f70004a2a40f98002049a07bc00104c103d600083f681e700049ea40ef8002500a074c00107ad039600094ec81c70004a534071800201c206ac0011829034e0008e8e81a300044ee40cf80020de2065c001060503260008aac818f000417e40c580020bd2060c00114f502fe0008b2a817b000458e40b980022c1a05bc001166502d60008ad68163000457440af80022a52056c001158502ae0008680814f071c12088a306b502960ee851708c1028e000877129c208bc129829f02522ab2050c7e30cce220a04fc683014d027621b80978cb216a2048caa1081617d2047c0730ca9022e0008ac3294e0cb41e88d9b1d6e2d1426982ed07de24fc922831a8113102c3a540878b4e1aa44e58c2907120d8410640858b2a1e9c223407f811249c406940618cb6198c2a6909b00c101ae0b48d0f01c901961ca86070b6e351c6a7801910be11a4197833102ea0e4415083ed04ee2212030c54d0c2a165438d93950ad1017e2cf885f06620cbc61081f50d6a34da02cc3890ad5012664f8616808713f4266403380020ad2017c0011649009621b912b0c65008634f8e3920b1006e0ee800d8cfe0122004c60715a5001e1bb838307260a0c3308f94800b11943ff86c08007076432f83e31cd5000643280010006001c002868906ce0b14147800905460d9c30082e9058a10b41ab800d08b603541b4400d85461c9411285a116fa0c2a004c3050c020ba411285a1051e0d5c1b282191c9e0c2c1b4844f0656086c52883dd14aa0d34368827d0b721cca002c00700021a24003800100120894147800306ce001415187250cba16842df833d10bd00260008225000e0a3c0018367000a0c140e68009054619742d0835712fe03b42e58f950b7a0a84381809f08e205d43ed828b06920f3c1e880bb18b6447405287d080130a8c32e830b07b616841958f7f02ca1c941ab837f0e0625fc7ca85bd07a21c4428a809f121208fc95340058002001c0018367000a0f6c1c5838d09860b6c25481cf003500160008003000e001400080070d110016182822506ce19742d0828f06ae03b42e58f4d08fa3e542de82db05d2027c2388005039e0da422783190b5a23ac0484005851e027c185832b000a034428a83cf07a207bc39480bb00121cfc3b9844f02be1d9c21484ad04c500263ed828b0fa60a64100822f04621da43d78368800f000c0008009000e0b140418365005d001e0008003071e001c0048021001a0074586400d844a2f240768afd161611d432e8f950b4216f458781cd0aee00340198024801b1cac3968397001a06244a890890d1611ea019c2251e9a29c432e85a106a6228442f8efb0b0e2ae48c18425083e4bc43eb40258b422bf432e85bd01da2b7c02f869518a63eb477d802312be18f2010c003071e001c0048001044a0084000822501da2f242d0801d094e2ec45ab861f0d26217c1969449066254f455d865d08fa1764139402181da16840e680210cba00e423a8f950b7a027c667802500b2010a012c5a10cba16f423885cb01da2f240ba8025122e258434b8138804316840328b02800f00241a98003000208943a8803300422bf423a800706ca2b7a010c0010012000c03088b9003a12a46bb802080c300cc0438225071e0184032c521008703b4021911510be0cc428a825480c31d441a98225160611d4003836515c900ce450836517390026001838f0002089401980090bd60b1475a8061065616843018afd10be1c9457f84b30b661792004c01d071e089427e80090b42019457e864d15462c3c585865d08ea15dc2368f9506ee1fdc2f6885e80cb16840324009844a168400e822511420022034c65d0aee16f434a938d23563eb401185da80130e3c3a8800901da13f40328afd0c9a2a8c587865d08ea217c7ca85bd0aee1ffc0348085083501a622990890c861a2c060883b0a16052c0fe81ff080e0bea032d1150086217c1958aa11552197429085b080130024021805f95fa028c56f404390b6172c02c91150e4e049403f834c8067000c0828001044a000cab68b0d0b42217c39487271602172c02c81250071002642f832b1542002454e40038002148c000822500061684147830b065600cc08b86868067000c1454005843a0f8c06840038002148c00088bb114200cc00181af1a222e742f88ab30936))) (q (q (ReplayFast.packedGroup 6 0xd66ef80350fb6003c02891a72096030201acddf00661e74428845f0e9e003c1058051027a0f9c3db402b8f3a327430c80410292178c07088030f2500a604c879d195219ea000c00d0002006690680c680030004006805b241a034405e80b10d5249647f08135114a1034207849d0eaa0a72003c7b30b2a188c015804f073e12046d0807b03ce1622000c00d00b6003403880010052069401a800d0022483406880b50b42181c19c80ed21ba352c0dd8377123624fc13e83e3000e030430c80610126020a003c0190db243c2000c00d00e2004401987b30b2a00a401a800d00d60004039808b010500062d080d10c2a06940008093018203243058d4f065619948e7885f0fee0f8c39690dd1a96001a045c3a9010b044c1be40738d920212000c6150d920794085804f0e36000403940858216311a039c4812a520512014c00d0052016e90680b680530034038805b0052003400886e9241a034405a80af1a960f040dd891b0c0e0ce4076827d07c60c4c10b844b1492078202dc00d00e200a42e38035001a004402d80d1016a1e0c86e8d4b078206ec1bb891b127e243403080c10c2601cc1a980d90b420ce400c827d08d20f8c0ba91ce80e70f0486e80d1020a032491488a9065603ac3fb80a680c309943748827023601bc08280c901b60cac7bf81e080b7209c030842f00b50186413806f0086181c4dc8645153500a60088033001a0184014802f00520c02038d20d017901860198011001a018401a806b010604346288015084236dc017406ba41a0032030c7b30b2a0974257801500c2483401740618fe24cba02fc9bd0999016e4d484cc806b008c02f805b07a2038c05e80d1006a003202fc0c300b7007c0064051882e031a01fcf5d015d00d622284430b420cb41a580d71df61fdc39683970a8500a63d985950fe21b8c42884ff1c760052010c0b101c6496200fd20d015900360088033001a1e74010807d00a200d401f802905c60b6c2b08d2b0616009400f405181560086019800d0f3a00440108035007e00a42b0816f00e605bc2b0809b0066165421b85370a8a18cc401846100b6014404285050a39016e3ce832310a100a601f879d0052016c2a2863310060184038801480b700a403580350f3a155c02d40298f3a1654014863303d60c7c191936d0c1e16aa014c59500be0144282802880bf137498085570a260934190403f806a1e7401f856102de017c039c07308c1017e0f2816f0ac21e742ca86230b221c6c40186332256108c02f8850807f1e7401f8061002a01ac2a28633100601c618f884f0e1e2142035c79d002a00d402d808f0f3a200c153879280c300d43ce858d0aae016c2a28633100607ac0c2805f85b20b3a02dc07308c500fe2ca862308fe00a63078028806b1e742a68ca9193a00a40b784370a7215143f8868e80531e742d586248043008c0068751104e00841c380b1015a038c0458877168a0c342fb402180220034019879d00420e1c06094430159008630c809e801b00440198021001a031c1ab807d0c8a0c2c14580258fe201ac2c1919d07f6009400a400d80420044019800d016e27841f3802915d61fec65b88850cb619dc59387db0e62209c2c187d1233a1d642628511002a0ae495b856100f60ff412b8320805300442a680b7196e196c2b4806b164d00360088033001a00a458b802f0dd21cc441383e7016616dc5b18cb71a96134c2998ae30eb200fc64f8d4302361aea014c00d005e004400680330e62209c01a854d005242f42db842f135232dc5b18675007f29d401cc75905960b9a01ac011001a00a40308cb680530f9c645814a801b008400880330fe2160c8ce8015001a02f465b865b086d003600880330fe200842c1919d002a0694014806b0dd2209c00680d10162040c07c8fe11a960c1c193834f12da25ac4748039016a04743c194990f32433c2c284cf08d2192407880c9006a030201cc0f9002200cc3f88583233a005403587b30072020c01a842301ca559c23382b68073131c07c86e904ca00ac02680c101fa03947ea852f0cf100363f8919d0b06003201ac993002a15840f281090069003600a8561196e196c006402b8b2a051a014c7f100d615342b485450d1d00860108023830202da010c0ab0042004401180ad01c60232011c6e901860f9c55d89b515661fec08f8fe1110a19dc30b82cb058e350c17381ab1a961aea010c82700220e1c2a680ad01160cb41e88265239e020c85e80c0802304b400880b9241a004405c83e7161227140118033005232dc4428677018602442fa8ab709a6103401f8add1766327c2b5834f1a86246c13b81e08023004401586990c0600e432e830f01be035c7f88f571f22056448a813a802300ac011801100661e74859802101961e74654903f0496041a01fc79d00e218ec2b1801e80230044015d0b3016d004601980230f3a42cc0088021804202c2008c0232166209c132808b005211ac019879d0b8e32a48ef801503ba05bc0158569020a032432d8c33114e0cac7ca801107bd007e0b7810f003e14e2014c2c51ece3ad2011c12d00b600a477980330e62209c0118aff0172271455b8a8907ce31fc3c28887154219d433b866316c6352c2698b010eb201c410b843b15ba0b9c018805e8047209c0148ef30c0642cc07780bd007e352c0118083005e) (ReplayFast.packedGroup 6 0xbc00b802107a200c2010c001001a02fc00380bd044a008407c80b1179a00bc019801701a20094018c0ad084a46740914025800e08942d0838f065a3bec0aa85970fee0d2c39686b88043001c00680010ca60314363802107a20092010c0070002003432980c50d8e0084012d247015900860008007001a02fc05e877d044a168432980c501a20e3c0198731065a3bec66781550fee473c1a580c101ae093c01f81f6802b09ac112400d800e48341124007801a0004074800700f202ec00e800d018e0a8c000830500fa0b8c4098357002a20344ce91ad07050076063920d00620a2a006c001003a0f6c0198731001a02dc58f8b2d13c22abc3be83e70656056c44389af1cbe47f45b1846d0fc6009415082831c62249c1c1821f04720334894400d804200740068035139a054c552403587ce0f6c409877d03262fd445288870816103433a867713620a8414184e516c6249c29f875d225213dc8904021803a0f6c006800b80022754005401d800e000400e80b709b22c7c59689e100662d943be83e7110e030c8fe8b63158a2c9c3f180250cc619dc150803115d62ed40108175212a1a42018ccdf009d009611483eb030e0a0a00ec007000200cc398801d01a204c405e80bf0232229401280630161009600080bf17ea1a4c1fe877d0dd2171c01280c1021a18641ba8c810bcd009600080bf02622fd420681b90efa182c06e8031006a009418b83e30cae0b2c1a840358c1606e4115859b106a10e42988bdc80633dfc076885b0df900960dc80d100ce0a0c4c383830fde05fa00ec38f003a00c48fe8025139a2b843c380488063001c37480011632275457283e71fc21fec65b88850cee185c43b8d4b0057350c165834f05ce4b1a00ec01d005647f401289cd151a17d41f384d30f0e005418c87970bf21a6c624883a804b47f4409877d17ea0f9c65b8b63191614cc2fc85b7189200c489480248057099400e80330e62001c06191fd0056273455d83e70f0e16dc037934f054229cc1978927043e0b9a015d1fd04ca1df45fa83e7196e2d8c64585330bf216dc01880258422448200ec00113aa00cc39880070b6e483465b8b63004a19d401c8a76800f04b40008137000e003415584fd02a5003600081050019002e000956b0be9001e003838f000204dc21689a90016007405c8111017e0464235880d22524b1404a8d99082900761328ecd0f0a0ea4216838f135200ac5b191fd10262fd464687e307fa0db411781b50ec6216c72f880d09c9002e216838f000226a409b800b017202f408880bf02320304235880d00da045c90f877d012a0d3c04088e90d160132005cecd085a0e3c4d4802b16c647f43be87e3001629bc7d5861710b600c2005cbf5191a06e44068034800f001c08d838f000204dc00580d1017202f405f8119015e1df45fa88a50c060204206840f0d460e0c1a7809506b20112005c00b071e00045b1802b23fa1f8c85989c51eca44a445285510c2d002e8598a88800f046c1a98001026e0994028801d098e002c8598006805700048598b02803f00040158ae4803b000409b801f003a00043258b3923fa00ac8d6805300aa273457f93d3024213e202ac25f101a0dca029cacb29d62b3a015d1fd15ba26f4734880d08d600aa00ec0011632177c569801d15c90146000813725e20ff4453811921663d92027c54d06e101160f983150505010e34983208013010c81f8008808340fc0194037802a0e0a00dd19d003500d68fe8e69005746cc1c190ad050500a699080a100ad00962a690bc80430afc150892902ea48fc3968125043e0d3200ad1fd0f0e16dc1414011805e22d400b83c8801b02f45fa80be801703cc097400780022ce405985b71eca2b745818487176647f403f805880030004003800d0bf9001e0068001002a002c00682e3002200041ed838b06d200cc003828b05d217bc1ab80c7104e030c2668025017500762fd801c803f2ce407980b1017a02d400ec25f0529002e00083db002200340054015871a0b6a008c12d001b0e3c000c001003a049a000c00d00b6003400c8001002a003400880b1020a4962008c8270086050c2f8803680030054000800d006600441e1801f00420ea402d925907fa1942010c79d18b9007e2d082e3016232ec5354011803e000400a8033001a0044010805b00321d440198827022a00a4058842b1cb500a6043805e80431e7462e85950c460b0423f93370212108c2198170803f0054011800d001e030c010401580660044000800d002a00a4015801f07521b243ce8c9d010a2d7c2178099104e26a40208769045e081c01a87db02820f3c44280c90656466a020c4cd016d00d63ce820704061d3c2418101028100ae01980110002003400a80290f3a1b245af8053003e1d2419b855d013200ac3f888031ce2058464e915f17e20674054402b8f3a32a464e8da902d6457c5f880e7033a01dc28d84830e9e1f440a8401f80660044000800d002a00a43ce86c916be00d400f8c9d253a00ac3ed8b6314220302015c02b075208bc1ec80411bbe157a020c11304b20dbca4380e700ee01d424182270e9d00d602880ba80571da462e822f170a377c1ad855e802b00cc3ce8ca9002a18ec3b38989090a40fc64e876923be0a9c13c822f00aa0cd401580350082200c02283cc80831e74428845f056d)) (q (ReplayFast.packedGroup 5 0xcc0578019005e001c5fc80010146088c5d5934480330024064832b071e00cc39880070ea202b409480d507a20062008c001001202fc00380110f2a010405a40118012003c064840b0656001c00080bf01a20e3c0198f7f248a08f44538c8f0d3608bc81f82830ee202d4239857b091a181c267400f8012000405f800700360044007401b8f2e1e540579365016900461a98009000202fc068838f0066001c3a8880d0e9202bc18c801126420f042d0834f07060ddc474892f1e4a006c076801f07c60a0c19c86611a9e012a00fc38f0002004400483c1017e2034990834f11d20d4c00380330e9202bc18c875106ee24bc792801b01da246c225903f016a083caa0401b8c0e182c02540118012000405f80070066002c3a480af0632003405a801101820ea406e812b19260e7200ccccf24720eca007c365016d002e00380010e9203ea004c3e7110e07240008b630fb60f9c443865b0012003c0678137004648345578b270656025ca44856103ca1f448a792d30e3d002600480190042007a004c009001e0f9c4438b6303921f6c32d800100522c9c331801a8013009c004800f07ce0e3c0198731000e1d4444380210cb62d8c8598c7501121f6c0158aa68013003c01980070002002c5968009044900ae04e809080532cb44f08aaf0bba2b12005c8a1001e0e3c0054027801e377c4508b8507ce0e3c1a580270be900962128025024d003e906800e80430f9c1c788870cd247f464584d3101a00a200cc3e7071e00044ea8ae50ff6358c65b80191109003e007822507ce0004443865b16c61f6c015801f026e0274593401f844a00ac1c7802123fa0f9c4438b630a661f6c645865b0c2e327c00f809d15c500ae1c7802123fa0f9c4438b630a66322c061802300922aca010c00107ce0e3c4438b630a66322c5968ae51ac6006664f85f509a619dc30b840d0055003e00383e7071e00cc0618b6319161f6c007801700220ea4042809702e629d40068da519562b4442d8064802f1d240034011827e183421081dc801b0104003c007044a006401083db000e089400680d1017a03242d0832b08da004407c80b1179a175401d83768023001c01083db0066003405e8001017e08942d0802f002e1cc4064832b0fee217c01a83d1015a467401880110672198405a8d4f0c2a030401e82d480230034003800100420f6c0198731017a02fc064832b044a16843fb885f006a0f4405683e30e5a3dfc068812505423024493821f29260ff400840358e5a0cac3be80d1135e056c1a580d7072e07dc0c481f88063000406281da8043008400680c6804b00046db81228043001c0008033001a) (q (ReplayFast.packedGroup 4 0xda002c0030066001c00280ba800f000c03c40058006031c65b801d0cda0d9a001c007000200cc00480bf00061dcc3cb8795015e02d400280b7038a04e2002c009000202fc0018797015e00340588033002e03240078c20800700241c78001001a02c405f800b01920cac61091fb1efe000c8d6840b13c632446478381001d000e1c7800900020034058800b01920cac7bf91fb01f2040c05f80d100661cc4003875100060012007d1fb000e1d448d6880d191e48cc1bb400b80120e3c000800d016203e408180bf00661cc40038751001602dc11280ed00d2005c05783190266003c01280ac801f0f441968597199e112c8e781e1123624741a78fe30a69002e1a98009071e000400680b101f202fc0688033000e1d4443b91ad101a0ddc1838383121a24bc4908749015e0c64792800b00ba011c007828303b215ec6e6400f90ee0f8c10b844b224200b40f0400b800e00cc004800d016203e4000800b017e203443b91ad06ee253c47683af0e6202d4009804b0f4203dc89b865b0a5e169423d844d00863eb2006c009000202fc0198007001a1e5481f80b4801b002400880b7044a003c064832b071e00cc3988f7f001a02d419c801914aa0344141898b04ca000405f80070ea2197c8d780ff1b9a154c41240198012004405b838f001e) (ReplayFast.packedGroup 1 0x6031c1f38001002a01f2000c003018e0014000830505c60d5c43b91ad101a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314595 : (runProg 6 (evenMask 217) (s2314595,get4 s2314595 0) p2314595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2012 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h32 h42 h53 h58 h59 h61 h64 h96 h119 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2314595 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2788,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z814 u145 145),Z3960,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u32 Z1536 32),(R u42 Z2234 42)⟩,⟨⟨(R u7 Z287 7),Z3178,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z987,Z4034,Z987,Z987⟩,Z1731,Z2363⟩,⟨⟨Z499,Z3385,Z499,Z499⟩,⟨(R u71 Z1144 71),(R Z4142 u53 53),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1852,Z2464⟩,⟨⟨(R u6 Z642 6),Z3810,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1380 32),Z2033,Z2654⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2829 u53 53),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,Z3976,Z872,Z872⟩,Z1571,Z2266⟩,⟨⟨Z315,Z3211,Z315,Z315⟩,⟨Z1032,Z4069,Z1032,Z1032⟩,Z1768,Z2389⟩,⟨⟨Z532,Z3472,Z532,Z532⟩,⟨Z1196,(R Z4158 u53 53),Z1196,Z1196⟩,(R u6 Z1909 6),Z2486⟩,⟨⟨(R u70 Z679 70),Z3899,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1410,(R u57 (R u42 Z2070 42) 57),Z2676⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2897,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z916,Z3998,Z916,Z916⟩,(R u32 Z1601 32),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u1 Z383 1),Z3298,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1067 6),Z4087,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1796,Z2411⟩,⟨⟨Z570,Z3546,Z570,Z570⟩,(R u26 Z1275 26),(R u70 Z1947 70),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z721 71),Z3921,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1462,(R (R (R u42 Z2141 42) u58 58) u170 170),Z2692⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u122 (R u121 Z2973 121) 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z949,Z4014,Z949,Z949⟩,(R u65 Z1673 65),(R u42 Z2334 42)⟩,⟨⟨Z448,Z3324,Z448,Z448⟩,⟨(R u70 Z1103 70),Z4126,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1831,Z2431⟩,⟨⟨Z609,Z3665,Z609,Z609⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1988 71),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z761,Z3937,Z761,Z761⟩,Z1491,(R (R Z2217 u105 105) u123 123),Z2766⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2794,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3964,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1540 32),(R u42 Z2238 42)⟩,⟨⟨(R u7 Z297 7),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z994,Z4040,Z994,Z994⟩,(R Z1744 u106 106),(R Z2376 u106 106)⟩,⟨⟨Z506,Z3422,Z506,Z506⟩,⟨(R Z1158 u119 119),Z4146,(R Z1158 u119 119),(R Z1158 u119 119)⟩,Z1880,Z2470⟩,⟨⟨(R u6 Z650 6),Z3818,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1385,Z2042,Z2658⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2862,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z895 u90 90),Z3980,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1576,(R Z2270 u106 106)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1039,Z4073,Z1039,Z1039⟩,Z1773,Z2394⟩,⟨⟨(R Z550 u140 140),Z3495,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R Z1215 u96 96),Z4162,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u6 Z1918 6),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z691 7),Z3903,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1423 u90 90) u96 96),(R u57 Z2078 57),Z2680⟩⟩,⟨⟨⟨Z162,Z2903,Z162,Z162⟩,⟨Z925,Z4002,Z925,Z925⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),Z2304⟩,⟨⟨(R u65 Z399 65),Z3307,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),Z4104,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1800,Z2415⟩,⟨⟨Z577,Z3613,Z577,Z577⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),Z1952,(R u122 Z2582 122)⟩,⟨⟨(R u71 Z729 71),Z3925,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1478 u125 125),Z2181,Z2697⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3052,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z957,Z4020,Z957,Z957⟩,(R u42 Z1695 42),Z2339⟩,⟨⟨Z474,Z3351,Z474,Z474⟩,⟨(R u7 Z1116 7),Z4130,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1835,Z2435⟩,⟨⟨Z616,Z3690,Z616,Z616⟩,Z1356,(R u71 Z1999 71),(R (R (R Z2642 u113 113) u119 119) u123 123)⟩,⟨⟨(R Z786 u96 96),Z3942,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1496 32),(R (R Z2222 u105 105) u123 123),Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2805,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z850 26),Z3968,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1545,Z2242⟩,⟨⟨(R u71 Z303 71),(R u122 Z3197 122),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1000,Z4044,Z1000,Z1000⟩,Z1749,(R Z2381 u106 106)⟩,⟨⟨Z516,Z3430,Z516,Z516⟩,⟨(R u32 Z1172 32),Z4150,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1886,Z2477⟩,⟨⟨(R u70 Z664 70),Z3825,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u26 Z1389 26),Z2049,Z2662⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2872,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z900,Z3986,Z900,Z900⟩,(R Z1582 u96 96),(R Z2275 u106 106)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R Z3259 u119 119) u123 123) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1048,Z4078,Z1048,Z1048⟩,Z1778,Z2399⟩,⟨⟨Z557,Z3505,Z557,Z557⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4166,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,(R u6 Z1924 6),Z2541⟩,⟨⟨(R u7 Z700 7),Z3909,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1449 u157 157),(R u42 Z2122 42),Z2684⟩⟩,⟨⟨⟨Z188,(R Z2908 u119 119),Z188,Z188⟩,⟨Z931,(R Z4006 u53 53),Z931,Z931⟩,(R u1 Z1647 1),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u26 Z424 26),(R Z3315 u96 96),(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u70 Z1089 70),(R Z4108 u53 53),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1821 u164 164),Z2420⟩,⟨⟨Z590,Z3641,Z590,Z590⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u7 Z1967 7),Z2594⟩,⟨⟨Z739,(R Z3929 u53 53),Z739,Z739⟩,(R u32 (R u26 Z1482 26) 32),(R (R Z2193 u59 59) u171 171),(R (R (R Z2747 u113 113) u119 119) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u122 Z3092 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z973 u148 148),Z4025,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u42 Z1701 42),Z2343⟩,⟨⟨Z481,Z3372,Z481,Z481⟩,⟨(R u7 Z1124 7),Z4134,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1842,Z2444⟩,⟨⟨Z625,Z3750,Z625,Z625⟩,(R (R Z1372 u89 89) u123 123),Z2012,(R (R (R Z2646 u113 113) u119 119) u123 123)⟩,⟨⟨(R u1 Z795 1),Z3946,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,(R u42 Z2226 42),Z2780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2814,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z858,Z3972,Z858,Z858⟩,Z1550,Z2256⟩,⟨⟨(R u71 Z311 71),(R u122 Z3202 122),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z4063,Z1004,Z1004⟩,Z1757,Z2385⟩,⟨⟨Z526,Z3446,Z526,Z526⟩,⟨(R u32 Z1181 32),Z4154,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1895,Z2482⟩,⟨⟨(R u70 Z673 70),Z3895,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1393 32),Z2060,Z2666⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z2883 u64 64) u184 184),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,Z3992,Z907,Z907⟩,(R u32 Z1589 32),Z2280⟩,⟨⟨(R u1 Z376 1),Z3292,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1057,Z4083,Z1057,Z1057⟩,Z1786,Z2407⟩,⟨⟨Z561,Z3521,Z561,Z561⟩,(R u57 Z1234 57),(R u70 Z1940 70),Z2551⟩,⟨⟨(R u7 Z706 7),Z3915,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1453 u61 61) u157 157),(R u42 Z2132 42),Z2688⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z2926 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z939,Z4010,Z939,Z939⟩,(R u1 Z1656 1),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u26 Z433 26),Z3319,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u70 Z1097 70),Z4112,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1826,Z2425⟩,⟨⟨(R Z601 u5 5),Z3647,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1339,(R u7 Z1974 7),Z2610⟩,⟨⟨(R u32 Z751 32),Z3933,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u26 Z1486 26),Z2201,(R (R (R Z2752 u113 113) u119 119) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3096,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z981,Z4029,Z981,Z981⟩,(R u42 Z1710 42),Z2353⟩,⟨⟨Z490,Z3378,Z490,Z490⟩,⟨(R u7 Z1130 7),Z4138,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1848,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z633,Z3756,Z633,Z633⟩,(R u32 (R u26 Z1376 26) 32),Z2022,Z2650⟩,⟨⟨(R u1 Z804 1),Z3952,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1530 u90 90) u96 96),Z2230,Z2784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2791,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z821 65),Z3961,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1537 32),(R u42 Z2235 42)⟩,⟨⟨(R u7 Z293 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z990,Z4036,Z990,Z990⟩,(R Z1741 u106 106),Z2365⟩,⟨⟨Z500,Z3386,Z500,Z500⟩,⟨(R u71 Z1148 71),Z4143,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1875 u5 5) u53 53),Z2466⟩,⟨⟨(R u6 Z644 6),Z3811,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1381 32),Z2034,Z2655⟩⟩,⟨⟨⟨Z35,(R Z2830 u53 53),Z35,Z35⟩,⟨Z875,Z3977,Z875,Z875⟩,Z1572,Z2267⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3231,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,Z4070,Z1034,Z1034⟩,Z1769,Z2390⟩,⟨⟨Z534,Z3488,Z534,Z534⟩,⟨Z1202,(R Z4159 u53 53),Z1202,Z1202⟩,(R u6 Z1912 6),Z2487⟩,⟨⟨Z682,Z3900,Z682,Z682⟩,Z1411,(R u57 (R u42 Z2072 42) 57),Z2677⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2900,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z919,Z3999,Z919,Z919⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u1 Z386 1),Z3301,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1069 6),Z4088,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1797,Z2412⟩,⟨⟨Z574,Z3548,Z574,Z574⟩,(R u26 Z1277 26),(R u70 Z1949 70),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z723 71),Z3922,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1468,(R (R (R u42 Z2142 42) u58 58) u170 170),Z2693⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u122 (R u121 Z2974 121) 122),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z950,Z4015,Z950,Z950⟩,(R u65 Z1679 65),(R u42 Z2335 42)⟩,⟨⟨(R (R Z471 u90 90) u106 106),Z3325,(R (R Z471 u90 90) u106 106),(R (R Z471 u90 90) u106 106)⟩,⟨Z1105,(R Z4127 u53 53),Z1105,Z1105⟩,Z1832,Z2432⟩,⟨⟨Z610,Z3666,Z610,Z610⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z1991 71),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z769,Z3938,Z769,Z769⟩,(R u32 (R u26 Z1492 26) 32),(R (R Z2219 u105 105) u123 123),Z2767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2800,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z3965,Z845,Z845⟩,(R u32 Z1541 32),(R u42 Z2239 42)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z995,Z4041,Z995,Z995⟩,(R Z1745 u106 106),(R Z2377 u106 106)⟩,⟨⟨Z507,Z3424,Z507,Z507⟩,⟨Z1163,Z4147,Z1163,Z1163⟩,Z1881,Z2471⟩,⟨⟨(R u6 Z651 6),Z3820,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 (R u26 Z1386 26) 32),Z2043,Z2659⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2863,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z896 u90 90),Z3981,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1578,(R Z2272 u106 106)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,Z4074,Z1041,Z1041⟩,Z1774,Z2395⟩,⟨⟨(R Z551 u140 140),Z3498,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R u57 (R u26 Z1220 26) 57),Z4163,(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,(R u6 Z1920 6),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z694 7),Z3904,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1424 u90 90) u96 96),(R u57 Z2080 57),Z2681⟩⟩,⟨⟨⟨Z163,Z2905,Z163,Z163⟩,⟨Z926,Z4003,Z926,Z926⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),Z2306⟩,⟨⟨(R u65 Z405 65),(R Z3312 u96 96),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z4105,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1804,Z2416⟩,⟨⟨Z578,Z3632,Z578,Z578⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),Z1958,Z2583⟩,⟨⟨(R u71 Z730 71),Z3926,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1479 u89 89) u125 125),Z2188,Z2698⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u122 Z3089 122),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z958,Z4022,Z958,Z958⟩,Z1696,(R u42 Z2340 42)⟩,⟨⟨Z477,Z3352,Z477,Z477⟩,⟨(R u7 Z1118 7),Z4131,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1837,Z2437⟩,⟨⟨Z618,Z3696,Z618,Z618⟩,Z1365,(R u71 Z2002 71),(R (R Z2643 u113 113) u119 119)⟩,⟨⟨(R Z789 u96 96),Z3943,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1497 32),Z2223,(R Z2776 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2811,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z852,(R Z3969 u53 53),Z852,Z852⟩,Z1546,Z2243⟩,⟨⟨(R u71 Z308 71),Z3198,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1001,Z4045,Z1001,Z1001⟩,Z1751,Z2382⟩,⟨⟨Z519,Z3441,Z519,Z519⟩,⟨(R u32 Z1174 32),Z4151,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1889,Z2478⟩,⟨⟨(R u70 Z667 70),Z3854,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u26 Z1390 26),Z2051,Z2663⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2875,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z902,Z3987,Z902,Z902⟩,(R Z1583 u96 96),Z2276⟩,⟨⟨Z368,(R (R Z3260 u123 123) u125 125),Z368,Z368⟩,⟨(R Z1051 u69 69),Z4080,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1780,Z2401⟩,⟨⟨Z558,Z3506,Z558,Z558⟩,⟨(R u57 Z1229 57),Z4167,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1925 6),Z2545⟩,⟨⟨(R u7 Z701 7),Z3910,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1450 u61 61) u157 157),(R u42 Z2124 42),Z2685⟩⟩,⟨⟨⟨Z189,(R Z2909 u119 119),Z189,Z189⟩,⟨Z933,Z4007,Z933,Z933⟩,(R u1 Z1650 1),(R Z2324 u105 105)⟩,⟨⟨(R u42 Z425 42),(R Z3316 u96 96),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1091 70),Z4109,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1823 u164 164),Z2421⟩,⟨⟨Z592,Z3642,Z592,Z592⟩,Z1322,(R u7 Z1968 7),Z2601⟩,⟨⟨(R u32 Z745 32),(R Z3930 u53 53),(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1483 32),(R (R Z2194 u59 59) u171 171),(R (R (R Z2748 u113 113) u119 119) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u122 Z3093 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z975 u148 148),Z4026,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u42 Z1704 42),Z2345⟩,⟨⟨Z484,Z3373,Z484,Z484⟩,⟨(R u7 Z1126 7),(R Z4135 u53 53),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1845,Z2450⟩,⟨⟨(R Z627 u69 69),Z3752,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1373 u123 123),Z2016,Z2647⟩,⟨⟨(R u1 Z798 1),Z3949,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,(R u42 Z2227 42),Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2815,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z860 26),Z3973,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1552,Z2257⟩,⟨⟨(R u71 Z312 71),(R u122 Z3203 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1005,Z4065,Z1005,Z1005⟩,Z1758,Z2386⟩,⟨⟨Z527,Z3469,Z527,Z527⟩,⟨Z1186,Z4155,Z1186,Z1186⟩,(R Z1900 u69 69),Z2483⟩,⟨⟨(R u70 Z674 70),Z3896,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1394 32),Z2061,Z2667⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z2884 u64 64) u184 184),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,Z3995,Z909,Z909⟩,(R u32 Z1590 32),Z2283⟩,⟨⟨(R u1 Z377 1),Z3293,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1060 6),Z4084,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1789,Z2408⟩,⟨⟨Z563,Z3522,Z563,Z563⟩,(R u57 Z1235 57),(R u70 Z1941 70),Z2560⟩,⟨⟨(R u71 Z714 71),Z3916,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1454 u61 61) u157 157),(R u42 Z2135 42),Z2689⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z2927 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z942,Z4011,Z942,Z942⟩,(R u1 Z1659 1),Z2329⟩,⟨⟨(R u42 Z434 42),Z3320,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u70 Z1099 70),Z4123,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1828,Z2427⟩,⟨⟨(R Z602 u5 5),Z3651,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1976 7),Z2613⟩,⟨⟨Z752,Z3934,Z752,Z752⟩,(R u26 Z1487 26),Z2203,Z2753⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3097,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z982,Z4030,Z982,Z982⟩,Z1716,Z2357⟩,⟨⟨Z493,Z3380,Z493,Z493⟩,⟨(R Z1132 u151 151),Z4139,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1849,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u6 Z635 6),Z3757,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u26 Z1377 26),Z2023,Z2651⟩,⟨⟨(R u1 Z806 1),Z3955,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1533 u90 90) u96 96),Z2231,Z2785⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2792,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z824 65),Z3962,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1538 32),(R u42 Z2236 42)⟩,⟨⟨(R u7 Z295 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z991,Z4038,Z991,Z991⟩,Z1742,Z2369⟩,⟨⟨Z503,Z3388,Z503,Z503⟩,⟨(R u71 Z1150 71),Z4144,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1876 u5 5) u53 53),Z2467⟩,⟨⟨(R u6 Z647 6),Z3816,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1382 32),Z2035,Z2656⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2832 u53 53),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z884,Z3978,Z884,Z884⟩,Z1573,Z2268⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z4071,Z1035,Z1035⟩,Z1771,Z2392⟩,⟨⟨Z537,Z3489,Z537,Z537⟩,⟨(R Z1210 u96 96),(R Z4160 u53 53),(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u6 Z1914 6),(R u57 Z2490 57)⟩,⟨⟨Z686,Z3901,Z686,Z686⟩,Z1421,(R u57 (R u42 Z2074 42) 57),Z2678⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2901,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,Z4000,Z921,Z921⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R Z391 u137 137),Z3302,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1071 6),Z4089,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1798,Z2413⟩,⟨⟨Z575,Z3550,Z575,Z575⟩,(R u26 Z1283 26),(R u70 Z1950 70),(R u122 Z2578 122)⟩,⟨⟨(R u71 Z726 71),Z3923,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1476 u89 89) u125 125),(R (R (R u42 Z2143 42) u58 58) u170 170),Z2694⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u122 (R u121 Z2977 121) 122),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z4017,Z951,Z951⟩,(R (R Z1687 u105 105) u113 113),(R u42 Z2336 42)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3327,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨Z1110,Z4128,Z1110,Z1110⟩,Z1833,Z2433⟩,⟨⟨Z612,Z3670,Z612,Z612⟩,Z1353,(R u71 Z1993 71),Z2630⟩,⟨⟨Z772,Z3940,Z772,Z772⟩,(R u32 (R u26 Z1493 26) 32),(R (R Z2220 u105 105) u123 123),Z2768⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2801,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u26 Z847 26),Z3966,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u32 Z1543 32),Z2240⟩,⟨⟨(R u71 Z301 71),(R u122 Z3195 122),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z998,Z4042,Z998,Z998⟩,Z1746,(R Z2378 u106 106)⟩,⟨⟨Z510,Z3425,Z510,Z510⟩,⟨(R u32 Z1168 32),(R Z4148 u53 53),(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1883,Z2473⟩,⟨⟨(R u6 Z653 6),Z3823,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 (R u26 Z1387 26) 32),Z2045,Z2660⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2866,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z897 u90 90),Z3982,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1579,(R Z2273 u106 106)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3247,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,Z4075,Z1043,Z1043⟩,Z1775,Z2396⟩,⟨⟨(R Z552 u140 140),Z3500,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4164,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,(R u6 Z1921 6),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z695 7),Z3905,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1427 u90 90) u96 96),(R u57 Z2081 57),Z2682⟩⟩,⟨⟨⟨Z164,(R Z2906 u119 119),Z164,Z164⟩,⟨Z928,Z4004,Z928,Z928⟩,Z1640,Z2311⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z3313 u96 96),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1077 6),Z4106,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1812,Z2418⟩,⟨⟨Z579,Z3633,Z579,Z579⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u7 Z1962 7),(R u122 Z2585 122)⟩,⟨⟨(R u71 Z732 71),Z3927,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2191 u59 59) u171 171),Z2699⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u122 Z3090 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z963,Z4023,Z963,Z963⟩,(R u42 Z1698 42),(R u42 Z2341 42)⟩,⟨⟨Z478,Z3353,Z478,Z478⟩,⟨(R u7 Z1120 7),Z4132,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1839,Z2439⟩,⟨⟨Z619,Z3746,Z619,Z619⟩,(R (R Z1370 u89 89) u123 123),(R Z2005 u119 119),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z790 u96 96),Z3944,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u26 Z1499 26),(R u42 Z2224 42),(R Z2777 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2812,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z854 26),(R Z3970 u53 53),(R u26 Z854 26),(R u26 Z854 26)⟩,Z1547,Z2254⟩,⟨⟨(R u71 Z309 71),Z3200,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1002,Z4046,Z1002,Z1002⟩,Z1752,Z2383⟩,⟨⟨Z521,Z3443,Z521,Z521⟩,⟨Z1176,Z4152,Z1176,Z1176⟩,Z1890,Z2480⟩,⟨⟨(R u70 Z668 70),Z3866,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u26 Z1391 26),Z2054,Z2664⟩⟩,⟨⟨⟨Z88,(R (R Z2880 u64 64) u184 184),Z88,Z88⟩,⟨Z903,Z3988,Z903,Z903⟩,(R Z1584 u96 96),Z2277⟩,⟨⟨(R u1 Z370 1),(R (R (R Z3263 u119 119) u123 123) u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z4081,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1783,Z2404⟩,⟨⟨Z559,Z3517,Z559,Z559⟩,(R u57 Z1231 57),(R u70 Z1935 70),Z2547⟩,⟨⟨(R u7 Z703 7),Z3911,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1451 u61 61) u157 157),(R u42 Z2126 42),Z2686⟩⟩,⟨⟨⟨Z190,(R Z2910 u119 119),Z190,Z190⟩,⟨Z935,Z4008,Z935,Z935⟩,(R u1 Z1653 1),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u42 Z428 42),Z3317,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u70 Z1093 70),Z4110,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1824 u164 164),Z2422⟩,⟨⟨Z596,Z3644,Z596,Z596⟩,Z1334,(R u7 Z1971 7),Z2606⟩,⟨⟨Z746,Z3931,Z746,Z746⟩,(R u32 Z1484 32),(R (R Z2195 u59 59) u171 171),(R (R Z2750 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 Z3094 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z976 u148 148),(R Z4027 u53 53),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1705,(R u42 Z2346 42)⟩,⟨⟨Z486,Z3375,Z486,Z486⟩,⟨(R u7 Z1127 7),Z4136,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1846,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R Z628 u69 69),Z3753,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1374 u89 89) u123 123),Z2017,Z2648⟩,⟨⟨(R u1 Z800 1),Z3950,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1528 u90 90) u96 96),Z2228,Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z863 26),Z3974,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1553,Z2258⟩,⟨⟨(R u71 Z313 71),Z3204,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4067,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1760,Z2387⟩,⟨⟨Z528,Z3470,Z528,Z528⟩,⟨Z1190,Z4156,Z1190,Z1190⟩,(R Z1901 u69 69),Z2484⟩,⟨⟨(R u70 Z676 70),Z3897,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1395,Z2062,Z2674⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z2885 u64 64) u184 184),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z911,Z3996,Z911,Z911⟩,(R u32 Z1592 32),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u1 Z379 1),Z3295,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),(R Z4085 u53 53),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1794,Z2409⟩,⟨⟨Z567,Z3524,Z567,Z567⟩,(R u26 Z1272 26),(R u70 Z1944 70),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z717 71),Z3919,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1456,(R (R (R u42 Z2138 42) u58 58) u170 170),Z2690⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u57 Z2928 57),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z945,Z4012,Z945,Z945⟩,(R Z1661 u161 161),(R u42 Z2330 42)⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3321,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,⟨(R u70 Z1100 70),Z4124,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1829,Z2429⟩,⟨⟨(R Z604 u5 5),Z3661,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1977 7),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u32 Z755 32),Z3935,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u26 Z1488 26),Z2205,Z2764⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3103 u123 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z983,Z4031,Z983,Z983⟩,Z1720,Z2358⟩,⟨⟨Z495,Z3382,Z495,Z495⟩,⟨(R u71 Z1139 71),Z4140,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1850,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u6 Z638 6),Z3769,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u26 Z1378 26),Z2025,Z2652⟩,⟨⟨(R u1 Z808 1),Z3956,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1534,Z2232,Z2786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2793,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z3963,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1539 32),(R u42 Z2237 42)⟩,⟨⟨(R u7 Z296 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z992,Z4039,Z992,Z992⟩,(R Z1743 u106 106),Z2371⟩,⟨⟨Z504,Z3390,Z504,Z504⟩,⟨(R u71 Z1153 71),Z4145,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1879,Z2469⟩,⟨⟨(R u6 Z648 6),Z3817,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1384,Z2038,Z2657⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2859,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z892 u90 90),Z3979,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1575,Z2269⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,(R Z4072 u53 53),Z1037,Z1037⟩,Z1772,Z2393⟩,⟨⟨Z538,Z3491,Z538,Z538⟩,⟨(R Z1213 u96 96),(R Z4161 u53 53),(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u6 Z1915 6),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z688 7),Z3902,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1422 u90 90) u96 96),(R u57 Z2076 57),Z2679⟩⟩,⟨⟨⟨Z161,Z2902,Z161,Z161⟩,⟨Z924,Z4001,Z924,Z924⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u65 Z396 65),Z3304,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1073 6),Z4103,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1799,Z2414⟩,⟨⟨Z576,Z3611,Z576,Z576⟩,(R u26 Z1286 26),(R u70 Z1951 70),(R u122 Z2581 122)⟩,⟨⟨(R u71 Z727 71),Z3924,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1477 u89 89) u125 125),Z2170,Z2695⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u122 (R (R Z2998 u90 90) u106 106) 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z4018,Z952,Z952⟩,Z1693,Z2337⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3328,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨(R u7 Z1113 7),Z4129,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1834,Z2434⟩,⟨⟨Z613,Z3689,Z613,Z613⟩,Z1354,(R u71 Z1997 71),(R (R (R Z2641 u113 113) u119 119) u123 123)⟩,⟨⟨Z778,Z3941,Z778,Z778⟩,(R u32 (R u26 Z1494 26) 32),(R Z2221 u123 123),Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2804,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z3967,Z849,Z849⟩,(R u32 Z1544 32),Z2241⟩,⟨⟨(R u71 Z302 71),(R u122 Z3196 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z999,(R Z4043 u53 53),Z999,Z999⟩,Z1748,(R Z2380 u106 106)⟩,⟨⟨Z513,Z3427,Z513,Z513⟩,⟨Z1170,Z4149,Z1170,Z1170⟩,Z1884,Z2475⟩,⟨⟨(R u70 Z661 70),Z3824,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 (R u26 Z1388 26) 32),Z2048,Z2661⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2869,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z3985,Z898,Z898⟩,(R Z1581 u96 96),Z2274⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3258 u119 119) u123 123) u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,Z4076,Z1045,Z1045⟩,Z1777,Z2398⟩,⟨⟨(R Z553 u140 140),Z3501,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4165,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,(R u6 Z1923 6),(R Z2511 u53 53)⟩,⟨⟨(R u7 Z697 7),Z3906,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1428,(R u57 Z2083 57),Z2683⟩⟩,⟨⟨⟨Z187,(R Z2907 u119 119),Z187,Z187⟩,⟨Z929,(R Z4005 u53 53),Z929,Z929⟩,(R u1 Z1644 1),Z2317⟩,⟨⟨Z421,(R Z3314 u96 96),Z421,Z421⟩,⟨(R u70 Z1086 70),Z4107,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1820 u164 164),Z2419⟩,⟨⟨Z580,Z3635,Z580,Z580⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R u7 Z1965 7),(R Z2590 u113 113)⟩,⟨⟨Z735,Z3928,Z735,Z735⟩,Z1481,(R Z2192 u171 171),Z2736⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u122 Z3091 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z972 u148 148),Z4024,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1699,(R u42 Z2342 42)⟩,⟨⟨Z480,Z3355,Z480,Z480⟩,⟨(R u7 Z1122 7),Z4133,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1841,Z2442⟩,⟨⟨Z622,Z3749,Z622,Z622⟩,(R (R Z1371 u89 89) u123 123),Z2011,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z792,Z3945,Z792,Z792⟩,(R u26 Z1500 26),(R u42 Z2225 42),(R Z2778 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2813,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z856 26),Z3971,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1549,Z2255⟩,⟨⟨(R u71 Z310 71),(R u122 Z3201 122),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1003,Z4047,Z1003,Z1003⟩,Z1754,Z2384⟩,⟨⟨Z522,Z3445,Z522,Z522⟩,⟨(R u32 Z1178 32),(R Z4153 u53 53),(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1892,Z2481⟩,⟨⟨(R u70 Z670 70),Z3868,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1392 32),Z2059,Z2665⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z2881 u64 64) u184 184),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z3991,Z905,Z905⟩,(R Z1585 u96 96),Z2278⟩,⟨⟨(R u1 Z373 1),Z3291,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1055 u69 69),Z4082,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1784,Z2406⟩,⟨⟨Z560,Z3519,Z560,Z560⟩,(R u57 Z1232 57),(R u70 Z1938 70),Z2548⟩,⟨⟨(R u7 Z704 7),Z3912,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1452 u61 61) u157 157),(R u42 Z2130 42),Z2687⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2911,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z937,Z4009,Z937,Z937⟩,(R u1 Z1655 1),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3318,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨(R u70 Z1095 70),Z4111,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1825 u164 164),Z2424⟩,⟨⟨Z599,Z3645,Z599,Z599⟩,Z1336,(R u7 Z1973 7),Z2607⟩,⟨⟨(R u32 Z749 32),Z3932,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1485 32),(R (R Z2196 u59 59) u171 171),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3095,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z977 u148 148),Z4028,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u42 Z1707 42),(R u42 Z2348 42)⟩,⟨⟨Z487,Z3376,Z487,Z487⟩,⟨(R u7 Z1129 7),Z4137,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1847,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R Z632 u69 69),Z3754,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1375,Z2019,Z2649⟩,⟨⟨(R u1 Z802 1),Z3951,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1529 u90 90) u96 96),Z2229,Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2824,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z3975,Z868,Z868⟩,Z1560,Z2259⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3208 u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4068,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1763,Z2388⟩,⟨⟨Z530,Z3471,Z530,Z530⟩,⟨Z1193,Z4157,Z1193,Z1193⟩,Z1905,Z2485⟩,⟨⟨(R u70 Z677 70),Z3898,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1409,(R u57 (R u42 Z2067 42) 57),Z2675⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2896,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z913,Z3997,Z913,Z913⟩,(R u32 Z1595 32),(R Z2298 u173 173)⟩,⟨⟨(R u1 Z382 1),Z3296,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1065 6),Z4086,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1795,Z2410⟩,⟨⟨Z569,Z3545,Z569,Z569⟩,(R u26 Z1274 26),(R u70 Z1946 70),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z720 71),Z3920,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1457,(R (R (R u42 Z2140 42) u58 58) u170 170),Z2691⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z947,Z4013,Z947,Z947⟩,(R u65 Z1670 65),Z2332⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3323,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨(R u70 Z1102 70),Z4125,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1830,Z2430⟩,⟨⟨Z607,Z3663,Z607,Z607⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1978 7),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u32 Z758 32),Z3936,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1490,Z2214,Z2765⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3158,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z986,Z4033,Z986,Z986⟩,Z1722,Z2359⟩,⟨⟨Z496,Z3384,Z496,Z496⟩,⟨(R u71 Z1142 71),Z4141,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1851,Z2462⟩,⟨⟨(R u6 Z641 6),Z3773,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u26 Z1379 26),Z2028,Z2653⟩,⟨⟨(R u1 Z811 1),Z3959,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1535 32),Z2233,Z2787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314595 ok2314595)
