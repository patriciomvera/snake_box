import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2458313 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3277077) (lf 548899) (lf 548899)) (node (lf 4094042157) (lf 128654135607336) (lf 4094042157) (lf 4094042157)) (lf 12101424440460528091144) (lf 1603340847750348836)) (node (node (lf 1187977) (lf 3506497) (lf 1187977) (lf 1187977)) (lf 33538661834789) (lf 15906611405) (lf 13355938164705535475786)) (node (node (lf 14966595743) (lf 3506533) (lf 14966595743) (lf 14966595743)) (lf 105015911276699) (lf 121510599237781) (lf 17114718415)) (node (node (lf 127005338443943) (lf 12483338298) (lf 127005338443943) (lf 127005338443943)) (lf 6644342851) (lf 139103053766869) (lf 139104127525053))) (node (node (node (lf 565253) (lf 3178789) (lf 565253) (lf 565253)) (node (lf 8707709976289488486564) (lf 119859250413626) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262142083443769540) (lf 61029808365639)) (node (node (lf 99516339626131) (lf 3408201) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163571364) (lf 14966989007) (lf 1062978719843958954)) (node (node (lf 87650737709102135901454371) (lf 3162479) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860077) (lf 16644776148) (lf 16040927409)) (node (node (lf 10920724719606218145800) (lf 16912523388) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1613893) (lf 1040479) (lf 141304358887615))) (node (node (node (lf 368669) (lf 3457325) (lf 368669) (lf 368669)) (node (lf 16040468655) (lf 125358553464916) (lf 16040468655) (lf 16040468655)) (lf 120410282221763) (lf 1071984270166999206)) (node (node (lf 87421711769747) (lf 3375445) (lf 87421711769747) (lf 87421711769747)) (lf 466997) (lf 14027448521) (lf 15906726061)) (node (node (lf 29140078370853) (lf 3424633) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971869) (lf 122610379350171) (lf 811059)) (node (node (lf 8560118005452542083208) (lf 17046757502) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377182403) (lf 23623090256) (lf 3219847))) (node (node (node (lf 647215) (lf 3506485) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 139653278580836) (lf 1466419) (lf 1466419)) (lf 5436448837) (lf 15638241449)) (node (node (lf 4093878299) (lf 3539291) (lf 4093878299) (lf 4093878299)) (lf 34638710399003) (lf 981901281160872082) (lf 61030076833871)) (node (node (lf 125906229502117) (lf 3408255) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866527) (lf 8389369947) (lf 141303956054201)) (node (node (lf 129204227498147) (lf 15436226662) (lf 129204227498147) (lf 129204227498147)) (lf 5302181955) (lf 15369789603) (lf 3326217)))) (node (node (node (node (lf 1597573) (lf 3473689) (lf 1597573) (lf 1597573)) (node (lf 7315365933) (lf 102266661453876) (lf 7315365933) (lf 7315365933)) (lf 1477224663142137864) (lf 130307497681093)) (node (node (lf 10403094675) (lf 3391811) (lf 10403094675) (lf 10403094675)) (lf 11363464596172608782372) (lf 5436465223) (lf 13355938164155175485482)) (node (node (lf 999903581619609754) (lf 3424615) (lf 999903581619609754) (lf 999903581619609754)) (lf 855787295844221082) (lf 8117540287063797563540) (lf 131407411994799)) (node (node (lf 15503515811) (lf 14228168788) (lf 15503515811) (lf 15503515811)) (lf 6644392003) (lf 139103053717709) (lf 1153060608667254972))) (node (node (node (lf 1613957) (lf 3227943) (lf 1613957) (lf 1613957)) (node (lf 4228259887) (lf 136351925076026) (lf 4228259887) (lf 4228259887)) (lf 8560262142083443769480) (lf 13208364209366475784230)) (node (node (lf 810733704834072708) (lf 3539273) (lf 810733704834072708) (lf 810733704834072708)) (lf 846777897163456660) (lf 16040714443) (lf 59930565189709)) (node (node (lf 15235063971) (lf 3309935) (lf 15235063971) (lf 15235063971)) (lf 8389107765) (lf 52233044189259) (lf 15906709713)) (node (node (lf 92919941079177) (lf 1187975) (lf 92919941079177) (lf 92919941079177)) (lf 55530505150531) (lf 69825364451407) (lf 140754603065534))) (node (node (node (lf 1286289) (lf 3211569) (lf 1286289) (lf 1286289)) (node (lf 12819226791) (lf 138552693194836) (lf 12819226791) (lf 12819226791)) (lf 129206509461699) (lf 15638257893)) (node (node (lf 120407060603027) (lf 3490133) (lf 120407060603027) (lf 120407060603027)) (lf 8120639541) (lf 696403) (lf 139104127639757)) (node (node (lf 88253503491431971867082756) (lf 3539321) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1135011022429847708) (lf 122610245066955) (lf 1859763)) (node (node (lf 25841543503907) (lf 12080783412) (lf 25841543503907) (lf 25841543503907)) (lf 125908377247941) (lf 7181475939) (lf 3293443))) (node (node (node (lf 1695889) (lf 3440955) (lf 1695889) (lf 1695889)) (node (lf 1378133375302656034) (lf 139653412798566) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 7315497029) (lf 16712016073)) (node (node (lf 6241624093) (lf 3375457) (lf 6241624093) (lf 6241624093)) (lf 34638576115739) (lf 51132995510293) (lf 69826438291535)) (node (node (lf 8412526040113556504708) (lf 3539327) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228358201) (lf 51133398294557) (lf 140754200232120)) (node (node (lf 129205167055019) (lf 16644186232) (lf 129205167055019) (lf 129205167055019)) (lf 12027736546106405347394) (lf 15772442819) (lf 3260685)))) (node (node (node (node (lf 1335443) (lf 3195163) (lf 1335443) (lf 1335443)) (node (lf 12684992683) (lf 125356405981236) (lf 12684992683) (lf 12684992683)) (lf 110514274869385) (lf 128108474179749)) (node (node (lf 14161240211) (lf 3178821) (lf 14161240211) (lf 14161240211)) (lf 11363464596172608667668) (lf 6375989323) (lf 130307900137643)) (node (node (lf 2617548835) (lf 3359083) (lf 2617548835) (lf 2617548835)) (lf 1548349) (lf 990910679573102740) (lf 140203773452463)) (node (node (lf 26940786663461) (lf 15301910628) (lf 26940786663461) (lf 26940786663461)) (lf 14161584323) (lf 1135028616763703452) (lf 69826438225983))) (node (node (node (lf 4899282953) (lf 3424553) (lf 4899282953) (lf 4899282953)) (node (lf 7449468971) (lf 119860189937736) (lf 7449468971) (lf 7449468971)) (lf 58829174300739) (lf 128108608643271)) (node (node (lf 172041) (lf 3260747) (lf 172041) (lf 172041)) (lf 12819259559) (lf 8781650092566125297862) (lf 68726792429645)) (node (node (lf 12013887651) (lf 3391859) (lf 12013887651) (lf 12013887651)) (lf 68723570810909) (lf 50033349713947) (lf 17248886961)) (node (node (lf 128104984289447) (lf 13422878792) (lf 128104984289447) (lf 128104984289447)) (lf 55531042054213) (lf 139652943790286) (lf 141304359002361))) (node (node (node (lf 1417349) (lf 3195187) (lf 1417349) (lf 1417349)) (node (lf 1450033) (lf 128657491050586) (lf 1450033) (lf 1450033)) (lf 1053955576194228418) (lf 16712016103)) (node (node (lf 120409073901723) (lf 3424599) (lf 120409073901723) (lf 120409073901723)) (lf 8120639529) (lf 745555) (lf 15906676909)) (node (node (lf 99517145063587) (lf 3391869) (lf 99517145063587) (lf 99517145063587)) (lf 8523341883) (lf 999920078253867210) (lf 3080313)) (node (node (lf 58827831861283) (lf 13422960712) (lf 58827831861283) (lf 58827831861283)) (lf 8412670172895966150788) (lf 6913024067) (lf 3449251))) (node (node (node (lf 1433759) (lf 3162431) (lf 1433759) (lf 1433759)) (node (lf 12148170899) (lf 138555109113976) (lf 12148170899) (lf 12148170899)) (lf 13758980293) (lf 9150634525732254580904)) (node (node (lf 14832345243) (lf 3490145) (lf 14832345243) (lf 14832345243)) (lf 11584825526706189451290) (lf 1531274456545656852) (lf 13503584176538181550126)) (node (node (lf 56628003282983) (lf 1187845) (lf 56628003282983) (lf 56628003282983)) (lf 175926021685304) (lf 8389369941) (lf 208915598770268)) (node (node (lf 1053944579064430763) (lf 17046839422) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 927851487757353094) (lf 59930162520133) (lf 3211535)))) (node (node (node (node (lf 1089541) (lf 3490077) (lf 1089541) (lf 1089541)) (node (lf 15906250925) (lf 138550545711156) (lf 15906250925) (lf 15906250925)) (lf 119310502125705) (lf 1044961022799544484)) (node (node (lf 5704491029) (lf 3162439) (lf 5704491029) (lf 5704491029)) (lf 103916265447573) (lf 7449862223) (lf 129207851638955)) (node (node (lf 2886000675) (lf 3178861) (lf 2886000675) (lf 2886000675)) (lf 8389107771) (lf 188022797254726) (lf 16040960209)) (node (node (lf 26940786647049) (lf 15704563818) (lf 26940786647049) (lf 26940786647049)) (lf 15235342531) (lf 778331) (lf 1720444884026638398))) (node (node (node (lf 237585) (lf 3162411) (lf 237585) (lf 237585)) (node (lf 91277957943850287122169894) (lf 136352864600136) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12175328513094859710530) (lf 128108608413863)) (node (node (lf 50031738724379) (lf 3178833) (lf 50031738724379) (lf 50031738724379)) (lf 12752191654) (lf 5436448841) (lf 13429788191944442740780)) (node (node (lf 29139809902627) (lf 3539315) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021045) (lf 12765561280206010400794) (lf 1153052362329948336)) (node (node (lf 101716705222793) (lf 15436144742) (lf 101716705222793) (lf 101716705222793)) (lf 117111478853827) (lf 6376104017) (lf 141304291885304))) (node (node (node (lf 1679533) (lf 3375413) (lf 1679533) (lf 1679533)) (node (lf 11879702701) (lf 126459138850916) (lf 11879702701) (lf 11879702701)) (lf 5436448843) (lf 136904835915945)) (node (node (lf 981886983952629915) (lf 3359067) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614280873) (lf 14295916739) (lf 139104127590573)) (node (node (lf 125906229436579) (lf 3506557) (lf 125906229436579) (lf 125906229436579)) (lf 12819325103) (lf 999919527894007962) (lf 25233924152)) (node (node (lf 96218878664867) (lf 14630920282) (lf 96218878664867) (lf 96218878664867)) (lf 56629748359235) (lf 106993846205060452603936802) (lf 3383707))) (node (node (node (lf 1187857) (lf 3375425) (lf 1187857) (lf 1187857)) (lf 12550824099) (lf 14832771277) (lf 61030211084331)) (node (node (lf 14832345237) (lf 3375461) (lf 14832345237) (lf 14832345237)) (lf 103916399648939) (lf 121510330785989) (lf 16040943791)) (node (node (lf 96218610196643) (lf 11275378728) (lf 96218610196643) (lf 96218610196643)) (lf 1597507) (lf 68725718556749) (lf 1711436585126035516)) (node (node (lf 3288703019) (lf 116559507521576) (lf 3288703019) (lf 3288703019)) (lf 1646665) (lf 1603340847750594628) (lf 3326223))))) (node (node (node (node (node (lf 141841429446660) (lf 3375385) (lf 141841429446660) (lf 141841429446660)) (node (lf 7315267629) (lf 136350717116456) (lf 7315267629) (lf 7315267629)) (lf 12101424440460528091144) (lf 130307766132963)) (node (node (lf 1319057) (lf 3522881) (lf 1319057) (lf 1319057)) (lf 33538661834773) (lf 8707854109071898132676) (lf 13355938164705535475754)) (node (node (lf 12819095707) (lf 3539301) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 119311307415701) (lf 17114718383)) (node (node (lf 15503532199) (lf 13422362629) (lf 15503532199) (lf 15503532199)) (lf 5033746499) (lf 121510733455517) (lf 140754468831452))) (node (node (node (lf 1122437) (lf 3227941) (lf 1122437) (lf 1122437)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (lf 7969930299079227113608) (lf 61029808136231)) (node (node (lf 117108525670547) (lf 3424585) (lf 117108525670547) (lf 117108525670547)) (lf 846777897163571348) (lf 16040730831) (lf 1071985919098699946)) (node (node (lf 11208532131) (lf 3211631) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 136354006204616) (lf 17248936145)) (node (node (lf 10920724719606218129416) (lf 17046683653) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 46734143692867) (lf 8523604047) (lf 141304358756543))) (node (node (node (lf 630813) (lf 3522861) (lf 630813) (lf 630813)) (node (lf 11745452199) (lf 126458065109076) (lf 11745452199) (lf 11745452199)) (lf 129206375243971) (lf 1044962122311188646)) (node (node (lf 102815008792731) (lf 3391829) (lf 102815008792731) (lf 102815008792731)) (lf 8120639541) (lf 14027432137) (lf 139104127639781)) (node (node (lf 55528357437477) (lf 3449251) (lf 55528357437477) (lf 55528357437477)) (lf 851282596235411612) (lf 121510733439179) (lf 679987)) (node (node (lf 8560118009301034123400) (lf 11274616849) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111747322053) (lf 23623073872) (lf 3227907))) (node (node (node (lf 148439304618000) (lf 3522869) (lf 148439304618000) (lf 148439304618000)) (node (lf 3959857203) (lf 128658296356966) (lf 3959857203) (lf 3959857203)) (lf 6241787981) (lf 136904835899593)) (node (node (lf 6241361947) (lf 3277149) (lf 6241361947) (lf 6241361947)) (lf 33539064487963) (lf 1744981) (lf 61030076833839)) (node (node (lf 6641602578041397330052) (lf 3441023) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17114325167) (lf 6241869853) (lf 136904835801273)) (node (node (lf 129205167038635) (lf 15704342545) (lf 129205167038635) (lf 129205167038635)) (lf 56630151012419) (lf 15772475619) (lf 3178765)))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 109963242962996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 114912455614661) (lf 125909316706469)) (node (node (lf 12013707411) (lf 3424579) (lf 12013707411) (lf 12013707411)) (lf 11363464596172608782356) (lf 6376005711) (lf 131407546245323)) (node (node (lf 10805821584) (lf 3457383) (lf 10805821584) (lf 10805821584)) (lf 855787295844155546) (lf 990910679573217428) (lf 140203773485263)) (node (node (lf 15503581351) (lf 14630469637) (lf 15503581351) (lf 15503581351)) (lf 97322144410151951708749891) (lf 139103053717661) (lf 139104060407996))) (node (node (node (lf 1122439) (lf 3309863) (lf 1122439) (lf 1122439)) (node (lf 7449485359) (lf 138550948364346) (lf 7449485359) (lf 7449485359)) (lf 8560262142083443753096) (lf 1612345298024710182)) (node (node (lf 954848892909928580) (lf 3162443) (lf 954848892909928580) (lf 954848892909928580)) (lf 12819308723) (lf 14966972615) (lf 59930565189677)) (node (node (lf 11476983971) (lf 3342703) (lf 11476983971) (lf 11476983971)) (lf 8389107757) (lf 51133398278219) (lf 17248919761)) (node (node (lf 128104447402149) (lf 11275395112) (lf 128104447402149) (lf 128104447402149)) (lf 55531042021443) (lf 8523604047) (lf 140754602934462))) (node (node (node (lf 1417361) (lf 3244337) (lf 1417361) (lf 1417361)) (node (lf 16040452263) (lf 139652204838996) (lf 16040452263) (lf 16040452263)) (lf 129207314800843) (lf 136904835916005)) (node (node (lf 120409073885339) (lf 3539285) (lf 120409073885339) (lf 120409073885339)) (lf 466985) (lf 6107603027) (lf 139104127639725)) (node (node (lf 88255274378863047984037892) (lf 3187075) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1135011022027194524) (lf 122610245066907) (lf 1728691)) (node (node (lf 32438747504683) (lf 12482723857) (lf 32438747504683) (lf 32438747504683)) (lf 7822338331541218279556) (lf 6778806339) (lf 3326211))) (node (node (node (lf 1302663) (lf 3522875) (lf 1302663) (lf 1302663)) (node (lf 1482931) (lf 136355146301546) (lf 1482931) (lf 1482931)) (lf 7315628109) (lf 16712016041)) (node (node (lf 10478164998020038606868) (lf 3408225) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 11584834534455804051498) (lf 1531274456545771588) (lf 69826438291503)) (node (node (lf 8412526040113757855876) (lf 1105925) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228358193) (lf 68725718605901) (lf 136904768684216)) (node (node (lf 129205167022243) (lf 16912449553) (lf 129205167022243) (lf 129205167022243)) (lf 127007083520195) (lf 15772442787) (lf 3293453)))) (node (node (node (node (lf 1597587) (lf 3244315) (lf 1597587) (lf 1597587)) (node (lf 15906218155) (lf 126455917625396) (lf 15906218155) (lf 15906218155)) (lf 119311039013063) (lf 130307497435301)) (node (node (lf 945853788618653843) (lf 3195205) (lf 945853788618653843) (lf 945853788618653843)) (lf 101716973740181) (lf 7449731147) (lf 131407411962059)) (node (node (lf 2885984291) (lf 3391851) (lf 2885984291) (lf 2885984291)) (lf 4094124085) (lf 6376022087) (lf 9372022478413690945710)) (node (node (lf 22542605918217) (lf 15435874309) (lf 22542605918217) (lf 22542605918217)) (lf 15235326147) (lf 1135028616763637916) (lf 210015244632158))) (node (node (node (lf 9740205152083120300036) (lf 3457321) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 4228243495) (lf 125357748158536) (lf 4228243495) (lf 4228243495)) (lf 58829979639883) (lf 128108608643239)) (node (node (lf 466965) (lf 3342667) (lf 466965) (lf 466965)) (lf 104465954128038) (lf 1712209) (lf 68726792429613)) (node (node (lf 15235113123) (lf 3424627) (lf 15235113123) (lf 15235113123)) (lf 95509714816837451367415836) (lf 12765570287955625001034) (lf 1153052362330144976)) (node (node (lf 128105521160359) (lf 14228185172) (lf 128105521160359) (lf 128105521160359)) (lf 55531042086981) (lf 122610177917086) (lf 17249067261))) (node (node (node (lf 1679493) (lf 3227955) (lf 1679493) (lf 1679493)) (node (lf 3288719401) (lf 136354072559706) (lf 3288719401) (lf 3288719401)) (lf 1053962173263995074) (lf 15638257865)) (node (node (lf 120409073868947) (lf 3473751) (lf 120409073868947) (lf 120409073868947)) (lf 12416622761) (lf 680003) (lf 16980484301)) (node (node (lf 125905424130211) (lf 3416479) (lf 125905424130211) (lf 125905424130211)) (lf 8523341871) (lf 999920078253867162) (lf 25233924152)) (node (node (lf 10994520702001000833058) (lf 14227767313) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8412670172896167501956) (lf 6913024035) (lf 3482023))) (node (node (node (lf 1695903) (lf 3277119) (lf 1695903) (lf 1695903)) (node (lf 1532083) (lf 139654620758136) (lf 1532083) (lf 1532083)) (lf 14832738507) (lf 1925227)) (node (node (lf 10805813397) (lf 3514795) (lf 10805813397) (lf 10805813397)) (lf 11584834533905444192282) (lf 121510599237843) (lf 16040943847)) (node (node (lf 56628003266595) (lf 1089553) (lf 56628003266595) (lf 56628003266595)) (lf 175926021685296) (lf 6241820701) (lf 208915598770236)) (node (node (lf 1053944578930204834) (lf 98967321215016) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1035937878814244998) (lf 59930162520101) (lf 3244303)))) (node (node (node (node (lf 73733) (lf 3522845) (lf 73733) (lf 73733)) (node (lf 12684992677) (lf 139650057355316) (lf 12684992677) (lf 12684992677)) (lf 119311039013061) (lf 1062975421309026468)) (node (node (lf 5704687637) (lf 3227975) (lf 5704687637) (lf 5704687637)) (lf 101716973625493) (lf 100949364644900102929465414) (lf 1071986469458690250)) (node (node (lf 3422871587) (lf 3195245) (lf 3422871587) (lf 3422871587)) (lf 33539064504365) (lf 136903762026697) (lf 16040960177)) (node (node (lf 89462576903014139050622984) (lf 16643981317) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 14161633475) (lf 6376087631) (lf 1720444884026638398))) (node (node (node (lf 368657) (lf 3195179) (lf 368657) (lf 368657)) (node (lf 11879702699) (lf 138551887888456) (lf 11879702699) (lf 11879702699)) (lf 12175328519692063703115) (lf 131407143526567)) (node (node (lf 155035032059931) (lf 3211601) (lf 155035032059931) (lf 155035032059931)) (lf 12752142502) (lf 12396576851988690042896) (lf 15906726117)) (node (node (lf 55528088969251) (lf 3252619) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021037) (lf 12765570287405265141786) (lf 1153052362061512880)) (node (node (lf 128105521225897) (lf 15704580202) (lf 128105521225897) (lf 128105521225897)) (lf 125907571876035) (lf 193520355475536) (lf 3162371))) (node (node (node (lf 918828892453732484) (lf 3391797) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879702697) (lf 128658162139236) (lf 11879702697) (lf 11879702697)) (lf 5167996997) (lf 128108608430249)) (node (node (lf 981886983818403986) (lf 3391835) (lf 981886983818403986) (lf 981886983818403986)) (lf 136351858458792) (lf 14295916691) (lf 9298226494919463764140)) (node (node (lf 99517413531813) (lf 3539325) (lf 99517413531813) (lf 99517413531813)) (lf 12819325087) (lf 1810525) (lf 25233924152)) (node (node (lf 102816082665643) (lf 15301640209) (lf 102816082665643) (lf 102816082665643)) (lf 5302198343) (lf 15504023779) (lf 3178761))) (node (node (node (lf 139273) (lf 3408193) (lf 139273) (lf 139273)) (lf 12550824083) (lf 15906513101) (lf 59930565173323)) (node (node (lf 14832607389) (lf 3391845) (lf 14832607389) (lf 14832607389)) (lf 103916399648923) (lf 121510330785941) (lf 17114718439)) (node (node (lf 11342766243) (lf 12080021509) (lf 11342766243) (lf 11342766243)) (lf 4765294659) (lf 68725718556701) (lf 141304224653533)) (node (node (lf 3020251173) (lf 119858042454056) (lf 3020251173) (lf 3020251173)) (lf 44535120453701) (lf 1603340847750594596) (lf 3178773))))) (node (node (node (node (node (lf 1204357) (lf 3408153) (lf 1204357) (lf 1204357)) (node (lf 4094009381) (lf 138549740404776) (lf 4094009381) (lf 4094009381)) (lf 1477220814650114056) (lf 128108474425541)) (node (node (lf 1450129) (lf 3547567) (lf 1450129) (lf 1450129)) (lf 29140480991253) (lf 1695823) (lf 13355938164705535279146)) (node (node (lf 14966579355) (lf 3359079) (lf 14966579355) (lf 14966579355)) (lf 102816351084699) (lf 121510330671253) (lf 140203773485287)) (node (node (lf 11745419427) (lf 13422862408) (lf 11745419427) (lf 11745419427)) (lf 5570617411) (lf 139103053766861) (lf 140754468831420))) (node (node (node (lf 1220741) (lf 3309861) (lf 1220741) (lf 1220741)) (node (lf 3288719403) (lf 126456320278586) (lf 3288719403) (lf 3288719403)) (lf 8560226109437932765320) (lf 1612349146651181126)) (node (node (lf 117110136283283) (lf 3457353) (lf 117110136283283) (lf 117110136283283)) (lf 828761849185206420) (lf 13893198023) (lf 1941613)) (node (node (lf 11476967587) (lf 3244399) (lf 11476967587) (lf 11476967587)) (lf 4094074925) (lf 16644776136) (lf 17248936113)) (node (node (lf 97318121824421) (lf 17046741118) (lf 97318121824421) (lf 97318121824421)) (lf 55530236715075) (lf 6376087631) (lf 140203773386943))) (node (node (node (lf 630829) (lf 3506479) (lf 630829) (lf 630829)) (node (lf 12819226795) (lf 128657088397396) (lf 12819226795) (lf 12819226795)) (lf 129207314784459) (lf 1071984270166769830)) (node (node (lf 120407194837147) (lf 3424597) (lf 120407194837147) (lf 120407194837147)) (lf 3825639465) (lf 941365585509941392) (lf 130307900350669)) (node (node (lf 55528894308389) (lf 3473785) (lf 55528894308389) (lf 55528894308389)) (lf 1135011022429913260) (lf 121510733439131) (lf 203416228479026)) (node (node (lf 8560118009301034107016) (lf 11275477032) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907840344261) (lf 1859683) (lf 3260675))) (node (node (node (lf 1302673) (lf 3359035) (lf 1302673) (lf 1302673)) (node (lf 3557187619) (lf 136354877866086) (lf 3557187619) (lf 3557187619)) (lf 7315529805) (lf 136904835899561)) (node (node (lf 4093878293) (lf 3342685) (lf 4093878293) (lf 4093878293)) (lf 33539064422427) (lf 51132995625029) (lf 69826438324303)) (node (node (lf 8412490009117514285188) (lf 3473791) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 17114325151) (lf 51133398294605) (lf 140754200363224)) (node (node (lf 102816082649251) (lf 15704662122) (lf 102816082649251) (lf 102816082649251)) (lf 6912794691) (lf 15504007363) (lf 3195149)))) (node (node (node (node (lf 1335431) (lf 3522841) (lf 1335431) (lf 1335431)) (node (lf 11879686315) (lf 116560312827956) (lf 11879686315) (lf 11879686315)) (lf 119310502125765) (lf 130307766132933)) (node (node (lf 14161191059) (lf 3457347) (lf 14161191059) (lf 14161191059)) (lf 11363446580124630417428) (lf 7449747535) (lf 130307900334283)) (node (node (lf 10805805200) (lf 3506535) (lf 10805805200) (lf 10805805200)) (lf 846779546229620890) (lf 972894631594852500) (lf 140203773485231)) (node (node (lf 8486285992611741450374) (lf 14630821978) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13356277955) (lf 1135028616763703500) (lf 1153060608667254972))) (node (node (node (lf 1368199) (lf 3375401) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 139650460008506) (lf 3154468903) (lf 3154468903)) (lf 1663051) (lf 1612349146650951718)) (node (node (lf 7822230220957683957892) (lf 3195211) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12416606375) (lf 16040714439) (lf 68726792478797)) (node (node (lf 12013854883) (lf 3482023) (lf 12013854883) (lf 12013854883)) (lf 8389107741) (lf 51133398212635) (lf 17248919729)) (node (node (lf 101716705222823) (lf 12080701492) (lf 101716705222823) (lf 101716705222823)) (lf 46734412161093) (lf 140202699612367) (lf 1153061708313116862))) (node (node (node (lf 1679505) (lf 3309873) (lf 1679505) (lf 1679505)) (node (lf 16040583343) (lf 125358956118106) (lf 16040583343) (lf 16040583343)) (lf 129207314768067) (lf 128108608659657)) (node (node (lf 102815008776339) (lf 3359063) (lf 102815008776339) (lf 102815008776339)) (lf 8120639529) (lf 5704933443) (lf 16980484325)) (node (node (lf 88255274414894044026257412) (lf 3219847) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1564735) (lf 122610245001371) (lf 15168323762)) (node (node (lf 58827831877675) (lf 12483436602) (lf 58827831877675) (lf 58827831877675)) (lf 8412634141899923931268) (lf 6778806307) (lf 3350935))) (node (node (node (lf 1433735) (lf 3178813) (lf 1433735) (lf 1433735)) (node (lf 12550840499) (lf 138554169589866) (lf 12550840499) (lf 12550840499)) (lf 100344827939109294114947140) (lf 15638012073)) (node (node (lf 10537361557) (lf 3440993) (lf 10537361557) (lf 10537361557)) (lf 11584834534455804051482) (lf 1531274456545771540) (lf 13503516619794991923246)) (node (node (lf 1368103) (lf 1106053) (lf 1368103) (lf 1368103)) (lf 1441185969646010416) (lf 68725718605853) (lf 2072701)) (node (node (lf 837765199746654370) (lf 16912621692) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007486189767) (lf 8634112179769926238370) (lf 3326221)))) (node (node (node (node (lf 1597603) (lf 3277083) (lf 1597603) (lf 1597603)) (node (lf 11879686309) (lf 128654940913716) (lf 11879686309) (lf 11879686309)) (lf 114912455614601) (lf 1062977070778040516)) (node (node (lf 1220629) (lf 3227973) (lf 1220629) (lf 1220629)) (lf 103915996995733) (lf 6375989319) (lf 131407411962027)) (node (node (lf 3422855203) (lf 3441003) (lf 3422855203) (lf 3422855203)) (lf 4094124077) (lf 680007) (lf 16040960233)) (node (node (lf 26940786663433) (lf 15436128358) (lf 26940786663433) (lf 26940786663433)) (lf 13624729795) (lf 1135028616360984732) (lf 210015244632126))) (node (node (node (lf 756683911430455428) (lf 3506473) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7449468967) (lf 126457259802696) (lf 7449468967) (lf 7449468967)) (lf 58829979607107) (lf 131407277777095)) (node (node (lf 153935386148872) (lf 3490125) (lf 153935386148872) (lf 153935386148872)) (lf 12752191666) (lf 5436465229) (lf 13429720636300764741676)) (node (node (lf 8338730055520019054755) (lf 3473779) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399665325) (lf 12765570287955625000986) (lf 1153052362330144944)) (node (node (lf 101716705222821) (lf 14630838362) (lf 101716705222821) (lf 101716705222821)) (lf 97926090784102505085681668) (lf 139652943790238) (lf 17249067257))) (node (node (node (lf 1417373) (lf 3277107) (lf 1417373) (lf 1417373)) (node (lf 3288703017) (lf 138553095848026) (lf 3288703017) (lf 3288703017)) (lf 1053962173398212802) (lf 15638257833)) (node (node (lf 837756402579759250) (lf 3490135) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622837) (lf 6107586627) (lf 16980484269)) (node (node (lf 99517413499043) (lf 3441021) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705583) (lf 999920078253801626) (lf 25233924152)) (node (node (lf 10994736874783114616866) (lf 14228267092) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1630279) (lf 7181459523) (lf 3514795))) (node (node (node (lf 1695919) (lf 3309887) (lf 1695919) (lf 1695919)) (node (lf 1466531) (lf 139654889193596) (lf 1466531) (lf 1466531)) (lf 15906480331) (lf 61030211084387)) (node (node (lf 14832378013) (lf 3539297) (lf 14832378013) (lf 14832378013)) (lf 105016045559979) (lf 119311307530437) (lf 17114718443)) (node (node (lf 1324083581899038754) (lf 1187973) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 175926021652528) (lf 8389369933) (lf 208915598639164)) (node (node (lf 1053944579064422562) (lf 102265856147496) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1035941177416278150) (lf 55531981545509) (lf 3260687)))) (node (node (node (node (lf 172037) (lf 3359011) (lf 172037) (lf 172037)) (node (lf 15906218149) (lf 109963645616186) (lf 15906218149) (lf 15906218149)) (lf 128107132035269) (lf 1062977070777794724)) (node (node (lf 46732801187861) (lf 3342663) (lf 46732801187861) (lf 46732801187861)) (lf 103915996881045) (lf 14027448523) (lf 1071986469458690218)) (node (node (lf 3422904355) (lf 3309933) (lf 3422904355) (lf 3422904355)) (lf 33539064504349) (lf 136354006204616) (lf 17248936169)) (node (node (lf 10920724719606218145828) (lf 16644087928) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 15235375299) (lf 8523604059) (lf 1720444884026638398))) (node (node (node (lf 630801) (lf 3244331) (lf 630801) (lf 630801)) (node (lf 11879702695) (lf 139651399532616) (lf 11879702695) (lf 11879702695)) (lf 120410416455883) (lf 131407143297191)) (node (node (lf 155037179543579) (lf 3260753) (lf 155037179543579) (lf 155037179543579)) (lf 1515577) (lf 114912858317001) (lf 16980484331)) (node (node (lf 29140078338083) (lf 3375481) (lf 29140078338083) (lf 29140078338083)) (lf 139100906021021) (lf 122610379350227) (lf 1153051262549885104)) (node (node (lf 6789194545579406164104) (lf 16644104312) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117111747289283) (lf 23623090268) (lf 3187075))) (node (node (node (lf 385041) (lf 3424565) (lf 385041) (lf 385041)) (node (lf 11879686313) (lf 136354743648356) (lf 11879686313) (lf 11879686313)) (lf 6241755211) (lf 16712016101)) (node (node (lf 1286173) (lf 3440987) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 14698569923) (lf 1957999)) (node (node (lf 125905692598437) (lf 3359103) (lf 125905692598437) (lf 125905692598437)) (lf 17114325179) (lf 6241869909) (lf 141303956185305)) (node (node (lf 129204361732267) (lf 15302008932) (lf 129204361732267) (lf 129204361732267)) (lf 56630151028807) (lf 15772459235) (lf 3211529))) (node (node (node (lf 401425) (lf 3440961) (lf 401425) (lf 401425)) (lf 1482805) (lf 14832738501) (lf 59930565173291)) (node (node (lf 8117414157133615939732) (lf 3424613) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399583387) (lf 117112149942421) (lf 16040911055)) (node (node (lf 127004935774371) (lf 12080685108) (lf 127004935774371) (lf 127004935774371)) (lf 5033730115) (lf 105181121517887267174711324) (lf 141304224653501)) (node (node (lf 7315234859) (lf 125355600674856) (lf 7315234859) (lf 7315234859)) (lf 44535120453641) (lf 1603336999258325028) (lf 3195157))))) (node (node (node (node (node (lf 1335429) (lf 3424537) (lf 1335429) (lf 1335429)) (node (lf 7315234853) (lf 139649252048936) (lf 7315234853) (lf 7315234853)) (lf 1477224663142154248) (lf 128108474425509)) (node (node (lf 1712273) (lf 3359043) (lf 1712273) (lf 1712273)) (lf 33538661720085) (lf 5436465227) (lf 13355929156955920744490)) (node (node (lf 14966841503) (lf 3408231) (lf 14966841503) (lf 14966841503)) (lf 855787295844221098) (lf 990910679573217476) (lf 131407411994831)) (node (node (lf 127005338427555) (lf 14227767301) (lf 127005338427555) (lf 127005338427555)) (lf 6644359235) (lf 139103053766813) (lf 140754468700348))) (node (node (node (lf 1351813) (lf 3211559) (lf 1351813) (lf 1351813)) (node (lf 3288719399) (lf 128655343566906) (lf 3288719399) (lf 3288719399)) (lf 8560262138234951729288) (lf 1612349146651181094)) (node (node (lf 117110136348821) (lf 3490121) (lf 117110136348821) (lf 117110136348821)) (lf 846776247694688404) (lf 14966972619) (lf 68726792478821)) (node (node (lf 12013838499) (lf 3285391) (lf 12013838499) (lf 12013838499)) (lf 4094074909) (lf 1794139) (lf 17248919785)) (node (node (lf 101716168335525) (lf 1105937) (lf 101716168335525) (lf 101716168335525)) (lf 46734412128323) (lf 8523604059) (lf 140754603065566))) (node (node (node (lf 9887797121271134814212) (lf 3178801) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 16040452267) (lf 136353669906516) (lf 16040452267) (lf 16040452267)) (lf 120410416439491) (lf 1071983720075411622)) (node (node (lf 102814874558611) (lf 3473749) (lf 102814874558611) (lf 102814874558611)) (lf 66524279119913) (lf 1728595) (lf 130307900350637)) (node (node (lf 55528894341157) (lf 3506553) (lf 55528894341157) (lf 55528894341157)) (lf 1135011022429913244) (lf 121510733373595) (lf 1859795)) (node (node (lf 1400875) (lf 12080021521) (lf 1400875) (lf 1400875)) (lf 125908377215173) (lf 6913040483) (lf 3285391))) (node (node (node (lf 1433745) (lf 3391803) (lf 1433745) (lf 1433745)) (node (lf 3959840803) (lf 138553901154406) (lf 3959840803) (lf 3959840803)) (lf 6241755205) (lf 128108474212521)) (node (node (lf 6241361941) (lf 3318163) (lf 6241361941) (lf 6241361941)) (lf 34638576115755) (lf 46734814781461) (lf 69826438324271)) (node (node (lf 8412526037914533249156) (lf 3506559) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1144019321196232862) (lf 68725718605909) (lf 140754200363192)) (node (node (lf 129204361715875) (lf 16643981329) (lf 129204361715875) (lf 129204361715875)) (lf 6912860231) (lf 15504007331) (lf 3244301)))) (node (node (node (node (lf 1597575) (lf 3162395) (lf 1597575) (lf 1597575)) (node (lf 11611234469) (lf 119858847760436) (lf 11611234469) (lf 11611234469)) (lf 128106595147973) (lf 130307766132901)) (node (node (lf 12013756563) (lf 3490115) (lf 12013756563) (lf 12013756563)) (lf 11363464594523139899412) (lf 5302214727) (lf 130307900334251)) (node (node (lf 1335331) (lf 3539303) (lf 1335331) (lf 1335331)) (lf 855786745484361882) (lf 990909030104334484) (lf 140203773452495)) (node (node (lf 1384489) (lf 15301640197) (lf 1384489) (lf 1384489)) (lf 13624713411) (lf 995415378645057692) (lf 2089087))) (node (node (node (lf 1630343) (lf 3408169) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 116561655005256) (lf 4228243499) (lf 4228243499)) (lf 58829979623499) (lf 13208364209366475784230)) (node (node (lf 954862087519248516) (lf 3244363) (lf 954862087519248516) (lf 954862087519248516)) (lf 12819308711) (lf 16040845519) (lf 68726792478765)) (node (node (lf 15235080355) (lf 3359091) (lf 15235080355) (lf 15235080355)) (lf 68723570810925) (lf 52232909905947) (lf 17248886993)) (node (node (lf 97318121824393) (lf 12483354682) (lf 97318121824393) (lf 97318121824393)) (lf 55530505183301) (lf 140202699612319) (lf 140203706269886))) (node (node (node (lf 1286277) (lf 3162419) (lf 1286277) (lf 1286277)) (node (lf 8781505959783715651750) (lf 126458467762266) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 981897982156300482) (lf 128108608659625)) (node (node (lf 120407194820755) (lf 3408215) (lf 120407194820755) (lf 120407194820755)) (lf 991289) (lf 6107586627) (lf 15906676941)) (node (node (lf 95119098552483) (lf 3375485) (lf 95119098552483) (lf 95119098552483)) (lf 4228341807) (lf 120410684874907) (lf 2039929)) (node (node (lf 58827831894059) (lf 13422362641) (lf 58827831894059) (lf 58827831894059)) (lf 8412670170696942895236) (lf 7181492323) (lf 3416479))) (node (node (node (lf 1695879) (lf 3277117) (lf 1695879) (lf 1695879)) (node (lf 12148170915) (lf 139653681234026) (lf 12148170915) (lf 12148170915)) (lf 14027432139) (lf 136904835670185)) (node (node (lf 12684861595) (lf 3473761) (lf 12684861595) (lf 12684861595)) (lf 11584834534455803985946) (lf 1531270608053633044) (lf 13503584176538449985582)) (node (node (lf 56627600613411) (lf 139269) (lf 56627600613411) (lf 56627600613411)) (lf 1441185969646010416) (lf 6241820749) (lf 68726792364093)) (node (node (lf 1053937981860438178) (lf 17046683665) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007486173379) (lf 1876069) (lf 3162383)))) (node (node (node (node (lf 873787397950718084) (lf 3391773) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12685025453) (lf 136351522422836) (lf 12685025453) (lf 12685025453)) (lf 128107668906183) (lf 1062977070778040484)) (node (node (lf 3557007381) (lf 3342661) (lf 3557007381) (lf 3557007381)) (lf 103916265447589) (lf 7449731143) (lf 131407411765419)) (node (node (lf 6644080675) (lf 3457387) (lf 6644080675) (lf 6644080675)) (lf 4094124061) (lf 778311) (lf 17248936173)) (node (node (lf 31339370061861) (lf 15704342533) (lf 31339370061861) (lf 31339370061861)) (lf 14161600707) (lf 1826911) (lf 210015244501054))) (node (node (node (lf 900799099506311300) (lf 3522857) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449600047) (lf 128656283091016) (lf 7449600047) (lf 7449600047)) (lf 12175256455500821782594) (lf 131407277777063)) (node (node (lf 1269787) (lf 3408207) (lf 1269787) (lf 1269787)) (lf 12349489318) (lf 5436465225) (lf 13429788191944845393964)) (node (node (lf 1351717) (lf 3506547) (lf 1351717) (lf 1351717)) (lf 103916399665309) (lf 12765570287955624935450) (lf 1071986469257216176)) (node (node (lf 128105521160357) (lf 15301927012) (lf 128105521160357) (lf 128105521160357)) (lf 97926681079912863791333380) (lf 139652943691934) (lf 17249050873))) (node (node (node (lf 1679517) (lf 3309875) (lf 1679517) (lf 1679517)) (node (lf 11215841098488869093392) (lf 139652607492186) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1679437) (lf 136904835915977)) (node (node (lf 981871590655615122) (lf 3539287) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711622825) (lf 14698586323) (lf 139104127590605)) (node (node (lf 125905692565667) (lf 3473789) (lf 125905692565667) (lf 125905692565667)) (lf 1432213954964701230) (lf 990912328639266970) (lf 25233924152)) (node (node (lf 10994736881380318609451) (lf 14630469649) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 4899528771) (lf 7181459491) (lf 3547567))) (node (node (node (lf 927837191354318982) (lf 3350935) (lf 927837191354318982) (lf 927837191354318982)) (lf 1466515) (lf 14027432133) (lf 61030211084363)) (node (node (lf 12684861589) (lf 3309923) (lf 12684861589) (lf 12684861589)) (lf 105016045559963) (lf 119311307530389) (lf 16040943823)) (node (node (lf 1324114368627269666) (lf 11274616837) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 175925887434800) (lf 8389369885) (lf 1711436585126035516)) (node (node (lf 1417261) (lf 109962437656616) (lf 1417261) (lf 1417261)) (lf 1035941177349128326) (lf 59930162274341) (lf 3293455)))) (node (node (node (node (lf 303109) (lf 3522851) (lf 303109) (lf 303109)) (node (lf 15906349229) (lf 116560715481146) (lf 15906349229) (lf 15906349229)) (lf 128107668906181) (lf 1892455)) (node (node (lf 10182981059645553156100) (lf 3375433) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 6936804533563976614036) (lf 14027448519) (lf 1071986469458493610)) (node (node (lf 6644129827) (lf 3342701) (lf 6644129827) (lf 6644129827)) (lf 68723570860085) (lf 14564360392) (lf 16040927441)) (node (node (lf 10920724715757726105608) (lf 16912449541) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 8338874188302428700867) (lf 778319) (lf 141304358887647))) (node (node (node (lf 237573) (lf 3309867) (lf 237573) (lf 237573)) (node (lf 12819243183) (lf 119860995244116) (lf 12819243183) (lf 12819243183)) (lf 129206509478091) (lf 1071984270166999238)) (node (node (lf 155037179789339) (lf 3342673) (lf 155037179789339) (lf 155037179789339)) (lf 3825639465) (lf 14027448525) (lf 15906726093)) (node (node (lf 55528894275619) (lf 3408249) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971885) (lf 122610379350219) (lf 811091)) (node (node (lf 8560081976655523119240) (lf 16912539772) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907840311491) (lf 193520355475536) (lf 3195139))) (node (node (node (lf 647185) (lf 3473717) (lf 647185) (lf 647185)) (node (lf 797232803100295312) (lf 138553766936676) (lf 797232803100295312) (lf 797232803100295312)) (lf 7315497035) (lf 15638241481)) (node (node (lf 1946378261) (lf 3490139) (lf 1946378261) (lf 1946378261)) (lf 34638710399027) (lf 14698569875) (lf 69826438324327)) (node (node (lf 125906229469349) (lf 3383707) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866543) (lf 6241869901) (lf 141303956185273)) (node (node (lf 102815948431523) (lf 15435874321) (lf 102815948431523) (lf 102815948431523)) (lf 6912811079) (lf 15369789635) (lf 3227913))) (node (node (node (lf 663569) (lf 3473729) (lf 663569) (lf 663569)) (lf 31339638579237) (lf 15906480325) (lf 59930564976683)) (node (node (lf 12819112095) (lf 3457381) (lf 12819112095) (lf 12819112095)) (lf 105015911276715) (lf 121510599237829) (lf 16040911023)) (node (node (lf 11745435815) (lf 12482723845) (lf 11745435815) (lf 11745435815)) (lf 5570601027) (lf 121510733455565) (lf 141304224522429)) (node (node (lf 3288703013) (lf 126455112319016) (lf 3288703013) (lf 3288703013)) (lf 1477224663142154308) (lf 13134568224772871192612) (lf 3227925))))))
set_option maxRecDepth 524288 in
private def p2458313 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xd341b88bf513461ec41ae899f063225fa611c7490d39308600d801d016a20243e98833100e1f4443e8c2112f62f9c1948bf29843007c00d8b99163209ac16a834d02da1dac1b88311033e0a840d58976983f034c2ac4c1d869a2e625f0cbe109e1306e461895311d530663748792982f0b543b54c1581a60c3a609c6cf00b520de3eb883698231aec39b4831928620c2607cb5711f130365fc8774981716843cd4c0996da2c3a01fc03f180330044cd4c078042007c5a54c05878e1852601c6cd0f092f363698bcc9803007400d82cf17ff02d45dec80b0faa251c3ab403f807e0d345cc8bbd12f52fe6542885c977b0d3405b82c117ce0c441708ac512fd00fe5de803f13461ed43174b2d97f20f7c596890c97bb15c45ee8ba097fb2a14462403f977a00fc3174bfb8b8e18925fcc16d030619bc33289931306263c5fbc3df1643171c31548118a362c82317c2bd059625dc3358766807f2ef416082cb12f625dc58c8bf512f62fcc0c1899302da258c3e8890911a225743ec88e9007e168433585bd16be15c42b08987017a146c40889830f820f7c3f8862e97e71edc4cf462f8a321cfc3174bbd803a006c05a8803100e20243ec87d10fa6257443e8833114a2ef45cf897b17ce2fcc5fb89a29747060c3204b9f8042007c00d8b1905aa05b43b38ba3033e2e7c4c14bf7816e0c44568897f06320c4c4cf897b04d62c6416a8bd90f0e05b43b382a30a022e8c28f4ad184e62b425f9c01b003a02d440187d912ba201c3e8887d17e60dd25fac5a10f2d2ef605b837106ea2fcc4d187b1133e2ef418c835d12fd2fce01f896f0f2e1e542d585a704562ee25f8cbcf105d2fbe38787a697db16f45f5c79317d32d5c4744be7803e007400d80b505222f9642d880497c7092403b4be1918a170c5efc7d111d92f7646487750faa256255fcabf12b92f6e328876497b30b543b44bd790b621ea5eac16d16312f4e2d185c117a312343c94ba3803e006c3378ba290b7254c42d4bcf92a623ea5e6c6d500b52dde479880a8c5f25bc5bb862e97972c4c4744bc98dbe18ba5e3c753178b1f444a0480f9296203a5e1c941128621f25e0c66f16bd2efe3cb84990f292ef61888329063225ec4bf8bbb84da0c225dcc063017a1fc45dbc94d10212ed65d58858976716845d8c755175f2d643cb4bad8a32125c3c94bab8fb225743cb4ba986720c225d3c2d704e60ad25d2c29d0c352e8e0cf89769743008400e8b9a973f10144bb83df0306264a5cec7550b9e251456f8626973713242774b9984d60b5415a4b9786321dd25cac7d310652e4e1de850697231b6402d4b8f8df61ea25c6c775171724fc5c4c95312a12e1e5ab885896ef1ba45bb4b1f8042007458f4b858b3a1e5a5c1cb3d033d2d265a4883297032c6c1444b7f8f9e2df649f875496f711342ac4b798f2a1fc45bbc6eb00c5218e3eb886296eb0cf43c54b738eae24fc4a9885b05192dc613582d3056d2dbe3ea88c896db13bc5b5c8ff125a231a5b4c28d16cf23245b2c8f310c12d8e4508b6192a6230a5afc2d90ed52d76566885e96b71e545acc93d16af257c4ae4b538b8e2d4a5aacb1312792d4e010801f0bfa2d465718756969f15843ba4b4d87ba18925a5c5c70bf92d26496894496732ce44ae4b4792d600645a2c27704ea005a414c93b10512d0e00f801d04c60a325a0c2eb167f1f644324b3d90661f4c5984b3b84c21d1259cc7d9166f24f43ab4b35878e10aa599c64b0ec92cc64a28756965f251c596c405114f1f544534b2b8d861e12594c51b0ec92c9e1f3851909321892592c5190f3a2c8e468894312c5226e49d889a9643260c1ef84048b4b13442d283e70a312c7e26584ee963b1bec39d4b1b8eae2b86570885a963309ac16a82b6962f0f9c2e786e10c492c56131831f05112c4e4af8904962311f402d4b0f876217f2586c5c70bf52bae2398aea961708940e94b0986fa116c21b83b7160f22ac4a58890960b186430b847f0da2016a581c6190c2e11fc1e54af5895a2bd2580c711095a01da57fc1eb0d452bf60be86590c852bee37986a295f31724353868095ef253c488c95f12212bd6126807695e71ed43d34af18bce005a577c5c90d112bb60f2830e95d711d43c14ae98e960bec2a94ae78bc21d32572c7010f661e9a571c8fb15c3254c49f4adf925a242a545ca8b00052b7604a84ec95b7030c1844ad9826e186a56bc0fb06112b5618481070aa52b4e069855295a30d741844acf87aa12c2566c7d311fd2b2e1d884ea95932afc4664aa3827e2a8a563c35d0f5d2b1613983089587178c3a647bf8f7e000a560c4eb157f1f644604abd8c36185433281629577026c1454ab982da0aea551c003028e2a8a55bc58500b52ad619e86c895671a74351821f08ea016a558c7f1155f011c3e087e4955b1ef4555c7bb00052aa62f4844d0d412a9e04e8aa580062a8e02387bb12961f8a54cca990fdd2a861398306953f146454ec8cd15371f6449e87509533252c45c4a9787aa146254ac7d907be24143124a9386ba0c1a364c6cb0d92016a548c44b0b5a1542547c74914fd2a3619487729517018c3df894d0fe12a263f88062950f1dc4542c7d112a92a0e497895f12792a061c9838f0d3529fe0c1864294fb02942864a7b859e1d5253cc0d5000a016a53bc025011203b406a806500b5) (ReplayFast.packedGroup 6 0x340415e8757012a029427b8501052625043e888ed10fa04ec0a18951126223ec46d85c912e201e40cc8ce306ea342c26789ed1a0e1d143f187c789a62ab2267c34d09c627944b880790eda343c2de85c101d2118c02387e30fd21ef43e387bb10de238c00183330afa133c17084350a75343e2cb85a113e234363d987aa9a170d344f2897100f201a4032804d00920b7c4e68269109e21543de87c70fc621b43e2800306f21144683833301d20c242de80d71a13165c2a84d078b921a9c19685f90ee2119c0234cf78c5227140a289c9026e33dc682c26b054133de59d89e90c5227140a289c9026e33dc681c09519e1340659d852099ff156c1d0850e99fb1a9c3b94cfb8ae633e62668aa499ef0c446714cf584de09c400b4cef8b921aa41d985f899c70b443ad8941128e1f443ea887d10160ddc0cc80b4967718a44e28145139224c447d88c3026e338c16a8cef16762752679c6510f6e1d9a678c26b05492cee4f285c90bf21a9435389ed19ca160428089d9054a134459d4cef899209ac2778095054933b6043808519d71a9439e4ce38c52271409d8143118625c403c8ce313a2146c4ea83b30756132467384ed0ae62a92673c97100f202645524ce38bee0e8431489c5028a272409d814312a224c409b83b1075e0e944ea82d50bde01a4032804d0096012467184c709a2339c4ec86db0b021edc3c3850f06720a5405280d50aae11441ce874c99c717bc4f285c900ce26a4026804b19c62cec36d82a50f6e13dc15b87670e9a1944097818c99d319446704ce792e201e4268800313b21eec3de87e3008e339c4f6858119c9339e2bb877099c72cec15282a10a020c446718ce58f6e1e0a671c77313d9335e1ae89cc8c5318a44f08137010a020432a8cd68f831b7431f47bf8f820eac3df4ab19562018a670c087010a013402586fb163a337636d873699b308140ff837699af060c0df462992a204dc4f285c90c52335c3b089e90ea224f43ec890512ba33644e4813f19ba27c436f8971010a020403c86270c4a05b40df866d13a20f641ee879504662a2a66fc6890d06117c21b4cdd8f6627b466dc6a7151933664f282d319af17240428081037a07140b6875d0cda27a44e88751127a1f644828cd2992b0b640e24629826e27942e48087010a020431486a50e721cf436e866b0cda27a464a81bd02da189c54dca9b120932564f489d10b920af464a875699ab025c1454cd181362e6a314c8fb026e27942e485f9199627a416789e50b9204dc1d0862913a2332c4f48757127a1f6448283a517ce3344669c3df0c5533463718111031e25c4667c175104e33363e087be99970214040866b19930b5c0e24629810e0214040866d0e7606fc21281c50dba05b41ea82bd0c5224143ec893d0eae0b5c4f44cc7837e1b74662c16d0c4d330e1ae82ba99830b0c1318313051132fe2d08792963b021c04287b3163932f61a682ba9977060c15d4cb98fc6011a65bc5c90df618944f04cad8b2e16746564cb5899232ce04d84ec99630b444e24caf876217e2656c55113b132ae1a6830695571ef409f8aaa995314642778ca787aa32961d0842499470f7c28c4ca18d4e1dc264fcc8f1185327664c89469937026c4ac8c9996de13b264bc3290ee9325654a893c99271dc4648c951191f1f3c646c93f0ea1322e1d885f919132dac2754c8780c61bb43fb88e7125132160e681d10a6a14cc05c8435085e2a92641cb5d0bf522ae4a588aa868f0e3c23883d0868b0d1c02a83449903135c2a94c7f8f0e1e142c58bcc98fb171c2e48a650de629aa63dc183038531e623d84770c2931de37f81870c8131d6575844e98e711f41e54c7188fa0f42637c6ff0e7531b6025804d010e1b6c39e4c6b8bb61862634c2c518cf00c405a4c658b3a294a55bc587156d318e254849d0e75318638084c10e75317e1f6863e98bb1d1c2864c5b8ca6190262cc757188e2e8262bc2c30ead3156571875098a7258c628cbc50ea1229649688a4989f1a9430a4c4d8b3216f2625c9970d4e263a624c22b06e9311e5b0893e988b086c02d4c4382da0ada620c7d9187f233428c4c3d8ee230ee5ab894e9873309c3154c038622300a61bc6f515e530d63ec895d17e930ce2d08c3197ea30be5918518985b250c4684c2b95921462614c95f11992afe55f8792984f2c4c47c4c01984e264a01fc03f1801309e603898e90e71fd44938872984b05b43164c2182be198430b4bf38b9e2f9e1ef862497a3177434e48338faa202c05a48118bba1d323fcc15f0cc2177435d86168f9b122c5e8462f80c61f343fc403f807e20cc408862e97bb1f3c2e388fb0bf92cb61a68bf490cb0c7c176481197ce2cb45cc8b1902da0b2c4bb818313262fcc1a6881112fe0c645ee89870a36260c1ef8c210fb2219448282ed0e8218aa610c0210036227c2024811869a008400d835d13462fd44ae87d9113e23045d08811130d2cb65968be7858225ea596c2bd0ed62c6459682cb12ed2cb6010801b178219644c18b2d13252e7e482895f113d20ce01f8c210042007400d80b51006201440487d90f9e1f4c46c88c3106622945cf897b17ce3094188899f0f0e156c27889870b02262c26885990a6930961948be6984330843b0801b003a02d440387d110fa200c3ec895d184a2e6415a897b04e62f9c189897e984b)) (q (ReplayFast.packedGroup 6 0x357e614893c9abb0c4c4e64d5b9a5a2dfe5bf88c29ab31d5c4f44d5780ca012404880d69aab2f646a9c35d0685354604380850dea1af439c47d393ca17240c88c091a3a17ec47c87d9120a352c3e985ef010e0214040804d12ea1ed4670873b13c21b7431283d507be274428d842513aa0f441c8809b0726353e4e48d4d84d61d326a5c9f113ca30240c885c90bde021c04285a11a3a17ec47c87d912ba350c39d86dd197d350e0438085009a012c3db87930db633b636e8736981306444f285c9181227c43348d4313a217ec6138d14981306444f285c9181227b435385fb11fa1f444aa8ced13a2146c6a4c9d51a6715c43b84ced98121d744f285c9032227b435385fb11f21f644828d32996f19a469989d098131d740c889e50b9230242fd86a50f0619a44e88b0f13aa32dc2798d4909a22762604c8f90fb219a432889d113c2350426384c909a227546a489d891ff0ec4466c4c909d51fbe2cc85ba8fa7302433489e5119a1f4c3d889ed0d4e1fba3e9c8cd1812146c4ea84c9032227942e485ef010e02140408ced0bf623e447f87d90fa6241446384ef074210941ea8ce10e762784653c6dd0c492346042808105ae31ea466cc0913e2168428d89d5099206444f285c9010e020468e88d11182231c3ec87d3119a23fc28c8ca70bfd234628d89d513e216844688087010a34b42b889ed0f6e1cec654c6dd0f2523462648087010225744b187d90fa223044688ca8981327444f281910b9217bc0438085009a012c60489f10b42350c2fd88f90fb224144ae8d150f261b7439b873b0f6e1b6a6a3c5810aa130264e88d4709a2276426389e5032230244ea8d4993a21e340c885ef13ca0194026804b009225d43da8d490db616042878787079a0e3c1c980130aae1d3417d80d49a93172404380850e7a1ce433586510dba27144f0803107be189448287d9113e23e420285fb07421a9c287858113d9351e4f281911812275465bc19113ca172469f8cb713e216846a185fb11f21f64497895d0e8a098415a8d45869a1e5a6a1c9e5010e021403480670d4a34743ae86510e261ce265bcd3f0322279404380850f6a1d9c32889e107be35043ec88f9161a1a94353873913da1b746938cb70b02242c4ec87d30b32234c28c4d4187be1ed44f285c9119a241428c86250b2e1b743d34d3f8bde06444f285c9010e02143b0876319da1cec2fd86dd11f21f64482895d197e27c46708d309a7b0b5c15b4d1d8d4e33b43db89ec9813172426483b1181133a6188878a8f1b06443c68ce91a3a1fbc4f44d3785b21d9a3f7c9e50b9206444f6804d009617bc36d8087010a17ec47c88fd0fb21f44482895d12aa1dc42b889d50a362744699875d0e6e1ed467b47bd8f7a1fbc0314d33809a012c2f786db13ca1724043808518da1ce432886dd1a632f9c4f04d0b810a020415e8c7a99d31e34685819113ca17242f78d3119d234ca541c74515061d5a674c04912ea1ec43c38501015e02ac0088013011a09c43a68ce90bd934563288d1513c134d60c48b189a6334c46858d371a6a1e1a69dc1890c8d34e60c486429a6b01340248d349a6f342c698806900ca013402489750f0e14040558013011a022422885b70ab134d6280858e9a6734444f448fb8eaa24fc3e788fb0bf534c669887b713d134c662a878d03222794697c5c90bf51e3668589e50d4a1a9c4f6878d0f6e1e2c28085209a5711442ac4d2586a22e123c6cd0b0d4a279435389ed1a42021c042806900ce33b439c878d0e26140432986510a4534863d987849a1702544f283111a1627a469286a50d4e27b46908339139a29ec49f89410f9e1f44461887d1a5627c4693855b0a022754696c4c909d934ae1678d2986a20dc2693c7b30f05348668589e9062202540c88d209a4b342c4f48d2383223472690c9c90592347e58d82909a3b279468dc5c91a2331542fd4d0b862217bc0438085009225d46858d110d4a1edc39e8ce50ca2140405780ab052a0044009808d1a3317b43a6488392d20dc43ebc7d7110534461888d0b0f6e344268bc95d0fb223e42fd4d11862202540c889e50b9234442fd88f911fe1f643e988cd120a217c68b89d11a3219444f04d1987be18ac312816d0dba1b7c4f887a70b2e14643a1828f1632272268bc76300ce26a402489750a3619bc32b80af01560a54008818d056d34460c889e50b9217ec47f87d310be34443b34d1587be344e36f86249a230c4404a82bd05320a444e44d0b832227942e489ed0d4e33f44aa8d018fa223f42fd4cf78dba323e65f89f0832306443e7880510f6323c4f48d01026e33dc4e28145139227146858095026e09ac1508311056a0d3416580b503320db2687c031059602d2685c13719e1340664789e91a02341e16a89c89a03051416b89c499ef0214040866b03892a1654288fc99c70b546824cc9810a02046644c8f991e064259dc6df0c4d202e168875a8c530af43ab42938ab6143a0c8c9e512a218a44e28b3b13d233dc149814513920c4415e875712821f4443e893d0fb224142e48cfd13da0ce44e6837106ee0d341a8819113e21ecc3d486dd0df6189c4f042938c5227140a289c9026e0a4c3f1c26b054d0a4e59d89e919ee0af43ab89470faa202c04a8293016913de1d785f8899f0e941eb8404852718a44e28145139233dc4f28b3b13d2) (q (ReplayFast.packedGroup 6 0x1c143d348f18ca223c468a8049009a156c60487650f6a16544f884d70b42376c3da89f10b422fd46a183510bb637444e64c098f6e1d92478cc091c7227b4024804d0ab636ec2ca84f30f6a27c42d085bd11d623c44a988f312a2259c64b8d431af627226ddce391b7538ee4a188fc9b77021c042873b0df627c44f6855b0b4236ea71ccc091bfa33846a589dc9c6f30b428c48079286201a717ce2f1c6e2d126f4cde912c938de1ca85589c6b1a642ac48a39286228a719c699061d38c603280491c592d164ba89a9168938be032804904e638b613b80d49c571b7434e4e2992ea26a467a874c9c4f05141464e218f661bec3d34e1b95be234a6f2c087010226a4034842908560ee41fb4d9796b21e4a68acd1513d237944ec4d55810e021436e86df0e721af44f24d159c3634543e8804b009238846cb89f10f561d943d387151aaa1e126cbce1b13b21674710855b1c4a2fb26bec087010a019c0348d971afa1cf2712c087010a1b7439c8d950d7a278436f89e49c470af41b84e218f6e386a70fcd8d0f25387616589c49c37012402685929c330b3c4f44e17810e021435286a70e6e1bcc4f24b8d86222e3270ac6dd0f29384e1a682b29c23192c3204e0f99222e5a706c6631669382e4a986a512a21dc2704ca7b13d136661a683511b31381e2688ca29c0b14646afcd5f0eb52cd60438081166925064a189411015380e1d08e018ea2311c2754dff8cbe30126fec6cd010e02143db8dfb8cba1cf26fcc59d1b3537de47485bc96cb176c0af864f0c3123264648b65051537d61a887949be70f7c5fd4df192a6071c43382ea89c3004400a84e09bdf193c30a47f38fe6018a698c6dd0df6370c6984d3f8c92185268ac9d9009201342c785930fa237944f4851b13a213442cc8def1a7e1edc4f88087010a27841ef851911a6235449688f31216259c6f88d970e72197435e89dd13ca171c68a4df1995227c269fc7b7010e02146ca86510de61d9c39e86cd1a7e27726f7c51b13a21ec46f787a69813192c60489dc9bdf1b7437d8dc313c237b61ef8deb8a32234c6f4c92d121618926f3c6cd1a4137962ad8de38ea237864a0894311da31326efc661138937762ce85bc9bb72fa42de4d0b85a2342c4e24dd991e623c23e7c35d0f9d375e00980d31a55375621189d09ba309cc3a647cf8f9e1f4402680490f66164c2ca84d71ba2374e37a87ae9ba32a84033804b03de04cc098874c95ef2bdc3414905878218d630a8635073d1f3e139877f009601243e7834a8fb332443ba47cf809201343bf85950b26135c4f683110fa2156c3d7874d0dba2e644f486fb0eea253c4a887d90f9e241449f862913c2171466282b29b8b0a9c6e0c1370bf5338e6e685bc996f0c443ba4bcb863e1dd23e8cdbf0b2e156c3e887b50fab35cc4f447d19b8227b46df87d50b2e156c0438085009601246e289e91796194432e866b13c227744e285c71ba21dd44a789550fb21f4448288fd196e1bd43d4873906ba1a941a48da10bf6272409b8ce29ba31f546e089ed06220ca44e482d517b209ac28082a29797021c04287650e76146c36e86fb1b8627444f083df0b7a2f2c3124dc593da021c0428dd10dba1bec37a8dc313c227946e2873d0d4a324a6e2cdc50ea137463a8893f0f9e25443ba8319139a373e1ae87a89b8b24f449f87d90f9e24144a886250ee20f7c6e24dcd985223a26e5c66d138937264f286f50e71371e5c687569b8b1a9c4e8865f13b9370e37d86f513c2173c4f24dc18faa01a403285810b6536fe03480650b6d36ee04380851b7536f661d87749b771cf439d86a51b731b743b88db798761e4a6dacbc712a936ce18c89cc92bb16f447488eb0fb21f3c4ae89510f2e1dd41a683291b632e644e44daf8b7a1dd46d6cb8911d536ae1a687a8994f0f546534da5812a36926d4c83111d9369e05282a69b4b0e842864da39b0a1d326d0c1451619367e34a830e9b3b1af404380851b2e1b7439e87b713d2366e62987929b332b144e64d97810e021439d877b0e6d365604380850f6e364e328873a9b231a942fc4d8f81360a326c6c9631b17250c4844d89828a0a245ae8b0e9afb1af43894d6b8136327664e87569ac3178c34d47d580d201942db804d0092165403280690b6614fc6b58d610b2e35f429089d50ab61f5413a87b10ece1d242ad89a912ea19744ee8c091b121c144f08ac913a2105c20f839f04ee005a6c4c74900ce012c3d486a305fe07b26c3c04b12ea049c0b147d593aa1f546aec26b13911f5615e8261196a026c46487d510c20a2c1398d5c9afb358403280690b6615046b585970ab635f26c2c011002617b26c0c8cf12a624c26bec74d1afa27a46c08ac30bb62bc44ee878d012536064ea84c900d226a46c085df07ee147c04380810cc610941d08d839ace13aa6c0c9e113aa277456489d10cd23602564c4c907be0ec428c8ac909d5360604380811afe0e641c984249aff021c0408069135201344ba83f707a210926bec74f0a412bc64d489750bca2bc26bdc26b1af3176c3a64d6b9ad627a46bbc5971aeb156c6b9c2cf1ae31d545efc5bd17be2502615cc2b1a5935be0a282909adb05145a54d6b8b2e156c0348065009a01242db85950f6235ac5ec89c89ad727546b4c09b1a5a359e4618d658f9e358e47585bc9ac30134024853d0b1d) (ReplayFast.packedGroup 6 0x17ac57f49058bca2412613c5c7184d18d62f286349d0b00bc7424da3811e368a75cc2c91ad5375e26f8dd68f77007c3dd4e778b8e39da741c5dd1dc5395e28d8e5698db02146364bc98b9e2f2271fc02f1d05354613a8e3e975309b45d44c778bce31da580c02f16012bee2f18afa84af01f412b409f803a027a0a6c01f0299052600f81488297007c0a543b780420eda584c02116110ed601083b495fb179c57e44bb80fe12ea019c01b006531ce1078eb888f7021c23d4c118c923042638c7b31aa12c2e0148c7291a3196446844c5805231c21fbc02f07ed0fc601783f087e700bc1f943f5805e0fd21e7c029079d097e04384c48153009405440ab804a02aa085c08504bd020e041810a806b00ac01a410d8106043201bc02b006d07e60fc8b0a95eb00bc57a43cb80520f2a057c025015d05ae013816a831b00b40c643d180520f421e6c02907990f4e01483d282d3009c0b44165804e05920b3c02702cd058e0138162815b00940564e5188e239421a3c029068d3c06332876a8f77171c2e885d30006052c3dd894b10413bfe1398e909dfb0b041b84efb81f6165477cc05906953bde22585509deb112c3504ef388961a6a778c4af09421cea251c73509461cf2777c44b09613bb65f485c0922f24b448b495192a21d52775cb570f253ba6144885d92862172773c4d1185d3b3e2d38a3e9227254c48947f19da61b943f2c0630fe225343f28ecf0d5e1ab40234ee5878a1872771c6c50d3611c430a495192a224fa770c10506113b7e35f86c100b53b760f183069db7039c3ba4ed9842607ba76bc47d0c353b5625985c09da715dc768c3310ee93b3e3b9877106620cbc2ba80469d9b025c198828a8fd7011c47387ea9d97169c764c4d10a313b1e39f85f89d8b158451f4ec39712233a760c5c7148121ce43980629d3b3a742e04c2398460c1a75fc047076a1f9c44ac93b11293af6188809505153aee45d8893929a224a056c08901da02b275cc12502d104b6096812b060d3ade3a485dd0bc207bc1834eb587aa18fa759c5610ee13ac62ad85bc92a3254c4a887729d5f083c1834ead8e0a1eba755c6df0f252a6625d8a9900c53aa60f583069d4f05b40e14ea587aa12cc2114ea3838e0c3a750c6650ecd3a7e2688a3e9d3b12cc2144e9b878a185274cc9630f253a5e0b682b89d2b0c3c18380ef1565304e3688c129b4702446d1489992962262749c5fb0c02172c1da4e9183060aca747c4d70b021e1c6408e8d8aa2087c0778aeb00b53a2e2ad85810b7a3a262cc8a0e9d0f23b42bb85bc9a73179c69c4e8587e2127c25687369d070d6c57a4e81848e07ba73fc58b0b12016a73ec59f0b82122428c4e7b80ae01641a14e79820e0d9a73bc75316aa18aa73ac2a5054203dc0554e738632289a581cb031ce300a430c447b88f61312645c5c7191534de3358d36926324c43a24e6f82a6185a5f1c02d17c539b61ae88f09cd71c0c1af87a89cd30094014850c9ccf287c50e8a211597132c5654e658cba1872731c7830e7a03ec730c21706852d760a28b5d1b41397e4de80768737154c2aa839b08a139762e385c914c53966077855696bb2d741444e51871e1142727ca530a3628c2613c625184e17e2721c02501ee2f326c0c7451b021462717c0250052143a6becc9313d1335e4f08d7d13e2242c4f6830513d21f442ad86fb0f5e1d4449f895312a22e5c66b4d7d860a27a46a0c55b187f16846b9492192962482485c9dd12160c144f48d1513c216044ea84c9010e02042ad8e0107420ec429089d11813194c215490b9a2a160418289e90fa2156c290890a9583098c144495d89d62dac2fe490b93ba27544ae89f10b8e187c26480870102019402489a900d21d44700894507420ec44968dd513a2242c211862b07ee05b400984dd072a15647178cc301a9257626485a10ea2380449e83a112be375461f48c392a6230c65949098f621e9a182c9091bfa1edc4ee83051aa21f4c4ae43059a2a24242c089d51bfa27743db830513c2156c4f88d7d0b4219a456489d092bb3454484858113aa37f44ee84c9060a27842ad8c090cd227441d88ac11a81242672189ed060a27843e8855b1c9e146c4e883df12ba1d7432e89dd0b8e1f4c4848c3713e22a1e2d085bc921323b4475894312a624244a886250dba39424aec9ed150e27c42d0895c950f27b404380850f6a2bcc39e86a5150e24246984e4f9c860c143e8855b1c9e197472c89f11cb71ed43b24e598ab61f441828e431c9e19744f089ed010e02142d08e590e6e1b745f64e598d4a1aec4f286df1cab30f465f4e4f93da27744f085c71cae27441ef8e4f1caa189272bc6691bc93956483890912a6250c4a88963197e27c457986f51ca732844f24e51810e021439c86a50ee135966b289509c9f1b7457989f10b422bcc4ae89f09c9b05b43154e4b939a156c5cb4e498bf223f654388fc9bab021c04083d507be3752723c031080d391613582a29c87012402685949c832e5c6ddc09b12b22dbc6964d9d8a861d32478c27305750c1647887d1060a36ec47883050ca227c42d08d9c9c7f062415d4cf592ea26a467a430591e2178c68a87d1009201342ca84d70e9a2d142f1844d0ab238c41828afa9823021c04286f31821383628d8e0c918b250c46284ea9c7b2ff42754e39928623126ddc7b11a87)))) (q (q (ReplayFast.packedGroup 6 0x132458f898f142229842ae82630f2e258c4b089671c7230b442a888b1bb213ac28c83870a6616ec22d83fb1ee12c7e58f8a1b0f2e15746ed4b1f963e1e5c7b28a06963f098c264896312c238e4616885511162c7c28c855d0a66123c7af4f479e8e1eac7ae4911910a244464286829ebb3d0c7ae8a1f145a25fc4e58a23141228842ae84cb1ef62d844458e6709d634b429a853307f20eac04e8f73110e259c3cb8793092608dc7a5cf4b01753dce28c8f73111a02ec7bfc2651efb1f0c4094f7b943e28847bcc55d1ac5205e35588169ebb3d0c7ae8a1b141a27cc508897b138e283c2ae84cb1ede2d8444584eb0a6a14cc1d883b3075602e47bb8519110e259c3cb879306aa0ba42498a89111a17346664f77979e123c7b9888d04ce1f0c7b088af0fce10e47bac6ab12693dce2e385cd1ec13d767a18f5d149629045da89f89ec7123c7b08439075e117c3004f5d9e863d745308a4d0aba3d8c7b74f71891e3dae1db889111322ab42e983e89ebb098c7a18f5d09963dac50389c312ee15747b78b61111a13ac2e383b10bea27fc4fb8f5b0cae0af43b34f6f92c23d127b6c88d12c13dae7a18f649ed31a943c14f65899615747b288cf11d614642dd803f058a01fc244814509963da42e585cd1ebe2304465888510c614d42998ac1017211647a74f5f8b9a172c2e384eb07623d7a7b4c4cb04c63d9e42b8b6f19693d962ae8f6396c232d27b0c48f1ebf0fa4001889c9ebb3d0c52b8bb513f53d6e1318b6110b622341468ac10b96173404e831b155a32e47acc56f1eaf0ecc2754f5588723d4e3e188ae9e8f1eac7a34f518b3228fa7a3cf511e863d1a7a8cf4314e629844d189ef140e28b45258a571436051426887510aba0b1c131893f1c022d8442d888b111a0ecc1d584ed051214d42e680df1e9f0c6c5524f479e8e280c52e8a29142e2ed61a88bb512d93d1e7a38a1f14423d362ae8d729e972edc5444f479e8e3d2616682c313e53d1e3aa893d16ae3d161a8879692db0c4c4b64f438b42166452b4f4183ba1a7a79fc56114a53a560f58e949e7b106c20f87369e77158452b4f399826016c79bc3c90c353cd6123824b02693cce0c386469e6307ac76f869c9e5f3b7c34d4f2d80ea129c795c6a3128607b2794c6530c7d3c9e25584a7073d3c96035806f0b653c8e25583f69677173c59d4f2194020b2c1b84f1b9e363c7e53786a714c13c7608280d49e3729bc7888a609e331e344ee4f179cba3c5635385f89e27246c46f8f118b9217e2738c0271ce13c3e0138025054916d62f5826f0e9916c62da80730b613c36037806b0b6d3c2e38e87270d353c2626c85e90e993c1e2f2863e937f15845264937926e26fc3b84f059e06164c2834f038a1a03e42834ee384e231ce26d874c938301a403285b293571f442bf89aa937f1dcc18f8561141d26f6106869c9377158446a49a9802209c44d449b997f21dca4dbc05701a926d60138025055126ce017802d0c8d26c634e89af8c3624e60928938935b051458a49ab8a7e160c4a1805a935302944d3c2a50546268610d8164926f24dc3b8498d8a36195c3b5496d84c60afc4b5c1450511257e13a827711ed254e2ee84d707822536226839e9297146c331876a92871a6c10986a292770b2c1bb4939841e058a49bc561144124d60a18b0c92670c1467240179312005a497c9a1125d24b64ce892c924f2694493491b9332246a47bc98511ed23ce4be88f291cf265447348df9322237a46dc97911b523664c088d891ab263446a407792ea01da45ec975117922de4b988b68057008c0154877803221da498c02718e500d60118034806f008c01b403380f600ca03bc96d00ed003e0078076801b003403b400b801601da00bc9b3002d24be4df8016925b26f400b49279382005a48dc9bb002d23de4d8801691e726b400b48e79372005a46fc9b7002d236e4d5801691b326bc00b48d5936a005a45ec9a9002d22de4d3801680db01b400b406b80d6005a017c02f002d00b60168016805700ac00b487792d6005a037c06f002d011e43b8046800721dc00147e190ee1f82031c8e700c51f2647387c88fd3249c3f447cb924e1f2a3e2c9270f8922d649388bc9163249c458481b9276206a3e1c93b0f85208e49d88228fff24ec3ff47df92761f7a40fc94d103d22b64a6891a911f2534456483b929a20ea3fec94d0ff920764a5881c90e3252c4384839929620e242ac94310a921164a18844911b254c498484f92a6213a075c95301d5222e4a988da90cf254c433485392be214a420c95f10811fde4af87f6910b257c46c420b910a082a090c88502411fd644287f490d72214435480d910a2032236c8f308d9210e47988428fdb23cc3f6488991e6237a443c8f311a90e2e496838a902f24b440b474592721d1242bc9370e892156499874490a724bc3a24851926a1d122ecc8f70bb1126e45b849a88db22d4236438b911a0e2a427c88907152116445838a9087223c1c54841910e0e2a134c85504d1207e4288268903b213c134481b90a609a240cc85704d108e642282388417210c10548179082082a090c81f02411fde40e812081d7205c07547f5903603aa3f6c81901d5018e3fb80628fd31fd403140478fda011a3f3c7e7008d1f2e3f4804680071f2c00147c98f92000a3e2c7c500051f0e3e1800295ff) (ReplayFast.packedGroup 6 0x32e42ec864315120e84352855f085e12e436e816d069e094c0e7846d04713efe189887d11da3bf449d85bd0b820d3c12a85630abe12dc5584fa98d863ea430a4fbb9e863e144f98a0f09a20d445fa896312ce25a46168dd90fae14647dd89c712f61d943b3851b057a282c1ed85bd06ea0dc42b1855f04023ef61298ab09f77192c3318a1307be282a7dcc5cf1bd93ede32e86169f6b173c36f888d1f6725843c94fb1824634e43208faf895a0fc27d4c4ff0f0517662ed864b0c7d0b861c48f430bb2295450c8a71140a29d42688263058e1d5449f893d10b6222c4468b5705c117662ec8f9194363e4450b4fa39bf21b7c3248a128bb317bc7a182631f4629cc4d18a0714ae0b1c2688755127e24f442d888d1852171428c8387198204dc09c87c91f563ea453785d90d860f7c30d8fad878e28f27d5c6cd0c2d3ea62e7864914d13e9e4b18fa5978a315a7d1cf431f353e8626c83c1073d0b861638b430f2e0d543c9873f0eae24f44a38c291bb214647ad8387092e0b82646c88d19193e7e2ed86149f3b127c12f43899e860e245088a611f373d147b1c9690fae3a2e1a88b1f86263bf2170c7f305c204e43e143898b620b741c48f43163e3a2c52a8a1914e2267c5028a7509a23e540a28f629f2717ec54486a9155d3a2e7a18f93143625ec4e38a17141e134474587511bf224fc49e888b111a30a45ab82670a321e5c24b835505d21fcc29d83830f853e661aa8ab09f2f1d2415a4f95858e1d4a7c9cf431f2629cc5038ae192da2b8462b4f93976a280c7c8cf490ea63e3e1a88f87986a24f27b1c93f127a251c42d888b18522d5c6ec851905c21e5a58fcf43163e295c4fd8bb5141d3d3e3288766963f134458f834d1f0e28644f5899f140a29d4131814517ea258c42e88550b9617347b185630abe3d3a7c3c34d09a23e1c50d89f312f6271c5fa8e8b12c625844b28967185a21544458dd90a32099c7c887c3115e3e3c29985bb0a6a123c22c80b90fce205c21c4f8f92f63e443e189c70ac6157c3f388171f1e28527c8c3e507ae284c7c18a0a902f050c18a8255039a205a7c7c55b11853e1e1a684d104c63e1c429888d10b225843cb896d140d3e3635285fa9f0f3e1c2e485cd0b96098c1a68f8d134625b415f831310b2216c59f887b05d60dbc12982550f8620f40ea4f8d828a17342e5834d17ea258c4b38f6310ba37642b1855f1eb600fc7a74b1f89a22c7c50d89f312f6271c50c8e8b06a22fd44b1896712d230b442a8dd90fae098415a82bd0b8239f41b88375062a094c3de85bd08c603a465c4e8b8b9228541a88bf512ce376474588c2963f2c7c7c3cf85140d3dbe4468f6e9f0b0d441898f6997ea25a47a3c7d71df92c7e13184d1028a3d1c7b48b1f14ea2fd44b18f6310a92c7e13184d11cce051426885c50b922c7c2c583051ec61e5c4d28a6f1cfe25b436488590f0a22141088533085a1a827b1c5c90b9a172c2e384d112c6258471d8c2d11161464299803f1ea63d8a7b4c26309a23e14429888d11f225843cb8f689f0b157c2b1855b028a172c2e68b1f13d6267c53a8bf512c621747a7c2c51e9e2b0258fc5c9163e05145fa896310ba3e1a7a3c14504c613447a3885310ae22346c088f911d221644448961007e0b842de8f6994ea05142ad8f690bf50b867ad83550f26125c3de82e10ac6157c65c831b1f093d1e7a38bb514e93d1e0a284d11e8e216c4458f8d05c30b8429a4f8d8ab605147c3c78706223e12170c2e11f0b0b145604f478b9a172c26888cf11d6146401f8f5b1e8e16ec244834f15153e0e28d8f798cae1d927adc07f0b813d1e2ad85c9176a2c7e53788c38d7a1e0a1c4cf47069a2c7c1c488c314113d360b8816f1515230e50f8a21099615744618a210b323de450f438987123d447bb8f4d1d1216642648f5a9eef16645264f4d9d12098c264859913f63ddc52a49d993b2003c005800d11a90e261c48f4d148229744c789fd142229347bdc2c704c613242ae8755127e24f44a38b61111a30a47b2cdd90a323d7e7b585ba9e9b3d344fc8a3f141a291c2688263058e1d5449f888d1ef61e9a7a6cf5f142e3d345074f5f89923d7c7adc98b13ae27ec5298145058e1d547ad893e9ebf098c2648f6514063d7c7b8c853127a315a7afcf651ebe1e9a1c4cf711482297c4c78a11149a157413184c91f0a2d84445888d09d614cc1c4845b1f0e146461488e90b76121c7c14f8b876e3e2600188969f0f1574275845b0712263c2478f829f0b1324131855d119e23ac28c8f670aba16ec244898f070e3dac46088850a6611647c1cf830ba6173c7aa4f839c4229627c0c5d71ec13dae1c3848909d60fec2308f6a9ee33dc44fc8a3f141a292426882631212399c7bdc5c70b92290c3828a449ee313247b889fb141e29541318f779212399c2e385c9149e1c145284f71899215747b889f312f6271c7bc8b61111613ac29a853307620ecc1d580b91eee3dce67185189ee3157426482631eca28144848f671ebf171c2e489ff0e0a2802733c74510c625b258fcb1f1ccd3d76131888c9ccf3d0c50f8a2d12fe288c5048a210aba1e5c7bd84cb12c62d844458c2d1cce233469685350a660fe41d5809d1ee52c7e7a18b1f149629044fc8bb514192c7e7a184c9163e295c526898b13ae27ec5078797028a25841628f5a963f)) (q (ReplayFast.packedGroup 6 0x2f27f2cb1b1fc93ea611c90611f52281a830c23906a241825a0cf7b03fa2d0442c50618ae22f2c82acc35129d2eb62d58bac985f16ac6178c18a09b15c47204fd79f4a25527d4c2c50ae22f2c4aa885d04c60c7c55d4e638b46408a11cc2dd04723ea450d89f312fa272450c8e63141a135c2c08e591d1a285c2cb8f209cc728644f99055142e0d447eb8a11059616843cb89631c7625a43eb89671bb225844898e3905ba413436e8e630276050c4e4897d20c21e143c1855b156e16ec10b8fd0a0c338ec4e389c912f625f435286bd179a285406e85c919de17e482fccb907562ab2826ce391c760b74731813b028641343c2905d86220dc2826ce3b138e27244bd897d0d4a1af45e68a1501ba17246778681197217e41be8aac9cc7398c3c186a50d7a413282dc5c91429398e4e4897d0ab6161c2dd902f179a12cc50587850cd2398a82cc099016940962ad90249faf0b744e4897d20ae16843cb89671bb21b3432e8e630f0612cc7eb50578f0e1e1436c8ab6a0ab0d44829cf870ea11efe5448fe720921efc2755051892e1462827c5cd0b963332826cd2f1429412e7f38cb320931334666504787421862822c5dd0c2d410609581ec90271f0c40980bc9f533ea47c28a07058a098c820904386264062820ca0713de268c13184c901360c4c1a7828b10b2218442d8c2916de376443d8d2d1cfa24ec2b9856f207f1ef481ec255197140ee4648d2ca07302f4176503784ea09dc493503580f601f40d1503385da40c605b8552a05f0ec4275873f161d40b61158235033940ae3aa893f16c20e9a1c0c381111940a63de8a8919723f9c1d984f0874f1ef43f98a8919723f9c3e184cd074e13aa813cbc510d140961888786a0471f342dd50218762180280fc5a11e8940763668990a0370ec4278501981363bf45eb828aa02f17ac0f0869c851f026c14750158ae602746964ff7899221527f9c09d05153ea611c8ff71fe63ea2809c00f001600b2808c28b01be0bb2807c03103414036341845f0d113f0e30c861502463f0a805c0bd05e13ffe2ed86bb1ffd40262ee86c70c35401e25c900580621022801c277012540062ed8fff8c92185a7f9c2dd1f0a26944f88a07149629cc26b8581058e1e1c3c18e8d0622087c7fe8a610d863fcc1a14fdd828a171c6d086eb1fb93e4e2e486e71f253ff60a28b1b15813fee0a286009ff33d245e34ff784723fdc7d448e5808e23942be4ff785ba3e144f88e5914952ee61188bb89d1b1e1c3c18e8d0aa53fd66978a449d1f1b243c24e598b021e1c3c1821f09ae38bc7478e590d861b5c02d8ff381de03dc2ab850f1fe3129c7284e598b021e1c3c1821f09ae38bc7478e5901ee016c575855701123c7272cc21f09ae1604717850b0a1e146c23f83cd00b60e3c72c4fef8436058a7f6c6e70f293fae379863e9fd321ac4b44fe78ae615bc5574fe5858e3dee1318f7a89cf0a3439f84e70bf93f8e5b384f096d3026c5b48cb29fc313345564fdf8ade3f225d8c2cd17613f762fe8a8908d22aba7edc6b7008e247a7ecc9df15613f5e2ad85ba9fab0fec2dd4fd389aa22327e8c4b30e713f3e3de88909f9b1b7c6cbcd970ea53f2e2af8fc9897216ea7e3c6190c2a3f0e10e81629f4731e412f4f7b86363d960a082889ebf13545454389915632e2170c01d003e0a3211ccf43071217bc11c82e11492295450c899f14ea15741318f450c4313244b189671c7230b47b2885485c317bc7a182e10c4229cc4d18a071496295c7bd8a1a8c430b847a1862113e6285c790cf45128325044b146219e860b843108fc31e42098c51f89fb14a6294426482c71f6a1d54527893d0bb630a45ab85190f260f543e04f2184c617bc7a284d112c6259c71c8c2d178a21546ec85191f9a1d5c16389f912ee3d7a620cc41127918863108a17141e3e8c6fc8a150dba3f1a310c2631e4228fc52984c90ea224fc49e888d18522d5c28c87930c4219245274f2184c617bc2688fcf0f263f2c36e861f1f6a3f1c7908fc914d53f3e268896312ce38e46168bc510aa376428c87511f9b00fc5238f5f8aba3d7a7e5c2630f261b747e3864909a229947908fc98aba3ae27e3c5dd0d861a6c3c18f818f0a2bac7e042e19e860b845258a571436157426482630cba3f0c5378f810b9e22346b14f8184c6292c264855d13461d9428f809b07f234b44608c29110a214c28c85330baa3e027e2c86911ba321664282ea85c33d0c32e82e1141a283c2ae8ddb1e893c8651f8a43148a13447da42e19f863d0c1708263147e29442648fb5149e1d9c15e809b1e8a258c71c885d09de0a341d0813718d50b861318fc31e8613441708fb506a20c4c5fa846d1e413f0e2ee86c30f061e1430a847d1f8303ec2c742e19e860b8444389671e890b862f782e109a214641ea85d90dba3d8c3c942e189a2264c7a282e1185d3efe28f876485c3098c521855d05c23d127ddc09b0aba13b2170c96312ce38e442a8dd91ebd08e61c482e1047228647d4cf8514e911b63eb896884733d0c7dd8a0714ae286c13184d113e2269432e823914d211b453785cf1b020f7c5948a3c88db177436186170f061e1410d8e7e84731344131865d057e0c4c4f789a30bb61d9428d8a3d1f5229bc7df880710ba30b442a8c69158214642ea85d7012e04dc0a083d507b6333455686190c2e) (q (ReplayFast.packedGroup 6 0x94c5444c5d8a36198c1e38c5d0c310e16163907f058e434c5258f3b09ae0e12472cf85047229d43db88e49f5b43c452547df8fbe1f9a6c7c1451b1d3b5e2ee8ed721f923964728f851f5943f62ee861b0c2e1c7432f8a81079542c626584ea9f5b281c5398a4b1f2a24fc42d8263062643c2472cf85140e29cc1638a7506263ff45308753127e216c472831304c6281c53982c70516025416e90ef0b2e3d0c2c08fad216123967c28a0711ca29ca87dc3d721d524de07385bc91cb0b1c1898ffd14c227bc4d1826318ae35cc49b893f128a24f44a3894910b622946148dd90fae0a2c18e85c106e20254231834f11ca41a486d84d51cfa2a22802c0950a1d3eb6863850e91cb156c27189ef1346295c47284d708ce118c28790051f5943e626b85810a1543de2eb87c2a1eb185c30d8663079543ce5fc8bcaa1e30b1455d50ef89ae3d0a876c6e907ba37a460c50eb89a61462874cbcb21cf36b42dd50e58ac22f2a871c31f17963b4c3b985750d6632e2821c2c120854386268888ca1bf132428c4f9b8b3a3e6a86ec88511d1436e162831d1ef62aba86ccf1d0aad435e28d906aa17f42fc2a850d58d761852869c57120fd434626f90cf84ee1d327d5c6490bb63eaa862c5632189433653585c914b9432e13a90c98bd61d32863c3c70a49431605c8534a18700c420250c1820a024a856c6e5215942fe0828556a17b170423185bca177062c32350b9885a1a6a85bc0ed011202a285ac26306263bf417690b390ce21ea858c4d70b0238bc283850b1902154404a80ed011203541c78471051601cc032831108a21b243c550ad828a3e4a853c6c30f15429609c828ca1331b0c30d431d84c60c7466a504384c6410a7f2c94515be18b249bc2c71fc908e649b8239143642644f990a7214a258c4b089691146362c5c48f790aea15dc85650af86421dcc0fe82eaa15b1f5c50689c712f642b43b387690a36282c0189097215e2abc544865d0ca2284450983df0dd62fea1aac355151142be19087730d66197450850ad857a42a2855c6b3126942a61a89092a14f24dc4f98a171282429649b90a3a03e286a850c0a301f9427e3cb83550eea1dc42dd8e63064242762328ab0a13711bc12f509986a24154848509386320dc2848c571172d42264e4800b001e003447950838eaa24fc7bccb89172d33e681783b10d6204ec67c84ea926f08e47bc89371e762f2c83bc9591bb23d0c2de49379ef208e483b82c5126d3b162b88ec4926f3de411c893720ef27ec2b0859d202335945e54fa996ae3d0c3cb4e3792c60f7c71b4bb984c60c7c2b38fa89683176c60249379ef208e41a8901120ee262c4eb893710b2218c5ab895b16821e5a49bd07713ae262c8088263063e0b745dc879712c22e24433893717960bb42359062a1032abc84c50778ac216745e5900798761e5a632c955129e2f145ab875518ca1e5a7d4cbcb12aa217455d4f79a106281c1628fa92106292c26b8a0713de268c293826304720c7c7bc9011200e21644318b3f12b60bb41758bcb21121dca803ca4b20ee29cc80889ef1346098c18f828b135a29848408955129e25644518b3f1bb20bb48039062a1030c7c131828b012a40444f789a31796156c2ba850b0a1e146c1d08a3d006241a426983d72126098c8405077963641dc83fcdb5179541de18f8263202227bc4d18575178e21a48404f799f52420c52584d7140e149c1318239063e0e145398f7912aa253c4ac885d11462cfc6ec828b135a2984803907f20ed401e2ba9006a0ef098c42e8a07158204e47bd89ef1346418c3f5906905e220fc11781d50baa41da803c0951496401c28d8a3d0972170a803c50d07420f1c8038a3c9ef3292c50384d7070a29cc293831f17963b4c3b985750d4a424442f8861159a2e544528b771ef207dc35786b314de29842ee865d0c2e058c093874c9ef3292c4f789a3155e3de428d8a3d006242641198229034142665449097896e0f6c2034401896e0f6c20050958b3e2a227bcc55b0a163de404a8c6914793de628383a120d63de45308d6d14d142462ad89ef1346098c5608f7b051604e43f58095107e142c287851b074228f4018906909a60f5c848906305e2424e43488a3185a10042dc8518a12308bc0ea867d0cfe210c42b43859b6a2f2c769855b0aea2c6c18f8a4b1ffa298413189ef13460a2c04a850f07420f1c3aa8a3d127e25144529069006210141c3838511192f965f280b4a11f1f2c471508d81ce422e58d828aa107149c1318239063e0d4484189c312ee16843cb89611712219c5e58ed30ee60bb417590898aea07f48305087801a236a841c2c521054216006892ca107149c82a901104c60c7c5e585750b421e5c4b1896112ce21744338dd905c20bb47ad9062a023098c18f8ed312aa253c42e8b3f202141fe7698bf91d992ee62d18263063e2d044a78b3f16ae0bb41758bb90f292d062d18263063e2f2c3b9857516822abc3f58a89123a41fc3ca896312c221744339081a0c60bb283fc263063e1b9c11882eb0d6a21a442e89ac9683098c5a04fc98aea3f2283eca850ee541ee36f8a64a0f312dc2e0507789a6215233ec67d03a941d608c82f0a0e71d544f35071878e1872837c409139d41b60e3900aa0d70f1c283506995823dec833c139154941961e08506a0c73dec830c7cb102a) (ReplayFast.packedGroup 6 0x156c31b8a78936b26d46b488f294f326244ba87490f6e1d9c53c8669132240744c246379ce218dc4d28005000e00248d1892f12ea463c2ad85810a3623544c284d119e6239c65188cf185a222c4b18533085a1d240048007000a1e4c36e86df123646ae35e869a9ce300140038009234624bc4ba918f04c21d2c3a491ab0b0239a428d88d50ec626142688e71132246e4467888d0b8e17244ca891b23660fc438382ad0c8146e66518519132a0f548d951ab8f6e262426482bd0ab609843a48009000e00148d587631ce2264413588f316d20b5c0a288daa36f09ac4be51ab931225d43a48009000e00143b28a791322407433488f6a03b2b24612c651132929e60048053004e17bc80e90f48c6f09cc8c78005000e00248d1892f14f21ec43a5804f00a646ac3d484af184a1c4403b85af0b1e39a428d83f123661d9c31b82b8a3671d2415687630c85309600280070012468c49787b123561ea436e918f14f225d43a5804f00a6239c8d985af11aa163c2688e690a36261465188d315be0f7c8db8c25057146de4c283df0e921d8c73889910b8e37aa8d9c009000a001c8d1892f14f21ec48d587a9095e1c0c03b51aba31e00140038009234624bc53c89750f4a041c8d588e7236646d61b18076a3671e941a689810ab609843a5874912e6013c00480070032014c00285ad1e5a23542c7899904d61344734851b11e626141898ca3185a3f128d5c1070e9246ac25591b18562191a8d5c749001201dc12486410c8e195c1f84a798f621eac484824d0e020d9403b49758e96002400380050b2e16842cc89a511aa1ec448487ab049a25d41b08301235601da4bac9090f621eac126874b12ea0144027805306ca01dc53c91ab895215628d1d18f009e014c3b685932356165c2d089a50f6a468a8d7c3290b8636b43bc51aba31e156c6b291aaa35b09cc46c51ab8012001c002826b192e23ca8d4c6b3046e2ac28d3cf4d0c5546961b187a8a3471d2c004805315e630dc3d587030e02114403b919f820615628c7c74b0012001c0028e2f131213248c7919f125d46862cb87aaa33f09cc4c08007000a002413588f3131215c464d8b96a33b19bc3b5519b828e04fc8ccc09d232f0ecc82f519590a6253a8c7d18f134a1d2c71789890012001c002826b04e623cc4c0919386a2410a8c8c4a70aad463e028804f0f621e1c1358273068534be359832b0ef11b1e0a38d2e8d8b1b1c362805aa31b015c02a86daa317094c11b902d06da04dc8c4c311054d386e70d862a973f0f7c018862b173e101a8c3c669085546161cb849f07ed460e1f283e71515460619f834100b52c463c28783067e0d045884c458f0a1e0c30b80fb188945fe19d833d1cfe016c23f8782a2ef086c8bb517d8196155a8bdc4c9013623242775179871a0fda8bbc0ef069545d61848211061d45ce116811903a545c65dd830d048a3b628b7c15f0c2d45b619482bf22d705148b351698b8a1d1c8a085f8a2cf38ec42e91658bf6458e3a08288a2c3116c1da511da23a17e28afc5cd04ca21528aecc430c55384e0b68e129fd7178c7f5515b865e45663598772a2af1734132888ca2ab0b541595153955e453a8a8c5e50bce246a8a7c495151145360c182d70381452e19482c110ba38ec1488289012e1d0413285fb0bfa1ac43599149874a2a92795c7491e55451e2d48c189ffb0b1c7fe51458de619028a1c025005214428a0c3a10a0d44fe1e48d3ea0df01fc03d906ea27b16a43c9513b8b5630627fac6a50d7a3fd2802c3a1200944e62d38a4ca26f132c29a51358136422a899c2c1162907ee08981fb03a944c608b814aa25f21a44b182eb0cf21e52896c80f017944ae4a788850a6531062648c4090d721ac4ad5129869a3542893cb6f10ad2aee1608abaa24b103c1c683cca2470e5425283f0a243362c616910aa23f2d9c277511d959a21425c8c6d71721446e81a814513b544661d683fea22f173c4465115808e22fa7cac93f1f29444e4b68a4ca223026c27743859e921d4a11cc385143608e42d0835113e61e5c887c969221b1f5c882510b87be4426312873f0a31441e328876aa20b0b2c854419786e2065c1b943238aee0c8c3ba510391da3a1c7e48cb8a20318541d088cca1ff36b43b850fd840e1dca5a0c6af0ee508e61c2823914321edc5a050e38ab633a285ac64b0c2d428e1658374a103174c0b78626a0c71d4449e8b5721453eb61c78f9188e20f3262ec5a11e412d061c28f9091cb42dc287467d8c9a2d021c2cf85140e23941628a07070a29cc18f89ef1346098c62e8a61028a26b442f885910c2218c42d8acd167e37644ad887b17963b4c3b990e3101e20e42b88a4b134615d44f786b3155e424c1a78a890cfa146c2cf9079147919f679d85711496135c35985610ab6141c1d080bd0bfa0bc42e6867c98bb281c1c28a7318ba217c431885b114a256c43d8bcb1da6156c2b88a4b1e76135c86b8a3d0aea0c7c50389ef134600c4849893b069e09548404c5d940e0c7c1318fad21fa281c1c28a73162a04dc18f82630516025462e8a3d13de268c2cc859f1d9a418c2ba84b9179636b42e15063a1b6418c544834f216943f6503838514e62c5409b831f04c60a2c04a8c5d147a3dec2f789ef13463b3480885750fd641a448e84d307ae14646c088cf0baa2e2435a8772a0ff))))) (q (q (q (ReplayFast.packedGroup 6 0x240038019000a19ac32888db11ce051401883df223e16f447688311146067c2679269a12e3d3288fc2251322171c2d08029004a002400380050ab626ec287892f098e37ac3c186df0d7a246a612c009000a001c9308f0f11e64974934892f0f62479c3b4876711aa146c2688599130a309443e88ed0b7a156c3c187872492447a612cc2d19463092934c225132200240038005065226ec9348bcb19fa236448d87b50dea373a934c95912b637643eb8efd0b7a0d343da91a0a4cf0d4c558526180120014003892d1e1e23cc92e86370052008c3ab893d128e30a46ec9261125e479c46a84d10b3235cc28c85c10ab60f5425991430a4a0ad4212834d241a499618892638f161c9c3c35261a4ba1d5c49f8b891376325a92fc57111994976003800500120af478782c111e5496e37b869a9e1f18dc78752598046009c8a6c6592299495e152897ca4ab1544929c4af0d35494638585ad0f5d491e3d7871d0f55447e38a87a8844b00a40138225133a447c3668e64a3eb09240c6511fa23e26940028007001224bc112899d24a223cc31b8051009e00a40138e650cba0d2c35286bb0c3231ac54689990b8a239c4ab894f0dbe245c5ab8df50d061e548fa88d8a23f08944ce80510052009c3da865d0ece31ac16b924706c60d940858077223e3bc457952518c6e0094013924d85aa0a9291cc77323d32e2443d51d583160aea112c225132a009c014864918d508960048007000a47a446d91d50c6e00a40128027044a186c35286cd125e1d4c49f8b890ee62a3418882a712f908962ee89990e8e171430f8009000e00148f488db23aa18dc4b98029004a0064013875b127e251449e894917122b7c5ab87d7044a25f415383112472269436f87950f26344c6fa8353092a23643de9231125e25443ba86af0d5a156c65c850f0af6262291cc3110e8e0024003800511b647549249239248d49261889232844b0024003800523d2236c8ea875b12921f5c49f886710b62e242e2861f12e6006492689a524920d341ae836306ca260403b83131982098c24282eb06de04e44468225249f134c545524d927a2d5c4a28adf0bba26642e28009000e00148f488db12e6006436f87931a262cec24a924b87ca3d32924c7470012001c00292470f6648e4194892ea48f18dc00387a90e0649160c682baa473002400380050f6624bc7178774a3ab18dc15e82c723a947a60038005001248e447982c323d148e631b8025004e0b4c15251e9801200140038637004a009c91c8311054e23cc194892f0d9a47a291cd2390d4a47a2921d23d2483333c91dc233247548fe4b98019154948f608d8111051148ee113836ea133177484c52398012001c00291e90d9a254449752379ae648d62e1848b097548ce1a68370a46318dc0128027245f0ce4153522d8ace1dd2915c7b717b548a6265856709d93d961928f64a44f0c9414481ff83fe0dba912c3110611488e193920ca44315c45e5521f8ae2325a90ec1e9061d486e411814aa4331254312521790f648565c48c96a427090c34e521183d20d7c187520f86520dba833c1ef061905060a090669fe70c9c7f9520d8eae482e5e18370a41316ac1ed8518a40f171c47352058cb21daa901c3ab0f854806194809b0ae247fe145885d23bf255464b49bb8012001c00291df137547f62cf9078a077026c81d4053809e00a401280530a1a450c26b859294f3051453c51fb862247e62ad8774a3ef1b943de51f5838e32aa8f9c89101360ed2738ce710bf947c63588ffb23df119c3b851ed848607ba8f5c3af08c60ffa8f4c029004e198430e51e7805200948f2c58123c7135c28751e18b3a1e5c29a834d016e0c22437c7cb10dd477e0048007000a15c471784d7002d477624991db86fa10da8ecccb70611475e2d78550a3ab3c3c4be51d38b2e1eba89ac2c92269474623084631199473e1b891cd81d2039469651b985f207b28dbc31f12a146b60a3918f864a0a2231bc005000e00248d68005000e002431b898904d623cc18991b88c6f18dc4d2918f236d472e1a891aca34707a434e4e2f8012001c002855b0ae238bc00b4637a346001400380090f6624bc31b892d0e9600a4012826b04e623cc4c082c321a6005c287855b23931d545c58c96a38f160428745f197121dc45b0888d0be213aa8e2c4bb0b8546fe3aa892ca36b134429951a3800e0024002826b11e6468c00b91b5134a463e0048007000a46b40048007000a18dc4968029004a1d2c287855b05860c4c1a88755127e24f45c48b570eea1e5c8c7892ea36b46fc1b291b5005200943a580050012001c8d180170a1e156c31b892d0e02470e3d391c18b2e35ca8dfc0050012001c31b892d04d623cc13087a90f561bec38187010dea239c03b89990b9e16bc46a84d11ee1363e6c78990a3470024003800504d623cc8d18313235946f60a288faa377041c082830aa347001c002800904d6468c47951b98012001c00291a38c6e24b416182612269463e3a58029004a002400380050a1e16042ce88d4a23f1c0c3808076a03b3f8441081489ce3172c2e68aac94f30ec4587828d0e7e447a464c8c909e126e68b688da936b26e4145497592aa1dca31bc74b005200940048007000a463c2ad91a3125e25d473886370ed214343bf89b5131118de7388005000e00248d1892f231e) (ReplayFast.packedGroup 6 0x25cc00c8743053e13b42b98cb892f30ecc93d4293a4ba25e43ed893f128e2ddc14947db8012001c002804f05ae24b492e87568527026c112899116c2216c149828d1fe604fc3ed83b3075648fa3edcb6117350a4e04d822513221d0c27783b107560a7c3ed8033016900a6112899124ba001c0028009009e0a4c16988f305ae24b43a8893f10b600a44c4809b1c5e25243eb893d1852251456f8b61179e171c4b9801909922c9c27783b307563dcc09f923f064e473c1bb8ccd231708a45444f73844a26447178b0d052249f41464e2f864a051c14840298012001c002804f05260b5c4968751127a30a471788d500522614752c3df1cd313442cc85188053001400480071c5e2354027829305ae24b43a889471bb224f46148029004613442cc85190b820f54259866d084938be0048007000a013c14982d7125a1d4449f8b8905a623cc26b91e7125e38bc64b4293800a002400382931d4a005c26b88d51cd2131c01480230b323dcc28c8ca307aa23dc28d8669084d3dce0028009000e0a4c752801709ae23542cc804f1cd20b5447988db044a26444678c2d179e23b46d085bd0d4a156c2b09143125e1d843c14ea580120014003804f1cd20b544798293098e08944c888db0b8e497404d92831142233c4758907250a23dc7b985170b2e168431289a50dba49b43d74e69852600240038005125a39a42cc88d509ae262428b92869cd30a4c26382251322002400380050b8e24b43a8894515be24f46148b2712921f5c5ca804f24ba14641f28e69002e135c46a8225132200240038005125a236c2e3863712e6009400c8d7305b6158c2af8f4d0c4e4a248c58ab09cd300240028007125a1d4449e8c290526131c65188f70a320f544a38dd90052008c27185211daa108a149c009000e001446d8225132200a4011829309c61324734892d0ea2251449e8947114a30a46ec8521250a23dc8d085191d4a17028d0c009000a001c112899111b60a4c734892d0ea22514452928511ee138c29080290046165c2d08599134a4a1c1ea8423084e1cbc38f87a69cd30a4c2648009000e001446d804f24ba0b54479809b2506201446788eb18d223dc7348f730ae2168449789a524da1ec48d04f73809e00a401185190b820f5425984230ec61092734c009000a001c027829305aa23cc04d925d11b64a0c26482251322171c48388cf164e05144b980191ad2257428b83ab234d0a4e11289910012001c00288db009e00a4012801705260b54479850f1cd205142ad851b130a0f7c946892f23ce235426885991ee54a360048005000e013c16a88f3044a26444b980192296477a149c0050012001c00b892d0ea224fc4a38949171237643eb829311aa479c4978009000e001449688db009e497431b8973004a009c16d89bb0b860a9c6b98b9709160c442d0893b06e2094c439c87306ad0a4e0048007000a24b401480250b320a4c6b9528b8ab6325a944c25502860672943c4c9044a26440048007000a236c2e38751128a2b7c49e8c29164e24fc5e7894724ba25cc00c8e770c4a05c47a68a890756210c44785f908be19dc21d528587be0ec48615283844a26440a28bcf10b636845a58291051a082493ec32724f94a06189897d0c6e00940139188a4ff0c4c1318b5ca4fb08944c88973003211a493dc3ab053e32e293cd1830a31484e1988097052140be0c6824b242529e60a28a790e822c3a812c6df0f293c3e1128991028a002400380051ff617f45a586a50b8a17244ca891b0de63fac32083d502da0ffc0ce8d8f8966094439b4c25874a172c2fe429f80320994556404f809e18dc15a8981000e00140048f0f11e60c4c6c79025125a08944c8925d0046009c1a687551ffa25244bc87d7038a01de128836e809f013c00380050012009c31b8025053e23cc6c79025125a30944c4925d00461d5c49f8bcf16c2216c03b8985205e25e40e0818311ce0f7c93c4077984a00240038005204a24b46c7863724f60f5493c8995056a0adc0c583ed06b601da93dc029004614842135279a4ba08944c88637188639da93bc16d038149d63aa9273927a49be5ab8cbe809f0c44937804ea4e30d7415a526f800e0014004923111e649740048007000a4094496875512921f5c31b82b524af0d3477e404f8c6e00940138051009e0a941a54d8f8c6e0094013925724ba00240038005204a24b43ad893f10b62d845e78225132230944c48d8f12f219b432a898511ce0ec42e385f9161e081c09f809b10b62d844b9801909de13c43a18fe108d63fcc65c4d8f844a26444b98009000e00640028145205e23dc32988e716960ecc1d58d8f04ca1f0c04d8291064a0c9c3f34d8f844a363a817c225132205144b9801907622c3c8178ffb0e8217342e5846b1fe63d9455249b9a4b226e288fc571223d49b61a6835d20862602812c007000a002478788f3184a262431b926d125e49bc3b382b5056e0d3481288f70cde195c8fa5025844a264404d902518d219ac4bc5025813620144038b6110fa406c8128efca4df0024003800524da1edc497526d800e00140048f0f11e630944c492618ae236ee6dd8c96a23f48043a18cb2984b002400380051e1e23cc9308c25134a447c2d087b7125e26ec935c5bd1b5a325a88fc009000a001c78788f30ed21d9c28d89850b424974112899112e6)) (q (ReplayFast.packedGroup 6 0x3cc274ac0051d2901b6002806c9e1f00147924f0d800a3cba4d5c005135501ae002806a80df0014037402d800a00b2017c005005d26ce00289b29cff001473f4c13800a304a76fc0051dbd39d60028e7498ff001463f4bcd800a2f3255bc005156d2c160028b04957b001455e405b800a016a559c00515651b2600286c8956b001455a47dd80f225c404d804f1c5e02d482587dd006532ae07d80f106152e6e054850e91ab466c6964781800a1d2c017802b117a235435287811e1a237c7878f8d1736146c4968751127e2f3c655850f084a390c395878697371e045cd878721e61edc49650f3800a1e045cd87870e962354786902d0a1e00b401787491f1a190c47388df0d4a00ac3a8893f179e2c3409b90f3014e23cc6d088db0e5a06fa879c00511aa22f45e64b9b8e961e0446a8f0d17353e36787878111aa1d2c45e8f8d0f0e43cc20f8e430a1d43ce3c08f8d0f0e3c3446a874b173740b45cd850ea05b11fc1e64f8d8e4e23527b9c26b01513c3e00288d5117a2f3400288d50e961e04283847f1e1a0f34285802f005603dc3c38f0f0e4e10a2787c72b11a93c3636688d49d7b169c3c94cab800a1d24016802f0742107c2fc8643240d1e0600288d50ef622f43c08c7e990b11c42274c47842246e25cdc0f7052a02a24ddc0051e192356002806b00de26ec3c1878b1a4e1edc49688d50b6e1d2c2a98ae916db03bc06a48d5924e472c46a859d14f3314c3cb49bb800a22f4036806f0ab6160446a8b6d18fe348453c87b7124e237c496859d137623cc5ef8c5696db001403785890b02113c46a88bd1cfe156c1308749116e21dc188833b04222364350891b16da249c2ce835109a22fd44b08867111632125b6c00500de16242c0844f0e9222f473f82110d42246c19d88d90622156c00288d504c222dc43b8f2509a216646868e21069a239c7e28aa38b9e215253cc00504d623cc2c088d5117a09843a4802d005e31fc69087b7124e24b42ce82c30eaa134449f893d111a2d5c2e3879311ce1b7432349bb800a09b43a486cd137639fc2c085890b160cfc0b0844f160a31fc3988f0b03ea08824ddc0050e961e2c8c082950792143a4dcc20f03d9269607880d6933b122c5444999857a0ae24cac5e30c8d2646002802d1631262615182a705b205924c2c5a10b752606194877892fb0ecc1d58aa292f3160426b878b1d7a143a421cb2707ca10ec42149738b8e231c31b88fb12e518de58689350c6d25ce7a68a89033a080c55748fb82e240b431348c7828618de09d8aa4852713242778145009e0eac14682910e8247342fd87c304121f9a029c005005a09841318cc311b1013e09f8265051900a662384ee804f026c4c440259b6a1dc200cd0f3162900262f187092345001e38287a8800b013c00c897d00a648c44c0928124ba0024003800505aa24b43ad89490fae0dc41a889a500a600644be8637004a009c153925d0012001c002804f05aa24b43ad89490fae00a44ca86fb249208963d987a880a700644be8637004a009c8c48009000e0014497925d0012001c002804f003225f416a892d0eb624fc5c489bb0ee90146359802386561dca00cc029132a497411289910012001c0028019028e008c43e832500a226642e486ab00a623ec49640538012001c0029259118d008e5e2885d106208944c88019028e001400480070052265492e8e2f0eaa267492c88db04aa02c40d14019800a00240038293002e00a44ca925d00a624bc0118e3b100e20c44518bc5237e00140048007002e08944c88009000e001492c88db028a25cc00c86512456146c4c2803118d23c3c84b819f0346025c1d782271561008e011805190fa18dc4bc805124ae0aea028c005000e0024149801700a624bc13e8029132a013c028818303160b6c08586bd0de619443db873492f3001400480070526005c31b8029132a014c497896311da479c46a827d009e0c4418988d912f20b6c0c182bb069a0d745c289a492f300140048007002e479c46a89b9009d008e47680050012001c149801700a624bc8f388d5009e25e4188831311b2008c4dcc5990b7a156c8a187610f0d008e43e827d009e0b6c01489950306497431b80510046001c0138655037e094412d837503de32aa4bcc8ed10fa001400480070526005c029892f23ce2354014899512e600644bc92592456236c28d8efd127616644c282291f9616f48fe8563156125e643e827d00522654027925d0c6e008c01382db030619540df8251197a0dba029c27d00522654027805312f225545464979809e00a44ca827d00a649740048007000a2f148df82251322002400380051371014e3b682251322002400380050d4a1a9c48d86f30bc6014c3edc6551745014e2f186f300a2002416d86511fd619040c5810b0e6e3a1420980528527026c112899124ba0024003800505260c94717885b10f624fc3ed88c791b60a7e12a893a8527026c112899124ba25cc00c8293028a0a7c46388cb159a218c14682910e820c9c4bc82250bfa264214fc09b09920a7c277498987622db453c429fa4ba026c112899105260514027827d031e0b6c4b98009000e006400283b307560a7c146885f159a32d42ad8573197226243b089bb125e2ab43c185cd1f19262692e829300522654027827d031e0b6c0048005000e447c915892e853f) (q (ReplayFast.packedGroup 6 0x27726eacbcf119d35061c9902c9a1713447b68b8494ef154c4ec40b38f8229dc4f0864901652cd61398f090e9a136c45e45158f86118e13290a48167342c28a84d30e861cfc2638a7713c21f044ee8751127a2d5c66b85a1166a24fc5e789d116c225145ca88a5185202cc4ea87970f2608dc42d806700ca01a423190891a8212341ff83a10caa14244e280951c4d350603c89711512333409f85fd05920e8402780950a11342e4ee8751127a2d5c2d08b35127e274461487970f2608dc03c806700ca25c403492090a321fcc1eb84632112455c3e1446394ee27844ee8751127a2d5c2d08b35127e27445b08945172a229461480b313aa1e5c1a6894716ee09ac15d82b503060af44e28d410062102604a80b4816713241d8920909d613bc66880e7139202cc058840908c609ac03c89710f2e1e4c1a6823705762a240b68183155e4a244e242698f8a09a23e0cb3513a229dc4f08087010a01346858755127e24f45e78b570f8217143a385db0bca277466b83cd0b42141c3c989d50dba375465747c1966a274453b89e11a161d5449e8b57185225144528b95127e2d8403487c113ba335c2d092c113aa1e4c36e863f07e213641c68506a58301e44b884c90762146427584ef07aa0f5c07380b10812118c321816d03062714463819e8f832cd453b89e11a161d5449e8b5718521f042d087930dba4b044ea84c91d6b3ad428c52c1a582419626c9064a58301a48a0c3f10c7d1f063e089ed14ee27846858755127a2d5c49f8b89010e02142ad87710d4a168467687928f831b3459a8a7713c2342c3aa893d16ae25145ca893f10b62d84033806500d2185430b83a1026e45048448cd113aa0f041f887c1012a141467482908f83019c032806921f227642d387c10f25450630b81370c2a342c4e8804d22de05644e2914107960e34018819f02da190a8a0c3c1117a136c052850b21f23452713c2c71c4d2cd653b8b350ca6278259aca77166a16844ee89e1010e0214040842908560f541d08d0b0eaa24fc49e8bcf16ae30a428c873f0f261b742fc8dd58d4a1cda59aca7713c2021c040864d166a10a44ea83d52282221c4a38dd4a28313242d085189bab342c3aa4a77810e02042d08751128a24f456f8c2914ee377c4e88dd513aa132428c83d50cbe10a26efcc29010e021403c897107be328c884873f09a61b7436f86e90c56279435d8f4d1bbe1cda53bc9dd14ee156c48592bd13d9375630f865f1bc929de2d089dd0ea224f4614893f16c21e3c03280690b6e375496092c322821d4449e8b57127e2f3c5e285c700f2019c032897100d217e42fe86a5040e4b1c4ec8a7713da32fc74386b122764aea964c4bb0b8129de025804d0f16320453b8339216d4b1e3a8893d18522d5c49f85c700f225c42688b851bf2223428c8237022a460a6eac06700ca01a402689d5099214646ea83a107a20d1c27583910aba4b162a889d8a587142c960c751127a30a45ab807900ce01944b8806909b6135c26c9057117a27640878b851bf24afe11b9182a57b168403c89710ea224fc49e8bc517122d5c7438771197e44ec35986b125771bac5584d418bde4aec95e8d410a154af603c806700ca25c403484c709b6135c26c89d9117a169c5c2810f0a320d4c8c152bb80ce019403489e119ae142c26d84d709b2276445e912917094ae62fe874105194ade214917908554ad61ca869aa567018c4158174a5630514641896ca55f19ac956c2d70ecd4aae19c826d060d3e465408f90a5530adc8fa82b4a54f004c05550b3a1660baa952c1eb0d414a7615282a101ee4a72951c26d05424a8619a833700b54a7e13785e1054a0a8430b861901ee11fc94ec21f00b54a6e317892aa53316843c98519092e0fa294bc1e9060e093434e5295962630a488485190dd21cfc26991a6a2132c4c6149108a5270b6401a5291806a1092947c88912cd4a362f0861aa50f120407d805aa50713543e15281911614cc89b87970926037c11b87e90fe62a2440a87c3209e02ec93ec267111949ee2ce8751127a251c6fc8e0116ae37641d983b10f2e398c2dd8237153149b619d87849e9714ec29980e31e9549763c38783067a2f3292cc4cb1505492636483410f0d48fe71d885d22c617f2918c6550302190227bc6b109ed481e010801f0c01472e32091cb0c7d479e32986f31fd619048e5c3eb031200ba8dfc047123e1ad28dcc5f322c5468605280a701ad464626b91911901466e04e9185183634b2458c439116220528c2c5730b7946063a582b6a2ff10ac8c28426a28703dc0544d53809601246a950f3854a023473a489987421d5c4a38dd916ee24f4614894515be2e5449f8bcf09c61d3c03c806700ca25c4034850f0a0e025429280b507f243cc4ec84d10b32146473e8d7321d6119c2b183b51122225c44c87e107d225cc01950f38742141c287878d0eae02543a7852507f224f4614893f10b6138c4b890f30b2e35cc23390eb076a2244556810f009e2724052826b1e1222f2875c37b21d543ce64085510a1e141c3c690b7011211342da88bca0af019c0328069098e135c28c904b8b322762588c78b06220dda002c0051621404e002917e9f1b00148c04b91800a2e42362c0050d893a3e0028e8e988b00146224e8d800a3a3279cc00520ad3cc600290129e5f001479c4f25800a) (ReplayFast.packedGroup 6 0x98c4e692e10d624b8e2b58770a5c32e243a485c509a24b84315851902da169c15d835d13e14b8603c897107ca4b7e5568ed319714b6e2e2807912e2189431383df0b4a0f944e8866d1e9a2712663c9dd0fa627a46df85e313c21d444a28adf127e2f3c2e28087010a020402683a1241217e42fe841f0d4a05144e28cc70e6d323e4ee87d313d236fc3a8893d16ae24fc5b08bcf0bd217ac45e87470b8a021c042804d25b64b7428783a1241217e420f86a50e6e1b7437a8c8ea5bb17a42f588bd13ba1f4c4f485e313c21d4449f8b6125b62e24578876d0e92019c032804b009201a402689d525964b7c0b292dca5bf1f4c4f48751127e2d8496d8b8915e21db43a4806700ca012c024806925aa04dc96ec2a706220d2496e922d13b14b763a38ad2a5ab1f4c4f48751128a2b7c49f8bcf0b8a021c04280811a222c3c35292dc94ef27743e989e90bc627843a8894515be24fc5b08bcf0bd217ac45e87490e8e1714043808501024b5453b92db054a04dc68885fd0d4a0e8428789d5161e4b764e8866d084a329c39b52db95e21d1c033806500d2025404480a50aa6275491489d894ef2bc43a4874700ce019403489a9134e275404a8089245229da96ac7d313d2178c3a8894515be17ac3a48067009605a496a818d056d4b660b787c29db7216c5c483311db60a4296ac9e10b8a021404081c5037a19b40b68cd313a136fe4ee87d313d217144f281910d4e3442578caf11b7d4b4e0438085009a482430286090e6d347629986770f252bc6578876d009a012c96a89e125a6274496c86db0bd217ac45e87d313d2277435285970b8a1d4449f893d179e2e2461485f90ee20e848758d1ca5b3021c04085df0cbe18247918424a5ab012c02685e30bb61b6a969d2d515e24b4c04380850c061cec36e87d313d2165c3a892d7928a24f456f8c2922154b5657886a50fa627a4033804b0f461d4449f8b8925a61dcc18883191d6e2732969c7d307f22bc435287470b8a01344ee92091c922754968c5250a0d2bc657892d0995b2e5c4e64af195e232b43a3857113aa141c3e983f90a492bc66568af10fa627a43a3806700ca01a44e8865f0ca619b44ee89e1138a4b442b889d50a0e143c78c87510bd617a4168893f117a2f3c0529089028a22645a552d18fa647044f45115a22a12ea967c8bb097537a63e985249a3b119c1fc874700f2019c032897100d215c42bb89d5076a143c05288972112456c0234cad87260e843e989e90e8e17140268cad13ba4b2c1e68af10cda107c4e2850b0ea224fc5e785f90bfa1a9c0a289e5139217ac05288bc99c331542fc4cad8c0a2bc604380850e6e1e7c39e47d3810e020403487d313ba176c2ee85df15e2274433183f7084a18246564ccb8ace1dc2578c7d313ba176c2ee865d13ca27842e28087010a0f7c578873b0f6a27c436f8de9197d2bc63e989dd0bb627841ef85dd0cba32b430486a51bfa27b41fc85e10bbe22f457883050b8a019c03280690dba332c8448a8d12aa362c3124ccb8e8e147c052850e995b021c042806700d21cdc39e87b50e251f4e57883050e92171402685ef19c227843e9851b1a3a274478c83df0bd6332c65687630cd64aa2665c06900ce01943e9804d060a2bc42f78d1d1e3217ac2f488bd014a42240448ce113c2146c4e883df0e8e1a34665855711f227646a5cc291cd132b604380850e6e1b7437a86251c4a27c23e9cce10bde021c040804d13aa4b2c3e989d10cd24b3a3e9caf10fa6352c33589c515e21d741d88ce113c217140438085195a1ce435285f91202229c9424cad9a962bc43ae8ce113c20c1437a87150d2627c43c189ed195a15c45644d4b99c2278457885c50fa613241ef8d4b0dba1bd46f585a113e1352e04380850e6e1a9435e8c8b0ae227b2670c5ef15e2178c3288ce11a9533760438085009601346ca8cdca59f35fc1cc84249cab1a4c2a84e258b42387a665c9e10bd6012c13e85ef02d21a946d08ccb1389366618882909a3b1d1c28d92090a1d02be28d80ae95e31d1c1828d1d13aa141c7128087010a019c03487b515e227742ed85dd0c0a182472a4af19c4a1ed44f887b713da1d1c1828d1d13aa141c1c9850b009a17bc1e686690ed60af49678af11c2e3662967c04d0e8e0c1468e89d50a0e0e4c2f78e570799395638987369b3327b40338065009601240348089014a42241a58329151a36646dcd1e906e134767128087010201342718e5513ba4b2c3db87b5230e27b44f889d10ae2168468e8ac913c134764f689dd010e0214025804d0bc619444f286db1a3a36e439b52cb87260f42656c747195939562ee89e50bb627847128087010a019c03487b70f6a19744f689f10e261cdc36f86a50ae23952937d26f129d4b0606985569c4b1d9432e89dd258227c43b28769060a1d1c2e28087010a01343358669138a2744904850713aa0ec471289ed1c921a9439c86dd259617f40a28d06a59b36343ca52cba4de23e2712d2c113e22f6c4f087650cd2274418287831c4a1a94961c3df184d4b063b283050e8e17140268bdb0cba19a44f089dd13a2482428389d507624b044f687830d4a1c542fc87a7099223e42cb8c2919454b062e28dc91c9315c47244dc9810e021435286a71b9139261d88e48a4130e4c1e650a5959a255c5464f6d899237b2713cdfd0fa6)))) (q (q (ReplayFast.packedGroup 6 0x27441d88ce10fa627a42fb89e10bc6279405689ed1216171403c897118121d6c49f893d128e2f3c5ab8dd919de17e435286ab1a4e27c48c28d158f2e1e4c65c835323ed30263e98e188c6330242fb89e1009a148c34692cb010e020421586310845338602680690bee27842f185e508a202b44f6852312161d1c03380650b2e15448254cc7876225e2604c68d0fa614822fbc52313ba1f4c4f4868d13aa171403c897109921d4449f8945127a2f3c5b088a515be30a459385f713a22c3c65783b107be081c46684ef0c4a18ac8f580e7046a2ac22fbc0690c3e1e34291868d009a4b2c0438081084a17dc211478d87320fda2fbc7d313d20b3c29189dd0fa627a434689d50ea225243eb893f16c202b44f6890b0b8a01e44b8878d18121a943c583110bee272467091cf06de080c66388cd12f211ac0c880470ce6247c35b4cc7981202b44f6852312161a943c583110fa627a434689d50ea225243eb8ce106de080c49f8b61239e331a670c7491979331e34689d50a4627741d583b3015a27b448586a50f160ce44e687d313d21d4449f84c90b8a01e44b887e724fa1f0a2fbc0ad13da148c48586a50f160c444ee87d313d21a344ea875112921f5c49f885b09921d242e2807912e217dc4bc829107660eac8ab809d0f860aec3f3834d195b080c1b745f78a4627743e989e90d1a27543a8893f16c213242fb91109813148c4ee87d313d21d444a487d7127e2d845e787490b8a17e458682bb0a46277409b868d13aa0eac1d9807912e20d3460489c9195a27148e788c6995b021404082d3037930261a6868d13aa148c4ee807912e2473c4be478d8c3e019c097866d031906ce15d81b305691a363c6868d07421f4c4f4852313ba02b44f6890b0b8a02cc4f88d270d4a33823c6c5230d1a0e843e989e913ba17143c6819112f31d4457185fc8f1b1f4c4f4804d0a461a34904841f0742277405689ed12161d1c2e28087010a019c03280690bc627843a8893f179e17e42fe86a50f1a27c42db85a1258e276472a87368f1b02b463889ec8d1b02b44f68523121627743a38087010201a428785070f1a178c2f4868d12f20fdc2124979815a27b4291890b0e8e37a4283468d80ca019c034868d13b202b44f6852312161d1c28789dd0a0e1e342f585e9117a029484487d313d20b2404a85e313c21d4449f885b009e24f4614894515be01e44b884d10b3214648c18c7125b61bac4f8468d815a27b4291890b0e8e143c4ee85070f1a17ac2f488bd0fa627a4034806700ca029484482c90ea225243eb893f10b602243a485570d1a1a644bc878b04c60c444e69257061d29de2c08d148a47176c05689ed0bba148c043808500ce01a436687370e7a1ecc38945238fa627a42ed89e10bba279405689ed0b8a021c04286030ea2251456f865f13a20f7c3128d130dba27c43d98738815b1f4c4f48c910a4617842ef88bd015a1f4468a804d00d217746eb8e4a8a471f4c4f480ad1812148c4ea855b099227844ee804d1c024b2c3a8893f17123ae44e48b6109da025453b874900961dd43b883110bee0a9c96a81649813187c2ed8cd68a4702b468a87d313d21f443a38069009a278429189dd0bba177c2f08451117a15640448c090ea2251456f8cc7193f14942864c0980d2278429189dd0bbe0fdc0438081078e197c21245238fa627a4056855b257a1d444f8893f1712148c3b84af181a60c32291c0ad0ab637243e78cac815b1f4c4f48c55009a1d1c29180ad13aa141c578920913ba0e4c1d08c090b8a019c03280690bfa17e435389e50bc617ac45e80a5211237940a28dca95e31d1c28387d313d21d444a28adf198d02b6604809515e21f4c4f4874700ce0194034804d015a17742ef84510aa2276464f9228815b15c460480950fa627a40568c9f09d902b63e989e918122bc42b884e313ba31444aa874700ce019403484cb0ee22764353855313ca4b740564c098a461f4c4f487490e8e171428589d50ae2302415e82c905a227244e282a3054a0c4409b815f13ba1dd496e895513ca38ec647c6a70bf5302657885230e8e142c4ea85710fa627a4033806500d201342648757193a24fc04d8b61171227242758a771ca630242ee8c8f08a24b12604c52313aa394c1d08087010227741d892dd13a230242f64e538742021c04085df073227742118dbf8762274253bc5e10bd6394c4ee452394ee177c2f088bd0fa627a43a48085010236fc15e82c905a227244e2815f038a0a9433380a50a4536fe032806700d21d1c578804d14ee17742ef84510aa2276426887d313d2176c4f085e1117a012c0f789e50eda1d240248755191e24fc4a289d5222e2b7c663850f011202948448263139a0d2c1864cc78bb627842e283c713a20f7c31286dd25a5323e26585670fa627a42ed89e10e92171404380850eaa327449f8945012a026c5b08b8915be2724275922d0ee211a418882090d4a0a9c303815f0e6e271436e90810c4a0dec6734a7780ce019403489dd1b7e29dc15e8c8f2112331c4ea87d313d21d4449f8b8922b6216c5b0809b099201e44b8804f1a5a13bc2bd857920bd331e034806700ca323c844804b1b7e17ac0b48cc70fa627a44ee85e313c21d4449f8b8914ee0af48ad893d1852251456f885b0bd222f457887470b8a143c04a8089009e32044ec84d1111a) (ReplayFast.packedGroup 6 0x2cc659889d10ca6335a763c521084536ce0918e749a9f3b1c2754cd79a9e335c59889d10fba27c42f786fb015a021c040804d0c7e0fac29083d10855335e59889d10bde187c66b806700ca01a46a789e91b6627947ee82cf0312060c4e28f1921122d440a285c90fba27c404380850bf61a9437d86530e6d3c662f780ad1e1e3b8c45e4f0f89b20ee467c4db3966227442f7861f19ae01246d9801309b20ee47848f730a1d36ce3ee89f10e0a2cc44e880ad00d201345a28ac309ae136c22788bd0d4604ac7ee4d4f8fba364c4f84cf98a0e3c642874b318fba27c405686fb16621f6c4e24b3196621f744f88d9313d20b3c3ad894716ee25145ca893f17122d845e787b313da1bec9158031251202d40cf8145139233e44ea8801172e32844e689e504da4b6c561480180f225c42ba85770f96200404f4cf980f225c404c857119f21dc2598c7dd13e2364c4f486fb015a021c042873b0caa27141688b310c8e2d4404280870fba27c437d873b0caa271439c86a50312353c2fd85f9195e05141d089d5139209ac98184d709b6136478787a69a9f021404387dd13e21bec39c86a51b2627a42e4875713ca24fc6388007171227b41ae8db30ee52cc601882d124560f546a78405114a2cc26a7c3d50762353c4ea53038bde187c66b93030a0d353e0568757128a24f45ca8c29033e415c0a28d4ea6072b0c0c84d938f6a364a980c5cd022217ea921c09523c548ae3ee89f10df648ac4f4816d015a1944320522ba4561f744f882cf02da17bc30f8cd70eb624fc4a4885b0fae490c15d834d06ba0dc44e68311063227b43d98786a487019c032806904d609cc844896d139948ae167806700ca25c4034922b04d62d14139908906f227341898755127e252442d87d7248548ae034806700ca27148ac90890fba27c4167816d0eb625243eb82bb23d70d341ae8b1f139945660b68b709fbb02b43ee89f118b71bec62d4e4d8dd23f726cac6eb0f2a08cc97b4d7f8b422d5c03c89710e8609945fa8793175a1f0c11b87f29aab0c848ac4b8d971a1d42691c26b1e1133765e785f89873362c7264b35802602a2468cdbd0f291f763ee8d230dba02b404380851afe274446889c5166a275461c89e10ca2365431f873713da0f54664c6a5260130e62d0807912e247aa468cd7f13a2348c3ee86dd010e021404088d105ae27842e383df0cd6332439b81c3026e1a940b68c390bf52cd66918d7f13a216843ee83050dba1e3c2f7807912e2271491582cb00622cd44f086df1aaa0f7c4f289ed252a21e4401889f215202d420289cd012a0e8496d850e966b0c140568087010a019c03280690ca21cec66e863f0c820fc41c6818909b22cd428383670ec20ad26bfcd230fba1b743c78d7f1cae234491580ad0cae31cc8e54d7f8b421f7469186dd0f1e02b4033806500d22754981922b1afe0b548448d690ae215744f689d91aaa27843a6865709be472a981c6dd010e0214468866f13c235544f687370ae21a9487f85bc9aff27543ee8d230dba1e3c2f7922b260619a46bf801525514c0e26485a1015a019c03280690cae18fc32083d50312146461688ed104f16f42ae92ed13b105de4138176a603168426485710a323b0c3b84d2393d2348c4f08751128e37643ee86eb0dd201e42d080b32602170429283f915314c063a889471bb242f297fc20304120dda97ec46b08ca170a973c20104ad41e62d190789a4727a405987dd0dba1e3c69186530a49348e4f48087010a1cdc97386a51a454bee40280b48fbb1f744f49273a4e61d4297bc5c70c4d1f763ee8351139a09cc1a6807900ce01944b8806925ee275465f89631c7638e442e85a117320ad484482bd05ae27146b4809b0ade0a4a97cc2c1223d4bde13980ad0e9a355e13984d709b613646ab88bd20a30c3c70bc12b0575302e26b89d88fbb302c4f085c70bee27a42d0879b12c6259c71d8e39100e20c442e8c2d1b16376488586250c4e0f9c1f2816d13a227843ee8e5713a91f762d0807900ce01944b88069230a2c648448d69058215bc4b987dc9a2f09ac8aa4c0b9816271446885f713d1302e3c785ef0096063c605896312c22f145c4922b101627a468b89ed1c2e2a343b989c906220b54150905102c9385e3288e16a5eb1a9c2e48cfd0bf64bce188813705414bc62b08ca0a5df048c0b24d179816258c5e2880b1a2e27a2915c27304d608e44e64d17810e02146ca86510f6e48ac379873d0322279435285c91a2e1e526aac7b71aa94bb63a692eb89be137445e52e9838a070c0918168a5cf021c042873b0e6e1af43dc52e5815a13d41e08b450e994b866338256a5bb13442d38ca2a5b701a402684d709b613642278aff11794b5609c8ccca5a7132470052c7865a4b162bd8774a57b15e41d684eaa50b10b4352869a9b27021c04286fb1b2549f63258766a3d74a14888c3df252a227a82fc12b061d41460918b18a09713743a64e55893241425d6cc2916ae2eb2569c4df15a5394e0ac82a69c970d4c37587949c6302ec1be85389c33258c4b08e39171213ac627c7710742313a6f4c09b17fb325c5fe92289bcb02b42a9874d04da38c26e5c08f1c6209e445e4ce186321dca604c0ab054d29fe195836e8fa711342a8468d8c9e29fa318c2c522f517de62987948a47051484440ad8d1a275429189dd0c62)) (q (ReplayFast.packedGroup 6 0x26c636861907423f8c14789c500922754034806700ca422413088bd21e131b6025865d13b922f618f8800851f01a40338065192a422402589dd0cca098402489d506522a344aa885d051e0af4900428f84c2021404081c5026e0a3a400c2731399012602589dd18da27a41828049100222f44f08e0d13a20f7c639850f25ca142a639c06900ce019464a90890322415c5a2d215119d0126034806700ca200463689e9192a422402480a900262d146394c9580962774332808501023252639c0ad009209f463980a898db019c032806918da304267ad0c70a1516e61ff85b9194531b602589dd1002057c6368cf50ea224fc5c48773062233e616982a098db136402589dd07821d3c40080ad18da141c67c815f0c32199c2924cf9809627741e084d918da143c0098d0698db156c64948bd9002012c4ee8c6d19f2004c1e084d916ca22f464f8d07809202a267ccc6d1002060c02589dd0c9e02b403483f10c8532560af8c9495fb0c7c3b948bd80962774034830519f2143c1e088bd07e22bf267cc04b13ba012467c850316ca02a267cc04b13ba193c0248b5f015131b6400804b13ba019c03280691c1a0f1c4f48b65182342244f2cc57127e2e245464801938a20044f289e8833b0814100819c93cb2794056874d00ce0194034827304d6273484482c7236d27960c88c92906709cc4084801938a31b44f0883307aa012c4ee864b015a18fc36e864302da38344e8803109c6364c4f885a1197e258c4b0896712d2201c4188b891bb21f5c1658a8d016a16f40cf8cd9100120ce4e28c6d13c2012c4ee8e0d13a200c46088d9313ca27c467c8405074202b402589dd0c9618546c989f100ce019403488330dba1c5c65f876712c20b545c48a8d211120ce16580ad009627743258619026e38344e88031060a01a42ec864107e205b426c819f0a1e20d404a883299f301e44b888a1113e2e245ab8cbf17ea08dc1a687f11b6131b602589dd0cba38344e883df060a021c0428c6d13e21ed43b3873b0dba370c312890717122a346834c6d85960f7c018807912e2168494a88e91006227c2de80b5080a06448024c0b8c961daa598c5c71c912706092816492170ce43c5486f90de0cca47fc1eb0d392266194916d12e91f765b08bcf1a9d1f3e0bd82b2809b2f3c42d916480971f3c02589ed0fba0134566895700ce019403488990ee2064447f8329211123fe0568d4c91331f3c02589ed0fba41f402647dd8fba37244f8404b8fba27c42f7890b0f9e0134566894512061f5c3a889e90f061e1c1888f1906e20d343d4804b0e2a1f5616a876680971f3c3ee89f1009a2b344a2875113d2240c3eb85ef12161e1c78c831106e20d34431806700ca012c024806921120d0c44c81450faa271244cc0ad05120a44130809b0e9a355c4ea47d5a55e1f3e0268acd128a1f744f887510f6a27a20c8c06700ca01a42b8856118162752026cb3113c2171c3ee89f1015a019c02588ff18da27b402681910f6a27a43a88d11127e252435286a71712216c3eb89e50dea1f5434e869b138227243e785b503d91f3e47f87dd13e231b44f6804d166227842e381910f6a27a468886a713ca1f544bc82cf0f9e22624e0c2cf13da019c032804b009201a413e834b0652325c58a828923d615844e682610f5e27642a68308832327b43ee89f11b9217ea026c7dd13e22cc447f8c6d13da06443ea86f5015a01e4033806512e201a4026874d04d642240a28147027e0b041948cf91382156c2ba8577155e2124673887d10f62e247b983791b96154c2cb8c2d178e27a487d8e5713a1270619486f5138133e6194806700ca01a44ec856113832a344ac895b1bb21f5c1b8834d23a616f23eac06700ca01a426b89c113b2166461b85610fa901363ee89f103221bd447f80ad00ce012c034804d0d4a1a7434d8cf9139235f422780151e1209b40f64d7d815a135c2268e2899f31f744f88c6d13da37243da89e90ea225243eb893f17120b3c35886b300f225c40a283291da631c2673c37106ee08a412b4c7186e20ddc55782291267212412b419198da27b44f2819112661a9c2ad83051af924ce63689ed13ca1a9c47f8b3113c2171c2f78087010201a463889d11e1e24cc2fc4c7198da27b44f286a70bde23fc59889e10b8e019c03280690bf20e8467c84d713b20f7c2b09057119e2e246504c6d91fe2cc44f085c70fba27c42f7806700ca01a44858c710f661e0c3528c6d13a217e41d08cf9098e135c4ec85b30b321e9c36e8dec98db17bc48587dd13e231c478787b30f061a944f085c7010e02040348b0d0bf20644499c3a107ee108a47fc5ef11fe242c4ea87dd13e223fc59889e10b8e24cc4f482cf0eae251c5bb894515be31c44f28cef010e02046df89d118da2c342fc819107420eac21584230cda0f544e2862b126a04ec0c98ce7016931b63ee8c6d13e136fe4ea87dd13e223fc59889e10b8e32bc636c6a51a4d24ce3ee89f118e224cc71386a51b7e396a47fc9d5166227842e387dd13e227b447f87b51b9231b46dfc6691b7e17e2636c7dd13e217bc04380850e761bd463648ff93aa15c403c897113d21d4449f894716c22e246ec8f890d661ac49638aaf117623fc91b4f898ea224fc5c48d329ee701e44b892de9b6700446d94f198f620af43b382cb0cd6271266bcf890769) (q (ReplayFast.packedGroup 6 0x190293fc7c9107d48de3268640a463032c186522b8dbe2852900c1070206154a8f5c2bd056d479e1b283632111474e05d8538a37b1c043d3517996aa4bda8b2c2590e7145862e48a82a2a303e4049513f8ae2168456484c912c625844b38e39185a2e246ec88cd1a5a14643b88775130a0ecc07283e70d66445287fc73b0e6a12cc35290ff0b7506e602481b90069447e24e909aa203083408550c7838e1a0a83ecdf51876338282bc9551c722332820c94f200b2d5c7f1c6df197d3f760c586409fb322344b0879c9b6f36dc6504fa184360c1a7c4ccb91072074a613c3df0dbe309a7b9cce11ed730ec7a24f6596ae22143cb87930a6608dc2498c869ec3172478a4f33889a0fc2798c3b125853cb623984509e33132478bd1950ee13c3e511814513e93b5e2ac855101e2035275cc0550b2939267248a429caf171c2fc4e49a5f2284a714c4cd027e2a9a713c3470ab21544078847d0b2938766b38cb29c1b05fc1594e0981ee0d2a6fec2d7061e04ac0c64dfb86c61c343d44de580920034007800b125d377e213842908ee0f426e5c14516d1372612580678092019a6dfc02d057536c639f8f6a9a83063c6a04d7f859a35c26abc6731e2d1b1e35586c68b230124076805a8b1b163402b85909a831e3c11c48c7803e231a4bec01f12f934c613e82389a271aec76b4cf7858e46f2674c9931fb132c615f927e992b0b049004c73857e3d9262fc6cf227d311e1c18f6097c712bc7964b678b9e344a482c4d912092c762f191e695271bfc918499d80fe267253bc5e71e6527c62f592a493db1c144ca49e986fa45824eec273152527562ef8fa093a3090c82049c98c1235024e2c131188d26e609289b892e3178c8a8480d884e127c21547d180920034005800f11cd02ce62f8084810f0d9415d40858092002c007800d13650206501818314c901a60248be280cf003479840658ae2371a025c1630c3501263e8806900ce019404090890582012c4ee804913da02146fe89e8810b1d5449e8b57009227b4043808512e21cf439b87b319ed02b640688ca8093012c4ee80ad00921a94059861713aa04dc034806700ca020484483290582026c1488b67223d02ce05989d1009627740568c04904f216c56047c18ba20f943124305878e143a040c30513d21f0465887c1057a02cc4e8804b13ba0214040815f0cce07123e0c7c10096277405989d1078e02b44b8865f0c291f063e089ed13aa0c144f48757127e2d843e889c48f83012c4ee80b313a2197c3e047d180962774059865f13a11f0618289e901662744043808100d214843e0842b085227c458e9178860b09ac02589dd016627441828e0d0cc60b544ea88270fa223b471c89c51bfa27b24e2c04b13ba02b402485710d4a4402413c01102b239d23e8c0ad00ce01940348d57104d02ce02589dd015a021c04289710fa227a432e8db10c2e1cdc3da81370dba27c405989c9192a0b5413589c5059600c40c889e192c632fa0c8c8311886067a059c2c10fa227a44b88db10f6a27c404280870096277432e87370dba32fc05989ed06521f444f48971015a012c4ee865d0c2e04dc4b1896110ba2e241448c9704c206443a647d181661d3c4b88087010a1f444f887b90e721b7493947d18ea2251456f804b13ba02144b880871a621cdc33089c50c92278445287d1074227361ef90c28a3b22b454440b392e21f441d0804b13ba37f44f480b313e2349c2ad8a7725a62752059c04b13ba37f44f4897107f21d4449e8b57016614743c58339203e273228ec9e914ee36fa059c04b13ba37f44f4806700ca01a484482c318e6012c4ee8971015a185c09b804b13ba37f44f482c30ea224f4614893f10b625c43e883f90b4202cc87d8d7f0a3a13fc67482889b8709e43a64dbf8a3a02ca6d8c04b13ba021c0428dfa9b272d844664d8795be2f9a639c64918e627826bec6ad1561357601882cb03451f463e8804b13ba02b44b886149ab3251440547d1809627743e8865d13d1355e033806500d2165c2cc89d925d637926a9c62d0ba23d323e8c04b13ba19243e84d4f8ae2132475c4d4984e60d7415947d192e2012c4ee866113c202b4033806500d232c463989f11a9242243ab893f1712216c30d81371b0e24e46a789ed0f66349c69087d11aa61eaa6a7c0ad162a2734549874d062206443ba4d4993c2012c4ee866112e232c4056806700ca01a430d81591a9e27642cc8d49166d353e05692eb1a99352661480ad1946131c6a64c73809627742d0875b128a24f456f8dde98db004405449718096277435286cd12e126d61358e7500224aa24b8c04913d90a3e00980d480f3386465f404998e631b44aa8bc51ab231b44ad87d712b237644aa8e39136a0a3c02489d50ae2012c4ee80ad00ce0194034807902b21d349758c4d13b101e664a89c513aa02b403c89711a920c443a684c7127613b427585c30b7a094c12a809908c22abc4ce4d4993aa0a9c683c0951a5931ce4da828f009227542b8804b13ba02b4033806500d20af46398eb30ef2276418882a102b24bb2639c955178a382464a8e1c936b26d471c895518db01246a449b580d2019c032908900924be44ea48018ae20092147c28f13d2357402489d504c20b2404d8801117b0c7c4da428f84d60a3c02489d50ae2012c4ee80ad00ce019403490891b0e) (ReplayFast.packedGroup 6 0xc0c17b86dd288a04dca1e879512c638ec5e285fd0ea22972a22d42104f200441a68c09026a05b4a15944315be189ca16d42d14cd510e4b28794a85750ac53a54418b5a1c04a0754358aae154417b85ad095e50d2a1fc97914bd50f6539943b92f22982a1cca73140e2984a1bc14512f150d603a94338f1650c6085942f8f721ce2a16ca651486353c509542b94e6281c5308f1f19ee286aa14c2d90541509e2d08a74a84b2ceca11c62d07be28daa10ce5d14b6173c52c541fa4be292aa0ec5711c01506e2f3874ca83305ec09a54178b9225e2a0ac5e71b854d6ea09843d26b5504e2aa82f70f15504630885e104f200541e5847108ee1554258830307e618e409a540f8aa2135c1e883cf08ee103c258540d867a016aa05c41b281311dc1e55407a26a005aa02c05b088a3c32a01c26d0d3a1afc76f9231a54248c2a00c145057e067a9ffd2f727fb2d543a953fb82da06240bd8a69140e45e68bc880aa7f3286c0bd8a07058e0ca403247d389ba1f4a9fbc17127eb1b8c31353b1801a4ec29f9c3b1179e2d846778e29961e13c471484eaa7e30cfc36a8784a45f09b491753ef89ae46447288556a7db143c04a908aa7d7160426b8f390f061b0c5c880ef01ee46442ab8e510a1d4fa639c873304760834330810aa7cf1d2415253e582a62c0a43ac87506ad4f8e2ed864f0c814f8605c8aa4a7bf03bc06c53dd8f664dda9edc27704ea1e029ecc5db0c9a41aa9ebc10504e60c3c770821103dd4f561b1932aa7a709d403553d181a21f429e7ccb9279b203c05d53cb84860aea112c70304494f264268ce6a78f0ca467353c582fe0aea9e1c36306ca003a9e0c50d1e0602a29dfc17f05714ef632d83eb151d4eee32d933f8e1e4cfa9dcc44d0d354ece1948370a75f4ebc9d953b79b92190a346c5db0d194ed611f8738a767041c257824d2763002c0078926a75f12bc083824d0019086639d87330432042a9d6c8230fcd4eae226930ca18f431c1834e9184d60b4c74853a984d60b4c6b853a78ac235ca9d2c319212621ec5c48b4ea74700d42144e0d84d60b4c70653a18792141a9cfca33147633f451b539d80aa05925c1c2d100622e0a9cdc18b01654e6607d850e96cb29a45038a1b16ca29829cbc6f904b61cda5f5cbeb0b7d4e56138826f124d4e4634f869b026607b28fbc6e723ed44668e891189f731b7c7dc4d7183060ada1b4c5a10ae24e443ba8d710b420da49c9cddb17e94e462b8938f8b4235929c6c7310e4e08829c4d3890aa54e2e26b8c8127131544065844500b54e1e194887d06e14e16167920ca7071d1c351894313a14e0626e84df11cd4dfe5eb8288a6fb0b5c01a4edd86763b729bdc66f0a360b5c3b55379a30205ec016537798fe4d9c9b953758a3619a472d53738f0a1e0c2c48f8ca6e30d8c961536f82a618629b6c6df1c3e2cea9b5c15105414da63c3878326cf1b4c7c64faf8c823ebc32141e783ce00329b2c74b02aa0cfc15353638b9e2a0a9b0c7110f514d7e2e78f709e6f4d7c19f83411e6d4d7e3a582a726be13ec5c8878aa6bf1d2c05382a6a6bb1d1c30d83c909f24d6e3c59359867a0cec02d53578f0e1e0c19e8b90a6ab10bc5584f378e8e016c5c88f36a6a70cec73f53518f6649728d0d1a1054d2bde2e48cfd0d4e2bda9a7c3df1b01321e3ca8bbf190d32b61048cac83ff08140ff534d81ae016c081833b03be0c1a9a5cb591be94d261819302a68f1bdc37c800aa50f4a1c2f485eb11b54a1e34d86a1048e1bdc843404980924a1a949c04925254a76024929ca5470124951525d8092497294fc049253d00160248004a02701248094f8d80923e325c8c04917211b1602486c49d1f01247474c4580923112746c0491d193ce60248f389cb3012472c4f2f80923cba792c0491e493a560248e949e1b0124786400d80920032005c0490015003e024800e9cff012473f4c138092304a71fc0491c7d3b7e0248ede9c8701247214c7f809231fa5e6c04917992ade0248ab6960301245804b0580922c1201ac049006900de024803695eb012457a405b8092016a559c04915651b2602486c8956b012455a49a5861a0c1c08189a4a68b13245415343828e2c341048288a683194c37e933f87da191299ec04900ce002c007800d005e191299dc6fb18b618fc1f68068a6731af434f53378092160c2bf805a9ee3098c7b84c8f8b92323a99ac5e70bca24b2999c5df0bc224b2998c0491f1a1e14997c21d054d4216024800f2109397e02485ad0b5e397a996cccd155e0994639532b8f52372415d53298e8e11fc240850ea64f01240af916f0c3211fc94e532596722e12950c04925414c8e07d8348a643087c10e82a8a63f42a48f48ce0a63b16ec49b9114a63715c465052918092195c948531980921b2434e53178092137402d8ab708821542843c049001e421a98ac35f060e091c3d74ee1820e3b82989c3dd096e101a988c79b1b1a4bda987c57f0aad4c36350869b048e07b2985c36526130124006800b001e2362982c69b260a1a7a983c0490dea3c3434f87a9260b17ac981c24503d94bb602485850b0e3e347475249809249243c152eb81f20a8a835c049078e41ac30a86191e06120410e805aa1831d243a390c0a5cb12941ca844ea5bf005422481eea5b709ec13c88f2a5871c443d7527b8aba132c93d52a58c92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d9a87acc890c0a2b9c1a690f50782135c9f780b7297a1e8c2d693eb0e9a0984047892f11b20c646a682ed23ce5346433887b1df943d6644865d21ea322430294c90b5a39443d1878315ce0e84a66874d0aae023ca6791e706c64f0c9848de51cbe005c16190d2a99f18146a654cd898e137426f94cb925e005ca0e892ca99301cc728946aa98f098c18982eca98b292c5168a6f14d2286c53982630586173c9a254c3847228b2a60c263297f0c4c89a4b43968625fa87acc890c2218145738365297a1d2c26e84df005a52ec15b85552922035402b80ef079643d4153866705b552f63a685530aa2023ca5d54778b2e52f2644cc8909ae51dc57393ef01a652ec2a8830106ba135c3a68393137552f61d09442a97739441c7806ea97352241b354b79e1e2822915d22b142552d652e8a6b14e228e4613ca650d4e309aa59c6df0f3a44868908962a9631a9c4a85443a8221e5c4b18e3b178a510aa57d4912957149428554779912520ca3b8367291252aaa56ca2314c227f4887d10f1e8952ae64484d700ea39442a854a9871a0fc2a53c95719c1528653686df14cd51fea4b87390eba1ee2a3bcc8909ae4fbc081949128ee16b41b1800f001651fc06a5497883a11dc12f547799124fbc081949109ae1544238838f28ed51e6398866d02ce0d141104c8999120d1ca4b94130f061e8c57394a109ba51e2a52c1670441528e5308a6f0b9250e2a50c3472942137c4dd54a18aae034c4dd549795ce3224a4b83470cd20f3c26e83930aae527e180874ca93b042c39c549786ba0d341d09497068e0e84569855109ba0f3c497892d1236237c32994938ea2523e5718d56a8db04fc552543da8da3c6c3cb8963178a1d4ca1e4c89868e51ac573948f19120d9c1a3946b293626dca49855499130d1ca35840f06ce0d1ca4d83a1136e3222a4dc5ad0aa2526626e84df00dd32265d785570aaa003c00580691bca1d1c26387a5002e246c46f86470ae232246ab49b7801e002c4db83d0a92f165ca08879712c625845e28b890ea2291c52e8a6b263629c2a4acb6d0f15524e3d18782a91f2b9ca475491811251a2a47d48d06c601c403a83470b6e1542a46c4dd09be01b2a45c071291301d42db4f1b9e3629d2a43ca2b143225b45025471883a11dc1e9546180ae01641a4440f881e0e341e74ae7a8e22b9ca30948328e952161948a10a9030554110547195ce5184a41800d048a01a4a4085e10c2251c2a41c10702063202a40d4810bd651caa40c07128c2135c00a801127de0354a34947f80ae51dea2983cca8c32b9c00a946128ee1784308947f001a034408385551ca21114a28547f84f20924a3ec1e5026951ee1af8361001951dea308ae7068e51dc0839474a8f31e2c17b8556a81f29d4a07946ea8ef1554068947586b20032a37c80b140d518657394610cbe51baa39c24d048a1a72a38c275026951be573801507a20d1ca358057002203542aa944d0b6d303e6078a72a8db23e45668b57128a1e5c3a98a72a8c300541e783cb0bc2184402b847128c251ae08381030aa95186008800d00d2035412285570e9604d2a26c36506c60032573cae7289a518420f807309ae00448c8850b28d303b406a5461a89a518426b94678bc209d43a65465847228aaa31cb57204951860398ae7289a005400883cd00ae03548c8545f94d2334c51e545d94ea29b49b68a66a8a7107c285486584c62192a26c015289a514c21e9450805300a43a8545b8b9e189aa2cca450b9e290aa29cae700ea01cca298366a8af132450f54558ea229aaa29d44d15ce01cc00a8011175e035402b94518cbe0f2aa26cae700ea01cc00a801107a20d1c02b80d5175e0d9aa19c57114812ebe2d6855495cf09e45d784d715ce2ebc00a94330cd20f3402c847108ee135c2a884af04f2370c097944ca89f38ec6c5944b28915136335807502161ce43af82b6a8975084a22544994b62964519944787be2d9aa22c5fd1aae28540a28a00a8672ebc8c882f70f1650cc25389f107420d74a088597069a1e5c4b18e3b178a1e2c1d089f128871d44a1eca6b14ba3d845385433975e464417b835d0196135c00a8551087a112c254849d079a194c336805b07421e2c1a687b90e72094410a9411181e50cca1acc0f1e920e1449f893d178a2f3c5ab943514da409453354358f2a4d6c6ab9387142950ce95182bd28661d6a607ca6b14ba29945389025181e355aa19c9490fae0dd2a08ca7314ea1d44a07cae31e3541ee83d8a6aa6b7296c36f8a58975f00545d786690cba0f3a5d7c279002a0d34a0785e10cbe1844330864907960164238847713e250cc9ad8597095e5044485878b06220bd409a816d286a2ebca12838526da29aaa1aca731e924832a08c07528614fe65398a75283a292a9add40f2866005432f83cb08e227c402b86490c22178413c8011069a4d6c2aa941106060bdc36e813518124fe2a12c75114c94fe60b693f928862b7ca12942ca7f329cc53a93f9149550ce32f85ad0e025042a07c075002a0e841e88347079e016423b89f10ca619b4a1a87472882503c257943302d6242ca185433895e01d4a198597284209e41a682f5026a05b4a18890b28722ebc3a88a6b26da2992a1cd4391435503e00a834728820e841e8805700b211dc1e786530cda50d43a389f128420d349ad8555281e) (ReplayFast.packedGroup 6 0x19742c083c70a0a0d341d094bd225e0d3413582a72a570c449c254fd860254947c884d70c0a0d8ca7e55299c5a1562a92cf910602548632f8b0aaa3708e4a8bca1f28ae3802a81ca1f29ff292c7c28a0c96ff2dfc46654fdaa0654143a64f91860253f47c881070a7e43d4a7f8a81095e003aa7fd4fd06023e4429f90f5020e53fc99b85810a0a150429e847d079a041c77a86690cda545c2db89bb2a0a024aa8bc5ad2a2d53fe23e84c5259600545f1800e9f2353f418094ff1f22135c28293370772546ca9195252a41549e8fa82b6aa43405ca908366aa4b09341b34ef583c200342f58ef4aa47432c801c103200601aa435c86b05d55486a3990f500da1d242a38092aa3f0c4c9c2551d812601aaa8dc30129fa53fc20e847d224a1bd454083d10b023bbc37a8af30cda545aa8ccb971445545e1a6836506c637940059309210a421c18c82cd241953fe23e951707a553f6a7f94b929f94ed612693b4aa27258c6c59448991308e45138a2314561a9c64454fdaa2653f426b94ff2a020d9aa8bc4d71f5a545c1e64f159e2a1ce410a821704ba0a9c68d4f158dba1e544b18e3b178a1d4452e8a6b14e231f478a4d1b8472289c5118a2b145252dc3538d1aaa270c04a7e84d700ea3944a899517802617daa89c30129fa01d4a4b847d29fe16041e68669047e0934a1754ff860253f42c0847d074253fc08385ad292e544c1b1800f2a2b19a41e655138b5a1e943d18107276a54466f28e5f2a1f003c006800b1236237c353950d98aa3c42a85c5c50c8e5082a7fd4fd09ae0c04a7f80132a130e3c2fb54ffa9fa135c18093370b0211f41d083cd06c6540c33494feaa0f368c06a550584ea09dc03754ff869a53fc32987010bda1e9c09981290e620884188938514ba28a45358a710d4e529c5668d56aa075404728800b0bef17dc2ac550180e6040c7288558a9ff0d343a6827504ee2364497892d06324e12a7ec301068e131400984dd0bee156457394b9820e52e2a7dc5fd29eb29049698a5ca9e324045668b6f128a53263a89483919a291a7c8c347098a004c2fb84dd0ab13226a10877112aa253c71d8b571e3617e49ad879495cf16b49e145f781e2040c06a430195ce32247c885f70c0a51cca6483c1290653c418094f3a9d201bc2db54f189ae0c043d2869d05fe1d32180c4d719020c0440854c9991217dc30294731f222b9c1a694fb2992041ca7494f10cc60eeca7654f1a992041c7c88c890bee1814a3994fb15ce0d34a6994f7095e003c32e94f4a99332242fb8f912992197ca694d59a5420a9a2fbd4fb29e6520c7c885f71ab253a46448ae7069a53f41dc8669124e01bc2cb94f0a9fb520ca74859709ae0d347d694f70aae1b7425793af0606003c35088f70b8a178c3e8879d29f3258ca4fcd8b17cd35661ac8f908bef53cca4184d71f223224573834d07421f4c569938b1902154403688df00de078c17b8fad083a53ec2fb869d0b8a19a4336908511b6527ca7c8acd1ab117de493806d00de0d3436e86690bee4212a7dc35d1f2153e62fe8137271953ce7c88c8915ce0d341a3946b25825324a7994f70f4a12bc0078597079e19a4a7554f78d361a7c3a383030aad53ce1268a8100d953262a885550e8e0c0c3504f919f225324a418c890c0a51cca798366a9eb002ca7654f3a992520c6448f910c0a51cc57394f317c61e8c3d2869d292e07b41068738a9e751cc6408ef701aa0154981869d0dea0d9aa64cc891f221814a398ae7074253cc0838be3001e504c33194f51bca53243c154f5820e537e0059085001e537c00b54f399123e443028ae70fa6197ca094ef789be3bdc00554e5820601ac26f8552a827534ca0983caa9931e8c1b34f91a9ca2b9c64494c929063e441b354f194f242127c8cae719125324a4194e509ae2a44007800b069a53bc3d287a3292e3e44a4f86691259527e007800b0ea225243eb87390cda094485188da9f233e44a4f83cca9df135c2a885531f5a5244a2954e595ce3224a64948309ae01d412690f51f22107c285949119020d8c2db54c9868e51ac87a89b7293215445f184af2596527e02c9304936f0d1c4db800f0aae0f443a3941380b24c3287ac24d1e824c12644cae7191243d4a4f87830f160bdc19d833d27de016c23883c5077e504c2cb87a329c9527e64490f50c0a532426b949f27dd53b6493859714f224b2a64cc890cba2b9c64494c921e953ae4968a79124d539e56994bb0aa15326308835d2992197ca7354e98016129c96054e78c0a09cc2cb904b29cb534c960864929c1538e139904aa583137c96054e1924e005c48d88f729b6239aa64d4c9069a0e8456994bb0aa21554263874b09ba5234a4c82f7125e00b449680170ea20adc0148bc5057a02549c382a72111537e264941ca9bb09c46d34b2f94e628f45038a1b14d20f7c62b8031165d44bea5e8751127e251449e8bc51712219c4528adf16ae53743ca922b139a40948978a66939b28dc50089cd14c544be8128a2504c60c7c8978afca9bb28b45378a75147a286c5348263063e1dcc2e783df0c4a19e417554db89923ee2a69c471071e0f2a87ad4c921ea0d9c03a85b729a553665148a1704c60bb2a6bc0a501460d14110805aa9ab028404954d3a99243d41b380751ca22b9ca468550a97b29cc5358a3914ca40941ef93eb9b1a)) (q (ReplayFast.packedGroup 6 0xc647fe55758dea50f492385af0a7e3d0478a556f8aa653bc2c880892ad7405c03551d7a9220a9a4dbd1d70cda50f44db5479810603f2a1ec26b04ea09dc479892f11b6237c46c83191ffa24b24dbc3010a46491c2d786f50f52475c20f866d15221d342f5943d136e0f0c285805b2922155cab5869928f155ae0528dbe936f0d1c4db93cb0d3d50f602b83d10a16029c16d82b4a3af3eb41e7855723ae52ba95fca67194628ea68dcaad2205148e18083a10a46346c263874b09ae137c26283d1079e51c41a3805708ae194c3369421287a1e2c18892bf0aaa165cab5956f02da55ce3a582baaad727bc5308a7314d2281c525946f2876380449e8573185255ac46352bf81aa01ac08782bb056a05b415e92bf2adf55bc5358a650b424db2ab7c751128a24f456f8b572ace2cecab6c9ff18ba2892ab3d55b17e94afe4f789a314c229cc53493ff1cee4afc9c2543d80b2015cab3940f0b2e50f415a55678aaa0354ab1c07300e21c4ca184d1b9a365554ab19567083e194c291866d06025554ab983470aae0f4402b8f1d002204142cb956d0b6e01d40c682b9057a1e2c188956f14523d142368d28aae74fbc87c9571820a5242ab7c5972aaa0e841e8834708ae155c08285b7090a1d4449e894716ae37643cb87932ab6558436f941713be264c52189ff144a050c8c28f98aadb29cc5308a0714d228b44f794210b2e0e8411c878b28de3e3449e894708ae0f0c6148dd9149650ec8c288c709a655ae1f28518aacf346caaa956306023eb41e6855700ae1e2c78e8e7b0112023cab2d5650ce20b4ca7e81ab057155963a686330575503ea078a72aa972d5c6544f1580ce0aea68dcf150a460c04ab2841d0ca619b42cb83a12ad655b468d943da87a303a68dc3a12a96346c4d489bb0572048c1528505014e3c749f7543d857a50f43a9893f127a2f3c5ab879326b6559caad556d87425042ab5c4c507a20d1c2ab8059020a55a62db8075095e50c2ab2c59707423eb41e683cf2822015c22b930f1e3a023cab28671057618cc7718d1aaacf1b7c6ab8a66aacb1954a5a94210ea224fc4a2893d178a2f3c4528b5720de1e5c3c9935b12f217e400f82072942355c5138a6322763a1c7cc4f1b94c229bc53a8f1b150a3282ab1c5512a860d1a958ca2914ba29ac5018a71142e172435392b0aac30d445114f15aabe194c713841d0a461ee41d094112a96303caa1855b1e29557e7d683cd08fa154278ac505266e1d4478a893f17122cbcaaec3511455303e5148351181d556e1a88a268a470c041d0852309ae491c2628d272aa65234aacc74b030a0aeaaabc145143155562c084c4aaa716b42d79510aaa3002c06a554d80220592aa1c55129de01cc72855419c762f146ab94548a470c04aa092470b5e16b4aa795430cda0e84aa682251cbe0034033800b210e246c46f82bb282e09ac291554f8bda04cc006812f0e061ea4398824eaa9b0e843a6954baa0a09d413b892d00da01aca87892eaa932974520943325a501960328a44aa8f1a9c6ab9545959a2514a5387511451550e18095411f5a0f341e7805708fa4c3c8eb9506aa83194c37d8fad079a0f3c3d487af00ae016498787310b5e16b406a8e2d0022002c0f9824f0c661d32a9fc145282d2cbea8c8775194239ca573ca2b163e2862180cae7286a2cbc180847d2a2954f626b8dd0aa7709b4a9d55158cba5452a9cc245047e0882833c35904e6419aa90c55901e21652a80c35f0b5a003aa71c1e30d412cbe5738b2f286b0e4ca7153b58962003a597c30108fa2cbc7c8c6610cda0f3277ac1072a0130fe302874c965f0c04a90858108fa2b9c28294350c22356432483c70c0a3e4499b855b07421ee49da834d06b62cbca9c81e31dea1a749a38c3f125954e682994bca76b01d4a4b93b4a86b0c0423e83cd0ca610747c89521266e16042828ae707421ee49da9539286954ee13c8166aa3b1d242f5951ca86b0d341ad827305b650d477a9526a86b50d4a085539a66e09b49508d59026e083c0aa830d01a6237c49688e70b8e25e2777c5ad0e163bbaa9bc6f50d3935661368d58aa430c04a9084c4aa6b026c2785523860615628f5cab706763ce27c8c35d15cf0c047c8860515ce51cc8f580150bee2f8c083800ea3d73e4418091eb09ae54828f5d1eb15ce3e4430283012a421414a39952306cd47ae5738f910c0a0c04a67865d23d521ae18c886b1795533e29f87a50d3552e65148bcb142d47ae1808ae70bee3e4430291eb09ae52e4a39834d06ca1d34a82827723ce4214a8f9308a9730c0457385f723d63e4426b94ce8bef13742fb51eb95ce3e4430294730602156c1d08b0b0cce52e43a584df0a861a6c3858365289a372484291eb2a4b2dfc00b54b9a8e6156c1d083650e9a541413a8277210e421400b82cd16fd44be3a685b504e201aa2fbc013089a17da573d4b92a4a2b9c8975525aa4a52e6a5c912eaa4b0c04a9284ff1f2244bc29e86050ab61e8c2d694972a6a1da4155874caa6b1e8c0838597276a002c6b99084aa13132452454df80da537a897c301225e004c26e9508aa5f2914a978a4aaa67291c5148a6b14ca285c26488cd0b9e098c89348c9948e28a45018a1701360b1413188c8aa634b4c524552fa04a290aa96c0f901f60a9aa7ec2d319e144bea7e83012a4a3e4430886610c92) (q (ReplayFast.packedGroup 6 0x3f943c5865f2b720f247c686611e92530c11c87532bcb289c50e8a251b0f251436f85cf1b0d56e632f83a12b721d4449e8b571852579480f9456abcb407c50e8a252bc7168465155b994d228f42dcca4b0ea224f46148945114a504c96983df0b713fa67f485231fca197c30283012b72135c9edd3db0e993fa6291808f1fca19847f440b1a116251445280b108093fa63c1878b0cbe0c44308860507421c74785869d08e2534c0e382111f1a135c79780ef0aa6165caf18a2914e6285c1a882631fd23d12af1c385128a24f44528adf185241bc11c8a1d13ea2894516897f0b2e328c88590fb07be1cfc37491a6aadb289c536910514013f9604785230c92198432f8fe5074255b4af0d5cb14e555b6af08751127a2d5cab38cbf0dbe55b2af0ca2d14ea29a45038a3d2b920f7c3a88319059a25144a488a50fae10140ca8376abbf0d4450e55ddabb250943a88a6b2bb728e4a6d8a46abb324fc49e8b6116ae1e4caeb86df14ce497c52155d794da497c522406580ca29b2aeac7972ba35744aad5363945a29cc5378a69140e504c50d8263058e4d8aae9c0670571574636f95c4ab9f0c4404a82a6ab57137cad555cd84ee0aeaae5ca2906a252f2ae4ca7314de29a43a885cf128a2b7ca2f55c7945615c450f53f9a8264fe2ae2c3511449570e2d08a72a82713245254fe58a461814a0984d724aa023c3308fe5292e570c3dc95b4ab871b7437c934726124ec48439085128237d27f2c5230c0a504c26b9255011e18449e994970cc2192432f87b91fca56d69f4869c9fcb135c85f86dd0d2e3f9464085972b6a32fc4b18c2d1b162f143a88a3922162992adaca73140e1d4416695b512793f96067806b026a05b47f28cbf12c625a45e287d70ea228a4501910514e13f965398a69147a1d441ef8fe4a827148c32f86050602534ca0986a12b8304ac09882baa4ab112c92a55bf83ce04d2929c44b24a556f61618a08ab770b0c50d55b99aa2504aadbd3091e8a4ec267cc26b19f156d66cb8a69147a0f7c88455b3a286142aad8c0c90125023e693808eab5f154c2ab85ad1ca156b613b806cab571d2c15d80672ab200b2047cbc7011d56a617882ed045e0752ad3d25f143e0c7c1918987143e290c4fc8bcb15fa0f94168846b20d152be92f8a0c978f16bc180924692bf002c064958500b5023ea5785230c0a1bd404784d7152244bc1e386610602491c2cb895e968f4cb4544495f8e9a353413b8b4712be23cc49788d9116e24b446d8c5705860c645e3893f127a23b4743885b18523f2487d9068a95f148c04783c709ae52bc9f755a599462892047c3012b4a023aa0ed085001a3794a0e8016ab4b137c1d092470b5a537caac800cab47290c6518a2eab43291c2b89532ab37516c53650d380aa032403681ec811f148c302808f1522566c33390d30e99567e04d8028a1a7353413a827711e624bc00b88d9125a236c16390d2ab3b03dc049559ba9a6504cac9800c811f0c041d0959b2ade16b47288557011e09d4a6fc5ad29be24baacdcc3f0a454eb69d68148ab3300a40738e00ab2f021453b89b2ab2b04acab955938d36091c35055918a82024aac7c70d1e8156360bf824e99a329246688a18ab17056ca7e5587829e04d2414c82902e9561638681dd0d394f4e13b93d29e2b4f1478a556f8f5e51fc2a8554384de506aa8ed54327de55c4285547f8952394287cc211054d26deaa193ef0a1616bca4845238a4626dcaaa8d27248a43e47c8866d00ae0164238955f0aae42fc78e934728fd49163a384d711860d1c78550f98a4655ec329841f060226dcaaa8d2711861e2c38e951d078643e47c6957d2ade03dc1a1844b202e084498c87490b6e01c4922551daaaa0f441a380590aa242fca3fd489272126de29183a1136e1d1c3a584d709be0f441e7834700b2194c336869b0d424c3437a81252b0a015ca308c089fd33fa417553fb863e0bc2897c5eb03ce1a724dbc9b70a460e849fd847d098a141499b83cd1f221074329947f2a3a1b74ac38693225e5612ac3d57500d6033c2ac85972b1655fe1388092aaeb17ac0f086a0aa3b51fc3dc943d0e720834a8e869ca8ff1ee4a3f86f9268e1bdc0068927125e236c46c892d06320b34ab5c351241951fe80b8739041a085412c82170d3a1a7c3a4844b054e56029fdc9b70a464fec7c8866d00ae016423883cf2abe155cabe90bf1e3a00449a3869f03da142c03a825b28fd53be85f844500e250f4049956b286150f606280cf2ad6016a9fdc9b70a4655ec329841f060255d41e1850b287a55f4a77957f0dba1a5c34995870b2e562c05293fb1375562e11c8a29145a56267a48d96a7f7029c9fd805aab0f50f41e185530b22022403593fb047228a45168f4924e94fee0aa813502da4fec5148a5d14ca29cc97b8d8d1be94fee0b68751128a24f456f8b5727f6288c97b8a24a7f737d49fd8a60aaff0e84ab785972afe561611c8a29144652dc5128f490ea6560e5718b4aa9df148cabd841f136e0c04aba850b2afa112c2db94eeab0355e46f2557f814e029402d9017124e236c46c8f21125955f62a895710aad55ee7d686710de63582abac3d1068e015c02c85510aae041478e8e2d268e1a7c4e882ba936f148c4db847d224a0f3420e8eef0602131499b8f912ae955e6005908726124214844957791be) (ReplayFast.packedGroup 6 0xf3402c816b04f2491437e947ca997505c78886a7292551f62558d3b8bce34eaa0ec3a128814d7e13c92458bce51f40c3800c9d5f023c2078b638c0a3742207c40f09ae4d7c32e840e939b27345b195d6881f137c26b874b011e06c418083a11d5e0f441e79471068e103c02c941d0f064914336871d02d65104a6580d120a153360a282bf0dbe48fc74c54cb8e96532ca6684b0a9971d2c3a39604a88324b447988df11b654fc48d41ab8356093aa0ed44109ae3abc1e783d108ae0d1c26f808f074219b4a6589f12839532e757944109ae06c41e7866d098e0e84a1095492c22524ca2588f91202214c5b795d7295e0a04ab45493aaae2812a20c4d71d5e194c1e74c5998b2261a757c6491d5d4cd648986829d5f3abc26f84d7098e0e84a6584d703623abc32f94d3011e0e844f8933527f250b4aee95c30ea224fc49e8b6116ae3f8caeb53359d5e135c32f94d30e965802757c4d70362137c26383a11d5e135c04787830362197c1e5847729a618443a583010cc21c7499a854b061e04ac16d82b2a66b0fcc3a587470aaa12c406896049d5f24b400b959f11e527860f5830e8363023c180826d13c206c423e8505266e4a847578d58a223278c51b8a63132e280488889cc836357ec4f084d70362107c0478503266a09b41809564a66b18440dec3c91ab106c6047890b13c2135c18083a10a16029c05281b11af651047d690bf0caa55ec6e885e7266a01b40de544184da0e841e192a100b60c1c5dd81df03c6076c068892d037b24bc037950e8363278426b850b014a029c047890b04da0c041d09603292611c42a881b1137606ee0168cc28363023c4f084d707420c04485850b014e0294b01949308e215441e180370ce242fc23b826d02a206f4a2084af03620a840dd942e836319c414c942f03620ae2a49c26d2542016c18381df03c624b4a4988deac07135c13686050c220f1c1e486611e5e4a8c95081f7057a0c1c0ef81e3125a23dc43b88b7125e539c47388db1236165c3ad85cf006225145e288a515be440c98993f70f7906f61368151001a07940bc825b060e0a640de49e1811e09b418089e108fa1314950861117760a9ca9680d30155361e5388a7514ce34265368a3b1b0e1d424f0cd09079e19a44f055258ae229125e3c185049d278668483cf0ca634240479471079e0c04a92866d178e2782ab4cd57150a33f2ab1ca71140a299c36f960280cb29ac50082cd00c945e652e89fd26b6580a4f0c90b07424b041e88457283a016402b960d13e2242cab189e10e8e55a42a849e1921627c4ab187b907425524960826d22f227846045179801a51f479a823d0e7127864f8941100ea50c436e84af0aaa0bf409a816d13c229c4502917914cd2786aa089e0978f3424180808f2a4a0e8448592c107a2115c1e7866d283a27c4a109441178e584409b954f2c0d5846aa485fd12f253c4523857114e1581e006826d2c0d5526aa48a5ea83b24b400b88db11ce01b446f88b7125e01bc03585c70ea215c4a0e893f12f213345b08b89118e13c40728774ac1f04bc15d560d84da05949778125060e0a5c159560b94d658264058a00a927246ca49892eac0f0614a3e55959b2a2ac2684c301173218448008d08a99b152caca830ea8fb51f40064d098c0a023c1809525121609b41d0865f0cc20f2c02b80592c0234249fc85a12bb93426960940513e21b7449688db124e0b346cb94cd1a11581600681e5030a04d2b01c2cd1b2d58065e38605011e4b0418083a10e9a131ca6692470b5a152c576941cabe71bd4a02552584da11c41a392a10c220c1c5dd8d5901a616440f181df2975023e7f4808f2a4a57cc32b8fad079a11f4aff87631f5a015c23e852306020ad2a56c5a1295957ce047952509ae3fa4af986692a2a3eb402b805908fa15442ab90bf1e3a16dc0088da300ea1bdc0f6869eabff135cabe850aabfb062c15955fb86022e62afcc4d72afa4fbc72895f780e65242af9c08f060254947f495f2abeb29644ff896d142557ce26b86692a2a1ed49238fad00ae4c3c3d485af0b5a1c0caa855f184d60b54678874d0252269aa92c08f1fd24d7e33483cea21b13244ae4fe98cba023a62eca43161715c453345238e96155c85f8e2c811f148c0478c5d0b022c2c333864d0b0e2adc2ad86110c0a0e848868a291fd2285c18988c8a21b161c55b85810ab6545c3a8893f16c23fa4886874d04ea09dc4668016a21b156c26384df0a86380400b8a43141a55d49af8a449fd30cfc7f44c5daa4a023c2ad85230c22197c3308b0b0a0a31748868a289c6f28e453995c31c6e2fd2886ca0314e629c45cb910d12b53dae7b58b9698bb156c3a8893f17123174af895e698bb28ac53a8c5d140957c665b87e2abdf28a4af4cb97187637d2ad6ce0f2a2d5496180808f0a46549426b86052bd2491c3a68e5f04ea56b2af4c08f0a46549426b855b0c0a57a2af6ca67147657ae5f98a6cabd357a43a6827504ee24baaf4c751127e2e246a695e78eea56e618c83291411549623e855b0c220e842ca952514e2291c4668e3912aa52e4a96826f04e224b2a92c0fb01f2156ca8b87512a6224fc5b08b89179652bca9682a904de09c415e9524a0af415c5cb4ff99ff225527f4c26b1a9a137c6044fe5858e49d2047c5230c92023c7f485230cbe57840478fe90a46)))) (q (q (ReplayFast.packedGroup 6 0x504c65149c5938a16b40b584dd071e42fc007801507260bec4cc80130aae3c7402a81f301ba015c1bc83010742273460783b90ca619b4a1096112a92007c03289eb14e229245029531028604ec2b78aa480cb551c7398064981f0f4c292951c939b1c0c1c983a107760f0432486610f521cc4127816d1a9a273460795a114e1303e3a8893f128a2d845c4885b114a2b7c668906f1c9252bc2e795a70c5527160b5899909ba0e3c85f839305f6155c0098f1d26c6015460786550f7252244e24c0f8b2e0e84a9d94f3181d54ee5168a75063255029b1c3c107761844009838f09ba155c85f8b6d2afa1924330859726c6572ca79cc5329dd4d8e3f19362a9df57543c954df8e2242eaa4fca0d028a27e2809d013146d495692a938ca91f1d44a479178a86f08f41105435a5420c1a92ad53b060d45e651b8a9d202729145318f358992328a4e2c00f0216107a4ccd43502d5107e25084af0e71103eac4879314d628e453283cf92c6173ca4f42fb89ba42fc92a9593001d05ae207808f036226640b58ad30aa22d8caaf841f068d05ae4cc83cf02d6103c04783011fe24b042ab82fb1e6a1e0c3d8875f0e9a27144dd4f35811e266420783cf1fe2155c17d80cb258206c461f8f351df20f4279acf35083f107cad94f359df20f325d5c7b51cd5271609782b293330f3c0b5840f011e0c044cc8279060e04cc6e849998ca219742f68dd0879f05ac20783cf0aa211c4a8a43cf8602023c8bc83ce883b325400b43cf82d6197404786691f5a4b0446f866b11b6194447383a1036223cc0a28b4b11f22d5c037806d005a103caaf8597217e545402c8057060250da0b5c301011e0f3c5d591790b2e103c809816b1f2211c49608557125a0bf44cc869f0dba1bd46cb892682d7404c180808f079e2eac8bc89c502d6103c0d88671083a3cd28bcc9f10a9a278279acf350e9238cc9608dbe9c671d242a68e329e6b0e8479a847126b245e479a854d04e60c3c0f181e90d2e016c07b8bc729de53a2809cbab0b2e0f3c207808f06023aa48098f9100ae016423892c1217e24b4016806d00de26643a9893d16ae50de920942f8e920aea920d5f3280a32a49d84ea984f23aa2809c9c517560f3c04781b106020e8480985c50e920c1c1848ee10d32034c943892d11e650dc46f501382d627145d583cf081e023c0d883010742404c8bccc27178d404e2cb83a122f21534184827b178d271633086110c0a2eac1e7840f011e06c418089c5202609e40f5812d0269404e809859722f215345625179a58242fc34d9287125a23cc49386dd2489404e37a869b0a9a2b424e2c60517560f3c207808f0602271479a84710a9a278479a854d04e60c3c80981e300d6567402d50139e6a153418781e929e53cd62ab82fd0d412716207860524aa023c37a85af184e1a74897806d138a20424f0c27913c1309e2d7827b01a64844a744bab881e15442388f91175606c41e7808f081e4e240f1855301a21544225816b06020e846138307184654ec3908220984f2b4c574821b178e17ac74a8f3500192f1e49688f311be239c46d8385028a560a5d5c3cf011e103c9c481e306022a845748810879f05ac5e3953f021e537ca10840f011e06c418083a1285e165c7f88557217e309c8bc818f0cda0f3c3c5901306220bf438e873102f2003424292411756279c5358a65297a0d4c959936c975750843a8893f128a24f44a48bcf114a2b7c5ab8bab0fae41bca2489790bf2081c3c995fba45608dcaeb451d8a3a1adaaebc2c3299b1ef44238ce6a48329ccadd924082f305e412752418ea625243eb893d1852251456f8a3d1346165ca2f90fb248145e6613942f02d62f1ca6f81b10f16165c1d08311294645e450b8a6b14062974a668a64a2f30e1449f8bcf284256248bc922b0bfa0514a15c9ff0dbe2802613d42f0b2e05ac5e3953f021e537c1d0942b0cda50446c38c270ea257ecaeb4c2794d628e46138a5cabf750843a8893f128a251c5e78adf1bb251242fc95dd8ede16f2aebc93f128a24f45e28b89114a2b7c614877320de512435386b3132e28dc87d8d1aaa832984537956914e950ae5e394df0362023c207942f1fe2155c065859702d654fc13c942106020e84338942b2bae0c1c0ef805b07865844aa495d9292655043a8895514d64c6c52355d7a84250ac2cb83a1062245e4ad78a6b2ad229c2a17cbc7011e54fc13c94df081e0c04aaf85512aae1074a3f81df060e0ceca1755af870a24fc5e7942122f25114a4985fc978f023c207953f29be06c418095d71a4e56bc06582790742554c38181e5060e0d2c12c8bc6abaf103c180956eaaf729ac538956914b954fe0b5840f011e0c04a7385971fe24b0449688e712362664a9f808f081e537ca738ff1258201b41d08d272aa55596aee93f8a85f085ca1755578aa2154c23880cb00b5537e047840f0c0a370c308860502d6103c04781b106020e84a7385971fe24b042ab90bf125a23cc473891b01962664330865f11b623dca6f953f9f9a249aa6fc92d0b9e22dc43b859726a2014c497875507be537c4a28947178a36047978adf1bb23a1c26981f70c563f2496cd2d90fcd26660168998aa1f0344187541d8ca61954abd5245858e365a0b5c40f02d6023c757c5e31ba105ae2078eaf011e194caaf8fad217e06c432a92c1283a) (ReplayFast.packedGroup 6 0x2d845ab8d2d2a5d0f4e13682ba868f0c1c0ef86108603086c185416b94ca2d9c5354065811e19440328301248e05aa0d8c4dd001e03442ac416b811e05ac1a3858108fa06c432983d2868f023c0d88347283a0e847b09410868f0d1c26b808f02d611f40d88653178d0d1e68981b18c92023e0d8808f119205aa0d8c0650602491c0478605068e05ac23e83d109ba019471385590026161c0d880d500e22adc965855b1e362aa410894ae9e370f4c33683d1002a0e84a1081f529e23c6c0028f8d271a04dca7d4f1baa3654ca0d8c08f0c0a0d1c0b5847d07a213740328e270ab203449658ab729c60cec1e99471224a156c18083a10cda06c4002942129e235b478d94f49adb29945018a5d1ada285a78dc5fd25a6527a0d8c71d03624952713c08f0c0a344e0b5847d07a213740328e26987f0ca450b460582d6023c30288c988fa30fa308c2bb098b13140c646059e363fa4047806502d6156c18094350c0a0eec1d0866113321ecc69087ad000a0c4436e88c925a644845214605811e05aca1a8f1b1fd20eec3088ab709ba18146898aa904221e12302c6610c0a156c1d08d4d2a36572ca6254379f1a3022a1acf1b011e05ac2ad83a121b2508ead69057948e415c51453b58eea4362937d5ef14e53c6e308808f00ca05ac23e865f29a60f2c26e838d0ab203c4068805b1e360cec79c872f0e3a06c49c65253992e285278dc08f0cbe534c0b5847d1e360f2a8b2d2d314854486890890715be2d844a28385290544868908bf314724b4c517512194d64b4c522506fa8b6508a78dc08f02d611f403284dd2a41023e0328301248e023a644cb892bcd2f1e9048dd0811f023c0b5847d0cba19a433592090b02135c2ad830107423c6c6e8953b17323224ae88bc69f233564136820f28693c6e047865d0cd23eb40b5847d0cd64824a8a8581266e13fc2ad8a8129c63c2c36e8bd9178f5194a61926f2bcd266637a8a80811f0c040478065248d14f62e7862a8363076c9da408f82d6160429e93370a0a11f42ad83a1011e0ee433881b128423c6c6c394b50ea224fc4a2893d17122b7c5ab8b2f289225e409b8cbf192e356491541b187260e3c5408aa929c61b7410794fd1332570c3a8893f127a2e245ab95e7197e29d2047c16b0b0214f499b84d700ca11f42ad83010742023c0d88f9120de3c6c89080d3178e09e40ef8307062255ec2d095aea2431564672917504f652ea837d33703c641bc3a485eb22ea034c5e3453d89ae14f2886cd8b178a0e145328a731472511c535506fa66e1a842a392529c9316847e64c3f8cba19a41e94b639836233229ec3c116c6023a032c06502d611f418095150a7a303e3da94888a7b05ac032865d08fa19a41e985810cd64824328853d0b2e0c041d08c0f1ba2513a607c16b00ca197423e866907a64cdc282866b2a2a194429e859715022aa436e81e32be2530c11c8cbf143a448451244c5848650da032d06f02d601942c38ab71c9230fc262854108fa156c1808c0ea0df05ac0328ab7098a16b42d787b3292e003c3819164981f004c2cb83a1181e0f4c329942124a641bc523953314ba44347c6813704d63022837c751127a2d5ca7792d31495303e2cb83bb0c92494c607893d0ea25782032c16b08fa39242ca80fb187e13142a0853d0ab60c041d0906f07a6194c33690d92a9253c40328bbb289541be2cb906f07260e8432490d915a23534a9994519922579a837c3a127f2436483783d32a9253c43298d572bb25152837c3a107761924ab24e49987e05ac2c09451098a0f041dc8393071a0de429e85970ab60e8472495530e061d341358223217641bc50b8a7114520c7cabd506fa8421d4449f8945128e2e244528adf1bb2579c837899f14da297c51d8a1914ce50fc2dd813f17e612345454e4987823922a28c30102d6150499b925384e645d261fc4c5072600540b5853f08fa0e845408aa924a6564c36e800f187e5144986805504221654a57cf0b0f0951462d785970ab6078c55b93f90f26258c71c8bc529914366a988a70987f13140b5853f0726564c929800f0b5e2a0436e8aa90b2e156c99b858103c63c241358999933229c450c8a750586365a4ccd5e712aa253c5e28b570ea21e4c53944c582d6150429e855b06020e8404784c51332555455b8581187e339413d801725a624b24ccc47d133251441e849998a8214f499b8ce522ea09ec1d08b631331339613c81df061d26660369553137513160b58301011e09cc2a0853d061e30fc0f19337098905ae0b584dd071e26642a849c584da1d324dbc9b71e2228524dbcf111ff628024ccc9c519ca05ac1c78999138a19a432e84dd00264364180816b071e27141c982fb1332194433586690cba165c1d089b70eba513ca44c5ad0b5e1ea4381800e936f2714180816b09ba0e3c1c982fb1332194433586690cba165c1d089b7289f2e64a9d9489289e258ca7750d987a6015c86c54958b5a2eac007548994da28ec533955d296551de6f68a58938b05ac1c784dd138a15427b0cf61145229c45358a5d288716843538f729ec31d4449f893d179e2d5cab38f610b42510a9b1cb6d23ad3d86ab08f612ab927160b5838f09ba004c4cc89c50aae42fca4a4f1d94d6576c5324e4987425044a3b95612aba556c2e486a72a8a17e2607cb57185253bc51e8a69139b)) (q (ReplayFast.packedGroup 6 0x3d24a78859729b64fe43c1878b0e5e0cf419d805b090615347e691ed06b64b5a8f6c30f23da0aea7e6c91b1f9a239a9fcc55b156e150419d91751dc20e14a9c8945127a251c0058adf16ae37649fc54db80e601d403794e901a6536aa78c5e10bbe1d243a394f11fd22b4c3c58553005a0bdc15d4fe98b0a16046eb8fe8a9e301bc0698ad329b72adca7a917495430c0433080650c3653b449c94db14d229bc2e78aa102ae048c55b87830f161cbc38e8731067a016c241843d2a3653c2550c30114e61984032861b29da0e144a28adf140e29a449c816304363ce4578872f0e3a249c26e8aa11e4e53ea550caa12a370d6c1ac93b0a9f70de44d189ef090a111c25883d5234d536e32f944b0cc20194180861b29da24e4a6d815702462adc3c1878b0e5e1c74398833d00b6120c21e94f129eb0d347c38384a9e309e4187824f01a20032a6dc30100ca186ca7694da95e309ec57854ed9216058455b54db80ca186c33094daa7f3246c47b88e7116e21dc46d8b671676398c9fc54db870a24f40b1821b1272536aa75c273061953861fa839e9543058c10d89391541536e139830729930d3461a54b5869a53aaa59c34d036530f661e8794a95f0a740495497a66e143aa44c4dd2907154c2a880cb0882016aa32c55b085a1542922c0d315a645d41848559266e03ec8bbc4730b2932ae2f085df0e9236fa302c0cb0c092e6e8bb830e87a7135c99b8b9a8603019433083d319560c02920c9ab25a10c062ee925b23464ec4a3285dd24b6468c9d880d106b627841804cab87a617748d1925b0cc201946559241210a034408389e1031a49145dd94830c35491608383018c3624e41808162a48332ac1e985dd23461984032924504da186c0b08159031a49040838ee129070a5c15c52418b2e17748d1925b001e002ca76834d0ea224f45ab924101960cdc5dd52458bba468c92d89af248950b6a8492bea48b2aa434e86a10dba1534922810704e60c3a922c597001a002c844924511b532ae1e985dd2346496c330806519564214a16946584da186c0ac9464a85b177492d91a3210a186c0688939155250b40b1835b13c150b610d8157061a09ec496508580164212655c3d30bba197c0328cab0c360564136942d28cb204426e84df00d550b62ee91a304da496c3e8800f001623dc3a8893d1852204426395e299570f4c2ee91a324b6198403285dd0ea2186c49c869d0d421b745ad834d28ca32ac068874b061d32ae222893928ca03442a9942d19561652a32c939001a058c10d8aa0a3471be48d14fa19f42058a92dc44b24b50f4ea32865f147a19845038a7314de29a44d189ef07a6165cae483df0ea224f4614910921f61b847a6547194e629a42cb8751127a30a44e6546587a6165c32f806528ca165ca3884d70ea2251c6ec8eb125a151c62cb928aa8cb299451c8a6b28ab1b7ca27ce1f17e53c7678e8751127e24f45b08b8916ae30a4a2387930f2e404c5338a351486284c11b86e509924af4a27857b19d20cbc5a0544f9a5a1dd404e832f19d1511e5ab8c290f261b7c809528b8ea224fc49e8947178a2e245ab8dd90f261e5c94582370dca1b7c5338a3514863a1c6998fdf0d5e33a296bc35900154a2e5368a451c4f15c42de43d38cbe01941e984d725ae29cc53a8751127e2e249458a1b1c4e4b4499b81610c36177c2f08926a517135c94592d0a5af0f4c26b865f0cc20194a238e2725a24cdc0b0861b0bbe1784473891b0dbe4ccc2bf933702c2186c95185df0bc20af447b87530b424b5aa23d4472897299451c8a6b0dbe0f3e1e78cbea88f361c3a8893f127a2e245ab941113be264c5318a130b421e4c3f8c6e70fe150463a8893d18522d5c4a28adf2822278c4cb8a37140216841ef913b194643ec39f91a69c4f09b426b801101a62b4c0528e270afe05846ac5435a2ea4cdaa16cc810616086c99b541d8dbe37aaa08c751200a24f29fcc3d91e99449609c826502de1fda890c44700dd4436223800e9d73016475c43d38cbe198416e840f04fa0f4c4d18a69149629bc5398a072b9228f49fc85cf059a05bc9a283a304d10f4e32f83d31ec329945238a3914d6570ca6d43d38cc2197c207806507a62b4c7f48d4d0c3613740ac8f609fd3177c2f08f618b4253821e9c6610cbe1d4449f8b89081e09b46c380650ab61dd418883d31e36181c0b081591a9a15146894f1baa5a30221e9c55b04da004426f80d30ab2344c23983d29a9f3a049f4440f9b0e103c5258a731a9e286a207c8c9285a3c6c53595c30dbe103a78dd42d070a24f45ab8cbf0f221b7c8bc46119e920e1449e8bc516ae1842713c55908e64a84689cbbb061a09140f747e591920d3413987e4919352f46488f49070a24fc4a2893d12922f145b08adf16ae30a43eb86112a5e27bc4d18a6914de281cae48a3d14ea286ca0992c70b9e2c9c0b88a8d257a1ef46568cb88fcb344c464899b13ce29945238a3914e229ac50b94bd09920d4c88683df12aa30bc96387e49a272ae4ae448c9870a24f45ab894515be24fc5c48bc51e92184415d816d1192299c5318a4314262a3435786ad258e13241a98bc7975a33a2464cb3b22f21e4483746118f2a48ac3089025270e299a308d38714d9181610d834a87a74a84136816125460a9c30d82bd012a178426283d3069a52f43a9893f127a) (q (ReplayFast.packedGroup 6 0x286459d8b6729260b741a986c719ee1254a1bd14f0bfa1aa441d888f06f645cc21b8aee9c930c041c2893d16ae251456f893f10b62e245e78f491c92278c4cb8a5b14c6285450092531b2a456c8f88329028a0a440738aaf22762a22724c301070a24fc5c48e4919b5429e4898b891942519457c503f89d20a4266dca1319b62962262ca250dbe289a207c0a523c50c06a258a73081e4b5c33086cd0602530ca5e84c49703535485344c594d2198450382cd0cbe28f43ad89490fae251c5bb894515be2294a6186cd134627bc96b8a6f0b9e4fdc262878b1f1a115c81f8b8128be0a745f991e30dc2292c2dc83a31e9940fe18889a313de0a648f180311276292c9899059207d131613586cd0cc2161455b85870b023e340b093f1286e4e3400881f5098a091415d54e1985a3cd2853c161156e429aa6ac21b0d8617740ac8f8d088a4c32472c4d711c952d648b8964a897103c96b86cd0602512ca5a94bd8bba186c0b08159156e4c3485384451f1952d6a5a840f0d9a0c0432f95caa96b103c366830128eb1d4449e8b5728e31684a77544b881e1b34180866125ae512c11c8a29144a289c724cf491c91512e36685dd0c3647ac3c18f3904362ada684c7bb11192e06135861b0bc24aa25adc0f10ab12b6642d8b8915fa2c543528ad893631f9499b88e4881f103c96b8d090bba1aec4d88b5b0c3605840ac930d088a113402d93952896249a5adca75145a198435d85dd25ae286c131831f0c3629cc5038a1b058e04dc5c049b19a121aec2ee840f25ae26c430d816102b24c34222844d00b62d6c49684df04e24d2a5add2d71362342435d85dd0c3605842078159261a111402d844d0cc209aca388b5b2896236a5adc2d10bba09ac0b086bb02b24c34222805b089a1d4c1a88b5b0dba1a744dc90d3291a5354036547191b2512e26f934b81925352715c4d7014e525a4d8c40f1a121aec33092d7136229c450b8a2904c60c7c50185dd06a2354c162885d15b22c526a9c86912c60bac3ca81c71c5526c62078d090d76197c33092d71aa61d442ee89b1269540be095902ea8230c7c13182ea9aa717744bf89cb143a28944fa8a091aa626c636e89b09aa70b1c3a9893d16ae44ec4a28adf07be354c5f34d09881e197c3308d0913de268c5348a73145a29d45378a07147a57240b88751127e25144a38b8910ce2b7c5bb8bf30dc2504418c87750ee611ac357867905de038c5585411971205c40b68a2d134627bc1a683190eea1dcc23586af05722a2415e8aaf27f3039c6334d098cbe4fe45338d0914e12a6e54d8bf2a7f3103c32f944b0ea2197caf2893d16ae24fc4338b890cc250445318df50dca1b9c18c87750ee611ac357867927f20bbc0718ce8a7f31b944c989df0aee3e628d3c3a3234d3a5e1a68e96a5af1834047528ba6961d4a8f6c32912a13c7664887728d230c3434892c10aae1d2c26e830d061207aca5a48c989ae3532307c213060d180e4898680881f0c04307860d0c061aec330865f0da21b3c60980cb081e165c46492a11ab22eec053834d297a4a2c8f648c98b2e032c1398f1d06123b84833834d2c0a232499b91909e3b1a94188804901ee478c78e8a7314ea56ec4a851eda8e228f2207c0cb0d4a1f9420792a117760d34a5e8d870ea2324449e877116ae15c4a9747e5a66e3202207c0cb081e32043f2440f8b06103a655c65f1956181c2f085df0e921d1c96b92d127f247b40698dbea7f301548ba833501a6302296bd24729b6150419a91ec939b273451d4cab86ba491c2d68caa96ab2d545f94cab8bbe1d2465580d322ea0c241a5805701f6448622892c09a9f173c31594fb0eea0f7c4e6c571145d153e180835d0a9d1816a748ad28a9f019430d860502b2058413689cd0cbe0c0496b92a1052e353c39784830a9e51d4187454f8a9e35326a7c30122420c3c0f78d4f291a11bc2ab512181a603448908e6b2ba54b5e1368d13060e034c06581ef2242016ca46806d08825382302c0650c362734330830112724b5c0b1860527f153d61ae830e8c0b058c49c835d04f2181418753f984f201949fc830d0e5e032c3a6805b0a9e120a890d121293546f62d691bca9b70c242a09246939b0c04032861b139a05840ac94f529b553ee1ef8a3aa9eb09b4a3ac1ef291a1d324e6c661127227340b1933704f23beca3a830c939b198449c89cca9e3111c2ac54db86ba09b418785451a9951d62a2874ca7f309e4186830701960d7ca3d805b02161c0425f8738a5af198449c8301139b086c4ee430180ca0c044e685dd0c3653b47f491eb8bba198438e89390d393fa68f5878295430d6ca3a49cd8602198432f8aa10b8a1d1c3a485df0bc2181c7f48a73140e0b344e6890b245e156c2c080951496504c64e49cd940e29bc5348a73059a28f43ad894515be4fdc49e8c29124e034c50d92d70b2e4fe4083835929d216044e653f9a2ea47b296bc0d3059a29a44d189ef15a615642c28ab70b0211440fb833b22ea292c2428af1069a071c892922320553fa655087490602197c7f4933314d6299496b859726da05b415d834d29794b5e0698ad3156e52f41a691749fd32a8430387490602197c96b890b06720a8415e875b127a2d5c7f485970a8235145d44fe98bc2177c7f4806f01a653245d452d79542181c2f085df0e920c0432f866100ca) (ReplayFast.packedGroup 6 0x299c5ba84570d7e111426180650906156c3a8893f127a251c5e28e8717122d5c6ec8d330f261e5c73191a896eb299c52182cd10163c8449f893d144a2f3c5c4885b16ae1e5c1a682732b3a0c4495087730eea284c8dc8145207e17f2020c5a106020b7c338909d0d7a0194ae480410ea224f45ab8b74ac074d64b00c6bd0f152dd65ba8796abdf08e45114b75869a56ccab040418d7a0194ae483f9008227e43a8893f127a251c5e78b571bb22dd2af2c00b210d578e9a187eb123a1adc72b897d16192dd64e189770b8e1e4c60c86eb27a2156c2b785732aca2ac411c81f713ea2dd402d40418d7a019402055e189121892aedc4890b750106ae4804110163c8449e8a1f16ae1e5c1a695b28083202c49f893d128e2f3c5ab8dd9180e3d6c02055c98d7a1114261858509054f462dd87bd117212ec1d984650bf101063cb834d0b8e1af43b686731e4201049e895c92bb31114aeac4c309055726ab28a092b6709cca06d59d1dba5032ab2cf8d0f154f462ad8d7ea13b168418093d1131e276c5208a5f28661d4449f893d128e2f147438b8916ae376469987750f2630642dd82090dd642729e8c5a12aca28144fc89c312ee0b3c3a98d97127e1ba43758b8900a24f42ad7c3231f3156b64cf8a19292636849a18b4b0756546aad3c8b9097555962d0830105be19c41fc880b127e251449e8947179e2e2456f8b571bb2301c97b8f5b2aca292402891ef18322a243de88b91b3556862448a98aacb1ee440582cd1b2e559436e80590d7e11142619583a8621ce411d869eaacb171c49f8bcf180e24f45ab86730f2e560c8559564ab3b0c2418380cb2a61560e4a28adf25ee171c49f8bcf180e24f45ab867318321e5c9e89565aa7e010450c53d1971247bc4a052978d7a4bd40f1833b15522bc447385eb04f2496c94b93d1061955561a695552b89558e1a68351143e55561398edd25e9554e4a38dd9127e2f3c97e85c308c2395a588c07d0b86156c58855478f7a22e48e2494d8bd22532aa2c5a315122abcaa0c577065a1dd297bc1710dd64bdaa9fc34d2aba09b495083071d520c240f181650b220a9a49ac9490fae24fc5e78934aa7729241d990d92a6711ac2fc553183c6016aa6ac9490fae0cb41b851ef97122f3c35891ef1cad50de4e382c722354bd655b9388a58b11142414a7f84aa29fa5d8c4690ee1184619892c485bf0c0430882df14b628042d08bb12c1224f45ab92f50b024ddc3938f451216289a97ac93d16ae29b453187930dd630644cb89e3127e2f145e78b8921563a1c558924b8aea1ac43b84d91874236440474d9b955e12ec2bb85be976328045318a5b28421d4449e8b5717623d145138a7904da0ce41a692ab1752032c0698c091383083c4e04bb18ea224f45ab8a4514da24fc4f1899718321e4c3758b89179e42ac4498941a58e2ac249accad1269224e1d986b10bf10b7e308830105be27fc52c85a11282224c53385131761250649f880a9127264c4ef8bcf1712323c6ab8ca119fa050c23380e912823452289c34d2b8a09ac19c92ab1752034c0658bcd12162adc2c0820f1e350b7e3088301284219c436f924b05be144c6cd43898f2625844898b8912c638ec6db8c8f1aae33f457c8467040a03a4247838923b5144e4e182cf0dbe1d4c9ff893f128a24f456f8b5716ce409424a835300c620ac0ba85130236223216fd42107f20b4416f4409979e2e2497a42df8dbe09f43a993ff1b2e24fc4a2893d128e2e5456f8b5716ee2d9c16f889300f640d46fa813713961024917489382de05c436f914f1bea144ca6a42df8ea624f45ab9025128a2b7c5b3893f12921f5c36f93ff02de05c46cb827d286e224c26b859705be429c4f542df9712453c28982dea86f409424a8bcf180e05bc0b886df069a244c13e9437151201f44f5837704d637d43538311218e272aa1bcb8920920b7e446881f05ba0b7c67e955c91271d4c49f8b89179e1b7c52489d31aae32842338892a4970c044fe82d113b6263c36f94210ea6251456f94368c230c04a1086110eda492c4f1899714b6298c50a8a0119ee051416386a50ea6019449f885b1b320104522551b858e1adc48c891d0fd602742318aac808305141638753127e2f3c2fe83ab19ee11a44a28adf172a23eca8d86e9058e1ef448c86b7008225caa90c32706e1546e0a282c70ea624fc5e785fd07560b1c3a9894515be18943138d97092a3d32925c3010c22508492589ff1426296467b8145058e1a94355875300ca24fc42d8d991486284c4ff82c714b20514a8d4d998b02478c3c580951b31546e3a9893f10b62f3c4c989df24ea1b947c994e9813a0c9c148543796ce4fdc8409182a4971b7c30883012b12165c92584d70b023a342a9872700ca2392925c385128a2b7c59d893d16ae409411986df2b122d9c5ca893f1226216c5e78f492842149c9258c07286e271c4f98a0d229e42041a8904929ab207c4465437846612543639437138627e43de806319de32e4415809d009e05d2a1bc6c70466125488d835119ee0514a1b54bd808e5196875944b912e0ed2449c753128a2b7c6cb8625229e0dec44983b4a497263c4ed89fd14821d442648945127a2eb456f8b3b24962d9a724c145191d184618094210a4e18441c2893f128a2f3c4898adf1c9227ac5338a5f14da557450295632942))))) (q (q (q (ReplayFast.packedGroup 6 0x2ed6136923100b52e1e90f801696f309e4a0c4aa78bd6468c00648458e8e150ca71448f9fae325a16fc22115e204dc0a78cc711ed05ae19a825d03c6056c1104041860201045328a5d140605ac352872705be1af436a86d314d62adc36f95230f26258c71d8da1142e3e343c342df80820c0452e852714e250c4020848f145229c4180816b0d4a297453286710d823b7c7b980dd1452280c16f8f2104710b7e5388a471452279c4cd897719c20b7c4a7857916ae2abc5bc448f808229c41808a5d0a4e50c40208a7102d61a94501830114ba299433886c11dbe123c7908aa7142d123e1808a6514ba280c538848f01ba1a942e389e71336291c6999453108a25544a78aaf1b162d5c97b8c1915111a4613692a10d21123e06580dd0d4a171c4f3899b0b2e1f9452385a31a66514c4228955155e362c97b8a8882d701045018a650602123c5da8a6b0dbe2e1c51495c30f2625a43eb816b0b021e2c18882cb1a5105ae5358a650dbe1e4c4b18d8b02d638ec501936d02de05c45148a5d148e33bc52386df0f26259c6ec896513ce266c40b91850fce1f0c1f18ab0970f01045328bb514d61b7c247806514060c0452e96170b02242c50b85a1028a0afc3c98b871b31585e0208a65176a29ac36f848f14060c04a91936d0f2605c40b7896312ce38ec6c58dd902d6291c52e8cef13ce266cb0b8a171ada1b1c1d591851549585e52389e71336242c2ad8ab703ee58568c296138b762abc2448a88aa470104ae14bb580820c04338848f2b860194ae48a0314ba548c5148bb51e8a285c4b395652c2337647585523860219c4020848f00ca5724a91960d84e650340838359210a112c37b933929ee078c55b55238082123c180867100ca5724139940d2a460d641ad874724b64212247c041060229742938a71091e50c6ae190a594ca29ac36f89e713360e243c98d8d02d52a9e8528da0891f0c043388041091e280c52e8a17154e570c0328bb5145209ccb06948b286216dc08380d11dc245d499b834b01ee478aa18c7b908961bdc260841f0d3e0834a18560d84e6135ca91924527721bdc37c90852c130344b03d1750fc94ee674a892d0bd24ee2a91c35b06b2421422586f72a461a7aac4c51922be460a74ac5eb04f23a52a32c95512c63b4c9dacc1925761e4a553c48f060201045329589060201045018a5d142e05145388a65187e0afc4bb8a4714e2171c4f3899b09924ed4553896318325192553c85d247e457c14883ab154d491613d9244ab13280c52e8a47142e29c42e389e7133630fc15f85ab2b124ed61d9857911262a149da558992ee0514a32885d1b1648fc14892f7075602745a3546592aa4e1c6cdc3531281123e0208a71060229745328a030ce2123c6cd8a292b865192ac1c6e907ce1892a32ca03221e29c26cdd1a90b8e51a41a685a10f2e258c4b389691c7630b46ec87d72156138c4f3899b07f20b2c1b8832d0b7a42f43b7804728ca17e2247c04106022974532848f0ce1211685586b31b35123e523867314e2171c50189e71336149c4bb95c32b0628a47b98f451ed61ac44b189610af6362c02387e71166211421d848f0dd21892422c5c70992223413387c307560f944225583940629c44bb85c704da15c4a29958928d2016422284c32b061b7437b86f90f2642144b080d117124762ac1c7b92b0556264f3899b069a1e5c4b189611b162e2497b92c7155e2a24242953f86b60d6484254538d62224c6cdca851a652de61a889e7177e2de24bbd0ab150a014216fca29063219cc2e389e71336149c3ba95e912aa253c24c86eb1c76224c2648a8910a6223c133843b199a460c1d5884480830c0433882df008225dc4fe8d9b0d4a1af43608edf14be3c845089437858e47b26cdc977060219c416f80412352366c2c095652c0657ba6cdc30112ee27f452c89db05be19cc52f8d9b14220b1c3a9893f127a25245c48b570fae16846cb8c190dd62a245468329192e22b42ba829f0d694e2e99b938a9b370c044bb82df008219c43a889490fae24f45ab89fd05a2297c8d490a914462cb4a344977860219c416f80412352135c4bb85810d7a01943c5956523c642dc16d91430aa6464400885b7291648040c682b892ef0c0433882df008246a42d08d9b0d4a1b0476f8f2112ee27fc5338899142525de18089770ce1490e5048cf713e93c8699b84d71c56029ca294d9b8b420c0433882df008246a40328d9b13fe299c7908239142628940a282c70ea6365c49f893d0dba2e2442d8b570f2e0d34ad9832924860a42790c2d10ea624f45ab8797069a51a4ae24d9b860219c416f8041235216844bbcd9b12ee270cb038a049b370fe47908239070a562449f8945127a251c4a486e90dd62f3c5ca8b571bb21f5c60394370f2e0d345e785c70ce62a243de88ad1172366c5158a19292633dc5a5827308d2567435b8311053d366e5e791ef2156366a790c751127e24f45e78b57180e1e5c1a6953f28d23c844e596078ea20b3c6b9893f1b2e15dc2ba8b890dd21bacb02c051156156ce2ad93370eea078c1888c22a8d309b4950959ca3531afc22284c3078615fc241509d83ee016a81fc07d06e92dd664087d3081e478ca1e946880830b7c18086710b4201044ff8a5916ea1af403295c90ea224f45ab8797069a144c11c95b314492dd6521899313be) (ReplayFast.packedGroup 6 0x429670f90a48e3f160438f8a469c3f1af40328d8727021af4b0642f9808219b416f8a3914ca168428e8e1f148e0be4a7090a59e8a28a238fc55b15910be635e8d99214a2adc97a8ad30e8e4aec49642df8b421474020830105be0be4b0286bd00ca361cb01805700b2111496292c113e21c7c46f85e92809361e55b853f0a82211217cc66d252e361c17c963a9b0f19b494b86bd00ca361c3c5878323c61cbc38e80f70ea224f45ab92c500b6084434e874929661e5a6c3c66d276a1d4449e8b572a4619cc3a8893d16ae1e4c37589471bb23d6c60c87970eda2a244568d872bbd4ed694b82f98ea224f45ab86bd00ca1e4c3cb86dd069a0be4a069381888a120c397878285f31d2434e82f90f151e269ac8788a52f1af455b85810a7e15043a8893f127a251c5e78b571bb221143cb95c5180e4ed2422c33b03c6538c3a4830c85bf168428e80410cda0c0470f82df2c82296216fce1f0cda211416f8751127a2d5cb1c86bd252e1d1c9c092bb8f0607ac38e869c85bf19b470f8751127a30a45ab88450f261e5c36e834d05be4aec26395a31e6a577a95dc751127a30a45ab87930dba1e5c1a682df2ac61d4449e8b570f261bac60c89471bb2171c49f8bcf180e3d1450e8caf198e081c95d42df8b8e1f4c16f8ad31d2a131c65188f6908b156c3a8893d16ae211451a8a43076238043cb84c72aa921163a889471bb224f45ab893f179e171c6038845276b2adc0fb87930f2e306437595df1e8a4aea62ac8ad18a94aee7ad8a1f1fbe4614558517d86260dca852c25d0d7a366419d96329c3f1af403284d70b0232042a8878b0fa61e0c8f184450e3a1644a1e833b2921211655b86bd108a0b7a6c3c751127e2f3c2e38cc7195e081c62a4d5580fe170a62ac5c70ea224fc5e789471bb232bc97e86b685bf1af46cc92f5067609740f1962705be2bc400b451d8602149c2d0851d18aa29748528a7098ab14742d08301008219b42938d8718aa34569ad8e1f28913156a108d5513be264c51a8a630ea224fc49e8bcf17122d5c27b8c55194233f40748d149aab50840c7838921da0f7c3a8893f128a24f44a48b89114a2b7c5ab91090fae31549e88d9516421e5c0b6834d0572018c15e82d3109a4f1c91543899306273c51b86df0f260e249f54c558d66344410287728d233154657451d8b420c04020866d0d22266c4f38a6514ba28e453885c721da14745148f4512c6258471d8c2d1b162e2427b910b1aaa0c8c95d47cf84ea1f3a28ec691008219b45388a65060229742e3851d09ae45f44b189611c76362c5c48d912c9a4b442ad93370eea1b0412e83112c6545f6348851d09ae1684020866d06021e4c3cb86dd069a3e64069827b22ea591a7ccce9509ae4ee449686c11dbe113499b917c8d23147426b85a1060201043368691131e276c52c8a3314be1d4449f893d128e2f145c48b571bb23a1c3cb8c191f923ac49da8a231f320c843b986a512814ed618085a1008219b428e8751128e376475884d727691a4662995b30d2214742d080410cda1e4c3cb82370ea224fc4a38b891bb23ac4b298a67144a0c8c6aa8fc917a633a2b29c93f179e135c2e38d9125a1593e7a28a08ab67314c28e85a1008256cc53385c70ea224fc4a28bcf15be3644b26964eaca30344b15564f8f261e5c36e834d1d2a24bc069827b22ea4cdcb25564d89ae113465380cb0b06155aad9c51d09ae168418080410cda1e4c3cb86dd069a1d4449f8b892b664ed69da964b8cda58a2b24c7bd220556ce99b86c12b65591e99b93b525a14f4603f807b07be101a9dac08f1f5a45f476f46918b4201049e880410cda28ec51a851d0b421a445058751127e24f45c491ef16ae456c7698983139e4ed2b22c4d70a0d1a4626b866d02d64cdc34886bf128301949684691a66e51a45da805b060638ac348808e8a3b168418080410a3a299452e8a4714e219b451c8941119e3cd24a0c66d1472171c87683b1179e2e2458788930bf2081c4a094e1a9c2258a4a0c9e713361e4c3758940ac8713dc39f92bcac8328cc5208751127a30a479a563f8c2204fc65c8fe110a658f614284eeac771d4449e8b572c7357143cb5605a2ca288aad7cd552b5d548e7a28a1ea7a319b450e916598a63d1228ec301008219b48b28a3b14921d444a38dd9127a2d5c52f952314ce171c663820713d619cc2d090ed0f261bac7ef851ca2cb0104180866d2c0a4f4451a8a4307622c2c8b2560586d229029e8c5a10b8e4f448768751127e24f44a38bc5179e2e248f78b571bb21e5c3c982371eb6301c7439604a7a301042d0866d0ea228bc4e785c7127e251449e8947179e2b7c5ab8dd91b2a30644e693d09e631a9c79856379fee2552b1ac0bd2b5138a61d88bcf16c238a20b5c6c102d558ce0f18af12c4e24b2b18c33502b609b4150562f82b633e254dca5926b628cc54d8a5aaa473154a914c0982b63022b16c06f08a158ae2f5925b2c5600320dbc0f92a5a06dc15153ab802a17a49d5562b8df244ba653c5e9089a0e7c6538f0cac53135c9685627829e078411056258ab6579ab11c5e9089a250ab10cb971449587e5cb8a1eac3b2e5c50e561b84e202241535619972e2362b0bca5f2a47299c51d8a490762395aa29c44513e150c62b88016a83309ec0495231976a11143504d998bd2113492d91a30361)) (q (ReplayFast.packedGroup 6 0x1adc3ee85fb0756231a349c691008229cc53483010d261a5c57495bb181231fc393878a9813286c5308a6f14e61d4c49f8bcf0d8e216c4d189ef149633bc3f685730fce145433685b9947a0ec42dc4515943629844d18a0729460eac27485148fdb29cc5378753127e2f3c5308cef14361b1c4a38dd9128a2b7c5ca885b0b8e268c4f787ec95d3242c393925c8d2f0104537830114c229a42e38a73134627bc2ad85810b0a2adc2c38a4b03ee1d4449f8945128e2f3c42d8b9515be37646778697143656ec3f6d3f3147a19b450394a3028a4fdc1d5872129d225ca34bc04114960c045308a730ea224fc5e78cef12921f5c5b081f705ba1db413e826d0d2e1fb45dd830d069a083c71192a28fdb0104534830114c20b7452581f714e61d4449f8b61179e33bc13e869704da171c05b80d30fda302433847ed8ea225243eb89471bb2251456f81f7134627bc3368a07059a4fdc3908ab10fda0dc404a834d1f211c863708625092a585234bc9a313de473443746938d7a4bd455b8fcd0e3a1e12348c041060229845398a6914ea4aec4aa8691062233f4537872128c23e241a287750ee6135c2ad86a50fa61544032939516ea478c20786dd0d2e1a4c14e8927026a0b3c3bcc16d27fd1c8653a831119fa29bc390938b0d8236643bc8ad3190259444934779a3f229d2390ca750622292c3908ae90d4a15c43bc4ae994ea0c4467e8a6f0fa62b4c49381eb15d258ac60fc0d106b60c3a390d1fb14e91a4695d895510fa010453a830114c229a42e38a73134627bc60f8691145a0c6467086a51e3e1ac43598f8906462abc4248721143656ec7fe93c68e43135c2a8844519021f4c0328b750e421a5c8f1840f0b2252044934f89860201045308a75257625545168ce10d661ac418c8cfd10d229a42e38a73134627bc2938a4b258e32e43f3880f10463e243388a3d031e0ec46638751127e24f45b093b52c7e05229dac2672703044c8054f899156292c2e389a30a4e19b4503946f059a24fc4a2893d15be30a4a099345164e099c21d8aad07560f944274691860201045308a690b8e4aec4aa8c1f25ea0c040208c932576255453a8f1f0ee603a41958a6f05ba24545308a690b8e29cc4d189ef0d22135c2a8842d15f21a1c68885750dc6044c7c44691992629d416e8a610b8e268c4f78527149615e465c883911561a445378a610b8e29cc503946f2702251456f93f68d23292c53a8f1f14c229cc336869114794e0653a857914de3c7c53085c714e651bca07893f0756139488b8d11022a074c34186870dc210da97acad30fa6249c0f582791d520c3408180cb1dbe58aa60fca7514c229cc2ad8c93172e307c51652bb808231445394c9394ea29cc78f8c92983f156c53a8c1f0d4a3b7c07c8751127e48546888a1b026e09b41534c1f9b324bd4b1592bb124e112ca4c8c1ea5eb034497a87e503c62bc41868279124d4bd6068855b14ea1d4449f9215143609b418681eb124e137c049855901f245da95dd62b2762249c0f48af0a14b09e41864fcd83c6366480b8af1124d3d8611d87389e8309141844e2984c6214a68acb6b1b4133ee2c08c7f0a3b230c3c18bcd1c8603bc289d3ef23c5139e76f86f91e810b7e5e7885b09ce22320bcc0110155010618080410cda0b7ca10817914ca28e453586df19f61474289858109ae0b7c0bc80410cda0c042a88e8d1f5a1c9cae585811902478c48590b699f7165ca7c8eaa8a27010433682df1ec205e618082df0a3a010433681790b2e144c68a4a9baa263aaa289c5130b2e53ca289c5970cda063c289858124ba1c9c032890b0f16478c18880950ea224fc49e894712922f3c5ab8dd90fae3d6c54d8a6314261b1c3cb879306a61b94aeb4a9b8ea2251c6ec8f5b12921f5c49e8b57127e216c7558a15058638bc3cb8793183257ea289d4210ea2165c49f893d179e2d5c54d8cfb13be264c5318513148533ee2cb944712792a6e51a8eab146d05e616f80410cda0c040bc8a9a98ab314c6fa417985be05e4a3a42f984c604fc7148cfb111905e618080410cda147416f82f928422b4c62a8a3514c6168485284d71902154474680d10e4e1c74398890b0f16284c19d935905fa0bdc1619483087a3f340bc87d0a14b264c4ef8a430ea224fc49e8bcf16ae144e6778caf0f261e5c35586e70dca144c5098e290ae633a270fcfe12b3d315628e8301008219b416f82f915a6168462a8e1f09ae32042a88e8d01a21c9c38e87310f160cec9ac82fd05ee1d44a41843d127a2d5c755891b02f2003270fd45522f1315651b871f98a63aaa17cd4210a4e156c2c28ab70b0207dc3a8894515be0be4a2489471bb224f45ab893f0eda1c7c2d08f5b1d561e5c60c8a37148a289c62a83548e3f2d845e789df132628d45318a4319de0ec46638e2909e204dc509809529f90be63a8893d16ae251456f893f1226508416e82f913b629649ad8a3314b61e54a2d86251d56168c11983d9229e20ec447917319bd0be64a38dd9127a2d5c49f8b61179e1c7c60385a11eb63aac51b8a451fbe0ec46638e2909e204dc17c8a148e3f2d845e789df132628d45318a4319de0ec46638e2909e204dc50982f9812a356216fc51d008219b418085a105be299452e8a3905f2387c514871f214a25a43eb92971d16285a94bc6bd00ca5594924872f2589) (q (ReplayFast.packedGroup 6 0x13744a641bb8082139437a8e1f037601549d58ff30d3a3b1c3a8893f171207b4008826f02a20b4c73a41ed9ffa028402a81ed21a63ff4a46957e9d8f010437a8ff30d3a496c70f81bb00aa4eac0328ec72c5616bca2692469d8f00d4338805526063b1a7f9ce1f037601549d5804109ca1d1c3a485eb0ea224fc5c4934b1ff906ee70f81bb00ca01047f9805b088a4b1439793069fe701042728751127e2e2470f81bb0dea405c7f987470bd247e45488ffd2136491c2d78e0d0015426e3a8909b127d3fce37a901709ca3fca8fcc671006a010437a901709ca1d4449f8e1f037601943a385e915223b1c84dd09b171247367fe836300153b1e02092470f523c8c3978ec6a13716bca724ff3a4b61a7434d95850422083c2268ff31ffb24bca1896189fe7137cb0d800b0b5e154a7efc92f11b250c47074e1f8082387c7e7c33701962b4270fc1bb00821a5c0f1833513b91a5e03286f500b6111496294f70e5e1ea20ddc041037613963d986968377156c0208e1f149213943388751127e2e245cb8a1f04da06ec136805701e203ec0db959d2422496c7e6c36128f6003c7c4c00b002d387e2ad804109ca19c43a8893f1712387c9698f530762546452f4f53ac3a28ea0dbc0fb0e9206da70fc26d037603ec0db41bb9d72156c37a95f30b2a1d1c2f584450d3e07a40dd9349238215620ddd5f30bd217ac92892470b5e002c0dd44e59d72010437a866d09ca3afc70f925b0d3a1a6c29f9247289a4c0a75fceb90082165475f8d53888a4c1a272c66d1d7201042728d531d7e03c407d8ad09d7f1cbc33680351d72019402086f52be616543a385eb0bd2111434f8b79248e3c8c7634e1f8e9217ac0b2952c9aa709b4a968eb90dea16542618e6b293930267ad8b5321562c9c98e4b798f464d242ac484390862ab2574cf53086d24d6abe91e29107220c812484f8e863fca422c0d300dd1fb62c287828fbb0d4418982631aa51a5e97692488a3b17ac0f58b788a2b0c4467c43e389ba137c9bc43d383d604d2180c5750ee10be65e78b0f028e0be20a4c7431945010642780410b02498c0a4872700ca135c1f1866d25a105262c0851c808301041f1866d147a0f4c2cb830114c229a42e38a73134627bc52583b1198e1d4449f8947179e376465791851fbe081c65c8149143604fc70f4149860201045308a690b8e0f8c3368a3d14e6292c1e9884f0ea224fc5e78caf0b2e251c6ec8fdf198e081c4d189ef230a1f9c4118cb9101e219c0c7852704fa1a5c0a48a2d0fba49949da43e380820c0453983d3109e19c41fc8a070b2e298453485c713de0b343a9893f128a24f44a38949179e2b7c6148b771bb21f5c6c883e309c6135c2c0850f24c602541889385127642f42e080b5045206640ca85fd0c4e43ac2468fcf07690f8e180804114c229a42e38a73140e0b3442786710ea624fc5e78d911496145451694c30fba4a5c9318a6f1f1a33bc1f186d3098610b424147dd909e010460487dc8a2b01041808a7307a6213c3388a07059a1d4c4a38dd90b2e292c8c28a6114d2171c49f8bcf1b22216c3b689a313de1a5c50d943919ee11a41d582730a2a19cc422951b069a24d228aca7314c2281c2e38a1b19ee50e423482cd0ea624fc42d8bcf134627bc53787ed0d8e14543f34845ab92503234bc84f07a60ce45748ab70a7e150434b86d51089324e131831f162a04fcb1a484f8082213c336830114c229d453485c714e61d4449f8bcf1b222e241e985971d7e324c5168b970ab658a2649c041060229841e98597109e19b451e8a730ea224fc53a8a690b8e2f3c6c8893d1852251456f885b17122f144d189ef1926286cadd832922b6517c87d923d1a353b6e39c909b0d3d324e2cb866d1d7e135c968855b266e05ac6494ebf94e629d452585711ae5388e76d8ebe909f0c0433883f90082281c53a83d30b2e298453485c714e6268c4f792bb28de23b449f8945179e2b7c390d0ab0d2735cc2ba85770b822abc45d84bb091a5782348c13f0f8d16e635f945289cb0594094812524610f4e020830114c229a42e386910d260f4c6048a2d062229cc2728a1b2b76098c3a9908b127e02545e78d9123c63e22272c0410602298453486910d260f4c604831114e6268c4f78f8d067e0d04369931700ca139426b8c8123c6103ca488299124e48040878751059e25144a48adf0fae0ddc1b88229057205b48c18b2089cb1a4c3488f8d00820c045308a6907a6302436980650f061cbc241842d08ae4a5c5378a2d14e6292c2dc83e394961d444a28adf127e29842e389a313de19b4503881727ee1c842b98fe719721394a1d813b1fc2231c42783e3151113961d584e5111a099c5564c0994e616042c28f8d1f110f4e349869100820c045348c090d221a4c19e833b156e2b4c9ac86d300ca0ce41e94c09a6b21b4c19e833b262e2adc569892728a629cc19c95bb18111a4e348869324c61f76020830114c229a42e38a730ab6160455b8a4b03ee1d4449f8bcf1f121f746778e230e431d444a38dd9128a2b7c4d189ef07f219b450393f70e42551a7c4ca4b145a530450d47dd94e607dc516876d14d21f74711d62f0ce11f76525875112921f5c4a38dd9127e156c53085c7134627bc1fc866d140e0b34aa9855b0fba461418b85c306e2122c1a78a988fbb2f3c2ad87eb123a) (ReplayFast.packedGroup 6 0x17dc394841706ca002a20bc4d700ca3bbc22584170ab202242864d1b80821ecc09881b70dea1394336896b0b2e16bc3d1962b0ea224fc4a2893d128e2f145c4885b15be30a46ec8f5b1c3e309c17d88f711e6239c46f8877125e0f7c161832900a6456c2e390fb0c560a240888d1a9c3f4cdc2a081e3238525ae1ae8dd289cb04c426b81b700820e147a484e5127e4cdc9c4885b184e0bec2d7962b11e6237c46d892f065225aa3c4cb790b5a097a34bc05700b2354a098c7890cda010437a81310d2e46f46938d99956e16146c3c25d170f097c39c469780821bd409886970f1219b40db8751127e24f45c48c2903ce2de42cb85ad0b5e151cb1595e70ab60bec7fe800b04b61ce476d825f03ba015c6a94b798dea1e9a098c6970f1219b40db80410f661d4449f893d128e2f145c4885b185237640f38131248e165c7ad90fb007e151caf395c728660c643b986b30ae228341618b1515572aac881454794ce3cd452442fb8bd2113417d4131808204c41b2962a826301043d186970f6604c43a8893f17120d8c70f41318ea224fc5c486f50ab63ae409885f70e524c1498184df088a151c34e805b0e92454234bc7890cda010437a86970f662de43d68d871a4d2de63d986f506be0d84b158751127a30a47e746978f1219b40db80410dea1a5c3a8893d18521ea437a835f06c258ac7e746978dea1d4449f8b791b323a5471586970196470c0f492470b5a16bc613800f170e3792715c6f51d2a156c77d8c2303d2491c2d685af001e36760058e2a9b330d7c1b087a32c5636646ce8605125e2e1ea188b869b3b156c77d8e2b09be09ec6ce874c9c572e1c4974d9d8e8e034c71a8af0970f48544794b798dea405c0f18aa90d3a1a7c225842306be0d84844800b1bca50c490a4789836e01041c2893f1712216c7158789156e349a3c4c1b7070a24fc5c4885b1c561e249d580410dea2de48de87a70f5216bcb1591cc96f301040db86710f122de41c2893f1712216c71580652bb2016c9d586f50e622e1c7fe962b0b5e324e1b29246970f03743c784df01922a442ab85530b2e16bc3d1800b170e1a648674b879e920e1449f8c590446251c6ec8f5b128a2b7c42d8bcf0ce6149c34e824f0b8a05b45c395c72bea189c31584970dde0f944918bb7107633341338c9314be2924502953b2b59324eae3886710b62e24a1983190ee64d143598c9314192e1e7a48385127e2e2462c89471bb23d6c42d8bcf2bce299c52f8a4914562814a9d8a191cee58541318c7296f306dc3c48385127e2e2442d8e2b00821bd40988b79170e03c407c8ebf0f5104c62f5869d0d3604c46ce4b87808206dc3c4855b070a24fc5c4885b1c564eac39484df16f203c407c8ebf248e14fc5c38f0a9d7f156c9d58385127e2e2439484df0dea4c0c34e8b878e92024a5bcc7891d7e19c23c4c1b7070a24fc5c4885b1c5619c4032804116f21eccae48ab70f112de60db8385127e2e2442d8e2b00821bd45bc86970196373c02090f521a6309c2d785ad1e921bd45c387a30622470c0f4800f2112421c46f896b80a625aa8e1c69d0e920c3a87ad62b06c227825c3c0410dea434c2d685af184e1e8c61181e9001e37945c3908896f3010437a8efb1b9e010437a90f500ae1114a2995f30d3e1d1c3a48b7929b543d602090d30f4614fcace87491e15434e0208ff386ba491a715c0410dea405c2728e2b0f6646f43d387a90b5e3fcc29f8d269fe743d4844800f00164c24943896d11bd38ae02084e50dea405c0b383451c5646f43d387a90b5e54e40078f2180163ff2715c0411d7213941a286f5202e059c9c681dd1c3e16b42d78de5001e55e270fc7d3248e3ff4a728ef689cb010437a81e30d3a1a7c1ae84239c66491a0dbc1b709ae108c76f86c10b06029c79094aa884706dc03284230ea21394559c0551c551396336806509ae01042728059088a15fc34b893489cb135c02d92d102d61bd480b893f1712135c272855b2c5e08445548ab30d3e1ca43a48547176b02940494423836e19c48d4842316eb3c8402d4423808213940db867100ca1d444a38dd9128a2b7c49f8b8923521bd40fb901708462dd42ad8bb50f521e9c8de94cf0b5e387a5bad1a907f2135c27286f50a1e103c5ba957d0b2e11347ad892f10ee239c46f85c70d252ed62ad872f00821bd480b806509ca2ed492892470b5e26ac70fc53f0bd2563c0058728976b156c33884d700821e8c8fa85f70e5202942868271010e0d8c20b8eef00151ca6b0c892e88470d74a3441bb8016003c70f41b78082139437a81bb0e4e1d4449e8c29127e2e245e786bf0d823b7c39486a5084619b45da81b72c2e1dcc1888ff3002a09bc0a885eb07e63bbc3d487a70b5e01a4adf4ff39fe61ea43d393030b5e020c07e854d01921a8c2f48ffc9fe702847f984dd1ff93fce050957d089a3ff20f3ca3b139a58720dbc6c11dbe1c9c37a81b70f521e9c8de85af0a7e1a8c0f39302976b19b437a826d019651a45da921103d63f3e1b087a7237a165ca80800b1c3f1f4400b8f3511ed108e02084e50dea06ec39386bf0d821ca43388e1f1f9e3fcc00a83d1006a14842118f230f4d426e3d491bd28993fce01a85211fe617a422686a326061ea27f9c3d11fbe108c26f8a9107ed3f3e37a8ec78ab6470a70fcfcf1dbd354e6a9805a929b)))) (q (q (ReplayFast.packedGroup 6 0x51b276dca25143a515c6514d99956e1b546cc4ec78dba1c0c3e8800d0016003c47b8df311bd2aae02082f9011e33ec3a8893f026250843df855b156e07dc9f88d871555364652c8be71465361e3df8ab727e224f48de87a7248e1c0c6c384c710a6098c8f34d878b0e16146a9c3651a5755440078d2a9557288c4bf8a091396289c50e93f3143d1efe3d387151a4d13968de8aaa811f04c4a1087bf05f201040478a5f14561d4449f885b09ca19b4502896d237a28641358aab0b5e4f546f24aab8f4e491c390c70306ca3792272c1312842023c52f804105f21d4449f8bcf1b22251456f8a6709ae28ec5f386dd1d8e4b420dbc85b04c60b0c189888d247a493a047c751011e19b41fc81b70b2e04c4a10893f128a251c5e78b8909c9023e26b813128421d4449f8bcf17122cbc2ad92d1011e36443528ce1144506de02081310e421d443369421127e25245e78b890fae2cbc2ad8aab13fa288c16681b721252aae26b8c811b22354c287472189ae1d4449f8b89165e156c2a88fad25a10be6098942100821ecc17c85970e421d4449f8945127a251c5e78b8915be30a46ec8c111eb6267c5338a5f145629b452484c92a7646146c388530a3219b413383e5140a1f0c40b87e68e43010417c87a30b5e16b42cb81310f661c9c032942109ae1d4449f8947171237643908a6d155635cc135855b0e9a143caa7839d2af92aae5158a5f13d6267c42d8bcf1432098c161831312da3304363888d0516281409f84d3126e19b43e18aab0d521f9a390c4d705f2165c098872700ca5084597855b25a20fe43368751127e25144a38bcf09cb2b7c6ec8f5b09ca263c52c8a2314b63384349c6af0d2513967ad8edb09ca298c4cb872114013b6e4bf8a250e4227d275fc7c711190be609880410f66508417c87bf8ea224fc4a2893d179e2d845c48adf185230444cf89eb14ce297c5158a6d149213244298b2704ce361c3368a0527ee205c3df4d8794ce29242648b2714be33bc4f5899f1476585c1ef8be707621aac31582352b322ac2608cb2f2b8e50cca9284e58d4e338217cc4e505f201043938065156632042078c1101a9139609880410f6650842ad84e50ea224fc4a2893d17122b7c6148b2f133e27ac5338a5f145629b452490d909920ec41d58853164e28ec133866d199a28149fb8a8889cb04c402087b30ab60be43a8893f17122cbc533894515be4cdc0fb9421248e0d34272893f17122cbc5368a2b14be27ac4cf894515be19b45028d73270a4fdc2cf83172aa62ac2272ca671712156c3388f5307be456431542f980821ecc39380650e6204c4a108751127e2f3c5c4885b09ca361c75f899f13d6297c5158a1914da29244b68cef05f228143368a3a9d7f2cbcae3943319c21a9c50a92211489387e5158a191b3b0c4c161826327d9361e64091e31aa75244608c103248d1396433885b17122f3c1a2855b165e267c4f58a5f14562864536831312da330413186c7140a04dc3368f5327e6292499b8221038e0bac0dbc34d248d04c602081310e4e139473586f50d7a1a940db8c110ea224fc5c487a70b5a16bc6a98c27001e3794844800d286226026a9c5af0b5a156c29f87a915fe0d7ca808d9c982304c476f84e50196010437a86c10d7a1a940db84d70b064e2c54885570b5e309c2268d1b1822379268dc35f1d2a01b2272c1311dbe037402086f50e4e1af435281b70ea224fc5c491bd0f4e165c2d78aab0cda324c67084e49927288c51285c724852aae3a8893f127a251c5e7885b185237647ad88e7133e299c52f8a2b1476286495f85c71a22395c16182632686134c09f83af1549239e49f8b8919c224fc5c48a8d141113966fd8de48733002c98490892aee421a0d5c4d70aa652442874131826206dc02086f5035633ec1cc84e50cda2aac17d87a70b2e16bc613962b0ea223dc45b88f311ce237c43b892f127e24f44a382c30652014c2e38bcf10b630a46ec828921164d0c27b90fb027e24dc5524aab8dea4cdc2bf878904ba1ce21ccc041036e04c40d5839919260bec2d7962b0b5a165c34b86f5155619b4ac0962b02ce0d1417d806d1a363b6c6a94d1b868a1bd4a9c87a8955719c412f87510e7224fc49e8947178a096c5c4885b185237646f28f5b1555324e2d7962b0b5a1a5c37a8581266e38d43368d86873301045bc81ab826201940db80410dea1ecc3978d1b068a387c33883990b2e16b42d787a32c561d4449f893d128e2f145c4885b185237647ad8c9305f64b140d58aab1bc906ae26b806d0356016c05185098a4a14220d5c7311d7e07740d54aab80164c2484488f711be21dc1618b1521f6456c5554c938b5e16b42ad93370a7e563c8a843999a361cbc09884d700ca010437a83990fa6154c9628e2a8733346c70f80410f661cbc09886f50ab64cdc80b90f519260e62644cc89127d0e663a8893f17124544777925b07320fca8a8c00b001e1ca287ac041219f0d8c6e94e1f80821ecc0db8d1b068a04c437a866d1c3e16b42d7962b02ce38d417d95811f9f46a40368ebf00b63b6e06480a328f13afe0ee938c9c6b16bc2d693370a7e26acac785e92b01387e09891a91a36135c03280410dea387c3e985531c5750f4a4891e29c3f01049238131266e01043d981b71a360d1433686f5202e059c9c681dd0ab60e1449f8b890e5e) (ReplayFast.packedGroup 6 0x2fcc59086e30dc24c040c789e725650756047804114d61bd40ea8b790f52023c02083631cbd0756020808f14d61bd426b8a6514ba171c3938065168e241c0ea85af0f46397cb1584170ce246a43498ab316ea329cac7806d0a7e103a349c7270b5e58ac37a834502ce38d417d8fce882f1cc43368a3907be2c840b6824f03ba4cdc60441d58082491c0478a7114d61c9c0208a5d168e241c032872f0dea299434993370bee405c49681d50ce2105c1b283632109075653585f7266e405c496806509ae171c3368a3907be37cc590823503aa336e0528c9e8d270bec962869283ab28a450b8263069a266c2ad9337297221ac0fb8955023221540ea84d324fd2d1e39380650e5e28a45388b8910b62e5c2ad82fb258a2d1c2d7962b125a3024501896d081e285a604c72700ca592a5a3c2fb00ca1bd4349ce2b19010d1e2ad92d085f30b1c4d6413193be4f444e7408f80820d1c047813104da47d42d685af05270d7499541318082023c098869323ea0be4336829291ab003400788de852750842cb88d5052635cc2ad935091ab3d243a889471bb23d6c49e8c29128a2b7c5ca893f10b62d845e7942114b6298c50a8997148a28040a2918509922d2c47d8b271eb20eac5a342f980820d1c34991f50ea2251456f85af0b5a165c04781310ce20be47638d9926a10a4e46a8a5f070a24f4614894515be2e5449f885b16c22f3c7a488d52996267c4f58a6714922864502953b075613241498b27013a25ca603d351156e1b5419d8d208d2701048fa85af0b5a0d1c67d808f0d2639ac6f2469382620d1c67d8c090cda138c1c2893f127a30a41fc91f50b2e388c4a38dd9128a2b7c5c4942119b6301c4c789db0d25301e1c289471bb224f4614893f1712301c65051f580823fcc0474c0980820d1c0478c090b5a43662d78c9386ba09cc9954c0980820d1c67d8751128a2b7c047813121b230245338a5f192628ea604c94515be24fc5c4804109ae023c098942119b647d45198c0917cd47d649f80411812429a86cc751128a2b7c52d8a63146e324e6f98c098dba2b1a1a3c08f0262508402085270f66324c2cb85ad0b5e1e8c1a3826d1b0e1d4449f8945127a251c5e78b8912262b7c6148dd91eb643641fc866d181247d44cf8a6714be2924a9d8a05230a13249fb8b271eea2ac28fad1dd131e29644fe8a412a9250cc9fb84c9258e16ec3ba8771164e11841048ab0a3bb32846ab8cfd0d4e323c0108467062203a410283071972071c455868323ba1a1a604c751128e376449e8c29128a2b7c49f8b61179e508452d8a6314da29145008aab112613241668c091a59436686c8670a39b421c51950d984da3c526c3c26d00821e8c2d785ad0e4e019439784d70e9a553c1ce800f139a4b44241866d16ea4a840ed9254939b1504a1a43478082324c2cb87b3026250841a38751127e251449e8947179e2d8442d8adf185237647ad82f907f219b47a4854711aa267c5338a5f14922864a9d8a052996132414986c7164e13a498e48d58ea224fc5c48bcf1b0e1d4449f943311a9151e5368a151556485217cc751127a30a449f8b8922f20be44e690870a8e523c35383b1151a28321a3c04119261e8c2cb87b30e4e0194397808f026250842718751127e251449e8947179e2e2442d8adf1852376486c83f90cda0d1c7114c0797122f3ca108cdb288a33f4603846701d22e2467e8bcf191e0814a228f5b29790d1e1fc84e30b2e0d1c4c789db14b2297c349ca110d262a328e1c3e50f850d1e7a48597068e267c4f58a19140a524c3638cf7287e1aa487583b5112e011c8acc327126e0a421a3c27319fa323c6508311026e156c184854d0196120c1a3805a9c473d245e7942114b6298c5368a1513c6265c5009445215622640a290eb0d62388a86cc67104e606ca777d1e3134e0a940aa93369b0f323c98d949e99270104047871d158d2aaea928a6c85f3508446a82f914da485450a48d594be485450842f997122f3c650899f13d6292451d961714321aac9f9408f80820be4047813111aa19b455585970b5a16bc3a8893f10b633eca1090d91dde3d246c38751128e37647ad893d1852251456f893f179e5084511897f144a289c50f9457192627d48c28cef164e1aac9fb8ab0a1b31d4449f885b19f650842ad8ab727e23d2486c8d87a2b2098c6c393451481361e7a48d86a2b3422487ac3630449361e13193451b0d43667a48751128e37647ad893d1852251456f8b95127e2f3ca108a2312fe2894a8b8a1f28ae27d48c283b307562c9c4b94d8792da27e2555c04105f2023c46a81310f7e2adc9f881f70cda33ec3a894210f4e491c36e834d1b0e3d243a889490fae24f4614894515be24fc5b0897f144a272c5138a1f28ae27d48e78b2727ee420481548d580820be40478cfb0ea224f4614894515be04c4a1085270ce22aac2cb85ad0b5e404c7638d991db63bbc86c88d5210f296479a8a4091ab1d4449e8c291db6436484388d4a1b328bc505908f899238a2843c751128e37647ad893f179e1db401f8d270d4a2f342fc8caf01ba119c506857d0d8e423a777cd2726ce498a46ac751127a30a476d89471bb23d6c49f885b16c23bbc4c18a2f14164b4c46a8cc09ddf1d4449e8c29128e37647ad893f179e43ec01f8d270d4a2f3468885f9195e03741d78a0d0d8e)) (q (ReplayFast.packedGroup 6 0x1d34a828e2d29e1181e39887270cbe1784303933303ea535c64f41ed89ae197c2ee86f50d761ca430d87ad171a47aa0ddc08f008207b462c85970b5a16bc1498751127a30a40dd8cd3192506ee32f86bb08462a9c0dd4293808216bc2d683470cbe4b5c26b8a7d19a60a4c2a78c130a4a3c0a149c0410e920a4a669c041068e4b5c39387a31956153a1a3c6cd068d316686981ec93ab0d84035854789be49121a3c7b31fd1082e2ee925a83db023c32f80410416165c2d685af03da1b343d98d271a422adc2c2821704be1d4439c8945127a2b7c61489d483db0104105808f0cbe16bc2d685970cc24b5c0f683470ea224f4614942d0d2e151a3c4c7032ba5151e3a889471bb2251456f893f1712151c66983632786513479045479e9231642a346978bba1bd435d86970f1256d21a3c5af0b5a165c53e83471bca0d8c71149d58dba1c0c00587d1001a003c88588f6868f1d4449f8b8909ae16b41fa834725a22acc5c6855b0a7e304c30d877513aa1d242f083111b4e586253ec4d70bba1bd492041ed8082082c047865f0b5e16b42cb866125ae1c9c38e87a303da388c53e8751127e25144a38b8915be376401f8cd30a8d353e5218b0b2c41334e0f3826b057605b40338185291a35342e28d4f19a631726a7d4232c423f5431545478ea224f4614893f1712079c76d8945114a04c456f91792bce239c18c85470cea31746a78f350dc61b840db8a0c9c47267c4f58a67145629b45028a3b1bca173c11183df059a1d6c49f8945127a2b7c884862b0dc205b40db82bb04d6286253ec0410416023c32f8751127e2e2426b92d70cc21c9c38e81ed068e4b446a68e230bbe17842928a7d00d90d1e3a8893f1712135c1a395e683db16bc2d685dd0d3a1a6c897844d0a9214fc96887511fbe24fc0058b8903ba57cc0f689ae8417023c32f92d70082082c36687b316ea349c6908ae5156e16142c382170436097c30d87390e8e177c38192471a5611448cf420b8082082c92345478ea2251456f893f1712151c7e795e691cb23946404b8d82c24cdc968420b8082023c1058b8c9c6b03bc1a44b8da5ae197c3a8894515be1ca41b283631719361e2398558971b46f43d3800b0fa2003400786dd12362fcc47b472fa1120c7c98447298dea1aec6c3420b869a023c32f866125ae0104393871d171a1d4449f894512922d845c488a515be1f5c0f38d870e52267c4f58a67145629b45248a050b9e0b349fb836506c6379424283df239e44645448aaf04aa073465681ff062a082a394c729069a2e34020808f25ae1c9c38e865f1b0e38d43a8893f1712251456f88671f322aacae381e7069a4b5c135872f06221dcc76387470aa602dc17786791f9f2fcc2b88a429f331d4449f8b8925ae1dd4188872f86ca09ac3978ec78e9a186c26e84df02b23ff2397c7470c0e475c2a94729869a2e340208e3506c6023c32f8041171a1d4449f8b890e3a1cbc393855b25ae0d941358ec70e9a186c26e84df02b21ca2763c55b0bbe178430383f322a254b48bb84b09c6b023c3a8893f0cc24b5c7a494510ab6571c71a8571141938d64338ad910ca1d1c8184b8d869a023c32f866125ae38ac99b8b8d1456281451d82cd0eb6251c4a48b770fae2c7c0188a1906e202d40b0826b2b9d2e3604792d71c564cdc2ad87271c6a51440b08b8d2a7138d604792d71c561c9c38e8d871922388a715cc8123c6040ca484e238e4e156c99b95e70eea0584188861b271a17840fa4d878bba51cc34e81979372186a047c041032e301c0474ca786be0892349cab70daa49b2047c08f0082065c6538e5f084629ac1af82230b5e16b42cb8a7114ca29742e389e70a4e1a4c1368b791c46361c1494e23919e279c4cd8a47099215c498d8ac90a32255451c8e3b0cda460c647813b14051a4e5388a5d14d61a9c5328a17187e2a34abd89551c76362c8b686931405108e21187271cd5108e0f4870306be468c211869e984f397c381835f1f32309c6ccc27b1399329e0208ff3032d2de65e78b89122647725adc44b16622d6c5484197811e01040cb8b79248e089472f4b79811e01045bc81969813091499c853f11852de63d9841696eb1ecc5bc4b319dbe496a0eac417248d065e0478a2914e20c645328a5d0b8e266c02081d5148e15c43ba8955129e256471d8e39185a362c6ec8893032e497c26483b10756214c5938267199a22ec20b8b30832f29c452385c714520c642b8877512aa38ec44989591bb2362c6168e39129e266c0cb925f09920ec41d58853164e099c66688bb166312ec92385970b75065e38e872714e2291c51483190ae21dd44aa8e3b12b61f5c5e289e713360d343d18b31147219b4501836506c642145ba960b032e323a5bad62b089652649828eb90aa12cc62e385710eea255471d8893129e2cfc71c83b1161e2cc427584f10d661d0c26682ed05d6037c0898aa4968f1c0c3d4441786ca0d8c8de908483ab07540478a7114ba28a418c8cfd12aa38ec4ac8dd91b162174ab483a10d4e19cc26b8a650082105c92385970b5a16bc72f82230d26280c4b68a17156609ac3a68d852a9e03541ce85bd0ab6155a349c99b031e19b451c83df074a2c849808cce882f07540478a7114ba28a418c8cfd12aa38ec4ad87d71b1629941a6841714060b2c849441794e21a9c3368a3907be) (q (ReplayFast.packedGroup 6 0x171c900d20114ea413450d5201a13e098c9009214a13f427c50c41a99d724c8c13582a3054203e405585950022004c23e847902ca2c645cc81a9049210941b3807307ed396672c8a1ea46345e453a5215a84e35a2900d6372bcd47e62ad875d0ece0b5416b91dd8472530c8d38a1f1cbb16846b44e599492427c5254c81944a299c84f8a6891b7292452591dd13f11efe24084790e791d7604783550e2a135c72c85810eba142c640850701da019436495f88e2b023c32e87150cd6023a38ad1f906aa023c72e89090f621eac126866916ea1c5457287bf1a4216142c3831111b5362600984df1c5a156246dd42123ce0d949e1944d1a564c2400580170e964aa413188df11ee236c15e8d889cbb023c32e8e5ca3f73ce43f68f8ca11f288c5088a612326290272ec08f0cd647e40478355211e28945218a6914b227fc50982630cd228d4afa8313057e21746c485c51cba1af43ee5127a24e13aa847c08f0cd2423a733c5c71ccd423e04783550f6e47e4af785c72986423c11c855b28ae287446183df0b4213146f5508fa98608e450f908f143947e6047835523eb1edc9f88ab726d147ae9b38786a34f08e45044e6784c6399a8cfca2b149229d450c9179aaba410a8aac16127ce4c8430d4e4d80d601bc0368d2a9a070b549544a9b876228f24dac215042e0a9a46ac00b11a918c609b8d0286ab023c3358355186e26d4512863109ae469a318c9b514ce45545128a13063e098c047865d14b219a451a8a43076219ac31889fe936b0d540478c370cd62a6c4da84d709ca530a4dac08f0cba0d5461b8a9b14c2171c5168669147a19ac5038a4b282626d48cf8a1a95370d540478c370cd619743348a9b1456267c4f58a3b14be28142e38e4d284e0f7c8eb8a192926098c6c084d307be00c4162929511f220b442c889f1b42067c7bd831d080e119496c4e4d95362924047865d14be171c3348a3b14560d5433584c9136a2864a49826322f12a6e1aa808f186e19ac32e8a9b295a135c335865d0cd2171c8d3897f139627d450e8e2507be16844bb84e5141252dc94a914b11f23a1c72651dd8b42443a8ebc4d709c9469e2728238a2ab0d54047866b136b0b5427284df09ba45544da519f84c605148bcc85311f22c3a8aad181205f048c0164a9b811e19741aa8c3715361c9c38e902f144650cc84fc5a11ed540be334866b213e08e427287470d3a40bc58c4a9b9536023c1aa8c370cd619a484f8239011e19a486dc51f17b130ce1ef8c32a13f287c50e95c7211d139616a84e49537023c32e8669131e28cc4ed8a232866168484388cf185a2e2447689631d0e427a272c5b504d64aa21c4cfe32acd0d56272808f0cba0d545128a5914d2298ca218a6686ab1394047865d284219ac3348389145629d44cf89eb1476297c50294a1284e0f7c5f3910915be216444f896500621e742029097069a0d541d78b9921b628621c4c4e5011e1974a10866b0cd22a6c1c48a6f145a281ca6182d504d6102443d890728be0b2c8aa9092a22309ac204890717aa517a1c4c08f0cd2197433584e515365084293838922f2289c2d090ed0b420f7c50089e3132e444494a83af11f2253c85595af06462fd465c89631b164bdc3de51798a4e023c334865d09ca2a6ca10838922ef1b7c71243898b420e22712ce2517cd45560b6834d22a92a6e5308a5b0b422a6a869c6a707624c6c5428f10a11f16845645057a456286a818ca370dbe28f27f9d35b14c13cc652286df1495139604787b50f5646f43d387030e2a019427284d71c5615fc2c18d5289cb023c3da87a70e061b748de87ab0cba19a42728365289a4f0c3e8800b11ee237c48d8f31002d3fa626b85811d191fb636b87ec9fbf09ac15d4fcf84ce460a7cccab70a861b2caba4f79962621e2790c34d0f5d3c662b88f189de71b640ab861a9d8f27fc50085cf13f2423c4f94e2d895211425d2cba50f15388e716950500ae1142705c15f29f9369e19f962e9a0f0d8c3d74cd386ca1eba223c0730026111c06a85589957086c077805a993f42246609308970f119ca994a7d9422171c50949af84c64d124afcab70efe58ba4a1cb611a0d1ca63858ef28e43524464f454f80163f7a211d12f12be01b21a3c583266e1b14804820f0d390a4e225894283ab1c843d541bb8632288a090c4dd2b55023e020808f25ae197c0dd8a65147204841a38a7103aa165c72f829306be108c5238f350ae232ac2a78e0b119d07560208ff3024306ec047865f008207542d68e5f0e06048436687b31a4e348455b8585042e2e1a090c08f0376299402081d51cbe1c0c96b812103db105c3d4412194e2197c2cb8a29147204845238f350ae23de446741218f461cc4393865f14720f7c72f87030b2e28a4330852709ae29f453585cf03da05b43158907121a243c56f8d8b10ce221c6ec8ca321f63f243a1831913ce266ca538e870d5e32e44078aad03a24ed409041ed849e50bc6a689ae83ab06ec02081d515ca1ca20eac1bb008207540dd80410e5206ec532808f0e4e082c53585cf090a07b45388a29148e15c45cb89551b16197c51c86611406279c4cd905718b30f7c8d341ed808207b4553c7b319f507b60dd804103da1ca6303924706ca4212303c363248d07b602091bd008206ec04792d700ea01cc0f684d7248e38ac2c1857f0c0e) (ReplayFast.packedGroup 6 0x4cea45ec2631179488e161922289cf01542734d1b8e1a346a892c5d322494b1613193fa8bef17dc3e95237820e54027ddc4cb1f75476e2ed9236a36f135c9874463858e118a792c5eb1e493bce2f08ef2a32b1604b2250e389560fc2831c07525bd411622d91da98bf176c62f47a58f4a4eba80fc26d25b532161c78c848093087c0244fa584c635ae2b891951795315603e837692671b0c822484389923d649a1813f12fa011c65c88b310851f760d4875d126631545ba86bd0fba25fc4e58a251452287ca2b8a09145a315c2d082c3127e24f44a38bcf16c2216c5ab8c291bb214648c289af1ad63e3e13291829ad7272c4bf86730eda46dc51185dd208a185409b83a10512438c46649af86a61bac3cd47dd835224cc62a8b750d7a1d7429388131ad6418c1618755127e2f1442d8cc1026e1f7416189ae8fbb17143ee8a690b8e185c5304d6b941a292c7c78c569027266c5328a47142e29ccae184c904c60c4c1a88f4512c625844b3885510ce37642e885d329b246144094c55926606a462a8a251452289c5048c57127a2d5c7f18a2d0f662b943d38d0d0e064c2a62ac9331ad63e9480f92b31436415c62a52bb84ae0dca959cae523ce343280fcfa505861d5449e8b57203e06a43ae8263268a53142e294210f6631127d2c1a914ca285c53584c904c6173c44689611f4a51c45394fa58352105e3d984171a1935ae49981a9148e283462b893d16ae35ac52583512a5d35ae1899385069a3432499c1a91ad624cc95983511f4a29c450c8f8718ad3e963c785712bce427c7b589551f4a570a959ca4714920c6494fc3512709082e35d820aa36f3d64af14c89a32a579a499c1a9209a35ac49986f51912291c52483191e433c849c24d6b9452287cade95c728ae35ac50449339266322689a8a17143229ec2b88c889267291c524898713a6283452294590586315c8db8319270a098c49f89490d5a1abc1a78b8910b622343eb832309a60ddc5579069126544d61318c95062644d45385297abbe410c50552879d16282a92dc5dd0d86185492d8616a3bb17743618b810c2d3a36a10888c9213057c95441b98efa3b947c641a9921206a43db91f50372230c2ad92af23b906e60d487b70eba1d940dc824d8f6e3ce43668c450f06177c55b821b042e3994a05873c837324240d487b70eba1d9c15e92af23ea06e42ad8587156e2f343c28311042e1cd42518713049a092c15d82610472287c81d8a0898c7085c1e8c73d0946097a0dcc7b70f063a343c38bcd0da6137407787670eca0f442aa839b0a3e318c252849d03721092484c1a912121ec43d5824d0eba2dd48fa91bd0ece0af48f393c306ca513400593090fa2014c00b84c90136246c18985cf051649fe7148858a49f216455d4c458fda1b34622504d9496286c53a904d1459390670c896312c2171471c8855171232de65b8adc9903057c67c4aa382b24a7a20ec47d0c29075662e8e408353493c20e8a490992299c4cf8a2b035217bc2938a1904c6075453a94272aba3d144b189610c42215443385730ba2174c40994c683ab107457987b50e02075220ecaa3083a320293bc2d50a3e1daa932c1591605496ea699255ab2626e43504aa39546493e16a826b1cea0bbc817d02f0aa52a8e20e8aa31cbb287cae38a2d1cba2822551c41d03521d74900438992aa253c5ab838928262a8c5375201a9fe15c492792010bba1aec39f8615074238f2927c5712bce48044a785cf16ae559c537524588da2fd2921c5dd1a99490613b80169c7b38f4af340ff81fa03fc04148c58ab6231220ecaf30f6a1c0c38087ab26161ed43d58af30e021c0c3ae87d5289a4f0c1b291e70016098c20e5039a072284a8fcc55b207540e651a89ff0992009e1628026a067362c8a58b21026e49da817c5591d7211cc99192eb0b293d7673a85529cb338e497c4e3587562a2a0d4c1a90f6a46f457981d503521ed43ae876705aa06a43da87ab237a2bcc36e8c37182250841a689551c7238d497c91e69c6b253c59f8957122e287c5068cab298e38a421680b7098e1562655ca4115f229123e2cb9712b61f5c85441a98f8a06a46408cab1456292452f8a75284e171c2648f4512c23d7416a8a1899570b54655857105ae08e48fc91a68f8b1f14640cc5d19011f1671a87c51456292452f8a75284e28642e384c911b73d147ae89608f8b38d429387c511b532ae46d8a1f14822834131831906a2171c5fa896312c2215443384c72065236e5168a4b14c2504c50d82630ae2325c2e391948f8b1f142b8908f0b8e48048fc8a088f8b287c5208e59063216842bb857511b50bbe05582a3054a518465541cb87ce1f143e188150fce02f418a82ef03961fca46dcf730d66261c4e98047117e1fac4268cb9101e292c2d08f4512d21f5c4b38dd912c2219c4b18c2d06a240bc1fc88db031e17041b984bb00c2095a817d5a30e8640e271ac1a91cea09ac2a9874d01564f9c15195f102b638d273ac26b09be13748c0902f1ce902ae04480ed015506a60d4855b19012b76130874315ba0a8a8fcce5912fe272c5168a2b28ae288c2d0913f2bce1e4c4aa86eb185a56220d4d1f90352156c72c875d0ed60b5416b94c31cba469a0d4c55b1cb21d743b0851f248225fc4e58a2d1456288c2d0913f1ad206a4b2752418a3e156c72c81a9211e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x38d65fa8cbf069a1b742a38e95002d313e2f4904a8397498452541a98e9e01045d587b5237a06a42d794952112002c0e5866e83531ed45d587ab06c242240d48de496bb14641f287c3115e1f9c21b86ab0d012cb67988a45065232fc61d8cfc95bb16842b88c9712aa256471c8dd924be2e847ad8e3492bf214c7da894f24a51f766f2800b0fa219bc033800f001a0aec46f8877116e44fc5964715889a07ac03541cb801a014c5ae41a98f6a2eac3d58c3728f60d84a10800b0cde003c02988df123650c426486a71e2d047e2b88b611712313c92f40418352047c50b8a2914ca291c38a80412b86072c2e385cf0fba297453591dd14e1072e50b8a730082570c5328a4709920d4471b8f4512c2258c616851907aa259c6ec91851c72149c72e8a7103961b344af8521006a3a724afd1fb12be057c0dc878a83970f944338a470992279c4cd8a5d1eb2223413381ca8e2b06a408f8a17145229945238add0b8a171c2e78a5d14d6418453885710fba43446a68b970b2e13744aa8715125a38e40ac904724bd41863618b8123ba4b5c30d4add8352047c50b8add18b229c2814c26b1f4b2a8c9544c598f664fc455b91eb1a4d2b7608f81a9148e28a42648a1714ca266c3b68e5d0ae22e5c2cb859f12aa256438a8e391b163fdc6ec925f1a5a099c1d080951f4a297462c902f15b931661d089e71336291c16990291406316451c502f8bba4352814c2d30a4200d421584b30b852b761308add15464554a308349264603bc817949907353e962b88b9712b237644aa8e391eb20ec41d58ccd117647127c5cc1d0f2d3b1e244930e8fbb174c2e885c7063215c43ba895512b238e46168dd924be2e8479a85bb23a23e2a0d4c1a9023e1f7450488db035216b42d78ec7261130262d685af1fa24c223eec11f18121f72763c363173132de5b08b89196e223272ec5711b6138f63d193bf2ba536c66b28b96981306a46048db123ea3b1a6d8d48b1cf22e6450d8a190ae2427a604c1a90b5e16b46048d179fa2019c58c4c09a112479c5a347dd8352047c50687dd11b7522c73c8b98902705b468b47dd835216bc2d68fd10cdd07b670684e4823f047c53281ed0b9e29ac2e38a5d0b8a28a452387dd0b2e09f429388130b5a16bc72f870d11b628a46d88a7091b71b0c89795852756434449641ed823e291c51487dd0a4e09f440984c91f4a29c472f87030f6607b21c4cc09044907561898aba823f1f742cb852707121cfc3a088db1486264c51281d5062640a453495c51e8a466c4b18961185a219c28c82ed05d60e1c05e811f1ef9075646d8a43144a075453348db91b6171c13e8e3d1446093472e501993721a7271ec8db0b8e09f471e824d0f6e4abcaf74e3d84fa540c11c866b04fa423c90092309b631cfc13e85712bce38f48748955004238e46168db10a31236e46d85af0b5a40a43a0901888f71cec23d8734a0531ed42e2824d28421bd446186bd299e1ea280ccfd116bb32546f248db8b5e16b42e385c528b229043378b5d168d0e263ee83891486132451285972032236c53450198b5e16b43e88fd186c62d1a337c00b001e19ba5a3c7b5168d1da6005800f001a23da337c00d002d131633792ac87131f741c485970ed228ac1268a231fa2287c516919b0f6e272c4bf945701360b046b4855b11861e1c2628a2706221e4c617888312c64abc1a98e3b1c7227d47ba90289fa328ac2d685af21ea4c225aec6bb28e51da63ee8b5d07121da413e92311d8f08e46d5c7b7255d1da63ee8b5d071216b42d787b50ed209346d547698fba0e245ae87b50b5e16b42cb8dab0f6a098c1898fd10a3e396c3b4866b057a3b1c8e688cf10b62aea7e8c2630f6a19a43b382bd062613247c48ec713fa49fc8784ec78626098c675885923f209f43c188c30d4a32c47634ceb862633aa7c4c7b5255d36ae1318de5062640643818daa9ad709447e84b5d871229245ae824d8f6e1974126876496bb165c52087b70626098c16092af13f22d744b686a510c258443c143898eda0e2450f95c70f13165c6b443898712493c13185970a4e292c4e989871ed63d147b9835108d615dc4b08b8910ce2194857906087130e2413185ad0b5e1e242648d6a99d7098c55d47898f6a1bd43d486f51bf6426c9e18f888713098c3b6827d0f120e24608865d24011e262cb85ad0b5e1ed43c48ceb249f0c649274ceb8cba1d9c15e82632656261c4e98319255e404467589f9266315dc2ba9068a657134c1f28d8099d70c64430885b10ba376443d89550b820ddc54684b304a233aa3c4c2630eda30444aa894f12b6217442a87d7099209f418c8a4112da3b1c3da82d71dfa0d343c487a8a49f098c2648853249d4c8604e857309d91f7613e87dca503132c940530f803a4c3a983c4d7260d036e00880daa5eb041c97a4e23a7a6388a043c277010d4c767ad9614a503007494053179eb62ac2987cf5b26393e4e3728f92a6170b049e34637a40e18da983d51d0a0d2e3626b8b8ca607034ca0c501985824062749d2071d2521ae131886a81b74d3406d4c2f87ce30ba80ec01f2039344e1368d12a5eb01c49eb52ed80b24cc28cdc573233545c613691709a8309f46a04e2384e6388a1a3c5dd068d2d6e2d68b5a9f2301647c852eb8a0a57e296fc10729c94b6e2e793f68fdf15743f752d98ca6) (ReplayFast.packedGroup 6 0x6a63a78041035209b448481ed23ea09a45218a41148a29244798a4b1fc60b54204896084d31d3c020895f04d1206e79c901e84d306a48fa81ed099232ac48494210e9e010413682dd05aa427c16a85271322508413e881b1d3a15c478c877112aa38e45d0925f1a5a0eac04a89a7021e09a2655c909035247d40f694210e9e010413690d51b82290c4c389d31482292c7988a451492168465f86a71b6e258c4b085750aee38ec6c58b89122637cc3b9805119560c443f39429112a04dc86cc9e90bfd43563da8d369b8313240d482d923ea24240f69421255e1ed46e0909f94d2299c62e8cb712c2423e60e8bf49b83149c3a7804105ba06a448481ed23ea0b6495787b510362644a10827d1d3a15c43b889551c7638e469680951b8233c274ec4c9133e29d4a138a6d29423ed47f1896312c230b448985190d060f9408e826890372644264942104fa206c78f86a70d621acc2b885a1132e278c65b913f119e23ac4d7931d0a31206e264899f14ea509c4f58a6d294230bc3c98fb50d561aa44b1896112ce30b44898dd90a3246141f287e71972206c455811d19bd2646264942114c2297c7f985711d3a32fa3eed2330f5d07b63a78041035216e40f68add0f6a30dc8de85af203d16e613685eb03d6423ca0186f7001a034418685b9254107b60d489910e8e13944c881a9121217a43a391f50e9e010413687dd213e0d640f6509f95fe4d1c136800b0c0a112c84f942900921a7c17a8b98a13f2bfc00580d30e8e112c2ac84a1268e19ac84f8af10d1e1cdc0d28b18a13f034c13694ae95ff0d6c5cc47dd95fe249c036806b0fb930ae2648c2aa11f1be40f4940296bb2b74006947b16b926463a78041035209b48688c4f1321420632e90618f6a1f524eac5af13a93a6e3678e9a921324240d4504780aa05845824fcda542016c0658d129d3b32dc4b049098cba1d3c020826d05aa2a8c3b5851f12124a8c36783c51cc9396633282d9264d0f8e2ee86c329da093630d80650c2d06a60d48e9d07c6284c126926114cd1e2661d8c9687c71d3c02081a907c6093436e8e9d1cb23f3482385710f122b1a80fc0671cd93f3636e8bab0f6a2bcc8de85af1bc9396674e874f008206a41f1824d1f9a396436e92612456177435d820b19a2468c34d869d21122a0438a901f09be20427e6c74f008206a41f1824d0dba29d4a5085dd0d76082c8d1869b0d3a3f346f24e599436396483043a387464cb2830c9551989412e8ba81ee87c70f8c3a7804112bf0d743da91bd21b21eaa1f1c3e312c6257c65f8a1a92bf3a741f1895f12c6255465f8cc5a43e29d24afc24d03511fb616b8f00856709cc15947c99bb226121f1cd8b185a38e474e84c903521d3c02082dd07c61fb4662897b143627cc32e824d0b42420450c85190ae2497c65f83e50742386466885c50f9220644af4cd18cba40ba662ce9d099238e45d087ed07c606a497c824d185a38e44f5942719a2281432e851921d60e841f38f4d205e51723f6c74f0082411c3a7804103523a743f68e5917561ed48de8de506ba03446fe43e38e9e01046c583e30b8a3312823cbab0f6a46f48448f398b5e0d843d54e9d83521d3c0208e9d148533166628d848fdb1ec479c87ed26b13a76506824d149223cc52585a11d3a25544b18c97151a32fc2ad86a51e620bec2ee8e3721a250c274ec8f31d3a1b7479885dd0d76082c8d1869b0d3a19bc7e6c71509be374274ec8f314960934524832905ba149c65f896112d22e2448987d7192e2a3476985751f9a27e46c585a113a6261c2f7829f1d393f361268a4911e6292c65f89611712325c2ba8ed3151a244c6c585a113a6261c2f782dd0a4e3a743578a450bba0f8e16b83e31ba13a763f58047107e247445986b50b9e4db45b3958322e60f9466f48f397561ed48de88f30cde16bc3d54e35850634b26c2c2731a79346e6c290d095bb2b7413d80d324212d7606889e100e216bc4ea8b2d889a06c256ec70d03d2346c2f4844d0d4523ce1af8fcc8d270f941da41a98e9e01040d481cb8f6e1a4c92e41a98e9e01040d488f30396271c4bd8a13141a284450c8a1b227e2fd465f834d245609cc2258aff2582034c77d8308839723cc0d481cb14be2924a13919b0992299c2e389eb133e29d4242807500e61d3c020852704e648542ad856f0c0a2bfca508a6d0f263ed44b1896104ca30b44898b5c839706a40e588f3165a2b742d094331ad12b762428adc95ff112c37b8c4f15fe01ba56ec4c90ae2325c4aa894f22be2d5c56e4b2d8352072c479874f0082290c5208b2d08961bdc1398aff189e01bc96080d30ab63bec64b83092992253a479c1a90e9e010447985b7291604140838dfd84e60ad46fe82ba983f0ad415d82d7031923ce0d4874f0082307c4e3897b142628345088a19143644fc5fa8cbf069a1b7491582730a8e3a5462788f2983f06a460f8a5f1492509c8cd8a6714ea1d3c0208273242a156c5698e3512c63f8c5368e37189e24ba71ac55b15a629242b78273099227ac4cf8e3910ba30b48af851907ca2ab465c81f7291224bc55082b5057a38bc2748cd0983f307c0d48e3503952b765fa835315b938de3cb8793069a1b7474a4e358b4215c49354c1f8352072c3a78041148629045968273189e38d44b08b89151a325c352855b15a650c4b1581eb183d)) (q (ReplayFast.packedGroup 6 0x4f5612f8736a77329ac52e86a714e12e3699b857f0a82076c12c825f27720c2a580c5af0b5a1a5c2ed91f50c322c0c9a38b8d02c645a4580818127c526ce2d785ad203e1c440c589b30c8146f6b148697a6ea1a5a581c5ad0b5e2c0a19ac26d1ab20cd4107830ca36f1ebc0818dc10ab246561ca8f069e9f17941f84d538f6a3d3a4d9c6450bca438a3afc6fb15e51a5e34b84d723ce1d7c2f18705158643446e889b3089a3f44795475f89ae1a5c8f391bd05ae0b543af85db0c9643449eb93ae8ebf46f434b84d71aa63eb48ca875f0b5a16bca5493d500ae15fc8db95ff2aa21d8499853d5879a4824a6f91688ebf3eb484d955f0bca3a749e1874d0f560ab43af8642a32b3eb426b869723ce37442f292092abe15fc2d685af25823626036901e9aa70b5434b91951b121d849ea93311aa616bc8254d538d2e4cc49ea84d713621eac02c80551aa5362626b86970a0e14349e0857f216e09dc6c485ad0b5e002c9b0c36323a936266c48af2a32b0b5434b835d04e646543b093d51e724cc480f519589ae465428393c1139a151a998c36326c146f68de87b50ecd479e13a941a83eb07d4a52510da21a3b5a8dec6510d2d4436886938b2c591a5e3da86969363135c4d84e3d8b5a16bc71e51698b5a16bc007509b871a557a766c7c7197137365e78b8922d2156c6504d178016003c0154c098812241a5e0c51b17812eae6e685c0929b3eb468b869e90372534207806c8d2f4abc40d8c370b5e46f434b8bab203d1a5e40d86f50f520d3461b85af26ea46f467d84d70d2e0d8c272909b18124f0c6f287690016579446a91e70582424c43b88b7028a452c43e498199c226045044d179f5a27243514c0f85b258c240dd1bd26ea33ec7e892af10363b343d587a9181e165c2d78c090dba1f44005800d1bca1da468b95e506320b2c48d8877116e0f7c84485cf221237ac808885909a64cc2766c34d06ca4f0ca2687d1001637949848d172bca0b2c48d8877116e424c18c90890b9e21f443d888104c6217442a8b891bb2338476684d325fa41a29f9d5f514494fae4e48064a7af0f047e3876327814f562d68bee9653198c594504b8ca2412a9e3d34b26761562581c3f1268d0f2e5818fc702c601641e54d3d830634f2961d33b072a4d1a384c7090d453a762ac855101e2111a5bdc1a903624b0c03985af06c2034479c8ead0f62275413c830907360cdc5bd49d581a20d842d7807100e6275477c84dd04da154c1cd8eb91d394b0e0d881a90ca21ed45d591bd20971bec99e4a77802a00341f8871114ed26ee388806d07d63c1a0e5c35f258506c60d481b1209617942f385e30396034408393b68397072c0d486512096178c2f385e50e9226ec0d853bf8bce1794016801700da24bc58c9261211126ee2db948b137612ac25084af01a618143228ef91d72060c08590672773012439b51218316191277dcdd71df644829dbc07100d609ec77c4dbd9b7a1e4a9c4c9c10619412e0d881a90ca24d2c8258c77001a041c6a8534b895612bc31f504b9ba2137c26e89bb036115362a6839e9df3412c1874d87848208f432042478486091c3204cb5997a1e52578ccb5149521160f186c10d3906c60d48651039606c43a385e70bc64d2c0698ad3108a156475c8075087a2bc2422c0d31b0e2b4a0d8c1a90ca221149c481b087373bec1cd8dd780ae3be2422c1a90ca24e340d886fd267618fc2ac83ef108906c60d881a90ca20d6c57a4af18b2a07bc07d8af083bf077c1864d879b0e375a9c6c4dd09be4eba57ad34700d22bd4320530381f24c0a9b3c681296a1e520d8c1cb0a8e06a4328934b03621bf4999863f07de0624037534b8bca179c2ed8971124e005c016802f125e237c2b885a10c8a1b746db41b1835219440d8827918ee4d2c00686f301a20c245bd805701f60e6a5bdc10d021106c60e58547035219445bd93af09ba4d9c9c683950362156437f80cb0c82165411e848108f21cda9d7c02d005e190a9b3c5510aa603449a38395005d2dee2a391eb26ce1bcc76f80851366032ca468b7aa71b072c75c81a90ca2190c31f802d0dfe372426e81ef01a2271477d830aa71712a42528d3aa71306249995379949628f450d8a07004e29829b3c54723d60024007800d005e4d369db9596a69719040c3812b2a1e4cf29a4c2d71dfd4d1e3218dc90c7d4cee25484a50c7d4cce32084ad0c8540c68188a34a63b1294210530f8cd21d9296bc909060d4a5e2e78682a4ff1104241524f8bbe178403652338bbe17840374c1584f63052918c10b041a085c183521f843a05a290ac0151f8d484635d85dd23453db67b69201a07229628fdc27305ae361403482b4a3f347d430a847500b536fe6e182731ba2177c6df51f58c32087430a51eb965a03442a389e100d52cb60388073165947760b082a6a3a33cc452151c5932e278c5585155931e276c558512f84b605fc0e14d4f9a9e299a796c5711e59370e2f08dc29e833d0418650f18e7a1ccc120810aa1d31a9c50a50c98eea1dcc55586a72865427e13c90c89e5b1dc464b92530d4e284278cd29714393a8658c806917313a760f7830a9b970b5c7504dc18ab23cb42a94cab884e0e4c6ef4be98f16120c9ac49918b822fa4755495f8b0e2adc5c8815d0c2d242610f834a91e70efc30a42699b96281a0f6c15f2851) (q (ReplayFast.packedGroup 6 0x1a94b15806d0c1b0294a5543f58c1e348c05841fb8b5e16b4088cadd203d02c67f483a10c1e16b437a80690d2e023c6bb8aa707ea16bc2cb811112a6183405881fb2612002c3b4800d21121cbc45b887718ae0b0c4a8893f127a251c4a48bc510b630a46ec87d71d0e330487d8fc9040e41a463841fb8ce6149c11190271306273c5058a1d18ae24fc5e288e71d0e2e2442d88671ea633042ba82070fd61f2c41f881503f602f496250278ea2251449e88e715be30a4352962b00da0f7c651873f0c560d8c13b8ab8816328ec5158a1907be315c161831304c602c2306c5271326277c51a8a1314ce2894306902718ae24fc49e8947178a3a1c42d88671852376466090fb1f92081c65c880f276a2ab24a9c2fb12a61a948138751127e239c5e78e5714bd409e5098a6711ce315a088c5af0b5a165c56e916902213fa630785ad0dea01a434b808f2c5235de2c193370afe14fc76f825f171b1a7c106873696bb08ec39b411195ba2d7400587690fa242246f28053116e21dc1ef8c5705860ca449f8945127a2f1442d8adf18520a24651873f12a218ac103811127ed2a569848d9d21111f760b086d10c391cc650b94d129b1183e0348697204e3fa40478a3914ca0f7c5388a6b0b9e183c6bb8a29171a1cc42c193370fba304c82381610c3a1d241d092eb054a0af48ae887d29fa280c8498031069a10143d7889f0dba2a528aeca6507be228ca7e90c314051f762ad8a7114520c6451c8a6507be29ac2e78a5d27722cbca53895b15be1f5c1358df322ba1b7415e87dc971b1a5c8138d77145201a47f48a6b14e229942e78a3913ce266c3078a1704c62e342ad9337297232240fb895512b6134c6c587d707be173c5f3862b0dba1b8c3708f4d0f5e018c1a6884d04ae45f2886ccdb266d3fa630787b31fd1426e1d092d099b70d7466d5027a04e01a43078d770eba2e3484d8c912219056e12e815b038944362bf93370b06156c26b8b2f0eea411c0b085e10bbe0c44a6e8e4ca13701a45c693370b0235dc30781f714ce28ec84d8a6c99db12cc676509b8b9e28ac4f5899f0ab61d444a2894715be37645f386dd0dc61b843de87af069a4e142e18317097232e2813cb8d0b0235dc034855b036f5144533899f13d628ec5368a191456173c62b83df127e251456f8bf30c561b8c0db4d77971a4cdc1ae8d769e2b00dc0df4d8994c6328452c4d778c1e336e1398ac722ea1c0c3808ccf81a2407a5c6cb8d0e6126ce4d9876f06dd25064a08a18987325048138c56971b01a434b808f09ae183c2a98551019646f426b8fad29ce555c60981578bc2055c30b4b039722016c3c5821b0c2d2c0612c93d48c1f16b4307857f04be4cdc2ad8aa70d2e01a42d7808f1606421451c8a6b14e22994381825916020f7c2e7847b0e6e28a418c87a30d4a084c3bb824f18722552581cd770c1d2c062d6870306be2e3253bca67133e27ac51d8a6d145628641ef85cf0f3f315c49f8945127a2b7c88481b70c55183e30787318d2e135c91b92d08e131d445718e56836f1b840db463994ca29749dc83df14d6173c538899b142e30fc546957b12aa0e9471d8d8b22da323c3158111199d183e2d785ad09ae46f47f893ef2582183c1e08dc31b11183e03484d70c1e09b43a68509072617b4097835f0575183e06580690d2e023c55385af0b5a0d741398c931e2a407c3cf863904be183c02d463987420ef46eb81e52881183e12c847b0e6e1e8c484860e83cb09e400681e528f60c1a306ca13063e299a284c5af0b5a45a400685ec83eb297c50c8cf71409072e0678dc080d307d42f181cb09ae142475685f716b60fc44f6836500d114260fa87050bc6072c34b85ad0b5e18e44d582b10a122c0a158c7050bc60ac422683f113da01a412180070e4e1a72158c5e30e123c2c122800683eb135c53b81f50c1a176c3a686fb0f5e0ac4320460d83ea29dc26b860d2136557c37d8f068c1b1bec58085810afe156c34b81f514ee072c26b87af0e6218349f58cdb06c6443499e53eba5624c1e7a791b79e922df2306c4d714ee07d439887210c191cc603991b68e431ebc1b18183267a1294322460d94ee1ebc0e5869709ae156408187208c0f17942f3806a83eb19240fa40658c1a01920faca7703961a5c26b86fb154e491c32a87a70e621c9c0328e2b0b064cdc2bf860706ca34ac8868cdb00220d140fa52c399fa289a580c4d714ee15447d6869725a129de580864914ed2c0655386970b2e072c98385af0b5a1bec580933d0d2e072c28483f10c8a08f4b1483cd205a11dc39b450989ae17949618f072afa0e342844b01954e1a5c2cb81cb16024c1e2ad8bdf0ea229c46b28b2e9e9f216c5c48b2f1cd7521c52f4b018d2e072c735471199c2288c4fa88991411060638881810c823d3c3224a778b5a16bc53b85db16020f045815237a5d652aa735c525260d26ce5c48867151a2506a638a2a8c7316b42d780848397072c4d984d70b5a16bc53b8941266e14fc31c901f1b330d7c6cc806c8c731bec2f2923722d22e3c0ed82590e4e093c0328639073d25062d785ad13661bec34b84d7128202149f592d092831a5c26b8e6b0e4e2502a01c2790f014fee2ed8dd0a7ef1f1c8814ecd9d0e3b329ebc5db0782370c9eb874c936726cc0e5c1cb158e0d74139870f2c12407a9ebc27b275d) (ReplayFast.packedGroup 6 0xf0c9f792c12bfe032402d82591ea63cf2127d33704b201a41e3870306c6346c0c58645049e102c10987368617194c04741f3942e28a452e8a651962280a0ecc0a909ae0614138840f014a56420c3c18b18b506162d685af0152002c34b827707fd02a62d785ad154e01a434b80a907420f1ca888185015302a42d785ad00d21a5c559818722d2019c006802f1a2e06ac04784250986016c3ee81d883b7058430e41d989ae14246a641ab8df6194c322418781522acc0348187249e304c6ff4187815201a434b85ad0b2e2a9c26b81ab0ab614fc0c3808f03b209ac6a68363056a24b43c682bd006a109425981db0eae29c42dd8dad165d076e4a38dd90b7507661af8bd0835702a48f184d7035655f46a680ed073a01b20d5c35f04da0ad415d829904860c1a054c5af0b5a2a9c034869701520e841e395110152061603483b900da03b61b1818504ea0aea054c5af0b5a165c55380690d2e135c0d58e5f22d237940069089123600bc68b81d911aa197c21284b30986114462b89471bb216ec2ad8557015203b48f141d9a1121a9c4f241ab8b5a01a426b81ab0cbe493c30c8e9b23ea4cdc8f190b72286155c228801502c616b499b84d723c642dc2ab8451002a07640f9870306c63fa20ecd0b715a106ae26b8069035614fc0c38697011e4cdc2ad8aa70b2e076c0ec8a171452404453841d984b2156c381930706c605fc7f4893103b2084c49681bf00da1cdc3a48415073d061e058818683b706ac99b82590a7e150438180690d2e135c1af81db139a2ed4185874916020e7c024808f0e6e104c9e04bf781ce4c5a45ec9c72236270a0c3c86b18b6061c03641ab8b5a2a9c034869709ae02a40d591e300aa02548a180ed0aae114400a839d15a207cc5fb8a17145229c49dc82c111792fde3818e1f17ee0d8c3a682611fd23d241c2893f17123d3c388876f0d4e422c5084fe984b656327a9c21f043a53724d5c5af0b5a17ac006870d13553cae865806c9e2b01249974e9d94be2fec5334d9d80e6112c76b4d998cce4dba61ccc39143135de32685db23e935b625283951b81348e02b844100d60352672c1592519309ea3f8ac697ef28546ce8a26960f27a4583904483cb4a840f24bd184da27325dac541266e33946cc4b5d84e22ed2580c0b110d51a462e486911c512aa61ca8f229333119c23085ba925b0d8c9e248f7945638a450c48ef94da172452f486b87d60e7a307c5c50e990ffe1b182b5278a0b6a0d5c057078602a2058c5e50bce01b2043d3cb182901a630786f500d202c41ff875d010e177435d820b1f461a7430b8737047626e2043c697010e183c0588b7514e21bd41ff8a2900d21d7426b8a5d035601cc47388f70ab6160c99b857f142e52e476f825f12aa1cdc42e825d0c1b25b450141ab8d2e021c30780b116ea29c437a83ff145201a43ae81ab0ab6160c99b857f1dbe183422588ef0d3e285c0e39251069a21aa306cb01210906ae30780b107fe06aa211ca3b17ee297a043c0b10c1e01a434b86f5011e0ffc04388f70c1a177435d820b205e411c74186170d3a26643f28423137123de26b807311ce160c99b857f1dbe405c12f8737041a085c10a8aa929ba01aa306c08707fe183c37a80b10356160c99b8edf0c1a23be80b84d700ea112c74e806f0d3e3cac05289b921f1021e30786f50162021c3d748e78fa615442a98445018a3b7ca1e40878c1e1bd40348697011e0ffc3978365010d1cbe2ee86bb04163e8c30b869d0e6e26e412d8938810f021c30783ff09ae1d4449f8b890c1a5894548460d8ea224fc5c483ff00d21a5c047860f01622dd437a81ab0ab6160c99b8edf202e454430786f5016218343d741ab89ae1f4caaf81aa8c1b135c2fb823f2abe38ac2c1857f1dbe4f52043c6970c1e02c45ba83ff00d2023c37a8a6714760f7c3a8894515be183403880870bba1aec80c8616810f183c0588b7500d2299c52f8b210e5e05b430780b10dea135c2ac87e5089a1b0480b808700d51cbe30780b10dea040c3d7460d8d2e183c0588b7500d2299c3a8894515be24fc42d83ff1456023c37a860d14be177435d820b1f46185c34e8de5272e24e2306cb7514760f7c4f586730f1e37cc590816d046a18346f2848525361bba306ca19198204dca49825b1e290ffe30780b112d50fd60b09008815302a48f141fb8ba24caa058c6970c1e16b437a8069011e02c472f8a65184e28a45538a711aee16bc2cb84d703f64b441d083f505f658ac49683ff0bba3b8a1ffcfad079a1a7c23b8b5c83f7299451c83df2c520e845148a170632299451c808f07ea0ffc43f88ef03f617021ffcacd114a0ffc2598737272e08ec5e88d6c87eb1a9435d94a714ba2b3472b41fb89661cdc9cb825114060afc1bb40b180d2183c34b8aa70b5a1bd40478fe9074207ec05885af09ae1cbc4738751127e25141fa8b89114a4c243b4806719c20f7c35283ff096609ac15d87a30e650fd6691893f1712135c30785ad0b5e1a5c0348aa701621cbc47383f50dea023c6bb81fb143a3384352962b0c1a23da691c597127a30a44a28adf0e5e02c41ef8ca30e7e09ac1b18953957218aa473ca3b1bca0f7c3a88945248609ac1b18adf14be0aec0b68b208e5f1d44553806914ce183c34b85ad0dea023c6bb81fb144a16bc3e883f50162135c49f8b8919c2)))) (q (q (ReplayFast.packedGroup 6 0x72c1ff8069194e055c1af8111011e24fc49e8c29073d0ffe1a2924e873f165c264811f257d072e65381570446072c31c8a38839701a465381572842165c1af852704e605fc7a48385127e251449e8b95185222f480991cd16f250b20bfc27302fe330a088ca4728b2290c5178a0d07be315c4a28adf022218aa0abc1570c921c0c0e5439998821d5a1a3c70306be034c60a8bbb04764a842618737009211d496041818ea22e2c608415782ae0602185ca47148a2904a588a48830306041858c771376062c1b195cc868b004c034835f01a609ec1128efb1e81060603485ad030209641a28363044a4ac41c2893f127a13245c48c1111de23da1a2ca47143e29045068ae113f109661af827323a9060632a8180849f1a9c8f641cb8bb63f720abc26b26c1021e139874d010e493a088c16d11e103562e48e2880ef1d2c2a58aed291901a6088933700ee1bd42c18edf202e588c03491a909ae03540ab806b287a2d720abc1cb01aa01a403b86f50d2e0c2c08893370b063b7c12c90170ab6055c55390851bca345c9848b9712aa2f143ab82bd059a056caf240d580ee1bd406a8cd300ee1a5c034830b01aa055c088896b154e1bd499b85831dbe096480b855b049e421212cc4c108962e32127d0891fae4542110c5e30165044626b807701aa1bd44738157152201a477b800d0fa61a5c842802f154e379445b887706160b3c0888757127e25245c487d703964c248a88ce10646424c2ba92ff03bb2abc1a79094839701dc06a896a82af0354867807681ab16bc2d685970d2e01a418580770dea2a9c06a8e5f22d24cf46f28f230223003468b933d0fa20b3c6b98757127e251c4a48bcf1bb21f5c2e084b3084a4adc1d083c711aa395c352876f1e7a09441bb40d580ee055c26b80d500d21a5c03b830b23521bd42da8111077201b413880a50a1656c40e541d99cae338452f41cb9dbe016c12c8f3c8223135c2da8add00d2143c207881b2afa26ec55440d580ee044406a8157a66e14fc273411180d204441dc83c707421a5c55385af0b5a165c18580770dea397c844933d0016379400687d111aa014c43b88b718ae171c3848979127e2f1435886b3027e3b3444640d58b5e01a403b81110772020c55380d5068a135c0ab81cb1e55055e34b806900ee46a476f805b2b0a1d241ff41118b5e16b434b8069061601dc37a8aa701aa04442c1933713560d1c29f8edf2c46139c34f8e5f00ce379468b89b9041a06fc1cc411181aa1a5c2d785ad09ae055c0888dfb00ed044606a86970b5e16b426b811102af2a5472f41118f462a9c06a83450b5e01a403b91a90dea04440ab8edf00b658ac0ee9585044217747f4816683970324850415780ee035426b850f2afa028c2268f2a8223135c39682592c560bec02d806d0146143a06ac5af0b5a044403b40a98026072a03bc07701521a5c034830b09ae055c2c193370afe03541e383b90a0a336c1358d4d1e2a26d40ec86fb0e0217b4a26960e83b301a426b8d070f5e1cdc77a84c11a5503560ab93370b0601dc34b80690616035460981da81ab0764034807702ae15fc99b858301521a5c18584d71a9a035437d87030e0234ac1b287ab0e461e3421084250a02562c01a40d584d615fc2c1806909ae341c3d783651a56035468d80a5267e1f741578eee81ab160c26b8447098215fc99b8ed701aa39346b6839f02aa109428094fd006907660ab93370152336a0c2c2150e6d055e03b80a90d2e01a418584d70aa2154c0ab83c71ca201cc0c292eb03b2368ca5d8b6d04d6353409482a683b34bac26b80690aa23944252947f078e34ec9d4933f2ade09ac15789a6830b135c0548551184e055e26b807700d202a42a985510d2e0c2c2078ab302ae1bec3818701199e38ac0c291f90bc2177c691962c830b09ac6a682bb073a04bc2f641578152076471587ae80ef01a40ab83c307720f1c0548aa70d2e135c12780770df651fc38187010aa215642ad85832aa206140e58ef51c9a4f4c20ac17b057501de127806902ae0f0c1e38697154e02a418584d700ee156c2c1933703ee341c3d7834d1dea23944988d2b16021f741c2407782ae093c9758aa700d20ee41e383a10d2e02a418584d70aa2154c72880b700e601d42608e232ade0d3420a850900ee1d4449f894911ca2f3c3eb871100aa4634064873700de0944085817b056e0af44d98a151aae2842388c3c72a0d01de1e387dd0a163d241c2893f129223945c487d70e221a943b780771e79105661c8a70849f055c05484d703b251fc886855083b302a45634157882a093c054869700d20c2c26b81d90b064cdc2bf89e51826055c8fa861d0bbe085472681cb0e02130439b41cb839634aa4f2c1d9266e07dc2ad841501522a9c34b84d713ca1ebc36e86fb030a063c580899b14d6285c5148a5d14e230fca5c90a70582253c43d801919ce1a444234b018ea224fc4728b8910b62cbc4cf89eb14be28ac50c8a671ae60b241a795530b3e0c7455849e5882a07642ad8697154e0d3447287511263285c5148a71297247a458f48e5927e25245c487d7165e2b9a3eec183267d1cc66b685588a1330fc3984415815244340ec439f89824c72127c0a903e71c0c6834185a60e06120ecc0a911c906169dc81f281531a5c034830b015216b42d7800b03b21c0c7f88185049e) (ReplayFast.packedGroup 6 0x28121fbca6d13d613243a8893f128a2e2445286530c9219540f388ef14be281466385090762566446381dd8062133a0bfc087036e01a4293898713a629245228a1f07ee290ca2c8e0f0aea15dc16783190eae25440bf86af03ba48321fbc0691492287c18c80770df63c820dbc069010e07cc03b8527158e0d7413986dd0f561c7437d8701203e27540688417002a0c3c6e0831107360cdc1fb8125025604cc2638b051a921484a1081b7057a0b4c3ab8035127e25146ef8b6117122b7caf68571273e13ac1d88d908a7f057c30e441781a20d841844087810e01dc20b408783e601dc0438d0d15ca0d94a2693c30016246a043c53f00ee2b9404345ad8ea224fc26485cf111a099c4a487d7128a2b7c5b082cd102e473c96d83a68a9b2ae4a2d4087810e173c034807703e6153426485ad18b24acc68683651ee24c222d6c35d1a1915366868ae506ca19ba043c07700d2290c60384c90f66316404792b3010e315a2a5c20f03dd103e1f3840e8a7f01dc71045099eb22dac67744e783064f8a223c1832775103e2cf90de87ff03446a88ef8873f025491743898bce05f49994347876200a21a2ca3907622972158ca2b144e28748698a228493176c95241f380ee07ca122d4910aa5088e582815d00b506de13981b6839717246c0407780d216b42d780770396412c0d441e58c96176c9a341cb8b5e16b403b80690cde165c0e58de5203e397498441cb80ee16b42d78e5f00d219bc80f930918b253048444121a1122dc4af2407780ee04845a380690352178c38685af0b5a09241228af513da1a8c32b8f32830f15c45ef412180d2061c03b8add008229ec034859700ee2b740c3804103ca16b42d781cb06c6088c158893f128a251c6208bcf16c22e245ca8dd907ca04847ad8ba109920d8c8c290910ce60d14706826b2486281415d8a5f059a05b47ac92891fb618da1a2d13514310ac6ae38d72844731746b941cb80d2165c03b8add00820d8c11185af130e274c5218a49143e1d440e5893f128a251c5e283e707ca2f3c5c4885b172a2b7c6ec8e87172e33842ba86a52c5652341588a0d1c1a490c4fc8a41059a25ca158c31904c60b0c8458b15040e2fda0e5c06900ee2b7450f8a4906c616bc2cb8751127e251449e81cb17122b7c61486a5172e1464b15855b0e7e0bec920895283cb079403b4225806a32aa0c3c0770e1a16bc2d685e3030e062c158864083cb1c343d98388839724fc6208b891492055e6708a1e80ef16b4034870300ee06a45a387b50ca2092411f8bdb0c8a11ec2098c6e80ef055c03480770082165c29390f503961d4449f894718822e246ec8d4f1eb607945138e5d14d907965b08ba10992173c4468e2704463f3c51541cb930e274c52294591486287c5248a7b02ff0c6449f893d178a2e244338c291d0e338435786ad1972072c446851904ce05fa0e5c80f0e861f1c0e8900a822324fc49e8b891a9e04445138a15244229b2088c5cf11ee15c4af34087927a24fc5098a2504c638a474685c5188901de04383f902ae023c03482230b2e329c03b89e714d629945238a710b9e15c426481cb142e044452e931b12aa256471c8c2d1bb23d6486f85bb07ce2a620e5c57114ca279c4cd8c9712aa30b47fb8f8f21bd01de0348ca7010e055c04785970a4e01dc088875106be09b40db9421044624fc4a2893d128e2f3c5b08b89172a30a46ec8ba121be3d6c0e581e507ce089452d8aab230a224c6979612844b3d6c5c48b6116f250cc963925f0eea2664195915483cb2c2c6c441cb844629b45338a5f230a0f9c677892d056a0aec50282bd02da4a2498b41b793a62914a2c8a4914821d445bc893e82230d1c2d785ad249e3a6c82381e51f9901de2d785ad00ee0e143ab82bd1c7a324a03bc0690b2e055c6538111010e0fe4111893f127a251c5b08c291bb2437c7ad80770ae2497c2dd89992b4101de0ab8ca700d2165c088893f16c22e8449e8c2921be251c6ec8f5b07aa2f3c043822314da2864533919b07ce06dc52f85ad07fe0d7c03b827301da0d1415d806d04860eec2a6830e836f33bc3638ab08223261c4e98a4528b2290c5068a4906520b0c62b8951127e24f44a48bc50d5e1ab442d8c290fae3a1c3f58cb9109a0444429851904ca05fe1f28aac82231d0c3e382890272339a043c52700d2165c0ab811118b2021c020817f09921d4449f893d171230a40f38ca31a9d05fe4c389d3148a290c50f8a2f14920c641ef8751127e24f45e28b8910ce30a48848e870ee6568c33c86af0e860bc48969102810f044462c81570b2e021c0bf8a65147229c42b88ce31e6905fe043811104da0d7c0348c5902ae023c2d68597099205fc0db8757057a2a8c0e58c15060e0c3c927806d254215047d186cf077e49fa0e5c2431a9106de264893f127a251c5b08b891852376480990df257e15c492f87710b7634b44cc8fd50d5e3b1a0bfc751127e24f45c48c2920264afc98d91cc810f0d7c03b811104da01a462c81570a4e291c4e98a4528b229243a8893f16f2021c520411182ae01a41118597022201040bf81cb14ee15c40db41cb82ae023c38185ad0f6611ec11f822482ff261c4e98a4528b2290c50f8a2f141a0f7c3cf411182ae165c034835f0222329c0bf8a65147229c461f8f350ae23b0c3ba417f839605fc1c241cb8b5a)) (q (ReplayFast.packedGroup 6 0x792056c0ad0169241637985db0ca21854a3f8c17120a0eec28f49818cd62d7a4a9d1751c120c2213dd35904f60c220efc27903bd25067528a56926330a4752492d82c2016a48dc6cd1bfd09ee13d94028e471434215874709b61c8c8e5917e91ef0f1c28d90d70a221d1c04a861911cf04dc14848e590ba38e45258abb04c628b40d88fbb14ad0f766348255012e2aba1ecc3d907ba2a2a421c5630b79206e7628a550aba29223d5ca11149a132c2ae8e1c8f470a44556832719711e7e02493728397072c537472989861ca437e847f0e6d1dde5248a550ebb157462645b78b8e34422d9c5b3008216da390c4c90e4213b2394c3ed097a1092390cec50aba2952388c15102f60702385c253069e428a34bc4d909b6249a152c26b014e015c70582d5140e0a8c15282cb1f1a4a8452b8f4314ea28b42b085bd11ea1f5c60e9092854b09ac5598065014e0a94309870b0e2229a402a869705aa1d243a380a727ce0a8c30593988e23301428d83c70e8e3c0a385c65d014e176c38586150c2e0f040ac9395124e136c16a82a301de024a385c65d014e1a943668a750e16184c5598a571e8615842de88eb05aa09ac5c482a306221dda385c05718d60f049ca82d525391a5e51e83df0c2a45bc30b83a107920f04503815900b64e5449380a709b600c4202889f18523a94ad88a5684831b4430a807504821a5c39946d18c2a128c39e869788363e8a33cc4cb14ad19be16b9205035118e613682a32546029c10e805a8c6f31fc38b878a8bef09f4af345af808228822d6c5dd0d8a186c0b08159261a11cc02d45958b021674510454f83a61a1a2a6ca4b15362982223c6c1137a1cd221ec1610c2d105e02994be8243019c09040859d5a0d8c042439b8c9e45ba1c4c35d0f550d16007800b001a246a149c159049907ce09b8d5c83cf1c0c8d241db8826191203bc65f04bd0106020807703b60d943d54069872a0fc2020c1db008201a40d481f300ee2fbc82541db8f6a01020dbc0d11b8106063688736810f176c324863e808301dc0348087030206dc02087050f4e0a4c043818100ee01a40db804103e602120dbc181010e19cc03481f300ee149c0db83450e16112c92887a70bee5414105829307121d1c9c1872903b61a9420b8757127e2e240f38ce10735105e15e91808737571c648898083cf29244f5899f14ce28ac52f81e714310e26225870b00d2367454885591d72032476f930483b7112c38580730d462d6c59889b909be54b40ed41e78ea224f4614894515be24fc42d8b61179e079c4a342938896178c57d82931e162744320434580ee07cc0438069036e06046e985f7289a0d942a74245992258620f3c5c70586098c80a88431981076e9b18bae83b32c7c50641b7810e01dc5ba40859d5a1c142f183650109060604381f300ee06041ae925123d6407a0c0c08703e601dc1ae827324a23b74a06901f156e1114068855482ff078c34f411f8fce175487b40cf898e2232043c08703e601dc03480cf023e29940208ac704e61c04842817f01a20e6c20b417f84da29c45358069148e15c40f98077210a27540688361082e0c3c1888337038e0494099877512ae3ce43d789170e3a1b7494b8b052771047e03b81f300d2021c0678a71148e15c40bf8181023e28a45cb89551c7234b4466809507420d9484281d9068a06dc157934083b3176c3248388836f09ac1b28345088e0fdc96c418180ee021c0bf834d00d2033c5238a710ae207cc53584c913ce266c50b8c9712aa253c71c8b3f2642047c5148365282242140e781d1039a12141d3417f8df61eba08fc07702231bec56340cf8ea205fc26481d9036e01dc0c0875d010e01a449f8111019e15c40348b89182209ac5b081f300ee34b446687710e0202541d086a5023e382c0ed874724663ae4049810b01921cdc25f8594819f15c40348b89182207cc03b811f0e8e177c2f08dc11ffa033c8a841d994f601dc29381f3010e01a40bf8181036e28ac0f387010f5e0d34242807314da299c2e784c90eba24fc4a2894902222d84489888d15be1f5c133854d0ab615bc2b981d9048a076c21e87470aa2129424e94d30a424e8a21ec26b1a9a411ca4c81f102b22a8c157813483b70e243a392330aa61544064843d1826076c02d43899a9a18640ac9498848b09ac16993271c161d1c12241d98992173c49f888d04ce24f47148b89179e267c4f58a5f0b5a0e240ec89790d564eb21c4c93f12260e222a6c99f13d634b446680950712297c7058a05059a4b6c8e783a7062a4e121c4c3ab000633344598a89208a073c3718aee83cf29ec03b81f3010e01a40bf8181036e37941b287af0dba13245338a6d128a044456f826b0a9906060bf8087036e01a40f383890ae207cc37d80770f5e0d9499e818109ce09240c494991af63fe4af3418180d206021fbc5e7134d0e263a8893f1712192460841e782fe021c0db806903e601dc37d83f70f5e0d341b28de5059e1d5c49f886703ce176c1248189293235ec9e380b71281079e03483f703e601dc37d87af06ca3794167875712921f5c4a28485069a29b4515899f13d623bc52f81e70ab60e2450288171fce41fc85143898f5e0d941c487212935079e515899f13d613243ab9345127e25144a4826716c22e243eb8f59119a473c1d883ab03ce2ab42238cb9102e) (q (ReplayFast.packedGroup 6 0x1045da4121801a003c005802f00ce105c46a8b650fa204843c087bb171a4ec4007800d0016014c1b390850eae25243eb893f10b6489c13e804113b2063c268901f1a12327a5b2c64f0bb6190a090c18f02411eee0c78367210a0b0c09044178f022e349d8804113b2063c1b39085001e003400584171bca1d4409089490fae24fc42d8b89116e21dc1618053244e123c1948a8d29aa15ac14491b90fce04fc941888c882f2e349d8800f001a002c20b80170f664ddc8448367210a0b0c63f83110f021d5c7a38948882f2e349d88367210a063c007800d0016407c46c841702411e060c78121171a4ec4006800f00161e0480f88d88f032e349d8800f001a002c0298367210a1eec497834d00ce0c4c15d8781280d1eee5c693b100822764268818f06ce4214007800d0016019c3a8893f1712216c60388d919c22dc40908c9f00a6081c4468b650f761f42603cb8d203e4ec25fbc8b710ee325c0298329151a15b42b58289040e32e25efc4d10b4e3d2c28c838308712f461619386977338543224b8d86ce42145c68750976b3a944ec4baf841a06fa5c6c5a1127a2d5c3c780672b6e1e5c5bcc27319792dd619c8c8096db1b243c54b698aba132c5b44b658b8a0034007800b005e019c4f68643068a193c2e488de88db1e54236920e96bf2abc8c54b5d8ca23faa1b3c00b001a003c5ae8067163242242d98367186e0104825805326ea0d144ec87d10ed2173c2688599269d0d9e005800d001e2d740338b1921120b049d88b650b422d7c497878105760d341b38bf524ba58444b34b65a762019c58c90890582003c006800b0f6e37945afcf8511b209cc15d834d17ea11b49d94b5d80ce2c64844800f001a002c00b8b5d0f6e49846f24b5d801a003c005801716ba4ec40338b19211200bc5af8651269a1d249df82bb0b420d9c6b4855b24b92d7e9d8800d001e002c00b81a913b2169c6b481a913b20034007800b0aba005a5aec06716324224160800f001a002c020904b0f6a324c02989d90fa223642658bb9062624bc55d88592076214c2ad85cf11860d125adc6cd1a4d00ae1e3802f00d601bc036802b0cbe246c3668427084a1d1c28d84c3210a2d745ad850e96bb156c2c08de313b12d6e3c5956522852d1e26985d511192cc6335876a963b292c2b88a74960309ac993497184e242c452a447b88f625c410c4aff947a282c2718f19036228c457cc4cb0aba2bb62ce8e1c95c702642764adda5021e4a409c34d10250aae15782ab10ce216c1a68cc10626098c09b82eb0516071c04a90030bce04d255cc47d054e54b4282858e956710cc3708680954f1d5c5718c8e9353275c02089ee9343124421c4975a2ce25d2177c2d505dd25c612f80590215232648280410c7918c602a859285df354c4648f431aa618c446482ef0b42292a177ccf31aa62324a13802d12e216845168b9712aa38e40168cf30c6223244b885971a5a02541358cf11cea0bbc151821b2646154a4b8c8c90c62354c5bd8f42924f29d42ce8a54919319440f2802d19e618c446485bd04d6441c318851f03ca354c01688ed11d638e45c48b97124e29845258a2d194234b453780950bc61bcc58e884519e234f4aa6492791d22d5c84748c9949209ac2de88ed1c7230b469690df012a0f5467882a3275234e44d04631952a00b46a9898d11923d0c31888db8b7a23a45ab8f8a8c6309ac5038a3d059600c42de88ed100e064431880b49193441c3288cf31aa600b40f28aa711b61b7449385e51191249e4d48ab30bce25c4493892f11be16846db4ab389ae26a455948db89ae26a446d80b11567550c9d748db89ae1794783838d07de2acc46d85b3155209b4a9448db84d6236c2808eee954f07944d4898d0ca22a9c8ca80b126764502058c5e70c0e02c4037933c954f07946798d530de61b744c68fad085a135c1358eef012a2a9c58c863b13892aa626b874c954f2a645038a6114ea28f453782cb0062102497d4a99997e258c4b08969100e244c3eb956d15322be44fe910514452a665028d0f1475236ea358b98805b0b540f288db152a26a454c860704d60adc0c4802d09b21d3254dcf3b14e92a6616a81e511b62a544d4865104d63a8415b86fd031200b41f78f06952b09ac69e4a918e8e13749c681891f5d236e16a8cf310362dec6a988db0ab60b541358cf310362dec1778f5c94ef09b43db925d06721e145e6952d01e24e224f2c5a117ea2c8c86f49d5a82626ee02087989357288c9618a2a920b3c7c53a463d949a29543538a5084e328ec1d88a5e83cb079432882d5154507962ed865103ca004c31e8c1704e2472c28f427184e2079438b89048f33132474f463d84e207942ed8651208e317c1e084d900b6185478180a70ec2143c0248e4484e319443ea41e58ca21f542ed8651275e411c77181e51826016c30a83c524ed07963db86510bb64ebc77182710e9a137c40d87b51e86396431e808703ca1b7457f8b99069a26ac6ed8798935729d452b89bb140d18f63db86510bb64ebc77182710e9a137c048808d13aa26ac31e924d0b1a176c04180fd052e302c9cd851e93ab0f543db86510bb64ebc138874d09be1ed47a184c70bde09f430f807307e2305c57f8b99081a0d346188a7514ae2d944ddca2d05964e924d9c075021526ae32093330dfe002a0f2c0870dfa) (ReplayFast.packedGroup 6 0x4ea412790371ae20b5c53982bd0eae25243eb80370bce0d340c1865514fe191430281bf04a20dd2302c655243e06d4742424f83062dc432a81830bca190c320838d072e2d945308a1b049e19540c185e50c82190c1f592af05ae1c9401b8c7a849f29cc53785c90586093c3ab8a75127e24f442d8547145a098c714831313aa13441458a57012a471a2a3c2731c7e0aea27fc0150bce3eba26fc66b0582063c4f789a31b564dec16b8a75147a00dc19484ff14c2151c53483df09be40cc43e88ed12aa3bf41bb91fd1a5e08a4a66454796ca31ec537825119fa47a41bb44ffa55e36ac53a83290cd60b5c3b5937b006e44bc51e82c10a8e45340e281c114d20944396825d02f60ddc732861710fa13fc1e483c10bba30b402d806b1d4a295c06493ee8a8f29d4194937b147a05740a986050aee15d42a346058eea25544ac885d1bb216f47a193371a45151e34b8a75065227bc4d1855b1e76348c430885b10ba376443d895523fa3bf41bb834d0452151c5168afd0f7a4bfc65c454784e636fc2a3881125ea181226fcdab14ea15dc2ba8f3b0ab60ca433582d726f628f4160827d18e2346c691885f10b2216c56f8c2910f60ddc12881c318f605b4534945f07be1cfc2e785190c5a29bc2cb86dd09be1cba691c13709ae2c541488a2d012a374468ec60b0a1d346e95782d70cd645340e281c104a21cb40b683770c2e21f42e28d8b28bd31c619482d713de268c5308c71229a07140e08a6904a205b41ef83771ef22c82638c329031e09f409b914b10fa3bf41a687cf02d207dc6384d178cd21daa04fc09f0169343e99986431f5e52a490a4d098dee1be40054d079c5e013c1488327232d0ea666683a9155d33ce136830c99e31d1c675c69d09521a8266dc69d0d4611d42274cd386b24872667d3590f6e162492e4cab8aba295a653c7b70989327e9d481a898ef0d349c940538f32283c2de827300a522c62dd80bb090e22c262ecb7b1b56163262cc4cb1c39311670e8a0e9883160c0d440a3814601aa569c7d315a601aa23fcaa304d64aa42ed8c6b0c2e11fc94e471583d6429226fc5dd04161aec90888450d361a7400594050e2a137c9818ad298731584618d12b1d6517462e88fd2975f136c26c806b0e8e0f1c6cc414f829e2ebcac3442187d60ee42104c27a4de29c260dc6170c2a05841e4805a843b08740b24c15a6964d1a036c64f00d9302e3a590f28d17178c23a92e50d15301e2ce8a3c980744e453044dda40e263a037c4df09ba01aa036c5db264d01ae035806f00da002a345c68b0c7d2fde2928510976b1534a0f4bb38de6178c35f873708de1a6a062c0c50aad2e362b38a4a96cb060c32a898894ff1bfc37e800a934b0fb479449898bc6451249ac5e31e1924be5388dbd14e523c649e8b57127e222c68e48df999a41241bd84ee8fbb0d8c1b287dd00152366442894e8cf719ec29948d58b4e3b9a45bd337126921de3c982370f2d1f462d3941c8f770b5c500476986ca002a240c9d510a62164109c27d06260a241098ceb293d0d1688989fa84272aec52041ab9cfe13ec9b24139983613b2033c7b700cd048671c8d2c80cf0ce43c3812100ce01042c081b082430ce43c287870902005c136801102423a3c02d917101124bb2090c05501f22622033c3390f0a1e1c240801704da26941098e7f00b63c6c07c81251311014e47588e911162d5c8f0402f96ae22148f0402b85aa0a8a00bc26d06721e143c38b2b17221b64078952d02b2344a007cfaf072e190a006c33f0f09002e5c693b100822764006800f001600bc01587d100ce27b409c81212bca0d9c84281ab0df61da4043950b11be1d5c49f8b6110b60d1449787b300a642249b493770ab62b2c00b40538f66014c92c81450512005c1888c7e868b0d9c84281212bca019c5c693b1001a003c005802f00561f440d5876902721bec04388df0eae24fc5c48bcf13da542c1a288b710ee328464786a709ee33f407481430276452478944178af21ab43b8402b80ce003c005800d082e0d3401593b106a223c446c4781933213aa20bc367210a0484af282cd00562ecc9d842458e8209943e18f4d0fe61bac313402b86ce421402089d902721d5c49f84d1005504e609095e506ce0b34842402b8272003c006800b0056237c2e382452112014c4464245979e003c006800b0056237c12286a50d7a2c341a28137222e09843d993692a5a2f32122c1212bca0d9c842880b12921f5c135812100ce0aec1a68367210a5794166905d1a4100ae80f8367210a0484af2800d001e002c01580170ea2091449782cd12921f5c02089d90996019c2ae8e010742105c13582bb069a0dc43d98c02882f0034007800b0056005c1b390850ea224fc122892f0082276442d84cb2112327c0298137111a17142e7861b0d860d12122c00d001e002c0158017008227642b3901f048900ae01581399bca407c1b390850ea225243eb893d185224fc02089d902425794007800d001622dc43b806711b213442d282450ad615b4166831902723f7c1a6836f14fe3ef209cc00f0016003446c831906ce421409095e5059a219c42d8b890082276445b88772112327c0298bf71ef604e488b888d107217449f095a8848b003c005800d06ce0914842402b824257941b39085059a1d6c49e8c29001e0034005802b0ed2))))) (q (q (q (ReplayFast.packedGroup 6 0x171c9a744a3943629845168a071cce29a2240ca33141628744fb8e671469106e5208a1f13f2290c7338a0c8397014c32887b719f606a2058c7b7199e31fa054c96d17ae3a2a029c1b50f6e02a435e805324ba4da43c383111b561d9c15e80b103961e3caf784a30f1e08e45049457143e3c3c4e5897f0b42026c148885910c22d5c6148853175a2dbc43b90df04ca237c54441cb9b561edc02993690ece02a420d80b1057a497436a86bd0d4a06d4240804103ce042c0e586790e06508409983650dba1c6468685970e7a50843038a1f144228942ae873a8c0f508438d8a0f141a284c2ae86068e37098c109886116de1c6c4fd8fbb13f11c6e1318cb1028a293c5b48a428903286c5308a6f145a172424044a383b617247c28a26883702c43db8fbe81eb27d413189f281631edc3b28767057a36ac0548bcd00a61e1c188936924ba037435e86a5036a33ec28d80f50f1e02c47a19561068a556caef83511412272c4bf89f522d621f447689631d7a24ec7e591f720790d161a88a2081eb36ac3db80530ece02a43b2851b19f60af436a86bd0d4a06d407a8a4d1eee298451984d103ce042c0e5847b0dba1beca10947681eb33ec07a834513f6281c4fb859909a2079c08581cb08f61b7437d8ded13fd0d1667d9369068a286c5078e891416079c268810b039611ec36e86fb1bda284a1a2ccfb0f0e0c4492e8145068a320c5604345945a288450e81e70bf6042c47c81cb185211ec75286fb144903d62e294210b9229bc0f386fb1c424d2c23d40b18f1e3d0c3cb82bd12c625844b488670fae00fc07a80b11d16288a07acd29141102c641888bd10ba38ec8b394b7027e051c4db826305da4a1c1a283af074a4f82049c09300d5014e05486d50f6e03d438d80530f5208fc957810a80a71edc957805301521b5407a871b179a03e4078810b1b0e1d1c3a485e50161076e82d8a1081eb1edc3b382d701e904ce3d481070f4d03d620d87b70ece06d405480f50266072c0ed84a30e07002c2d9870315e5128e36a8e7f0f1e275435e9421057a2f340788ab70092156c3528ad106ca34343d485970dba1c64251873d0c0e1cec50f473d94221204511473b8c0e28244fa8a211b422dac7dd4607806a27542408a15138e25ec50789111bd623e41ea8ca51e2112061318480894750844c989df149e298c51293f3122221620edc7b70eca02a436a8e7f0a3d072e7788ae4826703d4029c0a90d7a06d4a10841b0f6e1d9c15e86d51cfe2adc024855b0d4a3d0c0e5813300a6469a099c1cb02663d0c3cc84a303b635a44fc44a39ad2290a0edcf431b4223e44818b131852214c41b92f704ca00fc45e92788397286c5038a6114d23454578413398061eac52040f583961d0c05486bd0daa2adc0248bcd01e21edc3b38133083606d43b280f901ea39fc369851f0cf23d0c2d886d10c0e147c1a682af03b61b7438c879d12c630b425185188da328b41318a1a839702a435e86d500922f3407887b70ece04cc20d876501f203d473f8ab7036a1b4c28f81cb0cf3079c37d8e2118c2002c08387a88397147c3cc8f430b6257bc0e586078cf2104c303873a8cf346cc3038f291e0e1d1c058c0930161181e0848a7e83970d3415781db0dba1c640e584a387aa4a44965864284d309a450d41cb964a072a0edc1db0e7504ce139830906b60c3483382af14fe04cc320441b8f6e1f52156c679149502be16c82a2815302a43db87830f0a03ec3b387650836016c10b873d07a2146c209876b0352190c156874d1a724e32054c7b70f061e1407d87470eca106c02d8f8d26b2085c39e873509460f4428d80af08261dac0d48feb14fe1bfc30390c10151106e3db80fb00b2162423c90f118ba34dc1a141b58f6e1974366841b0ece1e0c3c280fb042e016c23e84791cca06d4878441b8d9a19743db873d0eca1e0c3c287bf01f60f4402d841b04363992120c6d10482185a68dc65f1d3531c650086a713f92dc62e9888d023618aa3d1c04f1c5e1e8a595ce890b42010450d486987aa21a255cd28f0a692a4e00a85e124c921a636e85d88f4b041c2d9476b8f063f043c247318bc2058a120c241042a042a397c5db1a7d1a5e08587368c5b2ae43c54605815648ba2d6c0170d864924595800501f616b2050c0a100d510f636c843c8a5f0f54734449b8816502220cd2f50b65104625785b28557165c6f6424f85aa40a20f8c59d132106fe2ee86bb1f6d053e0c1824f206e0aec1279037275235c416b8a73057a298450d8b6514de17240c18655069a06fc321864126662a4c57a86dd1c7e1e940818a2d04c60c4c06782ab0c0a126c660828b157604dc04a8a4b2006024c09a81f1029e00dc20c84112781126e1ea8a6f0b9227bc4d1885f10b2245c59f82ed05d607440e681cf09361cc452b449b9ebe1354297853109364f8423286808c0b0c4c131834d10aa214c434885905d6330414581c7026e025409a900285570c4c13184c710aa214c434885905d6330455d81c7026e292c09a8696819f098c15e80cf055506fe1a6824f206e4ea46b882d714e60af45308a1b16ca29bc2e481830e8e179c0df93410c0a002c1ac951f14591816801835b0206041c04a8a2d1b82098c1898a57051621642688e28837f1d1c1279037275235c416b8a73057a286c3ab893f037e0d6c1558a2c837f) (ReplayFast.packedGroup 6 0x132c667c0bb0a6922d650f8567099625544a789591c7222146ec922909d60ec41d985990a6a14cc06f85bb0176121c25d88b51029331679b815901ad15ee2bd809919392ec63ab893f171215e45d88b7e882f4b1c20b8cb91b3647dc3ca4cb1a3de5652231c2c708c60a3414891970e82082467b4cab858e3fec2fe94171fb608248dc42df8e7e1d0c16f4ca58182024a64dc0d70e99320e2e38212815b02b427649f7803a27da5b5c76d16d51c86271872098231db46084c7b814a0aea1e5c0d707951f462e787d0916f135c45b40f5802a03d2559c5cf15650886382822098c303349db46cb80de539a26dc4db0d9524d6379893498bb1c146b044db9f3201ba13bd3bd0149035e26c8276814b09d406b406b814a01aa063c0c700d50306060806a819b033403540d381a601aa045c08b00d50246048806a811b0234035427789b601aa044c08900d5035e13b806a8027004c06b40118022035a606ca05170628ea604c75114e1301e03a80710b66433a601c59914a92ff670c879291cb23944aa43cb87960e447e34be3994628c25eccee31e1201aa5b5cce12b8d2da686890cb00d50326064806a9663002c592c27319a52bfe2648bac95eb14148ee933691cf1e2c30e831111cd02ce005870701652bc685e92c895d71d2415b812f25512b0607485bc956b1b746f946cb89b2162473f86cb2aea0784678844e94ef466414849f78a6a14cc06f837d15491e0e4ef833b156a39fc3c149df8f0e162c74749839c72477a488cc0d0511235e0838af48b23135c99b85070a164fbc1e1859090bf30246f947bf8082281c165802714ea29bc7f981a909ae09ac16a8409100a1eec8188031016a0254af847bb8a36345a3dbc61f00823fcca1081a9004e1eac28d87a714de29d43db82d922211ede30f81a900821eac28d87a709be415a3d5c2d716611e9e02081b12062009c7f994a128421b7c37486eb0f4e1edc91547a7808206c481883df0dd61ba436f80271fe65284a10818f0f4e01443d58bd50c551eae2d08d8b1d0e1eaa3dbc3df031e1e9c769915b0f57265c4f185a12c9238ec27b91c48f4f25544a78d8b16ae18ac5fa87bb1d2d1cee5318e25146d06c654a81b10e071c0c28d80370cb21cea3b5ca7f0c891c6632c82d70e311d1650d890515191cf63b8877524a624146db94848e33453438c8c7a8e770b5c0c1914d18f613fc38cc21502d106c60138c9f0e3201040d8919f182225544a7950316ae38e497c871b8b42593a38cc04103624132381c2d72409181e0c18644894703dc10d829d068512069ab8e7f0db249b207ac66501e9106e7628bfc8747326c662436d8e9634f20e5c2c1059627ca0daccb3149105de6558a4a8267199416c8b0081eb17849f240b18b3a3aaa033c43326a9014e2f180070e0a350c08385b328fa2f8a013c0270e32072c02986690ca219ac0da87b700ce29dc92e80b1141a29045178a3f13f2290c2cc8ea5028a171c1ef8deb119e1b745e78ff50ed6016457584790e72042c11d8fd10d3e3cc2033c7190396014c328866b036a1edc07a80671446272c4bf89f5144228942e38177296e0db425181330e0612142cc8ea50426233c5e78c251e990db601883df12fe272c2d387d11bda4a5451386dd105a227c35e8d5d1ad6101a0bbc7b7004e4ddc50f4067804e1c6402986690ca219ac0da87b700ce436c20d40678e32072c02986510cd606d40338177149a27ec5278e67141d05de07a80670e32014c328866b036a0db44c98a5913fe57d45098031028a217c4318263172a1d14a008d5d0b9a413c129817686db06d4029866b0ca21c6407a80670f6e19a41ef83a318fe0c440998703090a1c0457287a90b2e0d3465188cf11a6235c443888b114a2b7c3eb8131090228444fe8031058a4314203836d0972094c12a915489030f7c2e38b21055627cc4bd8031099e3d32155c26310ad04ce09983650dba1bd4686942105550e8e029866b00ce08e2109c3df1c36328a07ac0270e32014c33486510cd606d43db8a2f26ee1202033c7b726ed009e01380530f6e079c033924715ca1da2033c7b70426019c271871900a619a4328866b036a165c28f8bd901e9084e033802709c6014c33486510cd606d43db8a7704260e241ae85970f521b747b642138396014c32881b50f6e1714a1088c30d7a1bd47c0869a80cf014c33481b51466194451a85c7039628c44e7866b13ee260c27187190f6e0b2c0338a7724ba282c2ad81451f76026c4ae88cb10c6341a033c0530ca219a438c866b036a1edc86d8480804f072c0298669004e28c451e8c070aba2bfc2de806711d228740c9cb571a49009e27180270f6e2f6402986690a3d009e27187190396014c334866b036a009c0c99378804f29344fd8027141d064e029865109c61c640e586690cd606d43db819324ba3d0c2ad8213131e276c50889fd14b2421c1ef88cf11a630cc617919b16c2216c4528353119a44641d18a8884272b2481c419380a6194438c86690cd606d42d380f5a402138c65188cf10b603d45088a2304c60b0410940f59946234c56f88a5119e2f3c1ef83b10b8e181c5908405161e064c07a471983961e643db93770162072c02986690ca219ac0da84d109a6293451889fb1316283c4eb8a21149e25b4018885f172a229493494008cf327dc65189fe8c0f)) (q (ReplayFast.packedGroup 6 0x3d141a885ab29aa2ee61b7825317150abe1a68365055e2ee44824bdb8eda0bbc9dc86531a7202940678a8f056a0d34083836502062414992863d00de370220cc3d5157a1db40678a8f18e210649dc8759127a251c5e28b5718523764734803f0c7a010448285a107323a1c28c8bdb1eb61cfc26986b30d62231c023944b12f110663b682ef153206c41588d8726ea24142d08b450c7a135ca0a80d3083237025a2c4d10ac22d1428c4d87a4c22bb2067c0cf0df61db448286dd1b0e0b5c9dc82bd0eb224f45ab8795069a34aa067c76d0d4a36446c382d315320ca416b93b9057a09dc0c187db0b8a17943ac82bb127e0d6c5c480cf135536466c382d703064d04329800b14fe096c39a87b90b664dc26c3c2771ae1322653d893d16ae1e543c9834d227255841ffc27307fd06c63b681b104fa36440208d87191218f26ccca590d4e298a6c8cd3103631db47c489050b423dac3b685610c7a06c416e8f6329dd32262b08a9904c60b7426894211911361e3528d869b131a941778d878472345632887b526621bec3af8b8f0e660d94250904a982b08e41584bdb94b61ab435789db131e1db47438047197222fc5ed84bb09121f3473488c897b7276c52d876d0b76158431e8041120a47dc65f4b8b96d2296c35991c496d31abc353915495db29143538a40957b28dc3538a32951f2a3c1658c70953343a45084a8f8596281245bc65309821cca44bcc190dd248623f6c93d16ae251456f8d9512921f5ca6647d387621cfc4bc8caf028e04fc7f08cb908d654d23d2c7511716184238cc6e916991b6e2658aec8bef34f43f6827504d600dc38c45af894e1e921aacbdb078e19f439591868563009c1aa8a09056228ac2fb89591bb216f42d085990b5d148e2f18b6886ab0bbc1aa44758b6a01aa158c897143e0d540138a2b0ac228840208a2d005a156c23a8027145615845108897143e135c1aa802d1412156c2e285db0bc6288c0d88a270d4e52dc54682b112aa146c71d8507074217fa23ac4d723ce009c328874d0fa602942918055116e11d4216838f072a2af48f18507151e18fc04a851b0dba2a62291c523071e2cd48f1447589ae1d3405291e7116e0e3c1ca8475151e3f1c36d48b789ae42fc45b8551071a30523e9cb690fa611349a58d149adb048c0b1489789c6009cae347ed84ee34f21aac7ed0352288450f80271456159c1aa865d1ada1f543da8a2d0b3a359c44b4d6d8fda287c0d48a21004e28ac5048ce38136106a602c66318091fb61aa8d870fda0b54135865d182e1f543da8d6c8fdb28246c38a1d0fda27d41aa8a25004e28ac45a85af144a25fc4e583df116a1684510929509ae338c4a788e910f215dc2ba91fd1ac1361e3f683550a362ca41e38663006a10ac213849f0e561e3460247ed86aa199451287ed05ae4dec6e58a1d006e0f7c7c48a2d0b4235b43a480a50782185435d8a271d56258c6c5872d1d4e2f226b6ca2d0b42289450e83df06aa310c51386bb0bba185427a874c98873aac4b18d8b18862f22580cb011c162a8c6b5c5df00d535861608a8d27664bfc9334ce38b7a23ac4748b8916ae325ca779243141122d62b089de86ab0d540208a21004e28ac2b088b526ea287451289df8b32338c752479f93be1e7c92444f78b8e2f3c27b8c25179e216c85592131549353e6c58f4d16410d560138a2b144a28b445a8a230b8e25fc4e583550a36287401b85a107be389487686eb191630b46c590fb164205b47a68b1913ea282433582d72065322e4aa805113ef1684b244355991628b451288b50b42009c5158a2312ee0d5451084d113ee0b5413587bb143a30cc7098c8286ab289445a8a2d004e28ac26b8d4f05aa09ac60b8355291639e415a4d4f944625dc0c7897f13962824a5b95b911320afc3588d4910ba48fc6d282909a931684a324c8b8f5627d24fbc18f1456158451189cb141252dcadc95e711320afc4888955129e1ac43a1826510ba48fc44289f7052122d650f81a91442132c45a8a2d0aba167470e85bd141223b471c8896916b322c45a87b50cd21d9a45ac02714460b5451581a91442287c2b388b52bcd322e51181a91442287c0138a2b0ace28741d884cb144a322c27586a71182289c6148c370b2e3b6a67dccfb145534b67528a1c856328ac2ed8a230bc6289c3538d2d05622824546895512b22f146ec8c57145206c45108d438b3234fe2b085bc8563176c5118a2b0bc6289c3538a9514521d44158893f143e14946e64d2d943a176c51185e3144e1a9c4e589f5113228241778a292a1a0b3455383af074a254419688c685bf04fc16f91569a57060c13b82ba8b5f16bc5164d23893208ac3de4d15a17e16ca67dc97f09961574276877501ca13ac3b88469139633ea44bc4e3099625fc4e5802714560bbc44b8a1d257a3b6c2ae84cb119e30b45c4888b1d0e1dd43b88cfb8a6a08249e748978996009c51583f90ac225fc4e5889711822d8471c888511d6255474385330b761dd43b8845f090e082488a4897804e28ac265856109d60fe467d8897129e25644428dd90a6616ec4cc837d090e0ede1db8ebb0975225e51584cb0ac213ac91483f912fe272c3ba8771041203942348047112e0edc0008e2721ba27da67dc0271456132c2b084e312fe272c7ac88b5258e34bc65c880f19a6222c4758e2699a7) (q (ReplayFast.packedGroup 6 0x5842c58b910a0a1cea25ac48104da12d473f85810ef6058431682a70e77186c7798d6a896b09b4662890b17221b5c0538d591a3a1d32256c59b0abe12d42dd404b80b21b5c025442181223462204c74d134e302c046939d254d0fbe0e3830c8363178c6e880d713e24e2c5508d50828309ac204890712c22cec4099024819f1db421d93b903622bb439d8141157a4dd448284210a3619a4067942118961cf4560937b182e31c45478a9907de12cc4c885c113c6296c47688eb11d223d40a2885d1b162e245ab87d7112e484c6b043ef8eda10ec9dc8141157a06c4576873b26f619a428d8c1715320ca401a8c711582033c3528429256e0f542568b450e6e18f412884d712760fbcb0888808e771db421d93b902822af428d930e83631db40d8890508764ee406784e3035218f426585672842169c6718a990b7a23ac16a8cb683631db421d93b9019e138c0d4863d0ace37a43b6843b27721ed40a08abd0cd206c238cc37704a21ce221dc76d08762a0c482443b884229ec49e8b571c9624fc5c4873d227655045c541dd865a15dc6e341418e321db448281dd07f2033c0a093b908425084625873d0ea20f7c49f8945127a30bc4528adf18524f445b8823528922d9c7658a89111e333421d83a510811c663b680410c7a033c0a093b92842312c39e89aa846b18ac11a862483bb033c3b6814127721084a108c4b0ea20f7c26884d3127e251449e863d114a2b7c5ab804127a22f9c31589051fe61c643598f4d19620cb416787ec834736e43ba414188421db40a088b50c7905063b681a302822a6416a826b08420f7c0679421189601044828c4313c6296c3598e2521da1bac3db89f718e2228c0ee8d4e834716842cc88c88283050421083df07f2033ca10876d03461a9c45089050e7616843d38b450c79228621083df0eda010431e84f78b322d120d1c14111424aba0a0c4210eda31c4547814102de068c21080cf28421db445a863d008213da450c421019e50843b687b509ef24147f98e24834700c421083df019e5084625873d0d4a1db435386b3028a278c8a584f7105e228448381a3080e2f9c12884b30dba1ce43da8d491209052642e8c2d02920a220a0c141019e1db45478c7108420f7ca10862b121e20dc4838b890e7a00c45cf94010342122c52d82531da62da2560c76d0f6a16844824141819e1db45478c7108420f7ca10862b121e20dc13e88bd121a221c483885b17120ca4625873d042643ec3a18289051605040738c96952304146fe4a838ea2033ca108c4b0e7a010445b863c93571d4445bc5990ac224fc4a38b891bb21dd4104888b09a22b046aa888d0a6a32e417193cc8dff1abc755915316cd16ae2b68ed08843033c6cc42af89a22a0a0d8c7d51531033e3b68421120a033c1578c71151e06c49dc8753128a24f45ca8b570b56094c1a98795046a403a2d5c753127a251445285ab0e7a1bfc5c5832d1b8d1cf635886ad14b51bfe3a9893d128e2ddc4a288a508d616ac9fc8b8a8b572d5c1ed87cd1c8d0fbe25584a50aa106c6157842105de30541f786510362033c1fc82af0b56179478383971ba116ae32883f11a7619146c4818b05622f6c00543ef85de2a6432882af08421db448281b1019e12141f78d3b0c7e3c1c2e287491b120ac42d5863d0b4e13442b08b45192e0f5c4aa894f12b221545ab8dd904ca21dc6aa803f151516ae03a82ef15321db4210890516f6034c8c88ef90ab60d3482a8c9687df0bbc54c8651055e1db42108905019e0fe41ea83ef095612942d08239168a0ac431e8a910ab2505406942af884206c406783f90d4a19543ed84190e92179474283f11a7a0aba210c1b10d4a1db4020863d0b560d341b2836306ba002c2428d152772108420c82cf0c0f0f543ab8d4b127910863b68c71151e10843ad45ab8d4a34542d585970eda010431e93a7277116ae0d887ae884325243eb893f17122cbca6a876f08d62ee220cc6550c0d0ffe3a491b087db062ca1790ba83630fb41778a990ca21db437d89050dfe29fc36e80cf07f216840d88cbf05622584139835b17121cf42b0863d15220344a0a8ef887db1db437d890514fe1bfc36e93b919121a9c3a8893d16ae1e5475e834d0c7a0ffcaad42af8eda4ee416786fd00ea24143ab893d16ae0abc3ed93330c7e31c40c483ef0b56029421042af8eda4ee4167875712921f5c49e8b5704a201d43a485e70bca0abc63884210b550abe3a4818327520aec54c834d241d033e3528abd0ca6033c15780750dfa22dc260873707da1062210c10b042e0834918830d069a034c5c2863c88331db49dc8a8f0eae24fc5c48419120a010431e810b0ac2083410b89dd165d10663b6878f0f710fb61578abd09820fb4067865305de2a6401a92610852146c57642af957a194c3b682af07d63c1c36e86fb120a106417785a1197e25844b38b891bb23cb457685c10a3612cc21044198eda0fac3298f070df624149dc86dd019e2a3c93a42af957a194c20c82af14fe448400542af8eda0abc54c8d871b224ee44d58c569b2306c41584d878ca634e45edc35b18c12d663ac8b591d790abe3298d390eda033c54782ef27722f6c3ac893d16ae0abc63089ab927e2e243b680cf151e31c4597876f0b5624140208b4f0c7916ae49f8b89165e11ac3b789490fae24f45ab876d1356) (ReplayFast.packedGroup 6 0x35ec3278c4a92bf019455b8ef30b0e01044af89f702c20574107821b0e92177ca6189ab81a60c32047c041011e26ac0bb4a7782c22bd430e49f7956e01948fa49ab8cca023a4afc06517221872464c2c914e50936020824d05530b0450d424d857a0104464824d02be05dc50382d114e509369f382a900920932464c041059e29cc0bb8ad30a02327a365c2d1140d01961d0855b0082160452580650bb606a49698a7280cb019455b80410b02292c1d0855b12be10f40bb8a07143629cc1638b7e852701bc3658ff10aad047e020811f143629d458e8b890ee21a9448288c90bc20a4a464cb7b135601043dc806f13ee177c06988c91d72344a4fbcc21208e43c463c8fcc93571924047411f808229d45bd8a731496315c49f8941008229d458e8a4b16c22e243ba8e350082292c53a8a6f163a2e243b886af1346149c4d489d516c213ac4468469023d252e77091ea92832e24308490f8ea215746f048fd8b9a099c42948e58f961f9c40a8e310f8522a654d877514e9031603780fb01ee03142268092800f001c97a838890e72e9451647bf802a17ac25446ff8d5a1bfa3a2c21b01ee016a391c0a50e99101e97b86eb06a64b321e2c6b111fa224a1aacc3b19950a964dc8075190907ce2ee89330d86495430a8c85078a0eec03a89b9095105de0f981770cc60d5450d84070a360f1c4a582a52526304c2158e65098624b2203c17706aa286c0f28027163a0f2e0d48f431356358a1aac02714ea05dc0f9832906aa2c74472435592960f1c594851b0cc64df41aa842708561304395878d180905de0f98a0714c20f2c50d8177004e00d4391840729851c8e53a8a61120a2262203c6691436009c53a83290a361d9415f814508020e8491f89550eea156c5418a9a880309cc391842b216e13044a98b2506b6002a134c3d5084d05de50383cb14360b1450381f314c20f2c50d840103520ab40bb8a6904d2099452585c7028a0fe44f789a312ba0ecc1d58407155a21848f98c98880f0eac6838aad23e509a653083cb0802292c0d482ad02ee09a2202c145057e0ca464b889912222554359826510ba29dc91f4401940e29841e58a1b028a0afc0138a75065210045258b1d12221d0c1d144018796286c0138a750652281c15f81f30cae29840a2851b131a3e0c2008a6f120a1d142e489551c7621742ff8291074202549be8722880307cc32b89890802062406b44018bc6312c1e5c2ef14c229a42e381f305aa009c53a87bb149627540d48177196e3d0c6b141f383e6286c51e802714ea0f2c0f28a69116a295c16a81a909ae0a9432e8c1308fe306c0b0860b0fda525a1e5c1f314360bbc0f98a1b004e0f2c5038a6114ea0b2c51e803114d20f7c45a8a5705aa09ac26b8401162637cc27287be8803200c44f80b5080a02541d08eee879729d451e8bb5118230a4177894083e7281c51e8031058a07cc52589d5013602b40138b1c83e728f45ae802714ea07cc067840083e7009c51e83cb03e61a94200ca75140e0b1413e89ef06522a344ac895b1bb21f5c8fe93b3127608a411c887287972d740138a7514de281c1628a3d13de268c4178835172a2e246ec887f06522a3476991fd276624ec35686af16bd07ce5ae865d004e29d45378a07058a09f451e803113de268c1e5895b121e22a40f98a690bb627dc6879001074205b409181370802058c0cd81f71da62a341298d7c83e71974537803107be2fcc20384050dba12cc1d087371cca09440f943cb804e29d450382c504fa28f401889ef0fae0ca41e593b3127608a411c909710e50f2e44f8b1310c62d7432e802714ea281c162827d17b6176c4fb8d0f2002048c09b83cb162a4f5c1584bdb8fae009c53a8a6f04fa281c51e89ef14d22fcc96d82390dc221ca5aecb5d004e29d25aecbdb140e28f40188c71114e2d7466883a1080932264d38a6898e321845ed85dd140e0b1413e86bb037e334409b893907820f2458a82b12a7a12a25edc02717b629d2625c74d04e6530a5aec3d507be2d745344bdb940e29840a28a3d13de268c194914b113221f447689550d621acc49d8efd23fa3b4c5af4873865221cc77e494194d206a44a049ab804e29d45258b6117124be45cb8a1b05622dec52b922d135648a25dcc09500552e965e58a1a95db37441398f0901ae07ac2548cf115d9102616a826b1a6a10225cfd1d7035123964728c969717305c50d44a98d3a1a84254844e95db375c56ac30706b60d640054ad385b23c0255ecabd23b51f763ee8e909583437c6c988ce957b146c9ec83c701ae048c6354aa980d60a8a1fbc7490bce179403583f68b7309cc2dc4a998bca179c035414185aa0502541c273189e135c6e890cb15a6034c59285572322002c96f8e3293ef192c7cf49ab812a0c4401549a78de61a7247ac3ab0bf923264648f410aa6155c253800a9193034456a48a1865e43f48b1446d857e094c1a986e708d921063de91f72279204e21a8ccc8f4f42dc4a945b995522dea17dc4d728d216e422286bf0afe155c17d80d2848f091c88087368c333f1c30c861502461c5c708402b84d600aa323c64705761c3c3b4473d8e7a18b673f833f0c591cf6662873d1722029c1a0850f0c261f8a39ec7a70e7a2e943f6c5e11ad51e9e662850f0e7b0f24ab2462d9cfe058431687e28e770f0430d462d9cfe)))) (q (q (ReplayFast.packedGroup 6 0x3044f34079887a00ec01e805d00be00e403c9155079604dc165803b00be00f402e8039238a40d44178bcf191e257a03cc0c113ce17641e58137030a01e4223819a8bb30794337419b83ca192c2ed818f00fa01ec0cd816d1a1d111e41a8dd90701061601389eb0bb601f403d807f0f1e1bec6a989a91c220af42b0816d030a170a060c2d1088e0f2a03cc0c1079601e42ed864d0c863ca436e81230df627bc0b689e7026e17642d389d700de1d322ecc07d00f61e4c4b18831059a066a03cc64d004e19f42ec89eb00f2274a0c2cda9033503061f5864d0796176c0c780c113ce009c0f289eb0cfa274c03c86411f86048c309849b030a058a03cc5710992176c36e86fb00f227ba33ec64d1f062af438b867c90ff03c404940c18bb60f2c68d83eb026e01f403d887f138e05840ac805b01420b343ab8945127a2e545ab819b02da0fac2ed824918b61b7453f89ef01823af4049806f13ad21fe2ed83cb026e01f403d82c718ae251449e8b9516ae066c0b6824918b61b7465a89ee879700ec02f803d00ba00e421e91c50796271c43f89e714ee27ac55b8a9b13b52ade16381451c922fc481a4a9ba0021a9443f89e70796271c1638a7723da27aa53bc3cb138e21fc4f389a7858e00ec02f803d00ba00e47d59155028a0f8a43fc87f12bf009c4f5487f879610f44e3803b00be00f402e8039238a1edc439c329057e217e91c8c548f6f017c02e803d00721a945b485db21690f2e1e582ef13cd0f2e1e580950c6b0b445de807b05a202d226fc31118a90f2e16883cb054d0e061c089ee888f04dc1f1443d888e0bbc21e84df1ffe276a26fc9c70f6e27ac31a898902da137c1948b9510fe0afc62a44df828a01f403d82c5033510f60c78939026e1edc4f589c70c6a178c03e807b06520afc21e837713ce21f443d883110ba137c0cd8289139605b413086412666190c56a8e3f1735208e2f186bb134d10f616383e38ea62d2481a41f392660f8c21e86c30c2a49540f9847129a639fcab243e387c62e023dbc027088f279c166863500fa01ec3ac8945172a06840b6898884771a7439a84470476042a31ac2cb0c6919be15f89c68c6b18d432889e68c6b19240c78759128a2e5445e83a3a06a04dc13583cb07460a9a1e5c3110eb22f0c62a43a3812a01ec5ff439594ea528474e42ad82963e52105d2350b7905de0bb856d0ad61faa0bbc7750ee20cb435887ea80cb01940bb80270cd6082c525866f163a0ab41d18b8a841705dc10581770cd6305c032c177072a082c0bb8a95072a05dc1058027072a146c51e8a6914ea22d452b84d700ca05dc16c80370cd609ac439871107962a0c627874d00d602bc8f1946124110f2e1ca851b147a29840bb82d914de1edc42f439582ee292c28f8ca713aa2c741d18a1b05de0f2a18fc3950e2e0e3431a414b85f234c4411818f14ee007c4af886717120c7c1318b4f15fa1dd4103846b0f9620540a548c987421442411c85b063a0be41bf84df1191052e9c08a7717122bf4103831f0eea11ac4af801f0fd620fc3f388230f9620544338263029633f4b1a4a7790b644ca4fbc99b151526fe2ee95369153165c29d42f985f2010426f885b17120c7c3b6826315fa1dd4352855b103626fc79f88a913ee0b2458a828b026e40045279117012a131c67a93ec93ef2e2402088a91da6137c18f87751e7e0be44df876d1036294416485dd13162e2418f877515fa11ac352895f10ce216c1318b1515b2081c1e483c1197212a4407906c85f3010426f895f10b62e2418f88a914a6262c17c8ed315fa1dd48ad846b155e2124161875917864c2a454cb8921c9137e26f88a917122bf406788670d4a21963da8a7689bf137c4fb8b890eda219253bcc370dea1ea41a68107282216cc0e384a70d3d137e1bf84de915322a44fbc04106fe216c18f826313ee010426fc4df02ed27de55d8a4a91af4d2c46b48a986fe2e2418f876d13ee22a227ac3c109ea1c8a4fbc65d0f6a3e243b382bd05c3216c58a8137037e0c7c13182e112be2e248728c9713f6294457e8ed308d62d1c834494b87be310a432c81b179520962f189a686ff2e245468c9708d6219c1a8886501c6098c857895f063e216ca08894b003a1fac4128cb905822c540898d4106fe3afa4afcb8912be43944d4495f80fa0c7c1a8924506e5252e160828a8be7172487045158eae251c6ec83818b423d6a1bfc5f3226109361bf8380823f15b46e3408f87722cd42864065808205dc03282d70cd6053c0d4933726f600dc26f815b14350196032808f023e0104126817710e6145450d487385ae079458081a88a2b05dc13e84df20990936020817705ae2dec580820b89be286a08fc20b00ca0104539808f14ea09342ad89f7023e4cdc0ae861d0a0a53f450d8dc706220c7c4af8a2c823f010453a8755127e2e2408f88730eea057c28a411f9712010453a82730eea0c4408f420b808209340328a7514e61d6449f8b890ab61dd41888a77153609cc08fc11f2422082c9d8835b12952a6e53a8b97145929de020806514ea156c1268a7313ee1d6449f8b890eea0c44047933712be530c1358a7692bf023c4fb93370082019453a824d0ab609cc53b895f143527de032804114e629d4126855b0d4a00924afd1c914e5023e324808e80cb010455b80651de601bc4af808f0bb6) (ReplayFast.packedGroup 6 0x1b74273417d82fa13fa596c0550302085458246198bb61862594c52718064afc73486fb162b0f540434b118062210c04f4b018cc22bf61698b008ed30d8c3b44af58946186a56eca071a4a27d256cc65f20e12b4eb278a1a9583062415b4abd86ea080441a49cd941e4aac510429381a60a4a182cbaf060908fe0af82d3047e4a8a3f2c6cf0c39087e4d189930dbe265a039c7e500e6135c596844d0bd242fc99b81e329c6087c8dd47e580e60054068807104e60d6c77c41b7819e1dc2062ca7314c24ffc534407381a201cc3f2827306b645d2039c07304e6135c08389cd018a42fa039c4d704e601cc0db8107139a42fc228805701a20c3c630812b27de3b842878c6d05320ae255dca7119fa2972062c0d1061245d422289e1018a016a55bcdc3106631824d5c5df0bc226aa558c37900d52abe35786ad088d2a96ae185990082294a54dc53b0a6e4a0c2b184de9517184c4594a89a25a111a53bccd114d90176023805c93ef2f8c52749ef9d82290a4f5c625088d05de50792dd141500e601c817693cf00e44fb49e3807246fa472c03911c91f4e01c87d293b700e454546ff80721bfa420c0391081101601c840480cf00e403349d7807232aa231c03908c5274e01c8d22939f00e464549cb807232c24e3c0391a91105e01c8416875300e41d447a380721e8a1ecc03907b1091601c8244938700e45ef43dd80720f724d4c039232d269e01c93ac874f00e41d3497d80722a924b9c0391fb525be01c95ae92bf00e46cd48f780725512463c039190d22f601c93e090e700e48fb486f807244fa42fc0391ec920d601c886e905f00e49964821807249ea3f9c0391e951fc601c92948fd700e446347e9807225f23f3c03912e51f8e01c914e8fbf00e48c147cb80723f9a3dec0391f251ede01c902a8e4300e4856466f8072425232cc0391f8918d601c8a888c5f00e43f9462580721ef2309c0390c5d176601c87e880c700e4031451780721f2a28ac0390fd5011e01c804689bf00e43f3447f80722aba223c0391971110e01c8f4c887b00e43f844099b1a37ca201c0a301250f1601c8c2f0b4e159c3cb8eab10ee18bc45983c51856437c56088cf07562b721e2c0390b8e169c2b383e5078a10e461885330d6622244ac8d9a87c70f7c61543cb96d61dc21d1ce3b16950e064f884730f7d0dfe35184a719b50bee5148399143d0b165108cfb143d0ab6265855d19390a1e21d8eb2847f1b3c772413182be001430e4127a0e2057473f40e18072158475987750a6614d4104845f01c246fa061c65318de08fc5c7407f85aa1d2c3a38409255101f66228a3e80f707ac0f180cd0186110c02d407980e62b5202fc02714a501764598438807b15e47ab401b8072006c3ef8032807700e400d8ab0807301f44f381270072275c0d48079138601ec7ad88ed11464dec0984039850e27ac02e803b00be00e401e812719d201f44f38079138601fc293807b0ac216fc47688eb13be38e45c489cf26f6274c3ba8fbb0e420c445dc89c6824f01f44f380791386049c54a89c6824f01f44f380791386049c14389eb0f1e0e0415688eb069a0dfc9a489ca855b01fc03d8eed17e90a1e03e802713cd049e03c89c300fa279c32c89ef024e27ac3d892ac824f27bc03e89e7135215846a9807d13ce01e44e182bd05b2271c90b8126801f1d1c00741a18c5a143c1e48f8d0fc5066e3f6850e829b057c68240c1818e016a03eca7b128e37647ad807b8b3216844d440798182279c16882ad13d6066c02e803b00be00e401e807919d203044f3875312921f5c62a83191396049c4e3814d00fa0dd43c8834d0dbe278c03d8945172a0684311893d18520e6476589d305f6275a0a6c05d0076017c01c803d00f233a406089e703360ab44f58753128a2b7c3e08d9700fa01ec5ca81a102de0f8c4b786350a2e2ab43128b67104224642e386b5029a0a1c4a842ad8182279c59e80c113ce0ab41d189c6855b063c03f827d055a25144a38949172a37643eb88bd0d9a2c42156c0c120e5066e06089e7059a1d6415680c113ce0b344f7819b13d6063c4a28949172a1f5c45e86cd09be3482156c0c113ce0b344f7819b13d61ecc9b487590ab6251c6ec8d54833703044f3880b0182279c168819b138e25243eb8945172a01f403d81a102da09ac65e8374833725145ca89ef0182279c03e807b058e0ab40d0816d1cda272a060c0c112bd049e1948c5481830b2c06089c7024e307481f41278182049c43e416785aa11fa093c831138e01f403d8bd5034103060c7827d057e0ca462a887d106222f406089e306520afc62a887d106206fc09b903481830ca415f8c5510f62e2443e88a310ba20c43b6805d0076017c01c803d00f233a403d807f10e61a945b48c970182273c81a81371cca0e841ef84028183156c32e88f70352206a03cc05f00ba00f401c803b087a471403c82610182066c4e3812713ce009c4f5832910e631543db887d026e3ba2093c19b138e03040b38127134e40044f586a50652217a093c19b138e030403c8261026e049c4f5832926fe3152093c19b031e01e409381630436059c32487491f8e184c0608d210a2a27ba0b3c19b138e01e401d805f007a017401c843d238a063c8aa8ab713d6269c0938166833709ac03c41858772141a060c079058a09ac4e3407980f2)) (q (ReplayFast.packedGroup 6 0x1b3c20e42d98e920b62202c09d12f90b8634f80d308962cc216cc5df01a6581a159c2b30b420192159c0410b32001a120c9311279085628880950e8e13ec30d878b026e0c4468f41df812a23220e1c74104ca335c2fe41918b162f3206dc5891cfe16049ac80db03bd05362c48e7f0b0207843df4149858e05145b941418e8e142a07ac66d098610aa061c3511a1502860e08215038501f619592ff12a1012632986fb01860862003c04913f6001c526802714aa01f450780a1009227ec03e8a0f000e29340138a5500be1ed437a87a901ea0d7415840f5857e26b444c88590d4a2cfc432407d85de293c0038a4d004e295402f87b5009227ec4c5807d0cd228c407a82b104d60b541658319028215d42bb814910fa23b41bb870b23fa09544f5414987be00c416585c71146362c0c89097099e08d409d89da82830c645cb8daf034625542cb834d1b162ad43d640f585de017c03fc7b505ba12bc25b407da0c2017e024807d056208e40328007149a1d3c02f8a5505de293c03e82b1009227ec4c5910f12ee101c16587c50b4615d42bb89ea80fb1d3c02f8a55000e293402489fb00fe283c03e80a18c7a226203ec74f00be295403f8a0f065201940038a4d00fa28fc02489fb131609cc050851b0f7619a49be876508020e847a18f691b5e0d342ba80f5149e1bcc2f18e95193503d619482bf028a25dc91f89c6814301244fd8a0f057e001c526814514aa262c51888990d4a1acc35881b1149e0ca42d08149138d01fe032874f00be295403e8a3f00920bbc52780a114a20b5427287bb00fd02860038141149901fe26390ef01ae38dc59189f680fb138c032804913f6001c526898b00fa293c1708a55103621bc7f18cbf17ea294436e834d068a3a542028a0f00fe139203ec4e30e9e017c7a1879910360bbc03e40498e9e017c050881b00910286957814d141e2a54527814d141e0b6405082e114aa0f7c0038a4d0b8e262c3da80651e8638948768b190dd603d20a6c00704fa05343818a4e829b001c52685c71316009c3da8a5500ca3d0c1948f6905ae0d341a9834501420acc1ef90ed01eb05b44e78d8b164101269578049141e009c3da8a5520ee325a050c74f1462393c8ce40499a6e012451f8bc11462001c52687b5152a3d0c52783df0b7a23b46c58bd51641012602482e114a901260248a0f21aa012450780a1152a293a050c049141e3d0c271879905b2001c52685c7196e358a024c09b000e29343a780491462406c4c18240809336ec52a827d09c61e6426287b11e863112003c00700921ed403240498142001c32e80f50092176c0f2867d0c320f040a644f581462f7a1a4c5db0cba19f40a6c00f0e45012607a82e10f1e197405089fb05962954527814d141e0ca411c82b104e6059c52886df0b9e220c1a684f50bc2012430490710691182649c8fa08093177c2f087471826182405180c70a1e012418444f585c202840a6878f149e08e41588a55141e059c52884f50d4a16be8208a8c89eb293c170814d01421e3c11c82b102ce29442e786df1bfe0d267128a3082cf177435d8aec829b1974050824e81eb0b8405089fb0596295451f881b24c21f1450782b105de09b407a81591a0504ce96d86fe81eb19740b380a185c22954332814d09ea03d42d78a0f05b2057c01b81c1038a08f417781bf02b6206c527813314a2382c1358cf90bbe1b7c05580a106220d24468834d1df116be27a8a3f05c2498452a44f5829a28c433282e114aa1e3c16b8afd141e3d0c1948f69069a0d143e7827301ae20445288eff1296293a0a6c14d141e0b8452a937b0973498451f414d85c229543c782d91782053440d8f43062236ba170c74f00bd001e3a780070483017c52a40079b9619743ea8a0f0cba1d944fd800700ca1d3c4c59261147e393c7a182e1151a1a9412085c50bb61774527917714a10b861948daf0aee15d44aa894f12b221746168b571bb243ec43b91fd105e18d2003c02714aa001c25b83190cba1d9c15e8e5b0b5e29443a7898b1b9642044fd8a0f04c632541708a3f100a21ec4758e4f18d224ec38591fd012e09543128447155e15d425c91ae896f0e241584007896e49f415e85db0c96235c5998dcb0faa283c3d484111aa2001c7e382b1074213d4131831322f628fa25bc597096e0ac4257c35d0f5212bc7e88a91192512de6e589fb0e9e262c013865d1cb6420452a8a0f06320be41318c95100a21ec4758a3f0e1624ec85e85c11c9e0f7425b86348b5f177435d8c370dea1ea42d7869a868301d403885b281f303e41a082a2905320a43174bf18bb63ec430b4be39116233a421d0c521ba210a3e8c3df0fa12f7e063809297b7073c0e6806697973e7410c49ff94ce443c4ff4bc3913618ba5dec275056d2ee6331878c976b2bac3a6478d878e109c215849f0f1a45fc835447b8f6a2bcc23d84a104312e9613681eb19352a2e5458438973722ac2234b8b878e435c331917f175e00d25c0c34f00cd2dae2c48e7f0efe318a093c6670b162e440934b698ed20ad25afc0d70a1d06ae0d580d696bb01d438086968c6301643184b4980d6142a351c5e30e0e1a8a288c5110a1a39fc77980d690d717944354b3d8b121b4c1e195d49367165c2ce8d4714a5003e06b8189001d097e87883d11366097a0bec17d01ad1f961e487e489ff) (q (ReplayFast.packedGroup 6 0x1fc109cdb10561077e2b88dae82cf01940b3800703be0b54109859d0ae20b843c986dd1ac6167426585711712222c65b8771036e14cc2e2928484270b5426585710cba39042ce8f8a83bf15c40328167000e16747b584cb09c6077c1098423192e0ca44a78dbd16ae221443b85330a6a124c2ec88150396106a211c5710b3a3dac1588ddb048b09cc3cb8793069a1b749158e950d7633442ee88110d3a2a0404881e91bf9084e0ef806502ce001c2ce8571042625ec5088a131aca4b1c925805108fe01942ce8245084611ee3748168842715c403281670db6001a0efc57100ca059c003859d1ed60ac413981df0426187c2b8806502ce001c2ce84cb142216f447588e91712328442f442380ca1674170c5711bb50916032859d0ae22fb2109c6510ae201940b380070b3a3dac15882730996176c69e82130dba2ff2109c5db0ca20194271808704920f540c48fc3071a126c5968163199240020b3c0650ae2138c0d48b7b05de0ac411c95e909fe059a0efc59d099615c43b68c970652253c6de8b57110a1e5c43b85330a6a47841a68493016e375c31a9175176e016c06e80ba8397037c05d41c1817a06d65db863481e703cc08640a1886a10bc0e6897c805b11ec050802d05de2864524851100be206c4938c58805b028423d81a914ea206c493802d11b62862016c0a1149206a423d89271036017c265802d14be299c2e38a7504fa0704502949312ba0eac524899f036a026c7b388c118562c4c1f38244838302840d4847b124e206c53a8ddb17ea0d3423d8a7505ae0ad4139955c833f0334184416990ee18d20b3c5f7035102a676f81e305c102860548a67005a297c0b3851b147611ec53a85a10b8e43b4a7d8037133e067c502866b014205b421181cb2c222432050c2d7177a02840e08b1902d1072e0548a67005a297c0b3851b147611ec53a85a10b8e5174211821315be13444b28a5517ea2a0caae419f8b420b2c01887f111d220b4401889f217a02d4267893708861fac0cf416788f629d42d0802d14be02a453385c7133e1eac50284070596059c0e588ed11d220c46c58b570fe2560c7f18bf50f2653ec31186350cd24a2441d8c171432557416e81d7224a1f7a0e5c47b0f56281416580a914ce29d42d0899f0b7a17042ad84b3039628eca7d80310fe2200c44f80b503be430a0e5c0350152299c0168a5f0cd2461c60b83a129262d2a0b3c5a111f224045ab87f11bb20f7c0e540a982ce02a4502436d90e6111a0b3c02d152a1c0a054c47b14ea509c0b383f9015223e44808b571bb221dc0e5c5c1217a1862054c99f005a297c0c7803508f629d41778a190396524ca1381670a36138c1b685b916ae0fe40548a2b04e61e4c331804500861ef453685e31c6e326a331c79310ee18642e088ed10ba31cc144832709be1ef444a89731d2518663e681e48b7323a442c85c1217a31cc14484b3064e461c22383a11ce10db61fc87410e860db42fe85fb074211a48c381c309662eac875436d91f224045ab8bad1bb20dae43b824f8b8242f40f2c6252b4d059e23d8a75284e0bbc50c802d14be19440548a2b133e28ec007824f02ce1d0c13281e511f22d5c6148bad10ee43ec4ed41e580620bbc50c802d14be11ec53a80a91456063ca4981cb133e30942fe85fb0f860ebc35281b114da1b1c26f809717ca1e8a0b3c2ef143200b452f847b14ea19440548a2b001e093c0c79493284e28ec4cf81e502cd093e2e28dd083cb00c4480890316ee229c6ec883710c631a484b90bd126e3574639847f04a618d20b3c65108f629d401682ef031e072c52f9493143202a451594271476003c4cf85fd0bf60e8435281b114da1b1c0b38c69012a025c28787bd0ab62fb20b3c8051012200c42d8b9516ae0a246ae836b17e900b60f28a3b08f629d4a13836d02ce135c0168a67049e09cc4088a6d2942513a127c02d06da11ec32e942714ea0ac4aae8f4512d21f5c5738afd049d00b60b3847b284e29d42ed85b9056255747a2896712d237643eb85bd005a2b9a0b3c1e5147611eca138a7500be059c4ef85bd0c32299a0b3c36d0cba059c57e82d504d62a8c01692a882cf11ec02f836d03ca197453a8a191f3628ac13981670bb634f41a4cd0f1f860f041a4416788f6017c53a8a191f3628ac268836d03ca509c53392bf185a258c7f1816714d90db623d865d284e0794524851f182e28646b4851110350c7e2ed8d3d17461a341b6831f0149186647688e9185a2d5c76588691d79144623d8a750c3229220f2c5110cfa079416a8a1905ae11ec52494271ad208e440d8b7b1455079623d851114ea2634524942703ca28646b4881b0c332dec8bc82b08a23299c23d8a750c32146c0d48a490eee144447688e91c722d5c4668fe3074229da30cc47b284e198c68b8c1726fa28643c681a9149235a4288c55b1036146c5c544fb8a364dec01a878c88f713ec23d80410f1e144428d8c03103629244ea8e1d20c22862288ce5b09f719a423d44c582460632257c35d1d2911ee7c484af1476010400384d11806131453392bf11a62b7c7e8847b0dba1bd4af544c58df61d7c1a0847a895f28ec020800709a2300c3da866b0cba19445028a5f14ce171ca7d8c831bd605b436e8af3095e0ac47338b19143112de03883611df10e3e2ef838f0c2910ae1378e52883b) (ReplayFast.packedGroup 6 0x28841ae827305d61d5c49e8c29127e216c5c48bcf1aa20aec06b818313f635e4526814510611c160038a5514a60bac3ab893f16c24be451f44a5800e294c04286970b2e129440d8d72894b0be4510835d04e6129452885e30e0a3a545ec44a585f22884139800714a6021434b8a5505d61d5c49f8b89094a293467e8aa7062204dc77091a115a112962ed89c504ee192400742f9800e294c34b8a5505d61d5c4a487d705f20d3484942f98d2e29540038a53010a0bac3ab893f05f2283c1358b8906823a446a884a48d2f1a5c486c7b3171d1a5e042859706ba1a42042c00714a602140c189fb059a38840038a5316fa2954042818b0312060c0888a2117120be4507826b094b29545cb8ce110361a9406b8ac30c7a09dc37d8c5f2002192404381611f3a1a5a042c11114421bec710824914aa29341758319114e24fc5c48cfd19c22944352808513da129462e4903831a330a20bcaff082e0cac5a04901819e3382473d20309dd0a7695083c90c36056414e8b5e91b7176c6e8864f001d235e018809e8f7f0c5c1b8418581ae06143df45f78cce17da469c06b05b52196963867c8f6b035c0c287b48c0b18145d444a990ca283a248d5310951022e06b80570792143c59a90b701160c22060c22f08b901ee0f481e300f6002c21f90630181117634186850baa11742488b9b086d2326358847e914f001c3ac8a529147470c26f489f81ae2e4c3da48758b8e225c4e542eb800e0b3c5294231800e315c52941c18626098c43e887b10ba219c14582eb298e08c406f81c090d30b74432c00714a60b0c3ac8837944224fc0a58a55106e165c431800714a60b0c510831312921f5c52b834506e120de510893f0296295449e8b571e8a295c348ca210f66001c529898b0d222e3c5278865141e098c161831318ae24fc4a38949106e216c6ec87d707ce33041458937163e336485e834f262d21963d9800710ca294a348c00714a61ecc3488a0f10cb35d49b446918ed20d340038a530f6628844c5826305860c4c62b9223127e24f44a38949179e216c6ec87d71982489c1b78251083e1a9436686bd149a29443488f111332111a431cd0d15ca1da241bc31312921f5c49e883710c6495c3d448638dba1bec8848a4e906f001c52987b314aa315c17c893e8eef0d741398411020a1dda164c00714a629342e585fd0bf6134c1648757127e24f442d8c2921d6165c7a188370c7a38a49a88a20906f001c52986f5158e33045104831a2b6001c529898b22c60a2467e877512a21d0c1328a5108d6111c55685fd06f614642cb896b1e8520be0038a7b14a520b65348041149d19f63ab893d175a2ec44f543d384f20f4a326ca49091e291a13bc5db0c9a19f413b874c900b42dc3a2830c8f9f165c4d88f428c9b19342ed83c70f9e09ac13a8fc68f9f176c3a6867d975e19343e7874b100a19f416d4805856e0f1c6bb864d18d6060c0c48d6d0fab035c6bd47cf878e035c0ac8c6a8f7f035c283850b0786028c02d47b581ae2d220d0ccc50342140c3f6861a8f63018c43a47ad8f1a31fa33dc93f11162e242b08eb30cf622da3d5c6a50d8a254405391888cc7171c59082351051006664b8bf90652244400c82910e86099429a85331b7a037c24986628cb309ac56142ab8bc627120c8d3770f1a28a40208a530622156c73f81f703222e3c2cc8a650f5629ac2e784d1142e098c4cd82ab10aa222432c90c5170214ca3d5c6f50f51064673f821703221e8e3b4841f883e2b923c6d35326a10d7e1b0835f00161c0435e8ae5094e1a7c17a87848eef414497a4767976e072a3afce210df62e3c20c84ab0ed113a63b88775258e082423489e2845308a41bb42478bb6208c379824688c70cb41bb43a987521d9c53243a9831e09f41d4885b236d0ea60c7875f08d61a9452c8145057e09f42ad899327e61d641d4893f127a299c5e78b5718521ddc52181450ae6275c27484628eef264c9a8878b14d20c44144916305221d0c13285fd012a0e848f2850f149e43bc6fc8e5510ee43ac4ed43a988d60afc3ac89490fae24f4614893f10b62f3c0a2899306521acc144916305221d0c13285fd01ce0ea426f87c306f624ec28c82530cdd1d9e52c855b1326009c5338b0b0ac215d42bb8a43000e0104534876710b2217459f8955151a456c06785171506205451295c5017a531a3b3c02714ce15840038b0b1486063c13e93f30152033c3afc55b14b2051415f818f04fa1d7c8b389550eee216c49f8773070a1d9a3bbc145057e458c67b88990ecf29940138a668ebf2964188832914ce009c5328cf72c02508239cc2b30b791c8e031884c8dff17843a4893902c626ac31846db8a1e025447346cf94ce3f5c7594565885e15942994293995a07fc2db405f8f2e1e4cae88273069a09f43b6926b0ab6158402f81a909ae37443d3850f0726583c1494665a2761b945314663992e253c442887702d218bc5db9283199d17663d3850b0bb214322fbc15d20e1176623e859301e22b5a054c27300e6135c84f8d0915063c2462080a9266d16e68a386248a23169c2e38b13110a1fc497b95830a660f945454069a67601a227fc69d22021ce2267c3b11e21108e2d38b57110a2eb40b48535176e02ea20dc7b5171d059e20d81670ae2108c3b886a51a29108e15985711ac9106e0b382b30ae2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e0598a0f0036293452b87b3002d006e0a6801b000e294c53d89471bb224fc5c485ef14ae295440d8b970b7a06dc510859712d505360598a0f04d6001c5298a7b12921f5c16780b3141e295c0a6831106720aae1b8834d0d22165c686414d94ae05343528d20829b006c51f800714a629ec4a487d7127e2f3c16780b3141e262c0a6813719b20a9c04a826f0bf20ecc1d58799111a327408a85730fd6269a137c73f0bea00a20a6c00714a6295c2db837e8037001c52980c10e0a2954175801b13f61d644a487d7128e2ddc0a680b3141e138c2f78a57131601f413787d912a224ec2ad85770aea1a9431e825109be1bd43ff809f006228c43da8f3d0a1e01ac2f48d4c84df1c1452a800714a60bac00d89fb0eb225243eb807d127e2e245e7814d0166283c271898b06220c641968a2104da09bc52785c70556156c2ba876f09be16dc2fc8895026e0be41538ab107690aae3ac89490fae01f44a38dd916ee35fcaa985c309be011c24587ff117e235c25d401b8e0a295417584e3000e294c059898b09fa293c2e3882f127e25144a38b8915be2ddc6ec801b19421dc43ba8d2f0d620cb426f8447008e1ffc49088bf1ae6027c2e1820b09160ff411a86ef17f5006e060870514aa001c52984fd149e20bc4a487d7128e2ddc0c782eb0ab615dc2ba82ab07420be42878095016a01f400d42ab905e24fc5e78e570d660aaa17cc00707f2030484d42ab931615dc2ba847f109220bc4a487d7127e2f3c0c782eb1cae1dbc673426f81821c1452a80b3141e17bc13682ab0e9a06dc17c8a9919fd05362f780c10e0a053431e80b3141e09bc52a8a57105e24fc5c48ce1144235341ae960e8183030406b470594ae02cc9ee8a0e8d2f26641da43818f160c449f640b38166295452b83810ce61a5a362c5df0e751a5e4348a210cdf0d743d98d0d0eee1ea2314c7b30f590e0652b8869144202cc52a82c914a10d5e3c1877b06ad0d7e3c583579846078c73f42c98dea1ecc1af87a8819b1f7c1cc40b394ae0d5c066800714a60b0c0598757127a30a44a28adf127e216c1948951091e15d42bb82c914a21bd44348ac714410b260038a530c3e0fe4161898b0b2e27dc87d83df0e7e1d0c3158289247a081c4be40cd86fe295a059c4b914a20e043b68869144209f45188231127e2e2454686a510661bd41648a4f0bc6194c4d28c5d001202cc31f836107d64b946eb80cc859312e4118893f17123b4c4c58c970aea29348ad8515109a137c44a855b12921f5c5e7930b149a138c0a28b4b05920ed21abc00714a6315c0038a53127e2e2464b857513163b4c54686af0a2a213455788710652295c0428a4f12921f5c4a28adf058621a477e8ce725b60d5a2dac5b50b4618d22dac93f127a2e245ab843d0f2513f60428a56819b3aa41398309060e03340f489d8895329442e78a570b46294436f8795201a1a245b3945b04660e0c21b888f0fc512965e286290569117613688108703053406b432197860fa214ec5750d5a0092114c6af064225420f0ca5110e61e4a060c14d14a2043c0038a531316131c0f08a5505d61d5c49f893d171230a411485770aea030428c829d0ee60cac223845d0702293222ecbcf13162ab41bd8f108703001c52981e114aa0bac3ab893f17120a745468a0f0ee60c443a3842b02b213f40538c130c350a764c5800714a6043c0a68a5103c22954175822901821d5c49e8c29098e1d1c00a86a50c7a37fc4fb864917e103063ab893f1712167c14e80c08453001c52981e114aa0bac3ab893f171205343a381b70ee21dd464b86a50622283c215815909fa186a060c75712921f5c49f89130aee15d403e844710721894114876f01820dd44e981f908b9030611b80c0845308a4906429d86460c645cb8ce1241a15d4357834f08fe19ba0f0c00714a60534528829d14ae43bc1c0893d03c10e065ab8fe30f2e44a4527437f810a293a06dc58b01b50a7641793dd0f66283c63f878d106d07861758756829b07840a6829d06fe283a14ec29d27ba07821bfc86906ba288214ec00714a60bac3ab89490fae2954175814d069a0a748498a20853b07841ae814c83c3001c5298c53029a0d345fa8a56829b0dfc6e9800714a6053452684a5149e078452a82eb0eb224f45ab893f1712262c52b91ef22760a7450785b521de2fd471b896f14410a760038a5305d61d6449e8b572276251456f893f1712262c8ad8ed31395078614e8f43105e24f45ab81e1053a295c2f586bd19521a720f0c29d03d628840f08e7f14ae001c52986bd0f160c4416780072ad6294a14ec7b30f061e7c254414d86fe17ac0038a53053a0e045108869141e09bc0ac814d14aa0bac3d584c5a48e185a0a6c6c302990e0614e84a50bd6005413c8e951d52278438680ef0d8a12441e4861b02a6131415d429d8bd600540038a5314ae1a5c5108e9503d63aa44f086dd01de1b14248838100b20a747978a0f02a63f944fd46978d2e295a0a6c14d02b255941e490988d2f0bac0038a53068b0b743a9893d16ae0d145fa44b781de00421bfc37f0dea16c21bfc5eb002a57041bf44a5810a001c5298a571aa20d3417587571f5224f213ac275158110ee08284b685f3001c5298a4d14a210ec7884085800e294c04285971ae61a5c52a8577000e294c34b84a5141e1c1452a832905f2) (ReplayFast.packedGroup 6 0x2ba0dfc4bf096106c61398b9905ee024a0bbc01904e6326c3a68ba519e22a845cc405f8eda0064139805f0d7617745768c9b02b206fa02fc01b0032017c32e84fa80bf0194003859d0ac2006c00c81771602017a0bbc65d003609cc0bb82d51f4905de00d8065000e16742b0805f82ee1e2402f417794260914591817680370064139801b04ee192c2ed8d3d05de0d2200dc00700363acc4ac8dd9056634fa00dc0190d4a06c4067401996f6009c016816700fe019400c841b1419006600c81ed0035106e01681671d9e206c9354019804e00b45bd801908f6059c0f689f90bc60bbc37988450ca228347ee863f02c6042c0df8bb314824b9434d86a51131006600c807f86ba106c03f401984e62dec0f680270031006e16a801a803300b40b380651d9e1e6452289f9130e001c40d8019141a0b5417791d11b6e290432e8fa48033325c19482bf129e36f45ab88850dca14cc00c8169086a4b5223dc4e1219510be46a8b8483db009c16b82731ae200b40b38b7b103607b45208987000e01fc52180651d9e359492587751a5e0cb423f8ddb07fb451c0b441ed85ae09cc3a781ed24e20cca0f6c02d02ce2dec7678273005a07b45bd881b1b5d07b60b38311065207b4506437f802a136464d8393166a143a1a2c2b114510cce0328a72860310d4217897c85c717244a2881712921f5c49f888b179e24f43858371062e0c04941885305c61f0c21a853b0a72166c5c389ea860317244a38dd9127e244c49284df095a1aa421786f10d010b0e3ab893d16ae007c0a3813f028a2b74161893d16ae0c0442985c714d257145c2430192921f5c49e8b57250613544258ccd060228b41898ce6860316745c2879308f65712161c93d16ae24fc2f78b65029e2e142f9955a830b39fc0c242ab858646b2100c9730d6e548448e835320f2018a042c8391156074c8228684808b42f42de844701ce0c9c145401b84d60adc6d992a8802f11fc9674007800e294c0428a0f008a2954247800714a6021450782c3008a29541558a510402293400d8a21002e1e3c3dc898b0aee15d4453893f178a2e249c38a8d00a20d4c352844711ee18946cb86e90dba293c17cc5e316ca0024422869b021613fc39a8653223d0aae0428a0f008a29540038a53002e262c118c3290586123c3ab89510aee15d45e286af270e11fc1a985b484030214507800714a60b0c00b9275010a283c0228a550972005c3c780070f72046636e804b8d76177434e8dff0d36447c9f44045800e294c0428a0f0586006c00b8231127e24f45e7885b16ae0114527913b1c9618d441d804b0b8e046433982010556099409f87f72686075a175c5eb11fd0aae00b800714a602145078231127a08044c58b57008a293c725804b05861f7c73b4201823219cc0038a53008a293c0258017010a283c118893d16ae392c89d89471bb224fc42d8bcf0eda262c10087930c460aac3f888288557171c1618265009e04fc9809343126e25e40f0c46912e505d62e382c30526051c3c88979199a0dec5fd4119808a293c0258017010a283c118893d16ae392c89d86351076251456f893f12262f3c00d878f14a23aac3638b3b22e612a2025c0170f1e29347a1804a818305d408c800119bd012e0228a4f010a283c118893d16ae006c51080170f2e1e4c755834d0dba29441398e370d7a177434e91ab00f60c249ac84711d0619840254045810a283c118893d16ae006c51080170f1e0aac1a682731e861e4c36e8045149a139c2ed8dd1018213843048faa808b005c1558353010a283c118893d127e2d844c5804509922bfc8ab862f0136239a022c017000e294c0428a0f046224f45ab878f1e861e4c00d8a21055609cc1a9834d128e3764614893f10b62f3c4c58a3f01822b0c52881e10dca22e431a82eb14624b2402280430e4234ac4fd42eb858643ec66686c7009e04fc49b87bc8557005c0428a0f1f0e08c2042c00714a60b3c59b800714a60b3c00b898b16ae02141a982ab14aa1d5c49f894712922f145c48dd90fae2f4c059c07d0c4a02cc74390bd088d0aae00b8b57010a08043c986dd069a006c5108ba904fa273419c826d056a0aec169812d0486063415580ab153203046e842ab975248bc7c889c103de176c03d91aa8403168400b4085802e006c3cb8795177e08040428a548403001c52982cf002e262c3ab920d18ca251c4a4832b1bb21f5c1ba822b016723dc97e8300810b001c52982cf04fa1db43ab894712922ddc6ec87d706ea0dc411589d30402211c43688b90666010c07280e90b864b8425d401b800e294c167800714a60d1400bc0b3141e006c526801714aa20bc49f8b8905562e5c40d80c1010a1fb46a64085802e29540038a530166283c00d8a4d14ae0214527882f127e2e241558b97103603042ad8575064625243eb8945114a0bac4c58e0b0a1e27ec1e38a310e1600c403e931313d50aae0598a0f0036293400b8a5514ae20bc49f8b89000e294c510835d0556206c3ba8d730622165c4ee8ad1158e374c0558f9108563a02155ca2114ae0d740598a0f0036293400b8a55105e24fc5c4826b000e294c0608d4d037a1fb42878f910ab61dd46b983110b2e4c5475b41bd8fda182c0de414d8e8e18b41e4819a802f006c5268017029a0c4452b800714a60b3c45389490fae0aaa0a6cde714ad)) (q (ReplayFast.packedGroup 6 0x566a16ace1705670c1c25b830e85630d7413982bb05622b1c97a810520bd0ac600c827306ba0ad415e82bb02da29c453686dd056231846a88b9d14cd0ac637d8273002a0d7415d807100660632122c3a119b9067e139819e847b006436e8a71056a0aec15e877884271a7403d869a83b30ad415d818d036606b439b41c9806600641398a7103ea4a844ee81e9120505de37781678c2624aa0adc0191811049600c8a71284e2a7a019c01914e2063c167899f0082001c2688c030eae35cc49e89471292158c2af855d18522ddc6ec87d71cfa39a42e083d5024a299c65183e5002e12ec66c88b9117622fc3128aad0ffa1f842e9817303921fdc0198265013d049637d8418815f13ac27680991351019600c899b145229ac05c8300806f1d5c199402d87be13446c0402b86a23da2013c8bd0389006600c8027047900660158019056208e40328027005a059c00c82b1005600dc506814b06a221ec0ec4037806e19440158703063e4aba01bc02702b600dc05780650056006401695b905624dec159812512f6284c5058ad306a230cc4b08967116a1d0c5c488671bb20c8c85782ed1f922a22092c019024a0ac2057c0370056006460a403782b64dd4057802b82ee00dc01580190562084c03285a1004e2604016851f1602033c7b94213a1aa05da0d4c041000d05de013802d02ee0104109800682ef0bbc0158037004e019400c82b329de258c6c589690fae55b415889ff0dbe2f548374037806e0bbc0bb81a8806f05dc01b402b85de00ac0adc1a9006f009c016881b00320ac45cb89591bb21ce2015c177004e0064158802d063208f403282b3006e091458082d51f1625845c4866b02b61c445cb8f73169e156c3528007275601ac8f1802b28c20f32122c2ef00ca00641588b9f000e3494016800705de019400c82b1056625a43eb8963185a13448828678847b0104003802d04270acc2b080190425071654d855f0a6d06fe3418bdb0d01050602084d1000d04967a2814b12c102be020800700320ac405782b3024a284a057c041000e05040208007116a02ba0a0c59900320ac45058125804e0c4c01685611b5d02a62d190ec811f04942a540738b3a05fc7d9401b84e6367c6e8401984e6006400d84d700e63c2429180a880e7006c00c8273004e071416a80730f4e023c8ba93370a25023e00d8027005a09cc00c84d70e9a071416a80730f4e0acc0df80cb057604bc06985e507260dfc0c6850d0ab608f412587610ec643fa039c1c505aa006c013802d0282023c0df82730032135c3a6804100ca01cc1a683590016091406590b705660bdc285837f23c61d843b183cd1392016423b90f0848b009c016804100ca46442ad82b305ad050600d82730032135c3a681410bbe17840698ef906820b620a0c01b0082009c016801904e6135c3a681bf038a0b542ef85e101a60194039834d06b230d40058093129e464428280a30ab6304c3ba8e6506221bfa047c1c526fa006c139801909ae1d3428d808f0bb62ee2047c14100360064047827309ae583c3a641418036009c0168041038a006416a851b0b2201540478c6d04e6135c3a681410ab606dc4a78b5700ca0d341598796811f071416a80190a36006c26b859100aa023c9be82730e9a01cc2f680d30cae45d41ac836701264644282880c838b006400d827309ae1d340df81c50bb62baa0e2c01b004e00b415982730032135c3a6804100ca01cc0e285e70bca034c122834d06b20d9c8c882f78ab60b5e80381b6848b09ccafe8ef8838b06fc00d82730032135c5da41bf8036009c016804100ca0064139937b05ae2e9c1a6866b006e0acc6b88c35129e06fc2ad9337181e097492981c5194205741228a32837f2e9c1a6801926f60b5c00d804100ca09cc03991fb1ae230d447c84d70e9a36140978027005a0acc24285c50a4e138c8c880cb01a60bdc2ef837f019e33e409b81bf0bf6091652c894b14b506fe8188a33146e4d9c58385fe80ff03ec1a5401b80fe006a0d8c80f088d006e00d80af804e00b202fc5eb07a5006e02f801b015d05fe5c48eb282ef0b543dd40af800e0acc0678eb312b2376469f401b80be006c3b6801904e63c24057817715da17ac0bf8dd703620f0c7d684770b620fcc0df830703d2307a0dfc35b06b209120d8c17f003202bc3b6817715da1d1c1398f09003606c40df85070bb211e4239835b06b216c41f98244837f1db405781b102fe375c00c817715da17ac3a382731e12017c00d85b107e600dc181850f216e1e9c592830d06b6002c34c8695037d0c0e00c805904e63c2423c84730a02024c18182d70ec61d84878430384e64aa415a92af0cd64ba418187250d3d091668481ed8962002a0bfc019015e1db40bb8aed0bd61d1c1398f09003605fc0d881ed006e0914287887f0b25091600c82731e12028c02d92a903c609743358805038907b600c8f0504e63c2416b87630ec20f4412f82170c62078c18680890a1d06c600c87bb0a3619a49be84010ec905fe00c80af0eda05dc576874704e63c2402f83cd2a2a1eec9bd851b26fa17641ad83591a12002c26084290e6e4b940bf810a82ef001c3528edf1d66253c5ab801904e63c2403282b31c6e1e5c64d80c7069a1a3c18740af80320b5405781770d7e4a8431c40af803209cc784801b0e8e17ac23a84e50362) (q (ReplayFast.packedGroup 6 0x28247a490828257006407a95e712aa21745e2838514ba183451440f5803229c45158a5f15c22812034c01900a61bd409582eb0bc6084c62e842d025e0104568831100d229c479f81ad11b21dd2034c6f50256014c62e80f5224627b42f180690caa05b416e842d025e01ec02080070282267c52f8c03147628143a884d1059a24fc4a2894711162e546ec85330a764a247e5819f8ac606c405d40f58032014c09580090dea0bac62e85e3025e01044d28c5b0ca63ca411083eb06ba32149728273033e2ecc6eb846f03de06bc5ec852101e9050602986f502560bac2f182130082001c56883110ac21f62034c0690c7d04ae0298c5d085a1bd42f1869d025e01ec020800702822744095805925ca3fac32a81c90ea224fc10b826b17b216640d9421790b639ac0eccb890082001cadc8b4e839300640208a7114523cfc0d688d9172d05060298c5d0bc6316c89189ec80a7010436081410392014c393868b1312274457d41c982823b7c06e86a5025e01ec020800703b2072452f8c0314ce00cc3a887091ae628142db893d0abe30a487587ea839307240ecc01914e228a479f8aa51b6107266488eb282833b7c0a087490bd617a434780c729e905060ec81410d4a0104003827306ba072475984a512a9072609786a50dea12bc35f807b14be299c2e381c883b3050435f86a5025e01ec37a8259042e07641ae933d0f5e04141398ad116ca0ad418892a1057a0e144a8893f14be2864a49804c83b31bd410b81d8847b2a7473442178dea1c9c6e7414180320b7476f80dd0d4a04bc03d8041000e19cc5388a5d1d663cfc4aa894f12b230b44428dd90282085c2e285c70b96299455281ad0a6a08f43298a391f9222c211ec0190dea2a9475a4217803204bc53886a500823cfc78b8261000e3acc4ac8dd9129e22144aa8c2d05ba3b7c06e86bf0dea19cc55281ad0a6a02dc1ae8dcf15a20c3c39392a10d1e085c53285bb0a3211641f288b0842f006450b8aa514e20104003863f07aa2d120cbc341272104be35e8d210f66230c09786bd05921bd402080fb0686085c108841f263217a463a9338825f1af43d982c90dea4fc43c292491f1a1ea4239930482230ec4700408d8d6222da041c2350ddd01ee37a86bb032e0bac03d80d7106501ee37a85dd0d761a6c0cb82c902220bac03d81e90082163409787af06c20bd417f800b01062044224843f011a03f4248412f832e0b24020881b0f1e275409785dd0dea1aec34d842d000e165c117c53318a223720cbc5dd0dea1aec34d80410222301c4dc861b190a08f432f8649032e04bc216800715ca1664117423d8d76177430b82a5205d08be02080070ea224fc49e888b185246d4020800709a2158495f41978bba1bd435d869b022201042538341190a065a0d9c041000e206c3a8893f16c22e2444582c50a66132c5cb8a48825f177437a86bb0d360104097846f093a447c227865f071d04be00c899b0bba1bd435d869b085a17bc0208673036629c40d6812f1e7e23744448dff1c722564523820d89d22332097c019147210b40208007154a13440978a6519462f8c0d641b382221aec37a87b327d106b600c8041000e13445528a711e7e14ca097c0870c9201a2088c6bb137d02460678eb28027069c1ae82730082024403882bb01da090c0c58307061e1084077801281230244139835d034e0ad416982bb02f604bc0d681b302224bd43bb824b0b6504be8c68ed925ad044600c827306ba0ad416982bb03060af40d382dd0082001c56386dd025e033c7598955178a1d6461f8110825f297c11e8a668223006402080070f1e29c45358a5d2772299479f877315ee255c0d18917045e2acc3d8409184e60d7415d80410222024409582b3061e041456387170711024600c81a702224634352827306ba0ad415e82bb0082001c3c78ef9031a3b6405b80910df62e3c183874d158e1c9c39689090622165c97a85b305324a8401a93290e52275440d830b0a6a23744448e3912b21dcc4b8411184e60d7415d81110e9a04bc0c686330bca18ec6308ac7267a12840f7d2310e6d044600c827306ba0ad415e82bb02da069c020800701220634a10812b025a0acc1878311020a2b1c36e811114d6299455d89551b16189a088d4210eb224fc4a28b8915be189c1438a66812309cc1ae80411aa23be4048820d03de0c1c0778110841b0d746a8827300820154088c013087604420d3c27306ba0aec0d3812d13ba090c76c81ef00b20154106827306ba0aec15881b304461d1c2ef8ab700161c04563824b89421cda0d3c27306ba0aec0d3812b04860bf477c41d9a6962b1a0d3c27306ba0c3c07781d91826069c139835d05760b54158824b06822b1a16ac27306ba0c3c15d80410bc2048c159810509890ac60c686fb010e192456384ab25ea4cf20d3c01901de304c05b831104e60d7415a82bb00820b4c0d9817b034e18741a583a10562035c2fb85250bb10ac602080070f1e3b144ea877512aa253c71c888509d63d4429a41d986ba09cc02082b105aa0d7413982bb03b23be4121830e83b30b5c563834104e60d7416b8ac70562002c25584a105b20c1c07780871826076216cc2d7158e0ac400584a104e60d7402081ef1db201540ec8013012235e216bc2b100321b74538835d04e60aec15a816d1b920af43878a6727fa) (ReplayFast.packedGroup 6 0x13860f78399149108b61ea8d3a83b306b411681a909ca28342ae81d9238238820ecc1ad059e138449f80411432004c0ec44e5835a0b3c2708041142a06a4272822d035a1ecc5c78c7f069a54aa116c04104590dee87081a8845b06b427e81a909f608b450c80cf042e0092116c1a909a206b450984fd142213ec3ac89471bb224f4614893f11162f3c2898a1514fa445c11686e10dc618d4312862f1172148478885fb022a25ec0d487c306f639a2290c1a912f61aa4355867708fe148450480b91152218a290c97b0c5228343e5820a845b06b450984fd142213ec3ac893f142a06a488b89471bb2251456f8913179e144c53e897b27fe2fec08d822d0d521aac2908a090c522cac50691850fde0f9c00b4521928a2b7c49f888b142625ec0d488630b2e43143e0897c845b046c7888ab30d060dec11689da8a2706b416781ad0eb624f46148a131d4a06a227eca1309fa144a28fc5cf24764fd228dc5cf0dc22d32289c1ad059e06a428986cd1bce2d6c73d80fb0eae016c25f893d043630a456c8ea51415144e0d682cf143207645be44fd942613f42f781ad16b618a4167855b141a2cac3ab839907ce0f7c5bf894707ca37641db85ba89fb01040d344fb859e06b2274c32b08fd0906120875a89cb28644bd8b2b09b513863ab81ac89b7134449f867b0d5a05fa26cc74323a5092e2bb824a848f192412341878b42061a109c2eb0425135e3d9875e898b149c2c944bf8a4e163a008c527002112e6293858c88a7149c22944558a4e115206cc52701b112de29385b0800f155c00344b58aa2001a258c553000d034e06980068193032400344af8afe001a256c583000d12a62c38006894b150400340cb8196001a068c0d1000d126e2a4800689231514003448b8a86001a244c581000d1106220800688f71614003444b8896001a226c44d000d1116222800680df01bc003447989ae001a239c01d11c911be2b38cd2848715d412141b1836207ba123c6bb048d11863b690c880d301a41a2441f8f66107a22cc4d10fa1113e60681ee83eb07d40f742238cc2088a1dbc461076d1126265856488770b446334405803a101211fc65f047d10a60528ca4884300fc4ed441b867212d2200c02113510fde00f89a6866b016419a43d38cb61f720f9c5dd03e50f361398ad4878b176c1fb43a38dfa26921cdc55d159509e637d824881b709e406d439389b6035a1c4c5db07350e16167822086ff2d4c11e4367871a126a1b2c555000d0d862ac800686b319545d187491ae10d2616785c11b1e0dda00cc01920f50c7e00c88d2832300640c8430f80321932062c01901890c2e00c8aa4860700644d942ff80322aea17ec01917ed0bee00c89e685ef006417d42ef80324332170c019184d0b6e00c892e85b3006418542d780324ee216ac0192a7d0b2600c8c3e858b006496842b380325362158c0192849020600c8080854b006463e428780320b6a12cc019140508f600c899a845f00642904221803229aa106c0190f7107be00c8a708393006451c41b3803214920d7c019148d06b600c8a1682df0064532412f80322972095c0190ce101a65128e771445014e00c8a71148e15c40208333133619cc55284c904963dac1a28053000e077c195806900ae115c2228447126a2994617807b12c625844378e391712083203dc8770c4901a600c8571133630fc1959469069a1e5c4f2896312ce38e46ec925f133216ec1fd8489002d014e264857100820ccc339805310be37da029c0190ae201041998f6b068a0b841398797069a3af436e8e370992266c1e28a5d1aca177435d877504264892020c67300f604bc03480530256010202ec0170b85010600c878f13aa010440d8007133629c452e8a65154a291c121824b159205bc46683ab0b7a23b44758c2d1712222c2d28d2f00ba06b20b7c8c116c238e461488eb12aa16942dd8d2f002d04ae02080071036378a029c6f500f604bc0298069025605bc2f484d90d3610b40d7804104420104003899f14ce00cc0f741af8082001c0d78c0309a208ba0d7c041000e1d4449f8bcf18023534143416f803217a434d842d002a01040038a7114ba29940d681c91e7e171c26888dd1112084c1ae885512b209848ec412b803201a4029812f00f61bd40208007035e05bc12c81b314e23cfc09582eb180e0d740c68c7a836701040038751127e251c5e78dd9180208f40d98287927e2e247598775192e521453e808c847b0104003823d03dd09660b78041000e04bc12c8033047a378a12cc01914e22a9461f8f3f1b5d08f602082218ac2001a10bc561143106c6a7d823c82df04bc03d806902de09ac02082d3056e0ad40bd835d06ca035c035809327be0a8a0b7c0190082001c0d784e3036229c452e8aa514063cfc00c899b09a2090c10b824b088e203c0b783e51cd2233c5c4888b172e333a0b7c4df112a13443f587c302de320c1da8221169637542d2424b865a36ba121c6b102fe30e447584590b7508863f584df002e22542dd83b5074623b210bcd2f150a42aa0d8c041000e06bc3a8893f179e30040d8856103dd020e1f280830f8107be3a8893d185216944a28adf172a24fc5e78a5f140a158c2af8e69059a0f943f341b3980616f20d8c0411bc6001a0d7c01914ca299c2b08de28283299c2b09620825700640958a171432)))) (q (q (ReplayFast.packedGroup 6 0xa3c038816f0b3a111c5db87cb0172027419380bf01d621ea008c6a504421aa435585ef05ae0ac401380d906da06d43a1834506661a9c0d6890b0ab602ac008922f012a13b461a88c080e31e54373807880230af42ad8345035a0ce427182610bde0884199823d00e2023c078801105a6059402c84bf0922034c3a685e502de40944418963106a0394090401181e200440aa82a188f6016a055c0d9068a17bc16b8339004e0db4271826105420a8c055808f99e63d040474079977e18d2038c071011e01e20dac33304420d4c1a684e30e8609841a285ef047a107c0d6809b04ca00ec3e585730c6a100437285a3157e13ba01dc3531c3a00ec2ce85a3036a02fa01dc09b05820d4c70e8cb3015a168c465803b064e1fd220fc33925562ea405582a3054e0b4c4e044098c6a223c2e48aef19be0e0c5b3436d804e088415883330d561aa42e4823d0616132442a88ed12c64614159c36d0f2502e60d6823d0f2a0a3c36e844701725482147c8730f29036618586a504421aa435585ef05ae0ac401380d90b920a3a09cc4cb0aba04e42de428f866613247b740d981b20ccc00c82671bea259c6ec830b051d0a562b98ae2851f0ccc1a8816f04a308f44f291851145036619980d912ce25a46ec87d706160ccc13181ad0b7a156c3c583111a520b2c9d4825881b30c2c7a24065820a0362013c5ef05ae06bc11082b106661a94013847909121e2c1888065068a0d44015816f204a258443382510a1e142c2048007016e0acc7c683c301be0722128c333068a0d44110816f204a2584489886712c6362c00c831108f217241e2842d0d12073c0e8828f0962129c2cb833306a208840b7902512d21f5c1a080df0e260724694837313220b2c12884b304b219b439b428f862208f405b94910566040c14c82b902da1f7c5e4402b86660d141a884890f1611e42f7828f078a0a542589491020600aa14ac4a70b660ccc1a28351020e00ae5fa89690fae0c440158d29035a0af414a82b4878b12d4ab8800686073fc472895f709610a3e19984890f160c4423c850f0a16102425a8007020a03bc147848908f2001c05b8303068a0d443cb896112d24f6c43387d705664ea41e282bd1a5110267f884711f5a51fc25895651e7a03bc730406589121e2c188890b00ca4d6206fc22102de00642048fe280cb0ccc032834d072e037c4b14397891211e41acc27304423f8c1ac816e81bf09cc24484791b16037c1accdd10bce179406982f39df20d0425840df844217240b780191fc637cc4b081c912262cf41e1842d0a1e1a2485b8ea280cb06b47b48332804f17bc16b82b106661a942ce802701be01941a9879b12ce37642de83330b3a0d4c3cd89690fae0d142ad878b12160c4477e81ac80cb037c2f782d7004e0d1415883330b3a088435586a90b9208f4352806508661e4c4b1896110ba244c34482f30ab6158c3c5890b0a2a0c440d6883f03a6099408982c105110bce11084330b3a1e4c4b0888b2369019606f82b10666167411086ab0d522fb411e806481bf0ac411086ab0d52037c33b83330b3a08f443984470ac614dc0e2c88b1ac5037e110867705620ccc37380190dca1b742f782d7004e0d142ce86ab0d5208f405b81c5069a2ea443981ad0172211c2238563064e037c268853311ba238442e87d705cb35bc67341c586661674352879712c225a444587d7038a242c2ad91b4838b08f40d680b92a4227aa05cc1ad057a0afc1ac8258804f0ac4199802712c23492013c2b1066608f411086a90d56009c445859d0dca1b9c05c80658ac627aa013c91311160ac419983510b3a088435586a90b9208f43cd89690fae01943448027039e07442b181c50a2a0b944268d2905964aea032c88b10ce0ac419983510b3a088435585c9047a19fc1cb90c500ca14b4179826706010196199859d06a2219c1cb888b05ba14d40328d0a872f1d0c29882f2804f1a2429981d109aa009a05cc6e50dce19dc29b80b913d5030e13180c2856317bc16b86a50f660ac40d78c7f0322349a158c5ef04420ac416b4065868a099c03242b183520c2c268855d05620d8e70e81ac856306a426887b30d561aa42e4830b047a1a9413e93dd26d21e140d7855b06720d1417188cf11d624fc2dd918506c603f415843639592169400b42e391160b8c21a853285c7222c446913704ce22f207ec6a503b203f4171876906c6003626b87b3083e003408542e3921a03f214dc90f035104066b388cc81fb010407e8b8f069a1da43878bef0956021c30f810081fb01040ec80fd0f420a6c3b4834d0c3e1a940808087093e0e24324904716b90a6e1a6861f0bb60406067899f002628ac53682d714be06a43c784d100662a3c5028a7b05c623f449e40fd8082004c0ec81a91d2203f42ed82d7019e2a3c52f875914da28ac4cf86ab0d5224fc49e894709a216644458c2911fa376486285190602009c02383e121f622fc57840fd83b23a4402080130d4a09ac0d48fdf02da062c0c486fb0f5e03f480082d7019e297c5368a2b140a1aac3548a8f0eb2251c6ec8b7709a2267c2cb88431ae6040426f855d1e521ffc5888a3a8203165c1ea82b5057a381207ec5971d2209ac09b84e50c7e4d2c1ea800b056a041408082bd05360a5c3a680d7072e12e427083f101fa033c68d892c89cb192432980cf089d) (ReplayFast.packedGroup 6 0x42a477e8345069a0d6201dc78f0eda083411086ad0d5e004409784e3004e08f4352803b04fa03640b780190272025c188832d05c2011c45f815302660964045c6610115054e13682210392082c1e38dff15b223a467285df011e2d5c05880d282671abc35684df0ffe00c404f880910062b7c5ab813282730b2c580825881b309dc1c481d2812f4e3c3ba403b847a06b416482c11b5e068c8ff85a306a6025c4f540278022088409c8333004e096401d80d903421d0c097823d04a60d441a98345083601e40f786af02a62a1c4758b890eea23dc19682b282a725844b38b891bb2054a129c27d09c60b2c3a1812f047a094c1a2841b00f207bc35781a3065a137c22380470ffe0a3c45f896312ce201c6ec809f04bf00c41054253859604bc11e87c503de3314129896712d237643eb92fd04bd094e8128d7b02dd068606c827d0076138c0138259059604e41998011025e088411e846b03420d141a8825f10f2094c5ab8031204a072413b816e84bf0b2c97f909306e20c5c0da425390fa21e44038b57016a0a3c07387fb013d0686008812f08d6036401d802704b20b2c09c8743044208f4352841b03de0834357876f0aee111c0d0816f04ee074e8008c5f0c92097a0d0c33311060d4c617862481b30044097803b004e096409c83330e861d04110823d0d4a06b411c8265068a01e40d0855b04a605bc1a581d30b2e167487780d909610d2e18883290f1607ba129c027027208e41a28011025e02b401d420388f237420e9c2cb0dbe3aac441896312c225a41a9880710ba244c3eb92ff06ee080c04b84df088e1f0c41c862503a610c43444203816a066414841a184421d0c09c83330076009c11c834500f206b41328259002204bc11e81a1040602b40b7825305430c9419381b484a70b2c441835304a623a443c85bd25fe267445686b884a72d5c589861907b22d9a101c1ad059608f4164846d192e25544a7895b100e2d5c3eb87cd0c320ddc1ee8634834308e41a28333015a00641858bea815b09dc24840798d4a115c232846b08be1ab40f793590f1612242ce85bf21ba14ca01dc02704b20b2c09c8011044206bc05681ad0472026c03c803b08ca11ac2348be080f3081c10492ff17ae0a4201dc33324c21d0c11e81b50ae600ec03c40ad802204bc0d786a50342056405685db0c9218541d087430616360c2ae81bd80de35ea056c1af004e0964165813906661d0c0088221047a05bc0568883204a08244b1896112ce25a471c8b891bb21f5c97e837504a606f414a81b4837b15c40a9c8f70b7902b609c8333003205bc008812f034205840ac827d035e009c12c874304c2088411e86a5069a0d441a281bd03de08340a980ad074200c40e4865f21e2185425984c30bbe07c495080d3011d06f64858ba90ab602dc07880ab054102b61a9835105961d0c2b880ad01322abc40e86250236168c9b641a1802204bc013813906661d0c3a082210d4a40040b780190342197c71281c8834305bc0d7825905960ccc11e86a50c3a0e840a981ef02aa220c812831112c623143c5415586660d341a886050689054e35786ad0ae2054a013c13906661d0c008812f044208f435281a10d5e1ab43308027035e49842b881ad0712057c0b7861d0742054e27588c116c238e45ab88eb12aa398c063c95f2049009e008812f0cc21a9410180270117057c61081bd0c39009e008812f0342080c09c876d041a0ccc13082210d4a06b416482650582031c0a9815d06f20d2c02d8c5f02de220c1a6830901160554013437981ae08f406e8aaf155a0de427a40c78cc208843628ad92002185c3f2816f0bc20f44441825d04b60d3402d80c71df1080e1a28263160206b20d0c139002204bc35281ef04060efc1a28263035a057c662862d19f206849d08f8c877f0ccc20d8661077e2b647d587e5039205bc9ac878b0ab6277c24443bf835a0b04330822102a6057406b8e7f0f160c449ac83c918be1b6c0b7885911062d5c1a6839781620e5a101c01103de04e41998743025e08f435281af040606b413182c101360d141df813702ba11c43c5831126b20a4422b886110b62dbc43d932125fe06d2238c55b1c3a1674213c4a905410efe0d681af077e4d643c5855b084d0efe1df8427861638721dfc55b0aba198430e8617077e11c43a385e101a6001a101c1af002207bc09c83330e8604bc11e86a50712057c00c8427068a0d446fa8e0b19f2258c4b4809506223e3471c87d706e6115c27682030ae606d2213c33919f104e60d48743002204bc18584b9035e08bc09c855d0b7a025404d88ed035a38e46168e0b01fa233428c803502de0e841ea83df0392197c21344b9861612e4314834504c61cf40d644b9835207bc2b08daf06320db2248c5db0c92003c6e8425f82c2097a183c1c726b20c1a03cc3330e8608f41318079036a258c71c932086db004c1a242d788ca11ac2348b6313090ac65ab8bad00f506d6023891f0d7105e625d85ba82ab03c405b855b002204bc00984c50666317c00c80aa824312a40378179085503ae1858eaa81b311e485b80bf8a1e142c1e381b2817310b425a40ab8e86167455c8792804f034c24885df0e9900461b6874301b2009c11082b1066617bc16b86ab0d5206d4008826500f2258c71c809b196615cc20084ee80f309f411e90250f2e)) (q (ReplayFast.packedGroup 6 0xe4c2ad84891cfe58bc21181f10eb610ce49f893d11162d5c1ce4423940e16646bf439d89a22e142d3834d0a6a02dc5dd4393814e0e465e6878a867f11e41e283030a0d0c8651e8ea514d10bf60d9850c85eb0bd4244855b03e200ac6f0875a834b28cc7528a5882cb29843848a68805707c4015831106724f741a28165066500ae9ee802b0ce608f419986bd0e7a1e2c097855b091239fc1c9859d2c5e196412c816f09a216f44748b570a2234940218422805700ac73f833f2c5e096431682ef025e0884244855b002209ac0f893dd0666167417e83f909a216f40d288ed11d210d42198c2d16ae3b2c058887706410bf60e480310b7a23b471d8807016a02546e2414d9f1a0ce466286d70792053457a850e805707c49ee833300560c4419c834502cb0d449228d28805700ac39e812f07f24f74199822104d608f43c586d5179a1b4c06e80a7054e0a8c169825902ca270400a810f06160e441a2925d0c6e1cac17e43919e8a258c4b28967185a205c6ec90bd0b82111c00b87c71cf90bf61e68cf32556032c1a68453096e2b3c217402b84424f7419981f105ea0c4419c8f8d068a1b4c1a88d29110621e40b78b5718be04bc692802a85eb1cf40d9878b179a029c17e850b072240b215ec44507890ade7848475054d07c6167826b057a0b2c12c8da703e23e3402d80a7054507c615e82cb04b20bd46d38e7f04d607c422883fa83e3015c0f88bcd059609646d38e7f0f1507c616582591b4e39fc13582bd1c8607c4281889f02f60ada0f8c2cb04b2369c73f82bd05ea0ce49d4816f04d611b47cb82b702f601ac784839d04420f1424184b303e20ccc3b484bd058911b615e82cb04b209ac17a874c88a30a8c28783c31f190bd606b817b1779070e13e82a914c2172419984c70eb224fc446827d0da22f3c36389471bb224f4614891310b62e2433980d7021e268c23280db0386281c67b81450d4a1aa42fe878b062243bc14890eb126e25f20e1c27d0da229842e4847909c6268c17a81370bf617f4354814f21de29a48758ea503850bd606b817b14c21b1c3a58747026a071c22882f5057511964828a8d14e911462e4847901ae043c4d180db0f161a94343830101ba2f32218ca37132e0802050c673002208f434080a10d05074e1a8879d03a625840e68913252d10761dc886a883715f428b88e287f706cc28543dd889612d217dc43305f50f66330853e854b1714152869c87a31a1c34186e5086d0f06135936b00d50efe3a485eb0bd22aa21dbc4450d410d9606583971e4a034a081c10306c90e5e22685e90d350e3e2ed8dee871b3b4c2bb90e6860f178c383830686f30de434d43898d3621141bcc44500b50d6623c8079012e07f218fc79319da16ea18bc5f90c02173410283f6860f112c34d42e3888a12d2170c0cb000d0b5e2688ebd10ee4a6472a8bc285670b3c16081ac8543004c515428f8bb64f6c6bd94671fde1b1213cd3590611096e330825b0e69094e4a9809283fb034c25841fb8c92176c3ed808724620d9c39b41d389960d443ce89611116112417141c5816e0c32063c95512c6031a0dac877108103ae1d0872e8077029418f92a8805b1e2c251850e804f0c2c01681c880230884075816f0b9e00ec19981a9004e004409786a502a606840f78561061613444298857129e221c4448c97172e1dd47528535035a0d1418881c9016e09b40478ad8834b071429941a18f662d6c0c88de682a70884075816f0b9e00ec19981a9004e00440d7855d099605bc1858ff7224e07ec4768d810fde0f7c1f383b681d7004409785db00760ccc35281530c92400413c86fb0c2a021c0c1849f01d5060e5968737034a35b20c0c5db0c9e139c0c1868d0c2a1c3c1c6876918f5054e01d833304fa03f2075c40b1f4500ee0088027044200ec0d780eb02a606b40d086a5025e176c324861507420c2c26488cd030223020d0c12f0d4a1574800819b82b206f2078c26d0672242c047841d01e212fa0a9c01102a6096401d8221004e06bc11e830b09920b5c0c088c111d22164990819b119a18842dd879310ee18641fd86751b01066e11e857118e606d20c0cb5710a619d43c9415381d6004409786a50bb600ec3ed812f071206b40d786fd0306464c1a2827305aa0aea09cc4a501a61e2c2ef88f326b104ce33080970266032c06985df071e1854111847d096904ce33084b106c212a423d838f08a238b402d849d04ba0602075c221004e00ec0d780d982de02fe2e78ff712c603aa04bc5e11cdd01e62ef83c10c2900ee01d81ef002204bc01382210d4a01e40d6841b0c5a0d1404b816f18be559204bc12f02720d444419025062e259c04b8dd925f901e601d81ef0442009c008812f047a0b047c2834501b24bfc03c8efd069a02fc13980ad12c625840b7801910ba244c2e7813319aa06d2099c457060e403203cc03b03de3e141a28221002208f435282a1069601e4268848881b33e141a28011025e00ec0f7823d10f222045ab8dd9017e3da497e82a0817f08841a680ad072e05ba04bc23d012e08240da409786a204bc11e8139036a34a40fe90b28077004409784e30f1e009c110823d0d4a1db4106803b0ab61dbc2b0857708f2025c0d680d9027205bc5808259026607241e3819b1bfd025e23c8097012a02fa04bc2c10516216442d8b5710f6) (q (ReplayFast.packedGroup 6 0x134416b84350fe5070e01382cf02121d5c49e8b5704e635140be41a5864a030a0bec12d091200ac0be9359067a0f0c28790b718da0bca0bec4890722032c184412d89121af43c5818b26b104ae06983411df10426244802b0b2e12c4065839106764d641e187ce804f00ac013847902560424263812d03920d141a88239186605bc32a817c825b11e406b82cf0eae24f45ab8c291d7a2e1476586dd2bbe0f541ef8d3b2b8904ae01390ef01ae131c3a3802b0256286c1998a3d18ae24f40e18c2903d61af46518c88825704ac01381c901ae036c8778479098e49740968963185a3b2c65183d502de003c38e8d3a825b11e406b8ebd170a38dc1a68d51003104ae01380d721de11e401582cf0eae24f45ab8e37170a0d346148ecb07aa3af436e89471bb2036c3a584c72ab20aec69d925d02da04b40bd82bd034a40c43be812b285648c464183a9063d06ae11980c481e7268c1ba952101e6111a08dc55f2aa503ce4e98625044e0312061c5bd217a106a013c02b004e03cc061810994360ccc15486d1145a298462b8313127e0b0c41340c381e6009c01580c30d7a04240d6812f068a0c2c131831306a23d1468589611be20a92084c0c30d7a03cc013802b059e0bd43ab893f127a251c42d8b57185237645a18ebd170a577cab082370f223f2c08482c305120a3418880e50f16156c73f8e6303ee27aa084c2610e86098c56195a4818703cc013802b01860b3c17a8757127e24f45ab8c290b4e3af45c295670dca577cab0887709a243ec10740f381e61224013802b0d7a1e2c73d8269068608440f882c481e7122401381b3035501d62448e7f06760b3c59c8ebd170a1b741a68356804f009c244855b005601d450d83331bc2315a03ac0270b12162c2ad802b01e60c2c6e8920905fa31dc03a40f3804e122473f833b0ab60b3c59c8b85069a3af43c88757127e222c2688535016e2b1203ad0b7166a09ea013c02b00ea1af43c5831126b20cf40c580f303920ccc0d6812f0212025428783a11f5a24d40b78ea50b8e009c467828517b90426268830b005606b40e48273158605bc7528c330b8e30bc6418027119e0d4c08d882910b60afc6b740f3831612dc1678757127a30a40798a3d1d4a3abc53440f3859e1d5c49e8b5703162e1475e834d0dba0fec0d980f3216e2cd428381091f5a11dc4a6893503d20fcc0f6418b888a001c051c36501a2342203ac02b00ea072419981ad025e037c1fd80899ba2179c2f28273014602245e6834b1ed20d3415d818b1df101d601582cf0eae24fc4a2893d128e2f3c42d8adf1852376403a8a1b134629bc5308a3d0b921b1c1dc85991f96134487d91570f86137c193893705150ee603a8a6f0056286c1678757127e298451e85c9127a30a44a28adf10b60cfc1c88311051602541fd428b94c2013c1458d6f0e86281c0a78a6907be2c9c331407587f6025401582cf0eae24f45ab83b9170a0d3475e8791046e1b744a487d7128e3764614893f1116216c5e782dd0eda06cc85b8507074209cc184831126b20cf422b8c6d1df201d4a5483ed034a508415e86650bfa17e40a38431051619dc3a187f287730fec0158349836642dc1c98506867f032c1c982c485eb2824174c5a722c90af650a8a0b08b2284a061c333035a0d1417780c2857321dc21042998b4e2b4a134c0f701de143c7d68006843b1e2c9ac90b70a062c945f4843f00160d6c084420fa2ae10820e1c1c314dd07c67d692090d41015602a850b01ae169c71b4055a16e015407b833b18da061202acb6d0e2a01540c241e588f203dc077814d8726143a01ac11507ed00ae9ee8269006a3e3410e83f90b12053422b8339062200ac0f88757127e24f44a389492416222c5ab8c291bb21f5c14c8673041e28b41a784d10b3239f40f285c085332d5c14c8a61145a29bc2e484d1167a1664429842d05d214ea14ccebd28e21b743c886530da60d22134c0351f1a08741e1858906720c4401581f108f2143c14c83c5088a1104035810f2a861d5c4a2893d24162b7c5ab834d007e51c45168a6f105a0d3c15c87df02da14f210ec0351f1a162422b8339062200ac0f881b3113e043c10e875704d219cc49e8c2916ae24fc445920b057a083e75e820f092e3b2a134c93d18522d5c087920b04d20af65168a3d069e166473490fb07b61082134c34d1aa251c210ec58908f206ac15e850a841f0d4c1a88635111e270a0d5c479067e142a01ad3dd03e200ac10e803504d606ac73f962f0eb224f45ab893f11161e7c3bd84890ab6108c26885a71d7a14cc36e842d0d3e083c15b421dac0200d2094cb510c01048e9c586a2806b4f7401a8e7f0912156c17a8269005607c4135962f1e2a26d42118757127a2d5c21994710ca624f44a38b571bb22e1475e8791063d00d617a826902461cf401581f10f0e1e2c31b92630d4a1cac36a826b054e0a8c09b82d3043a4bbc094803507421904a10875902ca344449e859926b63baa01ac0350a1e109487783d51abe3b22091c2f504d21cf401581f108f21e1c3c583910a16143c35287270e2e0e841dc840d04d60a9c09b839301960324091864528421d640b28d11127a296cab0946314b10e4e0038ff1096109a617a802b03e20e4c2ad84891cfe1414280962f006a108c2288757127a2d5c61494710ca609a476544518056) (ReplayFast.packedGroup 6 0x43ec43b93590efe035c31783c901b60e02076c757127a30a45ab859901da03bc05881099d4a28f2077ce07146d03b63ab89471bb224f46148b57127e216c2cc8a691326298c51a8ebd0dca3f2c01b90fb10ee33a431781f7064a39fc3c593590792036c14493ed026e4d7206dc2650f8502b604080270d9a00ac167848908f204b43c5831126b20f2428780951a3e04dc56c8348810300ac1678a1b010228240568b391a4902b6040802700561b34244878b0622286c94f8a088103009c01586cd1436012416780810b3a02b45058dff0bba415c6cb40ad8482284a040c02700561b340248a1314360b3c2448479025a1e2c82b8a15062202045058dff0e9205f41a6888281032d543ad404980560b3c01382770d9a317c7d581370102011402480ad16363302056c6490bb60b3c516859d0eae24f45ab87930dba190431f8f9d03050206013802b059e286c0228a0906a24c94024c6490d9a01e47d58c5f0bb609dc24484790f162c0c10d81e501de209437984b121c627443224045815a009e0158027035207640408045047a04bc1a28263009205bc2e387b30082218c63f80110442165c0c884d11a4e223442a8851179a233c4758915159a03742d281bf0dc618d488e86c7133211fa024c04910f6009c01581d9008a02041a283130f66495c5c740498056009c0ec804501020d14097885b12da135c12c4045808a00ac1678081004e01040ec942101da24fc42d8b4301b60122076cc5703b1036e0ec826306f50126a1081a9144a1d6449f90e1144e1d644a487d7127a30a44a28adf035209943d98c7f062239a428f87de808b009c020808100560b3c01381d903521d5c49e8c29008a012400ac015014a179c0d48e6907aa03b408440458eae24fc42d8b4312921f5c4a38dd9127a288c52d859909a2098c6608e29168e045c5568cd90089012606b802b0102009c0ec81a90f66218c26b8b8f0df6165c3b484ab09420ffc024860f059e1d5c49f885b1686251c6ec893d18522f3c2689157111a098c50e8a27006e43ec7e580da8213062432340db8d8e25f2040c629004d015604082ba806f158c626402780aa009c530802b0da20aa450d8a2d006e24fc42d8333055633044a487d7128e3764a61818f05860c4c4d184e30eda2c7c18e80c319ce0d3c2cf8722804f0154015802708f2036c0d68f9b0689036e87780d70e960b3c0848757047224f45ab8797069a1052013c02b004e06b402a8f850689009e01582cf00aa009c1fc8757127e24f442d8b571852036c14c8b851d7a2d0cab082370f22222c7a28e6909a239548ab81ed0fbe0b5a06dc2cf0eae015449e8b570b42009c4a38dd901b6251456f87972ac2043cae285c707f2560c1b5410f95860294086c44d0839036e1fc95670b421e4c372836a80ab009c1fc802b09c60b7402a847901ae43bc08780db0236286c19989a30552315c49f893d128e25246148dd90fae39a40868a6f0d7a1e2c17583110dba1bcc0628a6924761f7a08dc05521de035c23c84c70e8e046c71b81eb12c21af444589f119d610b4550853b016e278208dc02b004e0fe416e805521de042409781ad047a11e406b810f0e961d1c271801104420bbc08d816f00323aac4b189611c76244c6d086830d0209640e3843502f604d455681371122436208dc02700aa11e406b80db002a1d1c0c483a30ca611543208b3d26b218da084c47901ae043c26382cf0eae24fc49e888b16ae30a45d688771d9618d40f6803f1999015601580550552298401b89490fae251c6ec893d185224fc50d82dd004e0fe4271810909a239a42cc810d14de3abc53485a507ca00ac1548037128e376449f89a314360fe48ab8ccd1176046c964410d866639a4268888b179e29844d19157021a29a42d283e5199a2ab445d88910b821a5c25d86a902c9043653089a30c3e311c299853b0d8e157c0cf41098666268c0158a1b09c61db4084827302fa0d3491181a51df902263cb8793069a1b741af405580aa04bc01581ad047a009c1858089025a12dc26886bd021a258c4b08969185a457c44587d704e63abc0b7818506963bf476583530fbd06163c1855b1cfe1dfc29a81e3038904363c186bd00561e5c3c98e37069a1b74139835f1dba4d6419e877f021a0612044c055061604bc01581ad05ba009c008822105de07a44b189611116244c0f884d122be02241a981f9086a0bea0fcc7f30dca1a02044c02b035a07a44b1822103e2134442a826122be25a43eb8961122638ec008823d05ba0fe4271808900321a0c34084350f862ab441e889103f227a42ff828104fe0dba044c1e912c600ac0d681f109a2457c4b0888b185a0c2c1fc8dd10bce179430f84d1047a3b2c62385330a76156c05b8089012507c64b487d712ce3764185802b035a08f4271876d058209cc0be834d1dfa54840d241e984420c2c01581ad047a0b7443b87970f260d3436e80190dca18d4139817d09a2083c46781c39d9601d61ea8419050e0ad202ac1c300560b3c01383f9096e1d5c49e8b57170a3af40f4807500aa1af43c59359067a04361e184c3021a087428741e98eae24f46148b57127e222c16e81f103d1083e445915710261fca0f8c2370f2230a45ab888b09a23b2c5d6862f113607b494c861f26b6087c8ab87de83db0e0c3f941e9846e1e4450a8fe30dca))))) (q (q (q (ReplayFast.packedGroup 6 0x30c52589471bb21d7402440af8d5633642fd4049802a030c5308a6f01e6012450d80af14d2292c49f8bcf1346251c6ec918519de1b1c49e8c291e6a103c00b85c0815f030c0248a1b002a03cc5378a4b127e27544a38dd9230a2f3c5309157029e05f45034049859e030c5378049002a292c5308a69134627540bc80af145905e616e8180809303cc00a80c3127e2f3c5258a6f14c233bc4a38dd9230a25243eb85c9134627544468399009228b4133814f140e050c2238aad0e160f8431240f3818629bc0bc893f179e00545258a6114d233bc4a487d7127a30a44d189d5081e02bc0c082cf1656049c36380f283030054525893d185229a4207876d04fa0b3c0c040af8b9224f4614840f127e22344a28adf12262d845e78267030608d433186351eea1f2c057418387ca1f7c3e181cf0dc622bc66f4181927e2f3c5308a6919de25243eb894515be2d844d181270526473c41a84470a3e1892024ca4b14c224fc5b08f59134601220a1c5c90d56050a0bcc0c314de00540a786cb029e281c49f885b16c22f3c5258a610b9227544468179165605948ab817d8d8e0514200941682f3167c49f8bcf149629840a78cef140e25243eb893f16c225145258a61134601245168267102e1c2c0578573074d012613e89490fae24fc5b0876d05ba01241a691cf157a4e12061c0c30ea104f62ae84cb0f263d1437281690b7a2edc47688eb1c7204d644584ed039644da061c0c30b4224f45ab8793127e222c5b080151e8a04d45208a5b0aba132c372813d09d904d606185a1002a04d44108a44826b24f45ab88770f2624fc44588410dca22e409a8449128e376449f8b610aba0e6c0bc4135927a2d5c3c98eab1e8a1e5c1a686dd185200545218a1f009209cc0e140c394f6030c2d0893d16ae04d452d8eab14b104d649e8b570b42030c00a9421026a05f453189af128e3764614893f16c2132479a8f5902f505f64a38dd9127a24fc5ab8eab132621dc8c28b61179e13240be4135948a1c7c52140c394f616840618135002a24f45ab8f450f2e1e4c511834d0dba012449e8b571e8a288c1398180826b29ec06185a1127a187c09a8b570f2621dc57f803a826b24fc5b089471bb2461449e8b571e8a2f3c00a85c90f2e1e4c1a686dd10e604d4167818104c24d120c0c93d185201d603a90de826b17245d08e91009227d4a2b8f59026a111c0a1c1430bf505f67ac8135195e05ee30c85c08187168400a8a4514f60054520876d127e24f44a38949179e216c5ab8dd90fae3d143c98bf5143e0d3402482cf141a21cc42389870d8e35cc06180e901ce0b92076c063109a03b20bad36927e2109a0b3c47b05c50596427932082c71b0c34e869b1272534c84c401d8042007400f92b912f504f689b876702d104d62d086ab02630ac422340a1899608842e78351002208f40e98fd90f3a15a4133896112260282096cbcf16c22234b1e85fe824f1ec411b81aa823718bc31a888b10b6455c15581750cc607b406d4117880258f42fe410f84e632ea084c65509fd03de3338e0b02be320407b81b9172204c2077c6d103aa286a076c37525ce0dc2022c6c9008a0164ab240ad869a0122044c5a70369020649f8943245d01965e78b61111a58f4587404984e6107a022c6c906f100ee0b386ec805b01bc6a6402b82c20e7a013c06f03f9005600a80270342009c016802b0d8617746ff402b802a088400a8027005a09dc0b783c7066600ac0d686cd1236197c3a382c106163f8c4b1896710ba376475886da805b00ac00a802d066600ec1a2402d802a0ccc01680490b3a009c022816f0bba1b0c0e4802b07be3a942178c2d069a258c1398ebd011238dc76e86dd26b20cf479781630cc23a0a024c479025900b600a8333005a0d14015803b9f0a06b2016c01506660724022816f00320f3c1104015805a009c00a8b5b1bce1b3473f821b15b10056015802d010200540ec81a9059e009c5ad8de70d9a218c73f858b16d6086c36280650cc200ec27984f9042900ee05294670076024a00ac02b005a076400a8049004e00b40c0828f1bcd0126016802b03b2005401385db0db239fc02493da810318a4016401581ae315c49e8c29002901260d99064805b009c01586cd015a01241e38dff15b21d1c016855b024e530c11c85951ae501260568081004e012401582cf01da03bc4d18a3d145a530c3688a690626063c3308751127e25144a4885b0ba22b7c3eb8cc1026e24cc537851f0a3618bc03187c3109a04f412b837681df0b3c59b8b57185234946968a2481db02b404080270d9a012401582cf0bde122423c878b062239ec3ab893f128a2524076885b10ce2b7c3eb8a3d145a530c3688a691982063c3308381026e24cc0f2839314de016c05b851f0a3607dc178862f0226486a076c049010202b424480270d9a1e2c18882cf0eae24fc4a2893d10b62b7c5ab8c290b423d145128a1d135e0f7c651910b21f61cfc374862b247a1082056c081004e1b34024802b059e02b41e38dff0cbe2b643a387490bc21d5c49f885b0db6049c14395270c1102b60568081009200ac16780270d9a16643ab893d16ae30a407680ef0212177436687971d7a022471b834d0dba0cec9ac833d04e63cbc74186610c1103be0768757127a30a45ab8599090229a44c98a351d7a022471b84d11caa) (ReplayFast.packedGroup 6 0x395c1d095d50a990206530875112921f5c5348293015a28b43df827d128a2b7c49f8b6113461af4339876d0b2e02fc0628bfb02da125407680d902e205cc04040ed8d7a55947ef8045088a040c68440bf8b2e1d444a487d714d21b74022855b1892126405f4067805602b400a905306a255841a9897f143e03b41678a090eae02dc49f8a2516c2216c0b285c70eae24f45ab894515be24fc5e7889705be019c31787b701b6051c47a40ed815a0d4450f82cf06a202b402b8a250ea2251c6ec893d16ae251456f83530b42461407640f3aae6001a02cc0592ac903c63a889471bb246142ad95db01b103b62e380ad0d7a225c6cb86dd01b25594022805980b211140cb40d98ab612a423d909d017f18943ab837f2aa6111a05bc0ad0d7a1bcc0588397014a2b0c03785a1045a0bda02bc6bd0de6178c32c869b0936122c022d56500ae059c3a3804481631af437985e316ca1a6c11c84450cb2122cab240ad8d7a028c056847b088a062c4f8806e815b2c9413993590e2a0c24186806f06b6078c005805b089612a417040ab82ce12c4050c4a900b502060408f5907ee25cc2db40818b8e3f8480e89190b6e25e41d986b680cf171c3ab893d16ae24fc89d82df191a412431a40498b4603b2015c02b002a06bc033855d09960ccc2ce804902a60d8c0d784cb0aba0ccc2ce822104d602040b780190b9e02c40508fb5015625841a280b712260ce41f78682810306bc265855d0d9a3eac32485db0e5e03c41d0834509d6064c460406780560ccc00a8153035e0124033834506a2020404dd04303590206199834506a208840d7808102de00642e7902512c625844b389131bb21a0c0e881cd01361d0c06c409b861638e4040816f06a206bc128808f8ade1e02040c19b1f55019e0158221066600540a981af047a01242f78067035a03cc0b780190b9e0c2c05f8fe30992258c4b08fb9185e38e461689130a321a041f28b0901b62334457856f086d019e0158221002a054c0d7833300921b342f783391216156c254847b00b604840b093fb245e18140aa816f0032025416a85cf26ce0c2c1f1848516120402015c02b002a019c4878a4a80cf019c01580490d9a005403a855d0ea2132c49f893d16c22d5c27580eb28e101d61748a1e80cf29ec03a808114d200ac00a8a4b0aba132c53789a305ba012449f911700ce286c2cc888b099614cc05684351efd019e265855d127e2d84276809512921f5c4a28adf14de222c4d1827305ba2dd419c922f140e023c05b92db226e14e414a80670b3609543d890a2810300ac00a80751496157426580490d9a380c397407585ba00ac04080750136298c62980cd8aba16741fe8bb71ac602b62658b610269026e629859d02790206015801500ea47446fc40758056167413980490d9a005432485db0e5e0b3c3ab893d16ae2e143c9834d0dba3f740fd402b809200ac53780752ace258c7d38bc5142a1d5c09982cd140101d616e802b002a2914537899700921b3407985a114c600b41678a150eae0e648cd893f127a0f9c1f283df10b62d5c51b89af015a18d43178a011076036c63981d7224a1eda016cd75121500ae040802b0b9e01d4024802d14d21684b1d402d8e7e17143668fab0e5e00b409b83a1059e1d5c49f893d16c2216c5ab84eb0ab61e2c18891630e36286a040c02b0b9e01240798a69005617542eb80750b420b3c3ab893d16ae2bfc15c402b810201d4024801513aa04b4534802b145a0334099809a819b268c3658a070eae4d1449f89451292099c5b08adf0fae4b6c066859f052a0e9c18a829e826705d43668c211902382c1ec87470efe04ca015c08100ea04b453489a3009200ac1678a1b0eae24fc4a2893d128e2d8442d8adf185237640b2840f02f20e6479a83e5147a02b450392db0c6a18bc06d8c730f9611fc4cc8b7e815b197c3668097015a01bc97a81390b66104426084a70e6e001c12e842682f31d5c49e8c29081e24fc42d8b6102ca251456f82dd1346165c0568a0725b61ec49a282650f6e0c949c2402b8d9a2dd448586cb0ab612a423d8d5b0056016a096c0491f56176c079802d01371b441679344810301d4024812d01020b3c3ab893f16c22e8449e8b570b4221dc755879314261b949a283990c6a099404d88de81030124096808128e904ce18183c4810301d402486cd1216156c254847b00b60b3c0b080810ead04b600a82cf0eae24f45ab80f30b421e4c7a282f7023b1b7458a40f38bb619246e8806f031234e42a38640815b1b340998661012e01ba03ac0151496012403a91d124e501d600a8a4b1f5619242ed8137005a0b3c5068757127e24f442d8c291982287c6e884c700de34e42d08a96805b05640164049809201d400a81af0aba132c199859d06c600540d7855d066616746ed80ac80eb012400a81af099201241998075003205bc09782ef044200540a981af018708f418580bf1fc630bc4b189611c7230b44898f5921be4a5c34083e5023a2ba203ac049002a06bc26480c300920bbc110801502a60ccc0978015035e03cc0d6812d119e25843c98f450f2e1b741a2834d04e601d2096d19b179e04b43f485fa81e70ccc0978015035e02b44b18e3b185a215486f826107aa4ea426781c90ca634e4037874d045e0892061c049061502b67a28797015a0d12024c751002a)) (q (ReplayFast.packedGroup 6 0x1fac5098b6513e502ae1678003017e29245208a0d130e1d5c04d893f127a2f140208b8916ae292c8ad924b1da611fc187856117a20d4c05588f70c6a306452140bf8006032405f898f14be50cc3aa893f171225043ba81b70ee20cbc3398bb113c502fe00180c90eae24fc5c480bf03520104265809111de223400980d8817f1d5c49f885b17122d8406480cd22b602fc06a40cd819203343ab89471bb224fc5b0893d07f21d0c7ac800314ea2d5ca13887702f500a63ab893f05be00a205fc757127e1d043a180be81b3000c1318a2b055a033c141895081ab4d14006c73f0b9a0032066c00314ea1d5c49e8b57127e509ca8484e110ee455c4468aff070e1082006c5cb007a0032064c755000628640ec818714350316001826306d902fe5e78b6117120b7c446915b0c22045a05bc7df0cc502c6198908d1b8d02b63a8894515be24f45ab8d95112e24fc5c4915b10b6455c3ef89cb0cc605141639212814b032c76f80a280531d4449f8b8922b62f3c3d28893088e3f846468401005225e201ac9791cae081c01a40a1860e0e5c1f880a51a760282055c6f30bc6194c794898907d6062405280a180de2b0a04dc0030135009e25a844d004d026e524832905b102060018a5f019e2a3203ac6150e621872036c5a30dca365a022c5a107321d5c1ea893d2a9618fa016c1451ff62664749402b87ba12c4068800a802b288c50f8caf1439001623c810c800700ac0018de716b603ec02080050352005425f866f1cf500ae001802b002a00140ec81a9035e15741858d68805700b400a80030f1e2754015801513de00141678757127a000c0ec80410cde38a450f402b805600b614d800280530a14014402b802a000c4dd8a41002a00141678757127a000c0ec87b300821bec6e78a4501aa287a006c40504de0a32002c02b001a00b400a81af0616000c0d4855d008a09ac3d981e70d9a4fc4002806c801b003401540459c1603dc033809503920f8c0b7402b80060104016812f008a05bc04082590b8e00ac1a2830b000606a400a81af0996004403a8220810300b400a81af025e000c0d4855d061601140b78ac903920b4c1358003035200543d9866d26d203e425f8bcd09861ccc3808b68808b00b4015834500060054185804504420bbc26b825904fa03f409781a9035e132c03ac5090aba132c6c183ab0aba132c42185bd0fd63404476406d99ca042c0c687a305750036366800c80cf09ac169806c808b0104001400d80061ecc0f3890d001a1da2016c0030f664da42ad91c110c500ae1358003002a0d7420f4003802a000c016802b066606bc57c81ac805700b4001801500560b3c3ab893f16c2292c7dd8a1a8057005401682cf0eae24f45ab800300561af433980450bba16745c28793069a1b74033808100ea015e2ae8056810309cc109827880cf177468d8e830cc2058a022c2cf0b3a35cc3398757127a2d5c6928045148228344c3859d128e376449f885b0ac6157c0338743055611fc5e9816880cf157c2b18757127a2d5c6928673008a290450689870b3a1e4c43b89490fae251456f893f00ce290c8a383fd08fe0c9414f811a80cf1d5c49e86730c3e00be5d6803a805b000c00a802d035e0ccc2ae859d005e0d146ed8d24805f000c00a802d035e132c2ae83330b3a09ac19c802f1bed00b61678003002a00b4525855d099600ac35e8755127e24f45b08c2909d60e8403385dd0c2a1cbc32f832080cf000c00a802d149615742658755127e2d8427589471bb2222c49e89a3005619cc5308f590756019c51688fd0b3214cc2dd84871ea9019e00a802d0006292c15680950aba09ac19c82a305a6108a02bc59d099624fc49e894716c2222c5ab885f1bb2023c275853310ee451c1be8a8a808b15742ce84cb127a2d5c022402d859e000c01586bd0ce600543ab893d16ae00b42658056805b24f45ab859d1a4a00b450f40578b3a157442f8d2501990116066885e800700ac00a8003015a0114033823900ae0d12033c0ad0bba1af4330809724b624cc30a806f1a3649540ae83bb0446112c25480c90f1602ac3a28059885216ca02bc0150056000c0568045059e1d5c4a38dd9127a30a45ab893f10b62d845168a090b4202dc51289af143e0594512897f28ae0bdc76d808f081e0f9432f86350c5e036c499847f026e463a022c5dd0d7a16b40f9865f1e161114a69956507ea0282001c02b002a011419981af015a0d141a8809b008a00ac0568345025e0ccc00a805702de171c185805908ae0d443cb89671bb2258c0b781af047a3fdc26489e5186630bc13383e5000622fc9644059808a0ccc01580ad068a0d443cb89671bb21af47589564808b00ac056801500ce292c5168751127e216c0778067002a292c0158a610ea2251c6ec894515be02b451680b114d20b3c040834d069e02fc8c280450ab603c406c85bb091a2fea022c6bd2aca011422280590dba3424062810502da03ca02cc6bd015a016205fc0ad145a0d3c5308751128e37644a28adf127e2f3c53485c70ce61db42cb80450ab612a423d805b03ee02fc5fd84950fc6189406c88ad1172010c35b8caf041502fe24c8176808b1af402280ed0dba05b40624081949629843a889490fae251c6ec893f179e29a40568a2d0f7e0a4c0408eb114c2268c35e86730eda559422b844512e6) (q (ReplayFast.packedGroup 6 0x4960018b1c8243000c477411f80062aaa08dc003284d045e00194a0821f000c0ad410d80062c2a082c0032ab9040e001899e8203000c53640f98006083207bc00303dd03d60018a1881e7000c52440f18006299a077c00314e903660018a3a8163000c52f40ad80062812048c003145501c6755936d12c245cc99a403b8d66232200ec01d00760104038404f8ea6365c012893f0a52180a01dc003003a297ca428a611422263c2d087510462123c4a8824b129215d44f187d725fd0076001801d009e06a40ec803b14ce010406786ce8077013c0d481d900821d6449f80910b8e00ea048cb890121013e001801d009e0364533404f800600740068759127e2f3c5c48c01009e29d450d814b192e1194516855b0ac2029423c8007096211342258273015a002c08389e104a502b6001893f14ea052c5928a2c809f000c3ac893d16ae251456f893f17122f3c2e3804f143203340ee8874809f1d6449e8b57128a2b7c6ca85c7112e24fc42d8bcf015a18d40588fe309a6013c66640ed8d6215d401240e5895e1afc0c540db88960d8206cca1314d2264c2d08757127e24f45e28b8916ae3a1c925915b10ee2f1c3a18757127e216c5e28e871712456c92584470f8e04fc14489471bb257748f640b1a2ae000c4cf87df024902b62e380d901621d0c05640d98eb224fc5c4915b127a2d5c4a28adf10e903563ac893d16ae251456f893f0b8e2f3c5c480cd12921f5c2e388971b2a21d4031832d279103363598773040a17ea027c0030b8e267c132813f009e0aac1448b0d0bfa03940f040c98ea624f45ab85b9088e02ae196811e8103111c18088390a9d01c60ec8b7d1712020201dc4d1005b000c016401d807600740ec8759127e2e245468041019d00ee001801d03b206a402088ef09a21d5c016c93d1c520a8200ec00300e2007453a802d147a1d4449f8bcf1712216c769814f000629d4530915b1346281c0a291f1184a137c06d8329051100b600e83f9029e000c00e89a314c229d4038800d09c6281c0a28759127e2f3c5c4915b1da647c426f889500763a4a00ec02d00e200745b280aa817f1ccc88f869a8157033c8f64005800a1bcc2f184790712084c175840281532d0c1188b652acd0076016801d00e201343a8893d16ae02fc5fa404d800628acaae83131f4e37d45df81c106e100b60018071005a297c8f6800314be00ee106802e805b000c038820d005a47b4017c6a5019e178c379869d0d3608ec329911f1ec213fa016c0030eb224f45ab861f284e1e4c43b802f000601c41068759127a24fc5e789471bb2509c0168a3b16ae21dc3c989490fae25145ca9493140a267c30f80ab009a00ec100846b1cc501363ac893d16ae1e4c4a38dd9127e216c5e791590e4100b60018b570f261b74502800d09c60fe402686a503ea00b439f82b1112101363298ed50e6500be0fa873f0b9200ba00ec071003a01343ab893f17122d94040404d803a053c3ac804d00e224fc054893c817f0d3408740a997122a34353809b8c3e02165ab84d10b4e3af45d688770075013600e8759127a000c5ab8b85069a043caae4043927a13442d388f110bd0076038801d13fa010c001943714bd010e0018a5f019e19cc4c78759127e25245c487d70b56325c2b592ff13c50076038801d000629d43ac893f1712158464b401d80e200748f68003003a01c4502949303ea1d64094873f0e8217342e5893f0292222c026809b010a010a04dc46708b6026a042c0030eb224f45ab8945172a281418d819d145605b45bc8b848087000c072899f12f9007603880430d621acc3ac893f178a2f3c5c4885b1116052c2d5801d08fe111c407938706a618d42d48d97092602ec268853a8087000c038899f29261d6407a893f128a24f44a3894905ba2f3c42d888b172a2d5c6ec87d7008602ac05480851bb9010e021846908d6117c2fe873f0b9a172c7be91d28157000c50286a50d5632b49448a6d069a05b42f186f3132a4ad463d40a98006267c4b980a38112111a04dc5a70a65021607380e9052101c60018a1b142225ec50c8759127e24f45e78b8912260144038818f16ca28540ed80cf036e323c67e8b8701d2111c1fb88ab00020454089885307a214ac34340719436284430f800d0472469c04d847901463abc00189f314322854038813b154d01c60018a190eb224fc5c48051249625ec0128577088e11fc49e8b5712262f3c50a89b700da01c443983530109028e001800d08f2286475780ce8137000c3ac893d16ae251c6ec893f1712286410b859d16b24bc443b902300750036001800d03de01960d69261035d00a600181ef0616077a006c2cf000600345068a49148202ac5178751127e052c50f8b891da6456c42d8bc5130e026c0208a4b249611fc1878a8d0ac21dbc5e886a523720d341a980a313c218d403780a91d5e290a006c2cf000602ac006898f14be50cc5088a330eae24fc5b08b89128206dc3ba87710ce60cbc4f183ad2a69003605580bf001a000c3ab893f10b62d845e7899f147609c40b282df0fa60d1c7ac80650e82172c1558404801b1d5c49f8b6110b62e248ad800d179e0074014400d8e82003205fc00303b228644bd8a1b141615c43aa88010762044449f8945127a251c06786b30d62371c39f84cd16c22b7c5ab8dd9198e13c473180e51396) (ReplayFast.packedGroup 6 0x278a003c00700d3025451240078b8e1d4c49f8945127a2f3c5c48adf16ae30040668d95000e01a403d887480d3515c4328a1e800f1d4c49e8b570b8e251456f893f179e2e240668c01000e01a203dc35129a901a62718753127a2d5c2e3894515be225c6ca893f179e2e240668c0112921f5c4a38b7723de01ec3178875112a0cb46e380e708c602d421d8199032a17f43498068812b0c64ab540938ac2371a03dca2512fe28b406a8a2280eb09f4002400d8b2e0032032c56b12f901664d0846e809b176c101402d8dba49d2002c2b30009001e5c4832310e9001600381d903520014016804d0df6021c1ea84f701ed013601680f70592001c02080110442076406281a902de173c2688853129e1dca016c0070352001401686fb0c0e021a016c00703b201040d480050eae00b40a7804c805b06a408080f109a2173c016404d927e216c0a58b43144e166426d40459d7a047476540438fe61b7485c401d86aa1e4a00dc4690656278a006cb8912261dc4340855b0171001e00680f700ca0034199801b0b3a03dc2b08005000e19242ed8c5f04ee0b2407c801d0265006e00680f700360192014c029035d006e0068333035a0014003847900ea4fec1a2400d800e003402180930b3a006c07a80f30eaa0ab42ae893f127a251c04e888b16ae376489b8d251cc602ec5db81688037187c00d4043801a010c0778a1b0ac2123a021c005000e09dc62f800d01f219242ed859d0eae24f45ab8793003b1b742738fdd1796021a00dc5610eae24fc021817e801b006c04980070036001432485db008a001c00d8757001a03e400286490bb6007449f8b89151a1a9402680590ae254944c3823080b3061c0a4404d8de608ea00dc00d000a001c2ed8479009a006c625404d88f208e42ed8dd10121006e0028007001a01ec23c85db1ba208e48d3897f0462289a006c01b0126006c00280070c92176c0068045808a03ca006c00d003b0da4506400d8eae24fc006800516ca1d5c49f8b890c92176c5d182730d1a025453f8e3f0eea0344912400d9712579c02c85710019006e00280070bb6317c23c8223003603bc50d8b65065225443ab86a5127e0e3c0a5801d1459006e002800704ee006c07a88db0099006e002800718be176c11184ad08f209dc3ab893d16ae02a400d833e81531d5c49e8b57127e216c0548058812f2abc9718446812b15c4a928987087a49d203dc82312723ffa003c00700f6019407b407b800e01ec049c0ef024a123c50d407b800a001c2f78757127e24f44a38b571852376403d809301e2392c047cb61023604a479a808f02f5024e0c3875680f71d5c4a487d7127e2e2450680f3130e05245468ed3046215d4015c07d13c50036079814b143d001e002800701ee06b4199816f005608e41a280f900f606b407b85dd0d7637fc02581c90dee1be41ef82d509ee02944f0800c805705bc19980f700ea0d14015807b844200442d7407581ee052c1a8896117e9001e002800700ea29a407789a31436281c194880b1b8e24fc4a2855b0aee15842ba8b8910b62b7c23c8a8d0d4a01ec53792db155e024c51e851b0c49024e1e3865f20e2143c09b80951a3d01ee0778a8d0d4a268c07c85ef0ce6177402589e31bfe1b744508be7147901d607c80070472001404b8757127e24f45c48b57003601fc05b807b00ea3f8c0494075878e197c03a40b79326284c1188a6280eb44ec725862512323f8c2f78a1524a62a342ba86a50d6a07dc03a401b81f2006c06b90ef1c6d006e02586dd0f261e542ce834d014a006a04bc00513ea202c49e8b57016d024e4cb8a3707be16843f8407b9fc6280203cc4ad00b5001e00280f9000e286c93a86dd009648aa003c757127e2e24002866100f603bc0a58c97151a28b42ad85610d4a0d6423c809700f209cc0698007094e16cc083812d012501ee3ab893d18522d5c002807b017e03c409c807f1cd200ac02640bf8eae24f45ab893f171203e400280b70cc209cc0158c35069a325c546855b0ac21a941ac809700f204aa015c273005502de65f811928e101ee3ab893d16ae24fc0028661078e40bc03d807f81e2046c755810080f719841e3902f17122a34a3886a504e60f1c07c8dff0bee1f3c3c987970dba0d3412d81471d6e01fc182405981ea2824adc956a80ab08a414e847e8057198435d8811012e035a00ec0cb095a0e4a002c01d01ee00140d48561035a010400882ef018a134478b400d81ae09cc07280a5025a45d4184805b01f600ac003844d08960162002c0f9003a03dc1648333035a04bc11e800d061601ec0b7805512c22e240a581450ee6325c1a282210d4a15840048273000901560b7830b01f20ccc07b8cbf17ea3d1436e834d068a09cc05b889900a902de35282f9002101ee2e3807b12c625844b48d8b17121f5cac181550c6a0d4c375923b262101ee89d887700f62264546897512aa04fc6c580b680131bcc2f180090d3602fc88f810880f71ac435986a5227626bc3c9807b0c6a1b742238155071a256c25987d70e3105568ad924b1da611fa001c003089d014e00180528067000c0194153800606c20a0c0030281004e0018012829f000c0d3407f800601fa0a4c003061d051e00187a6828b000c17f413d80062ca209cc00329f504d600183948267000c16d412d8006254a094c0032a11)))) (q (q (ReplayFast.packedGroup 6 0x324048814501f6055401380a7029e3b8402d83bd1e4e16ca027d42114c2296c9ad82cf009d038601287590ab624fc1228506806b033c020803481070b3c06a4035859e04a406786730eb224f401a8039810a29a201ac1290eb2251456f893d185224fc5e78c0111162e2406780070ce6138c0c782dd01c2298426886b30d62171c01c85a510a624a4093808329aa00ec26f80350c6a22541da83df046903860c780d509a2169c0704129819e03fe23c800701ea04a407280a50216016c18480a7095a03fa08ad4d513d5036e08a812c80eb12bc256811901b6016a01ac0750069022e03a8316800b022c0024159873a00120abc2b7000905561df800482a33204002414f878200120a5cbd9000905263fc8004828f2a640024145ac5e00120a0c23f000904fe3f68004813f01d404f413d98360012099ca93000904b603a83f682570cd4002412982d6001208ed631000904666ac8004821f3a44002410ba5420012084c075103d041e03a8818820b35ec00240a7814e001207ec2a7000903ee151800481eb09b400240ed866e0012073c2970009036e0b0800481af056400240cb82be0012064c2d3000902fe05f8004818f2d5c521841714c503165178f3128b22f9a05fc07b00de117200ac6bb0bba005201bc5670ad6261c4fc8a41006e290c4bb8407019102dea108a5914b60cac05ac897018d00263b881b70d4a0022054c487002d0286003807700f601ba043c751127e2f3c600893d16ae251456f8b8913f2290401b8a43080e25dc076808710e901ee00280a500f5024600281510a3901de00380a5164a01dc005408791ee092a03dc1eb0e2a17ac95086bf076d002e0028007014a2eec1a6835b14f2002c2cb80da80ef00143a8893f1712001c18892a10fb2118435f80698ab6062a032c0051e3a4bcc688405585a202b201bc2cd13f1005634d869d04761114225807727d1001e1678015000e015401b81a909a21d6c49e8c290279001e02a8037000e1d5c49e8c290bb606a437d852f1e5100de02a80150122001c03a80b1006e03643ac893d035224fc5e789490fae134447e8c29122603f43c781030c3e010408081211e220abc2fd83af074a33343e1892300ca07fc3df84de80cb0b9c34182371caa1bc201bc759127e24f44a38c291bb201d400281a9179e0f4c05680fd0162010408081211e2217ec2cc80370151015600a80ef020a03bc08d8a78802b001c00a8069002a01540d44015814201943ab893f1712005405a8770802b001c00a86a50e5e0e84003801500ca02842ed809b098e021a032c005002a01ec0508065000d019e03380048143001400a80070c9202e462f805b014e02846da80050ee60c4421587d48143001400380150d4a40040ac87d480d301d407e40658c922a4c0de4015802a06a4032806881373534002401580ca01ec04d8b7d019e2f3c5c487731ce60c6451185c90029026e04d8065019e1d64012893f127a15b45e78b8916ae13743b98e7319c228b4044832b012d026e03280cf00f61d5c4a8893f1ce62f3c5c481b70376156c23c8f1107420b12032c041014201ec3ac893f128a24f45c48c290136268c5168a61147a420c67084d10d6623f403285cb074a0f5c87d8529071501962b68064813702843ac893d0ce6026c00340a180f602dc3ac893f171202843528773179e2d8405f8edf01ba0c6450e8a1f144600544fa96432042172c3f540a1800e1bcc03d80a0817f001c05ec479017902de5b28006810f1d5c05b893d16ae021a05ec659000902ee002806f02a2302a05cc0050bb6411a05bc757127e2d845c484eb2c3d02d62b38156810f159c5258d25143d01ee03a800700f606a407e805480f7001407c80070ca601ec3ab893f127a2d845c48b5707961a9405a8c110bb6019c3979047074243c4a0f840b197e1b7404340b58ca6178c3798b651fba1cd44de810a80f703e400382770eae24fc49e894717122d5c6ec803f00d62cbc06787731ce603a46708a2d0b42288c0288cbf0aea21dc372931680d7001432985e30de62d944c48feb1fba06241f5821901ae01ac209840b0a1900ce9d48004800f01ec0038041020203c40d48033015a043c4a2893d128e2b7c6148dd925b602d475280d8816b0fe426885991cfa093a054d0eb13321faa019c07b0066001a03dc0070082001c0d48759127e2e240a0803f00f61584841407b8eb224fc5c48a271d660a742e788b680d3033c02ac5610049001e02a8091000e03bc03480ad00f6202a034c0050ff2045c945405580aa01a45168125210501a607c8055000e01a40028757127e24f45c48b57079632fc35286dd0dbe559c2ee87f90d3a1a6c11d93e90cbe447a02ac007015229a40028a2d13462c04503880b210624fc4a2893d129215dc5c48adf0fae338405a8a6f25b6015431a83e70b3e1b8488440b58aee15d44d185ef0ce600aa054c069000e03e43ab893d16ae32fc36e86df0096559a04ec6df16b1024e8e89274800f001c04880ef0eb201ee49e8b5702363d12003c007145a29845348759127e2f3c2e38b89019a33848418b8712921f5c49e8c29128a2b7c43383191346024c191803b088e424c40785c7069e18d41f38b2716421d0c3e380bd20e9001e0038a590eae55844c78a23127e24f44a4807b17122d5c3eb951919c24094656809588d6) (ReplayFast.packedGroup 6 0x290c525898723a229140628b3b22761f040a0844313f1005600a80070002001400489a314d2281c5378759128a2b7c58b92db12921f5c00382dd053a01f43d88114802b00243ac89490fae24f45ab8bc5002a298c2d0806d00920a74743807d19d100563ac893d16ae251c01f89490fae376449f8b89178a392c89d80b2800b032c33080050fca304c053811880131d6449e8b57127e222c00080090bba1aec0a48a431496392c89d801f01f200b400a4009800219cc3ac893d16ae001c05f80090071007e00382dd16b213442d3804280131aec2ee8dff01f2012c36e8ebd116a28f2001c0750a1d00060038059000203bc00180f314f624f45ab801f02020124058893f179e33bc09089490fae251c6ec8b77059e040c01d806d015e002402380ac80930d4c7f640478c4a18d445c84470f96097c82c4009859e03bc0c780090f2a1e5c37380488077000400f810114f603bc49e8b571fc603c200fc0070ce6000400180f314f625243eb893d16ae0b3c0778057014a007c078803b069a2b1408580ed088a24d201dc7951892231a00fc00101de000c0798a7b128e376449e8b571852251456f893f016236540474003800e00ec0098001059e011c02e861f00760404058800701ea0b740778759127e24f44458b571852007c05684d10b4e4c947649161175a21dc0b4834d0c2607b415d8109113a0fa40b6813b07f2000a00fc01f01dd011e02e800100761d444a38dd90352001c08d80470b79017601d800700ba004c00082cf01de045c5ac405d800203c401d8121020202c400382dd035203bc08b82cf0eb2365c9ff893f128a24f45e7891315be2d5c6ca8135112e1f8c03184091076223c41591731eea030201dc04f0076000402080ef016203c42e382cf0eb2251449e894715be2d5c6ec8d95112e16e445c804101e200ec077859d15e20fe40a94001806a000202cc0410025013e00380f50bc6052c0f5818904ea048c02f80e70799007e5c28009869a043a000c009019e007c3a88f1d127e24f45e78b8916ae13740db80e9000215ac2b3832b1496028c52240018012033c00f8f1d0ea224fc5c481b701d22f3c26e893d1226047c09294330002323c2e48f11028604ec5c3844711561f1c4398bad208a1a02000c0e9019e137408f81252866323c2e48205170e111c09688ab0002044c1e8401f8012033c16780250ac2001c00f8009019e0b3c01280478ab6008623c809b23ce051c2f280d30299002600f861f0ce600243a8893d0042011c00f80090ea224fc5c480f9005e1dc405081248013007c1678759127e2e2401d800701f201ac2b08008808f2d9400f403b800e03fc01e402180420214525403781a2194c9a0876b26be0fac069401f803e00d60208013000d007e01d80372842033c01a800705ba0b3c0278757004a2544688893f128a24f42b5856d0656007c4898adf16ae111c0238a0714d229bc09d92db0101011e43a808914c500ee01b9421019e00d401d82cf0eae009478e832b127e251449e80e9179e2b7c6148c01008e292c5038a6914de27542bc92db164e27aa023c03b059e1d5c49f8bcf006e033c012811f2866011c6778092808f00d41678757127e2f3c600893d16ae251456f8bc5019e3c7419580252842047c04380b5021900ee00380372842033c16e84e308f20b3c3ab80251e3a24fc49e855b01d22f3c5c48b5718020cac01d85f90bf62e1c1d084df0a2a0b1444a806507f204ec1da8107049900eea1080cf14b2298452d935b001b003475540378ce600d4023805909a200ec3a88021127e24f44c38a41148627e48f780370a2100ee01a8a4b140e29844d18a690d96159c5bf8d5b0eb6171c1d983ab013224fc4a2893d0fd62f3c5ca8adf185217ec47d85a5007618d202cc035059e1d6449f8bcf180224f4614894515be2e545c48b61000e01ec037804700b2292c5038a6114d20494a0f92c7081e554c1d587e6806f00dc5c6405980ee011e0038035007a19cc1678759127a00e41678759127e2f3c600893d16ae222c0038561004a371c188815914c2171c046403d81ea11e407280a5021653ac4e08156806b00d4003803d002500862658567000e0b743a887d91c0224fc196832b00422e24445877108d2011c28b88b3102a474c1be8058807b010401ac03d2842033c01a818f0ea23c7449f8945127a2f145e78b8912262b7c5ab8c01036e020c07485670af20cac02388b300ba02dc04585f9075634441c283d1022604b202ec9d500ba2982045c03d019e00d478e818f0ea224fc5e78c0101062e240db8579127a2d5c4a28adf178a02dc06a80c680bb344406d8c8c807b00d43a8893f179e3004339818f010600f43a8893f179e30044a28adf11162e245b0893d000e0b742688567245248b401c92c7065613ac3b8846908e6278c023851700022dc42f888b3102a11bc24a808a807b03240c780350ea224fc5e78c010106251c6ec893d1852251456f8b8916c202ec03b89d514c229a41678125283e15ec697803d022210042e68b2700b9020e5258a410106290a045c43909b100d601a800701ea03249384065804a1dcc07484e3019a022c2fd80e109be04b40d9889500020fe41da4035812200d40649421000e03d43a88065127a2964530900514b5024601a82cf004a3c742ad83110ac2001c013c47901ea)) (q (ReplayFast.packedGroup 5 0x2c23c812f0616092c064811d004600240728079003d008e0008007007e05bc2e3855b0aea007c11080110032037c7f1899112c22e24489805101521a0200fc47901ca042c013401b8002001c1998019002208840b7812f0b8e006c0db800912aa255c2d18e3b122e18d46ab8681111e411200dc007007e15dc2ba851508fe20fc31a85a300e1002e000803f000e0d141998351063205bc09785c7001609644bb8407220a443c165887d10f6068c71d8b89170e23da00ac001000e0ccc008801920f9002e000803f000e063c1a2833306a20c6409785c706162fd47b98f6b0496259c4b4846b0d6611fc6ec87d7109222ec2e0837304ae01841158e250975002600080070666088400c8db6800f000407b400388f2000a002c0a7027e304c09e4001806a002c00480050002019c02a8757127a2d5c61480ef000e011400f400b8012001407880ef14f624f45ab8e4b128e3764614893f01e6023c07740058012001402781010002019c02a875b127a2d5c003804d01de012442087fb128e2ddc13b80d9015a00c4271864918be02e402d80dd013d00160058009059e03c40028101001202740774005801600240038001000a02b407880ef0206177435d8dff027229ec2d387f11279002e0038001001203bc05f8a7b127a2d5c03f4009859e00ac00d80150eb20004004803f127a2d5c49f8b8916c217bc055800b1496159c01290b10d4a03aa005c02300162912015c01b0eb20004004803f127e2e2449e82770bb6001c07a8649000a317c05c810b00b6029c07e81370056281c51e8b8302da09243218a7f1c7e2b6a015c6490172317c02d80dd0c3e2d5c04280238112025c557802280370004004801b0002001c00fc6490bb603d4082806f01ae06240998d39160a00dc32080ed1c7e0c2200dc04d000d00560008009002a019c2ed86490de6091c81783670c7d005602780088017159c9168ccb003642c2004c00b00121d6449f8b61174225243eb894515be2e24000801f14d229bc9638b17002a4b6c28f8a070622054200fc759127e2d845d084e3127a2e2400f80c70eb224f45ab8049127e2e24963894515be173c44b8014803f1d6449f8b89258e2d845d089490fae24f45ab8a631c96132403e867c8017002c33980090eb224fc5b08ba109c62e24963875912921f5c49f8b61000217bc092941f004a11a4015400b8ce600243ac893f16c22e8449e8b5717124b1c0058567245a332c01c914721620824725862508d2111a005c0010d76001c2ee91a300f601bc0058311021601a43ec40158c4a18d4557802512a215e427440098eb224f45ab894515be00040038009002a) (q (ReplayFast.packedGroup 4 0x34c095805a8013000400383450666000c004825901f20b2c017931e801300cc001c001000e000c0208011035215840bf88eb000b000418585bc800700040038005035e000c19980530b3a004400c801c800b001c0008003066600140008009000605bc00083330b4e177435d8dff0392006c75286dd185a3a62002c011003201ca001c001066605bc00a80030016088400880190b9e000419980290622005a001c001000e0054004833302de11e400f8023044200442e7800303922f9c4838adf12ca0032001c65f078e00140014023801202fc00ac00700020d1418c802900020ccc1a28351001205bc00f8df512c625846c58b8910ce00540008007007e0c642f786730bba1aec6ff81c917ce1d045cb8ce1215e0bb40718094803f000419980090dba006400dc0f90095005e000800701ea06bc2b88d33187a255c1a68917218d0026000800902de000409780010666001c01f85a709a2090c2b08c2f0496006c1a986eb135e234461989670656005c3e4401b800e13442b085a70486006c0bf88cf11d6258475286191309006e003803f0d6616f422382b111d10026000816f066604bc004800b0442004400c8001035e13242e380c2801700040294009800e000400582dd02de04bc199800904b200f44bb84070035002600380010666) (ReplayFast.packedGroup 2 0xe000400181af00a615c4008877112b237640024003800600242ed864904ee003c04d40098002001c00481a90082004c1a2890112b237646a1800680130004003803f00120ccc09780030616092c005856109a200146d7824311d20cac098400b88f202f410191e70042051c2f284af095a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458313 : (runProg 6 (evenMask 217) (s2458313,get4 s2458313 0) p2458313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h32 h43 h44 h48 h52 h56 h58 h59 h61 h64 h91 h112 h120 h122 h123 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u16 := (R u48 (R u32 (R u12 Z758 12) 32) 48)
  have u96 := (R u32 Z1587 32)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2458313 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3417,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u6 Z1071 6),Z4043,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1821 u44 44),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3618,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1274,(R u70 Z1951 70),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z721 71),Z3782,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1466,Z2156,(R u120 Z2840 120)⟩,⟨⟨Z931,Z3912,Z931,Z931⟩,(R u1 Z1650 1),Z2361,Z3204⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3488,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1105,Z4081,Z1105,Z1105⟩,Z1846,Z2606⟩,⟨⟨Z453,Z3653,Z453,Z453⟩,(R Z1317 u122 122),(R u71 Z1993 71),(R Z2751 u125 125)⟩,⟨⟨Z814,Z3818,Z814,Z814⟩,Z1490,(R (R (R Z2272 u76 76) u107 107) u112 112),(R u120 Z2892 120)⟩,⟨⟨(R Z976 u52 52),Z3936,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1693,(R u48 (R u43 Z2388 43) 48),Z3246⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3531,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u71 Z1146 71),Z4116,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1883,(R Z2642 u123 123)⟩,⟨⟨Z607,Z3707,Z607,Z607⟩,(R u32 (R u12 Z1387 12) 32),(R u120 Z2043 120),(R u120 Z2783 120)⟩,⟨⟨Z856,Z3860,Z856,Z856⟩,Z1526,Z2306,(R u57 Z2927 57)⟩,⟨⟨Z1001,Z3978,Z1001,Z1001⟩,Z1727,(R (R u48 (R (R Z2460 u16 16) u44 44) 48) u64 64),Z3320⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3569,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1216,Z4152,Z1216,Z1216⟩,(R u6 Z1918 6),(R u120 Z2686 120)⟩,⟨⟨(R u6 Z641 6),Z3741,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1431,(R Z2112 u107 107),Z2818⟩,⟨⟨Z889,Z3882,Z889,Z889⟩,Z1576,(R u48 Z2332 48),Z3097⟩,⟨⟨Z1037,Z4004,Z1037,Z1037⟩,(R u43 Z1757 43),(R u121 Z2523 121),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3436,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u6 Z1077 6),Z4049,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1825 u44 44) u52 52),Z2573⟩,⟨⟨(R u65 Z399 65),Z3623,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1291 u58 58),(R u7 Z1965 7),(R Z2726 u61 61)⟩,⟨⟨(R Z735 u75 75),Z3787,(R Z735 u75 75),(R Z735 u75 75)⟩,(R Z1477 u125 125),Z2165,Z2845⟩,⟨⟨(R u91 Z939 91),Z3918,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u1 Z1659 1),Z2372,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3501,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u7 Z1118 7),Z4087,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1850,(R Z2617 u52 52)⟩,⟨⟨(R Z468 u76 76),Z3660,(R Z468 u76 76),(R Z468 u76 76)⟩,(R Z1321 u122 122),(R u71 Z2000 71),Z2759⟩,⟨⟨(R u65 Z828 65),Z3824,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1494 32),Z2278,(R u120 Z2897 120)⟩,⟨⟨Z980,Z3942,Z980,Z980⟩,Z1699,Z2396,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3546,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1153 71),Z4121,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1890,(R u120 Z2674 120)⟩,⟨⟨Z613,Z3713,Z613,Z613⟩,(R u12 Z1391 12),(R u57 (R u43 Z2067 43) 57),Z2787⟩,⟨⟨Z866,Z3864,Z866,Z866⟩,(R Z1531 u96 96),Z2313,(R u121 Z2943 121)⟩,⟨⟨Z1005,Z3984,Z1005,Z1005⟩,Z1736,(R u57 Z2493 57),Z3325⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3593,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1237 u9 9) u27 27),Z4157,(R (R Z1237 u9 9) u27 27),(R (R Z1237 u9 9) u27 27)⟩,(R u6 Z1924 6),(R u120 Z2690 120)⟩,⟨⟨(R u6 Z653 6),Z3758,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1440,Z2135,Z2823⟩,⟨⟨Z896,Z3886,Z896,Z896⟩,(R u32 Z1588 32),Z2336,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z1045,Z4010,Z1045,Z1045⟩,(R Z1769 u3 3),(R u121 Z2531 121),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3443,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1091 70),Z4056,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1829,Z2583⟩,⟨⟨(R u65 Z412 65),Z3632,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1295 u58 58),(R u7 Z1973 7),Z2736⟩,⟨⟨(R u1 Z795 1),Z3801,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1481,(R Z2169 u122 122),Z2850⟩,⟨⟨Z952,Z3926,Z952,Z952⟩,(R u65 Z1675 65),(R Z2378 u112 112),Z3231⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3510,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1126 7),Z4104,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1864,Z2623⟩,⟨⟨(R u12 (R u11 Z529 11) 12),Z3666,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,(R u91 Z1359 91),Z2005,Z2770⟩,⟨⟨(R u65 Z835 65),Z3835,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1500,Z2294,(R u120 Z2903 120)⟩,⟨⟨Z984,Z3956,Z984,Z984⟩,Z1707,(R (R Z2429 u107 107) u112 112),Z3291⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3555,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1163,Z4135,Z1163,Z1163⟩,(R Z1901 u69 69),(R u120 Z2678 120)⟩,⟨⟨Z622,Z3719,Z622,Z622⟩,(R u12 Z1395 12),(R u57 (R u43 Z2076 43) 57),(R u120 Z2792 120)⟩,⟨⟨Z873,Z3874,Z873,Z873⟩,(R u32 Z1538 32),(R Z2323 u125 125),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z1022,Z3992,Z1022,Z1022⟩,Z1744,(R u57 Z2502 57),Z3333⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3606,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u121 Z1252 121),Z4165,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1938 70),Z2697⟩,⟨⟨(R u70 Z668 70),Z3762,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1453 u61 61),(R (R Z2143 u44 44) u58 58),(R Z2831 u56 56)⟩,⟨⟨Z905,Z3900,Z905,Z905⟩,(R (R u32 (R Z1610 u16 16) 32) u64 64),(R u48 Z2341 48),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z1054 u69 69),Z4014,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1794 u107 107),Z2547,Z3384⟩⟩⟩,⟨⟨⟨⟨Z35,Z3456,Z35,Z35⟩,⟨(R u70 Z1099 70),Z4061,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1834,(R Z2591 u122 122)⟩,⟨⟨(R u12 Z434 12),Z3642,(R u12 Z434 12),(R u12 Z434 12)⟩,Z1307,(R u7 Z1978 7),Z2745⟩,⟨⟨(R u1 Z804 1),Z3810,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1485 32),(R (R (R u43 Z2191 43) u44 44) u59 59),(R u120 Z2888 120)⟩,⟨⟨Z963,Z3930,Z963,Z963⟩,(R u65 Z1682 65),(R u48 (R u43 Z2383 43) 48),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3517,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1132,Z4110,Z1132,Z1132⟩,(R Z1875 u5 5),Z2630⟩,⟨⟨Z590,Z3689,Z590,Z590⟩,(R (R u91 (R Z1373 u75 75) 91) u123 123),(R u48 Z2022 48),(R Z2779 u56 56)⟩,⟨⟨Z847,Z3841,Z847,Z847⟩,Z1514,(R Z2301 u61 61),(R u120 Z2909 120)⟩,⟨⟨Z994,Z3968,Z994,Z994⟩,Z1721,(R u48 Z2437 48),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3563,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u120 Z1193 120),Z4147,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u6 Z1909 6),Z2682⟩,⟨⟨(R Z630 u69 69),Z3733,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1416,(R u121 Z2098 121),Z2797⟩,⟨⟨Z880,Z3878,Z880,Z880⟩,(R u91 Z1571 91),(R Z2328 u125 125),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z1031,Z3998,Z1031,Z1031⟩,Z1749,Z2511,Z3341⟩⟩,⟨⟨⟨Z315,Z3614,Z315,Z315⟩,(R u121 Z1260 121),(R u70 Z1946 70),Z2704⟩,⟨⟨(R u70 Z677 70),Z3775,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1459,Z2148,(R u120 Z2836 120)⟩,⟨⟨Z925,Z3906,Z925,Z925⟩,Z1640,Z2346,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u6 Z1060 6),Z4037,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1799,(R (R Z2562 u52 52) u58 58),Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3432,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u6 Z1073 6),Z4045,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1822 u52 52),Z2568⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3619,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1275,Z1952,(R Z2722 u61 61)⟩,⟨⟨(R u71 Z726 71),Z3783,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,Z2158,(R u120 Z2841 120)⟩,⟨⟨(R u91 Z933 91),Z3915,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u1 Z1653 1),Z2362,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3491,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1110,Z4083,Z1110,Z1110⟩,Z1847,Z2613⟩,⟨⟨Z454,Z3654,Z454,Z454⟩,(R Z1318 u122 122),(R u71 Z1994 71),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z821 65),Z3820,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,(R (R Z2273 u76 76) u107 107),(R u120 Z2893 120)⟩,⟨⟨(R Z977 u52 52),Z3937,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1695,(R u48 Z2390 48),Z3247⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3534,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u71 Z1148 71),Z4117,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1884,(R Z2644 u123 123)⟩,⟨⟨Z609,Z3708,Z609,Z609⟩,(R u32 Z1388 32),(R u120 Z2049 120),Z2784⟩,⟨⟨Z858,Z3861,Z858,Z858⟩,(R Z1528 u96 96),Z2307,(R u57 Z2928 57)⟩,⟨⟨Z1002,Z3981,Z1002,Z1002⟩,Z1730,(R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64),Z3321⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3570,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,⟨(R u57 Z1223 57),Z4153,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1920 6),Z2687⟩,⟨⟨(R u6 Z642 6),Z3746,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1434,Z2117,Z2819⟩,⟨⟨Z892,Z3883,Z892,Z892⟩,(R u91 Z1578 91),(R u48 Z2333 48),Z3098⟩,⟨⟨Z1039,Z4005,Z1039,Z1039⟩,Z1758,(R u121 Z2525 121),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,Z4051,Z1079,Z1079⟩,Z1826,Z2577⟩,⟨⟨(R u65 Z402 65),Z3625,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1292 u58 58),(R u7 Z1967 7),Z2729⟩,⟨⟨(R (R (R Z790 u76 76) u96 96) u112 112),Z3789,(R (R (R Z790 u76 76) u96 96) u112 112),(R (R (R Z790 u76 76) u96 96) u112 112)⟩,(R Z1478 u125 125),(R Z2166 u122 122),Z2846⟩,⟨⟨(R u91 Z942 91),Z3921,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1661,Z2374,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3505,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1120 7),Z4088,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1851,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z469 u76 76),Z3661,(R Z469 u76 76),(R Z469 u76 76)⟩,(R u91 Z1349 91),(R u71 Z2002 71),Z2760⟩,⟨⟨(R u65 Z830 65),Z3825,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1496 32),Z2281,(R u120 Z2899 120)⟩,⟨⟨Z981,Z3946,Z981,Z981⟩,Z1701,(R u43 Z2399 43),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3547,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1155 71),Z4122,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1892,Z2675⟩,⟨⟨Z616,Z3715,Z616,Z616⟩,(R u32 (R u12 Z1392 12) 32),(R u57 Z2070 57),Z2788⟩,⟨⟨Z868,Z3866,Z868,Z868⟩,(R Z1533 u96 96),Z2315,(R u121 Z2944 121)⟩,⟨⟨Z1006,Z3987,Z1006,Z1006⟩,Z1741,(R u57 Z2496 57),Z3327⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3596,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4159,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u6 Z1925 6),(R u120 Z2691 120)⟩,⟨⟨(R Z656 u16 16),Z3759,(R Z656 u16 16),(R Z656 u16 16)⟩,(R Z1450 u61 61),(R (R Z2138 u44 44) u58 58),Z2824⟩,⟨⟨Z897,Z3896,Z897,Z897⟩,(R u32 Z1589 32),Z2337,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z1048,Z4011,Z1048,Z1048⟩,Z1775,(R u121 Z2532 121),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3445,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1093 70),Z4057,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1830,Z2586⟩,⟨⟨(R Z417 u75 75),Z3633,(R Z417 u75 75),(R Z417 u75 75)⟩,Z1298,(R u7 Z1974 7),Z2738⟩,⟨⟨(R u1 Z798 1),Z3803,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1482 32),(R u43 Z2181 43),Z2858⟩,⟨⟨Z954,Z3927,Z954,Z954⟩,(R u65 Z1676 65),(R Z2379 u112 112),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3512,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u7 Z1127 7),Z4106,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1866,Z2624⟩,⟨⟨(R u12 (R u11 Z530 11) 12),Z3670,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,(R (R u91 Z1370 91) u123 123),Z2011,Z2771⟩,⟨⟨(R u65 Z837 65),Z3837,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1506,(R Z2297 u61 61),(R u120 Z2906 120)⟩,⟨⟨Z986,Z3958,Z986,Z986⟩,Z1710,(R (R Z2430 u107 107) u112 112),(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3557,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u32 Z1168 32),Z4137,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R Z1903 u69 69),(R u120 Z2679 120)⟩,⟨⟨Z625,Z3721,Z625,Z625⟩,(R u91 Z1403 91),(R u57 (R u43 Z2078 43) 57),(R u120 Z2793 120)⟩,⟨⟨Z875,Z3875,Z875,Z875⟩,(R u32 Z1543 32),(R Z2325 u125 125),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z1025 u5 5),Z3993,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1745,(R u57 Z2503 57),Z3335⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3610,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4166,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u70 Z1940 70),Z2700⟩,⟨⟨(R u70 Z670 70),Z3763,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1454 u61 61),Z2144,(R u120 Z2833 120)⟩,⟨⟨Z911,Z3901,Z911,Z911⟩,(R (R u32 (R Z1611 u16 16) 32) u64 64),(R u48 Z2342 48),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z1055 u69 69),Z4032,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1796 u107 107),Z2548,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3458,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u70 Z1100 70),Z4062,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1836,(R Z2592 u122 122)⟩,⟨⟨(R u12 Z437 12),Z3645,(R u12 Z437 12),(R u12 Z437 12)⟩,Z1309,Z1979,(R Z2747 u125 125)⟩,⟨⟨(R u1 Z806 1),Z3811,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1486,Z2263,(R u120 Z2889 120)⟩,⟨⟨Z972,Z3933,Z972,Z972⟩,(R u65 Z1684 65),(R u48 Z2384 48),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3519,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u71 Z1139 71),Z4111,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1876 u5 5),Z2633⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3690,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,(R (R u91 (R Z1374 u75 75) 91) u123 123),(R Z2034 u56 56),(R u120 Z2780 120)⟩,⟨⟨Z849,Z3854,Z849,Z849⟩,Z1516,(R Z2302 u61 61),(R u120 Z2910 120)⟩,⟨⟨Z995,Z3970,Z995,Z995⟩,Z1722,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3317⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3564,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u120 Z1196 120),Z4148,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u6 Z1912 6),Z2683⟩,⟨⟨(R Z631 u69 69),Z3735,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1427 u76 76) u96 96),(R u121 Z2100 121),Z2804⟩,⟨⟨Z882,Z3879,Z882,Z882⟩,(R u91 Z1572 91),Z2329,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z1032,Z4001,Z1032,Z1032⟩,(R u43 Z1751 43),(R u121 Z2516 121),Z3351⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3615,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1261 121),(R u70 Z1947 70),Z2706⟩,⟨⟨(R u70 Z679 70),Z3776,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1460,Z2150,(R u120 Z2837 120)⟩,⟨⟨(R u91 Z926 91),Z3907,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u1 Z1644 1),Z2348,Z3198⟩,⟨⟨(R u6 Z1063 6),Z4039,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1800,(R (R Z2563 u52 52) u58 58),Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3433,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u6 Z1074 6),Z4046,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1823 u44 44) u52 52),Z2570⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3620,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1277,Z1958,(R Z2724 u61 61)⟩,⟨⟨(R u71 Z727 71),Z3784,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1471,Z2161,Z2843⟩,⟨⟨(R u91 Z935 91),Z3916,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u1 Z1655 1),Z2363,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3495,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u7 Z1113 7),Z4084,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1848,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z457,Z3656,Z457,Z457⟩,(R Z1319 u122 122),(R u71 Z1997 71),Z2753⟩,⟨⟨(R u65 Z824 65),Z3821,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1492 32),(R (R (R Z2274 u76 76) u107 107) u112 112),(R u120 Z2894 120)⟩,⟨⟨Z978,Z3938,Z978,Z978⟩,Z1696,(R u43 Z2393 43),Z3257⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3542,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u71 Z1150 71),Z4118,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1886,(R Z2645 u123 123)⟩,⟨⟨Z610,Z3710,Z610,Z610⟩,(R u12 Z1389 12),(R Z2059 u112 112),Z2785⟩,⟨⟨Z860,Z3862,Z860,Z860⟩,(R Z1529 u96 96),Z2309,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z1003,Z3982,Z1003,Z1003⟩,Z1731,Z2488,Z3323⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3589,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u57 Z1225 57),Z4155,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1921 6),Z2688⟩,⟨⟨(R u6 Z650 6),Z3749,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1436,Z2122,Z2820⟩,⟨⟨Z894,Z3884,Z894,Z894⟩,(R u91 Z1579 91),Z2334,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z1041,Z4006,Z1041,Z1041⟩,(R u43 Z1760 43),(R u121 Z2528 121),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3439,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1086 70),Z4052,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1827,Z2579⟩,⟨⟨(R u65 Z403 65),Z3627,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1293 u58 58),(R u7 Z1968 7),Z2732⟩,⟨⟨(R (R (R Z791 u76 76) u96 96) u112 112),Z3791,(R (R (R Z791 u76 76) u96 96) u112 112),(R (R (R Z791 u76 76) u96 96) u112 112)⟩,(R Z1479 u125 125),(R Z2167 u122 122),Z2847⟩,⟨⟨Z947,Z3922,Z947,Z947⟩,(R u65 Z1670 65),(R Z2376 u112 112),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3508,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1122 7),Z4089,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1852,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z472,Z3663,Z472,Z472⟩,(R u91 Z1350 91),(R u71 Z2003 71),Z2761⟩,⟨⟨(R u65 Z832 65),Z3830,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1497 32),Z2285,(R u120 Z2900 120)⟩,⟨⟨Z982,Z3948,Z982,Z982⟩,Z1704,Z2422,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3550,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1156 71),Z4133,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1895,Z2676⟩,⟨⟨Z618,Z3716,Z618,Z618⟩,(R u32 Z1393 32),(R u57 Z2072 57),(R u120 Z2790 120)⟩,⟨⟨Z870,Z3868,Z870,Z870⟩,Z1534,Z2317,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z1013,Z3988,Z1013,Z1013⟩,Z1742,(R u57 Z2497 57),Z3328⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3598,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u121 Z1249 121),Z4160,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1926,(R u120 Z2692 120)⟩,⟨⟨(R u70 Z664 70),Z3760,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1451 u61 61),(R (R Z2140 u44 44) u58 58),(R Z2829 u56 56)⟩,⟨⟨Z898,Z3898,Z898,Z898⟩,(R u32 (R Z1608 u16 16) 32),Z2339,Z3158⟩,⟨⟨(R Z1051 u69 69),Z4012,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1778,Z2537,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3446,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1095 70),Z4058,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1832,(R Z2588 u122 122)⟩,⟨⟨Z421,Z3635,Z421,Z421⟩,Z1301,(R u7 Z1976 7),Z2739⟩,⟨⟨(R u1 Z800 1),Z3805,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1483 32),(R u43 (R u11 Z2185 11) 43),(R u120 Z2886 120)⟩,⟨⟨Z957,Z3928,Z957,Z957⟩,(R u65 Z1679 65),(R Z2381 u112 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3514,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u7 Z1129 7),Z4107,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1869,Z2626⟩,⟨⟨(R (R (R u12 Z553 12) u16 16) u44 44),Z3677,(R (R (R u12 Z553 12) u16 16) u44 44),(R (R (R u12 Z553 12) u16 16) u44 44)⟩,(R (R u91 (R Z1371 u75 75) 91) u123 123),(R u48 Z2013 48),(R Z2776 u56 56)⟩,⟨⟨Z840,Z3839,Z840,Z840⟩,Z1512,(R Z2299 u61 61),(R u120 Z2907 120)⟩,⟨⟨Z988,Z3962,Z988,Z988⟩,Z1715,(R (R Z2431 u107 107) u112 112),(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3559,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u32 Z1174 32),Z4138,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R Z1904 u69 69),(R u120 Z2680 120)⟩,⟨⟨(R Z627 u69 69),Z3722,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1405 91),(R u57 Z2081 57),(R u120 Z2794 120)⟩,⟨⟨Z876,Z3876,Z876,Z876⟩,Z1549,(R Z2326 u125 125),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z1027 u5 5),Z3994,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1746,(R u57 Z2505 57),Z3337⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3611,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4167,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u70 Z1941 70),Z2701⟩,⟨⟨(R u70 Z674 70),Z3764,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1456,Z2145,(R u120 Z2834 120)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3902,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R (R u32 (R Z1612 u16 16) 32) u64 64),(R u48 Z2343 48),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z1056 u69 69),Z4034,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1797 u107 107),Z2551,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3477,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u70 Z1102 70),Z4078,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1837,(R Z2593 u122 122)⟩,⟨⟨Z440,Z3651,Z440,Z440⟩,Z1312,(R u71 Z1988 71),(R Z2748 u125 125)⟩,⟨⟨(R u1 Z809 1),Z3816,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1487,(R (R Z2270 u107 107) u112 112),(R u120 Z2890 120)⟩,⟨⟨(R Z973 u52 52),Z3934,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u65 Z1685 65),(R u48 Z2385 48),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3521,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u71 Z1142 71),Z4112,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1880,Z2639⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3692,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,Z1375,Z2038,(R u120 Z2781 120)⟩,⟨⟨Z850,Z3858,Z850,Z850⟩,Z1517,Z2303,(R u120 Z2911 120)⟩,⟨⟨Z998,Z3974,Z998,Z998⟩,Z1724,(R (R u48 (R (R Z2458 u16 16) u44 44) 48) u64 64),Z3318⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3566,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u120 Z1202 120),Z4150,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u6 Z1914 6),(R u120 Z2684 120)⟩,⟨⟨Z633,Z3737,Z633,Z633⟩,Z1428,(R u121 Z2107 121),Z2806⟩,⟨⟨Z884,Z3880,Z884,Z884⟩,(R u91 Z1573 91),(R u48 Z2330 48),Z3095⟩,⟨⟨Z1034,Z4002,Z1034,Z1034⟩,Z1752,(R u121 Z2519 121),Z3352⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3616,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1269,(R u70 Z1949 70),Z2707⟩,⟨⟨Z682,Z3778,Z682,Z682⟩,Z1462,Z2152,(R u120 Z2838 120)⟩,⟨⟨Z928,Z3908,Z928,Z928⟩,(R u1 Z1647 1),Z2354,Z3199⟩,⟨⟨(R u6 Z1067 6),Z4041,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1806,(R (R Z2565 u52 52) u58 58),Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3434,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u6 Z1076 6),Z4047,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1824 u44 44) u52 52),Z2571⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3621,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1286,(R u7 Z1962 7),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z732 71),Z3786,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1476 u125 125),(R Z2164 u122 122),Z2844⟩,⟨⟨Z937,Z3917,Z937,Z937⟩,(R u1 Z1656 1),Z2365,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3500,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u7 Z1116 7),Z4085,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1849,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z466,Z3658,Z466,Z466⟩,(R Z1320 u122 122),(R u71 Z1999 71),Z2758⟩,⟨⟨(R u65 Z826 65),Z3823,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1493 32),Z2276,(R u120 Z2896 120)⟩,⟨⟨Z979,Z3941,Z979,Z979⟩,Z1698,(R u43 Z2394 43),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3545,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1152 71),Z4120,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1889,(R Z2646 u123 123)⟩,⟨⟨Z612,Z3712,Z612,Z612⟩,Z1390,Z2064,Z2786⟩,⟨⟨Z863,Z3863,Z863,Z863⟩,(R Z1530 u96 96),Z2311,(R u121 Z2942 121)⟩,⟨⟨Z1004,Z3983,Z1004,Z1004⟩,Z1733,(R u57 Z2490 57),Z3324⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3591,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u57 Z1234 57),Z4156,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1923 6),Z2689⟩,⟨⟨(R u6 Z651 6),Z3756,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1439,Z2126,Z2821⟩,⟨⟨Z895,Z3885,Z895,Z895⟩,(R Z1584 u96 96),Z2335,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z1043,Z4009,Z1043,Z1043⟩,(R u43 Z1763 43),(R u121 Z2529 121),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3441,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1089 70),Z4054,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1828,Z2580⟩,⟨⟨(R u65 Z411 65),Z3629,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1294 u58 58),(R u7 Z1971 7),Z2733⟩,⟨⟨Z792,Z3792,Z792,Z792⟩,(R Z1480 u125 125),(R Z2168 u122 122),Z2849⟩,⟨⟨Z951,Z3925,Z951,Z951⟩,(R u65 Z1673 65),(R Z2377 u112 112),Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3509,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1124 7),Z4102,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1860,(R Z2620 u59 59)⟩,⟨⟨(R Z473 u76 76),Z3665,(R Z473 u76 76),(R Z473 u76 76)⟩,(R u91 Z1353 91),(R u71 Z2004 71),Z2762⟩,⟨⟨(R u65 Z834 65),Z3833,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1499,Z2289,(R u120 Z2902 120)⟩,⟨⟨Z983,Z3952,Z983,Z983⟩,Z1705,Z2424,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3553,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1158,Z4134,Z1158,Z1158⟩,(R Z1900 u69 69),Z2677⟩,⟨⟨Z619,Z3718,Z619,Z619⟩,(R u32 (R u12 Z1394 12) 32),(R u43 Z2075 43),(R u120 Z2791 120)⟩,⟨⟨Z872,Z3873,Z872,Z872⟩,(R u32 Z1536 32),Z2320,Z3052⟩,⟨⟨Z1019,Z3991,Z1019,Z1019⟩,Z1743,(R u57 Z2499 57),Z3331⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3602,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u121 Z1251 121),Z4161,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1935 70),Z2693⟩,⟨⟨(R u70 Z667 70),Z3761,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1452 u61 61),(R (R Z2141 u44 44) u58 58),(R Z2830 u56 56)⟩,⟨⟨Z902,Z3899,Z902,Z902⟩,(R (R u32 Z1609 32) u64 64),(R u48 Z2340 48),Z3178⟩,⟨⟨(R Z1053 u69 69),Z4013,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1784,Z2541,Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3452,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u70 Z1097 70),Z4060,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1833,(R Z2589 u122 122)⟩,⟨⟨(R u12 Z433 12),Z3641,(R u12 Z433 12),(R u12 Z433 12)⟩,Z1306,(R u7 Z1977 7),Z2742⟩,⟨⟨(R u1 Z802 1),Z3806,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1484 32),(R u43 (R u11 Z2188 11) 43),(R u120 Z2887 120)⟩,⟨⟨Z962,Z3929,Z962,Z962⟩,(R u65 Z1681 65),Z2382,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3515,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1130 7),Z4108,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1874 u5 5),Z2627⟩,⟨⟨Z580,Z3682,Z580,Z580⟩,(R (R u91 (R Z1372 u75 75) 91) u123 123),(R u48 Z2016 48),(R Z2777 u56 56)⟩,⟨⟨Z845,Z3840,Z845,Z845⟩,Z1513,(R Z2300 u61 61),(R u120 Z2908 120)⟩,⟨⟨Z992,Z3966,Z992,Z992⟩,Z1716,(R (R Z2433 u107 107) u112 112),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3560,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1186 u56 56),Z4139,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1905,Z2681⟩,⟨⟨(R Z628 u69 69),Z3724,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1410 91),(R u121 Z2096 121),Z2796⟩,⟨⟨Z878,Z3877,Z878,Z878⟩,(R (R Z1560 u15 15) u27 27),(R Z2327 u125 125),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z1028 u5 5),Z3997,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u43 Z1748 43),(R u57 Z2506 57),Z3339⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3613,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 (R u91 Z1258 91) 121),(R u70 Z1944 70),Z2703⟩,⟨⟨(R u70 Z676 70),Z3773,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1457,Z2147,(R u120 Z2835 120)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3905,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R (R u32 (R Z1613 u16 16) 32) u64 64),(R u48 Z2345 48),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z1057,Z4036,Z1057,Z1057⟩,(R Z1798 u107 107),Z2560,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3486,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u70 Z1103 70),Z4079,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1839,Z2594⟩,⟨⟨(R Z446 u9 9),Z3652,(R Z446 u9 9),(R Z446 u9 9)⟩,Z1316,(R u71 Z1991 71),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z811 1),Z3817,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1488,(R (R (R Z2271 u76 76) u107 107) u112 112),(R u120 Z2891 120)⟩,⟨⟨(R Z975 u52 52),Z3935,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1687,(R u48 (R u43 Z2387 43) 48),Z3245⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3524,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u71 Z1144 71),Z4114,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1881,(R Z2641 u123 123)⟩,⟨⟨(R (R (R Z606 u5 5) u9 9) u15 15),Z3696,(R (R (R Z606 u5 5) u9 9) u15 15),(R (R (R Z606 u5 5) u9 9) u15 15)⟩,(R u32 Z1386 32),(R u120 Z2040 120),(R u120 Z2782 120)⟩,⟨⟨Z854,Z3859,Z854,Z854⟩,Z1525,Z2304,(R u57 Z2926 57)⟩,⟨⟨Z1000,Z3976,Z1000,Z1000⟩,Z1725,(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3319⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3568,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1210 u96 96),Z4151,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u6 Z1915 6),(R u120 Z2685 120)⟩,⟨⟨(R u6 Z638 6),Z3739,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1429,(R u121 Z2109 121),Z2817⟩,⟨⟨Z886,Z3881,Z886,Z886⟩,Z1575,(R u48 Z2331 48),Z3096⟩,⟨⟨Z1035,Z4003,Z1035,Z1035⟩,(R u43 Z1754 43),(R u121 Z2522 121),Z3353⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3617,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1271,(R u70 Z1950 70),Z2710⟩,⟨⟨(R u71 Z720 71),Z3780,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1465,Z2154,(R u120 Z2839 120)⟩,⟨⟨(R u91 Z929 91),Z3911,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u1 Z1649 1),Z2360,Z3200⟩,⟨⟨(R u6 Z1069 6),Z4042,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1820 u44 44) u52 52),(R Z2566 u58 58),Z3415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458313 ok2458313)
