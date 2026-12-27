import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132506789224625) (lf 286739) (lf 286739)) (node (lf 128104984289447) (lf 139648178307096) (lf 128104984289447) (lf 128104984289447)) (lf 106115691421873) (lf 121510733455517)) (node (node (lf 29139004465171) (lf 1153061708850118846) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416605737) (lf 125357748158536) (lf 35737416605737) (lf 35737416605737)) (lf 44535120453701) (lf 1925347)) (node (node (lf 1269787) (lf 3244331) (lf 1269787) (lf 1269787)) (lf 35737953558569) (lf 5302214727) (lf 128108608659657)) (node (node (lf 10805813401) (lf 17046683653) (lf 10805813401) (lf 10805813401)) (lf 106115557187741) (lf 122610110881943) (lf 9298226494919463764140))) (node (node (node (lf 92369178460297) (lf 17114783927) (lf 92369178460297) (lf 92369178460297)) (node (lf 10994736874783114616866) (lf 102266661453876) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602263833815416992) (lf 69825364418591)) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 126458199326806) (lf 12282405043) (lf 12282405043)) (lf 128107668906181) (lf 1044961022799544484)) (node (node (lf 4093911069) (lf 3162439) (lf 4093911069) (lf 4093911069)) (lf 106115288719541) (lf 62127843434569) (lf 495455339819909162)) (node (node (lf 55528894341157) (lf 16912449543) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808193998979228) (lf 5973385289) (lf 69826438291503))) (node (node (node (lf 1679517) (lf 2072701) (lf 1679517) (lf 1679517)) (node (lf 7315365933) (lf 117659958689846) (lf 7315365933) (lf 7315365933)) (lf 11953868503918762827780) (lf 140202699612367)) (node (node (lf 100066162573463) (lf 3326221) (lf 100066162573463) (lf 100066162573463)) (node (lf 103915996881045) (lf 128658296356966) (lf 103915996881045) (lf 103915996881045)) (lf 15772262603) (lf 135805324288199)) (node (node (lf 1302559) (lf 3211615) (lf 1302559) (lf 1302559)) (lf 105016045559979) (lf 1745107) (lf 59930565189709)) (node (node (lf 56627600613411) (lf 14227767313) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405495) (lf 6376104027) (lf 140203773485231))) (node (node (node (lf 113261375897744) (lf 2089087) (lf 113261375897744) (lf 113261375897744)) (node (lf 7449468967) (lf 131953878499386) (lf 7449468967) (lf 7449468967)) (lf 56630687899719) (lf 14832771233)) (node (node (lf 119307280507029) (lf 3244315) (lf 119307280507029) (lf 119307280507029)) (lf 101717107859607) (lf 3984911095072614334532) (lf 7584161895)) (node (node (lf 12819095703) (lf 1187845) (lf 12819095703) (lf 12819095703)) (lf 35738222026781) (lf 121510330671253) (lf 139104127639781)) (node (node (lf 126456052383911) (lf 17046683665) (lf 126456052383911) (lf 126456052383911)) (lf 7084410014100092207262) (lf 1810525) (lf 508966138500743216)))) (node (node (node (node (lf 303109) (lf 9445818464107209818288) (lf 303109) (lf 303109)) (node (lf 128104984289445) (lf 105564391079976) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744825) (lf 16980353237)) (node (node (lf 46731190542357) (lf 141304359002353) (lf 46731190542357) (lf 46731190542357)) (node (lf 91880723694654925561987088) (lf 138551887888456) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 44535120437257) (lf 59380608049220)) (node (node (lf 10404224882845128286226) (lf 3326257) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825655849) (lf 14027448523) (lf 128108608430249)) (node (node (lf 2617548835) (lf 12080021511) (lf 2617548835) (lf 2617548835)) (lf 139100906021045) (lf 8191327264458147414166) (lf 69826572574827))) (node (node (node (lf 368657) (lf 1144050110474928310) (lf 368657) (lf 368657)) (node (lf 129205167055019) (lf 117659824472116) (lf 129205167055019) (lf 129205167055019)) (lf 1859781) (lf 14967070935)) (node (node (lf 47830836387863) (lf 3260675) (lf 47830836387863) (lf 47830836387863)) (node (lf 33538661720085) (lf 139652339056726) (lf 33538661720085) (lf 33538661720085)) (lf 7969930299079227113608) (lf 57731273252903)) (node (node (lf 6241624093) (lf 3342663) (lf 6241624093) (lf 6241624093)) (lf 106115288719513) (lf 114912858317001) (lf 131407411765419)) (node (node (lf 99517413531813) (lf 11274616849) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244511) (lf 14564384981) (lf 140203907735787))) (node (node (node (lf 385041) (lf 68726792364093) (lf 385041) (lf 385041)) (node (lf 15906218155) (lf 128655075131446) (lf 15906218155) (lf 15906218155)) (lf 15369576645) (lf 9371950412022486253726)) (node (node (lf 1253401) (lf 3260687) (lf 1253401) (lf 1253401)) (node (lf 846776247694688404) (lf 131957099724906) (lf 846776247694688404) (lf 846776247694688404)) (lf 129207314800843) (lf 131407143297191)) (node (node (lf 6375612447) (lf 3195245) (lf 6375612447) (lf 6375612447)) (lf 103916399583387) (lf 1744981) (lf 62129722662957)) (node (node (lf 56628003266595) (lf 14630469649) (lf 56628003266595) (lf 56628003266595)) (lf 106115691372719) (lf 122610379350227) (lf 9372026984762365821102))) (node (node (node (lf 401425) (lf 69826438225983) (lf 401425) (lf 401425)) (node (lf 12819243183) (lf 116561118134336) (lf 12819243183) (lf 12819243183)) (lf 13893181639) (lf 17248690337)) (node (node (lf 88520954912905) (lf 3277089) (lf 88520954912905) (lf 88520954912905)) (lf 135801968320663) (lf 15906480331) (lf 7047274537)) (node (node (lf 1318945) (lf 12214255621) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 972894631594852500) (lf 139104127639725)) (node (node (lf 22542605918217) (lf 100065759117336) (lf 22542605918217) (lf 22542605918217)) (lf 9371810785588483047582) (lf 68725718605901) (lf 132507192107185)))) (node (node (node (node (lf 319495) (lf 2023635) (lf 319495) (lf 319495)) (node (lf 128104984289417) (lf 119858042454056) (lf 128104984289417) (lf 128104984289417)) (lf 141300197728441) (lf 139103053717709)) (node (node (lf 83418980732527781374738436) (lf 141304358904001) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751766697) (lf 125358553464916) (lf 106114751766697) (lf 106114751766697)) (lf 3837319128084159971336) (lf 486445941139210276)) (node (node (lf 120407194837147) (lf 3211583) (lf 120407194837147) (lf 120407194837147)) (lf 4362543157) (lf 13893198023) (lf 132506789159081)) (node (node (lf 29139809902627) (lf 13422362631) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138589) (lf 9076798001593970114710) (lf 62129856897103))) (node (node (node (lf 368669) (lf 1024059) (lf 368669) (lf 368669)) (node (lf 1417261) (lf 128654940913716) (lf 1417261) (lf 1417261)) (lf 1728715) (lf 14967038159)) (node (node (lf 47832446984211) (lf 3178761) (lf 47832446984211) (lf 47832446984211)) (node (lf 270246767524872212) (lf 131956025983066) (lf 270246767524872212) (lf 270246767524872212)) (lf 8560262142083443753096) (lf 495453140528185382)) (node (node (lf 14832345243) (lf 3244369) (lf 14832345243) (lf 14832345243)) (lf 101716973658265) (lf 16174948559) (lf 1062978719843958954)) (node (node (lf 98967590600869) (lf 12214255633) (lf 98967590600869) (lf 98967590600869)) (lf 69823350956087) (lf 14564384921) (lf 132507192058063))) (node (node (node (lf 647215) (lf 141304224522429) (lf 647215) (lf 647215)) (node (lf 12684992677) (lf 105565599039546) (lf 12684992677) (lf 12684992677)) (lf 117111747322053) (lf 17248805081)) (node (node (lf 18143619751945) (lf 3227925) (lf 18143619751945) (lf 18143619751945)) (node (lf 34088619008038) (lf 139654083887216) (lf 34088619008038) (lf 34088619008038)) (lf 5436448843) (lf 9076843046387410583718)) (node (node (lf 6375858207) (lf 3211631) (lf 6375858207) (lf 6375858207)) (lf 855787295844221098) (lf 50583441154116) (lf 68726792429613)) (node (node (lf 88859811084653856798556166) (lf 15435874321) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200686117023) (lf 121510733373595) (lf 62129856946257))) (node (node (node (lf 1450129) (lf 141304358953151) (lf 1450129) (lf 1450129)) (node (lf 16040452267) (lf 126456722931776) (lf 16040452267) (lf 16040452267)) (lf 127007486189767) (lf 1153043565163184288)) (node (node (lf 119309428007061) (lf 3227941) (lf 119309428007061) (lf 119309428007061)) (lf 9076626847213796245654) (lf 14832738501) (lf 62129454227497)) (node (node (lf 10625612834976808796176) (lf 14227767301) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 68723839311917) (lf 52232775720983) (lf 139104396091597)) (node (node (lf 3837174991453258285064) (lf 116558433779736) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 35738356260897) (lf 12839492372788973043740) (lf 132507191877809)))) (node (node (node (node (lf 79790579942186610048679940) (lf 1728691) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118005452542083208) (lf 131952670539816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595545776) (lf 52232909938767)) (node (node (lf 117110136348821) (lf 17249050817) (lf 117110136348821) (lf 117110136348821)) (node (lf 7084346957107568115856) (lf 138552693194836) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107132035271) (lf 128108474179749)) (node (node (lf 119857371906203) (lf 3195205) (lf 119857371906203) (lf 119857371906203)) (lf 35737953443865) (lf 16040714439) (lf 1080992019110232232)) (node (node (lf 55528894275619) (lf 15301640199) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971885) (lf 48934106603545) (lf 69826438324327))) (node (node (node (lf 1286289) (lf 876635) (lf 1286289) (lf 1286289)) (node (lf 4094042157) (lf 102266795671606) (lf 4094042157) (lf 4094042157)) (lf 46734412161093) (lf 17114587295)) (node (node (lf 100615985504407) (lf 3195149) (lf 100615985504407) (lf 100615985504407)) (node (lf 99517816152213) (lf 128658162139236) (lf 99517816152213) (lf 99517816152213)) (lf 13893214411) (lf 128108608643271)) (node (node (lf 12684861589) (lf 3244381) (lf 12684861589) (lf 12684861589)) (lf 864792845495894168) (lf 16174948553) (lf 68727060930667)) (node (node (lf 1026919682631073957) (lf 12885426193) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 69823216672815) (lf 119311307448473) (lf 140203773485287))) (node (node (node (lf 1695889) (lf 140754468700348) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (lf 1026937276964864197) (lf 17248805025)) (node (node (lf 3246879176145877762056) (lf 3227927) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 34088551759894) (lf 7315529805) (lf 62129454243941)) (node (node (lf 14966595743) (lf 3162491) (lf 14966595743) (lf 14966595743)) (lf 855786745484361882) (lf 414379549934518292) (lf 132507057873125)) (node (node (lf 127005875314855) (lf 16107044881) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866543) (lf 999920078253867162) (lf 508967238281003056))) (node (node (node (lf 14295127719955) (lf 140204310388959) (lf 14295127719955) (lf 14295127719955)) (node (lf 8781505959783715651750) (lf 139650862661696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15503909063) (lf 15772459235)) (node (node (lf 7969822190145161576596) (lf 3227943) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953558581) (lf 1695823) (lf 7584161833)) (node (node (lf 106113677910169) (lf 15435874309) (lf 106113677910169) (lf 106113677910169)) (lf 95509714830349899919622172) (lf 48384350666774) (lf 9298240007368016167116)) (node (node (lf 101716168335525) (lf 126454038577176) (lf 101716168335525) (lf 101716168335525)) (lf 292768064666468384) (lf 16980353243) (lf 141303419347121))))) (node (node (node (node (node (lf 1161947396767268868) (lf 9445818464107210014928) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 128105521160359) (lf 98967321215016) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421857) (lf 139103053766861)) (node (node (lf 46731190509587) (lf 1153061708849987774) (lf 46731190509587) (lf 46731190509587)) (node (lf 62125695672361) (lf 126457259802696) (lf 62125695672361) (lf 62125695672361)) (lf 57729259987013) (lf 1876069)) (node (node (lf 50029725442067) (lf 3309867) (lf 50029725442067) (lf 50029725442067)) (lf 35737953558553) (lf 6375989319) (lf 128108608659625)) (node (node (lf 12953329821) (lf 1187847) (lf 12953329821) (lf 12953329821)) (lf 139101174472891) (lf 135804653068487) (lf 9298240007367613317292))) (node (node (node (lf 109961364504713) (lf 16577781975) (lf 109961364504713) (lf 109961364504713)) (node (lf 102816082665643) (lf 105565196386356) (lf 102816082665643) (lf 102816082665643)) (lf 1630405) (lf 12913148743045081579550)) (node (node (lf 30238247673875) (lf 3195139) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550840499) (lf 128657222615126) (lf 12550840499) (lf 12550840499)) (lf 128106595131529) (lf 1062975421309026468)) (node (node (lf 6241394717) (lf 3211591) (lf 6241394717) (lf 6241394717)) (lf 101717107974313) (lf 62127843418185) (lf 131407546245323)) (node (node (lf 88253503491431971867082756) (lf 17046683655) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1564735) (lf 48933972287513) (lf 110621361578709332567638062))) (node (node (node (lf 1679533) (lf 8389501021) (lf 1679533) (lf 1679533)) (node (lf 11879686315) (lf 119858981978166) (lf 11879686315) (lf 11879686315)) (lf 11953940561512800755716) (lf 140202699612319)) (node (node (lf 117658348617879) (lf 3162383) (lf 117658348617879) (lf 117658348617879)) (node (lf 846777897163571364) (lf 131956831289446) (lf 846777897163571364) (lf 846777897163571364)) (lf 129207314784459) (lf 128108608413863)) (node (node (lf 2214846491) (lf 3318163) (lf 2214846491) (lf 2214846491)) (lf 105016045559963) (lf 14698602707) (lf 59930565189677)) (node (node (lf 30239724216359) (lf 14228267092) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405487) (lf 6241869851) (lf 140203773452495))) (node (node (node (lf 1187857) (lf 8523735135) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 138550948364346) (lf 7449600047) (lf 7449600047)) (lf 56630687948871) (lf 17248788641)) (node (node (lf 101715631349911) (lf 3277083) (lf 101715631349911) (lf 101715631349911)) (lf 105015642841255) (lf 14027432139) (lf 62129454243913)) (node (node (lf 14966579351) (lf 10200743941) (lf 14966579351) (lf 14966579351)) (lf 68723839311931) (lf 990910679573217476) (lf 130307900350669)) (node (node (lf 126456052433063) (lf 17046839422) (lf 126456052433063) (lf 126456052433063)) (lf 9371810785588751548590) (lf 51133398294605) (lf 132507192107241)))) (node (node (node (node (lf 565253) (lf 9445818464106941382832) (lf 565253) (lf 565253)) (node (lf 101716168319113) (lf 109962437656616) (lf 101716168319113) (lf 101716168319113)) (lf 106115691323553) (lf 14832803997)) (node (node (lf 46732801155093) (lf 17249067261) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783081) (lf 139651399532616) (lf 106114751783081) (lf 106114751783081)) (lf 3837319128084159971396) (lf 59380608049188)) (node (node (lf 10404368998033204142098) (lf 3277117) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825655833) (lf 14027448519) (lf 132506789388489)) (node (node (lf 2885984291) (lf 12214255623) (lf 2885984291) (lf 2885984291)) (lf 139100906021037) (lf 9076798002144061571222) (lf 62129856929871))) (node (node (node (lf 630801) (lf 1040509) (lf 630801) (lf 630801)) (node (lf 102266259734699) (lf 119858847760436) (lf 102266259734699) (lf 102266259734699)) (lf 1663175) (lf 14967070927)) (node (node (lf 47832447000599) (lf 3318163) (lf 47832447000599) (lf 47832447000599)) (node (lf 32989107363876) (lf 125358956118106) (lf 32989107363876) (lf 32989107363876)) (lf 8560226109437932765320) (lf 61029808136231)) (node (node (lf 10805813403) (lf 3244363) (lf 10805813403) (lf 10805813403)) (lf 101717107875993) (lf 14027448525) (lf 1071986469458690250)) (node (node (lf 125905692598437) (lf 11275477032) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956091) (lf 119311441764553) (lf 132507192090831))) (node (node (node (lf 647185) (lf 68726725247036) (lf 647185) (lf 647185)) (node (lf 11879686309) (lf 131953610063926) (lf 11879686309) (lf 11879686309)) (lf 14295867589) (lf 14967087321)) (node (node (lf 18143619768341) (lf 3293455) (lf 18143619768341) (lf 18143619768341)) (node (lf 846777897163456660) (lf 138554169589866) (lf 846777897163456660) (lf 846777897163456660)) (lf 15772377291) (lf 9076870068535266394310)) (node (node (lf 6375596059) (lf 3309933) (lf 6375596059) (lf 6375596059)) (lf 105015911276699) (lf 51133264076869) (lf 68727060930637)) (node (node (lf 56628540137507) (lf 14630920282) (lf 56628540137507) (lf 56628540137507)) (lf 106115691372703) (lf 122610379350219) (lf 9372026984762097385646))) (node (node (node (lf 663569) (lf 69826371108926) (lf 663569) (lf 663569)) (node (lf 16040468655) (lf 117660629778496) (lf 16040468655) (lf 16040468655)) (lf 14430052551) (lf 1153043565163249872)) (node (node (lf 101715631349909) (lf 3293473) (lf 101715631349909) (lf 101715631349909)) (lf 7010591510958326464662) (lf 14027432133) (lf 57731273269289)) (node (node (lf 35736342749209) (lf 12482723845) (lf 35736342749209) (lf 35736342749209)) (lf 35738221977645) (lf 990909030104334484) (lf 139104396091621)) (node (node (lf 26940786647049) (lf 102264782405656) (lf 26940786647049) (lf 26940786647049)) (lf 9371806279240076607646) (lf 68725718556749) (lf 141303419363561)))) (node (node (node (node (lf 581639) (lf 2023603) (lf 581639) (lf 581639)) (node (lf 6789194545579406164104) (lf 125355600674856) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728433) (lf 139103053717661)) (node (node (lf 99516339658901) (lf 17249067201) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030833321) (lf 126458065109076) (lf 132503030833321) (lf 132503030833321)) (lf 3837319128084159954952) (lf 128108474425541)) (node (node (lf 120409073885339) (lf 3277119) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 14966972619) (lf 1080992019110461640)) (node (node (lf 55528088969251) (lf 14227767303) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472885) (lf 1777753) (lf 62129856897071))) (node (node (node (lf 630813) (lf 1040491) (lf 630813) (lf 630813)) (node (lf 3288703019) (lf 131953475846196) (lf 3288703019) (lf 3288703019)) (lf 1859787) (lf 17114587351)) (node (node (lf 47832447049751) (lf 3211529) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447603) (lf 138553095848026) (lf 103916265447603) (lf 103916265447603)) (lf 1663051) (lf 57181517430822)) (node (node (lf 10805813397) (lf 3260753) (lf 10805813397) (lf 10805813397)) (lf 106115288604825) (lf 14027432137) (lf 1071985919098699946)) (node (node (lf 125355869667493) (lf 12215001142) (lf 125355869667493) (lf 125355869667493)) (lf 69823350956079) (lf 119311441666201) (lf 132507192058031))) (node (node (node (lf 9961593105864873607174) (lf 139104127525053) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906218149) (lf 109963645616186) (lf 15906218149) (lf 15906218149)) (lf 125907840344261) (lf 14967054497)) (node (node (lf 3246879176145877778452) (lf 3277077) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 34088619008022) (lf 139654889193596) (lf 34088619008022) (lf 34088619008022)) (lf 5167996997) (lf 9076870068535266164902)) (node (node (lf 10805829787) (lf 3285391) (lf 10805829787) (lf 10805829787)) (lf 855787295844221082) (lf 50583441154068) (lf 110016382146554406048989228)) (node (node (lf 88859811120685952352403462) (lf 15436226662) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 105015911309487) (lf 122610245001371) (lf 62129856946225))) (node (node (node (lf 1712273) (lf 141304358887647) (lf 1712273) (lf 1712273)) (node (lf 12819226791) (lf 128655746220096) (lf 12819226791) (lf 12819226791)) (lf 127008023060679) (lf 1153043564894748832)) (node (node (lf 119309428072601) (lf 3309861) (lf 119309428072601) (lf 119309428072601)) (lf 9076653869361651826838) (lf 15906480325) (lf 7047258185)) (node (node (lf 88521357631641) (lf 14362001413) (lf 88521357631641) (lf 88521357631641)) (lf 68723839311901) (lf 52232641372183) (lf 139104396091565)) (node (node (lf 3837174995301750325256) (lf 117657945423896) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 35738356162593) (lf 12839492372788972978204) (lf 141303419347177)))) (node (node (node (node (lf 79791760533807327459983364) (lf 135255098540210) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034123400) (lf 138549740404776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933595545760) (lf 69825364451415)) (node (node (lf 98966516727957) (lf 17248952513) (lf 98966516727957) (lf 98966516727957)) (node (lf 8855234388183685070992) (lf 139652204838996) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107668906183) (lf 130307497435301)) (node (node (lf 119859250970779) (lf 3227973) (lf 119859250970779) (lf 119859250970779)) (lf 4362543145) (lf 16040845519) (lf 1080992018976014504)) (node (node (lf 29140078370853) (lf 15435874311) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971869) (lf 5973401673) (lf 61030076833871))) (node (node (node (lf 1417361) (lf 876603) (lf 1417361) (lf 1417361)) (node (lf 7315267629) (lf 105565330604086) (lf 7315267629) (lf 7315267629)) (lf 55530505183301) (lf 122610245099727)) (node (node (lf 118208171548823) (lf 3244301) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916265447589) (lf 131956697071716) (lf 103916265447589) (lf 103916265447589)) (lf 120410416455883) (lf 135805726957799)) (node (node (lf 14832345237) (lf 3277149) (lf 14832345237) (lf 14832345237)) (lf 864792845361676440) (lf 8855378520966094717072) (lf 62129722712141)) (node (node (lf 1368103) (lf 12886089792) (lf 1368103) (lf 1368103)) (lf 69823216672799) (lf 14564270233) (lf 131407411994831))) (node (node (node (lf 1433759) (lf 1153060608667254972) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 125356808634426) (lf 3288719399) (lf 3288719399)) (lf 1630279) (lf 14832836817)) (node (node (lf 88520954929301) (lf 3277079) (lf 88520954929301) (lf 88520954929301)) (lf 105015777091751) (lf 6241755205) (lf 7047274597)) (node (node (lf 10671579287) (lf 3187075) (lf 10671579287) (lf 10671579287)) (lf 1548349) (lf 121510330785941) (lf 139104396091627)) (node (node (lf 127005875364007) (lf 16107315312) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866527) (lf 999920078253801626) (lf 4169459615997977296944))) (node (node (node (lf 1220629) (lf 140204310388927) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 116561655005256) (lf 1450033) (lf 1450033)) (lf 127008023109831) (lf 1876195)) (node (node (lf 7969822186296669536392) (lf 3309863) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772813353) (lf 5436465223) (lf 62129453998121)) (node (node (lf 10805829785) (lf 15704342533) (lf 10805829785) (lf 10805829785)) (lf 95509714816837451367415836) (lf 423386749323493398) (lf 9298240007368016167084)) (node (node (lf 128104447402149) (lf 128653061865496) (lf 128104447402149) (lf 128104447402149)) (lf 292768064398032928) (lf 14832853149) (lf 132507057660081))))) (node (node (node (node (node (lf 73733) (lf 9445818464107210014896) (lf 73733) (lf 73733)) (node (lf 101716705222821) (lf 100066832859176) (lf 101716705222821) (lf 101716705222821)) (lf 141300197744829) (lf 139103053766813)) (node (node (lf 46732801122323) (lf 1153061708313116862) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446957) (lf 128656283091016) (lf 62126769446957) (lf 62126769446957)) (lf 40136939708425) (lf 57731139018789)) (node (node (lf 50031738724379) (lf 3211569) (lf 50031738724379) (lf 50031738724379)) (lf 4362543159) (lf 7449731143) (lf 132506789404873)) (node (node (lf 12953329817) (lf 10200743943) (lf 12953329817) (lf 12953329817)) (lf 103916399665325) (lf 122609976533143) (lf 1957999))) (node (node (node (lf 109962438246537) (lf 16577781943) (lf 109962438246537) (lf 109962438246537)) (node (lf 129204361732267) (lf 109963242962996) (lf 129204361732267) (lf 129204361732267)) (lf 1663173) (lf 12913288357382577569822)) (node (node (lf 47830433718291) (lf 3219847) (lf 47830433718291) (lf 47830433718291)) (node (lf 12550856883) (lf 131955757547606) (lf 12550856883) (lf 12550856883)) (lf 128107668971721) (lf 1062977070777794724)) (node (node (lf 4093878293) (lf 3227975) (lf 4093878293) (lf 4093878293)) (lf 101717107974297) (lf 12396576851988690042896) (lf 131407546245291)) (node (node (lf 88255274378863047984037892) (lf 10200743953) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244535) (lf 5973385241) (lf 110621361574202983892762670))) (node (node (node (lf 112161730035856) (lf 8389500989) (lf 112161730035856) (lf 112161730035856)) (node (lf 11611234469) (lf 125356540198966) (lf 11611234469) (lf 11611234469)) (lf 13758963909) (lf 140202699579599)) (node (node (lf 117659959230615) (lf 3211535) (lf 117659959230615) (lf 117659959230615)) (node (lf 846777897163571348) (lf 138553901154406) (lf 846777897163571348) (lf 846777897163571348)) (lf 14698537163) (lf 131407143526599)) (node (node (lf 2214846487) (lf 3342687) (lf 2214846487) (lf 2214846487)) (lf 103916399648939) (lf 1761491) (lf 68727060930661)) (node (node (lf 56628003282983) (lf 14362001425) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405471) (lf 6376087579) (lf 140203773452463))) (node (node (node (lf 139273) (lf 8523735103) (lf 139273) (lf 139273)) (node (lf 11879702699) (lf 139650460008506) (lf 11879702699) (lf 11879702699)) (lf 12027664488512367419398) (lf 17248755921)) (node (node (lf 119307817394327) (lf 3178785) (lf 119307817394327) (lf 119307817394327)) (lf 105015642841239) (lf 13758980293) (lf 62129454243881)) (node (node (lf 14966841503) (lf 11274616837) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 8117540287063797563540) (lf 130307900350637)) (node (node (lf 1384489) (lf 92369177608216) (lf 1384489) (lf 1384489)) (lf 9371810785588751548574) (lf 68725718605909) (lf 141303419363565)))) (node (node (node (node (lf 73735) (lf 9445818463007429755056) (lf 73735) (lf 73735)) (node (lf 128105521160357) (lf 116559507521576) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744817) (lf 16980353229)) (node (node (lf 46732801187861) (lf 141304359002305) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849705) (lf 117661971955796) (lf 132503030849705) (lf 132503030849705)) (lf 3246987285079943315464) (lf 57181383196708)) (node (node (lf 10404369013426501156891) (lf 3309885) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35737953542185) (lf 14966989007) (lf 132506789388457)) (node (node (lf 23092294615075) (lf 12482723847) (lf 23092294615075) (lf 23092294615075)) (lf 139100906021021) (lf 9076770979996205891734) (lf 62129856929839))) (node (node (node (lf 237573) (lf 1024107) (lf 237573) (lf 237573)) (node (lf 128654538801323) (lf 125356405981236) (lf 128654538801323) (lf 128654538801323)) (lf 1728711) (lf 17114587355)) (node (node (lf 30238650327059) (lf 3326211) (lf 30238650327059) (lf 30238650327059)) (node (lf 32989107363860) (lf 126458467762266) (lf 32989107363860) (lf 32989107363860)) (lf 8560262138234951729288) (lf 60480119693382)) (node (node (lf 10537361557) (lf 3178833) (lf 10537361557) (lf 10537361557)) (lf 106115288703145) (lf 14027448521) (lf 1071986469458690218)) (node (node (lf 125906229469349) (lf 12080021521) (lf 125906229469349) (lf 125906229469349)) (lf 35738356211759) (lf 119311441764505) (lf 132507192090799))) (node (node (node (lf 385055) (lf 141304224653533) (lf 385055) (lf 385055)) (node (lf 12685025453) (lf 138550679928886) (lf 12685025453) (lf 12685025453)) (lf 15369609413) (lf 17248805085)) (node (node (lf 13745439023113) (lf 3326223) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 139653681234026) (lf 1499191) (lf 1499191)) (lf 1053962173398221003) (lf 9076870068535266394278)) (node (node (lf 4228112407) (lf 3342701) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 51133264076821) (lf 68727060930605)) (node (node (lf 56628540203047) (lf 15301640209) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117047) (lf 122610379350171) (lf 9372022478413690945710))) (node (node (node (lf 1187977) (lf 141304358953199) (lf 1187977) (lf 1187977)) (node (lf 11745452199) (lf 119859653066816) (lf 11745452199) (lf 11745452199)) (lf 15503794375) (lf 999920078052524192)) (node (node (lf 101715094446217) (lf 3178789) (lf 101715094446217) (lf 101715094446217)) (lf 9076653869361651925158) (lf 14832771277) (lf 7584161893)) (node (node (lf 35736342732825) (lf 12885426181) (lf 35736342732825) (lf 35736342732825)) (lf 35738221977629) (lf 990910679573102740) (lf 132507057823949)) (node (node (lf 3837174995301750325284) (lf 105563317338136) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 1581121) (lf 68725718556701) (lf 132507192074449)))) (node (node (node (node (lf 1122313) (lf 1859795) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123428) (lf 126455112319016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728417) (lf 9298154428528259072156)) (node (node (lf 117108525703317) (lf 17249050865) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607917) (lf 128657088397396) (lf 132504104607917) (lf 132504104607917)) (lf 128106595147973) (lf 130307766132933)) (node (node (lf 120409073901723) (lf 3309887) (lf 120409073901723) (lf 120409073901723)) (lf 3825639465) (lf 16040714443) (lf 1080992019110461608)) (node (node (lf 29140078338083) (lf 14362001415) (lf 29140078338083) (lf 29140078338083)) (lf 139101174472877) (lf 48934106603593) (lf 69826572574799))) (node (node (node (lf 630829) (lf 1040475) (lf 630829) (lf 630829)) (node (lf 3020251173) (lf 138550545711156) (lf 3020251173) (lf 3020251173)) (lf 1017928978064261316) (lf 14967038111)) (node (node (lf 84022336846697872777953286) (lf 3227913) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103915996995749) (lf 139652607492186) (lf 103915996995749) (lf 103915996995749)) (lf 58829979623499) (lf 495453140528185382)) (node (node (lf 12684894365) (lf 3342673) (lf 12684894365) (lf 12684894365)) (lf 864792845495992488) (lf 132505178579145) (lf 1941613)) (node (node (lf 125356406538405) (lf 12482723857) (lf 125356406538405) (lf 125356406538405)) (lf 69823350956063) (lf 14564368585) (lf 140203907735759))) (node (node (node (lf 1302673) (lf 140754468831452) (lf 1302673) (lf 1302673)) (node (lf 15906349229) (lf 116560715481146) (lf 15906349229) (lf 15906349229)) (lf 125908377215173) (lf 17248805073)) (node (node (lf 3246879172297385738248) (lf 3162391) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 30790016876566) (lf 5436448837) (lf 9076870067985174806694)) (node (node (lf 10805829783) (lf 3342703) (lf 10805829783) (lf 10805829783)) (lf 855787295844155546) (lf 48384216432660) (lf 110016824881924623630434348)) (node (node (lf 100617059377319) (lf 15704342545) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309471) (lf 120410684874907) (lf 62129856716849))) (node (node (node (lf 1543675923) (lf 141304358887615) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 131954281152576) (lf 16040452263) (lf 16040452263)) (lf 14430101703) (lf 1153042465383121056)) (node (node (lf 6789122479188201341064) (lf 3162407) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9076653868811560468630) (lf 15906611405) (lf 7047258153)) (node (node (lf 106113677910173) (lf 14630469637) (lf 106113677910173) (lf 106113677910173)) (lf 68723570810925) (lf 51682952798278) (lf 139104127590605)) (node (node (lf 3837174995301750308872) (lf 119856968712216) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 292768064666533936) (lf 14832853205) (lf 132507057856721)))) (node (node (node (node (lf 79791760605864921497911300) (lf 17114783975) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034107016) (lf 139649252048936) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595480224) (lf 52232909938719)) (node (node (lf 116558702772373) (lf 1157564759124345024) (lf 116558702772373) (lf 116558702772373)) (node (lf 8855301943827497320592) (lf 119861129461846) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128106595147913) (lf 1062977070778040516)) (node (node (lf 1286173) (lf 3293509) (lf 1286173) (lf 1286173)) (lf 4362543129) (lf 8781650092566125297862) (lf 1925227)) (node (node (lf 55528357437477) (lf 15704342535) (lf 55528357437477) (lf 55528357437477)) (lf 7084401006900703232156) (lf 48934106505241) (lf 61030076833839))) (node (node (node (lf 1679505) (lf 745531) (lf 1679505) (lf 1679505)) (node (lf 4094009381) (lf 109963377180726) (lf 4094009381) (lf 4094009381)) (lf 55531042054213) (lf 140202699612375)) (node (node (lf 118209782161559) (lf 3260685) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916265447573) (lf 138553766936676) (lf 103916265447573) (lf 103916265447573)) (lf 129206509478091) (lf 131407277777095)) (node (node (lf 14832607389) (lf 3342685) (lf 14832607389) (lf 14832607389)) (lf 1531963) (lf 14430150867) (lf 62129722712109)) (node (node (lf 25841275035683) (lf 13422362641) (lf 25841275035683) (lf 25841275035683)) (lf 96114251527134608856825886) (lf 977398781112287384) (lf 131407411994799))) (node (node (node (lf 1695903) (lf 139104060407996) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 126456320278586) (lf 7449485359) (lf 7449485359)) (lf 47834058006599) (lf 17248788697)) (node (node (lf 84122774184073) (lf 3162395) (lf 84122774184073) (lf 84122774184073)) (lf 105015777091735) (lf 7315497029) (lf 57731273498697)) (node (node (lf 12819095707) (lf 3219847) (lf 12819095707) (lf 12819095707)) (lf 35738222026805) (lf 121510599237781) (lf 132507057873101)) (node (node (lf 100067236446375) (lf 16912449553) (lf 100067236446375) (lf 100067236446375)) (lf 140200551833775) (lf 990912328639266970) (lf 508967238280806448))) (node (node (node (lf 29138736029715) (lf 140203773386943) (lf 29138736029715) (lf 29138736029715)) (node (lf 62125695688745) (lf 117661166649416) (lf 62125695688745) (lf 62125695688745)) (lf 1035945575865450695) (lf 15772475619)) (node (node (lf 7969822190145161576584) (lf 3326247) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772813337) (lf 6376005711) (lf 7047028777)) (node (node (lf 12953329823) (lf 16107044869) (lf 12953329823) (lf 12953329823)) (lf 106115557187765) (lf 51682885550102) (lf 8855504637150434525356)) (node (node (lf 101716705222823) (lf 131951596797976) (lf 101716705222823) (lf 101716705222823)) (lf 292766964886405152) (lf 121510733455565) (lf 141303419314385))))) (node (node (node (node (node (lf 172037) (lf 8892402629997261095088) (lf 172037) (lf 172037)) (node (lf 97318121808009) (lf 102265856147496) (lf 97318121808009) (lf 97318121808009)) (lf 106115691389089) (lf 14832804045)) (node (node (lf 29139004497941) (lf 1148553160883421374) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446953) (lf 131954818023496) (lf 62126769446953) (lf 62126769446953)) (lf 48933703852103) (lf 59930162274341)) (node (node (lf 50031738707987) (lf 3309873) (lf 50031738707987) (lf 50031738707987)) (lf 31339772715033) (lf 7449862223) (lf 132506789404841)) (node (node (lf 7084274890716363292816) (lf 11274616839) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103916399665309) (lf 9076798002144061571270) (lf 62129856929895))) (node (node (node (lf 237585) (lf 16577650871) (lf 237585) (lf 237585)) (node (lf 129205167038635) (lf 116560312827956) (lf 129205167038635) (lf 129205167038635)) (lf 1728709) (lf 12913288357382309134366)) (node (node (lf 30238650343447) (lf 3227907) (lf 30238650343447) (lf 30238650343447)) (node (lf 1482805) (lf 138552827412566) (lf 1482805) (lf 1482805)) (lf 8560262142083443769540) (lf 1892455)) (node (node (lf 6241361941) (lf 3293511) (lf 6241361941) (lf 6241361941)) (lf 106115288719529) (lf 12396716465226540220432) (lf 130307900137643)) (node (node (lf 88255274414894044026257412) (lf 10201735192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 35738356244527) (lf 5973286937) (lf 132507192090855))) (node (node (node (lf 253969) (lf 8389369917) (lf 253969) (lf 253969)) (node (lf 12684992683) (lf 126456051843126) (lf 12684992683) (lf 12684992683)) (lf 14295834821) (lf 140202699579551)) (node (node (lf 117659959279767) (lf 3244303) (lf 117659959279767) (lf 117659959279767)) (node (lf 828761849185206420) (lf 139653412798566) (lf 828761849185206420) (lf 828761849185206420)) (lf 15772278987) (lf 135805726941383)) (node (node (lf 4228128799) (lf 3178861) (lf 4228128799) (lf 4228128799)) (lf 103916399648923) (lf 1794259) (lf 62129722662989)) (node (node (lf 56628540153895) (lf 14362484822) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117051) (lf 423388948615217178) (lf 8855513644349823500462))) (node (node (node (lf 270353) (lf 8523604031) (lf 270353) (lf 270353)) (node (lf 11879702695) (lf 109964048269376) (lf 11879702695) (lf 11879702695)) (lf 12027736546106405347334) (lf 17248755873)) (node (node (lf 101715094462601) (lf 3211553) (lf 101715094462601) (lf 101715094462601)) (lf 105015642742935) (lf 14832738507) (lf 7047274569)) (node (node (lf 8191210140627843104918) (lf 12080021509) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 990910679573217428) (lf 139104127639757)) (node (node (lf 26940786663461) (lf 98966247473176) (lf 26940786663461) (lf 26940786663461)) (lf 9371810785588751483038) (lf 51133398294557) (lf 132507192107217)))) (node (node (node (node (lf 188423) (lf 2023651) (lf 188423) (lf 188423)) (node (lf 128105521225897) (lf 117659019165736) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744801) (lf 16980353181)) (node (node (lf 83417800140907063963435012) (lf 17249067249) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132504104607919) (lf 119860995244116) (lf 132504104607919) (lf 132504104607919)) (lf 3837319124235667931144) (lf 59380406452260)) (node (node (lf 102815008792731) (lf 3162431) (lf 102815008792731) (lf 102815008792731)) (lf 35737953542169) (lf 16040730831) (lf 128108474212521)) (node (node (lf 1351717) (lf 12885426183) (lf 1351717) (lf 1351717)) (lf 106115557138605) (lf 9076798002144061472918) (lf 69826572574823))) (node (node (node (lf 368645) (lf 1024091) (lf 368645) (lf 368645)) (node (lf 128655344124075) (lf 126455917625396) (lf 128655344124075) (lf 128655344124075)) (lf 1859783) (lf 14967070879)) (node (node (lf 47830836371475) (lf 3350935) (lf 47830836371475) (lf 47830836371475)) (node (lf 30789882642452) (lf 128657491050586) (lf 30789882642452) (lf 30789882642452)) (lf 8560262142083443769480) (lf 60480119693350)) (node (node (lf 12684861595) (lf 3211601) (lf 12684861595) (lf 12684861595)) (lf 106115288703129) (lf 132505178595529) (lf 1071986469458493610)) (node (node (lf 125906229502117) (lf 12080783412) (lf 125906229502117) (lf 125906229502117)) (lf 35738356211743) (lf 14564384969) (lf 140203907735783))) (node (node (node (lf 647199) (lf 141304224653501) (lf 647199) (lf 647199)) (node (lf 15906250925) (lf 139650191573046) (lf 15906250925) (lf 15906250925)) (lf 15369674949) (lf 14967087265)) (node (node (lf 18143619768329) (lf 3195157) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307581975) (lf 138554572243056) (lf 34638307581975) (lf 34638307581975)) (lf 1679437) (lf 8781695141208057757862)) (node (node (lf 6375596055) (lf 3162479) (lf 6375596055) (lf 6375596055)) (lf 102816351084699) (lf 51132995510293) (lf 68726792429645)) (node (node (lf 88858040197222780681601030) (lf 15302008932) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117039) (lf 121510733439131) (lf 1974385))) (node (node (node (lf 1319057) (lf 141304358953183) (lf 1319057) (lf 1319057)) (node (lf 12819226795) (lf 125357211287616) (lf 12819226795) (lf 12819226795)) (lf 118211393167559) (lf 1153043565163249824)) (node (node (lf 119307280490633) (lf 3195173) (lf 119307280490633) (lf 119307280490633)) (lf 9076653869361651925142) (lf 15906513101) (lf 62129454227529)) (node (node (lf 10625473221738958618640) (lf 13422362629) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723839311925) (lf 1761367) (lf 132507057823917)) (node (node (lf 3837138962656239321096) (lf 109961363914776) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 35738356260913) (lf 12839352759550854397980) (lf 132507192074417)))) (node (node (node (node (lf 40134926082057) (lf 1859763) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 128654135607336) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7121298999747529801888) (lf 1826911)) (node (node (lf 117110136316053) (lf 141304224686273) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607913) (lf 131955623329876) (lf 132504104607913) (lf 132504104607913)) (lf 110514274869385) (lf 130307766132901)) (node (node (lf 102265185861787) (lf 3350935) (lf 102265185861787) (lf 102265185861787)) (lf 3825639449) (lf 14966972615) (lf 1049465172316979368)) (node (node (lf 55528357404707) (lf 14630469639) (lf 55528357404707) (lf 55528357404707)) (lf 139101174472861) (lf 5973401685) (lf 69826572574767))) (node (node (node (lf 9887797121271134814212) (lf 1040443) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3288703013) (lf 139650057355316) (lf 3288703013) (lf 3288703013)) (lf 1613893) (lf 17114587343)) (node (node (lf 84023517438318590189256710) (lf 3178765) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996995733) (lf 126459138850916) (lf 103915996995733) (lf 103915996995733)) (lf 1486246157188972619) (lf 60480052314150)) (node (node (lf 14832378013) (lf 3195229) (lf 14832378013) (lf 14832378013)) (lf 864792845495992472) (lf 16174948557) (lf 62129722712165)) (node (node (lf 125356406571173) (lf 12483436602) (lf 125356406571173) (lf 125356406571173)) (lf 69823216705591) (lf 14564368537) (lf 140203907735727))) (node (node (node (lf 1433745) (lf 140754468831420) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488486564) (lf 117660227125306) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377247941) (lf 14966988961)) (node (node (lf 3246879176145877778440) (lf 3211543) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 279253966913847318) (lf 6241787981) (lf 1908841)) (node (node (lf 12819112095) (lf 3252619) (lf 12819112095) (lf 12819112095)) (lf 846779546229620890) (lf 50583239688212) (lf 110016824868412175078228012)) (node (node (lf 127005338443943) (lf 15704662122) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866551) (lf 999920078253867210) (lf 508967238281003088))) (node (node (node (lf 1812111379) (lf 141304358756543) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 138551351017536) (lf 16040583343) (lf 16040583343)) (lf 15503843527) (lf 15504023779)) (node (node (lf 7969714099905612644488) (lf 3211559) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1515577) (lf 8707854109071898132676) (lf 7584161865)) (node (node (lf 10805829789) (lf 15301640197) (lf 10805829789) (lf 10805829789)) (lf 68723570810909) (lf 51682952798230) (lf 139104127590573)) (node (node (lf 97318121824421) (lf 125354526933016) (lf 97318121824421) (lf 97318121824421)) (lf 292768064666533920) (lf 14832853197) (lf 141303419347153)))) (node (node (node (node (lf 110512261243017) (lf 17114783959) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 100067638165556) (lf 1400875) (lf 1400875)) (lf 9445602264933327044768) (lf 69825364418639)) (node (node (lf 116560313417877) (lf 3162371) (lf 116560313417877) (lf 116560313417877)) (node (lf 8855301943827497287824) (lf 125358687682646) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128107132035269) (lf 1062977070778040484)) (node (node (lf 2214830101) (lf 3342661) (lf 2214830101) (lf 2214830101)) (lf 3825541145) (lf 1712209) (lf 7449976939)) (node (node (lf 55528894308389) (lf 16107044871) (lf 55528894308389) (lf 55528894308389)) (lf 9298010295745849426076) (lf 5973401625) (lf 69826438291535))) (node (node (node (lf 1417373) (lf 13946306041454304903226) (lf 1417373) (lf 1417373)) (node (lf 7315234853) (lf 116560447045686) (lf 7315234853) (lf 7315234853)) (lf 55531042086981) (lf 122610245099679)) (node (node (lf 118209782210711) (lf 3293453) (lf 118209782210711) (lf 118209782210711)) (node (lf 101716973625493) (lf 139653278580836) (lf 101716973625493) (lf 101716973625493)) (lf 14698520779) (lf 131407277777063)) (node (node (lf 8117414157133615939732) (lf 3162463) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 279256166205571098) (lf 14698586323) (lf 68726792478821)) (node (node (lf 30239321546787) (lf 13422960712) (lf 30239321546787) (lf 30239321546787)) (lf 96114251522628260181950494) (lf 1794139) (lf 140203773485263))) (node (node (node (lf 1695919) (lf 1153060608667254972) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 128655343566906) (lf 4228243495) (lf 4228243495)) (lf 56630151028807) (lf 17248788689)) (node (node (lf 101715094462613) (lf 3195163) (lf 101715094462613) (lf 101715094462613)) (lf 135802505339063) (lf 7315628109) (lf 57731273498665)) (node (node (lf 14966579355) (lf 3342715) (lf 14966579355) (lf 14966579355)) (lf 35738222026797) (lf 119311307415701) (lf 132507057873069)) (node (node (lf 126455515512999) (lf 16912621692) (lf 126455515512999) (lf 126455515512999)) (lf 140200551833759) (lf 999919527894007962) (lf 508967238012370992))) (node (node (node (lf 46730922074131) (lf 1153061708850118878) (lf 46730922074131) (lf 46730922074131)) (node (lf 62126769446959) (lf 119860189937736) (lf 62126769446959) (lf 62126769446959)) (lf 1646665) (lf 1892579)) (node (node (lf 7969822190145161560200) (lf 3162411) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825655861) (lf 7449747535) (lf 132506789404901)) (node (node (lf 106113677893785) (lf 16912449541) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187757) (lf 135804653084887) (lf 9298240007368015970476)) (node (node (lf 97318121824393) (lf 138548666662936) (lf 97318121824393) (lf 97318121824393)) (lf 106115691421881) (lf 139103053766869) (lf 141303419314353))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25f462580fb01f2007c0c28c4898972ea44b1832f066231264b68c2d12c92e2e44a888f17152f260508bcd12ea20d44178bc91301311e36b8009000a0c94197833112d225b44b281f503e20a1c0e3897d0dfe25e2622c5971775310e3878b9098831b5c5d48963065e0cc44b68965185a25f43858b90987f116c36a4bad81420a8417881bb03b2259437e8bac987b06ec1684b75801600143738b74987703e42b3864f0b1530e61288044986f2ea44b180a112c2025c29e80fb0ad2163424b8024986b002c0048c3512ee1bd43464c358cee30ce23686ca98631bd44bb8455185f15042b44c2d8012001437c8bb09857216442b86051605307e3c78b04983b19f43654be58a721e9c4014bdd8e6a1f725d8c28703e92ea6050896101922ea4055896917620bdc18b831d12ce25b41508c0913022f9441b882b106a20cc4b5897f12ea25ec1c48113058a2c0c60f809c97632ea40558969176202840048007173e1a3c4c08821019225845dd8971183a2f741ef83d707ba25fc030896b111618dc41d887f0f7e25ea347c009000e20dc4158835106625ac4bf897512f62e7c005800907122eec4b885ff10ba1cd43b0868f12ed30a646489531225309e28f8670984b2eec4b84c2386b60ac2610c6e116093076150896105de0bd419181bb12ca00845d686f90dfa1bd436b897d12de25dc2da853917092f3e33c881a975302844b98ba905ee0c5c185831d12ce25a44b6882717b22ecc4b58bcf172d2ea64b980a11762002c0048007183a208c40f897913022ea441b882b106a20cc4bb896b12fe25d44bd8761055e15544b389710712307e2ff885c983b002c0038555172b2e544b84ba7865a2e9a49fc95b127d306e2a2881a98330a8c1be82c2977f071c5df4c17865a0a5c20b48cd928a22be02988af11992fd640b872c979b150c5fa4bb18b3e164c06480a112c225cc2d28bb112e2260429e8bcd106e20ac41a883312d625fc4ba897b0bfe044c2b3809b160630561c4885c98270e0c42c4c118eda0112607c4550d3930363b6880c98171dc45f94c0990420f345d94c078f1e1ab2602c4610d652f661e08bd8980707643664c01854a0f5c1a94bff8c8a2ff63e1887e97f711cc3654bf984e601825fbc45b0d592fd6314858a97e71dcc02246b78f321ada5f8c60717df11442b148dd92b623725f6c2a306a52ec640f85a5176225c25f5c16507d12fa6322806091bf257446f4be597ca0f341e0898117cf20dc4b54be592c22f9c4bf882f106220ac4ba896b13020a941ac882117ca220c17a826d16612f9e4b08be312d620dc41d883d130225ec4ba8821111a220444187c116612f8e1528be297cb0a9441082ef08220d4a5f1c38306a52f861c9885897bf0a5c20f4bdd906220ac4b583d713012f6e1c4835297b30a941774bd786de0ac25eac1d912f12f4e3da853110112f4637086ae979f258440f83c7079e0f444b58061106220ec322897f12f6223458f887e979b20ac41a897f12ea150c2fc8bcb8c5217625e4c88b12fd2f1e2258562978b1ddc0224bc3903e2ec25e0c7af11012efe3748bac977b184442a4bbb8016001c2aa4bb98a7a16325dbc3c715fd2ed6150881a97670a8419082ee976314f42d486330b152ebe5cd8966975b002400281f0975706b41614ba98db62e3a5d3c29708412e8e29f8ba2974b132c2ef4ba38bea17625d0c63500c12e7e1578966973b0e540224b9b8012001c1574b9985420c8c1784b97906e26025cac53d0b52162c3198629130220d44ba4b938c12158a5c8c977171f002c004868c971b18f42c8445f88be1ab25c5c981105625fa47cc95711f12e2602984f900c12e1e2398b6c970b11542584b838ec2215a5c0c55512e12dfe23185750a0e1ab25bec45b0ae92dee23986d096f3002400281f496ef231c492c95712492dd6230848e96e7225442a4b718c32118c2ba4b6f86422d9a5b6c53d0b5616325b5c7af10152da644985af0c6619ca5b3c39308412d961c9885686d30da41554b6389e201125b0c43d0d192d362738b4c96bf1a8434f84f30ede01125a9c51916a52d763e2851900c12d6e3d8806096b31e9c3994b5780f62d560c782c896a709dc0304b5189d209240224b4f89d217725a6c4e910a92d2e3da888910fd2d2605980b115ed2d1e39b8b458f0e1f5a5a1c07b0aa52d060c782aa967f0aac59ec18f0d452cee40f83db0c8e221a59cc3c506a52cde05582d2966b071c1684b3389ea1caa598c6430c820182597c81d165b19f440d4b2b901e1caa594c0850aa52c3600181a116192c9e3018044964b0e345814b238e5a1ccc12a84e900892c862dc8568963f1f043df8060963b231458dc0371633229445c4b178f0e1aba58ac89f00052c4e34084cb0e612c460468b0f80062c3601b889f1617256c45b4b098dda1a2a583c45b0b2615d2582c4610d592c0e3b4876700892c0626486410bad2bfe151837d06a52bf640b881315d12bee239858695f3131421a4af78396073457ac00300a6228c4ae88c495e723140294af1885210943954aef83aa0184036806f134e2bb619580fc95d702f42c64ae983b21b42573c44f0ad12b9604b82c695c706b43504ae194762b7e18d8a0495bb2a4c3708a9695b70bdc1618ad995ae28ec1888a1e95af0bfc1828a2295ab2b5455b86e115752b5636d86ed1585) (q (ReplayFast.packedGroup 6 0xc545cd4b758ae225b45b68ba912c60cbc61b4aef81422bbc4b785a117292bbe2c9857112da2db44b280a112c22bbc184831512d2314c4b34aef8b2615c44b68aef1752258c050800b000e2dd44b88bcd030a25d42ab85e10cde18cc62d4b7597322ea44b180a1170e25e45d08b9b12d2259c1928b968ae32db44b2831b000a00242b8896f0dfa07c40dd80a1175a259c6188b7512d20a841784b759752258c4b08b6d0ae20094050896512de1bf461689730b360c6c6228971175a259c04b8c3101ea05a4004800503ea0a1c4be800b091e116c5ba897903e206ec1678c4107ee1b541ad8817058930c65778b6d12ca15c44b78c2d12e6166c5d6896700120c6c37e800503ea0a1c4be800b091e116c249851f16ea25e413d81f103762ea44b18c410da620246238c4a985b30b45b689650ae225bc37e8b819752258c050800b000e0014247845b17022ee62d68bb8985b25845b68571004a25bc4b2831b1752258c05085930b4225c429e858b1736259c04b85670c9e03da2b8c57112ce2db44b28bad86362e6a2b8cb6d12ca0c6c0048005175a25cc2b88b5b12f22eec4b88b9f03ea0a1c62a4b9f9752258c2dc809718612d6e5d489630dd22e3c622897712e211542dc8097185d15c65d689730ae22db44b2831b15de2ea44b180a10b26165c4b88097189e30c40bd8b9f063625840048005185a25f4382853903ea09ec40587b316b52e7e5b68965014225e45cf896905420bbc1788c5784e6077a5cbcb6d12ca1ba45cb4bad8ae22ea44b185b316da259418d80a117322e5c4bc84730a8a16325cbcb6d12ca02840048005174225a41508bad05e115c65b6896506362ea44b18009000a0c944b48b9712e631144b885b9012e15c461881f103ea071c143897918ab25f43828c3518831ebc347c68f130115c65b6896506362ea44b1832512d22e5c4b98c4512e216e404b8c55173e25e42b88aef001200146168c4112fa14e40f881f5059e09ec40587850f5e21ac4c04c5592c21b5c37a86f90dd225dc4be897908aa19dc350869d0ada06bc3b68c3b8c1601125d6c1bb03e12e5e5d489630b660c944b48b6d12ca0c6c050896117322e844bc84730b1a163c40a8c2d18821b2c5cb897c97432db44b28b9f801200140e381f097332ea44b185b316da259405089610dae1bd437c86e912ee25f44bc867708e61b2c2c78b978f661ec45d04b6d81422eb417b8b9912ce0c444b682ff12d22f644b58b6d12de2e7c4b9859b172d2e665cf8973173230ec4b64c4f812e16dc07c4c3b975230ec4b14b99975a2db44b78b9f12e6166c0508305173131263038562975b2ebc5cf89731752258c5d6896d187731144b885b718862ea44b183310142025c5dfc18501f12eb65d48963173e25cc5d68969188a2efc61d4bad9752258c1988b6d12de2e7c4b9859b175a2dd44bc4c3b9752258c19880a112c231144b880970a8203e42b3856902d204dc278804503520b1c16582a306b625ac1d283f6973f2ea44b18b9f0b2616b46124b9f975202844b08c3b12ce3124627831105fe25b44b485450b1a162c28b8635173e0182627cc3b175d312662a8c3b96da25bc61d89710b422eea61dcba912c60cc405080970a8230ea5f9c13709ea2fca5b6cba912c6313c5b64bc988921a825b6cb6d12e6310c5d48963003e2f244b38009000e31241574b6d81422ea44b185b3003e315c07e80fb02662f245b6809e98b720d44c04b6d814211ac5b64c5992d20bfc5cd4c57979231564b38009000e0bdc1574bc99752258c5e48c4f8b2616e46124c4b8e6a1a444bb4bc9979225cc5d489630662007c05080fb012e310e622897097ab0a4410e4bc99752258c050801f066216cc07e8bc90dae310a5e4c46b095e195c2c74b8b90320bba577caef12e22f245dd4aef97160bdc5d4896301422bbc6254b9992d22e645ba8bd495df2ea44b185b7189e25cc5e48b8b05ee028462a896706220bfc4b6896917b225ac577896f172f2dd44bc81d905e60f345cb4aef971631544b382ff12d20c444b682f71752258c050801f01fa05e420782ef05e6205c40c8aef088e11a425485090869315617b8ba912c602844b080970a8203e42b48567026e13c402281a905960b1c20a82a112da0c144b44c4f81422ea44b185ad0a7a163422d8bc900160014235896f091e1b9c23c897897932e2c05089610b262f244b885970b4225cc4b78c4f12ca0c2418a831b12d2259c4b68c5397660f2c1e4806118a318c4237858e989f2f244b885a112de165c4b9859317160bdc5d489630142007c07e8659189b15142c54bc98b262e2c17b8ba912c602845e489730b3625bc624801f189725941848315063625a44b3896d05422ecc04b84050589312617b8ba912c6028407e80fb030a025c4b6831112cd2f262c98b8b05ee2f244b28315186e259a5e4c0a10b2614f42c6858b0a2e2e2c17b8ba912c6258432c863501f2018404b896706220bfc4b68969173f0f2457782f2971700240038b9f1752258c00580071716164c2aa8bbf8b6e25c25c5cba912c602840058007171615544b880970d1e26045df80f90a82198c2b34bbf8016001c2aa89711752258c1928331189625a44b2897d177e22244bc897f105e20c4416897512d625ec29f82a3165d2e2e5d4896301422f244b985970b3625c44b780971716) (ReplayFast.packedGroup 6 0x22e416442b38d0a26ac0cf89af13ae164c4e382b30b5a32844e187350e7e1a1c4ef85510bc222e442e42b393ae31a434289ab033e271c4628c89138626bc4eb859305660af42d789bf18ca10f439a87370aa2276c2f08581912a217a2bfc5e110b90ace34289ab031e067c4e388c51912270c4d789d70d06164c039807100de015c02a85af137e319421e87350e6e15444ed85e1112a19c46558c5b101215fc2c0863305660e4c1c4871707ce0ce435f82f4995700f401d82c90542216442e8339112e1df2654c6b10591329e39a885c994b071c35948c593ae23146344ca18b6616b44df8c651385231634289ab033e26bc0c78593118a269c2d985ad137e270c21e8ca1194701ec2aa4ca180de01b407a82cb014202f41c98389136626ec4db830919370e9416948c58d0a26ac4eb85a90dea064c0ce89c3193e231464d4c9f8e82327621f86889937164c2d789bf193310f42aa4c97807202741654c738d62155403d82c698b701cc03887350e6e316a462c98312c2018c03f8089161d22e61c48c728d630a8c63946858d62274c34289d70d06231464a88b913b5325639b8b1d8dda1a22462c6d70e0e1a2439b89da8d0b1ac44e9818f0b26260c4b0807100da018c34388c513b61a144d981d9042e084c38482f7064e0c8c19589bf137626bc4d38c65087606640d089c30b52271c58e8c87006e22dc450889f000601f42bc848501a9321e0b6808701a52c764c1896100c60294001889f114222dc01b808706da0ab2451c95d11452c2e58e8052914b0c2c16a46858b261a1434389d303ca229438489bf18ca10ec4e185b70b52269c4e3830b01560b54055898312c2018c0c48579090212143f087d701aa035c11b825d023e074401b8b0b11e9229621b818f0b2601cc038806d042e08740dd88a4918b1ac44e9870711892296452843d137e16ec2d784ab134e271c22d80ab0af123164eb8683117331b40398071007a00ec3d78b6b0f02201a455c23d046e0ff2452c9c305ee16dc2d489a7138e02ac16a46b193ae1ac44ed87370f0e1b640f2818f0b26260c4b0807100da018c34486af0d5a1f5c3ec81bb0312135424084fb046e084c45c82f7135e068c198832311da23bc47989a71366228445288ab190e227c459891d00060074220807f01a922e60f2898312c201c403680630d5e1ab43eb87d90376135424084fb04260bdc46288a5114622e448c8003006e11040418c93855a04a42a948c584b6260c03188c511ee24144918053039e0a242328c7d875e02cc16946b193ae1ac441989e3111231a2358c9d70db61ac439a873f0d0e277c63e8854992301c4037831105fe317c4dd4c7d98fa17fc646c8391395322e04382ac98fb17842c9855113852b9604585548d63063c341807100da1a2421b86b1137e10f44e18c7d05ee084c0dd86af05ee275c039807100de00f401d87850f3220244f1878115ca26cc18282ff13762d9c4d74ae585ee208444083cd05c626ec188831d135e2b944d34c7d831e10dc35889bf087a270c038806d18fa084c0dd8c8a98fb275c0c784370d6226fc21e89c30d0601cc038803d007632343c288090f0231f4645cc8b0d65323e1ae83f698fb1e644f1879b0f0a063c2c98c8f136631f41d18c910666269c64382d298fb1aac3cc89e30f361e144c1896100c631f4442881f0c2e271c5a4857a9923015c02a83a307c232444d78389054621642ae82c8992326cc4c1896100c60a9c19b82d30b5a2d244e34c8f904222041eb8c72991b1ab4645c461191316a44e34c879306258403180a3014e2bda358c07300e201b4388880b042e12ac3c281bb08b61ac2642c785190706ec3574c81862231fe1ae82aa98fb1e143c388811112276a63dc83313ad2dae039807111122daa63cc9bf18ef1cdc6324c7583b20bd2639c83b136d31c645b803698df31944df4c6d9066278a635c9d718d320b44ef4c67843607644d94c658de6311a58ac8a11629318e4e98c6188c215d262fcc4f13653176045855298b720344ed4c558dda276a629c82d13ad313e1e6841e9897022c1564c47887a1a22620c431103530de29f85d8977b225c61a8b9d0ee22ef261ac85910ae184c6054c0d8a6e3032618c327185b076410d4b9d872e2e72612c4ef09d61a725f3c32705d92e865d08bad8c1a1dd442a4ba1978a2e7e42a88570c1e2e725cdc87f11060f445a94b9989ea01143078780970f1ecc4054b8197021dd43bb8b86972f19dc3504b9597021dcc3b88b87964e01141cb88589703215442b8395164d2dd62a185df0bae181408b4b278c0a2c9a5b6c5150a12202a297c7b50a5e202a4b2c3cd110515c6199818501f91276050857112da2db44b2849d062a259c18489691812260417b8bd917cd2d6e2dd867295df0e4c162468f88e21b2a24ecbaf1752258c577897316da1274622897101422584012857112da0cbc04b85b701f512765d489630ae225b4577897316ea2e0462289710b720cbc050809701f205e407d8b6d12ca2d6c4bc8009000a07c40dd868f093a2e1c61a86d5094620542b44b8792c21f143e18060893b25845ae849d18692e065b6896516ea2e7c6124b758ae225b45d48963065e2bbc4b980a10b2e25c40c28c4e95df2dd44b78b6d12ca1bf45778b8096eb2ea44b185b316ea25c45778bba96eb2db44b28b7512ce))) (q (q (ReplayFast.packedGroup 6 0x16f465d8c5f0196022c25589b3137626bc41082a110fe220c1d183f707f60d6c42b82c918f21f8c10689db1a5f0a1c4d54d2d9a2a272a695c81d10fd318e3d78c62997301cc03886d7197134a6159868a918b0c7c46289aa96d71b5c37386f713a62dac4ed4d0b911a259267dc9df1a1633ea693c53d15f5342e4ef834f10e2342c692c82d1a3b1a044eb4d0b93be151c16d881b06963472662c4a9137d0d3e4478d0b00ae00ec1a7881306a233141164d2385661572662c34f103e208402a8d0b10260d4c407886d198a031c2e889c70e56224c42689df0e6a1784425803b007a1e0c037806d13760dbc32e85f5135e270c2cb855300f603dc690c2c5059206b419c4d15905e277a1a7cd0b05b6221c1a78353198a173c68a434f854626bc445889313be26ec1b78cfb18a60b6c2f0834f0e6a212a68fc4370aa10d3e40c84cb16260d3c2ef4d1b97ee10d2685c03b0072214468582a31a3534762ef84cb18a5346e44983a09a1721444ef835b0bc2223c685880f10da212c416882f0e6a275c4e58d1989961caa685c2db110e342c68a803d0072151c30a4d0b9a16277a68bc7450d11345640d805900ae19fc34087c69a27207c2c54d11831e1a2a687c7350d3d343630b8cba9a1717d467dc82f13950b6e67d82db1a13277c683c82f0c5a272a682c3a305a5340e41889b69a03071c16a4cff8f52314a67ec09701fd120e039806d0dae1bcc2414cfb85b633e64ef8cf79056278a16dc60905b5313e038806f111a313a67ac7870d5933ce1d182d099e30d6c677c73510ad33b622d8cae99d70e8c674c7d90f0a2202673c22d06a12ee605e8bb899cb0cd404b833899c710dc2b44ce1833e1a2a646cc8d13ad333e41c89d685b70b6c3198cce99bf067c3464cdd906e26da66dc7350d11336623989d296ef2ddc0294cd781160aba66ac1c70d5d334e0cf82aa99a3169462e4ccf85b618a44e58ccd906a278a5b3c07100de0bdc1828b671375332e05e80fc96df01c40378b6e85b7016402a82db13c61924664c5f9198320ac4ef464b83961aba2e4c08b135d0b6e16d89c3138e185c2f0807300de01b432585c90b2e15d42a9855108b601ec21b80f70952269c4df8cbb0116118421e89b3135e274c4e78821197f0a8433b881a997b03f44d34cb9901620343d7876b13a61b6c4e74c5f8b2e01c40378cbb0aa626cc04589af0642107c21083c1072626dc41889de968701c403782f70616317a429c28703e5172605089c3138e185c6614483896226fa16dc9c70c2e1784039806d00b201542e486490c96214c16d80a1085a109c25489bf138616542bb42db9386165c4e1806f00da0b6c4d38b4301ed0b6e4e18811103232e417b861700e601b42a88553086e01ec04589af0592063c16d85770aea02ac066845b136612a417a8323137e06ec4d5848303e10b6e30b887d102a2044039806d0aee15d4055845b13660b6c36a89d308c226fc21384a8997301bc03680fd134e165c2a98c7980f6022c16289ae90a7172401e80390c96185402a80590c92222c40c88151022270c4e386170bc2214c65c8cbf134e16646608cbd0b322204620807300da015c01d8cc7135e0e2415d822b0e62275c2bb85750156116c4d982f50646077c3d786bf13b61a7c2578c79139d331e2cc8c5c998b015401c8118997b0bbc65e4cc180aa030a65fc9c3138e01bc0368cc1197e03dc0508cc38b2e15da660c9c700de01b402a8597168603dc07f8325018d32e64e189c70c2e32e44d3859716860b76037806d00aa03dc07f82dd018d32fe01c809e997316641ad83a3197226ec1e68cbd936632ee05585769973166418e85770aa6032c1fb4cb780e601c43d4875b101132d614387d8996710f42a84cb18c5a19c2657c7850d59157639b868a857b275c15982bd134e15744e185bb137e32b63798b608abb20b44ef85b90aba26fc379868b19571cd439b89db18db22dc6364c6b8562319e1ad885c857b0af46354b8d960a274a462c07100da0bdc1858c66857b23141598b8d057a222458489da857b032415e803910b2157404e4ca98bf22162644c5e10aa52e3663d89e2918b275c39f873713be276c44a82bd0e6a275c39f885713bd22864448856857b03244eb82bd0e7e22844ef48b9903e2e3245bc88910a90af61ad807b05660af44d7831705610af616082bd0d1601c403686d70dea08744d548a193ae00e441d89b70712026a44fc7990d59217e18d89ab00e201b40ec82128e831e6435746b186421082342c7850d5d0ace4eb8685135622e434289ab0d62067c4d7818f13ae0acc4d3809719510ace34289ab033e26bc0c789d71952164c159868513561bd442f82f70d62067c4d78193033a275c4c1896100c601ec64480ab014a26cc19089bb118a03640b685b5137e000c44f88a1116e00dc3a08ca188761a22462c685135623143584c8985ee164c06a88c5802e16d44df485f8d620acc2b786851356067c4d7818f0b26217c4d3831f118a0b0c16582a100f626cc05582d503d307a406a4c738156326a42fc06f00da015404b82c701ea0a8406346b18d0a26ac0cf89af031e275c2c9803913861ac442f8c73058e10f44df85bb0139217e4eb86851356067c4d786b1031e00e441689df10be231462dc09d059123164eb8685135622e60cf89af105a22e44ef485f81e2) (ReplayFast.packedGroup 6 0x1abc19382a505da15140ec8a930f32353454a4db38c8a1a126d2cda515360c9c15282ed03b22a4c0dd8bd9014236cc53d86e708c2364430b88870f0a1ad26d9cda515360c9c15282ed03b207545ec89c31b661b5c56e8891052e107c297815500c136ce6d28a9b064e0a9417681d9152606ec5ec80a11b661a1634288869b67185c2bb4da5864e0a9417681d9152636cc3738da514f536ce19382a505da076454981bb1b4a36c66028a7a9b4b0a9419382ed1b4a1e140ec8a930f1e2a5c6d7c2970e2236a644d85391015369619382a505da07645498bd9014236a436b8add0db61b9c14b8a9114f615dc4e18da51b5b060c44d85391b571dec4064bab864e0a941be8baa9b530a9464182ec9b4f04545d24da59386185c30d8a8f1136106c1c0837f008a14dc2fb86709b472a4c4e186d715ba1b6c37486e71522283453d8297082e0e041bf877b008a3686229869c9b3f1abc2bb81bb01420baa6cec8971b3720ac54c4d9986b20d440978b2298231cd43f0477b8ede30423bcc77900861dea490c95b1241365e3c786ae9b2b07641764d938de232d21f2c041007e1df21f1c5d704aa04bc5a6804485e70f9402d83e285d70bcc40982ea980720946014d9188c215ea2cec0ab0b3a15e26c7c2710459363630986110089362e306860f0089082e106820b0961104627d8574880b104420282ec9b130104021839c9b0f05941f34d858db61aca6c1c2c70586360609c809c9aff0f2c05c82ee9afb0e941684d7b887a29fa6bcc7b707b222026bbc28d0f6e202a6bac3df110535ce2a185d89ae3176421885da9adf256c4614d6d8272302a6a0c9d31ada278c15a8d2d13be00ec01e8d410f0620b44eb8d250f7234626a0c9d31ada278c40e8d2d13be0b6c3d78d4110fd35b66968cc0929f256c4a74d6b833635a61b582aa91b7014c05a88c912a6236a627c88d05ee2d9c62789b29acf1cd46b2c2870fc13316039806d08b611846624d638db21a22693c7b910fd33fe14383fa99f31b7c66f4b75938e34b45ba4cf18b56349a5bacb7519f1333617f82d296eb33344ed82b50a860b6c02a881f19fe222465c8d2b110634cc4e983a30f0a33c44dd86ad08b616446b183d705ca2dd4219881a9ac702844d98d61860a0b4a678cd330f0a207c44183cd13661ab4678845b1abf02842c84cff93be33344ed8cff05b6277c6a08d32999b0ad42fa82b50bf233326a8c43d091533364e18ccd13be16bc2d889bf1aa2269a6aec82308f203042c84d518dee33342c982b50a860b6c02a80390bc220b44eb8d5b139e19e462e89af1aa20a8c08b8ba49aa30ad42a18d511035356e3a28c46999b0ad46968ccd0a86209c4ef882d1062275c4db86811ab30a9440d4d558f0a1cb2666c2b505b633344e985431aa7208c23c85869a0b10f42ac4ccd9366354c0508d2d13be333415a854305b635542c3882b13c635645fb87851a0a221a6acc2db00e601bc18289bb112619ca6abc333082d35566968d5113bd354e69689df056a150c16d858b1aa3207c67b4d4f887a273a696c5f9056933c6446888316ce341266cc3a307f5333637b8cd9137d0ad616d807300de00e401e89cb056a34b430a8cf119993536340881a9a4f208c6934d4b833e0aba695c8890f5e34aa6a4cc61137d351e039806d088e12c26a2c0f7134d350e21b848e9a8333ec6814cd980e601b436b86e119b212ba5c2c07300da2e1269fcb7d095134f630d85749a7716842a84d37891207d2678c88b0ce52d0e40f85868b9314f42c342b5939600e401e85e10b2619745a189c70b5216bc2d889c30c2a26fc4d38cf1139e34dc666881f0b921dac66889af0aa210dc33d82b48b9319742f085a9138616bc4df82db19e2273c666881f11061724667c761199d34e633b81ad0e061a822e4c5b1134e16a44e185c919a226ba2e4c8570746207c2d889a716de16a44e1859300ae015402c8393071226ec4db83e10aa2154c21b82b50b9219e43e34d3785b63334699c81f10fd0ad642b86a3056a306a678c593196532363d787b913b6275c15986ef0ab92d0e4e5865d05b600e401e85e11686186c4f18d2d1386185464689b31042220c1eb883d136d17263c287af0f72276c2e48d23139e34cc4d582870fb233c41fa4d3380e201b438181d90436085c191818f190226ba691cd2313ad172636b86f70dda1be44df89cf135616ec5cb89a7035a1722646c9cb0c36278c30e86190b26154c69989d3103a21fc3dc8c8c9a6b1c0c34e4d3396ce34c469983a3110a1e1469a8573059e1ad269ac5931306018c4b0857908c226fc2dd89a700fe2bdc16a4d3385a6260c03189610ae62d243594d3199721b844ed4d2f85a62d241684b6785ee32445b389ae918f231c0294d2d9396182468a4c7988c215e2631c7850f5e274c62fc6e716092d0e4e58b4319992dbe18e830b062e26ec4d98b6f135d2d0e32e8039007a317c63186150b6e269c18e8b431375318e32e82f7192226bc2c9806f00da17843048b67138626cc62789bb063a269c2a9857700f6028407a4c5f8cba164c16d806f00da17842ba8577014234b430489c30aa6154403d843718be16ec07a89bf087a2dac2308481139e274c33b881d10fe220c3c28c6313b61f7c3eb873510ae1a741ff87031a5e26ea62fc07b1386164c2bb857508b615bc039806d134e)) (q (ReplayFast.packedGroup 6 0x60c20e4ce9951a2c640f283ed05d228fc23f8b8905ee0ccc4f8832d144e369448e8a9b0b5e1ab422d8c1d906a2a3c2a286290b0d2c660f283ed05d228fc23f8b8905ee0ccc4f8832d144e369448e8a9b0f0a2c6454984730e12208c3698c1d03fa36a454b4b198f0a1e643c78a95152e0a5c38888050eb6366a48ec33d138225c44c98861163233a42cf80ab05aa0b4c12f8d0d103a2a4c32586ad08c624740a38ddc985330a4029491d81ae034c00e807d1166228e4518002920f0fb44e089711bee1a2c34481a10fb21f5c14484d5120e11044a1891c9a1b34344414ce993862a3440f8db496331e144408885103e207430b8a8d1526167c05582d50d5615ea482c289006e2c644824ce79122225c6f14bf597ea0d4248dc957123530763c2878f0f122a4c54a847318392fa6114835097130ba451f89c31b461c3c6e08a271b6627c417e8df905222e244078be906b60e041558045031e114c3504be99b4636943878df905222e24409880f0516270c20d835306a204ac6f84b899bf20a5c54b829104f60ba451f8da31b6627c43878da517d2270c5c482071bd605a420d8381008a114c6ea86a515361cd46744b8988fe07944e0899312e236cc4f88be91b4636942cf82e9147e370451382fd01561c3c16a81bb0432063c155835b083605a406b801d1162256c46182d304be37e414b8a9705220a2c13d83ed1386339c54d83bb02fa2e22673c9f10b3e220c3298ce69bd7167c6f54e0780f60ab26e6cd8b10b1368e6d28a911b9a2fa41748a3f1b6627c4055859f0616368c14b8a971bee09ec1f6833d0fb2381c54d8e098aee21a41694e07903a37ec5494e05925e24664ae89189b470ba451f8419083e0d6c1be81691b46289a701c4370d113806345818f03c608626fdc8611382264c3c288850c2e15dc2ba80b30d56377c1684df78e6a1d1454c838310ad37365488da505d228fc5f489c31b6627c40558df904f60a5c1458291152e0c2c6e68a930e1237dc54d8dfb1bff20ac3ec8a990e6a37f61c18d8b10b537ee3c28789152a19f46f686cc9b9b270c6778a9b1102220c31c8dcc9bf30ba451f8be91b6627c40558da50832107c1ad837d02d2289c17e859f1b470aac16a8deb031e368a6fbc8810f0a1ee43ec8df58e6e2a526d9cda51b65343e68787d89be704b404f4df1845a01143b18da099cf06ec4308ce70e1e0cf44e089931be22a4c23686d09be337c43ef86ad0a3e116c2574df19bbe1aac0a8857a99cf205c33c8ce696632cc45b64def8e8a1a2a6f5c015003e27c4055830b01ad376e00f84b09ba71ee44434dbf8f0a221a5f4c2e9147e2a346ed8a9308e61c2441185451b7e19dc6e086d1144e06ec0eb82ff17d2370c54d82d50142374c2c84be993860b540508be89b7f2a346ed8a9308e615144118dbf0b5e16326dfca8d1b4a270c6ed8a930e12370c54d82e9104611cc6f7828b1bd636fa6f7c4730e1215144118419083e0df41bf81550b5e06dc2c382150c62075c0304be98b222fa46e98a9a97d321cc5f44ded83760b526f5c9c30b66007c05d84af00c214346f4c5450b0d379e3ec87351056215c54c4be9903e2fa26f2c8331529378e6cd8a9a9bc314cc3364ddf8f221e4c6eec05318520ef26edca8d1b4a370c54d8cef1bb32a5c14b8dd7883237561c18d9a99df1e3c4158a990706106413d8cef0fb1370e40f8dc297d32cec5f488869b4b224c6d24dd39386374c41a80610c7e2a3a6e9c63b106a2a3a6e8c245036d373e44c8a989b9b146c0304dcb902216226e4c297152d2d061ad8b409b8f226c54b4dc5903e224c6e1c633110537060d68c189b7f366c1c1841b02aa03026dec4370d1936e623585869b6b220444186470c7a2c7c5478db190722a526d6c63d110d368e0dd82129b3f150c40d4b6d905e2a3a174c9c3064e2db4407882515260ba436b8add0db61b9c6d18297152236b453d4d918a72060c6d542e9864e0ba417581bb16da209c5468825152636c45b6882515260c9c17482eb0376208454d8d970d5e2a5c3c28dae9757007c2b842e9864e2db44138a8d104a2a4c40780a105d2364436b8add0db61b9c6d18297152229ec0b4821b1756007c00a8a2713e2167c18b80d69b230c9c4e18db51b22367c54b82970e1a107c20c813506fe30340224d919b6a2db417480a1064e208454d8827151a209454989c31b3e2a5c14b841f083204d41be837f008a36e453d859b1b22185c30d8a8f0a6e06142fb85bd0cd536e638881b70429367e5b6882515260c9c4108a9b104e2a34408878f1b3e36e45828a7a9b3f1e3c54689f10b3e367c30b861b151e030c0ad8da717c636ee54a882d153136e66da83271b67007c0c285bb083636cc07f4db7905a2a526dacb6d1042369654d88991b352db619382a505da07545ec89c316da164c6d28a8d0b36167c53d89f1003e35fc0c280ff00c211a429684af0402105c6d9c37d0702027a6d2c5931386151405f806108ea18c42c34b6d9b4a2a3419382a505da07645498b6d14f61b9c19382a505da06ec0ec8a9317b202fc4e181d51b6601825b6cda5151a270c19382a505da07545ec80bf00c211d42a281d9152636d436b8add0db60a5c548867b089210d45b684c511222a3c41a8a9a9b6b0c9c15282ed03b22a4c6d28a8d138607545ec80bf00c206ec6d9cdb31536) (ReplayFast.packedGroup 6 0x81454c8835172a2a3a615c75b10ad2e260b883c71536082c4e18b8907fe20d4547882b10662a646158a9497132a4c54b8add02e20f1c54d878f0416081454c838317122a446fb885710b2270c3ec883304f62a54210813716052e260b883c71536270c1e183c5171201825fdc4c90cfa1eec3954b89938620cc4158835152a2a6454786790ec21324398885d044e2c9a461c01f095d104e264851c8417373c102c171078e2e220b8c20514f6230c549820b02e21bdc6d48a9685d311cc2d784a6840b0ba454d8dd504090ba610283831532104c5fd820a840b3694209820b02e21b5c4e18d911ade0a5c1458291040a2a5c3768a911b9a0ba26b7c9c302e2104c6d2820b083a36a454b86ed1522060c6b78da3153535be3e28d6e9b531ebc3d38d9d9bca2a6a6c8c9c308263694105841908360a2c6b78a9b02fa01843dd8de49adf1f0c40e806102b2220a673c6170cd92fee3dc8db685d319dc6fe8bfb0eca1c943b187bb05d20d525fdc6771bfa36745cb4b31803e03fa209c1710dae270c549841316620e041bf804515ba1b6c14b85351b562a42598c413152605c436b89c315ba1b6c14b8a911b221072209c17119ce2b72105c1710dae104c1058a7b11862a4c6ec8a9b0dee1bcc54b8a91052e20143b58d9a91871b9c0b8420b8826082c1c18a9911860a5c59848c384160e0c54c837f13860e04022841302e21b5c4618b319bba2cc2334c82317f5082e20981710dae270c105829705160a4454b8b311b920d443768a911ade08b2174c061021e0112105c41302e21b5c1748a3f1386106420e833313e236d454d86691b52060c54b86ed152219dc6f68c33008a20444118453184a2a3434e8b970156167c27484f50416194c2bb85d71bf519a636b8a9315ba1b6c6eb441382e219a414b8a970826379a6cec4530efd104e3348297152e05c43768a911bd61b5c6e4841305220a2c1a8822d0cee36ca598cadd02e119a60b8866914f61bdc6e3466996622a6c6ea8b31153636743348deb02e22a5c3768a910dae37e26fec4490d3937b66e48351049237b26fcc67708da1b3c0fc8df188922e5a687c823103519a60b88a970dda2a4420b8deb0cee1b5c6e489c306a60d4409588990cb2199c3348d0f1bf209246f8877e9bf7186c5474df99bda01146f8c45308da129a6f6c67703561a7a687cdc906a208a42368d0f098e14726f5cb31153605c46ce8adc966322444468a9716622a626b7c6771b920a4423683531ade1b3c3b181fd008a04ac20d4de78dee29ea6eecb891bb320744404dd7952220143b587591b75372640b8813186536d636b8881103a36a456e4d0f986601844098d0e9b6735bc619881110260d44393846d089210d26b7c67d0d3e07dc23686ce9abf114c3524b318f9e05c436b89c315ba1bb440e8a91110e19dc36681d71661343e0a983528a57057c1a941719b4a270c0b88a97052e14ac54c838317e61072677c5370ce12fce42b8bf310b12c7e3ae875f008905c658f8da5138605c44158a99070620cc54a89070306183c20e885b04f6247639a87d8920f2c0c42b44bd844e0d420b8c171163e36944e187850f1e1e245498a950cfa14ac54c8383097a083c0fe86cd1026215c42c835302622c0a25ec383138610740c18b030e5a216c1138d8a82e32c7c6d28dd9163e36944e18171097a09ec1488dfe897b2c7c6d28dd682e312f45138b1f1b4a270c3c48a9502e20a442958a990706362c20d885b03062c0a295c82b163d05c658f878f15261e2454a867d0f0a0ba451f82ff1b4a05c420c8d0f151a208c48344bd963e36941748a3f02e229ec4e1837d0832106c13d828b0522060c0be818500c201144f88cef1bce2a4c29587850f122a5448e84bd151a18c423d851c9a1b35bc0294ce9849208b258fca9b1b4a0ba451f817114f62c7c19989f10b4e370c546859d1976118430b8a93103a220a58fcda505d228fc0b88a7b19d2289c17f8dc3151a166c687827b05160a446e48dc3151a0fb44e18d5f0fbe1f6428f8735163e37f454c4b1f8e6a270c3a2873915222a54686817d00c22c7c31b88849a1b19e420d835b07020aac022818f1a1a2c7c31c867109e21a8a6afc33d0f0a37ec440881d1525343e4e18419083e0d6c0c282ab13e2008c0c780ab1bda084a686c6790e5613943514ce99b4a0ba40b889c306fa370457f841908362a440a9829705162a5c03081850c6e008c441881d1bee1c4c7004c1d847e0aaa60dc26304c20b421bbc08706ee0ab25c4c82b153522fe01b8943117d24762cd80ab06163822483c9c307022c8c1a28c1a91872014277880a877706ec05082d482e32e2419989f1065a289c1748a3f1b4a07941f6847f05ee247454d89070156167c169899312e227041dc83bb02e2167c2bb41718c3e014c46488c312a6256c47488b1003a035406b808702e1241e5c482f7065a289c1748a3f03ca0fb423f833313e2369448e8a9b151a241c5498473104616bc60e4b199abe0b52483ca8d03ca0fb41748a3f08fe2e2417b833313e20cb45138da5123a2a6c6748907152e0a5c38889c30a7220346868d9a920f2c640f283ed05d228fc23f8b8905ee0ccc4f8832d144e369448e8a9b1baa241c548870f1a1e36cc20e4d0f901e09ec1028d0e9b67270c0c18da39742366a483cd97039a241a686c3831816)))) (q (q (ReplayFast.packedGroup 6 0x182442c4f0b80263c2600785789e0f17e4314866e9e0b149401b89349e0710fc3a38e629e032e0c1cb89589d8319dc7604eff88723bf62f185509df716d477cc5f50a7e3a9a57dc5af15f53bde12e826103e53bd605a85769de707043574ef1884a158a777cec70ad53ac63808eb09ddb22d445d4eeb8cf21a8c34f87eb15e13ba62618ee78e621cac138822a9dcb20ec5664ee388aa3b7a770c07b0ad53b7e29e85ab0ac53b7629f85ff0acd3b2e765816e86270c4c6254edb88aa15a2722c35d1c893b6622d84349daf0d6c1564ecd9d9a175a76ac7590d392ee64138bb89da71bfc33b876b0d3d3b46291873b0fad30fe0dd8c3e9d9f3b1c2ee4ecd82be1772765c8bd11d13b260ed86d49d8f04b404d4ec58dee1f82761c8230b153b0638086689717209c05e8b8b1cad3afe3b0885c9d7b116c2484ebb83220aba645c7610d450d9e1b38c8a9d7322c400c84909d6f1d444ad4eb5935e0182759ce550d5d3ac633b8c0e9d5f02f441382ee9d5b17bc456893a9d5701d42bb4ba9800e00145d480d49d5311543524e59904e3962753c4550ac50d9615583651d4b06445874ea3889e158a750c5050ae93a7e41b8a369c0317fc42c853f1c020f8a74eca330f1e28ba74dca310f1228ca74cc08901b13a5e42c88570eee2c9a74ac43d091d3a4e38286689d2320dc5694e8f8cf21a7a746c8b503823a2e00d81f09a3f178468f4e8994f20e945274e85904e150c74285910c760182743c5b308e61632742c47b00c13a0e032806903e93a0612e826103d9395e4138e569cff10dc3514e7d810a155273dc43d0d2139e655d8789157139de539878914e939d61b38e73811a0ab2738c159083939be00b81f29ccf19dc3ac8e669cdb19e43b286a29cd7005c2494e698cee399e37f869e9ccb1d8463d4e63833e1a42700c397173a2d3470085dc87c7216442a83e30bb139863d386ca9cbf0c541b24e5d8eaa00dc4a64aeb904e2baa72dc9d113362c2a72cc53d0b5a395e05e858a9cab07140e08af49ca70d741564e518d421a7412981b09c9f0a1c1fa4e4d817a0bba1b2c36503360aaa0e9c1f503e606240e94e4b8ec2392c6c688549c971ddc33c885704a2392622786a29c8f10dc0c78b969c8b0a1c18683f49c870edc1694e418a82113c21a4e3f86b60aaa083c107161d2e7e71c86130c222c0c5cf4e3d93960182001c4430006247a71dc837107a2ad271cc85510b238de1cb8b029c6b23644634e33887e1542718ce3106360c445014e3194120c545114e2f9c5e0c2418a8a1e9c5f280c17f8a049abb0d746ae4e2d906e20d452c4225844a1cba715c6450c8e0182714c50d0a2e12ba713c3a506c60fd2712c82d1545388e04c83910589388618f801703e9387e55f86f51439387658f872a9c37017c2898e198e662e841154e178e0a1b2a70ac831105a297a709c5170a2610d2708c82f1c1f20b45574e0d87560edc51d4e0b959a1cfc55f4e0990662922700c15f022d37ae6f58ac90e7e2aea6ffca1d158e32945274dfd906220ac5324d4d8a8235326fdc451095137e622384a89bef19fc3654ded83660b2a012c06d004937ae39c87451571379e4fa80ab1485377e2b4813b0ac537764178dd7906229626eac2430e59373e212844b1b9b1cac5d087829b930b1c1628dc784a206ca6d2cc71028a34326aec30d19a5348e1d2830107e92f8e265843497431cac124873292bf09140d8495d874a0c0459a495b833a1a2a4acc8991741255e3768d2292a715146ae49498b2a31824a1c6d9180d24de1e08be2922f09946d2401b80ca006a00cc06500310076032801c8037003400d4019801a006200ec00d003900de48b80368007245c0014909922e242247ec91711f9014e4a18052924f250c49348eb928623aa45ec953117922b64a988ac9153254c454493392a624ca453c957114d23c64ab88f091b3255c46c48d192ae234245ac9571169243e4ae894891ff257449b48ef92ba23ba467c95d119d20fe4ad883e91eb256c48748d592b623fa465c95b11e923264ad88d4907f256441f48c192be20fa029c8cb00a522f64648052806f230401b48bb917600da456c8bd006d000e4568002915322a400148a7914e000a6e0c78f1bbd356e36e8c469693003c5a44af780222bda5f9c06f17e51b8e3718d5a972b225c5ca4c87861e321a6dac7871841365e36c8d96978320745e04da3904a368a6cac8251b2935fe1948d7e97b70a8c5ed4cbf904a32fa6d9c6df19c132e64448cb899230bdc64840b7801e02da5acc67d16b105be033816e8123001c048428980d20a220d3c009034d068e00481a2834b00240d240b5801e02d20e8c01103a1073e00881ce83a700440e9446580261192233c01308cd110e00584428883002c220452580d6149200dc0050035006600280188a4f01ac293401d800a0072047c007011d36960388da49b570cb46e04cb7911232da685c8211a1514ee039853a853701c414d429980e20a6214fc071053d061e0378186853b01c414e4da98b3e32ea6d2c2430539368e1528d949b23010c1d04d6f803e03f2294c52909512e261c18ca8841711ec36a42058ce219ac0c285bc82e3082c0b883c71536270c1e183c500c2081454c89c3106620d454a8a8f0cfa1eec264872b0e662c0c1a685470c0a1772105cb89041605c41e38a9b1386) (q (ReplayFast.packedGroup 6 0x427609d809ca12f0b1c1618139212d426e15182c321330e141c38044a12f09540225095915e2552849c81306a60d6409e82470089424627a813d0089423e845860f1b16302c846c38b10ad422e42c8855071a302a844cb0307362162843c5390b6a19aa842c7072107075c3664ca18e9e3282840c3d1110541fe53b8a631afa293283ec67d10260a841518e1909d2109421586cb0daa077469c907b8e0e1e0a83cc097058941de29c889b0ce9253600580090d211d4e188836f209a2ca441682ab203239cc11f8b0d09ba00dc4a68752a0eb026408c507385f20b42838c139013532e63c38a30988331043994cb1911632c262accb918a941be1428b0a86eb06841ba506d9306018c4b0832b066626cc4dd80b31f620aac4638af3114e065458d506b9e1e165c2dd89a718ba178483649cb8aa6178483589cb196301cc0378cb0a0d717847fb906b13bd0b6e16d89a720db022c648906b855a0d6c42c4b078c2e2c1a7c8cf910aa541a62dc80f6a0cf093414e5065825e045a831c7850da908be1178256a0c30914115505f872604dc42c505d8266107282dc2ff055541664458858a0af19f441286d4a0ab19f440e86d4a0a7208c36a50518c420ed4435504f91162152826c36f10952c3621f8b0ca09719f43d386cea09315e42818576a08f071474086ae9c7302a42bb814901a52c3e44c8e3883d71a2c0ce8193208e1f840f580d901aa048c0528b0ea08f411c09180d301b202940f588a70fb224c48195047806e22ec49a88a70a4a029427d8578a08b06740c98b0ea0870c9c1e08da298970c5c6258847062e022c8208555087e312c1578fb7034222b445d893b114e17cc05285c300f141060cc82aea07f0c9c175503d8156034a81dc657095140e633e87bd1f5140de30b857aa06b1ee4440503389fe1492818c889110140be445888086eb0dd4155502d82b6030a815c89710ad40a61b581a10561409e05082f4a04b0dbc1554c2998520efa811c0a90c3a15da140c281033a07b2810c0bf05e93f8e0ef82751fc5407e2f28550a03b17e442a501b8c3615da80cc8430aa1405e444888292cb20844b250158f561caa809c1d91b2a403410950118bae146c395500f8f7e1904443500d84d20a72805c8870fd6220a5ecc329017a2f62804c0bd0b622f32803c3d7110d40160c38672a00706ec17a500191ee073a7fec25f1ff93ffe0c482aa9ffb096c1fa4c8b8cf2322a293c493091e13ec2934ffb8e8a31927fcc38905913fde2f285529feb0be461e4ff386d60aac7f8c23707e93fbe04280789fdb16b429e85689fd71c1c3664fe985f2326a7f3c22906b13f9647881a49fc709b43964fe184ee0fa2752c22d06ad31f617c8c7c8337066c7524e7386da39ca7efc61f1fbb11742ba4c8f85f20e946474fdb86de312a682c7451095168e2d18d049fb310ec26b848a9faf17fc7eac53f0ad53f4e1bc890b915a242a7e8cb490aed3f3e49284669f9b204443f4fcb88c61ab2793c6f11e4d3f261be83509f8f09ac14d4fc5862e312a5cdc88d17353f0e3ca861f10d53f062cb85529f7f2264654412187f604841fa4fbd911621fa7ddc4d509ae15427dccfb707ee048c08f85529f6f04a409285529f6b222c4414fb3811a154a7d8c27f18361f627d7c813078e224c31688829f5b07541e482ea9f572c6c0a78af29ad306846b44fa984521cb27d3c3b105a13e962a782ae9d271e9c7494fa3830a107a7d0c18508413e7e0b2815f06a93e7631b8b4a9f37058407a4f99852e08727cbc6cb0da21ecc0ee4f95850e07b27afc813103218cc7af4d23850e348a7c9c59919753e4659481a103323e3e0468f8d887e2c3a7c5c7bb1c313e260ae83e09f0f061c329815711053e163a8837110953c562d48f149f0706843454f818eca1d8c0224781808200fc3c04f7f88c21bae37586b29efb11842ce4f7b88c62bd27bcc399073601125b1c85710aa0e641cd8b629873215c42a869f027a30e21f8c3f101a53dde1c5838d1b1a011427988549eeb044c2ee4f738b322b927b8c13106ad3dbe0cf8a1c9edb0d4c12383589ed72fb41ab826f19d13da60d6869e9ecf0a1c37c87de9ecb0b4c7aa83af1a1905660ac81869ec70f5c1a84f61835a1d943b182c3058e04e40224b0d83322c32730c67d1cc13d5e0098b1b1ead3d7e5cd85869ebb0cbc60c4f5b8f86221a7acc15b01813d5e281815115e53d56169825f05a93d4e03e82ac9ea31c3c00f84ac9e9f1a5c34c84f69c33205c70c4f4d8f4e1b32669c31519a53d2e21b85629e9301ac032849313793d1e0cf86f50d153d1629b86749e870a544044f138c523c4a11ac89510b1088630485f51565062e0c582350441284e3768a129e83022c06a4f3f810a229a79ec52309c13cee3a287e09e731d143eb4ef58a461f5a2a6c0850a9a3bd279bc5970ae93cd637c81f29e6709fc1fa4f31861e312a797c53f0bea159a796c8cd0c453cae30788589e5319bc33a850d0a753c9e0cf855c91d706940b788eb11e53c4649685249c7338e43078f109e4b18d431880609e4710dc6514f21801a00444cc819f03e13c7e03580690fbd3c76037807316ea19c25e2c77517893c6e741819f13993c6621c848a9e1f3c3c037807305b619d278bc6091e2b14f42b34f138bf2150c1f14f119c72241c1ca8d8a9e1f01bc03986729e1b) (ReplayFast.packedGroup 6 0x276c340895699ff1cd43e9885d06b60fd215ec429057933ee39a8ed710b9339e17a820305dd2dce3ad8b72857b34944ef867b1a5a20542b589cf0ac61a0415e4b85970a278a664c73f0d1532f66838cf698d7015c02a80590bca18b471e4c078b3631825c2c8331a392bd630b8c6091af01ec06c43bb938e18cc78e434f8f0a1ee43ec873913ad0afe0de89e311ae277c2b782cd05060eec1f6833513560bdc0de89e300e601bc02b805500b23c3c44789db050e389c4db82bf0cda0b76316882f1c790afe3538d410cee33ec1a7884d05ba0afc34f43bb8ade0b3414182f7037a278c02b805500b20cc41998eb513760eec1b789df11af222c78743bb80e201bc036905b055a063c03d8217077603da462c36f05590a0e037806d00aa42fa13ec45b037f165c2bc41bd980e274c0de85970b36270c4df81bf1a8242d20e9c07100da0764195821a837f1c045c241bd918a1b5c66480a1180e274c6358703135632f40df86ff13b634fc4df898300de01b4031805700aa258402c827d00f601d407b89a70152005c7ef88d711f22bd44538eb5037a021c0458d0d03a6270c14190bb0ada31c421b85231cd52ece1528d4c91af34fc4df8c0713a6231463586ff13b61b5c66480a10e0626ac65e827d217a3f7c036806f00f603dc4d38017015201d44c18063118e06f446b427d99ce231436b8cc90142301c4e98c6b0e0626ac65e81bf0dfe276c69f89bf130601bc036805700aa00e44b080591066275c13e8af51d6a3aec45380a5055a269c41a882b06b603dc71e89df013e17fc75f4af591f2274c4d988250142260c4b08cff134e029400b88a7037a074c14389bb17660f0466e427d9a7e26fc60389d3118a31ac37f89db1fbe1b5c66480a10e0626ac65e81bf1366260c0318af511ae3aec4d78cff134e02a400b88c7037b09f40de81f299ff01bc036832501f92bd6050898300de01b403180a5015e269c46380fd0f2e0ca443583b31375235e66480a1180e274c4628c6b0e0626ac65e898312c2228c46b8af4997b01bc0368cbc95eb34fc4df8c0713a6231463586ff13b63f7c0df870313561b5c664898300c62bd40548017118e1e5c13e886b04be07ca57ac9b3014201bc03689a7016a03f40a68145065233fc4dd41bf980e274c4628c6b0dfe276c38189ab1992028469f89bf130601bc036806312c202ac05980b1134e03f407b807b037e35147ef83b915e9351666480a100da01bc05589a701ee01ec673cce70bc242ec2a989c2837f0c240df43b987721e5c43541bf80ae015402c81bf1f4e26ec1978ebb1d6931ae63588c50dae332469f89bf180e273c6a090c3014201bc036843d0aaa351403d89af01ee269c05589b3054220ac41b8b6113be26dc0c78ff898d7301c63589d2918b301c4e988c518d719f463d48c59a7e26fc60389d3199202844628c6b139e35043798ce72182430e4e189cf00ae015402c8835105620dc4198e3d13be26dc4eb853f0ac610dc34484250e6a1774398834910b94306050898300de01b40318961087a15d42a8855508b601ec0938eab01ee269c05580cd1366124c41284d70da206ec0ec89ab208a07c2635ccc11cca34fc60389d319920284462805700aa016434e869f086e063c8608eb51a8a270c861807b0ac231aa861c05700aa016476e90b89a8b01bc036855500f6022c6a250c18d3e063c34e8437014223144df806f00da3da44d586fd089e270c2aa842300f603dc4d380ab002e26cc0f8882503761b42462c06f00da231285fc0c701f91b4e40786d29993015c02a80590aee406c66450bb8bea0ad2856c31f002e035277cc3151a953ace412881a9a7f301c7598d4119ce15dc6038eb31a7e3be265ec2f7063e32f269fc0a113a61c244d586d71a82339c4e7807300de01b485689a701ee42ec21b8d3ea17701ec02b805500b215544e1809719be3ad2856c9d30e0a276c38489ab0dae350467389cf130601cc036806312c202945be84a9086e111c4e185510aaa049c344868d0e8e411277ccc071d663504673807300da2df42574ce780e601bc6734eb3980e274c039806d0e022e1425784b11386116c21b807300de15d430b866d1a8f17842a848c585ee03f446289a6980f260c039806d00c6258485f90bd1df242ec63089bf180e270c661857508b6118c66284af086e1c3c38585551356276c755878f10d605347594c079a8e1c2c22a89db198a301a77cc8610ade01cc037805500b2165c2cd89c3137e42b44e78ef90c920ad433650bf80e601b436b86e7216226fa85ec05500ae016430d8cc99c7a01bc30b8073199219b285dc9cf215b42b478750b9906a38f285ac56f0b2e166c4e190b5137d42de04b8566a16b218402c805500de01cc33686490a7e42ce2238562a15b1b6c8568cc0a16312bc857c423096142b685789bb00e601bc0368d2d112a19b44ed86170f1e365c4a1886b08b6118466283b1137e10dc257868d031242b2857c899198142b63538683130601cc03780631a5a225433689db0e2a185c3c78d9712860794435905108c60ecc02988fb039d42ae3b1844d0e56146421a4aff878242a40968afea1530c8416250a7852e201283dc70320f542961c490a385460d4281ac81d20693a2e16a80b101560b440a686af08c2306c7bd8d0d032622c474550a190ce189284fc5a11965))) (q (q (ReplayFast.packedGroup 6 0x15402c82b3007a120a159c03b13c63994475403d9a5a00ec42c89e3007a021e4d7838919b900f64e7807300de34b4338803b00b201542b7864910b20d6c2df89e311d61cd4787803d138616dc2da853f134e26fc379868b1ea6164c39a884113062584159819903421c743ad88a713b624ac7ef84b7055a24e44e1806312c201ec043856b117617c421b8f3c807b01cc0378d2d0ce2185c78785930aee21641ad88eb0e6a31942c9898300c625844df85bb134e02940458c5d0aaa0ac48208b0d033e228c09188b3003a036201dcd2d10b20eec696807300de19c447587351e1e0af45c2881d007a00ec17b8b67189e32444d989bb135e0c6c15089ab103607646ca887d085a1b5201dc9cf18aa185c2c9857508b634a440e82bd00ae00ec81a87b920aa06ec16d83d705c608ac62042db87460b444d9403d91d60eec02c8d2d196201cc03786711e1e0af401e8761099a0b6c5838e4086cb1c0c57442db91d61d844eb876b13b62e141dd805500ae01646968cb11c7a01cc03786710c661cd430b8f0f0b26270c16d85bb137e01bc0368cc30aea02841b282f716ce313c64880f5136626ec4d782c110bd0d9622e80a116d620741ad898300de01b4031805700aa258402c8cb71d6a272c03d8085011a03d425a906d13560d944db838313760a1c65544b59f7612d42f1843909c132de40e835b00e201b41c989bb19560a1c4d58703035a0cc410e4cab99d60fd216dc9c3103a0d6c30b8593057a01cc03689a70b7a0b6c5b78701135e0e4c4dd8cc3197615d44d9845b09561b4421b81d90aaa26ac0658c7b850e0ff25c2c8eb00aa015c02c8d2d196238f45c28ccf139d2e164e983bb1a5a01cc03786710c2e3c3c2c98d4513a60eec696807300de19c430b8f0f0b262e142dd8d48970b270c4e986831a620eec696807300de19c431988eb0e6a185c787859300da269c2de906b135e1a243458cbb0aea10dc0c782b31366116c65b82a109561c541918d8291d734b442a48698daa1b2c101871a8d8b34b442e43f39a5a06f430b89e307e6270c29f85d7099631ea2a6c3b1166d0fce0de889913c6276c63d8d2d1376278c75f835b07e626cc18283b107ea0fdc142828702920c141ad868300ae015402c8837136e0e247d38eb51ffe3f141558e7311d50fce4dd89e319ba34b475f835b0ec21c74341806f00e6185c33685931082260c031805700aa01641c48eb5062232ac7e289a70b6216ec4e389bf0c42187c2a686b907460ecc5798d0d121e23941f983fd050e26ac1958da317190fce1f9816f0fb200c401987568d73260c03183f507ee3ee413f8eca8a9b187c310898300c621a43cb83f71f723b2a0dec8991376278c696805700aa016436289cf170a0ecc1d883ab076a26cc4db883313ae1d8475f835b07123ad41888d9f0d72270c06482bd1306018c02b805500b220d415682ab1c7a063c3518437037a164c2d885bb0aa2271c4df854d1fbe38d20dec07300de06f433646b980e601bc02b805500b216dc35c4d9f9066275c02b805500b2269c7e289c3106a0ab471e807b0a7e159c78a89c71766274c2c98d458b6a3522655c2bd0dae1b8437b86f90d3e274c4df89ab031e3ac40e982b11386022c4d34c6d8df232d25c2c9e30d8a273c15e805700aa0164419886b13ae20d43c287611a3238f20dec629037a271a362c8991376276c02b805500b21bb436285930ca22e144d9830507620ee443588350f1e1e541698fa71c7a274c0508c6d134e02ac4e385af0b52150c41189bf1386164421e8c6508b61f442454c6d9306018c4b085b10b7616dc4e389bf138602cc0588cad15e606244514b8593b61bb436285930ca21a0c44c89bb1306018c1668b85138e31b41d983b5195603242dd85b7137e270c7ef8cc3087a231c2aa88d91d5602d2655c9bb075626dc4e3883313ae32ac4df85bd1766274c692c46112852ece4128bb2995720cc4eb85b51386330c05089bb075626dc1d18d2d00ae015402c883510ca38f465588111a3b132c2eb4cab93760a9469686ed05ea0bbc0dd86af13a607644d5833b196a329e1c48ca698db164c4ed82bd10d61e143c785750aee274c22d88250d961b540dd81d913561c6c18d82870b760fec0f980cf134d2e163628899137634b42d885af0b52269c4df89c3063a2e144358cff18c92e1641382bd00ae015402c83ab136e0a9441a8d9f1c791b16696807300de015c02a80590d7319b40de8483938e18a485c42bd857a270c33d89cf0d7226fc21e84290d8a120c5c289d30cfa275c69289df1a5a32ac4ed86890e6a31b2655c2bd138619ec4e786b9137e2e144e9867d18ee275a35cc6c5170a274c214807300da12c435c84a88d8b2e144e9867d0cf6273c15982bd0852270c69289df00e601c40368cad137e32ac34586d70dda12ac4ed86c5112a202a655cb8513a619f44eb8d2513be19ec6968cab139d2e1633d89cf057a270c6a28d1d1a4a277c69685af137e319439a904f1709351668e8d450c662e126a2cd2513be34b4039806f0cd9350626f85509a3b19ec4e786db057a270c4c1806312c2271c2cb8b7f1a3a26fc5b08c65087a1184630823f0aa2155435686b30af23f6409382611f553476217867b139e10a4039806d0952347433d89cf0db634944ef8d2d112a215439a875b1a5134fe11d83f49a3b) (ReplayFast.packedGroup 6 0x223c44989db1376120c2f882830bc217b42f285eb18d619b42dd89bf0dee0afc4e9881d00c6330c2bc904908b6074c0a8814905c20a1c4d583f90da21b5438184b7991a273a1fcc1bb03b226cc1a7c30505ad0b8640e834f07f20fec4c1888683a72074430803b13be12dc312834f127e221c1d1892a80c70afc4e9881d00e2120c01d89df056a17c444789db00de0a0c2f0807318d619b42dd89bf0bca17ac2f688931376218406482bd00c625840e987850d8a221c1d182e1096e24ac49f86250aea116c3658939115a23a40b783f907f6260e1b18305136e0f5c4d9493986e21d3463283f5139e0c6c38189aa925700ec4ef806312c22394638816f06e20fe225bc98300c62584171c27f20dd0b8605989391365074e15f89d3103a01c4241803b13be0ad42f8888f13b601bc14185e100e631ac33685bb137e1bdc2f285eb0bda224c4dd886101920af4031896105ba31c445d88ad127e22d447482e10aea116c22e82e3016605340a289b3096e0a1c4d581d30e0607644e78c8d0da912de3ec884907f10b8e40e803b13be260c031816f1a1a09fc1a787d9110e21241d183f885c31bdc0a785730c4a14842488f6700310b763a682850fb10afe03884830076277c15a85f1111e276c03782830bc201cc635866d0b7626fc37b85e510c211846308579029e1ab44c180630d8a1e4c466428380e20ad42f88483112626ec44789db0076277c25b843705ba0a0c17189d285070a0c4d982bf1356074c38487031a9e26fa15fc283136601bc03686f9050e154c03d80f701fe20b41a780a105c2275c2bc845b20a90a0e2b7806f00da015c16682bf0506154c03d882d01ee275c05087b90af2116c82a820303b90b7615a85f1096e10dc0388483112626ec44789db019200ec4ef806312c219442dd89bf105a10e421e89d7139e154c41882dd136e274c40e87b9110e0e8c1eb89b3060a3ee449589ab050e0fd41fd836f06e222ec45688d111d2255e047816f02923aaa495c2bd00ae015402c87031a721b347fa8eb48be3271c2d883ba896f1544241c5930b2e0eea16ec2b5086e0b7417183bb80e601bc4e38b750c6619b2171c06f00da165c66285530af201ec05080f685bb01c444789db0dc20ad44c1806f00da018c4b085930b6216ec4e389bf08c215d42bc85530142053c03a807b01ea2dfc3598e5515ee26ac19589b280e30ad4064803b13be260c037806d00c6258478783bb0b2616ec4df82e300e2276c37b882d1a76275c21b843d139e154c03d82dd13a6118463085790c2e02840a7807512ae03d44d984830f0a1ad432581c715ee2c542908eb889070bdc4ed861712ae26cc4e989bf0dee0af44c1806312c222141d184830e6a00f469744838d3a1a8c106871885bb00ec4ef805700aa016440e87b905ba21fa038c2e3056a3c3c2dd89bf0b26120c03889d30dfe32cc4e74071856a3c3c2dd89bf0076277c25b807085c700ec4ef807300de1784635867080e301c403988090e6a356c17189ce896f0ad478785bb137e0eec23084830dae32ba241c3bb056a3c3c2dd89bf00e601c4631880a856b00ec4ef84b7010e278c495861700e601bc33882b512ae26cc24189a70b3216fc18585f092af20844ab492b810e278c25b8483134e166401d89df197626cc410892b12af220c49cc3d71a0524ae04389e300763422475c5471035233645789450c49217e1938d948d8b141c75045f19306018c36244b78906269c2cc803b13be260c031805700aa016425b8e3d105620c441689e3136e275c447862d112626ec18e8fdb135e0a8c27085f113661b160558cbb1eaa2cdc82481510d73233485045f193b615bc02a8821110e1e143dc89d30dc21abc0dd80c305e913861d183d7166e26ca00bc6fb002e0c645d844b78076345225ac4370d39120e5ba89c70076277c02b805500b220bc4168e3d13ae18a42a18d1c87e700dc4a242e38eb2314a16dc36f1f890ace40c8c5a837b26ec4498cf6810f00ec660403d89fa141c3eb403b80e601bc696803b112a222c0de89e30c2e19b401e89c70b6216a44d389c30566273c732808710b90ace01d88951116278c0378d2d00e606f430b866d007a271c2d889a70b5e26fc2d489c303d61b14043c35b1f8a021a0f5c73518c900f60378d2d00e600ec4458895037a185c33689e313b6015c02a80590c3638f41f989cf12ae00f44e1853f1a3900f601d806f1a5a01cc4458895037a185c336859300aa015c02c89e313b6187c3108899137600f4362835b106e26dc1c48eb5062207ac06488670d7107ae01d805900ae015444589e3007a1b1441b89b707123ad41ad8fc5134d00f60f5803b00de34b4039888b112a06f430b866d13b6278c02a805700b2186c71e83f3139e1cd44278c6f0b76269c2a485930dda255c4c1806312c21a2c0c7803d192e0acc2a941eb8076222c44a81bd13b6278c02a805700b2186c71e83f3139e1cd4376868b007622644dd806f1a5a01cc4458895037a185c33689db13c6015402b80590c3638f41f989cf0e6a213c63785bb134e0c7423f85930dda255c4c1806312c2063c01e85550aa610fc0f589ab0a9a26cc19182b398963ad201ec07b011626bc16488191a3900ee78788eb0076278c01e8b6f134e16ec2db89bf13861cd46328e65139d00f601d89e300e601bc696867100ae)) (q (ReplayFast.packedGroup 6 0x3a12700c0391c01392e01c8e4a9c3b00e470e4e2b807238aa6c6c0391b191dee01c877a9b1700e46c54d998072366258fc039163d35b601c8d6c986b00e461a4b9980722e62605c03918152ef601c8bbc970300e45c04959807225625cec03917392e5601c8b94964f00e45934b5d80722d725a8c03916a12d7e01c8b5e804300e401040238072008a5a9c03916a5011601c8044964700e45914b0380722c0a592c039164943ce15582af0d1a049426e88baa1e31b6c0d0868b04820aaa877c7050f6243b623886cea1d72acc874c83515a5332e36d86888c030cac66545fd807218042fe804498f3166c63c50e784a206da872c53d054a207c5e186330b5202fc44385870a32018485c827106b204bc08c50e386563932870c30f1ea5437e4478dc2a1bb220465882f4a1b713cc27a856aa1b300e40d68f690d4213cc84b50d795a20ec453a50d5901e20447ec50d38cde19cc276853a9a6318cc6e18d3304ee0f8469881570b1e126433950d1807218cc6e18d3307b62d4c060858ea13300e484c50cf84aa094c1654ded81260cbc6f650cd919e239a865c82f1421432601c8b030e59431e2c385910b660302862c0390a8e011459384bf0bad32f601c882505e21b4465e86cca18706b416350c18a2a42f62a185df0b3a175c85dc1311ec542e61ec835104e2221a295c1650a5542d6409881721571b446fb827503b930ee01c8607187542861d8886aa12b151c842d06f15a620bc55a506f905620d4559506d959e20ac5684ff580723f6c7fa83991b1541ae804872ea0ab203c43d872aa08b0e94812c3051a5d4026137822a9feb00e47ed860f120d3f6e01c908910a93f6601c84551d4e1a743508ddf09ea094c02246eb838e1baa7e9c6a50962007c0d84fad898e08b27d5c039098601142fd81110bb12dee3848b7a9ef71f144434f6382b6045a79ec833146d3c7609981869e2f20d451b4d518b421bcc6a84f0f8e021b32781c11306ad3bae113872c9dc311bc2c34cb38e2232ca75dc30b143d3ae641c8a309d6f20f45104eb58f26318a750c08300f13a1e0e381cb034539ae1b8828507e901561b98055109539966388fb11a19396e0c286729cab20b45184e418c6e38d63da887e9c431c444064e1b803e12a26e7c2950841367e41b8a209ad720cc51843b782ca19c216cc3b705b135664158a368caf00e432b8183163e20226a7c51713c5352612883508dbb118436e86ac9a8b296c0cf8a069a6305841f04d2d8bbe175c09881169a5329843a28a5a9a2b00e44418cbd10fd342636e86d9150d32e65198cb9145d341e0ea82ec9a07007c07d4cf782720e82675c3dd198933763228ccf8f7e21fa662c7c11101330613b87c6997b05845a94cb7803e0872659c01f043532c613a8060992f02fc2c54c918e8a36ca62ac68118a90ace29e82b28a9b0c0c2a642fd85fa2cda646c6d91bdd31be3a18f828da700e409680448d9f1b4c3674c6b80124112586c009161931a63748cd498c7004c7bd4c5d8eb23baa62dc0111ca9315625c90aa857f10a415f4c5392f2396a2ccc5992045313e1868d6a98971bc4781495b8dbe256a620c51b1c352ffe37e8e2097f31b7c75b4bf7903e2ffa5d8c7b321092e364118e86970b1ee482a4b75904e40225b7c3271f592dae2d48f1696cf0a947b14b0784da08aa347c68f00c12ba601c87c316ba278c3684061807201824f1c03917f1277e00d81f493b70c841e682ec93af0edc16849d385f20aaa4e7c3b11397071c83949c786b6416a4e1c81f0a7a206a4dfc07d055d26ee1889024936f208415283d705d926ce1508827017a0c9417849af83621a8a4d5c097134f0cc4163498386b6212a4b0c81d103524e61d89072921708f411c81ec86f7242c1bd492b97ee12a245cc0bd181117c603d82ca8b3b150c45c455d866216e404b8b3089c31ea444883c7110102260448552896f1e4c14443f9911a2f82170d0950f490af639b87d6856b0f345f342838dda15720e9c4dd1fa506f611e868a810f0a94039c543104e206a037c74918e101b63c48d9280c71d6c42a405983a200ee0c4868a8073074c01d89df00de0a0c0398063138600e44df85b51a0e19b201cc03b13be00e4681405582460fda01cc2b500aa021c4f1888f00b2276c37b806d007220745c6406d80c615044e1403980c6270c17085b7134e0ad432881bd010e278c036888f13b61bdc02c805505060af401c881b0546138404d88870ad62c1422784b713a50b8604389e3056a223c1418063138601cc037866d07f221cc4eb854105c101b603189c300de01b417b831d0622269c4d785b719f90fe601d8c6880ab00ec4ef8c5300aa0ad401d89df111e33da1ddc94f18e1015e4138d5880ab018c4e187850a8206f41f683f913c6015402b405980c6270c4e385a90775015e15e80571036207c4e34057856a0a0c03189c3057a01cc037881b165e208443789d3136619b423085b70b3a269a02ac03b13be0fb4141806313860af402b805500b2206415282a313663ad456b836f057e120e77082ac87f30ad401d8861113906f615a803b037a277a170c28300c6270c01d82bd0ac60afe2278dce856b0a0c01d89df00e601bc65e86708507018c85d89c283a7021c4f140638076277c0318cf680e317ac21c855080c70ad4064803b13be0af4039806f00e2) (ReplayFast.packedGroup 6 0x496403085470bae10a4620525984ee08948355257959a2a2c5688ac71b6a2aa292aca6510622b4a929d1eb15a549462cd859714f549369268a9a9d373a6c51b4e919d22298a927c83714ad4936545859515512ea65458aa918c22b1a4b1cba912c5492e52b8da913d549264198a72a48f017c1f05245884a175a7bfc1c71efd490e15082c69a8b3514510523f8b5248fa920ca4f05fe28da91fc8270b9211d4030523d9062298291bca5f14b63254530522b86620b128ecd22b084a48dc91e91d9242a18ac0305237a47a48dc90f523da45610941ec85470bba0d0c42e921ea47739cc72e523985422bba91bc425242a018491ac6410a8e175a919c897101148ae2128547241a175c915922ea46304bc7b1522f9dca48b641b883314bd3b967728a64a45721dc42a5229950a168454a5227893e13ac22c52259c2a475a6f5cdeb157a2b2c39b8acea4472afc5668c9515a148864198ab8a43f47b48f4521d94aa3f144f5521b84ee09bc3965219943a28dc18a8a1d158e2cd45275217913620228ded1bd153548560b2815d0bb5484e0968116a42312842b3520f8a86209c2c3520d9c2a298c41d8acaa4171e1c8a65209959e2b2c50d8a4d158a481e3c38c68a40b2a5c5198ae513f9480e2a18b42a4032e7442e51ffa24e47f619082c2a3f737f441b8a62892b128424a8586a3f319042ed51f7833e285a8f3c82b23cd47d61979078a3e7223c3354cdf99be28da8f8c82b158947be3468abc8e831d0455c4cdf943a337c55f4cf9957a2b1450d8cf9146947b641591eb905a2b328f4cad323cf20cc56551e5959e2b2c1418abca3c70b0c1648331013947865488a95192a2a5a8efcf271419477654f8aa5192a2a8a8edc9fb192a27da8ecc5db068621728ebcacf154e2a245628db5159547565178a29146628c46da8a249cab395451a4bfd903a2ff28e9cacf1596325455e51d1946628c464a8a2ca39f0e3402251cd904616328e5caf705a13c0e84c8f02a39305840ad8358a38f056c06351c5958a179455651c39136396a8e0c6db0d5d46fe3858c0ea37b165c8ddc629155134762a38d1ca37306b419682caa36f1e1c795c6e10d59256644c8f2b12b146d631880609e8b226c7a251b389d613c433a51b185160f2420f51af852e1c1c10d4ff987321dcc42b4e8b85463fe25bbc1c70d5e141474582d505a2306c232814d16ed46b629f84250bb946ae2ff853f1d2e21545e2812f027217748d4c4250ad5469e404880304ca090c38682989c9b01148938e4c96b714e45ad51a58b6a46428d1c6770d961b5438181dca34310dc69c519f8a8216b485b519d83520b2a8cdcb430b1611ec05d8060a33324541df4fed812e3fb28cbc6d50d9e19dc38d41078cee1c0c3664105820a041a727c31b1c9d44ee239913aa32b20c451c4ce18dea1cfc67051038cee440a8c9c3df0c72221a8c8c6770e023f628c7c633231e46444438f7b22ea11e4898519187ba0f7c43a84790cfe45ec17386d4a31f2fdc8c6d189110540c605e85b10b1e370c69983df16a53b863db90308b5716ac770518b83aa0bd28c4c3dd230f0f7c030518583aa0baa070c56b01c2158a8c0c6512301460e384846d15f945e61959178a30319342b1517f8e1243b28bec6371f7945ee0308475226143b63e190eca2f30f7c8bbc0b905d53fae3d78feaa2eb02fc89951738b4a16844f7502187be40828b8c36f07ed45be195802501ed45b623d916b87a60f5403043658cee0d928b4c4790da9459e1e08352a2cb3b5c42d5163973a216a8b0c2691011457e39b8d92a2bb059428d915b84ee018274cc16d1d31456621b8c94a2af0f2c1e48060a2ab1ef43dd8060a2a723c445d515189963b9a8a7c2a1064636528a6c7391969452e09a8186a2930a841918dcaa28f1ce43ec514585420c8c6835143808a115c2b15141808204cc29d866ca27f20b4542513d84960a6a89dc7090d9d44e62db8c3b0acd44de0ed913587ba0bb2899c7c30f8a0182898ce2b225f15142c8512d88de163a7d5c62f1f552efe1998bbe9e333eec78c512b9af22204894c7b500c1393604982c49b97076441282f08b1f372c2c74c518b760a8441389b3017a39346bf8c5113c51ffe3ff87f304ad449e1c8838f0089448e89185d8a24b14fc61b91238bae044c2618044a24320543998ba1160d12f61c584bca0b3182482c511f9116370a88ec3230542425a51dca3b13da0c144f44a3b863a0c2c51d511b93f60c7453941598cea05643355119907620e452c511790ae21543088f78a22b2f8412984f50ef9444e42c88550ee23de2888c609209d443e554910d90662a8a885c7c5110144265e2885ca20f0d5c0ae8118a20b0e041bf8044a2071c04347510190ba43fe1c690fd8716011287dc85910aa0e345e250f98716363287bc839154543d6444908a99cb0b0c67282c8a11f22548474f5b902218dc7ad4d3f848234fa7f8c23d1fe138de1a69008807300e471b509180724242849c0392125425e01c9096a13700e484d508980724222847c039211d422e01c908a973700e45cd4b0f80722c3a5b1c03916c53dde01c8f769ef300e47bc4f2580723c925e2c03917893e0601c8f80920f00e44834b9f80722e7a780c0391e013d7e01c8f5e9e2700e47894f6180723d8261cc03918710f8e01c83e29d2f00e474b4e858072))))) (q (q (q (ReplayFast.packedGroup 6 0x1ed444287fd0a394cbe1238730a65b44141aa45cb841e17e42e5531785424a022e5c5cb262d4cae2fa820e8b9710a410785cb25964c86315862f00c14ae6151881aa3c30d441328418841f10942a3820f0bad1ffe12b87ff100219c2107c4250a8e083c99585dd1d9a419442e510b903a442a764c8251d912ea65278cbb1401083e316932b069610a421290112642151c2ee8113265a11145d4885d06920d1c1ad843721fa478460a809f1d9a18ac314820f00c1476e41989f3a14229ca107c7130e36075c60a885510364a7c32886590d76474413c820f04223f1407f89f323b52ea621285470bba044c995932d182a10a480884370dae2ea4383885d06b6337c2a3929f10664c9287ec85d089643f25d4c4250852404499084450896185c31492b910662ea2990c4250a8e1774089932126554cb62269320a65718b421284292022487a994d09906a14ae65428ac1154648a46304ae195c20c141848a08a49b143428d8808a023151c7669011259601825d4d24d17514a8e14c8808a40b208495c51dba38e474407b920525463f148ed532394624c8c54a532794920ec45395321a6420112992cab91462285c524819f20b54c8e7e289faa6430e2c42e51efa3de286a86bd0d714954c7e44d8204a63b29c41d88a46a63738945535319950a2b045828aa298f72b245398c7b142d47d6151837d23e94c5e316921ea62b20ac55e5313822a18bc2ed53118b2e1552987c82d158147ce31691f2a61b1cac96587caa617076c17653098f1e1ad2983ca65158e287453c895d149d4c1640c85dd1d9a045a981c83114aa499452b53018a86295a97fc9f30b4e167c53e52fd8b6e42da97dc12307f94be608b85daa5ef150c31485d6a5eb01ec16452f395a22b345638a1d240e293a744ce8914c94bc64088ecca5db058c97652ef87622942976c15b0bb54bae41b8a54a5d320dc4158a62a5cf02542b352e5812a44e2808c4c920214b8e51b831114f14b86150832305854b7e126839ea46318a42a185d92462163a96ec4c90c56175a96dc023066e084a96cceab011d08ee3ef823b0fad49b69368a8d0b3e27c296bcaa7160a2a2296aca3d1496291c5248db514814b4e3d48884a5a3389c4da505d8272417290ed21d1441454e8a981a2a59f15540938550a497372441b8aa91536293c7c98a009b93492c51c433986723722951d2a3152148de91b9222a59b29145248c9514954b2e39582710e6127a617f831713d14b2641b8a5aa58f4b0c3c792c5906e2982961c83714b94b063a28ccaa57f016c3e552bba576212a95ec83114b94aee4188d289ba720746e952b980c24ade0ea82ed256b0bd419580c2a56706a416152b18c521722957c2c5041a0b2291bc837246d4ab652883b1147147666fe91d8a557175c94d85dca5532a9c5628c6115113b768d68edd2537057c90949f393e6166c4f7518b904e462a93cca89158a2c14553526f8942127c335526794c60eac53b51ef833e28d28ecca631436293453b8309074a49e28eac88924193106620878f0f122b02620cac30f322b221a5d1d90bf247bc22784490d3231042a3926724de10a4211842523b213c495485fb008a0d2c90f466184de09a412b434b8bf6151c2f083d907ae0f1c94d80610bbe0d341a1834b04ae206c4b0829f042221ec40f91e30a3a031c8ea809f0cb6198407b91d7105a2a5466889faa553310421284230a8e499c93792a9243d3a961e982a51d494aa61ec9299254f14c403051ef9882499c8ec85f523dd499e21484250a8e1cc490d8af1069a177c0b29266a3df47642fc91eea547325454a51dda3c249948ee51efa3b213c422c84a123de108c2f084372546487a952c8230b0d4a8e36b92031bd61a245489265153d4a6e1ec864100c147be21484251882476494d85fd253a47ba950ca4505fe28b28f7d1d9253617fc21b8c41084a108c2fe84470a8e49bc8f7921ea53f0a9475951ef8a8e1b5c1ec83c72532018440087fd0a1a2ff42ef8717069a0d0c12b818f035247bc3468a6f137628b294ec2270e614a6e94d85f923b14a6e62084250846489c94c85472536177c1a68b13243d4a6e62084250846489c94c842902ca487c90d8af10f56018294cc3d907b6018432087b50a39345e55f8ad11a2e2b4a937c16524dd4a5e31e920316a634ca209c6410f7e104a901c63d2405496e151925aa52b2aa4949c82b154d4a46593838b1d2d4a3e3c38cb4a51b0594030528b90622952931c54724c54a261848b34a50f20845da52638996498a942c5fb00894a0e52a883715354a0616482c3064a027293fc13b027a0b22939c05d24e549f619192428813449c8dc4407880e102433951ff854247fa936c5a50b2e27ca935c3250585396e4498e5aa4b30c949214c41a4da476493585cb24b205942148c40a4f737f4748526ba4d6476293cca4d158a2cd450d52779062296a93ad1270589458613b9160a4e7017c1f552718b1e3d8c2ef526f82ba10942ef526da3b217e49065233852a48ca935c547084a498e93185dea4d32a6455392658b2e1542931c13102ba045a92dd0990591476692d91d9084a498c8ae9264a4cf146c03052658e561cbc40a834d0bb9498e2eb85db102a0d343984c4198820182930c12b0cd9491629f9244a4b7496c8ec525f855a28da92eca5b106e2afa92dc425242a) (q (ReplayFast.packedGroup 6 0x1c3c3f59257245e150c8b38087178a18140898bcaa50b492453c87eb15a228741438ac7159a1e1c36b87d90e6a4d3a774cee926ad492694c916724921d8433c87eb25094d5e0d78b271d7d4d560428c630d593ba612887610cf23ba47bc5249a49248ba3e6c8370f994d4e3178d70a493459c0438bc50c0a044c3f587610dae49243879303188220cc5428b051546150c5e55249a2ce021c5e281130fd61d8439a86d718824d4c49b883324922b2465a8a16a6a731049a8c833142e292466a8ac08fd7459c94c876b010e1fac9a886790d4606bc5938ee71d7e130c7bc5351a2ce1dac9a7c087245d1fae8b3876b010e4a64917876b0cf21a8c3f588551d2e094459345898a8618a42d78588a69b177c0988f809ec306b433c8f610d45425e34b8763212d4d2e04982caa693164424d858aa68f1cd459e5255944a0bfc51e5167a2ce4d1c92a52818a7e02649405347a2ce47ea9a1c14f26854d1605081bea687052406b534182a2316a99dc53f0bea4bf2986c543104e19ec5da52a3940e0c2451c52998d2a12828ddd10508f9459e043921f1f021d9408989cb1e9f132c84a85dc9b1f448c2ed88190e4e0d5a400cc6123751ff684a91228bab41b44158ac5149a29dc3c790a08b9f04d4338449586fe09241a8447d854a459a13cc5fd186d07862e7808703c20f641ed923500c1078610786a31b1e06bc15185cf0e16021c23e909906fa09e43fe84f703c2151c40d886f0bb1078684c84bb022a0d242ea928703c109e6043827906b212542a384e30bb909e608a8349246a0784410929883c31c340f080610f6e09e425f88011e9d11f6151834b022648d40228547103612fc21a881f08f9363e10786a30b9e1c340d8870d12be021c1258251246a4ce498692a310e6363a99cc3d926630f6c0305235898a48d2951c95f045e0d44986815f1026493494ccd7900c138d63208e348b9f021c44785ce97a72a242308aa68dd71bac52648098f6a20222e7c20f0d461c340438bd3035e173c84c837d09da139c24a92a307b20f6c14c880916a64a62951c2a306b21734894c115110a1edc89445cf85460d2c08985cd0b9e011440d84ed26620f641e3887b25454cc61a888850f6e08b25e9c0870e1a257c31689cb0496094498683d907b62f4c030530d86a2204c80547eb8cf21c343f5895f0e594a469488854810f19ec043820f0d464c340d58b2710aa21741c680450a8e469c25f86551e9d4c36043820f0d464c340d88251265717e442e530d982a06bc5934d8f83620944125895f06a208bc15281151b1d4c0e4198ac0a50b151c9424087a43e021c10790950cf24a1626584350e56146498652818bfa15aa93cc46b086948662a391a78bb2175c08984bf008942f64e584a49b1f078413c8060882b19ac20a866c894b19c4252866e810f083c386921f0cf21a646a4808700c218bc33c86991a92018408a8d8f05461a8c0d791a70a862e926c7c6790d32352403081151b1e393611786a29b1f0e8c1ea9218845f257c11781b0810f021c6c7921e9b4f0cbc7264d8f8cf218bc6d34087a43e19e410780870d4606bc1518d8f217a469e2a38115179e448c2ef882909860f5484950bd8cf2369e6a4869900c1363e33c8d490d32150c6d38060810f487c385870d041e1b5c04386791b1e1a8a80ac9cb2245363e4af872d0f0a363a7d4c81906b1363e41592789a931eb47d44be9a4362fa24e5c5f72509021e8f8870d041e19e434c80870d4638bc0c7895f10561cb450d8a35149a1eb40e3905b00c20b441ad811507460d524a9cd490361214621585908d33132480a46938bea158a043c67b010d172e2628060892b363c8d3434b97da0d5c137822c853f2b1450d8a77149a272c51a422f84a20d52107c4a10b96083c27885e1069610dc4a98dd3103a402c34985ff045e11642a3849523b908be4a985cb0696128440e88830d2622341078851164e374c44384250f86402c7bd86990e060a7c8ec822e8d270d2c25085cb12a6207444384250f861af47bd820f0bc2476485e85f50d2547662a38061022a177a4a9c20f0bf2476493d465ba54a16c44a944a1841e17e4995820f084617841a5843709424cf4981834b041e13c4995865b0a8e172c21184a1267a17ec02284250bbe10a42f08437022a4a748ee9331111e0184938c7b71109128610784f12656196c2a385cb0bf6109422c84a10846178421b91d924e24c0a8ecc20f09e217ec022842508524ce27b1d2811051383620d824d083d196e10785f90cb531767068e888f9b297c4198a648cb74cec21184252656172c10785e10cb642f4349c4372605196e99d84250a8e172c2ef820f0262045c02e86930cb64c34917465ba67610942a385cb0bbe083c098811702a64cac278804508461a642f0834b086e1c3432d8c5d15e22c4c3f78247083a4c0c0988f630b22209c8ec465b8bbe04c408b805b00ba178421b87cd0cb64c0e98192688cb713c409880451ec6163c2c8865d0cb6209c7a191d8a67f20642e78f6ca6774cec2fc820ea6774cec349932b0b96083c27885e1069610dc21285470846177c0988045253a4cf4934882d266f4cdc551533d9b861974901533b841e17e410784f1084a172c2a385df02621a4c0229339a53a487a99bd26515294cd61268278a653496c151824526514cce4108882a663) (ReplayFast.packedGroup 6 0xa8c1be91e10ca60c8422d8dfe844b021c38b84a1218a2afc9af8a7915a61a4c315862f00c21f3c36b8a9b237a47b49b48cdf2132089266fcabf143a0c6c4d1898113c228dc66f93a10ea50896151936904520d5c78185d3022608929b3c89710b610840bf8c0aa4a716e485b50c5a4a643149b3922ea18b494c9cf838d071643129cfd39f24a54e8e42c87f310b94e860cf8fa4a73f2254654508b982a1fcc845525389424e7c68e84a124a54e7e5699253106229942fd8b1f0d314e762fc908a8b9f1fd42e78c0a9ce30594738539b84de0d4a9ccc22306a14e5e2ff8c35272b21546058d6d025e46b47ea4653883a194c0c2802126be12a29c9c539094a19ac0a985bb030d4e460c78b60a71f063c158538d808a044c6b84225963e1eb4112538b865a06a410947fd8622120a250c7fd245e423c2505389887a3d229c3c8b326f9356e4198a848ffb4d9c250475586ba0c441fa44a1a43e47ec6ad87fd0eaa1c4429f85f509424e24415938725514e262fa853f17954e1e2fa853f0b26158a7bac06b00ca27142308490894312842128f75163d4e1688291fea70714fc2b153818a0a13fc6a853698a6e4da26adc71d010e1d5438887cf105625fc4ee8abd15122a646ad85a1087a32b411f909f259e137c72e47fd8ffa487a6b9c4e90bad21267ff81ce8e9f00fc15183850352478a39fc1511e59149e39f874f109227544bd8a85152a48a421e85ed1f8a2c6c459892f0032149a2dec9cb0cd619c40c0812b1ae616f22f8c18f0be145463409150a6ff226c5d347fd8ffa47ea9bec01909253e861998fa0a6ef1a042658ba0a6e7226c0be8ba68ffb185c04387550e221ff439a875f208e20ac9b8cabd1ab72b145448d5b1531352608989cb0b9e363a34cc68109961a646a491d8a50b011484c813b05953c0e1518f0300891ff630b927913961ff293cc2271625499e3c281bb2381473e29b9370a24b3de442c4fcb8f3e3f2a823c5fd22491fbe34084cb24f11d5604387170eaa1fbc823875f0fe61fd458f85fd239d48462fe853f2502026490851cf8b6a19d40998f2ea08f411c3f750f3904e2f62823c20f010e1a4c38b4cd380ce01a41fd47ef8eaa021c3f78a15156e47c43ad85f9112a48ec42d8a2f06b6334a3f7c75526ce1fba7a1c4fb0d5932968ff84bd239d2fe67bc885c8fdf021c98a87ef26b5256e5bb8ca48fdf021c3aa87170a724da44ad831b062a1fbc317862b1e851fbe415853926d229dc3f78a3492b71d5404387170a724da436b895b0c5e18ac79f8bf91e8747ec4158a7700c2226c88286578f5a0a3c1e1865708393cfe41589dc97f31f3c6cd83ed26da2e3c38e91fb105643cc0308a3504524264151926706a22cd41e98a4c92b7021c3aa8717208e2fe44ad8d9b0dae4db45c7853926d220ac53b87ef1e8628d43c28f3ea3ff0d4c1a8811326e52fe629c93690dae47fc9b5495b9b360fb436b936d171e14e49b4871d0f9e4a145fc937d12b54a1636b883707da4ddc9b68b8f0a724da438e87cf105643cc51a926710d62cd43cf8a4d250a2a9c9ba8cc30b2e3ee41bd8b1b07ee0514579537da4ce43cc51a50478eaa4d9c823537b906e281a9bcc4d51995411e82391f0a6d31d741079370a08f411c9adc82b14354a162d7928497c71a045f1528588d6483a823c0870e2e14e49b486170eaa1b5c9af904726e24a1441593770fde29dc933831b26b51fbe36b889b224e3d0c3c287ef0f561eb466a8061149a05f43585377838a1e8435752678746499c151909906a20d4c11381b30da60b229add36d171e185c4ad93770b5e4de49ad8a4ca6ef2a9c30f9376a6f3185c2d7920f08b6218c356537795322a9c9ba86210b2e3ee45855375953210fc934936589be1a22942c53923fe0c6c18f89b926ca26928ffc06900ca1b5c74181f3031e071c4d882a1250a47fc4dc528580d2019c94283fa9e8714e444d93750ebe3d0a9bac045030642f29b9c22700894dc63ae84c326df17dc27b528580d2019c1d183ab07fa26d41ad8351044e459e4e58d1ca08f1b5c9b68b8f0c2e1c743e7936b105628d454c91ef062a3cfc8798f47208e1a343c2879f14ee13748b392850c422a9a9b6c01300221aca9b5c9ad062a3c6a9b4c0870eaa4c549b3c5f916e54d962dd91c2a6c7130c27b410d91ba2c540868feea2cf226c29c85af22ce19ac9b0c75f13951a4e29f85b50d254d7e36b843719b612829aec24503651d563aa923b243d256e69f895aa6b7071c35982d708b64d66050858ea6af10fc3a78688a69f1694069523b8bf222548894c2389e612825adc89b030a2d6a3aac0870f9e1b5c90f8841106627544ce897b15722b045188a171e8e067c18a8735041e1a3461184dd152a43cc53988970eaa08c472f8b2714be0e0c42d4755862a1d544a588bf011a0aba79fc19f062a3d1c77990f11e7d43ce0cf83150d1a3d1c26e904721e61e7c94283b51a7e48ea942c3151a1a251c8788754a1e7067c18a8f471de6313c79fd0f31e7e0aba611c5ff1faa217403d8c22a493054c0958186a2e717d48435167913614e42d786291e86272c3354bcb8b52158a5c0c0a101ad27c68b989f10b4e29ea4f2ca530b4229523f5c31b063a2792043d167010e22645c04087a492459c94c8a790fd619e43b080870d4629940c78ee9190228da3f5d249250a))) (q (q (ReplayFast.packedGroup 6 0x1c5400f8073021a1b5c107873f21fe4b0c7f6839d030204e407f80f70656028468bc83714a2288468b8a389fdb1e3c1268251171e3c7c6cb89430376116c1099231065620dc5288a2114ae28e47e583b1169233327b1ca4719be043404382250e264d7c7b18b2525893d8e39f90ff2589345e1d88ccc948f337c039810d010e089438987151a2e344442e8735148e3c0e9618eb5810e089438985bb0e2a007c6f9c78f0dae1f5c28f892a948f1cd40c0803f023a01042dd801f0dae044c6c7813f0c2e18a4315862f00f6025442c86551b360bdc195892b148e29c45178a93263a2a841dc82af03423f0c7e08c7d0d12136c629492b8dae1e3c9af892a9b3742fc03082a507a647fa68bc8410dae2b0c5198d1110ba1cd43458ccb03424b140c0803f023a25f44ec85bf0226363c09f862900f602545528a970b2e10fc70585529a232c0c42e4cdf8bf204324d3ca71062228ba3e6c80116a901ce04382250e26431408685f9010e089438a86d700e61f341c4922e8f9b217439a83e50d16063c3e682a323c501ce04386d700e6089438a8713021a269c2fc8b5500822fe439a8c231a2232961cd92e12496185c68e4c238bf201045fc839b007e0a8c0898ca51e06363c1379320934f1b5c198880116aa337c7bc8c231ef214cc1c488010bf212fc27b87351a22151c98292ab134d337e2fc885d0e6a344416182a30f992d562fc8b03041e1fbe3f7885c900316ec198809303022cc23f7c5f91fb63de4427873f8a664d8a329c85d2456024c5814073821a021c11287130e2a1b5c2a185af0c5237fc2fc85d925ee1094329873f094201cc7ac85891066116c4a18ac080e701cc217920e8e7f12dc2618f7917f21cd43b4868b0da62d52329c5430b5e18a46ff85f90bb24bdc19884a1245e0e2460a8113058613a40d48044896f20cc564447d95ee0b52086c225021a2b440438abf15a61d14563898113c21c540f287130dae16fc68b8c8d26be1cfc5548653146e20c40d08a6510020fb43f78a01062e167c1bb894116fe12dc54d853f0bea16d42b2807b1d8e0ab471c835b0c4a11f46d48a4e8fdf2aa45698333030a16ec00f80ff0fde1a4c54d47ef80f628dc2a48fc11be6027c4238041055a46ec9204653821a2b4c0438abf158e08945688c8d031e1c543f7810d0e7e2aa45698087157e2b1c1128ad1191a063c9af8745134626044f0871308fe1c540f286d714f222744188cdf14ca2a6c2cb935716fe194c500831d0112366c2bb8575015202947b182dd032e3ad27b1cc711636343449787930a4a1f5a6cdc47f0b7e185c6cd8231115605a485e40898bda02226cdcc71163624fc4598625003a4d0a329c3310b76007c32986170aee15d4050845b207603f2329c5bb0662194c84d49419f8a211c66844b79282251458d890909aa1f5c25b87e0900328dc4c089e114f24b8c1b7904d055a136c093854f1d591fbe1968c191bf91cfe04382250e26043455f935f100117562238fec821b021c98a91f10baa089404387130e2a20ac0868acf0f1e4d7c6cb886b23ce1284949873f1986431454c473f874606ec05082cf207e2932086c225010e1c4c86282251b3620ac567878f13ba26844bf85d5010e1c4c23f871503ca1b5c2df935f1286365c22d85030fde28d439f929326ea165c31085731ec627fc0458317198e034c06a90410246007441b810d11613d8e19981850b76007c07f84a900f6027c28f8fc1023a08ec705c03715ff24f42f9473f8c2e27744d085bf0ade16bc2c4920f0142293466681cd0e7d1fbe0dd845b0c2e2b3c3c791e1252615cc57f89ff1c16151c3f74aff8b7648ea3f7c32d0376293415091fb06fa1fbc1e08aff1ec60bb2705c30b1c1548ee1968185003e03fc25480930a3e14cc3ef804504f64e2a8f0c32d0a8620dc53187ef1831175611280870e26175498a90c5a6be1a4a66fc5b50bea14fc99d8f2f0ac6026424f81588bab089404387150dae337c30b86290c5618bc8f885d5262a366c9498b8f26da3f2c836882b0f1e3c7c53b9375146a0184828831104b243c47398b0a8bab4c546cd92930baa330c19180a120da47ec6cb806103760f4c1754cdfa3e2021c98a8cdf044a021c38986d71b36431468e91e6a18b17844e58231218a4a4c2cb9265001610fc7e0936d1f9641b4415878f1e3e365c53b8a3520a22ca40468c71162a072468651a78622279a862c5af20da20ac4a18a77146a116c188920f0b12175452680a11c17219c1694cdf99be47ea6ffc8131b7135b641b89ea99bf021c98a8087044a1c54389935f1b3620049498cdf1a3a487a66fc2a30bc217dc4e58fc1213206a497a48018942487a3f7c1a91396469a329c5f70a6619aa250c5430fdd08961128b9509420894329853f0bfe4e8c1ad88010fe6083c66f8a3725c6120a66fc2250ca617fc9d188010fe6083c7ea853f19be2fe425f92aa900317fc9ca46538942194c3888a8b218a2b1c8de86171001194e25080870ca6089266fc2250bf2422a329ca1d157e194c5ca8a7895eb35b442a4653a47628dc44a8d5d273a2992112c225094243143888a8b158e18a4554859b15e908962508ad31bfa089425080870e2e2b4c862862b0c5e226c29c8061051e337c50e8abf158e194c6d98a3699bf0a3c39a8e0b0f5a485a329c62b0c5e01841e18abf0dae) (ReplayFast.packedGroup 6 0x1d4e51889d5133a25ec5398a9515462b2c2cb8752a017402c01645278ffa00b4652863d116e128c3e786d70b7e1c5c0f2852720163fa481d882d151140ee8ea882d12fe277454c937126ea16843a1c43d0e864b3c705452795722b0451889d512f62a549148a85154632b421e846103424cdc9678c651e32149c705500ba1ea2c9c3b9838b11411ff6016862d0dae1ff4388802d194a4e5c45b84a323ce1ed499c900b104247823fec02d194a40ec9cb853f116e128c36b862d0bea175c21291bb159628c4539836f0ff946ee4168ac515122a9c5828785200e46ea907cb490d6547fe66989b8a3f70c144ad51f1905a0a7a8f3d00723c347848f1cfe9105a2b1451a8a4d1436335438f8f46a3c32b2c5188a7306de4c92803c821200d47564168a99151210f493451bb905a25fc4ee8ac515122934553879b88c21acc582879b22c72d2463c4fe9905a2af245bc02d1fd243c431685f9116d456652e8a5718c2294a45bc8b710220f8a45bc87f0fc622da31ec5430c7943c6251920ca18b14e431684a523e616ec86288110bb204ac9c950c59f0e04ac6b8505587ba220281fc821201540ee29f863d8c7a207c4608e3520161edc03090118c7a3fb60b0815d10a321442ef4fe9894647540164f058a9e1a32428c81f10a135260c186708b7b0ccc20f44a389461d7c58f87f50fe600b42de862d1a9116f625187f3005a1ea4782862d1f9a16f2782cf0509462c7c016862d1fd133ae4108cea9fd314fc2ec81111e2749147034f05a6c2128a703c53f0bb2484c2b544a3805a1ea465284a29be71a04265901099bf0f3c0304ca5911e00b2611c03f25012f8e40982c4948f204c049922a927b402439948c18c7a34ca3e6c3d10c86221239fc54717c516f63fa8b1f0ebe17ec2de90bd02561762251c62d10fe2214265905484b71e4c357825b0fb1089615781c98d0e1552086c1c90d5d021e0428b0c805b021c0168abf158e089456889a31302278408688410e261c5436b85bf0bf21cfc523889917c228047898a3715520c5c2cf935f0d262a6c0458cc71c7241043e68acd0e6e1e1c67a8b1709461f64094825b1ea6318a3e6c8410dae16fc6f9873516060474251473f810e00b455f8ac7044a2b444d189e1021a1c4c23f871503ca1b5c53c873f159a1cdc3c387cd127a28dc5848c9523821f5c0cc84d5118124f65668ad1157e24f48ac8692927b48bc1f28abf15a22b3439b838905462c240c791e28f9b2b343c3873714f2268c4f0847f0dae083c3498a9b0f9a28dc5848c9523821f5c0cc843f11831f6467a827f09f6149449688cb124234340e78c7d08c91f362fc8c15245d1cfe0168a79010e2afc563822515a2268c4c089e1021a210438986d70b7e1c7439f8735160604743e68a3725c62c240d0935f19961a4c54d8073087e021401b82ad06ba23023e6c10d010e0894389802d0e7e1da458187350bf22afc56887150f9a308c9088b09031e32949af84a08e7f29e42fc820f0d261cfc54d8bf9146e4b8c49e8a0119be022c700ca6506ba497a49ecad114f22b1c2fc820f0e7e2fe451b92e30d262a6c55f89a31302278442086d70b7e032466f8a6506ba320473a90f124be02140398b0d0e8e2c6c01b88e7127a17cc9328aa916ea293c6478fe91b3705140b74d8f9826380257fc5ff0a7e216442a83891ef213cc27492ab1fa900b60168087044a1c54389810d15fe48825aac53309512bfe5aa8a2d1b36363c53788991be62bfc9644df3913217e4107873f22c5363e4fb83170bf22adc55d878f0dae20dc52d8cdf0e6a2c0c3b48b2515fe1f640898d8f0c2e1964435813f07de381a6cdcabb156e17e43c7801f0b76291c537883714b6337c3b38b030ed22c9408981811b1e185c314862b0c5e42846cd832b1489337e2fc820f0e7e44025aacb5518464b2257fcb030c0a24ae592885880e71a2c5868688805b00b498186d700e600b449582251586021c389810d19be2c0c08e8a2f13f225e44cd89d10e6a21042df84a31526111c34944a38b4a00ce584868903422bfa016c6d7010e089438a871308fe01cc66f8735094635ac25b8c4103ca3c140188027005a00cc34587d90fae4db44a18d970332096c27d8525125a24d446589211a1a24240e78465051234be18283af1a5d128e11280870e260434039892b19be1cd4581811d094611fc36b8df31e0b1e3c5c7868b19963c7c3eb8943034213547824df390821b5c2df89d912fa267c4fe935f0d16332c34981a1152e169457fc43f161a00dc57f8b28894728cc74e8967135a11fc36b8fed144e16d434984a31be53fb63458ccb0fb21f5c4a1843f046e3c1627d8f0499bf24ac039810d010e0894389820f19be3fb43498d6b10ba0d6c7838fc51bc93fb666f892b00e604342f085ff1ad63c1c6688de49e0f20cc4fd4cdf810e0894389810d00e624ac1078cdf0e7e1a4c42e835b21fe3c1a7b1ca21062e27aa783c83724393ad613681e29257021c11287150e2604344958a478666007c2fc8899030a16ec2528f070c5618bc85f91b100c124ae5239303010e089438985bb1ec61c5452384b7003e043475a8737125620dc29990ff14bd3d8e5238f6326061cd41128a471d6a12da7b1d32b02193c0e128824d0425291e7b18a47021a3fb439a8b251e053fb604382250e2616ec7b18a4719be)) (q (ReplayFast.packedGroup 6 0x42ee2eb90bb0bbd0c1e055830705a9021e0468086a18322dc6e643bb877600b40c390c122cd478641d8a72a3ab2f1442e86a304a20e728ddca4915462cdc4fd5173835a49f28b3c88b0bf2422c7f49173102232a4441906522ce33028b9c5f911160f8a8b3c5150bb5454653a828314dd44a65398305149143d602e9246a1e320841ee8886a18b04bc02250c18776061c86087150cf21d8494c86a31dd2257c58950c18776430494c87610ffe4542860c3bb030e00b4389888b0bf2129484581170bb642f6391904ea11717e44458fcd07c542065fc84c30e55411e26d9364a07f2b2450b8f6714e540ee19280c287770eec90650118a2a1f1a805c5190a2a10d27f4c05d00b61f1a68cc89312c9337e2d880c0918319742eb44a38bea128a24dc8e702dd104e4499080877700b41dd87c1082619e40c38cdf0e32126c94c80610a8e2302593cf810e4617ec59348c1972a1d94736824516250eee20983bb102234643b288c09a3319e468c43bb805a104c94c8887077617ec68e469986de393a24dc7bf09921a644e5849a9eeb01ec7e04cdf88264a643ff9166972b272c7d585d6964f04442ed4b018a324302460c4cb1a3a4d348a847ff835639b23fac69904561cca34cc4c917410eee7c083ba8827061c01688610dae16fc38984130d321fd44bf89a113ba2b1454c88c10f0a1ffc3a78aa716fe1abc5938f13149a07345a4920d19861f0403081411199230653189dd134225fc4608fcd110a21fc3a78aa7101e20845268b7f241a2c043fe904514ed1fd601681870e26104c38a8cdf164e1ffc34c847f0dae3c4c5ca87f5241a1f04030817d217a129414885e1083a0d6c95d47f584ee1fd25cacb952579337e01681870e26104c34c847f0dae221443f88211eea4af44608b950f9a337a7bac02d082621fc4078fcd030e4834580cb010bee36b234cc5f5174649bc25281530d311ffe40f87ff11053c4e410888304ee461a6d6c4c91b992c9e3df920c8fff09dc2a1901116a643040304413964e2b1455e802d112629dc3ff8a6313ba26844bf818708261c4c36b935f1b5a2a9c3a78b7f1e2620848228a4c9e272b144498a771e261e14356845b0e7e4832789c9dd134225fc44383a3166640945264dad958a1b5c2a1881f0b5e480c2c5845b01421ab43c288870746404403083dd1ac22932593d2bd241a36b45934e1b80c202e41508ce69b5b49dc3c286d726be1ab422d873e964f00b444987ff030e1c4c23f86d7164e208440f8b9590624db452d896b14c226d452a8a511a52295c51c825b26ae165c5bf8305204a0ebc45789350a4a1f8414283ef1cca17b495d4b27805a224c3ff84130dae221c5938b94994b055c0b080fc972b221c1d1883126da25ac4da8a5514a2295c2cb8b7f204a28e4599d19307ba0182593c3a3030e1c4c016854320224d24050806107ba20c45288d611471256e1969274916f130c59947ff830e1c4c2da8ba30bea1ffc0a9866d093e1a4a3ffc5f51e251ff61e787f587a201823f6c291082d104e209920c893714b402e851d23f24be424d92608fc7164c70d926c8ea7207c2d546998a7e17d45d185b524261592209c02d030e1c4c2968469082518f602084f525f109e654c8aa7198e28d20f0c7b7079e22120c3c187005a22dc13c862d03c109e63b587ec83c3061c45b802d0d3209e431e867b03c21f8c99c88848c7b1fcc3fa4279805a061c38688b7207609e434c87cf0f6a18f46528e35110a3f34407881307460f1c0f086970ef6044c2ec85e124fe47c43a9463d805a223c31e46998eb21a623f6c889252109e601682790fda1fd633d81e084f31dbc3bd811304f11fb633c87a90eb21cb411390468e871764338811782a604ac08b471789760112251cc371faa057490943bb8cf2486c39690610d450d3640f8dac830f128c0c3834d15722e547f4434d869a00b40c388910c7a128c3168b9521e20f1c1dd87430e221c5a1ddc891110a1e1436b8ac115460eec5828a170e222a123a1c62d112247542f0931f0fda3f343e688850bae0f3c2e5471791221b5c4168ac50e86286a1ddc965110a1c5c524434d869a00b40c388910a7e18b42fa8ba322e6175c21283bb0f470f1c89443bb805a22449cb863d0dae20b45628a89154e0eec582474392ca221452687178f0a3352293ca89180a2a9a1ddc7850f9a381a1a6c02d030e224429f863d09461b5c5608aa30c5a17d48b985d7150a109458287850f9a22141e38e06830f22dc6528527069a0eec7f483bb005a22dc316903b194a149c1a686d7030e1c5c23f87428e9f2a642cb8aa68e8720b44bf89a113ba2b1453b8a1b23f629320c3c3bb005a18b445b8ca50a4e0d340c3863d0dae16fc38891d50bc21d0c2c991f30a6e1d3c9c64743a3aa1d44416897f15322a249b893750e851d464e88f7513790eee01688b70c5a40ec6528527069a061c31e84a30f9e218436b8ab9158227544ce897b14e62a545518acb1492165c182935716fe0eec542871112b6285a1ddc59708c22c1421e8c650d6609843d192cf0ea20eea1a6cff9164e422a0c3c527194a22dc016853f0c5a17d45d1917325fa175c08a81130e2e061c33887f50fda138c4429099008a0d340d487fe8a4f00b431687fd005a329431e88b709461f3c36b85270e22402c86285e10ea6478c81dc3d7207d) (ReplayFast.packedGroup 6 0x208480390b9202115965d181150a7e17d42eb888f0b960f64938447d8a7e18b42fa8ba30bae04542b28ad90f36503496a9205158225ec4ea8aa3150a2b245188a7306de0ab403d8c7d1e5e16dc4fd8c5f015643843c8847ca40b20b43cd456590420a9480383d70a2a109465882ed240a0bd419d80df0b6e15923cdc62d23e22e8c089853f0bea175ca068ac515122a9c8eb86e7111e061c9228b050f0a401c43f94270f354b7e14981a904391e6e562897f13ba2a9c5448acb149a50943cd4fd591224e5c29f85d9022e381c7ea856302223b1c07892dea853320c17a5427901e4f32a12c6db0dce2a02a11cbc5008a2174128869ea8430d245a8885ca83f0cc486c52df88364b7c20f541d8dce1acaa0dc82d157150667bb8858a82f2934a0ac82d14915036a0685f50c5a34729d0c677084a1a749d093cca8271bdc5405411959e1bb455e540f8522105c0fc82568d2b2b3c50d8cb514ed083e34a820ea81b18b4a06920d23e3222c8f8539791124e5a57cc67f15f20182a06c62d27ea14fc2fa8ba30bae04542e54d5782f2355aa05c1d7020d50260eb86cea1eb1f0c87a5407a05a0bd27ecc6791fb150164188a50a807109421487328c8319045fe5401879e442a9ffd05d0135420e3de9082a7fb1eec6d653fb8a2210ac9f253f98a8e132c69653f78f7a1cca9fac3d91ef54fce28b851b0d954e4e9c98358a7e32a6c5688acd157e31dc54553ef955228dc52782fd14014cfe99f89caa7cf4f9c54b53ed844e1d7c3964e799cf22afa9f5c6c9100d36460208d90a7d309dc3e44af988ee2be285ac46d21694f9e3c48a94a7cb1b4465886ca8a23145428886caa7c71b3428c86d0a7c3114c87f450b8a1619ca9efc6e51969448e3179122881714c4315880b052a102c4e58670a7bb204c40793db845236629ecc253036d4f5e4e592189f534f547d485d8a127204484985d8a7ab088c90c53d385464e6a9e8c679044e3e0439853cf804608729e6d3c90d3a13a402253cb86de28da9e4c6a104a61a729e3d35f149d4f1602d805d23b14f0e1e38882a783027416453bf808200fc3c153bd92f626744ea8b0aa77725dc4cc89cd16154ee614693b783aa086a9cdd39b06ad4ed63028c0aa5df02fc0304e4385a6390c97752c7a58e20dc956886aa76710a425647418e822ada683c2a507a6341a9d8c2f90602280a937d26f14654ebe17c82d2a7534ea49d6c833264d4eae7ac85de88b313cc22c528f8dca4a3a9d4cc4110d522de45b8044969f1e0c9238b4ea74f14d440653a58eda36829d0c041007e1dfa9cfc2a32132426c16281af012601129cec389182a2f140898f6aa72b1a8c107869ea7273db41165391850e28729c6c3ad04fe0fea9c5c64323cf0f6c4414e979d2e479c87f538387620be47c8537584fe1f629b8c05b0c86476626591d8a6d31f04114868109961cca9b2c68111d54d8e04382aaa6c31084134841aa6bf20ac526534d835a4d2610e821904ce078a76ac6791da94d0e36c8737251d46161959184998b0f3c662521b8cf21d6490d532b965201ca588c5e11396154c594823116214ca614881ab196d490e2dd817b0cdd472e2dd853911853e0e3a48f8296ef1b7c5bb4f198b2e3c62698c81f1a61463e411918e9c371cdc03647f3a28a386a2e7c7f30b9d196e2a2865a9dbb17fc76e50ad8b4e42b26f6c3911bd9444e3e7924299bb207c66e46478f7219f481a8bf7103e21fc323806104de1ccc4f1842b0da92eb644a8ff91b16444a4acc89912b22eb45ce4f9185a602cc05891ca9ccb253473246ef8dde2c1278cc00b1f2134c62d78d30811316940444b3390422cca2cac5951e31437641090dca4eb197493a425b8db2096a2e7d0910b9d196e23c865a86970a8c1a552b780b64ada76ecedd263d466e411919aa28304ec8a050d1903e43426f6c03f1bd93dae1518f6a964f18bc593532580864ca2628c32518a145be8b780f89bdf1bb46f74ae9903a2ba2872c3d721c93a160ed8e849bff20646ff44138c72104a985c2912715490e3539242a563209498552338ee648ca931c5a9256146c69318d1ca32720848c95131903e44c28bdc81f22f53fae40e8fea95f7208c57d5137904244da2d5c53d0b553c3e33b8f0ea043207c81050e3864e46c2818c63320610ad641082b4a0bf209c8714f7b903a3dea5bdc82316f5103e207905e9ebf224c7af4c5d867a31720f0c89103c1422e316908aa63f17fc9c15239864248e21b2c82506c93eb602f8faca63b158484e4f0191323c02848c2552121043658d8c7115e6043458a4cb7866632da98ac06700d20ff2747c7611d1d04363c9810ca5f31e4c7fe86aea5eb1e445795269904249a23d0c3b30f4221aa3cec79d2587073435752bf8cf24a463b0869d25221a7a6afc84f1abe3de294cc4e90ef94a4e0d692e0a5231094940d2cb20c21cc287ad0f5110d49d632f90b098e70c0c639409d825a02722d1c08b0b4549be516873714614536535914d154549a643f87bf1e25498613981e2a4bf2b3c3c78ad2a497017495f427984f227fa923c4f50f05490e6208787159948ee21e8a8aa463010402184c30bee2e5497c5211831e480e03d9242a3f74e4416151f38a86162c2c3842b217512ee02e80410bee12ec97c51f18a7e17fc1f151e78eea180c42a44a3894622128f1cfe90f99)))) (q (q (ReplayFast.packedGroup 6 0xd341ee810d0c5a43c413887851ef6222c4478b6706b6172ca1b888f1116045c086834d0c5a0f747bd90f10f0a09c45b3835b103e172c5ba8893105a2a545398ac113f625045189145261a285c6f593de8b972dd440f85430c5a045c54c8acb159e27fc56286e10d5a116c2c385af151231dc55e930d1f8a28d21a6c88b241a0434447805b0c5a0f649fa834d0f0a1dfc22d85cb15923cac56045cb911e224c445862d27ea016c08683d90efe116c56e834d0f0a207c2a18cdf15861ab456a85cb0cf64ae453a8117152e207c2a1862d14660dbc7e289fd0b6236e266fc05b021a1dfc22d91b7111e222c31693f500b604343bf845b261e2b765658ac5236e2b3a3bfc81f0a8618b42ce8cdf0b0d0436445920d0c5a0434878827504e21e141ee88211aea222c449888f00b60a945b389b705ea0d6481d835b05ee028408092b7022e1dfc56e8aa51542283c370914c95bb045c56e82590b2e15e46228e55261e15dc7f7882d13aa2b2463d8a170dc205247798c6295bb2a545498a6915ba2a5c9058a0c8eff2a644ee8aa712fe2b1453b8acf0e9e28d450d86e10d5a3fbc23194530aee4d04727410d91164834445931b1116505c08b888f1126222c6ba8dbb021a21b431687850efe19ec6b98ad9188a0964697930f105a27545648a7314621b8463e88c50c964d526b9c547257134be445862d0b7e223c44981171aea04343c2886d1b761dfc33d859704b221844ee897f13422b1453b8acf0dc21ab42a38463257228d4a298c7d119a3f423bfcad5287e505c2cb8c451bd6088c3bf90b906b6212c41685ed0bd627545648ab914e644a456082dd16fe34bc732477f85462b6441689d5157229cc518868b0d120dbc04382ac8447165c62289dd15962b1453b8acf157a1e8c63b8b7f060a327c9ff945e821b222c98d82231f520434a0a422387b218b444388131022222c447822304da0d4499a941b212209546b9877ea837203c9ca53358c5a44fe9eb8251227d04367d48117111e224c4458d751b7637ac56a943f188a506c2cb83d90c5a221c409825926ae088c0dd826d06a20d6c425882d0bda275456491291582361416a8b7f0219088e1ec862d110e204c9eb913f04464cd27d4c117111e224c4458d751b76165c1ec862d110e204440789dd12fe2b2c5268ac514ee2b3c90491d70dc236d43c386ad08c64ffca30870f1f5217844e59265086e3f52a30cac515962b3c18286e11342277455e87a3193e517e2928f65125935d6445862d27ea48322dec1790b79190e41086431ae94ff63db90548c7b19f46e9945507be13245fd863d27f95176a1286b2a8b748f456754598a863fb29b1d3630aa11fd6264880f0fe9515e0508c78a5871e4c96152d391224b4aa2ad1871ba5347e68e8d1f0e7d22a60e381f284670b4c05888a92882238c0858232a3b320841eb900f23b1514e5e88ace9497292c17f8a32a88322ec63888a7288202c47aa54518bb220649c9544f87be0e12a26c547250d512e0898716845b0914116544986620b0a493c1cd075a0b42479c92711e5511e142873d0fb145e617183f497773c7c5dd87d90fae3eec171438585420e125aec81d06ca0764a22917916b951160ec8106870b02e41c254438026003c2bc8994a883343458a80b1209139fe03d80930aaa2f1473f543f8026003c0df8994a87b3fc4345520580f63a2a509ca13240a2aea509c6f914254ed6a098abb0de62a1a695cd2b2769504e3769412a87711ac8635439837e1aac16a4fa99f52175c0898425279906f65dd8fb718e209040de5437905a2b2256fc30515bd47868f08a50a86b23bc0d153b58f6e061c9da503b85420bb481d82f4a76b2224a1a8fcd04d220149da83e29fa3118c7e854358f6e2224442423386be0fd4119833ea867334c1718b1b06be0fd2a18c35f1635277e14389dea85f0d6c727542d801e236aa15ca51106229daa13c7611d1e083c351540d860a0b42a04c419083e44148938255026a0e7a9ffcac527fe293282ac82120a94ffe5bf8b49162d043605980b1021a318c3a481970d154fe641d8a50a7ab1c24a0453c98e12075c2ba845b0d9d4e665438c6515754e5e06b89a4804349f40105069803e41a296ac1d921d949c621585dea48b007c10b5225866a03e290cc9ad1e3626a2902c6f5143147c602d93f89d770cdc10a49e993d23aec4f341178a7e17d431685d7084a1a4c08b51639fd205744434d6f866635ba89fc3d92731404640788829fab1c3c33d93c89f5f0f6c08a8f6c9e5f19dc4b04e6d8f0e320a62fc6ad15892e8e41d8a62968f11b421a47f190ba48323d1cacf158a2d1c55e479b879e1f0444241178c5a045c2fa8d1c8e8706bc7364565a2c61aca251c78516090e3e4468b9e870b0c9417741178c5a14fc2fa85d70856045c40f9262822f0e14449853f0c5a17d42eb8ba30aca1e6c2518425022e1d0c70385370fe204441e88045083a0e3c7ea44a3912614fc2fa85d7084a128a3cdc8930f451596316838523e250342b292248b971b843738a868acb224c29f85f50bae0f1c7d78885084a14543e385630ad64f5413585b706a20df49ff447d956e2a0462f8a9e870b18b48f8920d0c5a47c4a06856523ae44fca06862d0aca11f499d82a30a7e17d42eb920515822a8c4fd879b070a3df42e592d48f3718b42fa92188b97) (q (ReplayFast.packedGroup 6 0x281c7a8941f086e288480c836f055639cc8268195051106f63708597191a4d5c0de8d05032e17b46384233949a2b14553874f14ee2a644ee897f1342298c37083a5060a3ee483f82d3039a072c05980b118c615d4466803d04661ae626e84df24c9190e071859d0c5a46c46e946418e063da22ced36926e20182144c5eb1635043628f8d6481c7038c420810d2419061e3218060821b0a24086862d16220d340c385431b8634cc0308b53252e14542ce85b12755061e1448b11021a18b408b87a300c2061c53983c71106221440788110a2a175c2f08ac3266d061e3d18289021a2c44030864115822a8c316834d1492038c182818715921ae43a688748d732b0456486e1022e2a545518597060a0fb427c871715ba1d2c42188450d72154c97c83af16024ef235ccfb905a2073435c471795822b2418288411bd621d223ac43724c9061e31681870a6238d43da88031016204412789cb0ce2175c2ec812b0e2d0d3641083d711050a260718841021a0a24906834d022a018439084750efd2e8e40f862d23e51c8631687208513038c420828924192826504831f13d9198e316881d0cee513487a462580c228844f5944f1471104601e84110fad0a26449888f01c618b414486630f462b2456086e10c4a0bdc89489b7190a401a312c117152a2a8c2cb888f1592224c53989d512f613e442088610b7e2b746f587450e9a1d2c4219019108a154c58088bb18e2246c49f862508852c0603d8a73011239cc08f89fb146231ec19882a321852b7655186e100ba18b443a8a4910420f5c80382a50f0a1abc9ef81bb142e4ad44db4875822e2a542cb86e109f221d42f0923490eb3ec44ea897b10960dcc1b886b91f761f841f78f908d7327544ce897b18e24ef40598f648c4b252463c814f0c49198e07181170cc60a243e1862d103a221c1d1900709f20174449888f022e038c08687a3152a25ec4ce89d5159229245518a7322523ee473592350bc2154443a867722061ae40388a8490eb2b244208deb15721bb421f82d31f6202cc9de46b99cd62c6c47386b88f4720b407146b999a61ae405980ab05c605bc1fd46b98af230fc16b4289911e043431682890f8e01841ed811515ba221a331c82d152a165c551428981c6389408b80e3111e224c086806107b604546db862d103a221c3c2882d05121e8ca2887010e0617843318a85207e4cdc0b3848126890a264498a73111e21046f582890bc2272c8268faf054628c2144c11526a5038e086862d0512038c2a18dc31a6651640308b530a2a4a5c580859d0bbe16c41eb8f5881c70a2435c920d021a0a2435c88750c5a038c0c38b1100c214c471a87b51016200c408824f1396175ca2585d8962318b41ed811527162b7684988110bee1762071c875022e2a643a7862d01c60f1c8f18883110a018440788110a2a175c2f08551158710dc80548758c5a2074320888300c20f6c90646b990ea0f8c086862d0d722b0c8b38f9d00c12b0e43a810d00c218b41f188830bf2422c28a91f9068632a235cc8750bf218b435c8ca920ca35c243ac62d07c6220c2fc815d26a51ae6316864107c64ce44414289821a18b4447889311160a24071881f069a458c030920d0c5a207c8b186b90e430f5c80385150a324cf497b46b995ba116c3bf40e395962e8c5678acb158a1e1c37081170d5e06ec53b8aa715321d3c35691d7134225fc4ee862d0b7e12cc526882107ae401c15289b70f8e3fa417a850f2076030c51a832b0b76038c50d86950cda3bcc39d8b1089671abc231879d1fa240941d786b88513222c144920c882b207431688870746298c33b944514363914a268a348513043420a8289069a0454030847b0efd105631683d7200e0a943e18061022a3ebc4e594508513045c4458a990e9e223c5678acb134225fc4ee889314ee04342df8a4d060a10543c288750f86018408a82890f4637ac3bc9411157a474c3eb84370a3e242451a82a317da0d6484c821f26de12cc39049099ce600ca3d1c62d1116223ca2893a1267e177a144c11711162a64449888f0dae1e8c6f582890d291e8e36b862d1116018408a867f103a224c4478703041e514434a933f0e6a4ae47264415822e222c54c8aa7112629dc52683050e9e20744478acf159626844ee810d0c5a221c1d183db1f72018427c82d305a22cdc05981bb0386286c8bf81070829070e14381c31d960fea20aca8918ee2af2144c7030e1237ac55e8c651511088e316908b07c609dc44142059b8609dc699410d84463854086862d07b22214138888310260d441ad88111b86088c08b8289220a0df42fb85d709c6105410285bb105a4c8a144c10d0c5a0f6444287b7044650dc31683d9110a09c4441881306a20d6c3db87851042370c42085cb022e4c3c4168a9512f626744ea8a4914e62a8c89482890e6a37ac89f941a85131b8432582dd0b2e1f5c4258fbb0bda2dfc81283af2881088e11182892419172e40e87c510fd0a26316908b1a561f148b34223821a18b41ec93f5110622146e188210f6e0f8c90481e5159618b49fa8ac5149a2a9c3db8acf1342045c54c878504b2475c3708db50d5a118c2e58deb04462af48f287a30fb20fb464f82370a4a0a2448489348b9718b49eb84491fa90f8e408862d0bf20f8a1a6c81f0a8618b42ec92710cba161a086c88b241a) (ReplayFast.packedGroup 6 0x293c5668a791552495c88986ad1df646f425943e1822e00840c391e915aa185c010862907c20eec9d4861700422b1c4c089e1149e46f455491130d5a3f448e043e18042185c1f084372752488a1f0c53f263e3f5c8c085b715fe41c465441178042061c010921f022e0a22107ca6b0b2e29a208bc1170cee083c74b86590ca2195432686290c5618bc9ce83e10dae185c37c86f70b3a20cc54a8a4914e62a8c0308a17150a42842cb87852791167630b8021237a2aa450e8a8b0aea2ea422d88c287c3045c30b802115b20f8454a899d13aa2b345248a73264e27cc5518a31166e3f0c83987850b2e31f40dd85751f72116c0e186cf0e06285a1f0cad90d06185c01085bf10662a6c4c089a313c2293c53c91bd1552018451b85751752096463e8e7307c21cec39e80371c162c6c48f926515e6117422143e18042268c1f0841117750f8630b85750aee0284010806104b227844d189810d4e16fc3628af3118e23fc492846707c249942aa85f300f63eec07b801509250f86240843905c61f82107c53f235617fc32891811dba115c8d6820f0226508a08bc021030e00848f4802107761bb41448021022e0eee9108abe822f045c2fc862f0c5618a4353861700420eec54a899d13aa2b345248a7322524c9c4f98aa300c21e143ca87970b2e2cdc7dc85770aea02cc22d82d1118e070c47c8a1703a24f540c48cad15090eee41980210b7e2a6c4c089a313c2293c53c9223237a06f421b8547077628dc1c48c151ed619fc2e98b4687770c1439b89088513008491741bd953648ec55f4117804248bc0108117030f12dc5684117804247a42fa853f022e2bfca0c8859263e3f5c87f85b7169a3b3a08bc5f50a7e185c0109181086e111ca099223259a476c91192cd1cf239dc3c483b1225233fc34440e38cf23da2010c0e30c5a008408b805f0f7e190c3fa887e822f038c01081170c5a061c3cd81bd0f521f3403041bd8c5a06f4144879b00c24dc491e4289959e1ff4969418781c6008408b8187051218b4111859d077648f43d4887f1f9a22144078415172a47c41f044158ebe375440242898c5a038c01081bd0b3a045c56787a923622212119c24f04aa107208bc0e30042045a0cac1af0d3d045e11988310c5a16fc08b87cf044616741dd81bd0512061c0ca879b082a2044407823314aa25ac4c689b514ae297451c86e100c205041e8817d0f9a2e543c282310c96177c31282f725460a4420f46258b2e1ae4a2045df8b2e17b47db92cf257610dc593869c882b16fc08b862d044616741dd81bd0512061c0ca8cc507c7104c030418799d6061a119c62d04460a24119859d037a045c54c9269158a298c553874f14ee29343fe8883110a20443c287c1246201840a0817d172a0f8c17b8e0c87c708c4370864b134225fc4ee86b9288239d451a9127083a0a4466a8a1a851318b42a18dc3040a3fb40304233837a167411983ed0c5a088c1dd81170b7e0654418862484670fb43168223022e21842df9269149a08cc14485431b8608140508f8910a1088e40e8d26837b18b41f18223110601842fc908b217a4852010c0e3111e222c0de864328b6038c0de864311261054a0280e3037a10544188020897714b46ed40218cc61b8407181bd0c8618b444788931116105431e83bb0042288418886988043045c3218a551126017c02e862d0f7e1fd480783e109761324445888f108a34a46d68a5b0d162054371818f0bae177c529921324ea4964010469981c6045c0de84151126017c321805d0c5a1efc3fa900f07c20e8c2648a2106de0aac15691711c9e0fd490e818f00f605a4503827b0656087410a801f05ce4484460916e8cc7038c0de8643111e224c4458415257a18f602f864300ba18b43df87f5201e0f841d1863d288a198c4188a070d32288220ac643099210545d1865d25ed105620a888b112629dc02f864300ba18b43df87f5201e0f8425d84c9111e0c4451a88450e41105608b888b111e224c02f864300ba18b43df87f5201e0f8453b8415158a2a9c1dd8a6315320e8c38b8a350efe211633c944c8eff222c3168643097613243df805d111e1c866d688151a591c5e370835d1e620aac722875513fe063c50d827b0656087410a801f0376301454444158c861efc02f862d082a18f2321c7bf0c5a151c9bb9014837b222c44780e30c861c5ca2d80e30c8606f4445871711261c84a1541bd8c5a1e8c97781bc8e4318b4071864311161c5c08b86251062045c316888b0f461c84562874f00c2464c3c2811711162a64370862d0d5a116c68f46b99f761ae43eb46258f461c8441082cd14aa298c52b8a5d00c21dfc8c98785108a0c4418e8624908b1b842cb8061028226d44c6896b1f722dfc5dd874b108a45e23d1c7c121e11dfe2cb86e1136a263443083a3110e1e143e0806102822dfc357825f18511c866e983dd28a91c5e316936923b1190e445888f01c61674321945b022e224c445859d0b7e18b41dd8195037a150c31684cb21750a261828c9b14c506f640f862d179a197468e419590c208cc8ca940510624a2c182896b136a295c52e85970dc22dfc7c88a5d25160c143708a570b2e26d44b5898d16fe21841d183af075a2bcc68688cd1162330c4a4857522b2372465d801b01620b3c22d85bb18c61abc3c28887101e204c0de927710a6))) (q (q (ReplayFast.packedGroup 6 0x36da7d4c837107a29e40108a6c9be30f741ef92d500c13016198801f0e1e06b46f8934c927b30143b2842b12793e5e1378f8988561cca7bdc9dd13fe2bdc7b6c0a7075e0b4a7b4c00f00220b544c54bdf86662f7a7acc70f181d333e0308637199d3cc62848bc50c1e0e3442c4c3989e230e2795c7d307f93bae6758cdd230e447a76ec8590c1e241a219c72f08662c8a767c6810e593b2e27985629d2f017c1f44e8990d620d43c78ab09cf302645814d099a121aba73bc5630ace13cc3694e5585460e2488390a49c9b4d741614e358712215c42c8b83178a1ddc098834a9c4b10b436842058c6608126fac39910ad09066fa8a9083a70aac345868d055e049412081d29c2b222c827866310ad383638186770da10a76127829c9bf7222c3bfc77f0a1137ae29c8711095d15965b886e108c215926f0c70720951dfe592877e9bb718240314dd5812a060407b4dc9a0b2182412a904e9b7714cc6fd4db78c12159a6d6c5b50c123a9a6c7c03f044e4322615c897185535d640787651dd535ce2d7858e9ae30ec4169886b0142185c356845b0b1d2cce410887f110218dc5994d2f8c2e18cc9544d2d8b5e11cc2c74d2b89d613c43384d299ba2245c1094d278c0e378268fcc0b01322daa687c2a121b133de411858502c64f924dfc2a1018211e44df4ced88f20d9266fc3930ed640aa652d091027a1a046524cb7a12204f434086a3194b13c4212932f008932162a0844f0ad642443514c7b939200844f04c5d949e00845214c3f86c250c2614ce610f4e3016215872a975743bc0304ba38cfe108c7cb4b9586ae0d440ae8fe097133a2462e92ac96db379c54e4b278aaa2c46544843d15792c0652183b114d92bfe53b85e514d12b76319866a856b075415a4ac39eda33dc1a949f38c1250624dfc1630b0d230653c8a37118a2b4a428c53d0b1a161c0b180c0908b20cc41a8aae8fe74acc02247f18e7e33b49bb406f8e8e01ba3bfc8590ed2362a330c1af008914d60ec8b7a8a5315042b141e78d161f6401d823703ce454a286c6312259142642b88550716362a276d2110aa911a62aa8a9a879719dc601836507962d4a122c045178a36820dbc01f06661fd41e48297235e32dc0308179036e00fc129824504a2503c65281610b72027c07a41b7803e0f2414b8333235e32dc2348179008a06dc2368449095613b42de842102c204e407a44ed8fee1ae2234c041008614d40db84530ef64fac255442f902e206421a43c98b762eac199801f0b762144217870f005a0f242ea80bd01761dfc234839308d615142868dff218e2bbc161880f01b606a41048045082e11142768509095114362dd885107921dfc234846b072602ec05e801f0a1a018414588991f41143602f850d03c612a49858445008911a6234866109db0f2405d8851085e00b42dd877f023202f400f87f10a8a14a4139930b008a1114260846b09da10d2294c06107d611bc1be82a306ae089c02284450a511fc61e7806108de15143f8466188d210bc38787110ef219823f8c645168519862dd877f079202f42ea8851085e00b4387801f08d61514276850909521114893804503524c2c33081e28eff0ccc049817f16611426913843509c6142426644ed8792151423580bb017a16ec00f880f102e10a4a1d84a90a1a278c98585331b4d11a61e485bb003e11a423584a90a6616ec19984ed166205fc39044ed8666024c06d884488d30ccc23480db02fe111439044698b760ccc5988093088a21121e4c42f0b760ccc00f84ed01720a843bf88c100f6024c06d846907921fc421b87f31bc64c4494a43c98a5a14cc03083c910891fc600f83330b7610bc27682a10efe230404980db08d20284254845b0fe21fce72d8821079a18dc3f9446987264c5c0d48209008a105c222915708d214a2461c469095123062dd8333118121d65b68a988eff16ec04b85410ad2256c278925289db13b42ae8179018d13b62dd8333003e13b40c290be805b008401644ed885e16ec0508333003e05840bc81631662024c422804309da116c24c877f1b16396c3f8cde3037e4a523bfc1630cd913b60b08845088a2d52217c5bb066621d40bc8b310126214405c801f2162056c0b0877f269212b415c81a9058210bc215804509da13bc1a992810fe121d62dd833310ea23060c28b3090eb21442dd8333003e024c06d877f095a11a42358061018e0a2c9db477f888a449c02282910efd21462dd8333003e1c243fa885100c211c4257850f2766300c33480c690a31c24199801f0b7605840bc8b3108da024c25784ad09d6211689387ed00891fd60eb828b04351f3620484531a711dfe39e821b082e0b9c0f1473d80be016c145821b13c6105a390d127233a011238bc317137d1ae633b87010d391a66287851b0ce5198e3068f788c8715047ec463d85460b1484d809904a60112316cb0d0aa9189640c8ea28bbf225484341178cee343a019c033022e00844ac91e88ba7051c0a282d2806700848f48021030e045c2ce85f911322f840198899171248b2019c0210b7e26044d189e1159a2afc54d91bd248228dc91187370dda0a0c01980871925167644c85f91b1d12ce7a38a1687c306845844117822e185c01083e127522b421f0c3e1022e185c01084b30dc24ea456344b38c2e4ea431480210b7e2b1c4c089a313c2) (ReplayFast.packedGroup 6 0x1fd4360876716061da40bf828d0126369c165923905461fdc446884d027e05d420b8e3702ba0fac08d84cb27ed05d61458209040e05d40ad80f48fef108420d828b0412081c7cd81748feb0e4c1968297112e302c5d3813726cd1b0644c86c08f03105c07482128403075c1008d5700c11b0619686c30cfe0e4c3c086c1054207648a4914f24724b8406d8cbd0fcb0824210478187260fe427a875f027646e41f2475f808a0a447d046c18d860e4c19686c10e060f943af82a317c213d439080450522108420c80e902f249cc4f1930a8ebf1b04381832d0726445416146c18d861d7c12981ad0d821df23afc393065a0b2c0498be109ea0114148821d01d21082361c89907260cb436191b917c213d43908137174e3fd41f246c3913200e484e8be08d8313d45f045119046206423c858c857f1bb455841758cfa01849fd8f8a80730cb401c812b09e613a427784f502ea0e4c83c867f0a822d1c21a802308ee0afc3fa8061076f22640be83b70835103e5558aaf05062ac20bac17506fa00e409584f31a7213d4274832d0cfe15045a3840f012e0b0401185110e0e3e62288c779165e4aac84244cda2ae453a0bac039025613cc274867f0a8210d40ba82bf8d82206a0bac0390a8204ac2798d39065a41e4274867f168e13d421a80230fea11dc03093730ef22cbc40d92f1210904ae1968e23224e1fca01cc32d007204ac15f84cd089e13cc3c08721012e0ae40ba44cd857e00e4095881710320cb469c8779052e133427484f5168e15ac04b82b9279d133615f8039025634e43bc82970f02204c40b8819065a449c3908045012e4b7c011846d168e1b2c9fd87e50fed0afe01c812b1026205c40c832d177a0afc69c83e50a221df43908253012e1332288c4f50ff113363be8291043a085401181d708da2d1c36585110f92008426642bf865a113c27983e50efa1c84129809702e900e6151832d0e0e1c0c361843709e60afc01c83e50e42025c98e83f9246d00e673c8038857f1c2438184f30e0e1de483d82bf00721afc04b802326151b0e38488190ebe010c27484f50ad6025c15c80230ff210bc38187070ef20cb436186bd04260a2c83e47f991322f823afc7030e121c1c15082a3065a449c3af877907ca1df43908291012e008c98586c30d7e10bc3fc88070b3a1332403d273113210623fcc8131032205c010888d099a384c43f475f8e12204c01c8099012e2c0c02280232616075c361873f085e131c3af80608fef10840ab94088ebf104c842412b80720ae4409881901322c0c04b867d065a05d4095804505220874011846d168e199639186ca82eb13cc223804500462f52095c8130cfa420c40c804309d241f421a8b470d92008c10c40398cfa04ac2a0840f1026420c01c90db02e9103e19682c512b64244204c4f30ad505d619690cf0812256c3c187a720f900e6095832d219e19f458180390ece363457782cb17c618f440c90610ad6108ca0186d10f7607dc6588175027e057420b412b865a433c207812b0ebe0e3c58180390ece363491c82cb027e18f4104841702ba0faa207c7030e0e0cb486787bd03ae1994867867d007236345778be310321b54211856a825705f419680610f761d7c5818039081e2bbc0958bed098e38623afc7030e0e0cb48678665a48e1e0c27985410ad5197e6398a64851b01047bc8a4683fb1e9c33e875d100e138c395411183fa2254383828d0cbe1d7c84a88c1112a1c1c33e8bb10cbe2c7c3d386cb02221fe403041118856421408885dc8cbf19f4614428d83fa225456987070f4e19f4408882315520a3432f86550cca1fdc29c872b1516166c68e8ab5084a3b542b18a9b037a407a146c81103fa22541468ad30e0e1e9c403875f118220c45328b59224642125acc1fd112a2b4c14687a70e0e201c4188a650cfa2d6403081d71bc208a481dc42b27ed2d663af881111821fe696e9084851b22543fc828c85271304395428d85261c1c3d3867d20ca0a340308bfb210907f681d8a4f0e0e1e9c5ac827b052e0a4c1468a79060a1fec02281fd00c20fa429888030eb62b4c7138a651182412c338862b2109412e53c81690302452c92483fd17da4f2a0fecb5905261e9c81d8a4f052e29e4182827b0cfa07f46f0842b0e561d6c5698e2714ca412c460c9cb21091fee3ae8537100507f681d8b59052e0a3414987070f4e19f40fe81f703fe1fec3ad8d8b0e5a1cac401885b160e138c87f47fb84f6293c53c830503761e9c5698e2714ca41fc39a875d163e1fec0bb908b146e23048268aa90bc23c94338508b82ee0e1c83e92850a5619c2460ca4f11820b5403d80a1015603d4500507f8f4e19f4832d07f0e552d6638387a7100a202c3ad853115a62d6403090650eb61d7c3d3867d0e6641fe2158e6110223eac84250658f4e1c1c4028727101614c439a85390eb22afc3ad8ad316b20184545875f0456319454d8c3b20974c4c8424b5983ae37842158b59045237f281fd105078a10726b7c1850b7635ba81dc82503b21c1c23347b39536179455a47b18f661ec4030502b91322e7420d4f4d89ae3592233c67d1e99013e2bb8575016a013c233500f91265002805ca910dda2a5a75dd2451d754016121829a9d5f0c947574fed95ba2f0c319860b017e40127ecc5b51d4d37ae2dd801f1bd53f5604b8faf8b6e)) (q (ReplayFast.packedGroup 6 0x29dc0648aa7159e2b1437089dd134225fc3418a990e9e2dc441a8ad301ee29348a18cc312924aa405085bb15da286c34a86e50f263eec29288db125e05340a280af22992bb600f8aec89a7178c2a884d30b8d453648c88cf1636110c142855507f60c4404748db99862bcc46d89191d5615542a985e30885450e5268b710dc2268430b861d227f2eec3c290071e4720f453140f7954e1d3c56286e116e22a644ee89a112fe0c1489e8bbb0f26231c45a80f728722dc42b9920e81ef0c1456286e10e9e2a640648aa713ba25fc6618949255215d4050801b0b76116c7e888531436007c7a88f2301ed44f630e912d8166330a895c82b15693ca60c18f28a17742ec50f51299c56161a891c07b014203ea667cceb07be333a372c6e51ac944868e28a92a19f1084867841aa22b420c3474ba593962e920ffc76103fe441e7c081130eca272c26585470bb9440e42e86a521eb0d6c9c750db830a16ec336468f80c21eec347450d8b5e143209bc3c10706304c42b84f50836106409b824f008943660499238a19f09a489e506d959e20bc83680211561431e04b9258a18721643098906a17b0f1c20d50bb94460ec451b50b980820f945fc4df788f237da160c13904a20b041ce50b194e620cc53c507f9e7a28c2565ce1120fe2b2a846d0fb1b1a1ddc84647c7854a0f5c1a688810a363fa43e3827116ce0d641c68118a13b21145668839156934ce3198d32a12720ac53b508b90722b22322c6450f6a34ca83fc839156541f63df87c100c141ee63b8a7e9e8728cc7a18a2ca0cb01ec8b95061821e14ac1a981610b1d3b2633e826f20763b22825c60d1739039607282eaa03f1b745564c3582c644aa219c24708652bd661a860915ea36da7cecf9d1fce4ff48c3501794da0eac52c4fe79dc22f8480b4fab9102059443f4f9b87a210727ccd11914be20f45574c3998722152133c27504ce201272ac2a307123a2c1ab812d1ca93e2e4da898d00a53d0e5128c77144d3b9e0c2889b08413a1641182a1136602f46bf8e848e171c2c9d24ecda7fa3732759c24f1b153a9614783cf083d04c627a909102613a5e50e8833142d3a460108e7884870a9420b8e9104860d42748c2a5053609941a84dcf9b9e362a746c831140d39e64158a1c9b9f0e546e74e5390b610049264dcd904225942098dcc974f061444b832f07262e9c2108ded052a302c6c58e189c8306142dd86748b0318242c04e378cfa3aca711c33126950ace15980569c330e4c44c885a9bc3109494e46c987361b226e6c63700c135ee2a280569aaf1d845788c8a9a97352c1cc839b178a35226a5c88b196133de0498cf69a93362c8274cf7864a0b12658c85710b21ddc6c541958eee06525f0c63717c1198633082c298530a8c2128ee697c7106c210826905352f8631c806097ab058c0304bb19ca629923d6c32b22ed1eae3d587ad00c12e967d58ecc8dbf1b7c45d8e8d1f190c361868d4a8e2f151408b42b18b4a022c3a4855501160c5c82086870e2e0ac40948f8c96b31b643c88f430fad2c9e02e8e9695fb0a8c1ab420b8f76082a4f8cec706a526fe1e98fe692b7025409e8566929b0a1c37881ec91832bf46e541e78db23e0c3a481e6900f3a941a9415d86ae0d440ae83e88f0333d455746c987ca215a098c353092a04c402246c78a8e2e92361c89b1a91199644788111c81144622384a689d319fc23c92a50c6213368e68cf72549116661d9142857f0554336417f82f2164c2a0919102fe4bfa15cc0990c16159a0bfc82302fe045a0bcd26d0a8a49b441181790b26163495281630c5218c431980610cfe030476487bd057216946ce42b9940220d44fa428d8cee1c04104421184a606ca104d3f327c905fe4df851082f349b423989f082eb0afc55540f58cfa10ac332403981ea0df401c817502fe3e0439a81ff02f108064a6897683ff008474880211bf905e61be83c9276a377455e8a9916221a2207ac20101ea00e41e4817502fe3e0422c867d085a10ac0bc82530572491c59781ff0e66421476692ab04522be20ffc67d0d8e206a0bcc20108ee10ac216817502fe3e0419681790f721ef435e86c900c2085414892471d9a42120bcc32d100e080423b84cd085610b423c80f500f605d40bf8f81079219f401c81ff0d9a37343998ba109ea1b0c3c0828b0422018411581791d9a05c41048bec83ff080423b81d700c205e4266842b085a11e407a807b02ea05fc7c083c90cfa00e41968dcd0e662e8427a86c3160e3b3420b817117da07fc104d1c701fa164c46085551fee256a100c039079205d40bf8f8108b219f419682010f7613a4263828c840300e41e4817502fe3e0422c867d065a082427488070d961b540eb820100c21cfc1e89084948f20f452a495b9af62aaa460cb271531201e40982c289d3094c3fb8783102213a421a420981ea00e41e4817502fe3e0422c867d0e461ee41048811086908261968209051b10bc16142098cfa0ae484a881a840f0f141a841f78f7a018207ac185065a05d40bf872109d20b2c7c090cf248e2f8c33e828d051608240fb82070d9a4f8c07a87b900c24bb484247f78d9607ec36a47f58bca2a72146c32d082e0a3416246c3a01209bc360c3c500c10a3633e82a3260a402439987b9210905fe020803f0722024c8dc878282eb0cb41c986c30cfe) (ReplayFast.packedGroup 6 0x18a432889c714ae28e42cb8cc3121202843a382251c163aac045909f13d6013c5298aed140d2e962fc8b418cf2509c5a08ebe96e720dc5308861245e38b49748b730bfe37ca5b9c5ff0a7e1cd40ff87691606296c5d286ed0d1210dc7eb931f1c0e04e43288ca8938f4ba471685f910c248bc5b983b110d60fb46118a2125d238b42fc8861245e39c41668a61258e0ee433e89c714b6345c3768795076225ac4c68ea311ee23ec7c58cff015a2be24e3d4271d7e063c4e34ea38f1e0ec43768fa719fe00ec7a381d098474ba471685f910c248bc73882cd12d626d44c68bad161e29845288b89258e428433e87850f2a420439a81ff1606296c08e86ed16121a247218fa71fe210dc01d8c2314aa3e3421f80ad1cc939c61828e57961e2942208c6c5082136fe0ec882523060bd26d2c5e11a7534be2a289b3090e07547924773852e14e43888daf101a1d6c3b5877318162e6436181830a3639c48ad841c99ef06ac6c54ceb8c6a02ec6964ccf90423e721f0c74907c1217e0108ddc8dbf1c0c1e5885e809f312c18a819f0dda3d1c656868d0e9201bc36f88c91242013a5dfc88b199e33ac57fcbe111052be6345819911452b9641b8a38959f224c72049bf82c64552243c5b11cad0c0624084870aa1070e18081c283cf00d40f345658b3615923e3c0210f8d25160af9162857b1bb415e48db8b423bfa3aac54522511b6636c8f828ea70a8467b44e98a8a13a22efc6090bbd1bae36c92c28d2b151c57c46278a7a1d4a300c02121c9134e15289be89770a8475743198a823a8a14fc3191f2909e657f8a6c81ef169457240a583fe3e043b087590e6a2b3c56286e1014a03dc53b88db15322efc13c85a50b4227fc54484bb14361a54143878524be36941d187550dd60a7a25dc18114ee200400f8a350c02293425d908520fa18cc26945e38f7e0182269c81f110e0e8c9d780a1189912ee31a80bb08d6163a13cc7611f0203dc53b8dcd158a029446d8bbf03fe2acc54c87590ade2b3c37089dd13421cd469785e304f23bfc2a885530dca1f843eb8a89086e286c13f878524be1e443c7870f1b4a18cc25d84d31b7e050445789450c4d36fe33c80610a8a3e5c5a144d38a5a11bc25344bb8bc6154431983a3086e3bfc544897f09a620f403b8a631676401c1ec8a4d00c20b4425d8f7a9b4b497c40f8dbe9a5f1d843ac8acf158a1b8446d80f7014a2efc0ff8735210a207c69787d91b4a0e8c6dfc6331b7d36963b08759159e2b14370873501ee1f643c887930f0a3e0453b8dcd014a27744d0897f023a0fec1fa8755149a1bac51a836b1b4a4eba375c6eb014937562a292b88eab1d8453b86790c66401c5318755146a15149434dcd86360c741828311143627fc5268a35012645ca697c7590ec23e0408e81ff14ee2b3c84289dd134225fc14288bb116a34bc3c882e30ec21d6456787d514ee0a1c40f86e103fe2acc3198dbf074618cc0a08785107a298c80383d9149a018418282d305a2028405386ab0a1a00642488a889a5f1d843ac8acf03fe1b84842881f0d5a116c3198de8977f1d840ff90850b5e1d843ac8acf0dc22a642c98a7703fe2acc4ee89a112fe3e0408e873515123bfc6978633177d34be3c287c10f7e1f5c3ec80610a4205041714bbf903e221c2d8876103fe2acc79183d716760f64060917a91b702942d480a50a7a3e042278dde8dd7207c3b081ff156619e42a2883d2572298a07bc761014a07fc07b84d19126421213cc5e309aa154207bd0851b8a33743fe40a58ec22a9c07b89ff0b3e07fc5598759159e2b143708f810e6a20d45698b71014a29341858da9015631e430b861d0af22a243758a771126236c268827891b71e1444283a3166d09e60c186e10e6a1f5c634851f143619c42f09091027646e413c46eb93fe02ac4d0811d09a20b5454c86ab177502963b08759159e2b140ff8ab3154e3e0407b883515a620844ff859f0dc2268408e873516e202942bb8c790c2e18745448d1914ee134489f8a9889a3182c054c5411fb102963b081ff1566029437590ea814b1d8455380f713fe0294054859f03fe2acc5628b710eb22b3c37089dd13423e0408e8735106a2b4c46d87d70fb22efc58286ad0ae613425dfc25904fe2f8468c8a7689a32bcc45788df126a134246dcac516e227744d087850f2636fc5998af3115e185c69788930ca2195446f893518c215d453b845b09a21b9450d870f0892129a268c52509a2135c2e3883d02111bae1eb8f2281ef1d8455381ff15662b143ac8f810ec61cd407b8dd511b61bac2dd8bbf149a20d45698dc1912637325dfcacf154e2b1454489dd12fe1592375c0a107da060456789dd13421bac6b78a1b177e03e417b8329149a02cc0e38c6905a220f46e04bbf959e1b8409d883515a6224c720851f0a5a1f843fe827b20b91bae0c086eb177e04ec794889321d11bae54484611436009407e83290dd5375655385930e9e166c8a68a8891b71d845538dd50b76236a6e6cceb1b9937567c081810ec22a9c0ff8ab31baa450c41a857715a6185c4498e5b0cde14b484887fd0835453604a860b08aa15b28a1c2f706520ccc5268d011435375655388db98f22a2207bc181154e2b3c56286e1023a1cd407b80950c1616dc2b684551512166c2309457012a16dc305856d086e375400a848e81ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x433c1614c85858e3214165425d8fae1f8411b825d12093bae30c861d118d3ba63848c029d4711845334c85902e32126accd8d0732184c6c68bc5035e356416488171c9135666c681af0c262f142b08cb98cf61a8a50fc749161126be0218775135d280e4118b8d0b6602ec14692a48c8f287c5018647145e32e485d92889973279c51a8a030c8e28bc50f8d59145e288c4ae8a211116423c3bf8cb89ab331a450f49e7905e28ac0108d588c8f3a8c323882f1469191e75189e71446287c3238a2918e6288478b8ecf903a222c71087c30f8a3ae65f091e700c1191e7518ecf1116191c75c4ecf9e2e3a8e5158ea3143e279c0108a370a9a288a751ca2b1406287c51193b1004228dc7518a2b1452008483f87851446008451b867d1f4e06ec757c47920a53a8e50f886121764a2451789e7106a28ac169886b166e028430b8a291046150c23c85908a1718cc5a1850b21a539c608c83549caf1e4c97a4e439486179451f4e21910221fc1ec8be09c0f45f47d5905500c1376e4fa808b151d370e68a8bc29ae3007c29c85bb215e472a288c46b0a2116ae31885aa992f209c31a8c969a8b1acc13086ac9a2b34542c34d31864a41e266dc89b052e336a68bcc3b210d336e29c8e20996f14c44044ca9911e35e45f2cbe110fd29764118a5c893b1bcc24943f3829e12741f9862297bf05141fb42e7904a0b9c33f86d4974b09a40304b578e0e076436748099122202231fc63f0c760182460c32b118108264118545239a161c05d867f0411230605e847911812c36586921e96832f844424b0d80422b2a576c8910f5e0f1c6ec4a6182b6046252ec5a908f6161a4e3c17d1f351a46638806f03421a42499c8951bb5135e26f84d715f2398c9c3487b8b622baa3cfc79f08bd217e1948ee68fdf061444d8bde8df73f042a88b291f1d18b637d8d648b8711cc2a186292549152e33d8d0e85130614194841e809f1c446bb403d809e00f4112c2891f31013e531885f24f500f60278a65111600f46c5822514b62e0c219c251196d089601e860914aa013c532888b161e08145308a511fea28840518a3905f225ac4da898d17ca39cc76e835b20b60ab40cc808500e62c54037403d809e299401e904e809f2c3c01e88411c5a17e4112889516e621742198a21009e296c33c8ee9284d013e71685f9007a21045878225112a2dcc42e843314422fe426192f714ae29540279265086e10f427b853314a510ce52a8a51106a38b415383111b122c349808aec844b00f480e8e2c807b2c3c528803d01462994716876114b61d6c530876716061cd45b98a55009e08945108f7905421d4c4f585a516122d5c2a94225862208946688a5716ea27aa051c821177d00f65288b03023a1da46c5876114b61d6c39a8a3917ca39c401e888b0a960e8c3168a55014610cc52b887b0b8518b651c8e710ec2296c3ad8a610e6a2c0c08e8be5007a222c2a583a305a206ec3b4900d16123fd46a28a210d12063c4da898d009e319478c8a5314ae34c475d403d94c229443448b09147226d44c68a6517122dcc4e38e431fe229540a7803d087e39922a5c7350ec2296c5f28a391ce21d6c5308a510d122c24581811d136a26347fa8a210342152c53290351b86297452b8b5918fa399426a87d70f0a10ca2a5c9c70c2e2e92219c0211bba298c76e835b040a3fd452884330e6a1d845819091023a04e42a5887f110218cc1d18a570b8700846ee8a63177e28e452d8edd06b63fd451082f912d626345f28c7d166e33341fb80b102de2be4473454b94b6298451089b5131a2044410881d15b22b5458482ad0d1210dc043856b14a910ce76e8d49048e3b3a102c75b0f52018c3078d8b08663b72051cb6b1dba215409c8b02809f2f942f0884112d626d44c68549168224cc0278a57086e10f42a5854f14a61fbc510820513d648747b18cd7025208f43168e0b106a170c532807911163bac0518a38840b32a47168a65111618cc1028cdd24860182654c0210c522e945324b4197ca411a027cbe50bc221044b589b5009e168465692cf1681013e4998a5717ca17840278a211fb6222c5328e2d25ee10943f7404f9952222c532804f174932a65f28cdb10a924ce5f285e1108225ac4da859712664b3c3468b418d121cd411f8e0b106a413c532493397ca10dc21e854f0fde28845a083111cad1fbe52985e1108225ac4da8fdb175a2c3c4458a6114a2299471688351266047458187ee9267382c2f98749050a24ec3f087d9126640ca5a0c841161a0ab441a835b14ca222c76e4b0d94c6165c611896b136a296401085f9245e2d0452d8be51926089470581a11f4a1a32112c597004248bc2fc8b4114b62f945328c23136a26347e08b290aa24d8c586835b0d161cd442d8547009e48c41124c93a08e38ca5f2c6d70dda1b6c3798a6114ba294c44a875b17c9308e0468c92974b38b4430922f25d217e468e4aed906e38b497485f917f2288452a8861245e226444a8a5114c20c445d28a5b0dda013c11285930b4a27942cb89eb14ae2bec5ba8a5d147224263c78d70844b4ba471685f9106e2fe45108861245e22645288311174a296c44a8a611ce60f84376896b136a263441a882b12121d1c1128e0b18ce4d8a027c83725d222645288311112a298473983e10dda25ac4da898d106a38b441586170cb2) (q (ReplayFast.packedGroup 6 0x1240258027181e4eec2ac86d703ca01a4032921903e63a0c0dd818f1bfa2cb475e89d90e36420c164906386b6418a841c2a3136a11b45c2883713c13af636b867d00ca01ac3d387050daa3af44de506380d201ac98a89b907263d3e79d89dc965b3d3c16482c706b62cb498a89b9065e15040bc50158a8a15044e2859713813d3e2c98819137e27142cd8597137a27042238568937f19f44df4dfd80d2019436b81f303763a0c60781e524321564014802b008e01240258027277619f46fe88191e9e164c35d89c5137f11e436a8587137e16327a7c07b00ca019c7a74dfd80f61b5c7418065181e079490c80290056011c024804b004e4eec2ac80671bfa3d3e06c89a5012e27040e486d700d201ac63289bd0e0a1f844ec4dfd8d7627142a28b2c971b15145c646bb8b3e165c6f74559805200ac02380490096009c60793bb0dae19f40f2806900d6204440988250d76208c4d889c5061237f44de870513b23c7c3f092191d061cd43a28687031e277479582c910ba01ec2f085591f82167c6f7c9c1012e26922acc07b1bde15644e04f2b80ce0d6c1c98f2b137137f618480290056011c024804b004e4eec0f2806500d6166c90c8e830926063c21b843d138237bc164856b212249fc395872d09ce091c0224def80ce01ec04b903d1349303e36b86ff0e0226f46078825104626c44e283090b3637f2607cc0f0dfe276436b867d00d201946f789ad062a07cc0dd90631e3d37be38089bd0dfe1b5c33e8def1bfa05fc2d0869313824ae404b8faf1d2726d470fc83113b937be18f8def134937f64ec867d00d201940358e830926063c21b8c110d4537be60782f706360c244dc89b10542425c6bf8c37194319f48aa86d4986f19f435f81db00c2131c3954c0f8e0226f436b845b169e166c23c89c4969f019403584908d2716842a089c08bfb20d44cb411182221bb456844a1831e37ba24ac2a121510dfe33e8e9286d30cbc77341e9908237f48f6908504ba210484291ed03fe2afc6fe85fd163e2b443768375212a07a4882837f2122130c2798b4f25ba0d0c1a4834700c24d94340873f27ba4fdc22d8785210d07a64209095210a47b40ff8abf1bfa17f458f8ad10dda1cd41ba81e91536268c4f08369054a0a8c51b924116121a2421b81bd010e12841568aa9108e3c621b4c369202a4c8411483c306a10da62659377092a0f0c8ae80610bae1eec1b445fda10a17ec0898f4e86eb18bc9e2425d8d02132c6f9929d139507a66fe8841210a30dc29f91ed0bea4b7403083c3045209640f48a1d0d262a2c2fe81ff157e1bcc39a854907da26044d189e10d161a24650818f086e287c51b83751402097456891cf163e044c99643758bea14fc2db856284bb1bcc41785a7062e0ddc1ba8ead16360974425852109120aa457980d5028a036250fc32d183107a63498a8b108242148f68dfd0bfa07fc55f86f30e6a14fc7a38a3723ea28042d3868b0d1207a421b85f517951a4e6fe91ed108242142fe87352106287c55f8e1f0d261a222fec681099617f250fc67903fe287c6075083908242148f69083157e1c3c33c81ff181d420e42090850a7e47b46fe85f5186e44fc96e80610786450c8ac8ac70cfa1c24841515999961a4e21b8692a287204c5f89384a27f1cd43a28cdb15a144a6148804497e316d44088bf097df011461d8beea22716bc2e150fd8ef61dbc9724cdd99962b1a662c54122710a2614b889b05111e6e4498cc519b90f8e31988930f360f8a87cc893103a1ee443f4cdd912621fc20985e287c7224c40f8cdd07c5370e319881f0b52370a56ec88f21f216a43f38adca1f3223c699487f910221fc1e78be09f4b087c7d250eb9e762762874c9e121cb1e3c3ef50d3862a0bfc18b89a91362269414b83cd05112e7e37e848e963b22645cf428f851e226c0c28ee7083e42448b04615808600fc30a436980422b1c8698aa915a20da455f89cb0bf217d45698a9b0e8a43942d08a8b163a47b421b84a0a1cb00841b48abf15361b6c2f091ed0aa21fc621b87f0a1a700841b48abf0db617844e585f90bea2b4c54d9265086e1fc48f650b5888e026c2b44e3b865640b21b4c02106d217e4569436980420da433c91ea86d30da442089cb035638ec9ca4369804221044e5882d1c762b349ca818f035e49e41b44e3b804238ea857c5a50aa538ee0ff921e9673045459c43219c762992183c2a123f907a60c78aa91bfa0df41518c1905920bdc196832100f628745278307015607a2843c6ad158d287e380802c93bf02645e2490d921a43e4861492b8a7e4272486c92b10a90de60cf86f9062a287c45f88bb121a22d44ef8378a103209405e82f503b641740304c378bea04543178c36a0bb16c42a28c9686d328745328a37062a0da280ec83714b10946128813900893f6655785e515293f1e299845309613eae33c8e8f0ec2257c34e8fa5884a1cc27cec2a121693e6e2a085670ac6025458190fc8bfb37cc94e85fc9f2f025c5734f95a2d60d427c7c05f00b619227c5cdf1229d0c1e5548307149d3e0e5588789155d13b6276868c9ef7444c5634f638f4e1cb2088c6831c3e1b6c0888ac69e5320d45684f239032158a781d15700c21fb40ea8f02985b1c24616429b817a325c72c8b6f236909361e68329030a0a2420d824d05363f1c82a4eff8726) (ReplayFast.packedGroup 6 0x45c62986e900d20194033806b06363a0c6b281f3262a0fec3a281c1038e0d8c0d383bf11ea23b220ac9e1008e0124014804b004e00ac08b8c530dd201ac445841513720c6c98a835b1ace215a20ac0290056011c024804b004e31ec587883927790bee0f981c7136106e602380490052012c013802b022e324462941b5808e0124014804b004e00ac08b8c5300d2019417d88a8822f1c6c4d68475022e204c40b806900ca01ac0da89d90df23c6c271818f0fc21f7c0f987350f0a06ec35184230da906d638d89ad097226e423a81b50dfe06e420a8ba283731c6c4d684b9137211d40dc8ba393ba1a6e1b7931483731c6c0f28117036a1bfc40b8e510d36225461c41b58e3626b4014804b00560124013804703724ef40f281b489731c6c4d68029009600ac0248027008e06e49de81e5181e276425c81b5a77633844ee81b5186d12e660789d90e36045c40b81e50dfe12e437e89bd089239425cbc831136912e660789d90dfe11d408b88131032205c0f284b90ed627744188e83136a063c94f8ba3172d12e660789d908ea12e47344c0f8e3626b423a8029009600ac0248027008e06e49de86f91e360a645d3c95913b91c6e08b81b90546089223ac117062a0c244d682a11361045e014804b00560124013804703724ef408b818f08ea4eec38d828313b11c6e014802b008e0124025802708ea4eec37a936b0e36277423a8117031e00a401580470092012c01393bb0dea3a0c18d831f13722e9c4d2471b805200ac02380490096009c23a93bb0dea045c0c781b919924ef225cc18f1d0511d638d89bd0dfa045c0c78e8308ea278440e81170cee0bdc18a830906360c7c4d689b1137226940d79137079a35fc6d380610972113423b8f5b086911d638d89bd0dfa00a4025802b0092009c02381b9277a11d44ec87891e3d11d637f871b137a1bf408b8677031e3a0c18a830906360c7c4d689b1137226940d78825176a337c6d385470a8a15044ee876d139227144e0869d0bca11d238dc029009600ac0248027008e06e49de871b103a23ae41989e08e3711b40dc81170e3619dc70b87af13c200a4025802b0092009c02387db90664ef238dc18f13b21c0433b86f90fb620944d883090e351f6e03480650da206ec0f746bd906a272208bc029009600ac0248027008e06e49de8117181d0a66034806b0df223aa08bc299135a0c54014804b00560124013804703724ef40f2806900ca01ac20a86d7186e276478d86770e0226f40f981bb022e12447a4845b086e1a8c39a87db0f0a1e2435e9196822f0a644d68315082a1b5c78d8701137a166c34981171389105620a89d9186f0c54014804b0056012401380471da64eec0cf86f51d05105618a86f91e3619dc38d4299805200ac02380490096009c0dc841505322772475c7390fc1105661b841500f623ac014804b00560124013804703724ef4032806701b2269433482c3065e0c944dc89b119a60ec441c8c7a986f0bdc18d82c3072626e220acc37134a0c7c20a4def8cee091261bcc3713720c6c1648cfd86b64c5261bc029009600ac0248027008e06e49de832f15de303e41689dc91d723ac17b830906360c7c4d889b9134a0b1c35d86f1138a31444de48eb8052012c0158049004e011c0dc93bd082a1bc44de86bb138a164c2e1883913911bc62d085a71bdd10560dc841513ba0b24334c35b0726156698a89b8882b00a4025802b0092009c0238299905a4ef20dcc29913ba1bc40f285590372105461b867d00ca01ac87c89e10cd2303c22d8491137a3e7423989c51a7a23ac4e44c0f8cfa39843658c0f13b119a62c98669137a00942d085a713822694197818519f919a62c98f9d0cd213a44e286bb0b3e26941979079224e181c228856c8cd319f44e081790b2e27143348ceb22a937b6034806b1e7530de37c86f50dfa27644e689bd0eb230a622486b8982302ac06b44158ab219f44dc831b082a273438d89d90eb23b54734818f1d061bf422489bc8e3701a403586f909c6063c608869e882b0a644ee806900d61bd4875806913720c6c03286f50ab207cc0dd8467082a1af640e89e0837326b438d89d9005200ac02380490096009c0dc93bb033e1af20dcc71b13b206e42ac867d00d201ac34f87350df21f82607c7851e3d200e0348065062a3cd238dc1b90e36399c4e6471b935a079434186f5062a4862378c81d165906e64d6867d03ca063c4af86f10372094c35e8f6313b11bc60f2895f0cfa1bc44ec87591ec51bc64d6818f0d7b0c54271c6f91d050a6614c89cd0cfa15643b0869d086e138c0ca8c29252230542f08d591382499438b89c489c707942ac82991f56273214cc29913b21bc434181e500d201ac27189b90d7a1c6c3f08f1f24321cd479588568e370c7c1848315134a26c44d690d90726241a35ec4e3113226e2271c29913b21bc42ac867d00d20194035831b0fc23c7c0f987350f0a06ec395842b0d9d0a662ac81e50dea0a64444889713c226e420ac31b0ab201a4032806703e60fec0dd83b108ce20944d842998cfa1e9c3ad872d0e562014401841504ca138c14c8b9d185515666fe871b05ee1564607867d03ca0c6c18f8309062a26e44d289b1135a0e4c6f682a105862c0c6bf935d186e328435e90c89bfb277438d831b137243e4596c82b13c11c6e014802b008e))) (q (q (ReplayFast.packedGroup 6 0x3c942d2923f138114462c9811713520a244d285a50b4e167c4e089bd138a1c4429c85108ab30f041e68626856b0ad44f08559078206d22accf3f08ea26b401c85590e4227622acc117135201940338289134a03640458bbd13810ad608b89a91126208415a8be12786342c74944b180d201ac36f8f3a88eb045c4d4832308ea12c42ac46b188de37a224ec06500d610f424e4559934a11d408b89a9007201940338559139a235c8b94559934a11d401c806500ce2e044d284750542045c4d48323007201940258049008e00ac03380270052452462980d900f60b1401c86db06b6418c4ec86b10ab1152e191870f0a9511d608b89a90072164c23a89a50b4a169c2cf89c1137a27142a08c97104e16ac03091450746455c8ff44758542045c23a89a88973150425c47218dbe0da237fc739277910563768dec86d31c8478f403985ee045c4d484150dfe26c417f830b060a26b44d289b9030a00e414b87ef06d2449c1c989dd165a14de29b889b1d4a0f445f080610ce213d44044039822e26a41e489d9007227844de86f700d201ac3cc89cd12b227743f0873913aa43e41f187508f3301a40358ded0fc2277439b8b0f13a900e608b89a9079226f44ec86f700960124023802b004e00a43cc87890f1e27544e88b0f007219f44ee86411bda4eea3ccc11713520f244de86f71e3d1bfe20a82f700d201ac37f89a5062e0c744d689b90f321ac44ec86df0fbd1ac644d811713523b344f086b11e7d1e6608b89a90f0a22a44ec82971b5e26f401187990dae1b9c61889d08f33045c4d488a913b21e146d789bd0542200c4f0806500960124023802b004e01ac0148f49092210dc22d8b5718a61d443cc89d51ec24eec21e89c10a8216a4624812a8d63226c14b81ef072606a43588d8b0306302c70c48a9822e26a415087851006278436f87209007224c1e682b516811bfe20a82f7022e26a425889ad062226e40c286ff13b21b7c78f87850e42278444983cd21c62d02390c785022e26a4032806b0f121e3c4ea89d103b2209433e86d51806116c384849113791b7e08b89a90dee1bb437089bd139a27448c186de8dff0bdc20a84b1135a0c444dc81171352226c3f790d30782189e0da89e08963045c4d48d2f00d2012c02480470056009c03580290962205440885410c4e16ec35d93bb0dfe1b5c388870913b200b46f687e11392277439b88350e3727545df89e08dff007c213842d09591aee3878d0e8c4f045c4d48627139a138c68744b1822e26a469782a1097212c431389cd0a96138e08b89a90dae1c0c3a844b1822e26a415084b909c601ec4e0806900960124023802b004e01ac01485bb003e1aec2aa84370aa6178437f93bb09621c4438489d918a61f846f68f1f0f1e1cdc4ee89e101462752258c0290056011c024804b004e045c4d485bb003e1bfc9dd806900d635c425889d90a661f846f6873517f2277237fc70f1f8e06b488e86a48d77045c4d486d71ae2276437086ed13a232fc4e644e39382045c4d48d2f138a012c02480470056009c01491732776189c27192588c4f27044de86f32711138e0d485bb003e200407d8045014214cc222827d095112e604b89ab035244e220ac117135210544dc831d060a0c444d289b1135a0a8423acd2f138a165c35d89c1135606a466244158b260bdc08b89a9082a271423a89bd0d26169c2d089a513820a6c4d882ff135a1bc485b82b90c0e1c8223ac117135211d44d882ff061626b41e489a488eb10544e288270b26045c4d4854508d6325c5758587134a18c418b806122ae45144d644158b260bdc08b89a90b3e165c2cd89a5138226f41e4801f030a35bc4d682ff136202e42239015053230ec78182fb8a5a230a14cc117135235bc070c44701c107ce2238f2283832e748828e92834f373c83b4117834e045c0e08f3e822f069c02380490052012c013802b022e314c37489d90f1e3c7a0f7c2a1072647f20e0c1a7211e06d641b89b4834f07bc0e089b9063627840d389d9036a277402380490052012c013802b022e314c37481e524321dac67e88a083df069c4ec81b5175a27720e0c1b513ba069c4ec89e11112011c02480290096009c015811718a61ba40f28bad199e256471792188373169c2cf85a5137a27144e08539178618cc3138b6903c2055403041b5834e27644f08047009200a402580270056045c62986e900d201940da89ad03820c2418d831f136226e44d28c09112206e405e8965014206ec4e2861703de330c0c790c7138107060da89ad034e27644f08047009200a402580270056045c62986e900d2019403381f30376071c4d882a1104206e44dc931507f60d6c1b183a3136a0bb417a8c01064a437c81641b990420a844ed41b5834e27644f08047009200a402580270056045c62986e900d2019418a8831036a07cc4da89b103760f5c152882105ea1a6c4dc8891186a4f0a0d3c9e1008e0124014804b004e00ac08b8c530dd201a4035841513ba069c4d681b9100620c414c89cd0376071c4da89d50cf226c41eb82a510421f7c3f082f50f0a1cd4396872b200e08a42898bd4834f10544ee89e1054e069c4dc87cf03ca224c0e08309063e26c412689a48383011c02480290096009c015811718a61ba40348065053227546e082fa834f10544ee8047009200a402580270056) (ReplayFast.packedGroup 6 0x6e44ec86e10fbe1e143c789e1078e224c44041b9872e26d408b89a9037227741c188970ee506e608b89a9081626941cb89b5007201940338471014206e406b4471822e26a4205812b1082269444d8471037306e45964471934a07cc23a89c50b5e2f34868908488170a5c3cc4397872e387a071c9d5139a1c3c07143978a22102c5ce839708e1144644b888d13b210544f04471822e26a423889d90e220a5c60593a688e31b8478f878f107a31ea205c117135201a4035883713c2223442b87350dbe2234388829717e614bc3fe841c836b1c3c0d682c3102e2f22095c12b036a0f2e63d883d136906d609581b4878b336c3b98771173906de23a89a48257045c4d4804b0092011c015802700521d741d1812b0fda26e41e183c5078e01844f081b7137a0f2c4ec841513a21c2423886cf0f761f6a1e5c75d07461fb44dc83c713c220ac25841b787461fb44dc83c713c20f0c1e2806103e6045c4d481b7105220d44e4840b07962762205c06900d61bdc3f088330e6a2fec4ea43cb8e0e1ec444d840a836f1fb44dc8813022e26a4032804b0092011c015802700d600a44118c530dce10544ec8297092220cc22d89d50f5618c429892170a3a0f2c58f8727220a3dc4361412b8eba0e8c01c81171352012c02480470056009c0148593025627042cb85a10b4a27144de89a51046207c62989e1082a276438885392396160c8e191fe82571d741d18117135204ac40e882313c227142cd859f137a269438488a913b243bc0db840682571d741d1812b080f1fb44dc412b808e0124014804b004e00ac62985930eba204c0f9811713520f0c1e283c700c22784414841513b20a5c44d86310a6219ac20391c30c0e269409585a7137a14443888cdb27b208523ccc33319651d761b4879906c91056034806b0eb90d9601c8415138a207c1b289e0882b10540f989b10072045c4d4806900ce0fec4dc8475134a007c1e485bb0ae226b40508ccc915300e408b89a900d2012c02480470056019c013806b0052164c2cb89c10a222fc49dd86ed0fc220d41fd87350e8a08844dc920113b92026034806b0dce4392098c383102604c220ac9bd101e07cc4d88039022e26a4034806500960124023802b004e01ac01487990fda26e414d89dd101226943f789d9082a1bdc3f08f1f139a124c2488735086e1a7416887030d56314a404c475138a207c596480388ea27123f6c03919a51e6601c873d06cb0d948ff475d8f1e1b843ef473d93c231ec40f89c50b2e166c4e089bd17e21c6c390d0ff20b1144638790d486d3012c02480470056009c014836913c231ec010881d18a614442ac871b905e27722acc88b0a11144639a806900d614444e685590dbf2764313c6e10fc115663b587591595144639a806900d61b6c3f0883913b220bc4ea875b13b911d60f989b1007201940338c10879701040258049008e00ac01380291f021d9c3ae93bb13ba10544ec436983e626c41d889b906cb3cfc14dc81311320e0c098c509026221620f9c039022e26a4034804b0092011c0158067004e00a423a89ad03e626e414d931507f61a6c1ad835d074627744da82a506a60f2c1b289e10a2220948478c5313b21b841b44511822e26a4032806705da0bd419582e486cb208488f836487970a6c08b89a900960124023802b004e00a40ec8c530a22276437083cb06d220844f0451183e626e423a89ad00724c541ae89b50d3612c684789dc8797011c02480290096009c01581171352076462981bb03e626e423a89ad00720a6c34d89dd0dc20da458b871a86cb0bb471d82f485370a6c4e285971382150414d89c50b2e27042c981f3137211d44d6803900d2019c98a83fb0d360d6c1ae83a313ba26d4304885d054a0d441a982b5849239da14dc59303e626e423a8039104e0a6c4d285a50b4e27044de853d0b56325c03082b5136a0a941e989ad262a1a6c1ad89dd13e236da15ac1f3137211d44d6803906ba4c5214dc1f3137200e408b89a9017a151482e84870c6201848c282998746334a0f9c29b053211d44d6803900ca019c15a89a503e6036403d808b1382150422a85b50ad107ce14d81f3138a0a6408b89a9064e26f401184b113a207641b291af08b6276436f8b4e856b0a6c0f989c50532045c4d482b5137a12c44e883650e06116c1e58b4f05121b7c4ec44b18dce11845a742b5830a0c9c2dd870f1ade007c598932901723f1c022813902761cf4030852d1c52436a14dc1f3138a0a6408b89a90b26167c2cb859b134a27044de914d0a821c3c994845883e7045c4d483270536277415a81f309620a945cb44b1822e26a4413803900ca019c177905f05cb02849cb41f3822e26a4193829b13ba0ad40f98626856b0f045cb429b92b20a660258049008e00ac013802905320a944da883113ba2c3c41d93bc83e711d440c84b10b26045c4d481f305ca35bc4de859b0b42271414d89c083e711d440c84b10b26045c4d481f3056a2712258c593134a16942d389c1137a111c6ef90b4856b0c9c05e8b8b16de3c920f9c593022e26a4193859f0b2e166c4d289c1137a06140f98c3b0c0e07043f64299805200ac02380490096009c9dd811713520c9c15a85590a22276431389c50b3e165c2cd89a5138226f425889dd202a182414c4627822e26a4413905f05de0bb44d280bf03aa)) (q (ReplayFast.packedGroup 6 0x426492d81c11392388c03d89c10bca42bc4d2417f8546045c4d481ad0e6a04ac4ec803900ca019c035826713a21c0c33b8d39283e13cc4d2817f11ae496a133c6e11689070608b89a9035a1cd409589d901c601a4035909b0cf6080c35084551d8a26f2095c1f3136200e408b89a900d204ac4e081c11372099c3b5876d0ef6277498a8e2706de26d44d681ad0533026492d4267838226e408b89a90e1a038c0f9803900d2019c14c89e119b2099a14cc1c10a5d099e447826706662d020e0c11713521c3407181f3113607044f08299214e099c199c7af03c50a6608b89a9113607044f081b9137a04ac4e085410ede43f414c8c3b134a2b7440141c18256270408b89a90e1a226c14b8c0d03823cfa14cc12b1382169c34990fd134907063b58b9d0b0104ae08b89a90e1a038c0dd81f3136200e40328067025626e414b889b181a07044eb89b51b5644144d68fa103c3269404585a501b1070609589b918f6256438d412b81c606ec0f989b1007235f46698397136a0e8c1b4847113c1038e0718117135201a40258049008e00ac013806b0052138c4e281c1053207844d285b1030a04ac2a083330dae1c1c38189d90a164eec36189e10f12275458e8f4e8667138c4e281e1134a16c427481c08257070407189bd0256045c4d4806500960124023802b004e01ac01489c10b4212744e687031c1a19dc22d84910dee119c4ec41e18382038c4de812b0072045c4d4806500ce01ac2d3833301c626f42d384e3138a04ac01c806500ce15042d480d70142078214cc4e3138a038c4de89b9053226942d384070072019403380d7072e02845e189e0880f038c4de89b9053226942d381c1025600e408b89a900ca019c0358333938212744e68e0d01b2116c045848d234226b214cc1c109c6038c4de812b03e626c401c81171352019403582991382168424e89cd1c1a116c669849109621bdc4ec4299938a16c40f989b10a821fb41d883a513c226d431993f5233507865e1858b0b9227820e0c5ad080e038c4de82990b4e26942d089c10d26164c02380490052012c013802b18a6138c4e28185038218cc5e1850b1cb6078405d92a68383045c4d48333030a278420a89d9052e3b9c0e086071e8916b607189bd0532169c4d285a113821a4c2c98047009200a402580270056314c37384e3138a04ac0f989b100d201ac25889d90b5a26e40c290e90a17224c28545ad83e626c425889d90746012c02480470056009c0358029076227843198bc3223e221c05d89dd0f0a41f437f87d689630e8c08b89a90fde26e41d883a507c7278423889b48533038c4de8047009200a402580270056314c373812b03e626c41f189d9053212c44f08471136a19941d183a50b5a26e2332c1f3136204ac1f189d90962278427189c50c66038c4de86e700d6019401c849108b6334c16989b9014216b42c886650ff912c61f189d9105620dc258803c8b9318a435e45ad81c600e47a48437137a01ac032849108b6138c4e2812b03e626c408b89a900ce1fbc14b889b134a008c06c8217043601ec0c7832d135a416c045835b138210742d485c90c9e15b214cc047009200a402580270056314c1f189d909c6271408b89a9005a272438693bb053218cc41a89e087c7038c4de86e70072138c4e2812b00d2019c78f88090f0a1e1c4f089d50c660f8c4438cd91371160e40a8e2489c7038c4de859b0ade04ac08b89a900d201940258049008e00ac013806b0052138c9dd86f30ea2124422d85830e0e276436187e10f0a1cdc36a867d13a9160e33f86d089c7038c4de859b0ade04ac08b89a900ca012c02480470056009c035802909c6160c24886e70dee27444ec867708cf119c7f588eb2779160e08b89a908b6118470689d08a233564172c44f0ad50a664e280e3137a04ac01c806500ce01ac379849d0922270422d85c90a8216b4172859081c7045c4d480e313a21c24034804b0092011c015802700d600a428889d90b061e14347805d00b61b0c4e682990cee4ef43e487dd0e6a1ce44ee888b18721ae2366c9c106eb15048c842998a2227642c187850d86273434781171352038c4e88709025601a403587b90cfa27845bd86d1138a116c5ee81f3136200e41ba829913711b0e3768f1e86eb3c0475889dd13823cdc30d883113920dd44da468f8a2227642c181171352038c4e8870902561b0c4ea867d0f7a1a3a361c51113b2160c36189b90f0a01a403582bd139a1f7439c8ba68d87045c4d480e313a21c24366806121da1b0a366c7c50d870e5c4f04583822e26a407189d10e1204ac034804b0092011c015802700d600a478786cd277619f437693bd0e6e1f82297c39713711446014804b005601240138047022e26a407189d10e1204ac23393bd11d614e4384888f0f5e35dc5f241b98e2214e46bb8be11b5e336c14b87b500c205f44e390910ce1038e0dc812b01c50e5e0f989b100720a62071c9b903e626c401c80e313c20a661d88cd281c726e4071839713ba00e414c8fe688e3223c6548d790f6a3ae21cbc1f3136200e4034806707f6389c1d183b1136a27844478d7915fd038e4dc8039022e26a4034806b13b21b841cb89dd0fbe1f8434d87870e6a1d1407189ac872f1b840f989b100d201ac3f683a5076226d44f0888b0fbe1e1471041b9825601a40358397136a) (ReplayFast.packedGroup 6 0xccc010899703ae265440f83a305ae262c1ef83dd1c5601845a583e685af119c0f089a306660e44008800f05ad0e46185831d13163b344c74333933e1b849b6432d96de38aa0f0c41503c2262c199898506160cb2199c1e113161a9c0088013065a0bfc18283091312263c4c383c901d25172196c01103c2262c0fec00f05a907860eb899503c22dd42fe41f38c6a490a0f0c3c5130a004400981f3131236140f089990b26169c2d2899113261c3c321833283c30c5c008800d001e004c6c2899903c21adc06a899f133a022c38686790eb2264c8df89911daa1b9c6a141f383fa1a9c008801303c2267c196831d131e03a40f9432d8022003400780131b0a0354832899883fb004400985a71322152c0f941b5863e0c240fe40e9835a0cb414b870d043a08541c891b925c206d4930802301d2305a1c8c70d035a0e4433d8b5e88cf0f2c4d0936d0dc222544cf441583c2267a1e5c3cb1056268a203c3b1069d0f2e01083ca87cf20bc4d043e3905626821e5c82f132d0f164c386e926d907f64c284bb1315075e0fe89a326da003c00986e10dce1b6c4cf89911332223c0eb876f1e1615f42cb86171a2e264a0ebd36d0db6266437489870dce26440eb836913263aa422a854103563c2c2c983979bbe11621b4c56f06d10d960d68b630d4907f60fe8997001e004c1b243698b2e510a1b2c61b0af90cce35b899c83ff167c78541fd801e004c0ff899103fa06fc4c941ff8022004ca0e41fd8022004c77d81f39b0a26620f0c01100261b8498441d78dae4db20e0c0970aba12e400f833102f60a8406380fa8373151426641b7902216d461d8bf10ace19d402280951e3905fe3828b8704d22f0208bc3e704ee3b22071c2a103b2453c191867f197901a601e8ddd107a2aca033d25114fa16845464065905e1ab4556404b8dae1a7456a4049844e043c2608044808f016c02e8f9502b900e6715919a805717ac7194005804e0014776801c8053009c002800d1615009e014802b008e0124025802700ca4eec03386ed13b21bcc4de81171352038c4ee80391372226c0dc8b2c8073038c4ee80290056011c024804b004e01949dd80670dda276436d89d103e626c401c8069072e2784968812b903a11c2071c0290056011c024804b004e01949dd80670dda276484780290056011c024804b004e01949dd80670dda276444a811713521bcc4de83c51372038c0dd81f3136200e40e0406b959e183c3af4067805200ac02380490096009c03593bd106600a401580470092012c013806713b201ac11293bd13c206dc4dc87ed074605fc41687af025627720bfc0e300724c541ad81f31d6a078c1a8881305463b840bf41b793c200a401580470092012c01380652776038c0dd889115da0f1c62991c10f0a220439e836906c901ae01c80e3037607cc4d8806b136a275c1e5406b8072038c0dd81f3136233cc0db89b9005200ac02380490096009c03293bb01c606ec0358c5323821e1403389d903e6078c9ee84e113c23cfc1c18c2a836f00a401580470092012c0138065277600e407181bb00d6314c8e0878503e63ad403389d9136235f498a87ed136a0d6c1d1835117ea0a8c3ad817f974626b2035c06713b200e407181bb03e626c4035817f137235f41cb83e282ff038c0dd81f3136200e40bf89b513ae0b444f083a311222f020bfc11713521c1c14b81fd0f4e19f407181d727da011444d8183101640fc953406b8f4e045c4d4870701c606ec0f989b10072207441189e1138a0e5c4eb89b9136a0a5c44d8daf0ff626f4882859b1f4206da033c0290056011c024804b004e01949dd806900d61b0c3f087850e6a1cdc3a289d513ba019c4e8812b13c2219401c81f3136230f4071412b81c606ec0f989b100722074679902e80cf00a401580470092012c013806527761b0c3c280e3037607cc3538d9713c23ad4396880f24c240ba032c0e303e6012c02480470056009c014812b13b205fc0328c530dc2019c4ea86791e3e1e1475a872c80cf04ac4ec8047009200a402580270056019462986e11cda038a032c0e3037607cc4d88039022e26a40eb8065137a0b5405080670b261a4c2cd89c51e4a3b0a033c12b13b201944de86f7022e26a433b817f0e0612d47a44065822e26a433b817f0c8226b401c806500ce3ac44e081e103e626c408b89a90cee05fc32089ad01c606ec01c82d5014235bc4dc83971afa1a6c4f089b50ab227720bfc12b13b2038c0dd81f3136200e408b89a900d201ac39a817f135a0ccc4e881d7080e1bdc4de81ff0fba0b543c280a11d82271423a89a51ade26e41cb869b13c2277440e8be11f7907fe09589d9080e1bdc4de833313a2164c0ff89a5082a27142cb86cc882b15142398a02880f1cd409589d900d201ac3f043338e6a04ac4ec806900d6189a0ffc11713521c3c2c98735025627640258049008e00ac013806b005216944e085410c8646449de826718a505fe39a8039022e26a40bf89b91b560cb44da81ff066626f40da86691c3d0cce08b89a9035a16843788c85138107fe09589d9022e26a4034806b0fc207fc37b89a5079226f20ffc12b13b200e408b89a900d20194033806b0fc21bdc37089bd13a2036403d87cc82ff038c0dd81f3136200e40bf81c19afa26d20bfc117135206b40bf89d50ec21d8c0ff8f8113ba)))) (q (q (ReplayFast.packedGroup 6 0xcc5878ad3106e298c1be83c30452428a0f8c3c32146099420b41e98b76061429c828f20ed03be1c983c9065e061407741e1905607a206dc5330bee19b2008c011061207842dd80db149a07c44158a4e83e3004418481e10b76036c526802103e5004e0c28813065e07c443f80f90d320adc00941f3905e290a0f0c3c905464a8c418801106120f241978a4d0726061444c80ef975a0782008c3c900220a8c50380ef143a008441e8a1081df0f2407741f190263d7c20980c683c3215c0dac421049e2f8a0bcc61517c503be151937a8027204c449841308422e9420d40118792004450680130b26165c507818501b6286c07781791cf1069e0c2832f0cde07cc72086310a660184893936082f3224c319866e81df004c2c983c90022283406d81850b2e283c19780e901de28740108b6911261854299912717c503be1e480130b26036c9ad40e98a72470c1478f2481b706141e4832f1132069c77f401387920cbc0098aef14363a441e490ca802701ec1e480db0026004419782c326ba0844074802116263a5a074ca11141a3fdc2a98a1b0bc2386206dc3c900260044506832f05860b140d7807b0126369c33d870b1432036c95180e9142a1b84077802d0d2e28447fb85531436178460a40ef889219ec122869d279a286c7c08ff7142e284467a85471db103a6224867b0e0211b461284a701de12aa06dc0db106e287206dc33d0042284406d8839142d036e33d876309824a02009c3c90726286c1be8e8c80230f24197809723ea2bbc50388311435003600683cb13410036006898f02f216744cb8b1d10722672006c00d13160c147b4400d82f215040bc81b5130a003418d8311130e2624007c2a1097100360da898501b6265400689a301d2266c4128179001e004c2db85790b3626448c88011130e076419587091be2460c17641d78b6e222c6e4860920b23f542b1895b1eee0e720dac0db03fe265206dc00d134603a44cd81790c662f0c52e9175017e43c4030400d82f20034007801301b6261c0da89950a8216a40eb898503c2264485685a700f6338c5cf41e181d2266c88985fc83af05e4074899b08f22ee20dacf0b01b6261c18d80e9133605e42c9859b0b3e26444c28375002305e4008800d13321bd479081f11312063c86340db81b603a44cd867702f220dc2fe898d0a7e4a7a06dc0e9133620940bc80db036a265493185fc836b004c0da89910b363c2206dc99901d2266c06d91491312075c4c2832b1b960a940f041d7933206d44c886f3062205e4006800f0026169c24780d5086e01ec0eb89951a7a265c7eb83e283af05e45b583e281b706d44c886f301d2266c06d8479132226142d3944281b705e4006800f002602f44ca859b091e12442bd8d3d086e147c30b89970b6e17d433680db0ad906d6074899b08da03a44cd870903b22094368867d03f905e6074899b001a003c4c981b502f2261c10489850b4a0b644c7831d287e035416b882300f62624173898b03b245cc8a4914f133202fc0eb899108e60d3c89d8ca10c621ec49f442e7836a268c16c898f0022003c20342d985ce0b644cc42e7932608244c28179130e03a44cd8011001e50fc0eb899105ce22944c542e78cfe14d216cc179130e264c074899b05b233b4a1f420982f2261c0da89a3132603a44cd8011001e50fc104899103ae266438182e71182263c203898a85cf264c074899b02f2261ca1f82091322075c4cc8ced05b1075e2d0800d0026075a16cc98b1ed205e44c381b51346004400782d905fe26346d5898882f306d44d181790df2267c37e8991132603a44cd943f06fe07f6419899c82f3264ca1f81b5134603a44cd817906120c7c18a831b131626144c4898f1d0a17f20bcc1b51346264c074899b002200340f8818f03fa262c0bc89891e420b5c4c282e7131e214c4cf8ed307c50b9e074899b10462f644c681b5106e268a16bc00d001e16947a04179836a268c0bc81e1906e26320bcc1fd1316003400881f1031e06d44d180e91336003c0f084bb02f2261406a807b1d160f8a0f0c0e91336208c008800d07820f4c1ea898f00c2214c23d899f0f620b9c2a285910c7617f20dac1e1130e06d44c5830903f906d616b899501d2266c0da8333132106d616b899503c2261c1b48989065a06d418d83cd131d0cb61b489890542264c16b8995065a07844c380e91336004400685a10dfa07c40c785510aa610dc21e807b133219dc3518d4b05921cd44c189a086d307844c382d7132a03a44cd8315231e3da20f0c99305ae26540f0898901d2266c23c80e9133618cc1a789910b4200340078545168616c44c283171e810d3e2a28afa83c30b5c4ca80e913360784199c5450c662bea104c70908e616cc10441e193260b5c4ca832d132216840f08550865b00844cb80e9133617842f289a10c66222c88f88550b962fdc892806109de055c33842d786d2264a0f0c0e9133610dc21e8d391331075e3798e9481d3119c0eb899503c2268c19982d7130a0d3c0748f6912ca4ff471540e983ae2654074898706120c544c588b9131103a60eb899508ce1a9c196898b05fe26241e480e9284a4db2196c0bd065a25920fec01103f90d3e4c782d7130a0ccc0eb899503c2268c40f84670022003c8188471131626341d2834e85af075c4ca81e113460ccc86f81e11346) (q (ReplayFast.packedGroup 6 0xefe18d8287115a0c6c14385070df20efc4218cb48a0f0dcc97d43bf8df20c6c283828716f20efc0a3884707f9141e3a58f4c877f098c1d1831b050e1be4417850500a6099414782b7122a23a449a883103e61d341b88d65105a20ac1fe852505c20efc0b781c7114d141654788410a0e1e443ca85050f1644843d98f371fb2374c3198a9c915f0c6c14388ad908e0fd224dc1f7093522a60b783fc914f0c7c7374243830a0c941be83c10836226c12148a58f8238aa451c933112f423c1124891a1fe3afc67b8e8e909b48cc6c548098db634fca1e41ab83563aa2401ca31011627ea3fdc07505a51fb60bd80b901f91f6e7a18a308f9b285c39a93de8f6315145974799887e3bf23bdc77b02dd1e2614789348ef709944744773824200de292803712691dbe214881a83bb09b40ee476d8cf61dae2a2881f25711d8e0978a608ebb1abc16e8e868b13021404685888b7b0f442de47519aa21cf63e88c648e3737843ff4711828a15da385c6090272095402284f30a511bfe22385288de31a2492e455b985e01ec40a855b0d4643d442e424b8432092c10d46df86562cc21f9ca9d156a0ec418d9085112a2ac414383fb02922cd4556882307e61e5c3ca83de87e70c6c14383b102421be465a8f6705a634fc26c84fd07e50cbe2d880bd097626cc2c7916d18ad09363888d70836b2aac54786df14da06d45599085156209340198a7f087a325455786e321f22ab20dac32f030a06d236fcab114222aac37a8a8f050e0c6c37886df156a1bec1ad83990712393c6a48a59074a1cd4521882119551bee37a897510b2215c76e8d8b0e6a2abc1298249196a359463b8c9f0f1639543c2852514b22ccc49784e31a46290a36fca1106360a1c55586df1c360fd4557835b1db91bc65088ab115561bd45598745106232d452c87850d6f42145658e210d6e1bbe9ee8b408dbf0fb415383a31602405c1d585fd05420c941c48e4c8d9b1e5416c46c392be254a35ec3a3210a01a456583c707b60f641eb80610d7a21dc038ca6d00c2290c182908515961efc27c8ab314220b4c16880a10376041c55686e10d862f0c286887514fe168403886cd08b644ba366c2d1155a072c73582d312ea019402a81f703e614bc05682e680ab01543e981208d87290c182897508d62a7235ec7bf1c411ade417884112ea0e8c8428ddd078e29b41eb8a4307b60f6403084f9103a2ab440f83e315391aa6443880f1b311a861518fc88d3700842ce932d128a0462331cfdb0cc6241a34cc2d711f2073a2c0cd1f0b011a5e0b28d4e8d27082c4a587568d231cdc537468f97c2221a337c2a11a6119a6198919c8ccb0f5ca038c008c7715047cb4635909a4b9c5814627953e29ac5078e1b1545186e33f8b468c2b16a47f64607856e3c422feca2b214a29622fac5a9154d175641294448b930a942e480608b97337455f45c987aa4e4a2e1ca3105fe29222d9cabf23822b1a2d6c79326e9169e7de911f0f821efc998459d911a0f1c098458d8c960dd4356458b955a318453f458985ce07ca2bec43d16c21a2411f84b08acb1bbc555455d856e07ca1bcc6a91d0e1a32013c02706f1003600680271dd5135e00684d68ab3009c34843f3804e0fca29ac027001a1bea297c00d004e395a285c00d15f1079e01381e689c7009c61f42b1801a009c158406f804e01ba270c00d004e4caa0cdc027001a066a268c0270ac9074e01381d285c3009c00682e0899b009c90744b5801a009c7c644b1804e454a256c0271fa1129e00680272881127600694328923003401388cc8387009c00681c2891b009c006936288eb00345dd446b804e3e42233c0272859000e00680028843009c4824417804e397220ac02727050b8e006802705c5021e013800d010d101e0138e0a80e7009c006807287cf009c006904487c70034013902487bf009c0068f2c879700340138b76820b00340138104878b009c0068e6486f7009c1bd4393801a009c6354391804e003478c437f804e00347b24375804e318a1b4c0271ead0cce0138eac865b00344514321801a229a173c00d16290b66006802715e50b5e0068027118d0ade013800d1a190a3e0068027115d099600680271179014e006802700a5091601388ac8417009c45f4037804e00da104c027117507de0138b1a83e7009c63841a7804e316a0bcc027169103be0138af681d3146c32440dd8e1219f488a40db9046082c0fb4033806616cc06d8ceb08e603743198893254a44cc7e640dd806616cc06d85c301de421206dc32f006603a40c285b3079205e4314802d01b637fc89381f30b120b1416180dd219e12b493a842525ed05e6197803301d203bc104837d02f103a60c285b301d241da0bcc4d101de06142d985d507920cbc0bc81a6841303bc03441ff94c216320f9c46b006506d61c98be3036a37d2019c0ef03e600ca0fec265200907ce010832f030a224c034837d217907c67fa884483d320cc55741e19c5a0c8207cc83d14c900ce01980ef913203ba019d0850b76061401980db224e3efc93d8185006616ec0f083c92676036c8938fbf03d20184296866d0bc20cbc9cf80f900f6378c7e0929481f30a8c16580f926ba471c1ab41e9a24e49ec1518b3883c316ec0c2803301b6449c7df832f030a16ec06d912703e249ea019c32f0c5618bc03081e903c2) (ReplayFast.packedGroup 6 0x411c19948cd903a19f415382a3034623b446581d105a20e8c44388c79b32230e1148be0917f1bb43a28d931aca13fc02cc82d105601623d9c03b05a1016637683050e8a3ec43d282e112aa174c1d788fd07f60b4414380588c873ec47b682e08037063c4188a5905460fb41ad801b151e12e4672401b8f66006a22fc6e1121100ce6288032874b207c45f430793ea29b41838a4306160a8c50f8bb70592284483a8c690f0a340459d8b6c86ff22b43ef86ad09f60b6219fc70f0c8509d6143827f0dc2063c4ba827100ea020403e8c7913ea29fc1438a11003e09ec37089750d5e1ab40dd8463248a084c387832b1556290c11b837f05c601bc9bc87d684e31abc356818906ea0cb463e900082170a941668a111bb60cac82f8da3153a2ab43c786af1f96042a105c35106b20e345304205854a09c413a84d306a21d8c17a418b8f9e0a9428d909d03161f2c7c7827109a6462c3b183508317146c0ec87bd17aa0bd20a1c88b1042028c71087c711061f145f0410b83121a6203bc33d07da01dc80b8ab5074a290c410883115662efc11240779902063c4188ab306220d741568205067a3fcc1fb83f51c8a284413f883b044a062c55586791d1e1d8464586d70e061c3c5568a7f00ee3e9419f4077823e050c03b810b11c6237c132852f08bd062e0b4811f06ba25d40cc820b03160cfc0a1807702160c84470420b8dda01ec18889751206240446a820b00de1a2421f843b151e0c8453f807500fa326c4fa8a430b721b7a102cab1067a0812459c831156522b63ef87d9047e13640fb420594b220c45598837156a225410282248d4322b46ee45f1908238446e09084805717ac0158a2b209a13742a8402b906229644209085103e2184151802b0da215145e78e10859717ac93284dd209908f61a78a7e80370324153823d12ea1d143768ffb14fe00ac1658a43006617c4536837303e607dc4a788b300361a846c98d6510a620b441584ff1dee071c3d246a1805608f412288d30962000404786a085970d6c0c78325059601ec35047b386b6063c2d289f50f66290c150926a8f671bb42d289f50b4229fc166803314da25d44188a5905460dcc11e874526ae07dc49787b31b2640cc6b247b386b6063ca248a108d43211c2a945f1859a0bfc1858305145627d4536803318ca29fa0ceca9d0b2e1bb401587450a9225d42f883bf0bda29b45848309059a165c4ba8193033a067c5158c650d1229fc2a78033094e38e44fa45f18612165c376802b0e8a154c345884b024a064c0ce863f094d06963a286ed153a20c452c85970d4200ac4208549034a0efc6c985530d161e148428393200e185c75541a58e8a1bb454e8597142206941ad836f14560c8c42385530be21a2a0d2ca11106229642cb8549109620ac34587b30bc628ac18881a48d0b1bb42cb86a10e8a00ac2a48305082223044158f8506e20f8455a8685145616b445c48c1860a1bb431f83c48d4317b47db8d048d0b20743a28021105a31945578a7f01ba0f6c31c8dd28bd30c142a481ad058e0b0c03d835b0aa615542d684371a722ab22f1c2a310c220841eb83231a0e0bb46ca8be103761a1445c43978546008443085e91efe31a453f878508aa16d42a08d4d1aea0e5a0fec3c7112636ac1be86a1045207f45a089c70bc522fe010879b1c2122f64ac8ab291732b1c0108aac8da32aac0108abe8c7f02cc169815182a2330a2bcc555259e023a006c77b08fe2a6c4f4800d0af2293c380867710463b0423985430da206ec13a863f163115e65278a01155202ac2d289e90d4e4fbc7aa8ba9209215e40a88fcf05ad00363bd8a9b1402169452789e90d4e11fc55a88b9155202ac5d48f55209215e47e7800c91731c0433b88231d8211cc36881bb04ea0b540508f251a5922ae1de826512251fd6380867711562ba41ed87f5044922ae33b8701103a30ca3fac81d0e0219dc3dc80dd0d960f6c49e47eb8a82206a3bdc54123490afe0b182be8abf1504288855f19711d3602991988e5f222c30490888dc719f495c434187b60f6403087b50eb61b8c5a5851306821cba371c75b101e1cb41a0c34110ad191640f86451af2018471591e68d7b1fac50445e99422008450e45e58d7a17a42f2897103ed1af64ba8a8f0bd607da2d6c8431062296437085ad151e17b42f58975108220ac842823704f207dc16e82850f221f841fe82b709222394496816f0a4a169465d86e30e9a1db455542798d4e14bc16c87d709f6019211bc3af0ba60fda0d2ca11151e17b42f58841106229644218e11210a1fd44568ddb20da22e4449827911760694370823702e906964208a8f0bd617b44218e11210a20c452c88ad20da1fd46ed88b9112609e445d854f1f8a28443448aab034a08de890881d28161af434741a5951e17b42f589750b5a22f43c881a5046e22ac0a3877a834b25d454785eb0bda22f43c88aab031e28440fb82091166248c16c88f1003206947ff86b3028e09ec3ea849314fe1194387801f18fa08741958e42828f0fd40a383fc917b0b74357820903123f9245dc9750f0a1ee43e087bf2242018437086ad02821f5c3ec84fb05c522e642088ad20da421470888430bc21adc3c287b90f821efc8908be100c21b840bd8c270fad22b642090851c22223c3d486b6914f250454747f5908e0ab23a6c7f51519))) (q (q (ReplayFast.packedGroup 6 0x60e0fe8a2b03062ad414485ef05fe2acc6858a428513060c55a806b052a2aac0fe8a2b02fa2ac41448aad11261e1468c8a430dd631a41bb8ab3074a41f4112859d27850e965878fe886ef284436c86e10f0a0fb44ba87451e7238443ec8d6309aa1efc3e0827b084201842de837713e90a560be8ab105122ab43708183156a224c035878507da25d44ac8ab3106229641d2834d153a290c14a87bf0f8201840a080650d5e118c0e68313915611aa14ac95915950a2624a8183a0de22640c185092039060e4158ab30512060c581884485131cd44158ab3113205f4558806b0f0a0a24338851f0fae25640ba42898c1e2c0c0f4417d80d605f425087e70fd2226c3b88c0b173a183c0c1841d22ba19c20bec4a103fa28ac0be8a7f19b6284429c889b0512216c720835b13ea2ef41898a8e851305f453f8cdb142214e444d85e10c12362c5478395052a203436b8705155a07f4515806b0f0a334466a89f510be290a0bec1fd1456106455586f30d422acc0be8a11033e0a243048b61151d0a260fe8a2b08322aac0be8a11033e1a845598289113638fc42d417d88321a845598289155614c455686f3113601ac3c281fd14560f3442d835b02fa1fbc1568b0500f6376c5b58a9c82fb10643508ab311362aac1e6885b0706480414b806b04ee10040be850707fe14dc0b283ea879b07f451585e10c120f3454785a313e905f6035827702fa1eac03087b5213910063508ab31136333c1e084008513226c0fe8a2b05fe0c5418b8a43142227d41448185079a455c72985068a6301ac3d387af2139141e44d8cef2401106635088bc8537226c4428657168101ae0358419156622642838531053621fc84e4531844a141e20c8b0f1565106642090851c2201ac4498b410f364f746eb40498452089c0248fad00c110364108e06880722645ce902b0832060c8944401a03a2ad21e6c8990c1e362c30683950ebd01ae0359085113201ac55a83cd1dba21121e6c38303c10f0e1e186c080d7100444983cd078e0f441e78be11486296403088b312b22c3c69983f9155e2a74556840d1562481c3c38a1100d614b42b28a7e80d70fe455688931a662a744ac8aab079a290c1d181fd1456100c6c5860d0dba0bf41ca8a7f00d627d2201c3cf17c2224c338840310b110364498531196e202c42685cf27451006200840d0a0e2acc35b8dd68a0f216475988568973210484244a18d422aca24ac3f915690c7e54e8495148507f60fe8ab10d420c7a24acda913e90c1e37e86e90dea29fc556877b155507f618f8841210a1f3c18f830703fa2aaa1fcc81d1126403c209887f0f8601820fecddd03fa3842183c31f07da20b455790f9155a1e6c6468813031e37741be8bb71eba0c1c9e0431f95662c3c44c831f092a2ad41fc8b651b16092472a8224892b2acc5878844863f2acc4ac830991322c3c5b287f904a62e62121c24511d1004e2f78243151e003c536801314220c7c18489f51486025c2db863b218e371c24a43c98a663902009c013156217bc1218a8f001e128453640138bde090c547800f14da004c89542c78a822f1a007c31b060a0c745088a43001e27d2009c88f1d9a290c185830913ea28442db80130971090e42080690a9217bc17b82a304860f2455581ad1b560b1c536807b060a0c7452189f51a5e152c33d8a9d00ce29fc687870d0e0615545588aad086e36d47b08aae87930f244fa831d0616141c53643c98bde090c1e48a43060a1d745368a7f030a0df49bf8ffb15610f262f782431a5e0f2453681a51562093453f86f30bc644aa1e4c5ef04860f240c2837d208629fc9bf8aad087a4b04558424394220c7c18d830913ea29b41218a428ebb0c141858a6d079227d2250cddd0bde0bdc6d58c1909422aaa2f7c5ef145517c679284868bdf0c4453682ff0a0f17c452144b18e1e19ec6878c04890302c41ba4197860a25d4376874500b2006c0e58ccb0d16192c359819705a20ebc29789190a0a34142d690470962152424084408a0b0dcc1f781f709aa1f82258c7450dda1f5c3c28d6514221f84345803b024e28ac0c7882b156a20c452c82a30962290c18282d505a202841f785ad13562f0c5b644b190420c8c8038d0717c10b7697e89f4824f1d140cc8b0880371bb43a280590d162d6412d8305059a25d416e8d650fc20a1409390471a0a41341f78a2b0346006c16988ed13ea029c15b41278dda1d14345825b060a12c4423823704f2049ca1a44b18e8a3414826837309610b76376874500b21a2c5ac8ccb04b60c144ba84d505ba34147c2904d06e612c40fb8b3506670ebc16c42dd8e8a1bb402c8ccb09aa1a2c12d8305108e08dc13c88ef11fe049c515875d0b5a1f542a485070bdd049e376874516b20c141f088c5024e0f1202cc6ed12ea0c143a2805905ba3ce434586890a0a135451588c5209a021c09383328a0b1bb43a2883114b22ab402c87d90a0a09fc16e88bf060a21043458e11210a1ee44664505860a00ec3d9868b1f4e0e8c0cc8ab5105a28ac55782a30cfa1ee44638dd280b32ab4376883114b20c143a280590f161e5427f8aaf156a1f8440e88d30f661a2c1d183ef03323414515850505463532469c6ed0e8a016427f87e1050a25d44188795156a1e2c55780510f0a22fc5568a59060a1a2c34488cd145623148268087024e) (ReplayFast.packedGroup 6 0x1184356857b0f2213320c8c06b14da185c07481b51562069c55a8be11486049c0c885b714fe2a742cd8575036a2a740be80e908c22ab433b85411bb225843268624832329fc54e859b060a1bdc12c8975151e3e4c79b8cc30b16116c22e80b30162207433b940b05ae1b5450888d1064206ec143885303da12140c88578824f01ac5368a43034e2ad431c8be1156206d454e817d01d2185c0eb8ab31062296400d8aab024e205440888191b5238844fa86550a822a3c79b845b04da0a345088aad240e4f6c557412780d629b45588a4303ae2acc00d8aab034e2ad4074883114b205f40ce85b51d4e193461d882d110235d4557401b832e006c0938a2a833b069c52181d715662ac40358a6d156a03a44188a59036a2a7430b8a8f0b2e3e4c79b8cc313ea116c05085bb0406388432a865904da28441df819d105a154c5558aaf00f619e495c922484db16ec0358a6d0d0a007c555870f095d080e55981a7156a03a44188a5910de1ada0ebc06b14da069c55a8be1156206d454e817d01d2185c4ba888b03fa442c4408175155a20440eb81dd151e3cdc5bf84ad07ce2c5c52c877f155d077682c91110b6a1c2c6db41d780d6165c2cf8a8f03ae27d20d3cab10c2e01ac53681dd155a1e3c8508a43059a080c0ee8aad036a2a7430b8ab10f1e308453f86e1105621840358a6d02fa09b454785970d5a15dc0f0846301421abc3d09051054a0a3c0dd8205126a0bac0d380011d561a642a985551ece136c29241a788c60b344ba846706ea069c0c48a1119ae0c8c515426d844208be2da90b2801f003c515420383ba2ab40da8a9d0c2e01ac0be88111032080c2a08a8e84072ac4370878f0b2e15dc0508e890d5e400c58041dd90562acc0358a6d156206d454e817d01d2185c1178815102220640ee8541151e3cdc136845b14561b2c36a87f704060b0c1c48e2c84db3cdc661845b01421b2c36a8ce7037624e452141dd9032204440a806b14da05f413681b5153a03a430b8a110df20a1c41b883314b22abc6cc8541151e3cdc661845b01421b540dd81dd03da0bbc0c782731456067c6ab8aaa84e70c945ed809d1d1508be0358a6d02fa09b44158ab3045e2ac2136c30506360c445218a11229e28aa117c6a700d629b40da8a9d01d2185c41b883314b22abc1178a8f0b2e3cdc661845b04d6290c58083b921422cdc0598fc31f720b5c1328fa711f223a40dd81c302de1b3c50881d107f61c0c0c487d316122aaa135c67d253d08be035883714b203a433e8d8f1b1606d454e877f253e19445218b01166e3e6c4fa41b58c662ad40da906e84170a947ca876306b1076e5d68a2a836b06d40358a6d03b628ac03b908f14b1076e0da88950c6607c455a41b58c662ad480e8ab10c662ad4792817d036a290c41382a503b60bd4105822903d1076e0dd81db155a1e3c5e841b5867a01ac5368633156a3c940be83b1036a06ec13690730bf906d63198ab500d629b41d880e90c2e0a520bec0e90c2e01ac53683a302ca05f402f827304d606d455a8649045e290c14ad0a11d123e0c556867d1d5d06d60358a6d04d62ac40be82730746185c4ba863310ee0f741ec8a9d148629640da8a11052a2aac1448a7f0b360ddc556857508b62e1411243778dba1e441f3429583fa22ca144c06b14da296403b8a2b153a065c5598c7313ea20043318224836b01ac5368ab100ee28ac0f28831156607f46398e4f13ea0d6c82c81b484d705f41d1826b10ee0f74521828914fe14e4027817f14224a24556428981d205f413588770c662a741448aab07b229641ee8a4300d629b4182826904b20e8c30b897508fe1bcc2cd8c9b016602c414a837714221c1c2c5437780d629b452c8d5d14562eb40344295900a1cd43d983211fba0b5a144c3d924360892135c17d00d62ad411782f3211e41ba117c3d3203905f60b283a300d62f8471e8d8707d2144c28b817d1562423c842417d854a01ac536833d01d2185c3e7820502fa1be40ba86e114221754556420580d629b417b801306360c4418e8ab3142228ac4fa83890586063c0d681a91b16194c207417d8f9e2ad44ba88331d122abc842882b155a415c33e81bb03b21cac508873516061d846b28e4f023a2aac48586891e8e13541bd40e98a3609ac3c2861701d205f455a863317c221e43db87c50f822ab45578acb15621b840358a6d153a25d40fe8aab0e6e36d46c98a7f1422081452c81431486325415e91c10d5a10dc28f845b095a1f8c2c990590c124444385856c840b1cdc6c98a110dc225d403b8a2b228a290c35682bd09f60f9a0fec06b14da352c798818b945601dc52c4183a11e38b20bece2d20de03a43bf884481d301ac53688730c9a2ad40f09085108a03a4182831b06220c745218a11145627d4152815f8712194a074c873210a22545588ab5108a078428d87850c2e01ac53690a114860a94074820503161f2c0308a110cfa057c0b1852b17b608bc17a835b109e28ac35f82ab0d3e067c55540e9904e209492580e880d701ac0c181fd156a45740be889920dd09ae13b928c82fb05f40fe806b0306146c1358f8f0f9207843bf908484d70a240fe818300d63c94135841d03c20e0c842428983fa060c32781e1182642120fec18300d6224c43e8be104d61f0455781fd083a193c42c8aca83fb20b455983832231)) (q (ReplayFast.packedGroup 6 0x6d45219007036f1e143dc8b05155906d654785b713ea16a454e81ab1566049c515800f00aa29fc4168aaf01522ad402782fd1efa0e8c6e98aac8357049c5158a8f001e02a455a804f00d629b4304911120b2222c1ad807714b227cc390838d09de19ac33884830b6e20447c3413388b61e02093ca8f001e02a455a8133155605fc559812701d105fe88890590e5e05f61c48224824f015453f8a8f001e02a455a804f00d629b455980690036290c3009007024e2a743c2901e82672a3c00780a9156a352c559806915961a841518ab102fa3e043058387013204cc164417d951e05f461d844f0e8505f633c8a8f1c9204ce02a8a7f151e01ac536818f035a28442a0801705b9003e0358a6d0622003a054ca8f01522aac43081e1210a211430486790ec23afc60a835b21fe05fc51540a9905620dc52c80a9148621845478133155a2ecc84e4133956620dc52c817d071a015453f86f302662a3c8478ab1044202a4521804f0f1e2c1454e8e5901363c520bec83714b22a3c559908f156208840548a43054a217439a81ab192a332c557817d155906ae41b8a5915662a3c110805514fe423c55880a914860a9421b88451a2215046ef8e370b522ab46928a9c83230a1c731819f1a6e18b2099c83714b22a3c559908f156208840548a43054a015453f86f30d0601ac5368389182a34c439a89f5026628441438cb517fe3e0c0c78d110ece0a62099c38906464b8431e818f0ece103a054c06b14da2a3c02c81331556006c559822110662abc0d58a2b03222c0c05441919c5a01ac536805902662aac00d8ab3151e06ac515809916d62a744198aaf044206442a689f4835701ac53683b100b20c140998aab10662abc547801b156608843e782cd00aa013c4ba807707c24ebc52c80a1019634440c88b6d0b52117c78a858f155a11ec8a041918b6e3e6a065d3af06b643fc1fb82ad046e133c065811f093504ce0358a6d060a2a3c0998a2b00ee296441588331566088455786790ec23afc1ad90ff02ff0aac22b8b3c826720ac5478ab3044220cc557876101533054716405980d629b455880e91566423c52c807703b50156547804f00b22ab4054805502662ac202ac06b14da290c2da8177156a05fc3c28191153a015452c807718e6257451589f50382284202ac06b14da0c143c28787155e064454e87930f2216d402781a707460f6c1ec81ab00c202cc055852d056e23940da8fbd1566006c02a8aab02de0cfc1cb9171145506d602781a707b601ac536881110e207740db8ab31aea006c55541a78b6a221c40986a9044e069a0d5c06b1ac229b20c8c06b14da0c14027881f178616ac44380a102c2326c03083d914b105fe3708ab50b6a013c3568cd50d5e116c50881cd02fe118c4ba806b14da0c1402785b5156a05fc1f38a5908d60ebc2488da913ea007c6dd872115662b2c00d833f155505fe54e8541168505de5368a43060a1b84580878f21421ab4169845f0ae62a72054c059151e05fc054817703222b2c888909c832316d45568aab02ee06440d3cc3b0dfd06460358a6d008600fc0c88ab3044234445fc838b03150646027882b156a20844188a59054a401c1eb82270f0a1efc1058183a00647020bbc18302ee1da412a8249156620ac0c84177987605da0c1c5b50ef218240c1877d08a214a20c1cdc9213902a6547818301521ddc3b2825504922acc557883303232ad44188b6714b102a60548a8e8307060c054cc3b0151060e22a806b14da060c508831b197216d40358a6d031e06bc2a08a2b1b5a3b6c559807b17ad060e38781aa82ff013c54781338bbe128202cc059151e16d4093813320dd05f62a08e3682af16d4099c6090dfd049e0278ab5021a2acc4188a59200e1ee4565410d904a222c5fe918c80b301ac5368a43151e1dec55586a70b6a049c1d1813315620164559815702fa28440868e4f156a0d6c82c415780d629b43bd8aab14861a9c02c8ab3044216d4027904f156a0bcc4198aaf10ba40e487f83e902ae349a0bec06b14da1dec5558a4315621a9c02c8ab30746013c6788a9d0b6a05f4430883305e62abc3bf8b030a820ae431a8a2b05fa27d20bec6a70ef62aac0358a6d00b20884559804f19e216d455a905911161c2c14494190ad904ce547804f0bbe05f4559412780d629b45218a8f0ef62aac0998a1102fe049c559417f8b6a013c2ef8ab1021a2ad440e8fb4821b01ac53682870c120c1c5218305009e2c0472783fb06b605a442e866d0e6a0432099c06b14da04cc29c8ab10ef62aac52186a700b208840bbc5b50dfd04ce0358a6d14860c142da804f02fa2acc110866d0cd605a44458ab5160220cc1fb8aaf06b634440bb813301ba20446db417d80d629b43bd8aab1486049e00d80e98d422ac2027c1270d422acc0278ab50306049a027c1b5153a013c53f859b024e223c0be86171782162a027c191148601ac5368305024e223c5f080e90a72013c0bf8a11155a071c6be8a59211e1adc5594191824e223c0c8419d905a2aca093c127034e2ad45f0817d01d206744458ab3106229641528acb04521a046cc41d7845219e46cc419da0aa2ad20c8cbe101d24152093c1a7156a2f840358a6d156206d454e817d0c2e25d4521812714fe1bdc2cd8197155a064455580591566222c88541918c2e06d40c8831e832f) (ReplayFast.packedGroup 6 0x4ebc16588a722e2090c6cd4055829a003c02c801300d629b454e804b148620c452c84b900060a8c02a8a11050e22bc727882d1f820d6c557807b0592063c0f681bb038e2ab4597842d170901560078059002601ac5368a9d0b2e012c521883114b20a8c02a8aab000617a41988151966e27d20a6c4b9001e01640358a6d00aa2aac02786f90dc21bdc5088aad14fe1fd40a6404b8972003c0358a6d00b20154555854900961b5c37c86e10dee28445568a7f16ba3e2c4fa88a71455012e70780590006004c0358a6d001e2a742cb8e6b1f721524027897510622964803907d0282012c51582cb114e126c8b8404b9c1e013c02c883114b2401c83e83d71ba60a943d1882100d629b400185e3070a28440ef942f0cc9000e02c800f00d629b40018ab300962aac02ac1a50036290a025c04b00b21f3c0358003113a2acc1d1804f00aa1b84556814d9ba6383a02ac683001e2a740358a6d00b2012c08587cf000622745598597009e20c402a8a5900a20eb413f826304be290c3ef91470fb2401c7dd8aaf10861ee49328aad0d6a0c042218e050a49042e0a6815080ab01540018ab300b2012c3e7806b113a20c4430800f14da2a7408585970a9225d442185eb08220b6415b84910e9a23946d485ed05c617941b888a880ab012c02c87cf00d6000c44e8ab3001e29b454e83a3009e25d4932882d155e374c55680550e6a212c13c83710a0901560018ab300b2012c3e7806b113a20c452c8a6d001e2a742cb810b24ca10dc4168aaf0cf2015451582a3009e0e8c6e98aad10c21a8c0c781ad14223f8c14381ed038e290c3a68821204e412202ad04d268e26ea001c06b00960e8c4458ab51602405c1528003036e362a001c18b145601ac025888b156a405c53683b507662c04420800f00b22a74085859712ea06d41ad884f071643fc1c684cf00062aac02a83e10382101c0ed4003899e21040078059153a165c0ee80030cee4a7c0d887030e0226bc53f84371fbe34ec96782d911fe17ca001c683099e28ac0358a6d00b2013c556878f04060a1c7798f6707fa147c0b4866d160a003c0358a6d12ea29fc2dd89f51ee6438400142039456003c02c85491422307c53f84530a661c3c8818ddb0b763f4a0d8c677104a1a7c0d881d90b05077636b86e10dee2ab46f78a7e836b012c445885d0e6a015475f909c80ab062c515806b0096222c55a901714da0ed41d98b0100b2042c1d187cf155605d402a41ab9f761f820c5c06b0096222c55a901714da0ed41d98b01001e016454e83a30f9e0e245ed818b10ba1cd40d58aad229e284437c8cb51f061d846888211025a3a2a0d5c735001e01ac5368059153a165c370878f08221f5c15b84751f7624b408e8525178a15920c5c5e11b163f0403d9324821701ac53680590f9e004c18283111566290c515888b05422ad4102901680970e8c0358a6d00b21f3c027804b060a0c445218a2b0542081480b93331569012e0358a6d00962acc08581ab1b160e2c1cc818a8357012c559800f00d629b402c8a9d0746165c3e7804f12ea06ac55a888503fa413c441878502ea1cd440e88210fb210445568a4304fe1abc35683af036906ae08581ab00962acc007806b14da016454e83a30b2e1f3c4ba8b0107660ed480b90fb071243fc55581751456133c02a81c1015203a40edc48d1f810706967808d0d0e0aba02ac00f00d629b402c8a9d0b2e15244ba84110d160adc02a410b80962acc0e0885880ab067c08580548383012c55983a3009e362c0e088571dba220c1248aaf10260d4488c41ab80962acc0358a6d00b20e8c3e7804f06b60fbc0d58d8b038222140fe88570f0a05d448e41c1874601ac55a8b01202e0a940dbc4bd213906ae1ad804b10b22aca025c00f00d629b402c8a9d0746152402781ab06b60dcc1b8836306de0fbc52c8a2b009617841df88430bd61794508892f036e1e14442912a836f003c54e859700b21f3c02787dd0fb2147c0ba86f70cd606b453f85250b764b846f3904880970a8c420800f00b20e8c3e7804f24ca20b47e08437155e01ec5f68351009206dc84286b72022088c3c2872500961f620dbc43700b225d439a87450e962aac104867912361a74351872b0dae4abc0c7878514221f7c0fa8489088506ae420800f00d629b402c8a9d0b2e1f3c0278975105a2abc0d592651a0a377442584371556421441586b70e6a19e41a682230f0a41f40258a43155a1ab40a083ad0d5e2dfc0dac491095906ae02c800f105a2abc420806b14da152442185ed0bd6377484288bb0d6d065e2a28486824f39cc2cb8c93015203a47e08391091a1a2c1b5841681d3153c81484068153154434681a1080d01562cb8fc12052155426d8e7303e5003e0d58ab301d2049c515806b14da06ac5598a8f001e06d40db8a4300362314555807b00aa2064573405583562acc0358a6d151e003c4168aaf036e290c00d8aab0cf202a455a89c3153a015455685411e5d015602a8a7f0b3601ac5368127145606ac559836f151e003c37b81b7148608dc462905b015225d40cb8927092214843c882750fbd06de0d58ab300d629b40938a2b151e003c02a8a7f0dee20b4557807714b202a455a804f0c02401c0db8a9c836b06ac559806b14da049c5158a8f001e015453f86f7105a2abc03b8a5901522ad402785a9153a))))) (q (q (q (ReplayFast.packedGroup 6 0x34c009802b00d629b4508805914862ab49038aaf0546000c40f81331566006c0c5caab02eb15145e7410d8056290c007806b14da004c508805914b207844188d2315660d6c08640d381a62abc0f48ab5033a04ce007806b14da004c5088059071204364458d4b0df62aaa069c00301a3208c069402b80060a840158ab3105a2abc02a82a10f62421202ac82d155e20c452c804b0006013c556882b156a401c3c2907d19064082015c06b14da004c50880590006013c02a8ab503c20e2419780d1155638d40868aad0f1e4f7c39a8c150c1e362c32e81af00560aca086c0550006078455a80fb03d103460098a1100aa078455a806b14da016400187cf01a22ab407d8aaf1f06457a07dc82701a7151437140d18026284402a81e107122ad4150806b14da01643c78d930e6a034460a8afd008e183c08c405580d629b40098a1100b2013c0518d4b021a2abc55593431559004e001800f0a92013c06981ad002645cc0cb8d8125c1004e02c8055155a004c0698d4b156a01ac0bb8833155e07840f887610cba3052069caab01a629640098837156a222c7fa8f9881a70154556801303ca0a9c025806b14da0164007854905460e240328e8b1caa4b84161807b14862b6c19886eb13ea02742d2807f17b60e8c40480d10d162d643d9943505b1034602c87350e6e30545578089844e362a032c18f03522c246c58ca680270154556806b14da01640278ab300262aac00d88311056290c52c8ab50646401c93389b68027003c5598055155a000c02781ad002629fc2d7870f1bfe20c452c802b15c6507c21b845313ea496c2d28ca28057012c0018059009e203c40a86790266161a009c1ad00b2003c55985a100261cd439c8aaf0cf21a8c21b90188027016402a8aad00261e1c55786790111004e0358a6d001e0164559804b00aa2ab400185a100561f5c032806b14da003c02c8ab3002603444188a590a92013c8428acb108e22ec80385ad14850196180806481a317b41b9884a81132acc4188a5900061dac842407f82d6029c06940558096000c0358a6d00b2003c0278975069e208c53f85a100aa2acc015807f155606b433b8d390e0619042798735223a13a46fb865b0b621e140a089f50fb21f5c044852105c501fe02c8ffb001d01560078003009e0d3c53f8055155610f46d2800f00b231dc5578fdb111606c40f5800e80ab06b43818d4b1d1e4272025c00300b2013c37086f7047a2ab2001c0551456012c559807f1556352c55a8003099e3de40078a9d10660534557407f8006003c02c86ed0e8e3272001c00f153a012c5598055145601ac53680590f9e03ec0ba80030636284418e89f503160c14521807f0e6a2aac027868b18ca063c53f92e1223a16ec42784ef0cd5000e03f8735001e2a742cb806b14da01643e780fb02ea2aac02580551456000c4ba8fb90822069450880d10d16063c7f8840711823f049018a42834b003c54e859700d629b402c87cf01f605d403f87350822000c7dc8aab12ea35940a8c68b18ca3fc401b40d1953a000c02a8a2b06460cc40a88a4280ff06940078a9d0b2e01ac53680590f9e03ec0ba8aab00aa012c559800312ea3ee40da85e11b163f0411881f70412239c46881b714220a1c1fd895700fe03441c981f4836f003c54e85e11f8201ec0258ab300aa28ac6c583990c1a01ac536818b03524b8492d8a431bce326c52c41b580962acc02a8a2b209e06c660a81e0834b003c54e806b14da01643e7804b15660154515830506360c745218a1113ea0a84102818b209e07820c5c5e11b163f041cc807b0cd103ee0258ab300aa28ac0078a9d0b2e01ac53680fb060a0c6c18e8a43142227d48b981ad0cf639fa07dc0551456012c5598d4b156a000c0078a9d0b2e01ac536805912ea3f0c4198fb9155e1d8433c80fb05c60fd41ad814d9d7e17846c59265086e1d0a07dd05103c21e1460a8d8f1b1501560258ab30006003c54e859700d629b402c8975062201dc52c8fb903160154555814d1e6218343ba888b10ba2ad41ad8fc307ee0fd417186210e2101560c58055148601ac5368311001e000c02c8a9d0b2e3ee403b804b0a9225d41f081f3080e49947e08cc7072210f403d8ddb05560a0c53f8027107e16ec5088fc306561b7c00f80fb02d202841fd8cc30c420b8a0c5c00f00b22a742cb87cf099e05345558175192505360358a6d00ee29640258ab321fe015452182a51962222c55a8833155e3afc3078d8b044e4f442638f9480ab01ac5368311001e000c02c8a9d0b2e3ee40258ab300ee29649d78c7d05fa41cc0588055099e3eec87f814d1b362394473818b1962222c55a8fc31066070c15b8aaf142209fc3cb88910dae1f7a0a6c06b14da016403b8a5900962acc02a84cf21fe2a741888003275e02c463e83fb271a0a1c508814d156a3f0c41982d9155e062c75f87610cf21c6c6c5418b8f9e25d455581750e8e142a0a6c00f00d629b402c8a9d0622165c02a8003275e02c47dc804b15661f3c44581fd155605d43a3807280ab003c0358a6d00b22a7418880031fe64ebc05882fd18fa165c7dc804b15661f3c027897503ee101c4738fc102de0fec1fb938d05c60aa47e186c5156a222c0fe8175081e16341118aac8097000c0078a9d0b2e01ac53680590a9225d40098fb91cd6012c52180551456) (q (ReplayFast.packedGroup 6 0x76c17b82ff061628d44ff82a323ea00441be887523f62a220edc021000620bc0a0908503b60fe456241db87da000c4178aa712fe20f4837825b16b20c4a0e3c1df03d201840a08021000620bc39a812b149a078455381c728224efc8368abd00d2421453b829d03b61a3c1828ac503c6203c40888131612096c6cc82270d122d640229247086e0a3c15b81a5099e24d447681dd05aa31e40f58e87078a39cc1b68483153107ae14285250fc107a60108003105e1cd40958a4d038e4efc034805b045239c43408b2283c3071c0109085103e18cc44341df8e6a04ac0108003105e29340e3908500be077c40f8e2b110d077e39a812b0042000c417906d157a2c2402f873502560084001882f149a071c84281df11262d020efc021000620bc55384f900be1cd40958a4d038e50449df906d00d2421453b829d060a3ec40ed8ac503c606940ee8c7915121a3c40788131b32089c393804509de017c0108069210a2f840d3851d04fa21d20eec18f154e2af44bf80b3015627fc1678d850a4e118424083cb0332286c51a801f0662084a0edcbe11ba5071e0108003105e50448368abd00d24214837871d07460f641ed83c700c229dc27c8305161250340c486891f620b4c05081c7154e02cc0d2805305c223ec6c981d0838f000c4179085178614345888874834b25fc1f1412b804201a4842812b104232a2095c02100d2421409581a5004201a484283a303b506960108003105e2b145268b1f12fe01a484281c714ee0c14a0681cd03960b4c05081dd07b20f6c03084f922f62a9c05980b1034907760108069210a076e44786ef08e1071e1e3838105350086010927b03be045408985bf0996151c0ed81e1038e2b4c08881e90bae07ac3c287ab20da09743a281dd0d1222e421b87bd0d2907ae3409377116d07a601081c70b7e49ec0ef81db03c204442658681022617346f9932104524fdc3998ac70f0a077639a854709961a040ee80450d5a13cc76c41c78b7e008493d81df03b607842a384cb0d020454089882b038e34746f98735163e41b4a088689086e10d4709845b00c2250c11493f71589078655e882b0da1077e010927b0996151c36385dd13964ddc28d8681044e4a7412a83551f3e456a0e3c02124f6044c2e8868103b6071c70e90c0838f008493d81db157a1a042e881150f5650440e380610f7a4b2c562873509ea1e0c0eec7f10d11071e010927b03b604543d59411157a1a042e881130a32071a0edc1150226151c2658681220e4f44965804518aa01820e3c73f086e13c434480450e6a4a720dbc73514f22b1c5698a1d159a302c9478ad0836b008400141b18fca433a07ac67d045240e407a93f6834b0cb416c419d8e4a2e520c5c22706a20d5440b929d162610ac0ff417789ea3b2a0bad07d1fc1057609e83a0824b426431e405d80ba016c2e4410d85c60be41fe938d06d6157203bcd8d0dfd01c65f487310e5a057428a8f9480d70c446b44059833e3d1c77c82ab024a01ba02ac2a11ef21d4c3f9404f864a0a847bc87530cc1012e37c81f4807332d46b284ff0c8500ae4408b4d1655006e3d488890eb622841a0888121fe0e344078b4d1c39004e210837e801f2ef41c1838f111a0f1c60988571b1a184430982490d35000e001802b0036463c0358a6d002628ac03b8a590056013c00d93f50006003c4fa85b10a8a00e200dc06b14da01640098a2b00ee29640158003103e1f3c027804b1486003c4fa85b100aa2acc4168aaf0036221c83e80bb1899006e0098a2b0096290c0358a6d00b2013c3e7800300ee2964015800f13ea16c402a8ab300362aac1b7881f07460f641ed8e4f00e1015640f85a7223e3ef47f483a316a64d649d7400f802628ac0358a6d00b201dc52c802b0006207c007804f01923f1416d835b1566169c4458aaf1962434455585af20f5012e015806b14da01640098a2b00ee29643e782a507ae050c02a8ab2805701ac536800f002628ac18880030a92013c0158a43021a05d4556804b032e05dc0b489f51bb602849a74175821a000c027834e809705d4001810d0b5e2ad4415802b1486012c02c800f002628ac02789750f1e065c4fa8cd101ee178426d866d080e147c11d41778b5e209c626417580d629b40098a2b0266003a086cab51056004c515800f00d629b40868133862239ca086c00f14fe16840358a6d00b2004c515807714b200ac52182a50006209c025897501a62aac099817705ea05d4086417787460432069c3e101a505d60358a6d001e004c51583110006152405080bd13ea376c1f88fc4826701ac5368059002628ac03b8a590056290c1528ab50096000c3e781bb02663e0c3578717155904ce4138174821b29fc0358a6d002628ac03b8a590056290c1528003104e2ad4025800f062225d44198ff3155e034c0c5402b956a012c0358a6d00b2003c0098a2b0622000c2b787cf059a20ac49c83b11fe639cc16981bb005628440868aad02ee249c74485af029e29fc3cf83de821b012c00780131456000c0278975069e208c53f80d3155611e470640d38b4210f407b85551a76021426b84068057000c0358a6d002628ac55a89cf155a07a433e8823127206ec03b8a5910562acc2b7877f07e642843c29168802701ac536801314220c6c0158a43021a034c5568133156a2c0459a4133821a) (ReplayFast.packedGroup 6 0x14c010908500221ea43dc86830e2611fc0838003105e2b1483686e100d241f40a0878512fe470435680b902ce0a9c84c84cf020635cc5534103839a072c01c848108c60a3c15b891f126a23b429287d7047601bc1bc81031d4211020b3c35b0042000c417908500221ee456287a920da1b840598a35055a41f402987852382073434187150e26041c0a0897f025616348978aa6825701ec7a9808513fe2a640bd906881df041c01280b300a60d6c010908500221ea43dc86830e26000c4178ac520da1b84034907d07b605043e0878512fe206440982a3068a0d1c51a8731084a0ab40959131154e02e401c81671ea603ba095c1070042421400887a920da000c41787b9158a41f40a087c10f0a04ac0b4c5af0ea904ae03d82cd0dc225fc55380c5007216ec04285691531014e0108003105e01a452682a500a502ce010908500221ea43dc86830e2a01a483e83db000620bc07a8a4d054a2084673815b0165041e0108003105e421400887b9158a1ea483686e10f0a116c62f40f5860a0bfc53b837d1469039e1558a3481af0084001882f210a00443dc8ac50f5241b4370907d02821e144bf8aa700731bac2c64025804201a40128731253a00e404183490166014c06b8021000620bc84280110f722b143c287a900d241f4012816302aa31a450d87c1059a078c34180f520ce03f484c8dd11d76085410b80e725b503f60108003105e4214034801120fa058c0aa80f50f722b143d4906d0dc21e1462f91c1039631a44bf8d91054e03f421a85410a8a2a9c03e874f0b8a12b207ec4cf0042000c417908500221ee456287a920da1b8483e897f086e3294275844b088a0afc43a8a890b264b3c2be40f5a20a104c44988111a5610d206bc021210a01a4008907d07b61f0489880b902ce04d402281690042000c4178aa7210a00443dc8ac50f5241b4370907d02821e144bf8c69238207342c68c5f0dba02c45e98463088a0adc21a88b10a8200743a780d701df05ec4ff40b980424214008863920f9014e0108003105e421400887b9158a01a483e83db149a031c0109085000620bc526882106b600443dc8ac50f5241b4370907d02821efc3c2897f107a41bc0b180b9017e3c4c4ff8aa70b3e47040dd840516fe29dc97c82b700a61d3447d83f71c9e073c0b6806f007502ce0108003105e421400887b9158a1ea483686e100d21e1417b80b3149a320c4db40838042000c417908500221ee4562806920fa0f6c3e083530202056c0878153226201140638a4d00fa0bdc1828a771126106a03ec4cf0042000c4178aa7210a00443d4906d0f722b1483e81410f0a25fc03e8bd308c6111421a854110ea1d3c8e081cd02f203bc2bb82d300f2020c0f38368818f1e14410818280fb0084001882f210a00443dc8ac50f5241b4370878518bd00e60128021000620bc84280110f722b143d4906d0dc21e14034881305460a9421780490072317a024c021000620bc03482a3146a10dc40c9085002241f43e0856f114a44c45a180bb13fe03dc2fa8a9880731a0c010908500221ee4001882f086e33e43e081e31ba21ea4562907d17a6104c48b8eba804b0084001882f210a00443dc8ac50f5241b4370806920fa0f6c0a0878512fe1ca42128431004a0d441aa8b671f3e204c151810102b629342c88a35154e47040e581cd18be16345e984811fde01e403e8a9900f62c844ff4025898210c400887290d060084001882f210a1ee456287a920da1b8483e81410f821e14034835b220a426453b9067146a439c18891c103760aac7ff8c5f25f247bc0cf8025239244c45538bd308c63aec1668698804b085410b87b9158a204c1528ebb066e2f4c07388a50b210046010908500d200e40088681004900e63408021000620bc8428069200e2934008872d0e56012401c80b3860a0bfc53b8bb7146900e601080c7210a000c41788850072224c53b40398042000c4179085018e374c5628039157a221c40f888500d2401c526892700221cb4395804910260d4c1ad823707da2a9c059822903c6087c4bf888f20da245c07a8c7905aa2a240e581a710ea1d3c3cc8cc3037e17041ba86ab0aa6020c0f384a681eb2af436d8aa712fe02c40ee82cf1b0a06341ba40b3800620bc36d897f210a0b4416981cd016602c42c6888f112641b453b87910349031e008872d004201a43958229018e421201cc0110cf21cac2128021002219e439580690e5a08a48428039018f0f6c263806080730084001882f210a01a401c9007149a004433c872d0e56012444388130d460d4c0c7835b20b628d42609098807300840349085002219e4012c8c30e5900460108003105e421400880a507f200848428003105e0044052881d0eb241b4034812b0072009431993f508f2468a01cc81d0dae1bdc37c80f51512286c3fa868e804b0084001882f154e421403480110eb2029440e812b149a3e0453b8dcd0d4e41b408e873520de1c74083805b07b2502c07a910b27ea075c50d86590ca21c0415180c70072009419a80fd13fd041e001882f149a29dc842881d20da01a434783a307b650341698b3700c206ec05984f9020e070c50d412b854a0f5c0eb868e80230084034908502564efc008882107ae1a3c02d811909a500460108003105e04aca08906d157a1cd40348a4d03be07840f48061038e))) (q (q (ReplayFast.packedGroup 6 0x6fc53490930c120382016c269043600b402940bd904244d205dc063134e1b8467a8a7281732b647188a7303aa0bdc4198a79136e4fe2034c54510f5018e511831713da38c456c82f700d2018c5334069803e16ec3f6806880c70bdc56c8e3114460c5c4f680b925c6076403187ad02ca0f54419883514e646c4001406385ee2b647188a2301724b8c85882f7062e27b40318a6b0b3602e40ec8825017629446838ca108ee018205dca6b03b20cf44188a77022e0bac05091552036415c001845b0bf240dc68e40b983b202e2034c1d9003e01a205cc9b700f9018e05e854500c5012600f8709009102ce4208010814b175c00140838bb6000a040c2a500fb3ea452840698e1201249dc8baa80c7209c0ec8dcb05d6205c23c916922ba1642029c835000501260ec9183185a092c8068d94807302f42a2848710f63c940ea9185007209bc13b88171f1100e641380bd06560bc2015cc4115aa1d048e09302804b02f48c2401b80221ea400d88890eb6018c450802b072a00945ce402b9112018c015801b0f5204f41ce82470d024322015c75b1112006c3d48ff910ae3f6c7bc80258056139c83540218cfa088c0b28be113c609bc81d8b84802714cc2554011961a0084001908500d220bc008878520fa1ee43d483db158a41b43708025054a2084a148021000620bc8428069002241f43dc83db0d02004c55e8025054a2b14050815b017e0d4c553803918f2112454440398042000c417908500221ee43408013157a0294351835b0042000c417908500221ee456287a920da1b843c2818f19060084001882f210a01a4008907d0f721a040098abd014a009401c8a35136e0bdc155403990420a941ed876d250e0e1421386a3035a3f8c4db82bb0cc900960108003105e421400887b900d241f41ed868100262af40528ac50f0a293401c802505462fb41a8810f044e011422686a3035a01f2012c0390042000c417908500221ee4034907d0d02004c55e80a5146a009421b84250892113c226929d151221d402280f70b42043c4ff81730aa215542f0807b027d009601c80490042000c4178a4d210a00443dc80690d02004c55e80a5158a1ea483686e100a61a8c0108003105e28d484280110f722b143c2802500fb31a450d4025831e0092029d07d07b61a043e087850d5a116c21a91310e52056c1aa40258042000c4178aa705fe421400887b920fa1a040098abd014a2b143d4906d0dc205043c2897f055e1ab40128bd3010a3d6454c40498042000c417908500221ee4034907d07b61a040098abd014a2b143d4906d0dc21e1440c8545084e1a8c34e86c30e1e4b5a01cc021000620bc526908500221ee4034868100262af40528ac50f0a0d6c07a8039084e1a8c0c78c69143606b40734039804201a4001882f149a03d41ad908500221f043dc81e30d02004c55e8ac50f521e140248a3500a600e403e910520ce31a482d8a1b031e1c3c75d407d80420044842907d0826364201cc021000620bc0248a3500fa01a400890850d021ee456287a920da1b843c2808100724412040c021000620bc51a835b210a00443e087b903c6293456287a920da1b8483e878520ce31a482d86ad1436063c22d8bd325b602ec898407d8042000c417908500221ee4034907d0d02004c55e80a5158a1ea483686e10f7e1e1421b84250892113c2268ca5253a21d4022853b01ee04d44ff86ad17a618e42d8866c80a70d6c0108003105e0044842868100262af43dc8ac50f5241b43708785103e014c22492d680a70084001882f210a28d400887b90d02004c55e80a5167d01260108003105e01a400890850d02004c55e87b9158a1ea483686e10f0a426422680398982346a012c6af0d5a192c0e68374802700840348003105e4214008907d07b6004c392802506a21ee456291c906b2031c52680f50f521a0c9df8255008a040439181070f8244c403e402580221c8c39a81070042000c41790850f722b143d4906d0dc2380c2174013820e1a0c0108003105e421400887b9158a1ea483686e100d241f41ed81410f821e144bf80250e261c54009805310320a8c1528a35149a470435681cb039a012439483550202056c087815322622a9c24080391fde01e454c807b0b6a41a485a40498042000c41780690026014c1528a4d054628d484280110f521ee43418107004a1c4c21784370092111c06b88750e9e39f2029c02100d24214008907d07b6041c1a882270e52020a009c021210a00443d487b90d06041c012871503ca000c4178ac520da01a483e81410f0a25fc41e906f06b602cc02980ef010202848e081cb039a0b4c05c83ed220a0df41de84cf146a2444009832c81730084001882f210a00443dc87a9016601a483e83db020e05540b191c90e52089c0ad805306b61a0c38987c10172426451a815d15860ab407e8169059a008484280110f521ee4341871320fa000c41780c501ae16ec04282bf1532127c2b640fd80220084842886d094902e6029810701f9020608380250166014c010908500221ea43dc86830e2611fc001882f158a41b4370907d02821e144bf80690172207c55391c10d5a07342c68081146a42642678102810302cc010908500221ea4001882f0f720d6c34187150e2641f409582ac80271b848e082ad20b6073404081a1002502e608380250166) (ReplayFast.packedGroup 6 0x27f4128804100861af42a0810f13de1bdc12c83890c12063c16081ad0ad636f44fb4259975a18241288041049a0a8417b866f058634440c7911b0d7a06b48a8831d13fa0a0c4fb4251849a0a8417b8f790cde0b141618099008a06a435e421d80461c4c10e424d9476092e2a08fd484870c1457242419072055211eca1d12be35547b3422d8f9e1c743c59257057a1f5c7b38abf0e6a076450e422790722b32111c16d05c508860aa821f1d8e000c0e684e52301087e0aa85670ad6194427280a48437182467d40918ff6024210ac3ad0665084e3be80451b1a159c09c885c834f000c5a88354825b069c0aa8d11025a46a2105c2451275081e42a885904aa02940e68b4d2189081641991ba840722640d8904b1c8214cc5ce41d98cee34d20b3d2cb00c205740c680a48103059c0ec808083fb1e5c36640b381661caa0d8c8991f42216c1488d8a8167058c022403180620bfc0d88a3500c628dc0598ad9106e20d45108383038722640b9885a836300c417f89e682d318c423d8545254904ee0bb8b9c813f061404f87788167004409d80b2813f226404f877d09de06c209dc03105fe2c0c09d8169038603fc510416980c63a7a09dc0631e2d03fe089815d02ca000a059c03105fe018c79e85c2813f0a4412a8fa080632b640fe8030810305a40ae816700fb060c052403193d22b640c2809f149601f492080810062495495086f31c5e0bdc00888991f4209ec148828b1b16216c39a87e10a3e0edc3388061106a060a03ecad901662934446808113d20bdc0c2841b078e01f204fc9e905ee020456c8e2f052e3b9a040c01115b20e0c03eca39107a20dc62e403193d238bc00f8ad905ee06142dd808100fa03fc04f8533080604ec52788930062106c1488139220a0e7a09dc8611c5e2b6403e82f70102027c2998403278d01f64f48081013e38bc56c85bb05ee01f409d924080fb27a456c807d17c2396a09dc5bb030a04ec148935f036322646c586748277107c44c935e813f16ec17b8e2f003e2b640c280ff0ae2058485f820303622da4254809f248218c4792935f13c60a2c44c91b3027506c67178ad905ee14cc29680610ffa0a2c92089e30277086c109825126be22640d8409f8b76007c86d84a90276158404f42039c5e007c2dd82f715b206142b88161217e11bc2c2806113c61ff41459241043612649af88990ce502064f48e2f15b202045ad8deb0d2e102a0ffc113000507f64ac801083d33dec568417982e607a2079c82725624bbc17740e58ce219ac8a580f301c905a60b48179008907c61a98819039907ae0b98c1483d3057405241e78a8a36e20f1cafd273608b20f0c05b045a011a0e4c389214a2f6c04e82c505920c8c9ae419b81160c3c0e48cd6832f215c42a819b173904f6052929b0005031e53a869114e502f65518737153d02ee1208a9680431ee440e888b22fa008481a4063836a3adc008888b0efe018a054c69d0d461c3c4af406380c628c2040c9e90fde38ba03ece2f11260f3c145803080c720e40da403185ee3e8c4f4402d8fb213643ef40258b5e3c9435880608003288c56c8e31062e27b40008a6b0072065c539883902f500067188a23062e27b40128001049a299a000cad915ae288c18a831700c629c40128e3113da00b4000401b8b6e055409e4001803629e42cd86e718c231e47ef814f0d66351434c800108cd006e410801b08e24782016c45b00d237ac7518a6a804b288c18b89ed00c629c456c802d14ce009422d846100d229aa012c02d14ce018c5388a750dc2288c18b89ed1c622b64018805f00fa29ac0128039231229cc44f8a7880fb288c56c831700c629c40168a67006229d437080bb180e185c3d18c1f14f100c653a86e113da02045358b050f0a1e3c53c80c7002100b6511831713da38c456c806305ee00c4016807d14d60206792819680fb16ec00f87ed00c215bc17d843700fa11541078a69037e448c2aa407d80fa020453c407d94e229d43708be1195e020453c900700f902065388a6f128629d2029c5bb003e12a47a885330a5a34a487f80e680632b64718806314e2288c18b89ed14ea16ec17b801f0fda116c04080690dc2014c5378031041e29a44b680111f52324c4208a5101ea29e485888350d0205740b28435086e4b3c0544031888e37e42a0852d00c2075405e8a791726424a017c031005d077e41087c683bb40c430a41db8a821442083c823020d03d61eb80f483b300fc9e841d78b7e192208cc5bf0231046e2df811a8007177400141cd8bb2000a0e3c4c50005070e30280028227044c0014115822a000a0d3c5ff0005069625f80028337180c001418d8c5e000a0c1c62b000505ee314800282f317ec00141738bf2000a0b4c5f70005059e264800282cb132c00141638986000a0aec5470005056e2a1800282ab14fc001402f805e079a0a9c48d0559050e00488ac827b225457a412ba3124372087c5b517dd01fe181807e800f001c2c441078a8a26fa023c207008d04063c78c2081fb00240cd400b801612d202ac32500a903d6847814281df0c8c35d40db8cfa036a073c2a51f2903862dc914c81af0cc425840c791161032062c889199d02e67fa801080a711247a8402d95b2020456c8e3114460c5c4f680b9007229ac0ea801f00c60bdc05e92e3005a0bac17680a11022)) (q (ReplayFast.packedGroup 6 0x15aa055c60921860174212812d03f1017609e80a50ca2159a023c5410056010c02e833d00360b34304826b015621741ad90ff099e20d4023409b8c12026a023d3b517224bfc53c92e315a22aa45008ac7033a408c97c874d008d026e42e838d013502ae021801b04d600ac02e86090e6a2c940558ec70ad610dc0b640ab8e6a4ed41358f17054a134c1a9829d27b21a0440d81db1e520b7c18b821d106a29e45458191157d0176486860903ba07fc6884043844a4ed401586091256010c42e81dd024a10dc02e856a80fb0c44000405d90ba0e34015809a80871cd410083e500360a94304802b00860d6c0ee884f21fe506426784ef0ad63b1c02e8f1d0ce2075c02f84f927260e8c0ed8047063a0002023cf29038e076a021c2a5008e010c279856b1d8e201a023c2a5008a09241ab80e7008e046403e401b9146006a011c53d1b85006e304801b209e41640da8023164a01de41e803c8047006c304888b004643ec1124023803641641ad802b00c618248278dc900621df427985410905006e30480230b6e006c03b88950a7219d40c08c0b10a901de00d80230b6e00ac018860900ee28dc06480ab0a82030a064c5b71b5a11540708bc50ab5030e3048faf00f6025476b8d1080ef030c00d80230b6e1824859401b80ee423c01189331dca20d400d4091884a10a4398407780ee008c064802b006215240bb8a3714f2293c09a8b8914ca4ebc1ae8c8f055a047c6cd90cd012105de03b8023026a2dca0acc1551de2029209ac5b70c123e6a03bc0230b6e182418c8076818720d40aa4077804616dc304807701572b3491182411e9501de9da802b004616dc0188609106a05547d7856300f610dc8e888331572086c34440238c12008c2da8077112a14e40ac8675026a08d203bc0230b6a00ac018860901562dac0d3807b018601dc41a821081873b8c76f8437024902ae05580230b6a1824061807702ed030e41a80c280ef08141c58076840b344401f80768187008c2da860902aa42ca055c0230b6a00ac04b860902aa158c6db8ec702ad008e4518609018602ac5b585a9063200ac83893b5005614f42b18023066e00c442e873508464f6442888230e264d24323883514f22afc5458ad10323064450e40ab840a030c01580310c124bfc4b182131d7e0d6c41a8a3714f228045278aa927de3d4c055819d05aa08547ff832c842700ac01892ff12c6030c1098835146e29e455f8a0115a2293c554817727de0f84811819d01560eb487f82b7190e133c0f942138056081438e80c30c12344442e811d0e6a20d49da803125fe28dc53c8abf14022a2c5688a4f15524fbc1f08f7d204606741d683c505c23bd2108ca37176229e2102c097018700ac0d380c303ba0812061c0c30056069c30488591a2207fc102cb7302ed07fe0aa81ff022610940fcd1810399030e01580c303ba0892061c0c30056069c304885910ba2f140958113245a05da095c155039a055c8c040c38056069c061812b03bb055430490ff04422d347bb8eef0005030e01581a70c12216442e80c302572e240bb883302562a8a0d3c1550c122dac0bd817f9d8e0732061d0b1221e030c51e89ef0a9a2a2a061d3b502fa08843be823107ca1cd40aa8031018604ac1d190bb034e3b1c241824b0acd04ae095817d946227ec5248acd01564c9c66640c38402030c095c83327dd030e85d90d707de0db43ec87e110ca1e2c2918a4f03ee0852015c02b1ef2184406185b7058d030e015817d02fe20841508f790c220e6c4458e1509de07740ac8f870ce218dc31c80c3025505fe0158389021e05fc01541c7838e20d453c41c787ea071c1fb41db906a28020e3c16b0445067641a8a8b1552117430c857482ff0e240ce822482fb05fc015817d033a3de43088389049a20d40bbc17714f106767bc8611071205540b1813d033905f60be802a833b0554308856b043e13cc88b416d906a172a0abc4250005049641a92228057055c304802a821f20d407c4099906a3b9204bc835044d010616481a9067100ae82c802b1d7e2174688809900820a84164807f858a0c8c108404180563afc42e875b012e344404c8b6b0e6a01042a0856b0852108c08792b900fe20a2087c437276a1bc203fc2a3024a496c19c81f9041a0674367402ba0b200ac150807f104e14f43b7825080ff00ac1508bad00fe495c412867f0fd501fe015883500fd03567b5811900b633a4023407f844a055442e81db175a42e442c8f6b00fa039ca108249014a194473b407d838e01f2015c02b2162043c42e8bad0e6a076c9da809725fe08145278abf140226045458ad124462b3455480ab08760a0c64d818f14ca3a2c03d903d01aa01fc0b684890fae1f843c582e2812f025c2db8fd5084e15b2102d3ad0409076e4ef81da82ef293c500865f155100ae29e85a90b02158c21b82592446467c12c853d0b52158c2c0802310ba05dc109842304a6093c4288813104633943898217037600aa12ccb6b01324422128c53d179509362d482c68497194421280a48433345468941d594f20c6c50e410f849609641c48bad0c12094402180410d7a150408781d5031e0b040d6825d0ad64ed418e84370d1a29ba0eac2510082010c17b824d0d7a1504087802304b22eb4150901303aa1dd42af845883ab008c389821d04320754833425d975a) (ReplayFast.packedGroup 6 0x19c0bf82a5097a362c0d2883508fa020e3de87bb02da020a080c101147a20d4340812c8203019c0bf81a5153e3f7c41a82b7025a04040b341a59082064641a800882ff2914520896902f310f47ef92cf02ef0adc037847482bf000c53d8a91151a1b7441a815f152604943de87bb02db063403041678cfa2e4455b8a83087a3194967806e82bf2a3452a8a3f15262094152867d025a34f480d845b014221a417740ff80b603fc08ac0e7007903fe02d80ff0229056623a82e30e92055e01b87de8013324c21e909f18ca32b496785f30e920024105411590d620d430b812481071ef43dd8061022a020c0b18723220103fe02d80ff026b039401e412b8fa6319208bc06f021b149417187e081ff000c02d811b02561e3c3c293b501fe043455b867d106a04b4964410d80b6046c9da8003025603fc3c78785022e043401ec8370079043641a8067021a04b433e8a82822f03fc00180670f2e1e543c7878505ae22d409a815706360c741888019022e10f439e8492822f2a0c5058a25229e45240b0811682af019c0ab82b700ce310c7dc806f18ca056209ac003026a0c6c18e8835054a05cc096867d13f2269c0af8a14826b0adc033813502af055c53e4135988620d47dc812d00de19f46328a8281ff000c42080ff02ce04d4964416795ca0514927413580ce1e5c3ca81fd026a056641b8a52826b090c21e88ff02ae499441a8fb9192617ca07fc78f0f0a04d455b867d106a363c0b980ff016504d6033878f0f0a04d40868a7d028a28f2086c8350282210421e8159188615446498cad021a31920acc84112e62a8433e8d8f024a02cc0c1811d071a044c03080d304522bf451441458c4244b209ac0670f2e1e540fe82b7028a25bc51e83051f72324c09a4145828a0bdc018838905460b1403d8c98828b0adc0a28157887a0adc4b992cf00de1a220a2cc431f7201bc632413580de07dc7f88b0881672c0c059412d854a04940c6818300c208a41e98d9882571e3c5498785106a4bac0b9867d024a06340c18061045203fc864412582ca05e208dd2c50006016c0738a87152e16844be8841276a2aec21e8835213e324c6569399021b4b3c11f840681cf20d4040c6790ec202040b980c902ce058c87f40e5906a03860bd817302b602940e68163022643fc688405b80b60892064c17310b9031630e80c3828a330a055c15d176902960bd817302b6029202dc05b01562b340628ab9106a030a062c00301562a540c38a850dee29cc566897b108203145188133106a034a062c00301562a540c38a850dee48a484f8c990bc201ec60a8e8b0e6a063c73d40ab80b602ac41c80c382f605cc0ad80c3039a0d0c089910881873cc40b9815b0186217405281a521fd02ae001883327e1026e25d81c880b7026c02d8003015628dc53c92e3159a20e40338acd15a22a2c37b80c524ae2aa454d89811082032402f8a4e81931bdc099863f01923b44a23810d03ee101c4738cd102dd03263c6871f04ca0b5c24888e9116a32ec0b7810d08723eec6b2937c818b2aa4545845d0a42122c21b822c815702ac25b86f71ab502ae41a80ab00b619dc0018067013621040b9907f106642c403e897b150a2b2454a8aa30266031442e835b21fe0aac267818f0d461a7c21b870324ca285c6278406818b000c54a81331fbe01f40b98f310e6a2f14427805f02264c9c524817d1fe618fc7d88181277a04fc21c8ca281872f14427811303e1017e0ae805e8137016c04d8acd107202561c48094815731044199318807f00fc0f5409b8712016c41a809583d61ddc5e28113069502466c58c89035e481202dc0031082016c9da87db00fa4fc441a883321622ebc55c8a8515922a5473980d280b7000c02d85e102e6477441a81bc80bb02747b5405b80064ed41dd838910ba1cd434481bd10662a146238a94808f0e9c799402b86da01ba00dc6810525000e01586090036000c062905901ea372482780a31b1201143be81390a820b92001c8a300361824001853d0b52158c023842315d5011e015801b00062dac02381a700f600ac41a80c28093000418e91a6808f18242d4853d0ac610a402b40038a82000a021c32b0091000e0018609045d000e2a080470086000c02d8609008e392c0b2805c80b70894023c0030c12011c2db8318808f006c001805f0c1200ac023805b0ec23afc87f8457013615aa02fc677253d011e846860903ba2174095803f82262f12001c541007e16dc304802b1f5e158c04a8437084a000c09e8125160634441ce82470121000e304803f0b6e006c00180471f36016e41a9256808f19fc94f40038c1200fc2db8563003610940ac80030306011c22590fe808f217415a80e6807f011c01f815500872dcc07c403f808e010c9da802b00361824055803f06b63624064856b00b61e145b98a37130229e49718ad115162afc5008a65055601ac870819906ce0c84173806f1dea082202dc429084a500c5788ba1160e4024115884f00be016c29d81d701c903260159071007f010c02380ab276a4bfc30490c31a22217408e803f0e6a0804064807b0ad6159c333813f0236016c0a0822b28061e145b98a7915a22a2c0ce87d70fb2148c17140c9808e00ac5b980c3946e29e49718e008157182401580ab01860e74581824710aa02442b5918102fd030e09c812f02ae)))) (q (q (ReplayFast.packedGroup 6 0x2ae53c800315361684048835b1c9e28744c0808102560e2446d8a3725c603dc1fa83f714020a1401c8245149e23a46cd93ae8123351c75f404b8032016c00486790ec203fc5688a8b14f210dc645869d031e012c03ac719035a1ffc51b8d8b0a8a320475f8a6506b6015c82d8a4e809710dc645818f00062a6c21c87610d061bdc53c89810e3a210404881d914ca075450e82871c9e012c090835f09121a4c3f040198012000c07f8a9b15a22a2c2d086f714f2260402d8aa901562b1c4a48c7908c2053c2ca80b3017e11a469d92cf0916123c03a80cd0bc2148475f82e306b603cc45888e5003205bc18d83fc81e7232415b83ad016902fe05983a301fe2aa45458ad100b600240558ac718f2028433c8761130210dc645869d0e3208340fd82eb1712293c2688080816703fc5548ad115161bdc02d800901562b1c33c876101661094251872a816703fc554800315362b4454586f700b600240558ac708c2165463c8949029e19e43b085a114f22604645869d031e1c640d687ff146e4b8c6c5813319023afc532835b010202cc1fa40ab9552000c54d8a8b0b421bdc53c871d0d4e02fc08580fb257e29945c48703074e075450e828701e634ec96785e11d7e0d6c1fe814d0156067415b82d905c223940a1801702dd02ae95f8703143a29944c088410156101c72f8a36829b148c26f87e08157209433c80aa81e703ec53280bf0cf21d8453c843701e6322c0b9818f250232040b18bf9146d03ee554800315362a2c05f810b0ec2168437b8a791302020446d80f31a764b3c2f08ebf182a0d6c51b92e31ee6067417183fd02de239447382b704c6050c15540f39552000c54d8a8b02161a9c3b085a10dee29e438e8437191607640c781d5143a067414381ed0096097c24482e10fbd02fe5548003153629e405f92bf14ca1c0c50e8e4f1c8a0d6c0a68a36817f2aa4001876115362a2c2d08a791302020446d80911a764b3c2f08ebf182a0d6c97183f707ea067406282e2812319e43b080031536168453c8437191607640c781d5143a0a1c727804b06b6122475f8091047902de0b980a502c62fe2014c6dd08c21d42004c0ff005229940018abf15362b445458841001102ce0ce82e2801320f437b85a1001101fe1828c1b0c7e0b82014c00301fe06f455f8a9b15a22a2c2d0805b005205b4353867d01e60e8c03f882301c21e6405982a501f602fc51b8d9901ee08a42a285f1140102ce0018a9b0dee16849678c990ade29e44c08a4f1baa0c141d683af146e156407b80851192232c05b8cad05aa06240cf81d080ff03cc0148003037a2afc54d8a8b0b421bdc53c8981155211a484f92cf021601ec2f080b30f32059c527807f146e4b8c1f08f73033a091417188e9195a05bc15483fc82cf0eb40ce817681e7000c0de8abf1516059c079416d957e2b4454585a1158e172c68487490e8e32b40c78189193201ec0038e8b146d059e0018a9b0b4219f441180e10f32059c07d8a3701ee280465680391edd059e0018a9b0dee16849678c990ade29e44c08a4f060a1fec6ea8a37275e156407b88c9016e32b4154823681e700a419e8003037a2afc54d8a8b0b4229e44c08841155211a484f92cf0dba01ec2f08ac701661e640798a4f00fe28dc97183e11ee609144748cad05520fdc062816e81e716843cc86f7060a067489e82e308ea0fd43a4837b055232b2059c083016500a600181bd157e2a6c54585a114f2260438e938100520e8c13181150a8a03cc2e587490e8e1d4422d812b03ee085452782a510f628040e4812d81ee28da095c5a1259d03ce3c280031536168437b8a7913021c74353867d01e603ec3d2812d146e253c3cc81330ab104561318a9b13022aa4967810b05c20adc0378cca80532a2c0018a9b157e4e040de85a10dee29e408a816702562b1c2e587930e921d1c3e987d10ea2124c22d854510f6280418e812107f605ac014412b80062a6c2d08a79193203ec51b92e3025632b415483f482cf000c0de8abf15362a2c554816715162afc0018a9b213e17842d081bd08d201ec37b92cf155204549c0878514f2260438e86a701661e640b6804d04fe01fc51b92e307c23dcc24d83fa80ff0a941c48c1500fe3a2a0b6c7a505c225444a790230c3a233c2ac92d8822b000c54d8abf27020cf453c89811082293c182811501e62b1c2e588090e8e1f4c3a883f502421aac839837a81e729e452783050f0a000c54d85a10dee260438e86a70cfa208c6c78dd501e628dc3cc81330ab2306c4a787a4822b2afc54d85a115524b3c08a8167958e172c23087d11aa1045618293810f0a1c7435380b301a744f460d82e0816719f46c786f71302210409280d3016606340c18a37071a044c9e9806081ff016c07f8a67022a000c5348a75108229bc2d086f7032103fe07f803c82bf0a8419181ad1b05046e0b280a481ff016c07380fe8203024460a40ff81fe0eac08d805b000621049da810114aa296c52989e503210406072810081e7362c0bd815b014a07340b18113008902fe41387bd0f7603cc0309081067602fc63a4101a76a0ec41d983ab076a0e8c001806710ca057c0808a5b14ae25ac0bc8a528203000c033810102ce25bc5408a7d147a20d40b9808315062dfc0b68a2500fa39cc0bfcc9302b105b6152838903921d4c68841678202) (q (ReplayFast.packedGroup 6 0x7cc41f861d00da330c3e980af00e502461c4806525c102163c2833d0dda165c4c0871d10821a9c33e80171dd21e6450e828700da0b8413182611d023ee47278281033e0dea036c10b018a0fea02ec6ed0b2e260402e8ac70f26324c31f82b7008204746118fb9160628dc1d18c15054612f46c5405d8e3a1a9c069801680b328ec4008ade80a73ee40378c9d09390006000803c80a31d24024c02d02ad00ae16c82b703ee01bc21f8d6280030cf40098003108200ac4b68a6914ea29bc535820f0dda20d400b801514e2000451186d903a6308c6498199080e14d2015c0130e3a2104036808500b201740158977153e28b42cb807d106a414400b8ad5156e308c7e58475008a1a4c1b58c1c808b13746a0402b80ba0164042806d0026002423f86ed008a25cc514807d106a39cc00b8aa10d5a4704015805116b2140c27d806f214221ac7b387df11960fbc424402b8dda1ab401583b510d6052c0a78fef00e601bc49084648057470401587a104b6188c49f806e80571bb401583df21410116376800908fe000c2cb8c43106a414400b8c93008a0bdc02489a7006238c43568fcb1b2e116c0ac81bb259e10dc0294045802e05cc00186ed1886165c004847f108202445178fcb02b204747dc92cf16060e8c85d8437054a12f402280b38a6602ae0b184f68123165c37683e11ce608240ac840711b2187c8248cd11652428405a4059810a01b4009800908fe000c4b8900b15222a3402e8a2700fa0f8441a9051002e2a4c8e08fcb082a00ac1d9827f0fbe00b43b9402b856e016434c803b00563ffa042c06d002600243c7805d012202ac0428ab681571e543c7847f0dda20d44318865002e2a844bc8e9d134e165c7dc83e11e6e324c7e782088123000c5498085906a005a036c0130e3a000c420897d152e2aec552805d146601f441a801715aa049a02ec013106a00561c482a302e634440898125273614ac0c1806080270894004847f0006004c2b78015159a2a6c5688abf0dda1cdc02e8a371e8e488c50e843f01123dec56387d70d5a2d64036405d802a29e4009856f001211fc00182a700ba2b1c5688f7b159a2afc39b86ed161216cc0c4802f22be1ab45ac81a311e6119200ac009002616bc0018085002a024406380bb24de01f425b883315722b044a1845f08b6292404d806913f5026e2d2819a812300240098085002a16bc23f84b701220794620856f106629cc55c8ac1146201f458491c10332096c4a18b5908be11940e788fd125100562d784730112284c04880c724de38c425b88331572285c143819f129a07d40dd801501361e147b3851f1b7a12a204dc67f20a502464198ab9096628c2044c5af0e1213a2042c0850e6a20d40f5408580060024009805d18822b5425b856f08fe000c4198a9515722b0434487d712862d6421f806d88ca1494492893080bb0e24151806d010a3a2c161805d01be2e32042c06d07ca094c022853309e60ba438481b281070a8c04d406d982a1424326834e802700240018841002601b40428083159a2b4439b8abe810b02f4552408380262104001800900da49bc03e80bb096e488462285970e6a21043a48747038220d40b9840718ce054a036c06d130229e45668a9b15a22afc5548a3725c6488c584843f010e3f0441c8e7301d101d60858fb880db443485884b708fe488437680751bca165c3ec87d720a209fc7dd806c80eb1bb462193e71d36165c03e83e1106a324c611868b0d12016e20383908027004c04b81ea8027004c1c482a3000621041f2805b159a2b4455f81b70506063c74582c30662017202dc0130012000c858847f096e443462083e50e6a2b5402d83a3076a0ecc8528249008a133c6f285970fae01b6208860680b7310456a8d9d0b2e1f5c3ec90511f863eec13f86068027004c60a81eb0bc2000c41a8acd15362b4455f8aa90506063c7ba8e8a8027000c1f280710e6a0e241518009002629e45668a9b15a22afc55485970dda0a0c0c78e8b05861a2402e80eb01e203b421b8331143a359428f866d0952185c5be4013a162000c39a838905460024009805b07460ec4852935d058609cc86b9327148a01b4502407187120a8c06a817280b71cd40048003096e004c50986271886016c2cb88331f862ae450b831b1aca3ee47dd815080b74f9c5488d9314190106496811680270f941c482a300061c24071801300ba01040229299106a13cc0ae861a80271c2415183312456007c16181e304a61b4c23684450025012e1518389182a02240384019800e101c2a940178cfa05cc0928083031a060c030822902ca1cca004c05b000603fc53c8a9b1516168400480190096005c0488075010a4afc5c48719007228040af812c810b0d6c33c876115360e2487f8a3701ee28042268c8b0d3a063c38c89d30072293a03ac00315362a2c2d0809114f201d495f8a65171202cc38188db143a155496780ab146e320404280fc8157151465f407580062a6c54585a101221d8481c83891e4a28dc07b8a010b6215146a940178032016c00486790ec203fc5688a8b14f210dc645869d031e01d40c78679086e1a7437b8a790e06075450e8287002e07b450081bb0b62041a025c01900b6002400180ff15362b4454585a1009602440558a65107a02ce33c876102e6056c052817b016e0734212812f23a9) (ReplayFast.packedGroup 6 0x43b08c290011001685882250002000c0028981159a2a6c5688aa9149e165c0068f7b158e1b8467a86af16fe1e742568839149e02542488c7d146d0036001800515362aa42cb8acd10720004004870100062a6c7988173002602545e2884f146e00340898181027e01ec1578e470aa900160018005260644349d48c430c3e20cc433846b1491001641a80010cee00243808f31000621040b9800500262f14427811d022620cc83f897b152a2a8c99385971fe605f40c0813f00f63f042aa84db080d004e06493e10d7100161c48195007e0d2a000c0130002001409a8a78800b0014000801306360c7400a801b03aa00e4500401b81ca20dc503803913d500560028305002600040048a4f006201645818835016d00160028a790026000441b80e514a1002e0ad817b0b0d0016005801300020014532883d0235002e01e80058012004c000801b0006007c070801513022a6c55f803b158e002c00286ad08b6009451b80691402169404d8cd1005e1e645ac87d70fb2179c87083ef02a100165638abf15362604070833d003611fc42087910f26009451b83e11ce601040028a1d050e0c3462581470116009a002c1e5007228042d2816b011603643cc8004805f026c66885e700e5002e00a8abf00762b1c009800100062a6c4c080090036007c2d7847f149e1bac02185b30d5a3354325802f08b628740238a371ce60134024804104f605041d782d301960284056850d001601cc030868d0e6a08a40c782571b162172026c64b16b21cd43a38007055e0ab4343835b0afe155a023c00315360a8c1c480651d160b0c03d8331140202742d28bdb273632241f490611a21010e00a8abf0012004c000801b0006007c01d8ac7149e1bac54d898108fe1e440218041075e174c11b940d05a60fec11c81cb015a1f4c0058cca8087000c54d85af023a39cc5818a370096305405c880f0c9a079a01dc015157e000c54d80090026000400d801f08e619f40688089146e28740cf894d0376414c3c280db196a33ac04d8a00804b209c04183d507a6009200fcad1002a00f200dc5af0dae2b54239867d02d206e200ac00101ca004a000c0130012000c0008a7915362b4455f8aa90b2e1bb400a82f725c6075418e83051402293c02a860d0a661d9c27684370033130427b4015802a00040018abf15a21bb45548a9b0b2e29e400980091082006c00c841120921d243a380a1003a00ec7b38a1d003e2dfc563403b89f613f479b401f94f2010c8a48a01013628da00eca650b2e29e44c08b89149e3ee463980b103ee082447388d1107a366c2038c8f011e3f0200cc01300022afc00a801b14ca000c56886ed15522a6c2cb8a791302002423f8841008e00740a0804d07523ee400f8a1d00a22b1c2d98809007628dc1ae883d1ffe324c00c403b859a0c8c2768437087e07dc47b81cf107a00ec0b9873501662fe2028c82501b9007e3768d93050e014200ec6ed0b2e260423f817f1cea4b3c7dc8053146e10dc1d183a7050e0b5c50e88b5229e00745638e990d5a280422d85bb00aa007c5aa40478dda165c53c89811712293c7dc863f02fd006e532800315a21bb45548a9b0b2e29e44c0871d001211fc362805d008e2b1c3c9801b143a0a1c029804107520fec0a480c280a70d841fe811f02463f02020c2b7005600d4020401b94ca011c56386ed15522a6c2cb89811082006c1d48fb91012014c51b835d107a324c203815280a71bb42cb8841064613b421f883d02e6101c67f8fc10d1601ec0c7927c803707940238ac70f261bb45548a9b0b2e1b143c289810e3a11fc29782d7056e22d4029801d022a10fc020811d1cea3a645818a371402006c02a40478dda2aa454d85970d8a1e144c0871d10821a9c33e8ee9143a0a1c02382e10f4a0ea40a38951129e3ee4271806f0355011e3768aa91536165c6ae8a3705420a1c4c083a704c23bdc0238e811f720fec140835b031e064c16182c9064a01ec50084691f82033c21f800b080e041403c405d8b2e29e44c08b89149e3ee403f863f183620240154015800229e4009801525c6075418e830505460e245008a4f25c2194c0d48d8a802b0cf40008003157e2b443768aa91536165c53c898100261c74004847f002a0214527805d158e16cc5bf802f0122287414381c5009201d404640918dda2aa454d8597005e2dfc527833d130211fc42081e5012228dc057808d1926308c0fb81f311ee20fc0e7861d0b3241046618a0100f602842dd832b1a0502be13f8ffd06da0122046c74d1f7200aa02ec00315a21bb454d859714f22604004847f002e209402e8799011a056427c86190822412479b8735014213ec81c8f6700c228741ea8dbe811b050403680dd2721021600180090026000453c8ad1157e00543768aa91536165c4c0847f010a2b1c2d986ad0dd6192c5bf84ad005e324c31f84a70922308c0814085867a000c56886ed1536165c53c8981001211fc33e8017227a1e6402e81590c3210448248f370e6a01bc0588501009623741738a37021206648208f050b8d017600b867d00062a6c08e85e716063f04025808d146d005619e86ed15522a6c2cb89810e3a11fc42086c500ba293c0428ac70f2602bc51b801501221e6450e828700da0adc3a68fb9008102be3c986ed15522a6c2cb86c513020f846118c930056))) (q (q (ReplayFast.packedGroup 6 0x28741938136804328dc55f8ad1159a1cdc4c080311072488c64f8b090db20092004c8390011005e0028017096e48840008899000220dc4198ac114be365c1e08937054a04dc0dd81310652501a00bc005002600540c3907f244200c47048ad5172237944198ac11546308c36c8fcb0dd605140154015906a002600081730ff100160008005001200545878ad1157e28dc0008acd10763c9c53290431439005641a80011132002400a82f7026e00f200ac0152442005c9644015802a00843768005171e002483f800107da21044198837007a074c82191f6804320cc00a8ac8801300045878021000a00c400988410012260454d8acd15522afc51b87370dda488c5848c9f18de20e4012cc2300b500269108e090062002411286ed00020fb4420833d10662a545518a31028a324c0e98c2303320684253402195a220cc5648835002e4b1200ac017007900160008b0f002a0014112401f861207ba002c60f00022c3c44c8071000900563fc80008027000c00088990c12304c58e80988007000444c860918262c740aa819712b23c3412a9299173a04f420440018002222c0018f3100ee06d2001c0010006028c07a8224800700040da80150026164c000888b003e004c00081b50006007200fc81f0c66151410c401d9b62165c87b4013800206d400980159bf601da009c2250002007c88f83a3111634cc319801d0026018c03e81b50006005499c8ad509f214645c88db1003620e45648a4915722b041f082d30dd600ac05080a70b1e16c44fd401f803a004c0008063036a000c44b8ad5172236c400d88391592292455c8aa3158200a489e86eb16e20104539401d800200660108ecf044900364458bad0d92003200ac8890c89004e0008d4b0002222c7fa8001175a222c3648225001b385444581b5071221646c58249214a2bf41ed8118801331644b340058712215a000c0150002000c0068bad0032002455f8a79153628dc00e85970b4a00145548a0114ca00e4009401d801a00240008019157e04445d68a3725c6000c54d8a7913021d6c38e88950f9e21040028a651cea01ac00e8045082d0076345868909c2021c2f091648037179c7d940079b1632241188006802b000400a801b003a423c07c40198eb6225400c401d8002005441a801b912a05cc0ad817b040d00560008895001a1d6c00a8019970621542198d8a802b00040068bad0062000c4208005171200f453c8a9b157e2aa45278a371fe64ebc088859719260072009cd5d143900360028224801300f4002d08f000300140008009021e046a004c22500030014000800900261d8433c800d0096005492580191af605d200cc03b0ec216bc00c8ebf1b16183c2a284bd1026062a00cc67921fe114c4d7401380020014009809702b619ec02b4013801200142d780010026006c018801915c1006e009801f00364bca00fc013000a0004004870f00362b445668ac703d21b84356845b107216bc0b9815b02f6029400581cd101e044c9e684532845006e85884b70026002400285af2606117c704401380120014009800080330a8c1c480030e1e035c0d68d21013a2f6c57e939b164e2fac48b8eb500c2085c0b0858f092e3dac35240138e0211cc33b8823011242aa002c0090002001400d8013044a00943b0801f0d7a013c306853308a60062012d2e300fa367a00fc70f22e606b494981391abe2f141b2401b80260004004801b0ec219e401d804b1c61006e00980050002006c03e907e80370a9417b8389003e0b1416186bd0126078c0f08119007d004e0028001001211fc001801b130229e454d8ad11552165c0138a65005e009456386e100262dc401b8a1d050e00d4029806d27be3d9c01680491a7e14941d38788806f19e438780ef1d1e28dc0c78c7e806b1e4c2cb8b710dc20a1c029806d056e23944968037006a0d7c08683fd047e05bc0fa829f019e1aac0df403783e600dc02286e480271d845328597130221040b980c900260d6c7bc8a371ce60aac0c78e8f19161c3c21b8a1d0aa2397c20380451f761b92017c225004f000c00d8a9b1552165c5688a79000a0004341800908fe2104013802f0e3a1d840068101158e005451b86e116e21e1401d8a1d050e31b47b3802d0a4a24bc4878c4f0ead00ee33c87610e1e3684448402f95362aa411380278b2e2b444c0847f0102017c56681e9158e1b8467a8b1716fe511c013827f050e287400f8a37184600dc13387350e760324171835b021600bc5ef8cc2806f3eec01b402f943a26042b98491029605247f783f704e20d6c1578cd7019201ec5008bc50b76060436f40278b2e00b43ef80490a4a3ee4496810b04be0ada00dc01b007900963b08c2880370004073803d216220d400d401f87124a4a00dc001000a006c25b86831082017c620883312f62a8c560859720a21b847e5801f20fe39cc23a8735008a0324349835b1839007e1c4810125261f3200dc0031bc900160008009000a00c451d80d715c1004e2998453015500160008009000a004c00d92bf0e021c3c983401b807a004e00080050cf21d8438e8683001211fc00188410102012c0068013158e29e454d8ad11552293c51b86e10b2e39cc31f892716e20adc4968947002a1e1423a80450eae149411d40158cf21d846c7872d1b1602a49f08ebe802700140738000801b) (ReplayFast.packedGroup 4 0x2a004c005000222649368329026e4a0c2cb924e800f005c09a802115aa31049a880050b2600040038009070600f2003c005000e00546f285a51ad9001e0028593002e14f4003401780022c3c00b40218042009658780008043001400b88230b26002e41a800a803f00845484017800a000c033926d106a48b40008383030a22640b981c3079239043be852d078608ca001c8350005002e052842b001500562c98001070605c42d28f070013000404f81b0800f182400088991e1a04ec42a4005800225640008b0f000a2afc5668007000222640048025146d001600292208013007c0004005800e001400984b70dda00546f28009172231043768827000220cc5188ac1106e1abc52f81bb07820a948798be7100627ec50b8553056236ca004c0151bca20cc41a817b02b6121c57d880319322a12003c0131082001c4c08a9b15a22afc56686ed0e6e00240188a372446327c5848c6f010e0ab441c85530252101a003d221007a004c00b8ad5002a37946498c41000222646b588331582292432580071825005e00b922080432a54513817123bd005e01e80131bca001441a8001070605ec0ad81c310662bec39a8c65150900160008b0f000a2b5400980011132210400b8a9b15522afc5638acd001228dc010802595a2000441d8f2714ca)) (q (ReplayFast.packedGroup 3 0x3403b4005800225640018001111a001c002800903be0892004c00100063704003c003036a0094845800100060fe401281b50016001c00e80088017000c012800107f222346e2881f004618cc69983d100122e6c66085930a1e163c72d80c08013000c012800100c606d4004800b003620e455c8a4915462b043cc8b71227a1b6437593bc8017007c5234009804a00046e283c70449001e0018001071e00140078224800b0064001c00112b200045878003000a164c0098a9b0b4a28042d08a8b000e28742cb8aa9000200cc51b8abf15a23c9c56640078002080c587809e800700044ac80050006164c0038009104e) (ReplayFast.packedGroup 0 0x440008025112d00060008003036a223400289591fea)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h58 h59 h60 h61 h64 h81 h97 h112 h122 h125 h188
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u33 := (R u97 Z1640 97)
  have u48 := (R u112 Z2435 112)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2904,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z984,Z4031,Z984,Z984⟩,Z1615,Z2362⟩,⟨⟨Z427,(R Z3259 u125 125),Z427,Z427⟩,⟨Z1174,Z4106,Z1174,Z1174⟩,Z1800,(R u121 (R u97 Z2531 97) 121)⟩,⟨⟨Z580,Z3521,Z580,Z580⟩,Z1380,(R u7 Z1971 7),Z2676⟩,⟨⟨(R u112 Z778 112),Z3937,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1510,Z2203,Z2804⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u121 Z3038 121),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1027 u5 5),Z4049,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1639,Z2401⟩,⟨⟨Z474,Z3318,Z474,Z474⟩,⟨(R u121 Z1246 121),Z4126,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1839,(R Z2591 u122 122)⟩,⟨⟨(R u6 Z647 6),Z3642,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1402,Z2017,(R (R Z2723 u49 49) u181 181)⟩,⟨⟨Z863,Z3975,Z863,Z863⟩,Z1533,(R u60 Z2237 60),Z2824⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3158,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1077 6),Z4067,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1715 u33 33),Z2422⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3380,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,⟨Z1312,Z4153,Z1312,Z1312⟩,(R u97 Z1884 97),Z2628⟩,⟨⟨Z686,Z3752,Z686,Z686⟩,Z1456,(R u121 (R u97 Z2098 97) 121),Z2759⟩,⟨⟨Z902,Z3993,Z902,Z902⟩,Z1561,(R u61 Z2279 61),Z2847⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3211,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨(R u7 Z1129 7),Z4086,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1754,(R u112 Z2476 112)⟩,⟨⟨Z557,Z3445,Z557,Z557⟩,Z1356,(R Z1926 u166 166),(R u60 Z2652 60)⟩,⟨⟨(R u71 Z729 71),Z3900,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1484,Z2161,Z2784⟩,⟨⟨(R (R Z948 u67 67) u81 81),Z4013,(R (R Z948 u67 67) u81 81),(R (R Z948 u67 67) u81 81)⟩,Z1581,Z2329,(R (R Z2885 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2909,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z990,Z4035,Z990,Z990⟩,Z1620,(R u112 Z2367 112)⟩,⟨⟨Z434,Z3292,Z434,Z434⟩,⟨Z1184,Z4111,Z1184,Z1184⟩,Z1812,(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨(R Z601 u5 5),Z3551,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u60 Z1384 60),(R u71 Z1988 71),Z2683⟩,⟨⟨(R u1 Z795 1),Z3947,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1514,Z2218,Z2808⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3050 u124 124),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1045,Z4053,Z1045,Z1045⟩,(R u97 (R u65 Z1676 65) 97),(R u112 Z2409 112)⟩,⟨⟨Z481,Z3323,Z481,Z481⟩,⟨Z1286,Z4131,Z1286,Z1286⟩,Z1847,Z2604⟩,⟨⟨(R u6 Z653 6),Z3651,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1407,Z2038,Z2742⟩,⟨⟨Z882,Z3981,Z882,Z882⟩,Z1537,(R u112 Z2250 112),Z2834⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3178,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1093 70),Z4072,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u97 Z1722 97),Z2434⟩,⟨⟨Z527,Z3386,Z527,Z527⟩,⟨(R Z1320 u122 122),Z4158,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1892,Z2639⟩,⟨⟨(R u7 Z695 7),Z3811,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1462,Z2117,Z2766⟩,⟨⟨Z911,Z3997,Z911,Z911⟩,Z1565,Z2303,Z2856⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3231,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1144 71),Z4091,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u97 Z1773 97),(R u112 Z2481 112)⟩,⟨⟨Z564,Z3472,Z564,Z564⟩,Z1368,(R u70 Z1941 70),(R u60 Z2656 60)⟩,⟨⟨Z739,Z3909,Z739,Z739⟩,Z1488,(R Z2167 u122 122),Z2788⟩,⟨⟨Z954,Z4017,Z954,Z954⟩,Z1585,Z2337,Z2889⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z2937 121),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z996,Z4039,Z996,Z996⟩,Z1626,Z2372⟩,⟨⟨Z443,Z3299,Z443,Z443⟩,⟨Z1200,Z4116,Z1200,Z1200⟩,(R Z1824 u164 164),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z610,Z3608,Z610,Z610⟩,(R u60 Z1388 60),(R u71 Z1997 71),Z2692⟩,⟨⟨Z847,Z3955,Z847,Z847⟩,Z1519,Z2222,Z2812⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u61 (R u57 Z3112 57) 61),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1057,Z4058,Z1057,Z1057⟩,(R u97 (R u65 Z1684 65) 97),(R u112 Z2413 112)⟩,⟨⟨Z490,Z3351,Z490,Z490⟩,⟨(R (R Z1295 u58 58) u154 154),Z4136,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1851,(R (R Z2617 u49 49) u179 179)⟩,⟨⟨(R u70 Z668 70),Z3691,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1415,(R u112 Z2045 112),(R Z2751 u125 125)⟩,⟨⟨(R (R Z892 u66 66) u81 81),Z3985,(R (R Z892 u66 66) u81 81),(R (R Z892 u66 66) u81 81)⟩,Z1541,(R u112 Z2256 112),Z2838⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3200,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1100 70),Z4077,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1730,(R u112 Z2467 112)⟩,⟨⟨Z538,Z3415,Z538,Z538⟩,⟨(R (R (R Z1344 u25 25) u59 59) u155 155),Z4164,(R (R (R Z1344 u25 25) u59 59) u155 155),(R (R (R Z1344 u25 25) u59 59) u155 155)⟩,(R u6 Z1909 6),Z2644⟩,⟨⟨(R u7 Z706 7),Z3820,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1476 u125 125),(R (R (R Z2138 u41 41) u58 58) u170 170),Z2771⟩,⟨⟨Z921,Z4003,Z921,Z921⟩,Z1570,Z2311,Z2862⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3244,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1152 71),Z4096,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1778,(R u112 Z2485 112)⟩,⟨⟨Z569,Z3491,Z569,Z569⟩,Z1372,(R u70 Z1949 70),Z2660⟩,⟨⟨(R Z763 u48 48),Z3917,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1496,Z2177,Z2793⟩,⟨⟨(R Z975 u148 148),Z4021,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1590,(R Z2352 u48 48),Z2895⟩⟩⟩,⟨⟨⟨⟨Z162,(R u121 Z2944 121),Z162,Z162⟩,⟨Z1001,Z4044,Z1001,Z1001⟩,Z1635,Z2393⟩,⟨⟨Z466,(R u112 Z3306 112),Z466,Z466⟩,⟨Z1210,Z4121,Z1210,Z1210⟩,Z1831,Z2583⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3633,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1392,(R u71 Z2003 71),(R Z2698 u124 124)⟩,⟨⟨Z854,Z3965,Z854,Z854⟩,Z1525,Z2227,Z2817⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u61 (R u57 Z3122 57) 61),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1071 6),Z4063,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1704,(R u112 Z2418 112)⟩,⟨⟨Z506,Z3373,Z506,Z506⟩,⟨Z1303,Z4148,Z1303,Z1303⟩,(R u97 Z1879 97),Z2623⟩,⟨⟨(R u70 Z676 70),Z3745,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1426 u124 124),(R u112 Z2054 112),Z2755⟩,⟨⟨(R Z897 u66 66),Z3989,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1552,Z2264,Z2843⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z3207 u122 122) u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1110,Z4081,Z1110,Z1110⟩,(R Z1745 u66 66),(R u112 Z2471 112)⟩,⟨⟨(R Z553 u140 140),Z3425,(R Z553 u140 140),(R Z553 u140 140)⟩,(R (R (R Z1348 u25 25) u59 59) u155 155),(R u6 Z1921 6),Z2648⟩,⟨⟨(R u71 Z721 71),Z3865,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1480 u125 125),(R (R Z2143 u58 58) u170 170),Z2780⟩,⟨⟨Z933,Z4007,Z933,Z933⟩,Z1575,(R Z2325 u125 125),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3254,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨Z1158,Z4101,Z1158,Z1158⟩,(R u97 Z1786 97),(R u121 Z2519 121)⟩,⟨⟨Z576,Z3501,Z576,Z576⟩,Z1376,Z1958,(R u60 Z2665 60)⟩,⟨⟨Z771,Z3927,Z771,Z771⟩,Z1505,(R (R (R Z2194 u41 41) u59 59) u171 171),Z2800⟩,⟨⟨Z979,Z4026,Z979,Z979⟩,(R (R Z1611 u64 64) u160 160),(R u112 Z2358 112),Z2900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z2906,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z986,Z4032,Z986,Z986⟩,Z1616,Z2363⟩,⟨⟨Z428,(R Z3260 u125 125),Z428,Z428⟩,⟨Z1176,Z4107,Z1176,Z1176⟩,Z1802,Z2541⟩,⟨⟨Z587,Z3524,Z587,Z587⟩,Z1381,(R u7 Z1976 7),Z2677⟩,⟨⟨(R u112 Z781 112),Z3940,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1511,Z2213,Z2805⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u121 Z3039 121),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1032,Z4050,Z1032,Z1032⟩,(R u97 (R u65 Z1670 65) 97),(R Z2404 u48 48)⟩,⟨⟨Z477,Z3319,Z477,Z477⟩,⟨(R u121 Z1249 121),Z4127,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1841,(R Z2592 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3644,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1403,Z2023,Z2729⟩,⟨⟨Z866,Z3977,Z866,Z866⟩,Z1534,Z2238,Z2830⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u61 Z3166 61),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1086 70),Z4068,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1716 u33 33),Z2424⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3382,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,⟨(R Z1317 u122 122),Z4154,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1886,Z2630⟩,⟨⟨(R u7 Z688 7),Z3756,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1457,(R u121 Z2102 121),Z2760⟩,⟨⟨Z903,Z3994,Z903,Z903⟩,Z1562,(R u61 Z2286 61),Z2849⟩⟩,⟨⟨⟨Z315,(R u61 Z3225 61),Z315,Z315⟩,⟨(R u7 Z1130 7),Z4088,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1763,(R u112 Z2477 112)⟩,⟨⟨Z559,Z3446,Z559,Z559⟩,Z1359,(R u70 Z1935 70),Z2653⟩,⟨⟨(R u71 Z730 71),Z3903,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1485,(R Z2164 u122 122),Z2785⟩,⟨⟨(R (R Z950 u67 67) u81 81),Z4014,(R (R Z950 u67 67) u81 81),(R (R Z950 u67 67) u81 81)⟩,Z1582,Z2334,Z2886⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2910,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z991,Z4036,Z991,Z991⟩,Z1621,(R u112 Z2368 112)⟩,⟨⟨Z437,(R u112 Z3293 112),Z437,Z437⟩,⟨Z1194,Z4112,Z1194,Z1194⟩,(R Z1820 u164 164),(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨(R Z602 u5 5),Z3602,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u60 Z1385 60),(R u71 Z1991 71),Z2685⟩,⟨⟨(R u1 Z798 1),Z3949,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1516,Z2219,Z2809⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u61 (R u57 Z3106 57) 61),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z1051 u69 69) u81 81),Z4054,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,(R u97 (R u65 Z1679 65) 97),(R u112 Z2410 112)⟩,⟨⟨Z484,Z3326,Z484,Z484⟩,⟨(R (R (R Z1291 u25 25) u58 58) u154 154),Z4133,(R (R (R Z1291 u25 25) u58 58) u154 154),(R (R (R Z1291 u25 25) u58 58) u154 154)⟩,Z1848,Z2613⟩,⟨⟨(R u70 Z661 70),Z3665,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1409,(R u112 Z2039 112),(R Z2747 u125 125)⟩,⟨⟨Z884,Z3982,Z884,Z884⟩,Z1538,Z2251,Z2835⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1095 70),Z4073,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u97 Z1724 97),(R u112 Z2462 112)⟩,⟨⟨Z528,Z3388,Z528,Z528⟩,⟨(R Z1321 u122 122),Z4160,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u97 Z1895 97),Z2641⟩,⟨⟨(R u7 Z701 7),Z3816,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1466,Z2128,Z2767⟩,⟨⟨Z913,Z3998,Z913,Z913⟩,Z1566,Z2304,Z2857⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1146 71),Z4092,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u97 Z1774 97),(R u112 Z2482 112)⟩,⟨⟨Z565,Z3473,Z565,Z565⟩,Z1369,(R u70 Z1944 70),Z2657⟩,⟨⟨Z745,Z3911,Z745,Z745⟩,Z1492,(R Z2168 u122 122),Z2790⟩,⟨⟨Z963,Z4018,Z963,Z963⟩,Z1586,Z2346,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z2938 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z998,Z4041,Z998,Z998⟩,Z1628,Z2374⟩,⟨⟨Z459,(R u112 Z3300 112),Z459,Z459⟩,⟨Z1202,Z4117,Z1202,Z1202⟩,(R Z1825 u164 164),Z2570⟩,⟨⟨Z616,Z3610,Z616,Z616⟩,Z1389,(R u71 Z1999 71),(R Z2694 u124 124)⟩,⟨⟨Z849,Z3957,Z849,Z849⟩,Z1520,Z2223,Z2813⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u61 (R u57 Z3116 57) 61),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1060 6),Z4059,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u97 (R u65 Z1685 65) 97),(R u112 Z2414 112)⟩,⟨⟨Z493,Z3352,Z493,Z493⟩,⟨Z1296,Z4138,Z1296,Z1296⟩,Z1852,(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨(R u70 Z670 70),Z3692,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1418,(R u112 Z2048 112),(R Z2752 u125 125)⟩,⟨⟨(R (R Z894 u66 66) u81 81),Z3986,(R (R Z894 u66 66) u81 81),(R (R Z894 u66 66) u81 81)⟩,Z1543,Z2258,Z2839⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3204,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1102 70),Z4078,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1731,(R u112 Z2468 112)⟩,⟨⟨(R Z550 u140 140),Z3417,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R (R (R Z1345 u25 25) u59 59) u155 155),Z4167,(R (R (R Z1345 u25 25) u59 59) u155 155),(R (R (R Z1345 u25 25) u59 59) u155 155)⟩,(R u6 Z1912 6),Z2645⟩,⟨⟨(R u71 Z714 71),Z3823,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1477 u125 125),(R (R (R Z2140 u41 41) u58 58) u170 170),Z2776⟩,⟨⟨Z924,Z4004,Z924,Z924⟩,Z1571,Z2317,Z2863⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3245,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1153 71),Z4097,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1780,(R u112 Z2486 112)⟩,⟨⟨Z572,Z3495,Z572,Z572⟩,Z1373,(R u70 Z1950 70),(R u60 Z2661 60)⟩,⟨⟨Z766,Z3919,Z766,Z766⟩,Z1497,Z2188,Z2794⟩,⟨⟨(R Z976 u148 148),Z4022,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1595,(R Z2353 u48 48),Z2896⟩⟩⟩,⟨⟨⟨⟨Z163,(R (R (R u121 Z2945 121) u122 122) u125 125),Z163,Z163⟩,⟨Z1002,Z4046,Z1002,Z1002⟩,Z1636,Z2394⟩,⟨⟨(R (R Z468 u66 66) u73 73),(R u112 Z3310 112),(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,⟨Z1212,Z4122,Z1212,Z1212⟩,Z1833,Z2586⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3635,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,(R u60 Z1393 60),(R u71 Z2004 71),(R Z2699 u124 124)⟩,⟨⟨Z856,Z3967,Z856,Z856⟩,Z1526,(R u60 Z2231 60),Z2818⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u61 (R u57 Z3123 57) 61),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1073 6),Z4064,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1705,Z2419⟩,⟨⟨Z507,Z3375,Z507,Z507⟩,⟨Z1306,Z4149,Z1306,Z1306⟩,Z1880,Z2625⟩,⟨⟨(R u70 Z677 70),Z3746,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1427 u124 124),Z2060,Z2756⟩,⟨⟨Z898,Z3990,Z898,Z898⟩,Z1553,(R u112 Z2267 112),Z2844⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3208 u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1116 7),Z4083,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1746,(R u112 Z2472 112)⟩,⟨⟨Z554,Z3427,Z554,Z554⟩,Z1353,(R u6 Z1923 6),(R u60 Z2649 60)⟩,⟨⟨(R u71 Z723 71),Z3866,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1481,Z2150,Z2781⟩,⟨⟨Z942,Z4008,Z942,Z942⟩,Z1576,(R Z2326 u125 125),(R Z2882 u184 184)⟩⟩,⟨⟨⟨Z421,Z3255,Z421,Z421⟩,⟨Z1163,Z4102,Z1163,Z1163⟩,Z1789,(R u121 (R u97 Z2522 97) 121)⟩,⟨⟨Z577,Z3505,Z577,Z577⟩,Z1377,(R u7 Z1965 7),Z2666⟩,⟨⟨(R u112 Z772 112),Z3929,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1506,(R (R Z2195 u59 59) u171 171),Z2801⟩,⟨⟨Z981,Z4027,Z981,Z981⟩,(R (R Z1612 u64 64) u160 160),(R u112 Z2359 112),Z2901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2907,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z988,Z4033,Z988,Z988⟩,Z1617,Z2365⟩,⟨⟨Z431,(R Z3261 u125 125),Z431,Z431⟩,⟨Z1178,Z4108,Z1178,Z1178⟩,Z1803,Z2557⟩,⟨⟨Z590,Z3546,Z590,Z590⟩,(R u60 Z1382 60),(R u7 Z1977 7),Z2679⟩,⟨⟨(R u112 Z784 112),Z3943,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1512,Z2214,Z2806⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u121 Z3040 121),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1034,Z4051,Z1034,Z1034⟩,(R u97 (R u65 Z1673 65) 97),(R Z2406 u48 48)⟩,⟨⟨Z478,Z3320,Z478,Z478⟩,⟨(R u121 Z1255 121),Z4128,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1842,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3645,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1404,(R Z2033 u48 48),Z2730⟩,⟨⟨Z868,Z3979,Z868,Z868⟩,Z1535,(R u60 Z2239 60),Z2832⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),(R u61 Z3167 61),(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨(R u70 Z1089 70),Z4070,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u97 Z1720 97),Z2425⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z3384,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,⟨(R Z1318 u122 122),Z4156,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u97 Z1889 97),Z2632⟩,⟨⟨(R u7 Z691 7),Z3757,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1459,(R u121 (R u97 Z2104 97) 121),Z2764⟩,⟨⟨Z905,Z3995,Z905,Z905⟩,Z1563,(R u61 Z2292 61),Z2850⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R u61 Z3226 61),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1139 71),Z4089,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1768 u33 33),(R u112 Z2478 112)⟩,⟨⟨Z560,Z3469,Z560,Z560⟩,Z1360,(R u70 Z1938 70),Z2654⟩,⟨⟨(R u71 Z732 71),Z3905,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,Z2165,Z2786⟩,⟨⟨Z951,Z4015,Z951,Z951⟩,Z1583,Z2335,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2911,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z992,Z4037,Z992,Z992⟩,Z1622,(R u112 Z2369 112)⟩,⟨⟨Z440,Z3294,Z440,Z440⟩,⟨Z1196,Z4113,Z1196,Z1196⟩,(R Z1821 u164 164),(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨(R Z604 u5 5),Z3603,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1386,(R u71 Z1993 71),Z2686⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z3951,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1517,Z2220,Z2810⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u61 (R u57 Z3110 57) 61),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R (R Z1053 u69 69) u81 81),Z4056,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,(R u97 (R u65 Z1681 65) 97),(R u112 Z2411 112)⟩,⟨⟨Z486,Z3327,Z486,Z486⟩,⟨(R (R (R Z1292 u25 25) u58 58) u154 154),Z4134,(R (R (R Z1292 u25 25) u58 58) u154 154),(R (R (R Z1292 u25 25) u58 58) u154 154)⟩,Z1849,(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨(R u70 Z664 70),Z3689,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1412,(R u112 Z2042 112),(R Z2748 u125 125)⟩,⟨⟨Z886,Z3983,Z886,Z886⟩,Z1539,Z2253,Z2836⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3198,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1097 70),Z4075,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u97 Z1725 97),(R u112 Z2464 112)⟩,⟨⟨Z529,Z3390,Z529,Z529⟩,⟨Z1322,Z4161,Z1322,Z1322⟩,(R Z1902 u69 69),Z2642⟩,⟨⟨(R u7 Z703 7),Z3817,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1468,Z2130,Z2768⟩,⟨⟨Z916,Z4001,Z916,Z916⟩,Z1567,Z2306,Z2858⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3242,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1148 71),Z4093,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u97 Z1775 97),(R u112 Z2483 112)⟩,⟨⟨Z567,Z3488,Z567,Z567⟩,Z1370,(R u70 Z1946 70),(R u60 Z2658 60)⟩,⟨⟨Z751,Z3913,Z751,Z751⟩,Z1493,(R Z2169 u122 122),Z2791⟩,⟨⟨(R Z973 u148 148),Z4019,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1587,Z2348,Z2891⟩⟩⟩,⟨⟨⟨⟨Z141,(R u121 Z2942 121),Z141,Z141⟩,⟨Z999,Z4042,Z999,Z999⟩,Z1629,Z2380⟩,⟨⟨Z460,(R u112 Z3304 112),Z460,Z460⟩,⟨Z1204,Z4118,Z1204,Z1204⟩,Z1828,Z2579⟩,⟨⟨Z622,Z3611,Z622,Z622⟩,(R u60 Z1390 60),(R u71 Z2000 71),(R Z2695 u124 124)⟩,⟨⟨Z850,Z3959,Z850,Z850⟩,Z1522,Z2225,Z2814⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u61 (R u57 Z3117 57) 61),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1063 6),Z4061,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u97 Z1687 97),(R u112 Z2415 112)⟩,⟨⟨Z495,Z3353,Z495,Z495⟩,⟨Z1300,Z4139,Z1300,Z1300⟩,Z1860,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u70 Z673 70),Z3696,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1423 u124 124),Z2049,Z2753⟩,⟨⟨(R (R Z895 u66 66) u81 81),Z3987,(R (R Z895 u66 66) u81 81),(R (R Z895 u66 66) u81 81)⟩,Z1544,(R u112 Z2260 112),Z2840⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3205 u122 122) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1103 70),Z4079,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1733,(R u112 Z2469 112)⟩,⟨⟨(R Z551 u140 140),Z3422,(R Z551 u140 140),(R Z551 u140 140)⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R u6 Z1918 6),Z2646⟩,⟨⟨(R u71 Z717 71),Z3825,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1478 u125 125),(R (R (R Z2141 u41 41) u58 58) u170 170),Z2777⟩,⟨⟨Z929,Z4005,Z929,Z929⟩,Z1572,Z2320,Z2869⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3246,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1155 71),Z4098,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u97 Z1783 97),(R u112 Z2487 112)⟩,⟨⟨Z574,Z3498,Z574,Z574⟩,Z1374,(R u70 Z1951 70),(R u60 Z2662 60)⟩,⟨⟨Z768,Z3921,Z768,Z768⟩,Z1499,(R (R (R Z2191 u41 41) u59 59) u171 171),Z2796⟩,⟨⟨(R Z977 u148 148),Z4023,(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R Z1609 u64 64) u160 160),(R u112 Z2356 112),Z2897⟩⟩⟩,⟨⟨⟨⟨Z164,(R u121 Z3036 121),Z164,Z164⟩,⟨Z1003,Z4047,Z1003,Z1003⟩,Z1637,Z2395⟩,⟨⟨(R (R Z469 u66 66) u73 73),(R Z3312 u124 124),(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,⟨Z1213,Z4123,Z1213,Z1213⟩,Z1835,(R Z2588 u122 122)⟩,⟨⟨Z633,Z3639,Z633,Z633⟩,(R u60 Z1394 60),Z2005,Z2700⟩,⟨⟨Z858,Z3969,Z858,Z858⟩,Z1528,Z2232,Z2819⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u61 (R u57 Z3124 57) 61),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1074 6),Z4065,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1707,Z2420⟩,⟨⟨Z510,Z3376,Z510,Z510⟩,⟨Z1307,Z4151,Z1307,Z1307⟩,Z1881,Z2626⟩,⟨⟨(R u70 Z679 70),Z3749,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1428,(R u121 Z2093 121),Z2757⟩,⟨⟨Z899,Z3991,Z899,Z899⟩,Z1558,(R Z2273 u124 124),Z2845⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z3209 u122 122) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1120 7),Z4084,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1751,(R u112 Z2473 112)⟩,⟨⟨Z555,Z3441,Z555,Z555⟩,Z1354,(R u6 Z1924 6),Z2650⟩,⟨⟨(R u71 Z726 71),Z3868,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1482,Z2156,Z2782⟩,⟨⟨(R (R Z945 u67 67) u81 81),Z4011,(R (R Z945 u67 67) u81 81),(R (R Z945 u67 67) u81 81)⟩,Z1578,(R Z2327 u125 125),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨Z424,Z3257,Z424,Z424⟩,⟨Z1170,Z4103,Z1170,Z1170⟩,(R Z1797 u67 67),(R u121 Z2525 121)⟩,⟨⟨Z578,Z3506,Z578,Z578⟩,Z1378,(R u7 Z1967 7),(R u60 Z2667 60)⟩,⟨⟨(R u112 Z775 112),Z3931,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1508,(R (R (R Z2196 u41 41) u59 59) u171 171),Z2802⟩,⟨⟨Z982,Z4028,Z982,Z982⟩,(R (R Z1613 u64 64) u160 160),Z2360,Z2902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2908,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z989,Z4034,Z989,Z989⟩,Z1619,(R u112 Z2366 112)⟩,⟨⟨Z433,(R Z3263 u125 125),Z433,Z433⟩,⟨Z1181,Z4109,Z1181,Z1181⟩,Z1804,Z2560⟩,⟨⟨Z599,Z3550,Z599,Z599⟩,Z1383,(R u7 Z1978 7),Z2680⟩,⟨⟨Z786,Z3945,Z786,Z786⟩,Z1513,Z2217,Z2807⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u121 Z3041 121),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1039,Z4052,Z1039,Z1039⟩,(R u97 (R u65 Z1675 65) 97),(R Z2407 u48 48)⟩,⟨⟨Z480,Z3321,Z480,Z480⟩,⟨Z1269,Z4130,Z1269,Z1269⟩,Z1846,Z2594⟩,⟨⟨(R u6 Z651 6),Z3649,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1406,(R Z2035 u48 48),Z2736⟩,⟨⟨Z870,Z3980,Z870,Z870⟩,Z1536,(R u60 Z2243 60),Z2833⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u61 Z3168 61),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1091 70),Z4071,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u97 Z1721 97),Z2427⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3385,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,⟨(R Z1319 u122 122),Z4157,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u97 Z1890 97),Z2637⟩,⟨⟨(R u7 Z694 7),Z3810,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1460,(R u121 (R u97 Z2107 97) 121),Z2765⟩,⟨⟨Z907,Z3996,Z907,Z907⟩,Z1564,(R (R Z2298 u41 41) u173 173),Z2855⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R u61 Z3227 61),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1142 71),Z4090,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1769 u33 33),(R u112 Z2480 112)⟩,⟨⟨Z561,Z3470,Z561,Z561⟩,Z1365,(R u70 Z1940 70),(R u60 Z2655 60)⟩,⟨⟨Z735,Z3907,Z735,Z735⟩,Z1487,(R Z2166 u122 122),Z2787⟩,⟨⟨Z952,Z4016,Z952,Z952⟩,Z1584,Z2336,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z2936 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z995,Z4038,Z995,Z995⟩,Z1623,(R u112 Z2371 112)⟩,⟨⟨Z442,(R u112 Z3298 112),Z442,Z442⟩,⟨Z1198,Z4114,Z1198,Z1198⟩,(R Z1823 u164 164),(R (R (R Z2566 u49 49) u58 58) u178 178)⟩,⟨⟨Z609,Z3606,Z609,Z609⟩,Z1387,(R u71 Z1994 71),Z2689⟩,⟨⟨Z845,Z3953,Z845,Z845⟩,Z1518,Z2221,Z2811⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u61 (R u57 Z3111 57) 61),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R (R Z1056 u69 69) u81 81),Z4057,(R (R Z1056 u69 69) u81 81),(R (R Z1056 u69 69) u81 81)⟩,(R u97 (R u65 Z1682 65) 97),(R u112 Z2412 112)⟩,⟨⟨Z487,Z3328,Z487,Z487⟩,⟨(R (R (R Z1293 u25 25) u58 58) u154 154),Z4135,(R (R (R Z1293 u25 25) u58 58) u154 154),(R (R (R Z1293 u25 25) u58 58) u154 154)⟩,Z1850,(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨(R u70 Z667 70),Z3690,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1413,Z2043,(R Z2750 u125 125)⟩,⟨⟨Z889,Z3984,Z889,Z889⟩,Z1540,(R u112 Z2254 112),Z2837⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3199,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1099 70),Z4076,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u97 Z1727 97),(R u112 Z2465 112)⟩,⟨⟨Z532,Z3413,Z532,Z532⟩,⟨Z1339,Z4163,Z1339,Z1339⟩,Z1905,Z2643⟩,⟨⟨(R u7 Z704 7),Z3818,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1471,Z2135,Z2770⟩,⟨⟨Z919,Z4002,Z919,Z919⟩,Z1569,Z2309,Z2859⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3243,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1150 71),Z4095,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1777,(R u112 Z2484 112)⟩,⟨⟨Z568,Z3489,Z568,Z568⟩,Z1371,(R u70 Z1947 70),Z2659⟩,⟨⟨(R Z761 u48 48),Z3915,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1494,Z2170,Z2792⟩,⟨⟨(R Z974 u148 148),Z4020,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1589,(R Z2351 u48 48),Z2892⟩⟩⟩,⟨⟨⟨⟨Z161,(R u121 Z2943 121),Z161,Z161⟩,⟨Z1000,Z4043,Z1000,Z1000⟩,Z1634,Z2382⟩,⟨⟨Z463,Z3305,Z463,Z463⟩,⟨Z1207,Z4119,Z1207,Z1207⟩,Z1829,Z2580⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3613,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,(R u60 Z1391 60),(R u71 Z2002 71),(R Z2697 u124 124)⟩,⟨⟨Z852,Z3961,Z852,Z852⟩,Z1523,(R u60 Z2226 60),Z2815⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u61 (R u57 Z3118 57) 61),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1069 6),Z4062,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1693,(R u112 Z2416 112)⟩,⟨⟨Z496,Z3372,Z496,Z496⟩,⟨Z1301,Z4147,Z1301,Z1301⟩,(R (R Z1878 u5 5) u33 33),(R (R (R Z2620 u49 49) u59 59) u179 179)⟩,⟨⟨(R u70 Z674 70),Z3743,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1424 u124 124),(R u112 Z2051 112),Z2754⟩,⟨⟨(R (R Z896 u66 66) u81 81),Z3988,(R (R Z896 u66 66) u81 81),(R (R Z896 u66 66) u81 81)⟩,Z1547,(R u112 Z2262 112),Z2841⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R Z3206 u122 122) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1105,Z4080,Z1105,Z1105⟩,Z1736,(R u112 Z2470 112)⟩,⟨⟨(R Z552 u140 140),Z3424,(R Z552 u140 140),(R Z552 u140 140)⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1920 6),Z2647⟩,⟨⟨(R u71 Z720 71),Z3854,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1479 u125 125),(R (R (R Z2142 u41 41) u58 58) u170 170),Z2778⟩,⟨⟨Z931,Z4006,Z931,Z931⟩,Z1573,(R Z2323 u125 125),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3247,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1156 71),Z4100,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u97 Z1784 97),(R u121 Z2516 121)⟩,⟨⟨Z575,Z3500,Z575,Z575⟩,Z1375,Z1952,(R u60 Z2664 60)⟩,⟨⟨(R u112 Z769 112),Z3925,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1500,(R (R (R Z2193 u41 41) u59 59) u171 171),Z2797⟩,⟨⟨Z978,Z4025,Z978,Z978⟩,(R (R Z1610 u64 64) u160 160),(R u112 Z2357 112),Z2899⟩⟩⟩,⟨⟨⟨⟨Z187,(R u121 Z3037 121),Z187,Z187⟩,⟨Z1004,Z4048,Z1004,Z1004⟩,Z1638,Z2399⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3317,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,⟨Z1214,Z4125,Z1214,Z1214⟩,Z1837,(R Z2589 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3641,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u60 Z1395 60),Z2011,(R u61 Z2702 61)⟩,⟨⟨Z860,Z3971,Z860,Z860⟩,Z1532,(R u60 Z2233 60),Z2823⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u61 Z3129 61),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1076 6),Z4066,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1710,Z2421⟩,⟨⟨Z519,Z3378,Z519,Z519⟩,⟨Z1309,Z4152,Z1309,Z1309⟩,(R u97 Z1883 97),Z2627⟩,⟨⟨Z682,Z3750,Z682,Z682⟩,(R (R Z1449 u25 25) u157 157),(R u121 Z2096 121),Z2758⟩,⟨⟨Z900,Z3992,Z900,Z900⟩,Z1560,Z2276,Z2846⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3210 u122 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1127 7),Z4085,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1752,(R u112 Z2475 112)⟩,⟨⟨Z556,Z3443,Z556,Z556⟩,Z1355,(R u6 Z1925 6),Z2651⟩,⟨⟨(R u71 Z727 71),Z3872,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1483,Z2158,Z2783⟩,⟨⟨(R (R Z947 u67 67) u81 81),Z4012,(R (R Z947 u67 67) u81 81),(R (R Z947 u67 67) u81 81)⟩,Z1579,(R Z2328 u125 125),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨Z425,(R Z3258 u125 125),Z425,Z425⟩,⟨Z1172,Z4104,Z1172,Z1172⟩,Z1799,(R u121 (R u97 Z2528 97) 121)⟩,⟨⟨Z579,Z3517,Z579,Z579⟩,(R u60 Z1379 60),(R u7 Z1968 7),Z2674⟩,⟨⟨Z777,Z3935,Z777,Z777⟩,Z1509,Z2202,Z2803⟩,⟨⟨Z983,Z4030,Z983,Z983⟩,Z1614,Z2361,Z2903⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
