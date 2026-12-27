import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2175963 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3309861) (lf 548883) (lf 548883)) (node (lf 129205167055019) (lf 105565599039546) (lf 129205167055019) (lf 129205167055019)) (lf 117661570236615) (lf 125909316706469)) (node (node (lf 83417800140907063963435012) (lf 3342673) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1532083) (lf 128658162139236) (lf 1532083) (lf 1532083)) (lf 14027448519) (lf 1071986469458690250)) (node (node (lf 4093911069) (lf 1187845) (lf 4093911069) (lf 4093911069)) (lf 9150449853405433495704) (lf 119311441764553) (lf 62129856946257)) (node (node (lf 55528894341157) (lf 16107044881) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866551) (lf 8265136760400524181660) (lf 2089209))) (node (node (node (lf 92369178460297) (lf 3375413) (lf 92369178460297) (lf 92369178460297)) (node (lf 12685025453) (lf 123158187999296) (lf 12685025453) (lf 12685025453)) (lf 119310502125705) (lf 128108608643271)) (node (node (lf 47832446984211) (lf 3318163) (lf 47832446984211) (lf 47832446984211)) (lf 846777897163456660) (lf 62128917192777) (lf 16175177963)) (node (node (lf 2214846487) (lf 2031621) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 136903761928345) (lf 2023635)) (node (node (lf 56628003282983) (lf 125354526933016) (lf 56628003282983) (lf 56628003282983)) (lf 96716463925156082222497824) (lf 123710025195727) (lf 3195139))) (node (node (node (lf 112161730035856) (lf 3178813) (lf 112161730035856) (lf 112161730035856)) (node (lf 11879702695) (lf 139651399532616) (lf 11879702695) (lf 11879702695)) (lf 120410416455883) (lf 128108608659657)) (node (node (lf 10330428900450345598996) (lf 3424615) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 9076653869361651826838) (lf 186923151433748) (lf 62129856929895)) (node (node (lf 14966579351) (lf 15704342535) (lf 14966579351) (lf 14966579351)) (lf 12685107381) (lf 122610245001371) (lf 9372063017957162926262)) (node (node (lf 26940786663433) (lf 126455112319016) (lf 26940786663433) (lf 26940786663433)) (lf 55531042021443) (lf 9371954918371161129118) (lf 3178765))) (node (node (node (lf 663569) (lf 3490115) (lf 663569) (lf 663569)) (node (lf 62126769446957) (lf 16644751446) (lf 62126769446957) (lf 62126769446957)) (lf 14832738507) (lf 132506789159081)) (node (node (lf 7969822186296669536392) (lf 3506545) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184567) (lf 52232641372183) (lf 140203907735783)) (node (node (lf 8265006124671624741008) (lf 13422362641) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356211743) (lf 12839352759550854397980) (lf 1941725)) (node (node (lf 6789194545579406164104) (lf 131953475846196) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1026937276964864197) (lf 15101272225) (lf 3227925)))) (node (node (node (node (lf 303109) (lf 3375401) (lf 303109) (lf 303109)) (node (lf 3020251173) (lf 119859250413626) (lf 3020251173) (lf 3020251173)) (lf 1646665) (lf 1062977070778040516)) (node (node (lf 117110136316053) (lf 3473749) (lf 117110136316053) (lf 117110136316053)) (node (lf 1387141674337476644) (lf 128658296356966) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 14966972619) (lf 1071985919098699946)) (node (node (lf 6241624093) (lf 12214255621) (lf 6241624093) (lf 6241624093)) (lf 11584834534455803985946) (lf 123709622509721) (lf 1657386792662171728)) (node (node (lf 12148088997) (lf 17046683665) (lf 12148088997) (lf 12148088997)) (lf 140200551833759) (lf 69825498701915) (lf 17114800353))) (node (node (node (lf 368657) (lf 3506485) (lf 368657) (lf 368657)) (node (lf 15906349229) (lf 131954281152576) (lf 15906349229) (lf 15906349229)) (lf 128106595131529) (lf 135805324288167)) (node (node (lf 100615985504407) (lf 3473761) (lf 100615985504407) (lf 100615985504407)) (lf 1396149973103861798) (lf 123709085573321) (lf 130307900350669)) (node (node (lf 4228112411) (lf 11274616839) (lf 4228112411) (lf 4228112411)) (lf 33539064504365) (lf 9150593986187843141784) (lf 1728691)) (node (node (lf 11745435815) (lf 16644243480) (lf 11745435815) (lf 11745435815)) (lf 11806208975238511067168) (lf 140202833862871) (lf 3326211))) (node (node (node (lf 9961593105864873607174) (lf 3309887) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12819226795) (lf 125358553464916) (lf 12819226795) (lf 12819226795)) (lf 119860593524939) (lf 132506789404841)) (node (node (lf 101715094462613) (lf 3391851) (lf 101715094462613) (lf 101715094462613)) (lf 31339772813353) (lf 119311307530389) (lf 62129856897103)) (node (node (lf 35736342749209) (lf 10200743953) (lf 35736342749209) (lf 35736342749209)) (lf 12953559221) (lf 999920078253801626) (lf 136905775325369)) (node (node (lf 10920724715757726105608) (lf 139649252048936) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 55531042086981) (lf 53332690051105) (lf 3293453))) (node (node (node (lf 1712273) (lf 3211591) (lf 1712273) (lf 1712273)) (node (lf 97318524526761) (lf 126458467762266) (lf 97318524526761) (lf 97318524526761)) (lf 14832738501) (lf 8855486620552901755048)) (node (node (lf 10404368998033204142098) (lf 3187075) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288703145) (lf 188022327394326) (lf 131407411994831)) (node (node (lf 1466533) (lf 14362001425) (lf 1466533) (lf 1466533)) (lf 69823216705591) (lf 121510733455565) (lf 15839494332)) (node (node (lf 8560118009301034123400) (lf 105565330604086) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 47834058006599) (lf 1876195) (lf 3277079)))) (node (node (node (node (lf 319495) (lf 3506473) (lf 319495) (lf 319495)) (node (lf 4094009381) (lf 128655343566906) (lf 4094009381) (lf 4094009381)) (lf 12101424440460528091144) (lf 1062977070777794724)) (node (node (lf 116560313417877) (lf 3408215) (lf 116560313417877) (lf 116560313417877)) (node (lf 11363464596172608667668) (lf 131957099724906) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040845519) (lf 62129722712109)) (node (node (lf 10805813397) (lf 14227767301) (lf 10805813397) (lf 10805813397)) (lf 103916399583387) (lf 123709622493385) (lf 1657386792661942320)) (node (node (lf 15369412773) (lf 100065759117336) (lf 15369412773) (lf 15369412773)) (lf 9371810785588751483038) (lf 53332690001951) (lf 2040001))) (node (node (node (lf 630829) (lf 3424567) (lf 630829) (lf 630829)) (node (lf 4228259887) (lf 117661166649416) (lf 4228259887) (lf 4228259887)) (lf 8560226109437932765320) (lf 9076870068535266394310)) (node (node (lf 100066162573463) (lf 3375461) (lf 100066162573463) (lf 100066162573463)) (lf 105015777091751) (lf 8855446076609906933904) (lf 16175177957)) (node (node (lf 10805829787) (lf 12885426183) (lf 10805829787) (lf 10805829787)) (lf 11658630518499585654812) (lf 122610379350227) (lf 16712130775)) (node (node (lf 127005338443943) (lf 102265856147496) (lf 127005338443943) (lf 127005338443943)) (lf 12953575609) (lf 122610245099679) (lf 3482023))) (node (node (node (lf 1433759) (lf 3440961) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 16644735060) (lf 16040583343) (lf 16040583343)) (lf 5436448837) (lf 136905372803301)) (node (node (lf 119309428007063) (lf 3342701) (lf 119309428007063) (lf 119309428007063)) (lf 31339772715033) (lf 121510599237829) (lf 69826438324327)) (node (node (lf 53328528777241) (lf 12080021521) (lf 53328528777241) (lf 53328528777241)) (lf 12685058205) (lf 53332555817045) (lf 1121531562716496056)) (node (node (lf 101716168335497) (lf 109963242962996) (lf 101716168335497) (lf 101716168335497)) (lf 117111747322053) (lf 1585320401457348640) (lf 3244303))) (node (node (node (lf 1220629) (lf 3424585) (lf 1220629) (lf 1220629)) (node (lf 8855301943827497320592) (lf 139652607492186) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1695823) (lf 1925227)) (node (node (lf 120409073885339) (lf 3309947) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280873) (lf 122609976533143) (lf 140203773452495)) (node (node (lf 1859751) (lf 15033171985) (lf 1859751) (lf 1859751)) (lf 106115691405495) (lf 14832853149) (lf 1720444884026638398)) (node (node (lf 1342130966160048171) (lf 119858981978166) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 56630687883331) (lf 1876069) (lf 3473689)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3309867) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11611234469) (lf 109964048269376) (lf 11611234469) (lf 11611234469)) (lf 119310502125765) (lf 196819964190758)) (node (node (lf 30238650343447) (lf 3539287) (lf 30238650343447) (lf 30238650343447)) (node (lf 846777897163571364) (lf 139654083887216) (lf 846777897163571364) (lf 846777897163571364)) (lf 62128917192783) (lf 62129722662957)) (node (node (lf 14832345237) (lf 15301640197) (lf 14832345237) (lf 14832345237)) (lf 855787295844221082) (lf 119311307448473) (lf 16175177961)) (node (node (lf 125906229502117) (lf 116558433779736) (lf 125906229502117) (lf 125906229502117)) (lf 35738356260913) (lf 52232909938719) (lf 16712081601))) (node (node (node (lf 1679505) (lf 3359035) (lf 1679505) (lf 1679505)) (node (lf 7449468967) (lf 126457259802696) (lf 7449468967) (lf 7449468967)) (lf 1663051) (lf 9076870068535266164902)) (node (node (lf 1253401) (lf 3506533) (lf 1253401) (lf 1253401)) (lf 7010591510958326464662) (lf 119861130461395) (lf 15906676941)) (node (node (lf 10671579287) (lf 14630469639) (lf 10671579287) (lf 10671579287)) (lf 106115557187741) (lf 121510733439131) (lf 17114783927)) (node (node (lf 15503646887) (lf 117659019165736) (lf 15503646887) (lf 15503646887)) (lf 5033730115) (lf 140202699579551) (lf 3178761))) (node (node (node (lf 1187857) (lf 3547567) (lf 1187857) (lf 1187857)) (node (lf 62125695688745) (lf 125358687682646) (lf 62125695688745) (lf 62125695688745)) (lf 7315497029) (lf 136904835899561)) (node (node (lf 119309428007061) (lf 3408241) (lf 119309428007061) (lf 119309428007061)) (lf 35737953443865) (lf 972894631594852500) (lf 110621361574202983892762670)) (node (node (lf 123705863954585) (lf 12482723857) (lf 123705863954585) (lf 123705863954585)) (lf 35738356244527) (lf 51133398294557) (lf 876635)) (node (node (lf 128105521160357) (lf 123157382692916) (lf 128105521160357) (lf 128105521160357)) (lf 116561924391109) (lf 15101321437) (lf 3391763))) (node (node (node (lf 29139004497941) (lf 3162443) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550840499) (lf 131956428636256) (lf 12550840499) (lf 12550840499)) (lf 6375989319) (lf 130307900334283)) (node (node (lf 119859250954395) (lf 3441023) (lf 119859250954395) (lf 119859250954395)) (lf 136901614182553) (lf 9076770979996205891734) (lf 8855513644349823500462)) (node (node (lf 1351717) (lf 15435874321) (lf 1351717) (lf 1351717)) (lf 106115691372703) (lf 15101305037) (lf 17114718431)) (node (node (lf 15772000427) (lf 128655075131446) (lf 15772000427) (lf 15772000427)) (lf 118211393167559) (lf 195719848296484) (lf 3277083))))) (node (node (node (node (node (lf 1161964988953313284) (lf 3326245) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 15772115115) (lf 109963645616186) (lf 15772115115) (lf 15772115115)) (lf 126457663258823) (lf 130307766132933)) (node (node (lf 83418980732527781374738436) (lf 3375445) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 131956697071716) (lf 1482805) (lf 1482805)) (lf 14966989007) (lf 1071986469458690218)) (node (node (lf 6241394717) (lf 10200743941) (lf 6241394717) (lf 6241394717)) (lf 9150449853405299277976) (lf 136903762043093) (lf 62129856946225)) (node (node (lf 10773132750418941878276) (lf 16107315312) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 140200551866543) (lf 1826911) (lf 2089201))) (node (node (node (lf 109961364504713) (lf 3391797) (lf 109961364504713) (lf 109961364504713)) (node (lf 15906250925) (lf 125357211287616) (lf 15906250925) (lf 15906250925)) (lf 128106595147913) (lf 135805726957799)) (node (node (lf 47832447049751) (lf 3375457) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 101553310987325458780586000) (lf 132507057873101)) (node (node (lf 4228128799) (lf 17046683653) (lf 4228128799) (lf 4228128799)) (lf 35738222026805) (lf 9150593986187843240136) (lf 2023603)) (node (node (lf 56628540153895) (lf 126454038577176) (lf 56628540153895) (lf 56628540153895)) (lf 11806208975238779568176) (lf 140202833862875) (lf 3219847))) (node (node (node (lf 253969) (lf 3195197) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 117661971955796) (lf 12819243183) (lf 12819243183)) (lf 129206509478091) (lf 128108608659625)) (node (node (lf 10330428896601853558792) (lf 3457383) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 9076653868811560468630) (lf 186922681532436) (lf 69826572574827)) (node (node (lf 14966841503) (lf 16107044871) (lf 14966841503) (lf 14966841503)) (lf 12685107373) (lf 120410684874907) (lf 16712130793)) (node (node (lf 31338833174537) (lf 128654135607336) (lf 31338833174537) (lf 31338833174537)) (lf 46734412161093) (lf 9371954918370892693662) (lf 3195149))) (node (node (node (lf 1187977) (lf 3178821) (lf 1187977) (lf 1187977)) (node (lf 62126769446953) (lf 139652339056726) (lf 62126769446953) (lf 62126769446953)) (lf 15906480331) (lf 136904835670185)) (node (node (lf 7969822190145161576584) (lf 3539313) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107875993) (lf 188022797295686) (lf 132507192058063)) (node (node (lf 8265006124671490523280) (lf 13422960712) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 69823350956087) (lf 123709890978005) (lf 1941693)) (node (node (lf 8560118009301034123428) (lf 16644472884) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1630279) (lf 8302034753247350751392) (lf 3162391)))) (node (node (node (node (lf 565253) (lf 3408169) (lf 565253) (lf 565253)) (node (lf 3288703013) (lf 123157785346106) (lf 3288703013) (lf 3288703013)) (lf 44535120453701) (lf 1062977070778040484)) (node (node (lf 117110136348821) (lf 3490133) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387141674337476628) (lf 131956831289446) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 16040714443) (lf 1941613)) (node (node (lf 10537361557) (lf 12482723845) (lf 10537361557) (lf 10537361557)) (lf 105016045559979) (lf 136903762043081) (lf 1657386792662171696)) (node (node (lf 15369314469) (lf 17046839422) (lf 15369314469) (lf 15369314469)) (lf 7084410014100092207262) (lf 53332690034719) (lf 17114800321))) (node (node (node (lf 630801) (lf 3522869) (lf 630801) (lf 630801)) (node (lf 8707709976289488486564) (lf 16644571200) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107132035209) (lf 128108608413863)) (node (node (lf 118208171548823) (lf 3490145) (lf 118208171548823) (lf 118208171548823)) (lf 1396149973103861782) (lf 123709085556937) (lf 130307900350637)) (node (node (lf 4228112407) (lf 12080021511) (lf 4228112407) (lf 4228112407)) (lf 33539064504349) (lf 9150593986187708924056) (lf 135255098540210)) (node (node (lf 12282306727) (lf 139648178307096) (lf 12282306727) (lf 12282306727)) (lf 11806208974138999439392) (lf 123710025162911) (lf 3350935))) (node (node (node (lf 1302673) (lf 3350935) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 126458065109076) (lf 16040452267) (lf 16040452267)) (lf 128656686547147) (lf 136904835915977)) (node (node (lf 119307280507029) (lf 3441003) (lf 119307280507029) (lf 119307280507029)) (lf 31339772813337) (lf 121510330785989) (lf 62129856897071)) (node (node (lf 53328528793625) (lf 10201735192) (lf 53328528793625) (lf 53328528793625)) (lf 12953559213) (lf 990912328639266970) (lf 16712016089)) (node (node (lf 10920724719606218145800) (lf 100067638165556) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 97926090784102505085681668) (lf 53332689952801) (lf 3326221))) (node (node (node (lf 1543675923) (lf 3342663) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 128657491050586) (lf 106114751783085) (lf 106114751783085)) (lf 15906480325) (lf 9150634525732254580904)) (node (node (lf 10404369013426501156891) (lf 3195259) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 106115288703129) (lf 1540282755446259734) (lf 131407411994799)) (node (node (lf 1859749) (lf 14362484822) (lf 1859749) (lf 1859749)) (lf 69823216672815) (lf 14832853205) (lf 2089087)) (node (node (lf 8560118009301034107016) (lf 109963377180726) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630151028807) (lf 15772475619) (lf 3375385)))) (node (node (node (node (lf 581639) (lf 3522857) (lf 581639) (lf 581639)) (node (lf 7315234853) (lf 131953878499386) (lf 7315234853) (lf 7315234853)) (lf 1477220814650114056) (lf 1892455)) (node (node (lf 1237015) (lf 3424599) (lf 1237015) (lf 1237015)) (node (lf 103915996995733) (lf 16644915306) (lf 103915996995733) (lf 103915996995733)) (lf 8781650092566125297862) (lf 59930565189709)) (node (node (lf 12684894365) (lf 14362001413) (lf 12684894365) (lf 12684894365)) (lf 105015911276715) (lf 136904298930389) (lf 1657386792527724592)) (node (node (lf 99517413531813) (lf 102264782405656) (lf 99517413531813) (lf 99517413531813)) (lf 9371810785588483047582) (lf 69825498701903) (lf 1974497))) (node (node (node (lf 9887797121271134814212) (lf 3473719) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7449485359) (lf 119860189937736) (lf 7449485359) (lf 7449485359)) (lf 8560262138234951729288) (lf 9076870068535266394278)) (node (node (lf 117658348617879) (lf 3391845) (lf 117658348617879) (lf 117658348617879)) (lf 105015777091735) (lf 14430150867) (lf 132507057823949)) (node (node (lf 10805829783) (lf 13422362631) (lf 10805829783) (lf 10805829783)) (lf 11658617006051033448476) (lf 122610379350219) (lf 16712130743)) (node (node (lf 127005875314855) (lf 105564391079976) (lf 127005875314855) (lf 127005875314855)) (lf 12953559225) (lf 140202699612367) (lf 3514795))) (node (node (node (lf 1695903) (lf 3473729) (lf 1695903) (lf 1695903)) (node (lf 8781505959783715651750) (lf 139652204838996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241787981) (lf 132506789388489)) (node (node (lf 88520954912905) (lf 3285391) (lf 88520954912905) (lf 88520954912905)) (lf 35737953542185) (lf 121510330671253) (lf 61030076833839)) (node (node (lf 53330676293661) (lf 12080783412) (lf 53330676293661) (lf 53330676293661)) (lf 7084401006900703232156) (lf 53332555817037) (lf 1040491)) (node (node (lf 128105521160359) (lf 116560312827956) (lf 128105521160359) (lf 128105521160359)) (lf 125907840344261) (lf 12986944728738600452128) (lf 3260687))) (node (node (node (lf 29138736029715) (lf 3457353) (lf 29138736029715) (lf 29138736029715)) (node (lf 8855301943827497287824) (lf 125359358771296) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 5436465223) (lf 13355938164705535279146)) (node (node (lf 120409073901723) (lf 3416479) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280857) (lf 9076798002144061571270) (lf 140203773452463)) (node (node (lf 1466539) (lf 15033573472) (lf 1466539) (lf 1466539)) (lf 106115691405487) (lf 123709890928845) (lf 17114783983)) (node (node (lf 102816082665643) (lf 123157516910646) (lf 102816082665643) (lf 102816082665643)) (lf 56630687948871) (lf 59930162274341) (lf 3490073)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3457327) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12684992683) (lf 116561118134336) (lf 12684992683) (lf 12684992683)) (lf 128106595147973) (lf 1612349146650951718)) (node (node (lf 47830836387863) (lf 3440987) (lf 47830836387863) (lf 47830836387863)) (node (lf 846777897163571348) (lf 17047683198) (lf 846777897163571348) (lf 846777897163571348)) (lf 53331750395977) (lf 13429734148749316948012)) (node (node (lf 14832607389) (lf 15435874309) (lf 14832607389) (lf 14832607389)) (lf 855787295844155546) (lf 136903762026649) (lf 16175145169)) (node (node (lf 1026919682631073957) (lf 117657945423896) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 35738356260897) (lf 69825364418639) (lf 1144050660901912768))) (node (node (node (lf 1417373) (lf 3391803) (lf 1417373) (lf 1417373)) (node (lf 7449600047) (lf 128656283091016) (lf 7449600047) (lf 7449600047)) (lf 12175256455500821782594) (lf 9076870067985174806694)) (node (node (lf 18143619768341) (lf 3539301) (lf 18143619768341) (lf 18143619768341)) (lf 9076653869361651925158) (lf 1744981) (lf 15906676909)) (node (node (lf 12819095707) (lf 15033171975) (lf 12819095707) (lf 12819095707)) (lf 12953559227) (lf 121510733373595) (lf 16577781975)) (node (node (lf 127005875364007) (lf 119858042454056) (lf 127005875364007) (lf 127005875364007)) (lf 1450199766641705027) (lf 9371954918371161194702) (lf 3211529))) (node (node (node (lf 139273) (lf 3391811) (lf 139273) (lf 139273)) (node (lf 62126769446959) (lf 126458199326806) (lf 62126769446959) (lf 62126769446959)) (lf 7315628109) (lf 128108474212521)) (node (node (lf 6789122479188201341064) (lf 3441009) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107974313) (lf 990909030104334484) (lf 132507192090855)) (node (node (lf 106113677893785) (lf 12483436602) (lf 106113677893785) (lf 106113677893785)) (lf 35738356244511) (lf 53332555767885) (lf 876603)) (node (node (lf 101716705222793) (lf 125356405981236) (lf 101716705222793) (lf 101716705222793)) (lf 125358017413317) (lf 15101321433) (lf 3424531))) (node (node (node (lf 46731190542357) (lf 3195211) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482931) (lf 16644833376) (lf 1482931) (lf 1482931)) (lf 7449731143) (lf 130307900137643)) (node (node (lf 119859250970779) (lf 3473791) (lf 119859250970779) (lf 119859250970779)) (lf 7084382990303170461848) (lf 9076798002144061472918) (lf 9372026984762365821102)) (node (node (lf 29140078370853) (lf 15436226662) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117023) (lf 15101304989) (lf 17114718399)) (node (node (lf 129205167038635) (lf 131953610063926) (lf 129205167038635) (lf 129205167038635)) (lf 127007486189767) (lf 1603340847750348836) (lf 3211553))))) (node (node (node (node (node (lf 73733) (lf 3227943) (lf 73733) (lf 73733)) (node (lf 1053944579064430763) (lf 116560715481146) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 126458200129735) (lf 128108474179749)) (node (node (lf 99516339658901) (lf 3391829) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339638464533) (lf 16644866148) (lf 31339638464533) (lf 31339638464533)) (lf 16040730831) (lf 1071986469458493610)) (node (node (lf 4093878293) (lf 11274616837) (lf 4093878293) (lf 4093878293)) (lf 1531963) (lf 119311441764505) (lf 62129856716849)) (node (node (lf 10773348923201055662084) (lf 2031633) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 140200551866527) (lf 53332690034775) (lf 2089185))) (node (node (node (lf 109962438246537) (lf 3424565) (lf 109962438246537) (lf 109962438246537)) (node (lf 12684992677) (lf 126456722931776) (lf 12684992677) (lf 12684992677)) (lf 128107132035269) (lf 131407277777095)) (node (node (lf 84022336846697872777953286) (lf 3408225) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 31339772698647) (lf 101553901283135817486237712) (lf 132507057873069)) (node (node (lf 6375612447) (lf 1187847) (lf 6375612447) (lf 6375612447)) (lf 35738222026797) (lf 8265118743802991411352) (lf 1859795)) (node (node (lf 56628540203047) (lf 128653061865496) (lf 56628540203047) (lf 56628540203047)) (lf 11806208975238779568160) (lf 123710025195679) (lf 3227907))) (node (node (node (lf 385041) (lf 3277117) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 119860995244116) (lf 16040468655) (lf 16040468655)) (lf 129207314784459) (lf 136905372803303)) (node (node (lf 10330428900450345598984) (lf 3506535) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1515577) (lf 1531274456545656852) (lf 62129856929839)) (node (node (lf 8191210140627843104918) (lf 2031623) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12685107357) (lf 999920078253867210) (lf 16712130777)) (node (node (lf 10920724719606218145828) (lf 131952670539816) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 55530505183301) (lf 1843297) (lf 3244301))) (node (node (node (lf 1319057) (lf 3227973) (lf 1319057) (lf 1319057)) (node (lf 91880723694654925561987088) (lf 123159932829786) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14027432133) (lf 9150666052579048063176)) (node (node (lf 7969822190145161560200) (lf 3252619) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297257) (lf 1540282755446259734) (lf 140203907735759)) (node (node (lf 1368229) (lf 14227767313) (lf 1368229) (lf 1368229)) (lf 69823350956079) (lf 15101305051) (lf 1810621)) (node (node (lf 8560081976655523119240) (lf 139650057355316) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 47833655337027) (lf 15504023779) (lf 3211543)))) (node (node (node (node (lf 73735) (lf 3424553) (lf 73735) (lf 73735)) (node (lf 4094042157) (lf 125356808634426) (lf 4094042157) (lf 4094042157)) (lf 40136939708425) (lf 1044961022799544484)) (node (node (lf 98966516727957) (lf 3539285) (lf 98966516727957) (lf 98966516727957)) (node (lf 1387139475112755220) (lf 16644882534) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 14966972615) (lf 62129722712165)) (node (node (lf 12684861595) (lf 12885426181) (lf 12684861595) (lf 12684861595)) (lf 105016045559963) (lf 119311441666201) (lf 13577312605488510795824)) (node (node (lf 12148121765) (lf 92369177608216) (lf 12148121765) (lf 12148121765)) (lf 9371810785588751548590) (lf 53332690001999) (lf 2040049))) (node (node (node (lf 368645) (lf 3359031) (lf 368645) (lf 368645)) (node (lf 1433647) (lf 139650862661696) (lf 1433647) (lf 1433647)) (lf 8560262142083443769540) (lf 131407143526599)) (node (node (lf 118209782161559) (lf 3514795) (lf 118209782161559) (lf 118209782161559)) (lf 1396146674501730326) (lf 132505178579145) (lf 15906726093)) (node (node (lf 6375596055) (lf 12214255623) (lf 6375596055) (lf 6375596055)) (lf 35738221977645) (lf 1794139) (lf 17114800375)) (node (node (lf 15503532199) (lf 98967321215016) (lf 15503532199) (lf 15503532199)) (lf 106115691421881) (lf 122610245099727) (lf 3416479))) (node (node (node (lf 1433745) (lf 3375425) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 128657088397396) (lf 12819226791) (lf 12819226791)) (lf 1679437) (lf 136904835915945)) (node (node (lf 101715094462601) (lf 3506539) (lf 101715094462601) (lf 101715094462601)) (lf 35737953558569) (lf 121510330785941) (lf 69826572574799)) (node (node (lf 53330676293663) (lf 11274616849) (lf 53330676293663) (lf 53330676293663)) (lf 12953559197) (lf 999919527894007962) (lf 16712016057)) (node (node (lf 10920724719606218129416) (lf 102266661453876) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 97926681079912863791333380) (lf 53332555735073) (lf 3162383))) (node (node (node (lf 1812127763) (lf 3375433) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766697) (lf 131956025983066) (lf 106114751766697) (lf 106114751766697)) (lf 15906611405) (lf 9150666052579047833768)) (node (node (lf 102815008792731) (lf 3219847) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184565) (lf 1540282755446259734) (lf 140203773485263)) (node (node (lf 1400999) (lf 14630469649) (lf 1400999) (lf 1400999)) (lf 69823216672799) (lf 121510733455517) (lf 8523604031)) (node (node (lf 1400875) (lf 116560447045686) (lf 1400875) (lf 1400875)) (lf 56630687899719) (lf 1892579) (lf 3408153)))) (node (node (node (node (lf 1122313) (lf 3162411) (lf 1122313) (lf 1122313)) (node (lf 7315365933) (lf 16644522042) (lf 7315365933) (lf 7315365933)) (lf 1477224663142154248) (lf 61029808136231)) (node (node (lf 30238247673875) (lf 3473751) (lf 30238247673875) (lf 30238247673875)) (node (lf 101716973625493) (lf 139653681234026) (lf 101716973625493) (lf 101716973625493)) (lf 1712209) (lf 59930565189677)) (node (node (lf 14832378013) (lf 14630469637) (lf 14832378013) (lf 14832378013)) (lf 105015911211163) (lf 123709622493337) (lf 132507192107217)) (node (node (lf 125905692598437) (lf 105563317338136) (lf 125905692598437) (lf 125905692598437)) (lf 9371806279240076607646) (lf 69825498701855) (lf 1974465))) (node (node (node (lf 1286289) (lf 3506487) (lf 1286289) (lf 1286289)) (node (lf 3154468903) (lf 123158724870216) (lf 3154468903) (lf 3154468903)) (lf 8560262142083443769480) (lf 8781695141208057757862)) (node (node (lf 117659959230615) (lf 3424613) (lf 117659959230615) (lf 117659959230615)) (lf 101717107859607) (lf 14698586323) (lf 132507057823917)) (node (node (lf 12819112095) (lf 14227767303) (lf 12819112095) (lf 12819112095)) (lf 106115557187765) (lf 122610379350171) (lf 17114783975)) (node (node (lf 12282355879) (lf 109962437656616) (lf 12282355879) (lf 12282355879)) (lf 12953559201) (lf 140202699612319) (lf 3547567))) (node (node (node (lf 1695919) (lf 3506497) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 119861129461846) (lf 1450033) (lf 1450033)) (lf 7315529805) (lf 132506789388457)) (node (node (lf 101715631349909) (lf 3342703) (lf 101715631349909) (lf 101715631349909)) (lf 35737953542169) (lf 990910679573217476) (lf 69826438291535)) (node (node (lf 53330676293657) (lf 12214255633) (lf 53330676293657) (lf 53330676293657)) (lf 1564735) (lf 53332555816989) (lf 1040475)) (node (node (lf 128104447402121) (lf 117659824472116) (lf 128104447402121) (lf 128104447402121)) (lf 125908377215173) (lf 1585320401457250336) (lf 3293455))) (node (node (node (lf 46730922074131) (lf 3490121) (lf 46730922074131) (lf 46730922074131)) (node (lf 8855301943827363070096) (lf 126458870415456) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 5302214727) (lf 131407546245323)) (node (node (lf 102265185861787) (lf 3359103) (lf 102265185861787) (lf 102265185861787)) (lf 106115288604825) (lf 8191327264458147414166) (lf 9372026984762366017742)) (node (node (lf 1859755) (lf 15301640209) (lf 1859755) (lf 1859755)) (lf 106115691405471) (lf 15101305045) (lf 17114783967)) (node (node (lf 129204361732267) (lf 125356540198966) (lf 129204361732267) (lf 129204361732267)) (lf 98531217785703672605851654) (lf 195720318328900) (lf 3522841)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3211569) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15906218155) (lf 117660629778496) (lf 15906218155) (lf 15906218155)) (lf 110514274869385) (lf 196819494158374)) (node (node (lf 47832447000599) (lf 3178845) (lf 47832447000599) (lf 47832447000599)) (lf 828761849185206420) (lf 62127843418185) (lf 13429720636300764741676)) (node (node (lf 8117414157133615939732) (lf 15704342533) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 846779546229620890) (lf 123709622395033) (lf 8892402629997261095088)) (node (node (lf 1368103) (lf 119856968712216) (lf 1368103) (lf 1368103)) (lf 35738356162593) (lf 69825364418591) (lf 3162371))) (node (node (node (lf 1679517) (lf 3440955) (lf 1679517) (lf 1679517)) (node (lf 91277957943850287122169894) (lf 131954818023496) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12175328513094859710530) (lf 132506789404901)) (node (node (lf 13745439023113) (lf 3359079) (lf 13745439023113) (lf 13745439023113)) (lf 9076653869361651925142) (lf 51132995510293) (lf 8855504637150434525356)) (node (node (lf 14966579355) (lf 15301640199) (lf 14966579355) (lf 14966579355)) (lf 103916399665325) (lf 122610245066955) (lf 16577781943)) (node (node (lf 1035927981531660455) (lf 123156577386536) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1613893) (lf 8265145767599913156766) (lf 3227913))) (node (node (node (lf 270353) (lf 3424579) (lf 270353) (lf 270353)) (node (lf 35737416605737) (lf 128657222615126) (lf 35737416605737) (lf 35737416605737)) (lf 14027432139) (lf 136905372803273)) (node (node (lf 7969714099905612644488) (lf 3457393) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107974297) (lf 990910679573102740) (lf 132507192090831)) (node (node (lf 123705863938201) (lf 12885426193) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956091) (lf 53332555767837) (lf 745531)) (node (node (lf 128105521225897) (lf 126455917625396) (lf 128105521225897) (lf 128105521225897)) (lf 125358554284229) (lf 15101321425) (lf 3522835))) (node (node (node (lf 46732801155093) (lf 3342667) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550856883) (lf 139653010145376) (lf 12550856883) (lf 12550856883)) (lf 7449862223) (lf 131407411962059)) (node (node (lf 1286173) (lf 3506559) (lf 1286173) (lf 1286173)) (lf 9150449853405433594024) (lf 9076798001593970114710) (lf 9372026984762097385646)) (node (node (lf 55528357437477) (lf 15704342545) (lf 55528357437477) (lf 55528357437477)) (lf 105015911309487) (lf 14832804045) (lf 17114587327)) (node (node (lf 12550791339) (lf 16644489270) (lf 12550791339) (lf 12550791339)) (lf 127008023060679) (lf 128108474425541) (lf 3277089))))) (node (node (node (node (node (lf 172037) (lf 3309863) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 117660227125306) (lf 1417261) (lf 1417261)) (lf 126458200178887) (lf 130307497435301)) (node (node (lf 117108525703317) (lf 3424597) (lf 117108525703317) (lf 117108525703317)) (node (lf 33538661720085) (lf 139653278580836) (lf 33538661720085) (lf 33538661720085)) (lf 13893198023) (lf 1062978719843958954)) (node (node (lf 6241361941) (lf 12080021509) (lf 6241361941) (lf 6241361941)) (lf 4094124075) (lf 136904298930391) (lf 62129722499121)) (node (node (lf 11611218085) (lf 2031761) (lf 11611218085) (lf 11611218085)) (lf 140200551833775) (lf 53332690034767) (lf 2089153))) (node (node (node (lf 237585) (lf 3473717) (lf 237585) (lf 237585)) (node (lf 15906218149) (lf 128655746220096) (lf 15906218149) (lf 15906218149)) (lf 128107668906181) (lf 131407277777063)) (node (node (lf 84023517438318590189256710) (lf 3440993) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 34638307581975) (lf 114912858317001) (lf 15906726117)) (node (node (lf 2080595991) (lf 10200743943) (lf 2080595991) (lf 2080595991)) (lf 35738222026781) (lf 9150593986187843240088) (lf 1859763)) (node (node (lf 10846928735012546469894) (lf 131951596797976) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 11806208975238779502624) (lf 123710025162959) (lf 3260675))) (node (node (node (lf 647185) (lf 3309885) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 123159530176596) (lf 11745452199) (lf 11745452199)) (lf 129207314800843) (lf 132506789404873)) (node (node (lf 10330428900450345582600) (lf 3539303) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 35737953558581) (lf 119311307530437) (lf 69826572574823)) (node (node (lf 1318945) (lf 17046683655) (lf 1318945) (lf 1318945)) (lf 106115557138589) (lf 999920078253867162) (lf 16712130745)) (node (node (lf 10920688686960707141640) (lf 16644374568) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 55531042054213) (lf 53332690051153) (lf 3260685))) (node (node (node (lf 1450129) (lf 3342661) (lf 1450129) (lf 1450129)) (node (lf 91882494582086001678942224) (lf 125358956118106) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15906513101) (lf 9150666052579048063144)) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (lf 136901614297241) (lf 188022797295638) (lf 140203773485287)) (node (node (lf 1400997) (lf 14228267092) (lf 1400997) (lf 1400997)) (lf 69823350956063) (lf 123709890977949) (lf 15906611389)) (node (node (lf 8560118005452542083208) (lf 102266795671606) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56629748359235) (lf 15772459235) (lf 3227927)))) (node (node (node (node (lf 188423) (lf 3457321) (lf 188423) (lf 188423)) (node (lf 7315267629) (lf 126456320278586) (lf 7315267629) (lf 7315267629)) (lf 1477224663142154308) (lf 1062975421309026468)) (node (node (lf 116558702772373) (lf 3359063) (lf 116558702772373) (lf 116558702772373)) (node (lf 1387141674136010772) (lf 139653412798566) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 16040714439) (lf 62129722712141)) (node (node (lf 14832345243) (lf 13422362629) (lf 14832345243) (lf 14832345243)) (lf 103916399648923) (lf 136903762043033) (lf 13577312605488510795824)) (node (node (lf 15369347237) (lf 98966247473176) (lf 15369347237) (lf 15369347237)) (lf 9371810785588751548574) (lf 69825498701911) (lf 2040033))) (node (node (node (lf 630813) (lf 3408183) (lf 630813) (lf 630813)) (node (lf 3288719399) (lf 116561655005256) (lf 3288719399) (lf 3288719399)) (lf 7969930299079227113608) (lf 131407143297191)) (node (node (lf 118209782210711) (lf 3539297) (lf 118209782210711) (lf 118209782210711)) (lf 11437260579666835849238) (lf 8855446076609906966672) (lf 15906726061)) (node (node (lf 6375858207) (lf 12482723847) (lf 6375858207) (lf 6375858207)) (lf 35738221977629) (lf 12765570287955624935450) (lf 16712130791)) (node (node (lf 100617059377319) (lf 100066832859176) (lf 100617059377319) (lf 100617059377319)) (lf 12953575613) (lf 140202699612375) (lf 3449251))) (node (node (node (lf 1695889) (lf 3408193) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 131955623329876) (lf 16040452263) (lf 16040452263)) (lf 5167996997) (lf 128108608430249)) (node (node (lf 119307280507017) (lf 3309933) (lf 119307280507017) (lf 119307280507017)) (lf 35737953558553) (lf 117112149942421) (lf 69826572574767)) (node (node (lf 35736342732825) (lf 11275477032) (lf 35736342732825) (lf 35736342732825)) (lf 12685058221) (lf 1810525) (lf 16711884985)) (node (node (lf 128104447402149) (lf 105565196386356) (lf 128104447402149) (lf 128104447402149)) (lf 97926681115943859833552900) (lf 1585320401457348688) (lf 3211535))) (node (node (node (lf 1234000593027235859) (lf 3408201) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 132503030833321) (lf 16644784218) (lf 132503030833321) (lf 132503030833321)) (lf 8707854109071898132676) (lf 9150666052578913616040)) (node (node (lf 120407194837147) (lf 3277179) (lf 120407194837147) (lf 120407194837147)) (lf 101716973658265) (lf 122610110881991) (lf 140203773485231)) (node (node (lf 1466535) (lf 14630920282) (lf 1466535) (lf 1466535)) (lf 96114251522628260181950494) (lf 14832853197) (lf 69826438225983)) (node (node (lf 1342104577880981547) (lf 117659958689846) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 47834057990211) (lf 1925347) (lf 3424537)))) (node (node (node (node (lf 40134926082057) (lf 3195179) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686315) (lf 139650460008506) (lf 11879686315) (lf 11879686315)) (lf 1477224663142137864) (lf 196819964190790)) (node (node (lf 47830433718291) (lf 3490135) (lf 47830433718291) (lf 47830433718291)) (node (lf 103915996881045) (lf 16644964464) (lf 103915996881045) (lf 103915996881045)) (lf 53331750412361) (lf 62129722662989)) (node (node (lf 12684861589) (lf 15033171973) (lf 12684861589) (lf 12684861589)) (lf 855787295844221098) (lf 136903762026697) (lf 16175194345)) (node (node (lf 125906229469349) (lf 109961363914776) (lf 125906229469349) (lf 125906229469349)) (lf 1581121) (lf 69825364451415) (lf 1843393))) (node (node (node (lf 1417361) (lf 3522871) (lf 1417361) (lf 1417361)) (node (lf 4228243495) (lf 125357748158536) (lf 4228243495) (lf 4228243495)) (lf 8560262142083443753096) (lf 9076843046387410583718)) (node (node (lf 117659959279767) (lf 3457381) (lf 117659959279767) (lf 117659959279767)) (lf 105015642742935) (lf 14698602707) (lf 16175177933)) (node (node (lf 14966595743) (lf 14362001415) (lf 14966595743) (lf 14966595743)) (lf 106115557187757) (lf 121510733439179) (lf 17114783959)) (node (node (lf 15503581351) (lf 116559507521576) (lf 15503581351) (lf 15503581351)) (lf 4765294659) (lf 140202699579599) (lf 3383707))) (node (node (node (lf 113261375897744) (lf 3522881) (lf 113261375897744) (lf 113261375897744)) (node (lf 35737416622121) (lf 123159664394326) (lf 35737416622121) (lf 35737416622121)) (lf 6241755205) (lf 136904835899593)) (node (node (lf 101715094446217) (lf 3375473) (lf 101715094446217) (lf 101715094446217)) (lf 31339638497305) (lf 990910679573217428) (lf 69826438291503)) (node (node (lf 87045020344130017658339344) (lf 12215001142) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356244535) (lf 51133398294605) (lf 1040443)) (node (node (lf 128104984289445) (lf 119858847760436) (lf 128104984289445) (lf 128104984289445)) (lf 125908377247941) (lf 1585320401323032608) (lf 3326223))) (node (node (node (lf 46732801122323) (lf 3539273) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282405043) (lf 128657893703776) (lf 12282405043) (lf 12282405043)) (lf 6375989323) (lf 131407546245291)) (node (node (lf 119857371906203) (lf 3383707) (lf 119857371906203) (lf 119857371906203)) (lf 136902151184553) (lf 9076798002144061571222) (lf 9372026984762366017710)) (node (node (lf 1017911383730471076) (lf 15302008932) (lf 1017911383730471076) (lf 1017911383730471076)) (lf 140200686117051) (lf 123709890928797) (lf 17114783935)) (node (node (lf 12550774955) (lf 126456051843126) (lf 12550774955) (lf 12550774955)) (lf 98531217821735768159698950) (lf 195720318328868) (lf 3162395)))) (node (node (node (node (lf 110512261243017) (lf 3309873) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686309) (lf 119859653066816) (lf 11879686309) (lf 11879686309)) (lf 128107668906183) (lf 1612349146650951718)) (node (node (lf 47830836371475) (lf 3342685) (lf 47830836371475) (lf 47830836371475)) (lf 846776247694688404) (lf 62128917192781) (lf 132507057873125)) (node (node (lf 1302559) (lf 16107044869) (lf 1302559) (lf 1302559)) (lf 855786745484361882) (lf 136904298930329) (lf 2023651)) (node (node (lf 30239724216359) (lf 123155503644696) (lf 30239724216359) (lf 30239724216359)) (lf 35737953509409) (lf 123710025195735) (lf 3187075))) (node (node (node (lf 1679533) (lf 3473723) (lf 1679533) (lf 1679533)) (node (lf 11879702699) (lf 16644636744) (lf 11879702699) (lf 11879702699)) (lf 12175328519692063703115) (lf 136904835916005)) (node (node (lf 18143619751945) (lf 3408231) (lf 18143619751945) (lf 18143619751945)) (lf 9076626847213796245654) (lf 186923151433796) (lf 1957999)) (node (node (lf 12819095703) (lf 15435874311) (lf 12819095703) (lf 12819095703)) (lf 103916399665309) (lf 122610245066907) (lf 16577650871)) (node (node (lf 1384489) (lf 125355600674856) (lf 1384489) (lf 1384489)) (lf 46734412128323) (lf 9371954918371161194654) (lf 3326217))) (node (node (node (lf 401425) (lf 3457347) (lf 401425) (lf 401425)) (node (lf 62125695672361) (lf 131955757547606) (lf 62125695672361) (lf 62125695672361)) (lf 13758980293) (lf 136905372803241)) (node (node (lf 7969822190145161576596) (lf 3482023) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297269) (lf 1761367) (lf 132507192090799)) (node (node (lf 8265006124671624773776) (lf 12886089792) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356211759) (lf 12839366271999406604316) (lf 1702429935492874298)) (node (node (lf 128104984289417) (lf 128654940913716) (lf 128104984289417) (lf 128104984289417)) (lf 125358554316997) (lf 15101304993) (lf 3195157))) (node (node (node (lf 46732801187861) (lf 3178833) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499315) (lf 126459138850916) (lf 1499315) (lf 1499315)) (lf 14027448523) (lf 131407411765419)) (node (node (lf 2214830101) (lf 3539327) (lf 2214830101) (lf 2214830101)) (lf 9150449853405433594008) (lf 123709622509781) (lf 1974385)) (node (node (lf 55528894308389) (lf 15704662122) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309471) (lf 14832803997) (lf 1148553160883421374)) (node (node (lf 15772016811) (lf 139650191573046) (lf 15772016811) (lf 15772016811)) (lf 127008023109831) (lf 130307497681093) (lf 3227941))))))
set_option maxRecDepth 524288 in
private def p2175963 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e345e6891e97e318745f7c19d057d2fb63db888f09c52fae59a890317d3143c3a84be7854a0b3448286590c9a2df448c891b121e0fb45da8be5977a18725e2c65717892f8e01280e301c2044409a815e972f221444487ad0f6221bc45b8b97082d2eb628d8bac97c31a2c3874bdf91e6202a5cbcbcb172d2f7659584e297b7239c4494bd98b1e2b3c2714bd791ee223a3d7c4a1110e1ebc2e74b7b8cb22df448c890f176a2e445bd4b7396fa192c5b98905123606740d18bd5964624225e9c009000a2f3258dc7231202022458d829b17a3089414e4bcf86aa0d8c5b58908979b098c0e64bbd963a22c25b9c657177a2dca5e5c6511789037e17987890e62143c04484b3162e037c26b85b9022a057a5decbbd12312cd659a8920908723b44214bc987da185a5e3c5e70e552cde3ab87531216247413c87d78bde1caa19ac279066a0a62153c2a707511eae02487ab0fad2cd60498b35013a24240048007000a1e444868bc7120e0b5414688230f5a1fb459b80c6978f2c8c13b82df0f02248c3ab890b0682059414c47058ee20ea438285d496ff12842ea4b2f8e66002c0028b7d0c9a243c597891a96a722f447b886c966b024c4898b3516a624243c8890d05aa0b645bf4b95896e2e5259ac791121a2cd4398800b0012001c0028155018e1fb43d68823110a22cc14684c3120e2444259827b0e5617a45e2cbb512312e765ce84c4978722145e0c8f311492dfe483890503562c8a5bdc86f1016002c004800516fe072420b890509422dea5dfc2df0ea12ef65d28bb48d671acc02048138f6a204a406c8e710192eee0a1824d07212e065c0880c96a70b3c5a94bb996a22c625dbc5930ee12ed600580090bf12ec61ea8608965f2ec41f68b2f11892ece3638616976306740d986631236243c5d7c3ed0c392eb65b2891097571b1c30c4b7786e22dda5d4c1b30c652e9e13e838106312e965c8880a97470ff43184ba197321fb25cfc24d00ad2e7644385d70f5f1ebc4534b9b9732213a420c84106612dce00480050cc62dca5ccc8f310452dfe005800516fe105c5cbc4a1123d2e562cf84f6972721bc5c8c8f311652e3e1548b8d958620223f9c8ad0fe52e2e3988b1697132c744514b8787a213525c2c82d170723dc42647f791d21fda5c0c8e710a12dfe322865f1236068c4824b7d8cc62d0a5bdc65f123d2de61a0831896ef09f415e4b75852e183a5b9c1c912092dc61f681b312352dbe577861896db130c4884b6b8e6609dc16f82bc901f1ec44074b698b5a111c2a64b678d7601025b2c00b000e130a5b1c4b309f12d86561882096bf1afc3194b5d896a158c2a3482b8f6a20aa1a5c34b00812d6e479882305192d663d9888a96af128420b886f16ab1eb445985f896a71e444864b5189862d3e45b8b4d91be22225a5c28d11162d264568828968f21bc5a2c8f311092d0e178875096832b9c4134b3f91ee23d259ec27b05312cee47388da967316bc27e4b3782aa2cd63c78916900b239440248398f6e20e2599c3fd16492cc61ea8436965f104c43ac7b310e92cb61f984e308fa185a595c89311ce23e2594c3fd0c6d2c9e1f18616964b12cc28084f8964709dc39982df057d2c8639d83fd0c96142c31b872509f12c7e4108b1d91ee22f258dc7230e42135c26c829b023611a40204b19878e17e258bc4b30a0613da58ac60d0c1611ac1ec4b09891e2c22589c6f3091e015a588c2030d112c3e0d6864d0c6d2c3636d868896171cbc3954b0984a2015a583c463043a0102582c1fd063d2c0e1638263034605fc30c8b01838a2bfe45e88f710112bf6394830f0a8d2bee0f9831a95f30ef425f4acd83ee0c5a55ccacd15712bde2f4872a95eb028c0508aaa95e70aa430c8af190662bbe46f88c295db07dc18e4aeb8e6e0e142dc877e95d30c640a18546959b080c5664ae78f6222da572c09d05552b8e1e384be95c3068c1544acf959e223a56fc7730e552b4e2da85b300ad2b4639a85eb0e552b3e3db8882958b000c0c08ac4959b25cc5678ad30e4a1c9c18e8ad1159a29f43aa8a65068a0d0c2a58adb8ade0102566cad1159e2b4c393831d063e25cc1c28acd15ba1a12568cacf15a61c9c18e831f12e62b4453e83850706015c2218ada95a72b3c56c897315a629f456f8acd15ba1a0a56fcad314fa2b3c1c28281063d2b761a28ab295b70d141a1804095a72b3c4b9875514ca2b4c5688ad985020c72568c34515a12b4e3438ab3068a15c418e87290a952b3e4b98ad3021a2adc07985ef15ae2b3453e8ad115662b3a56bc6830d1208a4231804095ab2acc3414ad394f60a042f78973062e04ec56986830d12118c56a80f1088e010402b8227049a05da56aca650eaa1e0453e4ad3827625cc12880570dda122c53e8acf0eaa29940788ab2956f29943aa8ab695a325cc3aa8a65068611140204acf8bde1a1a566c6ef0dda015a3e7c7cf0f8700cc3d1c7a30f852b2e360861895931e7c03b879d8f3a000a563c003158b00cc3ce88e90f812b0e47b882c95830a0418b4abf87c6138a55ec7b707da2aee45e8616957329dc3a98ab794fa2ad63c08a7a95671abc35680409563111c2d98544955f1c9c3918aa0955b0ff42794aab834a2aa600180490f4223b43e74aa78f9e0122552c1ad0c6d2a8e05684f8954306cc31b4a9f83120a7254ec08909b1) (ReplayFast.packedGroup 6 0x174265bc2030d0d32d60ba872a9967024c2734cb197ae228a657c8f5195b23dc46b4cab8dfa1a02654c2790631329e04480e48b53313c2d44ca590260732651c06500c602b4650c2e701c516a62d4804f009615ac2ba85c0993f1b0430b4b118bde2c42646c07119192d5e0568b56991b0ef426c4c6982fe17da2d4c039006a31a464685a90b5e160264ecc991305326e2f7868099331e344c34c978ee21d5c1aa836312b6255c13e8318992b01a403387610e39323663485d9007200d42c084b719191f5e4c5875312fe1d5c4ad827d0fad324e2f38c9184fe1caa646c98713161d5c4ad8753191a25fa647c68b0be932363988c8b85021f5a644c2810e55321e0348063190b0ff4325850b0869320e2858750990301f41464c7f8346186263ec4a10b9d31ee47c883191ce20c263cc8f918ef239c4604c7582fe0a245a08b1898e717ac3404c7187c62fb2637c897115a20d2636c4e3159e12fa635c06900c6013c01c840707be10c2634c987009e012c2ec87810b85319e31f865112f6260c0d18c6584c6072a631c60912ed318604e84e698bf00d404847b7813a1edc44784e698af315c1454c5d84c61c2a62dc16b0e553166033806305ca2f5262bcbd710412ff64bf878117f9315617282be98a70c843b44c5182961752617cc2f189f1e044c34c4d837218ea625c1b90c6d30be5fe897e967305545bf4857889615323dac73716711eb63da88568a2725fc0bc85130f5a22fc4c38c4d1896253c0bf8953185e09e41a08298989b1d3c4c34c4b80ce018c0f081eb033a197c3268983159625ea624c2df04ee0a62623c4a10e11311625087129887019c0318c4185ca07aa61fc6d10c3130f604e8c3b86ae0aaa61cc08f053d30de2a783bd09b530d634587689867068c30e45138a26261a349c693180b0f242fa48b3811e0a82289c8b30a263012618c2ab018a20b641688f70fd530164bf85f50d1a30b2289cc05129e05fc4a9817912fe00d428989630a2e14840478c3118660a7a289c513185b1e344c14513980a253c1e389670a36252c00b851312e630ac4b585f302fe254c0bc897f094230c4616829918670d046174c2d85da30b40aa895e986309e4617c75b12b530b616282df05da255c4af809d04c603143898b3b96761fba602c17900ce018c602897b130e19343a781ea9857142c2818963078e259a614c68d0be9309e0a7807901813096197828a9847023426d47a191da1e82610c15507551f3e3e78048983f02742744c178422082c1d54c0592fe30144c1868d0d82305a60ecb53081d305e45985f5130e0ef43098c1712c60f1c4b385030a2625ac4b98c1b87da128460cc70911ae2aee47b8aba982f01a4031804f0a16198c2038430982b0d8405182aa980b30144bf4c13829a0d841d44c1185e207aa607c94b181b01f42614c0b86460e92604c19d0c31301e3a9897e980b1e0c5fe4c038d1a2fda600c551097d1f063e0803297ff05fc58c4bfd8ea6262a5fdc52112962fe603e84c097ef0f1c2fa479f96a217d23cec79f0f392fd61f684e297e701f41454beb8862258a5f3c3c70bea2d3c25f4b69896e2da243cc8e910f12f8e22f83de856b059415a829c97bf12d42a34bd5836607a21a5c34d06952f4e23384650c111b8e1ff86e2979f11a41ec4bcb88d20f7a5d6c5e50c192e5e16b8017018d2dee531850314a52dce25b8b718a9a15142b880f495b715c456d4b6d86920a6a5b1c3fb0c61208e5ef882296af14145b14b4d83560afa59bc873169a130a597c8df10e52c6e13f82bc8dc71b8c31849098d161822482c1b9057d1ece1f1863a838f067415440df8f660b144908b35120624043c8890d01be1c8c399872d1212248c16382cd0eae1d543a98907120a242c48a891d06820a6c14c808503262acc020856f0ed1037e490878f122e1e4448687b30016002400280df120e0b4c48281c70cb2198c32f8919121e2d5c48f41c7812624843d982c50f22243406f8907058e242416989050f1e245c59a890317d6244c3a8852117ea2eb4487892311061d5c2c787b71216223c13e84e316e20afa06fc9210f1e1e4448687b3058a2cd4481809312022f3c3a581c701be244c5f3890916d62c8c5978be281bf024c49087b30f2224341628bcf0e96071c487878f122e002c003800501be24445cb84c2838f00240028b7d0cba2f14482891f11660b3413187ad1212202c591819d038d1ece4908b351206002c00480070f2224343c789170f661ccc398872f0e5a1d143a389091226246c49183630b1e1e3448f86c70ee223d43db882111060a344838b1b16d91ece4908791121a002c00480070f662dcc483828d10462cdc4134b7392421e4448687b317961d343a5878f122e2cd448180931202002c0038b730986244404480e1004a2dec0ea8bd49797002c004888511122cde3d687b1101622dc5e585f9123e246432c8bd31209037e4908b351206024c48080df09662cdc49147b392422cd4481800b0012001c5f98bcf120e0a3441487b311161d4428d8b6c979f24843c8890d166a240c049800b000e1d4428d85210a3e143c488890f122e244c26188830f6e223c47a8bf512462f3c3a9858f123a138c3b883e307da1afc48d85eb0c612fd63c0892097e724843c8890d166a240c0048007000a0bcc17c8907120a0a3441187ad1016)) (q (ReplayFast.packedGroup 6 0xedc1e7423b847608e41544d698b1e31826b3cd570c651f2601988a10f91237646e88df1151359604e82cb055a31bc275481d965e10523d1c09305591e863d0800284cb099401987a31039219647288649ac708c411782a89ac3080418b4d5f821602426aec01f01b534a61018d289ab712546acc3e30869355e0b7816d062d355635f83e30c61354e00f852101c52cae5958c609aa314843a84d4f84320c5a552c73b0e4a2a926a6c435086611941ef4d4b8ea6293227ac72109e9352613c83169a8f198c3a84c838e62320a6a2c7310ea1350e14083189a8317bc69fc4b7191134f62d7877e9a7717bc69cc4b70e5534d61f18d349a6f051c2ea4d35892a10ba449c8e71126139a656c709117b32b445e4d338eaa2912698ca450eaa294a697c1ab057534b62c784e69a570f4c3044d29863e0c5c0868ad69a4f01243e687b88d6b1a9c34146b38d6a1aca692c203063d348e0d982ba9183239c4608618970706e41614b17807a00ec35e488f8bca0fec31b438f827e050c58b438d871e01441c642c19706223a15cc2c10e460ae25d4c73d1751312e2f6873d1895348613e8317063a0dfc07b457b8afe15f402045798af215ec02044738b1a175423984e287670ecc1d782ba9a3f00f401f83529a3b050c1c84d1b853a0a6408b808e9a330b34689c357055133760c5860a95e7068c5794ccb8966140c26b4cc982fe2fec6344c978e5a1cdc5304c63889615225d2cba503911f3647487cc97f72d041444bbd94de145c5194b478c2e2ef42fa48f782f60cb414448f58176261a316c4bf169e17e2310c09309d102ee3c689830c5a25ec31080bb0a2633442b5856512e600e43c0898b0b1e1b1c67e88b787be22da439c7811315188605d878d0a2633442b289730c5a25ec26f806900c6013c2a7887312c60fb43c0898b0c42163c66e40bb8f0202ea443c3c7081e22165a384be8177153c289862d19a215944b9856b12ce1e345fe8983009a013c01c898b0dfa163c3b287610f221d2c4af8bfb11f223d444288e711ee0ef41ec88871126228c262852109ce174405d894a97f718b44bd878d13061b1c668856512e6144c2c78c970a76326a5f5c65d19f52f063458b7384c61c4a45bc06900c60f8c1f68cc890e7195c67c476784fa0b0a316c78117fa33442f5862d0e5214dc29c876710e6256a442c06900c623e447a88e711ee224c45184e318fa0f8c5f5476784061a1c3b3831c8c5b33442b58b73116e25cc3168bfd0bd61cbc289854f0e5625dc4b385eb0e5e137c027803907be09fc4ab827b12a62fec4b18401078e18c425f86db0dce22145e0862097f701a40318437086214845fd83e31296220c04e88f7111e13a25b9cbfd0c5a22dc4b985eb19a21cbc289854f0ad61a9c4b386090c160ef425f888311ee223c5b986e71316163c2718c2b87c6301e0b2863696e717ac0b286329663145c59848b78aca334245ac8e7110e12fa3ebc8e7110d18b632589630c7e25dc322851319a2153c2b2856b12e6259c1e384bf110a23cc45287810c43260c4c5858f18f916a647388b48a27012c2d48cd112d6261c39884b70a261cac31084fd0fae143c13f80b08a2725ac2d4898719a218843eb856b0a9e17bc25b873109fa1c9c287894b12ce012c01a804f0072112c058808f16e634544bb8c2b0a2617e445b88df1112131403e895305be0d0414d462192d6261c3eb850b12c633442b289730e62013c1f1862d080618842f585e5130625fc4bb84a118561a342078b93972617d2316c98719a225ac39884b70b521cac316854d0502344a316ccd112d612dc4c387310e561f5c027803908960a044ad8c070ec218b2603c50b009e100c01c844b0dce21ce3ab898a8faf261c3c0896b130e1cc466884b70fae21ca3f7c8e70fdd21ce4c585a919a225ac4c3856512e612dc39884f309ee15ac0328063009600d44ab879112be0d8c3b0878d10e6301c665872a980f02c4072827b012121ce4c1898b12ae024c39884b7009a013c162874d0556332c43986fd0c5a301a439c3e312ce00e4643896307b2128441988df10e6103c66583c718c521c64738870999b14046664c958da231fa41bc859106d18b6316872a8c43334425b85a9009e00e4310872b0502344c2a6844b0d421b6c316c1730d051886310862d1929345e2f78c909a2b09fc57b4d098ec23422665c7531995344e025803501e9344613b872a9a1f09f43954d0d878e1312685c27b0e553426340853b0631341e2f68c889a0b1b044bf4d03894205542eb4ccd8e763332680c17f051933fe1f68cfd89c6185c577889499f701a4031804f19f3101c21a4cf799d2214a67ac94b197e254a679c1ad0c6533c631f86329663195c5984cef8d8e260a676caf702d2183a598c06900c62cc2675c71119d3237c46e4ce787da3396250840e99c71d0c3954ce18b0a337e1f68c7d19bb32c42714cdb8e6e13ca5a4c4b309e5222e4458b490515336604e82cf18c20d8c63782aa99af2b0c4414cd585562bd415447d18fa20122669c09d07da13a2668c96f130e1e043aa898a999f175c455c8ad115533362598aac999717bc4bf4cc9885e258a663c203062d331634685f69987024c1554cc184061a0a65fc06500c60bcc28d8ca6997b024c2754cbb8346230e1f684e30f6322543d888c30c3932e60aa8c611962) (q (ReplayFast.packedGroup 6 0x39a63618a789ccf1274347870889db0c8461a43f587ea13b2732ce5d0a95398e09e854a9cc3175422985d09cbf06d415d4e5d821602321fbc017082a0fdc20b4dbd802600346de89329cb719045d14e598d4e1da272bcdf5154d3956353860e9ca71fbc4534e5180321052727c95300ad125e25984d8824f02b439f82bc80db049c03680e88823125c1f48410825f04bc2c68aa69c9b05ec194820f10460732725cb2f081d1fee3fd8aa702ae2cd624b85d4800f001c0028b350185379639f8de49c930f5426a4e4780da139a722c077051d378e39984b70a1e378a721c07709810efe3e683bf154d3906397863a9c7f278436389dc9c7b01ec0634e3b87c6103a1dfc7c1077e1e8271ccdf517f138de41487f316b2209c597807d002e0f1c5718b970b9a105a71ac3bd0c1938ce2f3860a9c631f3455387d10f4a1f046fa83be9c5f02843ce4e2d90160712715c3231c1538a6328863f153221ec5474e27945a0d5c4ff4e2591161302711c3c70985388602d805f039908ce11982390389387e3e68aa70f8237d41e484c4877f0efc25f4e1d8e7e378a70dc3bd0c1d386603b84c29c2f255c4a58ca312d538561e385fa9c271b1c5124e1195061b0c5404e0f8a1610da706c70b0e1209646d64e0b80fa35f4704cb9b0515381e2f781f90d0538161918e03829a0e92700c32b1bff01fc1454dfd802e105a6fdc697093e1c226fcc17f0bf536d62448d828aaf155c6da4df78db618c26fac55d0ab61f0a6f9cb2f0fe137c65a0828c9bdf01f45a58bf89bbf156c6ef48d18d16311234dc69b006623421fbc3b707ed2a8e39f8aa29bdb25e449f87ce9bd705fc6464de98cba2a626f3c89711a626ac17389fe8817102c2e74c8d97222e642fc8c8d0519379625985051bc702b427b4de183422aa26efc49b0b9d377613183a29bb702b415e4329865205ec1444dd984c6225a6ebca91094228ea6eacbc3097d374e45585ce9ba30b341544dcf84c60b4c1d14dcd86d20aaa6e5c48f080137262f2863f0e5e18c26e3ca4104c631126e2c5190859370e34887c29b8317943044dbf81260af26dec4a1082936ee030805d0ba925be4b7805690f7098c43d4003879a000c4334db98eae1d7453847fd8f521ff2435c00310d536de2ad8db5879212fa46fc32311bd36ce3ab8755141136c66d88db314ca165c52b4db38b12163c52a4db194fa298c2c28a7083eb07d43424daf8906123421a4dad893e12643e7434781160d1c14d4dab813a13aa6d4c3d70c1d369e125824f02ed36960db863a9b47080c35286829b43120c2584d9f86ba0da44f44d9d827a03d26cdc04f0096170a6ccc4a1002e10526cbc9c9151e30cc4ff45bb8b7612442e0805102821bf431284f89b2b124437e8d9380a2170a2dfc5ef1a1516ee2df80530b75364638b87190d01363e0a080b29b1b139c6c5cc6f0559362613d872b02d60a626c3c27b05352e0e0318024961f2c3c4d782cf13192c3e16c82cd132123ce07a854a91e3136408c84d491df18cc31d841f0cdd23b634188eb82ce183a474c98f05ce272a473c51711cb192c3a848df85a605fc14448d386ae0b341d148ad8cae1d42450c681043a1a2244bc15505b20eaa43dc357059a068c1548861970a0e8a42fc2cd0346072c630801a90bb05f42fb484b8e7a2e0a11fc72f161d085e11f82168037016c00d401980b6006200ec05b0039006e006801a8033003400c401d801a0072019c84b0065000e42580029007212c40147bf90961efa024c8a100911f1e46987c68f53234c3d447a791a61e9a3d2c8e50f491ffe47287fe8fcf23943f347e191ca1f823dec8e50f79206e476881a90b323b443d481791da205a3efc8ed0fbd205647488148fc723a43f147d991ce1f623e9c8e70fa51f6e47987da80df23cc037483b91e620ea3e5c8590f951fd642c87f48fab22b43ea485b915a225a1ddc8df077508f646f823c8ebf23bc3af481b91d61d7a3eec8f10ebd0eee42f83ba8fb7216c1dd47d990ba0eea3eac861077508f640d823c80df1f6403747d38fb601ba3e5c7dd00dd01263ea80488f8f1f4c02440338f9600ca3e2c7c500651ea63e3803280071ea400147a78f4e000a3d2c7a50005319e1668c6695eb003c57a4aab80222aaa6b6c5e71ad92fae28b8bea984f0b5461342b584fe0ad26c2c6c11791223e320888e970709fc5c14d5385f2354a6bfc73d1afd348e39e8d2296f309e45bc40a7801e029a586c5eb1619099e02f826682af01740ab4083800e020a0c1c009030506160048184814b003c05241a78022069a1fbc01307ed0fd600983f4879b002c1e643cb80160f2a251c06109452c3e2f68b0e8037001400d4019800a0062252c06109490076002801c8103001c0404c838cae320a1c7c731071d085e03382169947143c6514c598c9a3162599c73b166512c603484b0895f01a4257427380ce09ca13ac06704e90586032816082c701940b1427180ce09c20afc06502bd360e22f844a9b0319643a84217842e09c26bfc27d1a4535f60aa82d5074935ee22386869af30ffc31d4d77888e1a026bac4470bd61ba43404d73803e0392371c73b0dc52e8e39d8ba2904b239c4124d718e761caa6b7c1950c15331e1408cc6919323cc4644d6d8d521a0422f86088d4b1a8c35280409ad707ec18b47cd8f9a01221e7c415082e) (ReplayFast.packedGroup 6 0x3d262cd83e909c5302e163835718153d1e32687509e8b2d145fc4f438b0a31827a0c58d1669222e03e888b17f138de03e8e369acb0fb46b24f3f855a2b0c451436d86da02641554f3d8ad63cee25a84da908b1ea44224f39968a130a79bc2ab1e6b2d8414543ad853a0eb414f43b9877210ea799c83705593cc61f986169e5f028c2734f2d95860ab2795c37706760c5a702c35b1c092ede3668bb688a70ea408083a288a3114422984be81ff3cac1d2810301fe1302795c109020a1302794c50d09ed3c9e12d823b0e153c962c28c7c9e4719ec18d4f218472084c3e74f1f84021a0a78ec36305513c6e43884169e3302ac0af4e3782fe38dc1464f179116131278ac2630389234e13188d298af01f462b8c609e2705fc1318ee110a20e8a788c0e501c204cc0af4f0f878e375463e4e8388663a0c21b4f0d82aa2fe4785cbc30ba13c261e38f0782fe18b2782c64b08013ace1e48eb29e0712242a54f01826e057a753c4ff1d4d1aae0c085f68d531aac35480409dff0bcc77ec08905351ec63d884e8983f0fb400b861d16a72d4c20a42af834602741f68017183e225444c880f0fea20dc0e580c5073a0aba77dc481080d3be61f883f315513bde1a7835100813bd603e888b09853bce04e89aa9de3087418e4eef8632086c18f4eed8262178a11ac23503dd3bae0cb860a9dd31b0c2fa8ee798ba3b965c888d89dc70aac76c83610f993b862d485f69dbf0e0418b4edd9572282a6fbc5eb1bed0cd616f82ba85d70bac19a4edb827202c276cc2ab046e0ab276bc1b305ca079a039c07305153b5632d801f08653b4e27c8ed1891a100a767c48f08050826030805b082e25820f8c20903e13b363fa889880db1fdc0364ecb84b60e8a5f9c2d517e53b2620d83da9d8f12d42b184d69d8b1a04761c48708013b0663b8bc8998b05fc6624ebf80c2017c3884b678d722d9a75dce2102fe25d21e1c3c3081d3ade2ba8ea78966135a74cc013001e13a274ac033110137e61e486971bf1396e2f28e5a9d170b4c5154e818e5e19143a84e5f84fe397a739c0251c9b1d5c4f24e4b8d2e1c4a714c2d902aa0ea26f3c6990e1534de2f586a70c821e867398682825f117c1ed40258eae27244c48947124629f475a87910f1a28b454c832305a6098c69b8025150e05fc46f8827173233a4407884f039a071446988970756379c1d18015046e27fc4d5814702a6172c745871314c61a5c34c87c3025d009653e8d3713921e44516878d1532098c16983231312251c4918025104e20844148b9919d22f5c5ac884f11a6225c1d58de7074627fc4d5814702a604942e483590e6622b45c18a411d1631146d88a630b1a04bc3e887e70f42294c72184bf014a0f0c27487c3081a39323d0c583060a3a0428d856b17be021c0718329827203d2012c9c90f2228b41698323051205e41458071065229f469b878d15323a045298e011d3201dc4d5802510a221c43d0875b152a1a9c2f3860b0e9a38a432b89ff170602b428780e08f4329f4531875b152a1a9c2f3860b0c1e195c31f83bd1482339c54743e587da103a012c9c904c626244a3892307560e8c01281250b92172c1ac85210a1e2904531858d025e0efc3e187a111120f0c1f28e4a9d03160c4e4826314fa3a5c740856b1b621cc42818b49004a13641f18851077a0f544388ce5148134de4e48791145a1e3454c826305a60c8c69b8a8702fe237c41388211732203c5eb884f039a071446988970756379c1d18015033a27fc4d5814706aa3a2c15c8cb314c537263de87c49a6f27243c88a2d0f1a2a6413182d3064634dc4138821173233a45eb884f11a6225c1d58de713fe26ac0a38733115a2e0c52084a10e221afc7458a6309c60f8c1f68dc9151d34de4e48791145a0b4c191828902f20a2c0388e9514a63a644d5878d1532098c3ad8a950d4e179c305874b0e9a195c0128b831482215407284a1115634da012c9c91316234c44b83ab1bce27fc4d581470e66039445680249d2b27243c88a2d0f1a2a6413182d306463a9c4108b9917ae213c46988970756379c4ff89ab028e1ccc28d88ad0ea22e0c520863f01c62a3c04980ad1d2a298a753c9c90f2228b43c68a9905a60c8c145828900e205e475b8ea71d753af63d688ae9d77332c7408a630e4a182c30786570c7e0ef45208a8f09420fb42718eb99d22103a75bc6a71d493a0613184db09ae146c4d5889710a221c47404eb58eae2a6a759c3c1158d3ac62e781250bad3abe24f84590e11386e0bc8e1a9d5b194c1ec4eab87ca138a754c153020e1742753c56b1b713a963ad8a949d4712cc28084d49d4301ac0534e81877a0f547408a409d3f141426b4e9d896a15ac26b48ad8a4222b274dc60b0c1e195c1ec4e9985ae2fca74bc4b3096a36c274ac3ed09d53a4e0308dac9d232f5c4364e8f8e5e1ccc4fb4e2b85aa38aa746c64b17453a2e056850f01c5239629088e4994302b42878ca09d131a04743c7610a892ab62858aac91cf1cbc4734e8586ba373e1918dce9d0712042574e81894237f273fcd9d0a9539f628b8e489cf7332c72e8bde9cf3121c2254e639cc6151234fc69f0c1139de3078e7582ce1a1a739c1670c1539c62ae8b5780fe13023fec49f0b9d055e39f8b56824317442e7812102ae127c3fe4e6f86ba39b61918d7c9cd7128463e81030ba9)))) (q (q (ReplayFast.packedGroup 6 0x25bc4b5827d1a710db64ab836d129e32747fa897b1086261a806c6990f813fd61668dab8346186446388371e39210e3c68983193a0db44a7895706c640644b982631086214c4268ce9167e1c443b884a10b1e258c643896a90870db44a78263193a23d44ab82cd06c640644b9892500b2114c1d483a3029a0c843b4868b0e16236c46b87570b5220c459f85f71e3a2edc0be817f033e0ccc4218aa699871b1c6164c9d993a25ec025804d0d7e1dac1cb8393130e1e344c186c312fe330c3ab895b04063522661c36d129e01343b5804b072e0e4c617804f1c9e1d5c0bf895b1982253c3c6898304c61cbc80c8973185e1a2c3b185f71aae2e4431988d90c9631144b14c9d8d8e32721b6c36d19391d260ce8f1c86db255c1b1901912e601a4033806306da330c4c387310e5e25ac4bd858f0ee223e463b8bc917662eac4b183e3033a198c21a874903d1330e363897b0e5e261a1b6c6ff20320e5c3b5879b0dfe40644b9876b0be230bc033806500c6013402780bb1b56259c7fa836d12960be428780e5204a2d0c5be864d12c625ec37e86c71ffa1a2c346897f0d061da414b816d03c10db67fa85f11b56259c4ab8363203225cc4928059009a012c480804f02aa0b3c1b685830b2616542c4896f1986214445383a50752083412d8aa71bea175c2508dad12c60cbc8064cc3896e255c167901912e620c4438902309420f1c20783e3198613f2811c8250fde1f5c80c8973037e258c7d8900d8cc6142c5a1895286db0b3c80c897302aa0d8c80688f911fa23fc41888ab0f5a3f0c2ea83a9093e12641b69022a01b0d8c61787710d7e1b1c4bd864d19e51c161b1889917b61eb445388f90e093fd64ab901912e625ac2c78ff519b2252a7fac5f11b56259c80c897312d6163c0df895706c6016448080b905f23fd4290896309420f1c81888831146235c436902d097e175420b900d00321a64819cdf50f7540c680c89730b1e30bc59f8bd70ee22fd427186bf12f60f8c3268630a05b40644b984a10b1e249402c88831146235c426886d01fe17547e28417081e053400c83e90f72408c3e686cf0e2136ae4ab901912e636ac4b184a1205a25ac818894b0a360be47fa50318b1e0d8c0aa82cf201e40be45185d4a05b02ec01c902b87b63f6a6d5c0bb12ae0d8c80c897300d2018c026804b006a013c28b8b7d0cc6393c21a8751058e0f8c17c894b1b5625ac0468cca9b57163c5728c6f1b55343e39f8d0ea05308e45535027809e00e425a8449162140960328063006a02440725023924a01644808fb584b63ed2810c3ed17da21b280fc39302da0c7a80ecc2f00721afc361897f0d06059c74d459d81361674273501b83220a7a5e6c01705b22f32484c3bd121130e63948c38a0331e3c4c3501784f60a7a550c6431541405613183aaa0270e445b5501186c62b92807cac315c940361cf8c44a0171c1c2ea414b82961742804c171057d401e10783a2a00b0d8c4c550038d161c0c3b483210745400616181d3057933462b58cd09d2b3a542524c6b8cba31aa7ffc321052130be2f78c2e9ffb12841e38ffb8e123fe677285f49fef2e444484ff580ca018c0258ff09e932f5c7a44ff38322182a7f8c0b701c518e638f86389fdf1cf439548b7807222dc2714fed8112135a403c807034d3fae1a68ab29a930d046a44c9593ce285c64a8a1091ab0a7414c811711a93fa613c8299067f0cf419f80409fcf09ec2f4829d0532182c306811708d6235611480408f571eac46a4fe58c9a2d0a7f1c72306320c7c08d821b00813f8617882f300413f7e19c80f102393f6e2598fda9fbb17a43074fdb8a0613527ecc46d023601027ebc2791df93f5626d8607053d3f4e0d88632966733345998fd1828202c27e7c00b001217ea7e6c1b90c653f2e04580f69e0712d47818bde9f9301fc7e18bc3978613027e3c2c705513f1624f855b1f1d3f0e0a9855d0ba13f0639487211f7f0aec15f8fbd827e02ca7ddc11701193ee64d689dd139627844e7887b13993ede2138bce9f6b09843e74fb3876e138a7d8c059120238e603e81551f02031c71c87bb00393ebe08d810f06353eb623583da9f571b0467f4fa987da307464f4fa78a3202327d2cb910be93e8e22f84489f4308841384f9f821a03d27cec10f01ed3e6e2f5873d0c753e662f587350c753e5e2c78cd89f2b17ac7c9c73b0c753e462ce83670ee13e3e2c785ce958b0f241e08ac49f1b3e247c782331f1911e6274847909cd3e3e42e8ac69f1b378455381c5041e1f0a119c1a1046618627c5c09b09ce04940604f8982fa2b1a7c3c09d01812d4603e8b509e3f17ac3758f1e9f0b04e40594f83827203da5a8c3c716a22ffa7c0c32d03020a427bfc3ed1efb16142714f7b8b6213da2ccc09b0b32139a12ec25d02fa07127bcc74d086d3dde5c88b1896b705fc5ad4f75815e0b0a7b9c15501813dc60a687ce9edf0d941b387ce9edb16142734f6b888e1b743404ed78c9a3b5a7b4c54509221a027b3c6ed0b661dfa7b2c24304e13d8e1c0877e9ec30e8c3d6888c9ebf08dc11783a29cab179c72a4f5d8bae1c1e38383aa9eb70d0414f4f598b5217e27abc2631eab12843884f5387060c5a7a8c32d0512082e10583a28f9701dc3e544978a0a125a7a7c4f1085d3d366e480189e9709441c94c15858e30526ffc32f1bfd) (q (ReplayFast.packedGroup 6 0x30bc3cd80250e5e18fc30587fb09661162012c039189e262c80c89731306128401283bd12f61b1c65684b31c2e25aa656c983189e262c4bd86c7004a40646518bfd007233443cd876912e612841de8e17195a25aa70bc3ed081e2aec4364cad985e00dc01a87310e56342c6564bfd97fa261a01cc025007210241ec4cad85020d4a651c791130d00964c38c2f06da25dc012860917fb2ddc5fe4c67802e0b640e647fb82d21caa22ccc2f009e09662008c0683831004318412389421b046568d84804b261c012896b06da25dc32889830cb2253c31f897b10e60fb480c89730942249402c89010b1e1b1c55d88a311ae21b473585d50e221c2420a840f04b2098c12f8459002e07043e1861f0ff62bbc09188fb0ee12dde1b686a712ed210e39c827d07020aea012c36d12ee00944c18651130d1ac613b873f015a0b7415f451386da1ac44bb402586da25dc80c8973185e12844c386590c7e253c4bd802511b61e444af826316e61c4434586bf0d82183c64e897e81330644307402589be144c4c38fdb06da25dc31f897b0cb2253c63b80250132210c0d182cd12be1e2c5d5898a90870b141b689771086255a04cc98706da25dc32c863f09be144c7ed80251062203404c895705be210e65181910f4709dc68d409986da25dc32c894f0132252c00b8c670e3902661b689770cb2253c31f897b0346019403182f30a1e1e8c071402590621fbc4b3897b129e1cc426f806500c601340258035009e393c421802503460264156894b0126143c04880dc804b253c027804d0096393c421901912e6255c70b807d172e005c0aa80c312be024c3c582e116ee00944ad48438592210a81fc299053e0bcc047503d83220a7281dc4b90e5540e63ba8544a06b01f4165828aa0270db44bb806700c6062c0b781e498230db44bb865900ce018c6084fcd81123dc6177829c9823065c6084f3383161832746c7350e5533ee1b18fc699df05bc3954b5f833a2d7a661cf33118d32fe31f872f0ea102660d1901912e6128400b880d106221c40e582ad1bfa105412c83b707d6026264ec1670d0531ae0b38298908b0d043b44333908a0cca593cb27085d317e693801898b3146426b4c2d81120a7a3dac4b70f692f965a284be8fbb1f243ee436d86da313c4c54b55809e101a4a9c1651a351eae0b686328133249402c89010132025455446d98f561b621b6c36d130d23d61ed84dc916f31e43b8484385ae385a1b6c36d0e3b1e444af436d86da210c4c38c9d130e0db438e896b19461ccc05d8c2f006a253c45b84b31996344404648b792ce261c4218c6b06da0a8c4c3871d1c2e0b644b588430e661afc80c8973185e3a344b18017078e22dc6fe841309420f8c4c186450c6122de80c897306da0a8c4c3871d1c2e05544b583970ed601340258877165e1fd445480c7018a22dc03e80932072404c4a9471d930e40644b9858f11ea252c5aa89630e3a253c5f58c2c8e3b2d544b1898710861afc1b6806900ce018c62c82e512f61b1c1f689830cbe310c38e81e902f21a2c0ce8be50bed2fae00b82d902aa098c25085d5114e22a4406887119d207346fe85f318892d5626f898710861afc1b68c5f16aa2faa64ecc5918d7330c4bd4c5f89be0db442189870d7e17c45aa897b0d8e31ac4c14b558e6630bc3258fcc91eb1dac1cb901912e60db442186bf130e33bc4bd8c59193a1ccc173878d13061b0c4bf8cbf129e163c026804b11ca258c5aa8c5f09ce024c5b58391068223d262fd01912e6210c35f898706da33bc4bd878d130612843b58c59193a1b0c4bf8cbf12ce253c13186cf0d9a163c4928059120222545ed8ce9114e31142ea8fc31f8a1a647b84b5592ce0f1c0328063009a012c0278e4f18be05fc06d809309ce2d544484cbf8e6640646178cbf1ce633ec4ad4e818a363a02677c9871986210a5f5c97b17d633ba818c20f042a0eaa813c45b08aa175a59ac59316693ec63dd801a99f7409c3954843930e210c1ae895b06da0d542f8827d185e1ccc67d872a9f1b40c44b54cfb84fa1dac617804d009600dc02787550ea625bc4bf8203063e35242a1868716221a8437e8c59037233d60cd8176916f40644b9896b1c2e055481a4843a03225cc421897b130e40ec4b5858f0ee223e447e88ff0b521f5c3f7880d104a2f6c63b88ab0f5a2f2430b861907c60fcc1f8819d12c640644b5897b12e601a403188b712ce2fac28b898319f610bc33183bd129e17e4131817f1c5233d245bc963203225cc2c7836d0be2249402c804d0096240402784bb1a5a024c7e188b716461484727894b1e1a0b542ce80970ab63e347d8503ba0620db281ccc2f1a1d40de13b8334a06b40644b9804d0096013c25b84b312de259c2c485510ba140c6617804d0096013c3ab875512b625bc816c27d204712dc39f872a90870db4421894f18b2261a47acc2f0e5640644b980350532059410182bf1a42024c25b8d2d12d5210e1b68843130e23fc3d688fb19d223d4026804b009e408c4ad902d06420d04727878d05a637744c1502d8ed21e343458c5d1305408e1b6804b009a1dac1cb8305072240644b981bf2046210c47c88ff0f5a2f6c151878d16d6260c04982631c5234b470b5023a03239ca64ed01904fa09dc739895a90871cf480c8973185e0134025804f0ee21d5c3aa858f12b6) (ReplayFast.packedGroup 6 0xa7a569c02515a5404638e87c28af700942bd500595320d8c5144f998e3e1c84236433f804a0cfa754c229044e0a8274ac5cf1d523a527c6c0250c9610c4216852100412b560128ad49f1313cc27e850d01613dce012834506860c340208adb088a15224bdc0250e7a0afc31b897b0c653d1e2c18c7c9e7312dc2a687b50a8a3cd60878328974b0e0c18b824b0efd21065d285f887330b240d1817f0bf222c445d8b1d1586204c41586190c3a0aa41568233038a0a24146847b025608341cc81050f9a210275cceb909d13c4e26b84db0a220f6a2b9c0250ae615dc0204c798ee231e430c48b78d8e22dc5d54ef98ad2152a774c3630ee13b7e53787551535379e1308de688db00941ea8e490c121834478846d044e010275bc72f1e8d39ae462885b0b1e2fd2727c5e90c1138de24384489653193c5944e0d8de61dfa6f6c75313c937863aa89d69b5b16545534d9b8286366a6d2c6410c65366e09d85469acf03c418e4d5987f213ca66acb2d19a934fe24e83c5081d34163e08f270f99076e01281db00412afe55f863099cb39cc4e64cd1829a3a4a65bc50b00b132b60d681e68a0f141c2794ca38da23fd264cc3c7190f0fb45a34c8388c2112a62bc5850b9d313e1638c3a988728340bf89b0985f0b1c16989ae982304fc1c54c0f82aa0b3c062447f878e339222ec47f08ba12ba5eccbf90e0a2dda5cfc1af05752dde03e82d51ee52d8e0af81610222007c0704b5587da0f1c2508b319d722fd2562c2c7013a01f40aa8ae5105a03024c5cf3515c9261e3e5894a9307101c6a6497f848607a24bdc13f161125de0bf8dee92e70ef4219496f803e07a2127c24f0095259e05784f680af00942dc805692c70b5c71b495f8d1a3ba24adc2cf20211bde1658ae48d2b1a543554639804a042c02046358c7218d237ac6f500aa1bda090cdbb0241255e1698f12929f00247c4494b80122b12157c2cd055d24960098ef8920300446f048f78596315a472c91b1bd91c7616988f68bff1cbc472436d8bda369205dc5ef196d01a63738f9880cb13fc75b406384fa3b7a02cc4870805013e2ff8fac809b2d8c025c02500ad00de4e381b3151900d65cf8025804a258c1b689771a0a257c027804d00961c747278065006a0b544c38b55129500d60328c4f13163e34627898b004a258c80c897300d2018c01b8bd70b1e00d46ac84e2806f0db44bb802512c6261c5988967009e0134025871d1c9e01945aa894b00b22084640403589be40644b9895f06da25dc4c3804f009a012c38e8e4f004a258c598896700ca2d544a5873301760e5c6178037006a2f5c3c0874f1316366c2c787531a5a3c344bf80930aa22ddc72c896f0c160d4c57e8165057d144e1318b990a25019e39c872a80b305e403380588a27213c44b4067809e0134025871d1c9e0db44bb802512c630bc30683d512ce01941de882916b2261c5aa8c0e80b301941b68977004a258c61781790c1a0f544b3860b16ee25fc2898983077a1a2c4c3804f009a012c38e8e4f12be37fc80c897302f2249402c890116aa310c4a5894f02aa01f447b82631e721fb442788d9018238a40958e0d16e61b146d64065930e255c4af871d004a258c1b68977185e01a40318b310f1a260c03281790c162ddc4bf806712961484812843505f20f8c4a7826312b625ec65688bd193d256e033894b0e3a0db44bb802512c62cc4290902505f230bc4ab806502f2182c5bb901912be1e34027804d00960e5c39787810ec60e4c73986fb1ace256a4b5c0c10e0b1fd4446406792ae1e344c1895f009e0134025871d1c9e0b1c80c897300ce1c144b54067817230bc1b6897712ae01940bc860b203225cc4af804f009a012c38e8e4f004a258c5988967072e019c0318c8305f61e043b181e5202605b44c58393062e0d8c715895a80cb40644b9895f06da25dc027804d00961c74727802512c62cc44b382c7185e01944288bd90aa225bc608894b00fa05546408c0b1052256c3f980c1013a25ac61cc7311a7d30464af806511f240644b9836d12ee1e344c1802512c62cc438e8521204a0be44a78c1112f6321c4b5878113160d8c2c787530ee225fc5bb901c80cb013c026804b0e3a393c1b68977004a258c598896712be0b1c0328063104a20c41468c8100e2252c29080dd01261e0480282aa97b3257c1b68977009e0134025871d1c9e00944b18b3112ce0b1c5ec8def12952f6638e836d12ee00944b18b3112ce40644b9806900c614848128437086a0be41de83e3129e30444bd8c8712d61e0425f8bd9131530463c6898312be098c027804d00961c7472782c7034607143c0880913162b0c78e4b55804a258c1b6897710e71ccc17388ac8e3b261c38e8c11129e21cc64c82cd12ad21ce439895f9946257a439ce6b06da25dc0128963185e00d44c38b3104f621cc3988c830e560bcc0c8860b0ec630e2439c98719a2326401289631cd601a4031896b16aa10d4290887299a332641b68977004a258c643872f12d6334445688729cd700944b1836d12ee341632b898699a325ac17988739296255c80c89730f1a260c382c873013a05542c787051a5932b63458b771a0a1c2a64cc27706da25dc012896316621ccc16f88ad17fb064468d4459858e0a22012cc99004900e625983d8804b0db44bb8039189e2ff465184092032))) (q (ReplayFast.packedGroup 6 0x443e21384d6a21b12847d443af8e6a33bc31d42b18e5605dc39c81bc840b1b9402a8053075e17a430282050882111c74d83d9084e10a415890070721442625b873f09e50ac63c282b0a0bf285415bc75b15250ac61aa87691dee1e1c1c5827f20be05dc15b82b122164424528510b81c2038c0888090a21328545158a7b1352441e71589e2a20b284c51489e114f238ac4d35101949e278460689a6a1db12dc66d42058dca015402990ed07221e4437283af00a601548768395072218142f49101220a1244340820507a6401e1a58768840b09fc1ec90070409441602990d70a91440e213841b09e508160bb803f0409440602986e500aa43b43ca8390a1e32fd452e50ed8dca014c45b90d781ea43460868768875f1b9402a805317c60f7c01e80f5116e0e441d78768916f16cc2a446e5a1da22dc372865d0ca20f72372c8b721a2194c1ec845f017643ac32985b30dca43c486b50d1916e2f8c05d90d121d543fe3a98a92a1a316cc37290d0916f43b445b50f785e2415a63cc1a318f143968728a58a1e729d42c78a5aa1bb2a6452f858f14f1433e2f68b0a916f433c86e828106aa22dc2f486570c0a18fc1ec90f308be160c2d680bb0ed20c2c0bb819d21ee43f46f486c70ee223e463b8c3f0c3e28ec1f68a5c9bd337a453150fd951e43ee3a98a88a1ef297c54c8a8b152243d43688cfca1eb2a2c1f68a3c9bd3290454c8a951f562a3a45bd0cf21ba0a041aa83bd07be2f8c1ee803f08ca02ec21384290836192c33186f521ea160c87187250f2221143b4819b06420c2c0bb819d1bd243dc45b90f98ea62a0245bc8b7144a27044af8a88a1ef2a2c54886d118f137a61ee8a9913922a1c6f489e512ae28b287ac0bb0dea124a879d0f10c0a17a486e828107b2435c22f80bb0a921bd418a862702ed43c630285e90502015425b8d0f0e5615142a3873b08820c541ec81770cb606f2877ca610b1e29ea876d0cd1e0543ae54987531535433e86e90cf21d31684873c76906761e6a872c58f14e5438e866854aa1c30a6414f82ef011d437e6a58a52a1bb16cc86750db8f5a22ea867d0cf21b343342a450d78c0a17a414083d908be11942a48493062a101486ac62b02ed434e41789fd13521bdc53050d18a8a12d41ef83dd08ca106c24950cf8882411a866c30d0ed1432e1a28040a193169409a85e2a18f09e472e50c58e7613e2861caab05511a9613c86830d461a946b3c33f1acd430609f8139063d42fe1268392a17b04e405b50bb81ca36045c150b982fe0b4c0e450b78e4a179427c8ed109ed3d6e13c8f5a9bd31a2c5438be307be1a042328a95086a1a346f450b5896a3c0c6c1854aa1671b7436f804a995b062465650838a22420a858c6e70efd42be393829ca15b1794321818b162924266748b2f0e12242420750ab8a0a3fb2852c505214a022426b84690af63bdc854c1930541429e0a981551e994296044849699a333441d450a38c7618d42f2866ea14317943218632a0e70ff483945b98b7216dc02550498bca4122841c5e50c8211b2662ccc50d1a3b9a2f0c5e100af16dc3be877900ae09fc0dd82c309e20db22f0d0830efe17844255083870e0e24841509f81e6012a84ec32f0755426e2a88bf8a13301c41458ba1018135662808d58a12f1364478808ca12b06bc15c45d98bb6176426a50938aa23c32821c6f1208542461fe8c4a8bc302bc2f04f7587123dd2847c37d06fe012a550c5e5154142361b88318a11712440a18251009538f60a78e3ca1131bac374804a8fff1ffc3e25087815e0e24425508584ee0b6c6915083837217b402586f11af1420613b82db09f541fe1938e92a0fb1f343dc801ca0f707a40f3821f04e141e6376877ea0ef09dc16d8b9ea0eb01041eb84d4a0e7193c31a5071890210022f0c6f10de6012a06dcb8301c2036c2f08522a0df05bc0b481e4878711441e144fb83661cf415f44f589ea13ea835d06b0a8d41b625a8bdf20d7151407884450081416e392905a97370e8c5cd8288a0d30b9c172802096931cc42818b489ad70d0c6b550678cc6145c1728750a0cb1d6c3ac8a08a0c706ac7e050618aa20f1c6ea8c56a0bf086c102505d98263a4a82dc16d0d1141661318e28a0af062414c4dcb8c66372c31b5055804210ba0ffc1ff0095414e3278400a0a31ca40c6834f053d413e0b6820500aa369c826c63b0c6619042005007837206ac336433986720d3c1a8900686731ca414f8339099a2d9c3b4504b863a04ec07b43398e52022c14f433786720cdc02050498c820132823c769208b0d141a180408d6b1c9435a50078e4a01046d4cb671b51085639087250de21dfc246863a84230854803420b8422082a7f5c9cd13c61e047264acd86862b326f6cded13bd00960128fea9fb300947ec4fe1804a3f827f1c0251fc5235601288d49fd300947f44fe7804a3f9a77bc0251ded2d9e0128b668d5300943544da3804a368a694c0251a511ace01286b28af300942bc46a5804a1a921a5c02506952b6e0128ada962700945894b07804a2c1a010c0250041008e0128022961300945844041804a010256bc02515ad2ace0128ab295bb009456e4f9d863a0c5c09d8f9ca0870fec31a50418d421a12812c0250ada15a4020501d8e522a7a80cc0890226045477e872909ad376e1718dda80e70b540395013844e) (q (ReplayFast.packedGroup 6 0x1cd485851ad8bd635d42da877900d21a0c123804aa35717ac39d916f0b624224341816d0c7546a62f58d7517962f8c3438e6303fd469e2a485e3026203d20d7c04b035e0aec16182e30165469637981b10c7546863bf91670a89464e0c98298a31b44544f1514da29a42d48c284d6a2cf122c6c14e7f9ce64332330d18d22ae467c8c991670cc200f422f8e7f22f520ee41d8308a32746348c9842722ae1e543b4871723420f4474e8ef7022e381c1a951a394020d8c4f351a197c6326a8cfc725096a2f8c6c8519d8bde07fc3414c118bde30428cdc0ef2333381c0205197827205b416151958a8a46142a55193825e19ac36d8c72a323151c7038638a31f444414f518d8f063a928c5c7290e420b0c15d82dd1b1d462615d81b500950da61b489eca30f42d474e9185827a44428c1c545229a2f8a8c0c757142945fe2d685b10e7e397c025517d8e7e13e28bdc12f07b611a42a251798b6a012a8bbc563179545362a2910f00a6360a1cac3950d8e1b0c544439595161b4454843138b42124a102c20508d20c4c1ca914d0bfa181474d84b50502338a8bac27d0e661caa8b9c249048608aa8b8c5650f3530a68a58a85152630a454b516f8e7613ca8b6c27d1fdd45ae0fd8686862708142b58312a2cf195433083daa2c31cec644514785023a32876c5af21d90dde13c914686270814268839517962f3c2fe86050836190432d865306ee0c4a8aad12103f6453e3418687088e1bf2189cbcb06261ca429c877795b60d0c5764313a1d644847db87770626111c3439149862a1532189d1210dfa1a0c1898bc70e8213d46bdc13f00951dde1b882730eed3596101831c86ef08145e58bcf0ca6196c302837707291dde56d8f7303f608aa1bbc38306ee09cc56d834303ee08aa1d6c5af22cd0e561028469229a17f4302914f22421ddc26891550c7e196432b8e9b170612d42b184d3204a35ec1c68395027e04d41c783ad01ba39cc50589e71362285c4e68a03141e281c4c981a30b1e35926bdc4b50ca244848a48d7a9f6f14cc34084910df913462688fb6a2ab1ddc89e43ad8b7e1c8c1d65153947e2a3454b8a6114f6128470b4777a29a17f4302820508d21ddc2b58e9a8eef08142b28776982307e43434777840a15ac8a7914d0bfa44841028bcf1f6e10a4320865b0ca61ddc8a985370d021bb48898c1106f70dec0255153a24245ac3c38c1186aa0bf41c58c11026a038c8aa915310a2458450289b7149e286c6e789d2a2c345548a98851220a28548b089c6a2d71ce464847778eee16fc29b877b0d0145a639c8d10a2cf2f3c7db841b21d9459653e8a5313ca28b478689aaa2c70a7c14c82dd011d3c5e52889c71352278c03e82d71e2d046e08c811b053d456e16d9132a29f453c8a686050bfa456c10251619456373c4f1515f940a45763ab8a52a2b711a474d905ea2b30b7489951578ad62f2a8a4c05300a209fc2f78e0722921caa6bdc1f9009617bc6bd5155961e28aa8a9c831138e2a3457089fca2a30ca42a6514da29a453e2b58204a29b2f2c102514b91722d6425f8a50a293188c37e430b9cb20d0c1a2830b0082117c3435147867e0a7a8a2c65d0c961bf28a1c6810d0a1c9418a854aa21f12d42a28547025e4444887514189fa13cc2878eda992b283c64a89b0a27f117c1ec513d9d6a285289dc757140d44e67398a16a26f1d4c513513580aa0e2a899c2770539310e62189cca263106c200512f941a44b63ab8a8687cb22e443a8a3f14c20f94546512b85de0a6a878cbd70ea628ec8788a88a2532d444d2512583462b2a88ac9fd058e28aa86cc10d06513a9675290d18eae43363a98a109d4b3a9450b43e1884a11941f0437988360f72102c20506f2449c02590d921a20de486690b4a1a308141bc91270096092412891250bd218143418d83216a434488a5127828604ec5ef5125a1b20de40289125084e42d48888e9ca24b01441bc83db007a03d485a50d98bde44821bcc20506f243642f4860521c6449402580f3028615246c1844504060f6434186410ca61bf2892c281049a447e0fe8176a1c70e0c1c2804aa1b30de4140820507be2f8c1ee803d007e109c21490d90286012c01a81fd223e198c42290e319e9447e0a1804b06fa0e0c1b981fd006a160c14088450122438c0bb819b03b2198488f80b701c22a6c5158a6113fa33644d4511f8b3e1e6a871c72521c544763a98a90a23329344f68a1b149e292c4db86c31fe90de61bc87250bfa0f7c5f1803d219339fc2a24379840a4464212841b0852109c1de911d0c0a190432d83d30cae194c88f8d832242012c86481432242012c09d813f09ea151c8928379200e0e321bcc3790f3544963949121009604d409f835522260dec0de817703f201043b48ef70642045c7dc80dd2247434c5a28a51181a26a2890c25104921a0a88fd115223e050c0258035049205dc39490d10a95447e2a480ef009600d412481770e52151288ec2052232106c1ef8be3222e00f488a804b01ea09442a4911d0a961c8425b836d0b861e3c3b487930f2e199c0c48d1ea23b03d43be8548a2371eb482c511987ba0f642f48605007a117c88ad115222f050c09d8548a22b012c01a80f50492152c3948176a2270e241c3804aa223042c07a4baf84fe3fba372ca63151e2ebc5204205840a1b9402990d71e05) (ReplayFast.packedGroup 6 0x439c8ab831f02ee14fc0ce877f0d7e30728f4c131202b0f4c8234d4f9522289c80a89c2875b04c41028279075a47a423484d3204a0cfc6a78376a3d709e42f68189035a447a1d6c13104f208148f48469075a2f2a8f4c8450261473602581a9223d47260b3903ea38303cc2da91cca35f012c0da911ea2ff296c4dc8a1d14ba328c4f7517981e616942a45157862207f48e688b722f1453625b86050bfa44c478b511fa23e012a78bc72123923bb2310c68123821bf21d6c33f0c0a0c5c654837703ee18e2098c205077a04c43108c7b22ae1da43a5874d0f1a1e3c3c88321075a347c1ef83db096a3a748a686630c96045c8d780411e2e3ee473990af925e256450689b1141e0e644f34f17a2fe365470343ad826231ec8ab874b0ed23bdc22f919118f6455c098876906a23bdc22f83ad0e9a18841ee8f1719c646540b590ae9e2f1c9478b8ea4a3bb39cc8ee91bb141a26c44e68a010d8633128e1d1b10165364e02a8d92a32312d48ca84d6a2471b1c7fa4f17a3821a04343914500a6470a63dc621026217f4328863f0cb23c5c25a856b0ed20f5c67187910e960c8477b84d70cc2045c7b48041232209fc70385471f7232ac35f85830eae26c45078a0113ce068c774836318f63f1a78bc1310cae18fc32885fd0c422f3c8918ea49957285c5478a99139228b443d89fe98b726b463f89ca8cc312d48ca90b51b06014c8884653a3823da465546218f0204c2268c27705be316c89943ad8e524322098d13d0cc204c42b58bcf0ca6196c32084290aca15c456d84d10a9e18141de8787075a24844c28a15151a2a5c4e38a7b14a228ac530826323d227f48f589e31d160c8c78b84bf110622345eb882b0f5a0a2c1d58dcf1c0a01c403b814706b2249431080dca3d70d3c8b151e99a322f944174d19834634628f3c1f90455458e13b9162826304c489e51e58eae282a064c2bb01920b0a8f1ca0306ba28628f0c3290a8d477e13f82c2a3bb1d5c50851db90ea23828ecce731415389e7138a16a3af283c1ae8a24a36305048d851d586c628028e9d0ef1535474609c84fca36f1d5c50251b1827215228cbc08709ad3da62238f6884d709ac115453d83fe14f2709ce13145146468d89110a2a709dc16d8298a24744fc1ec86810d0e470401e91c300a61bf2827ca15138e2a348cb8a968a7b1a0c12781768263198410287690f0614f4098904f1f3e440e2a3854b0b66360a10dcf9f0a9504c629e8ab1236e14f455886610ed20c843c287830f0e17f410283bd0a8e42c42a2810d08be0ca40208ef7043603d456a81310d7e1dcc395827f2206100c3da9152a2070ef4213842907aa196c8818d5f1f72037450a91232322473e4e38a8d232f28ac43d89fc8a7b465c29e905ea39b1dfc8b385488a7b1c8433086050bfa08147b391c90d0214f43bf51c9a34e012a8cbc6610f0a12dc25a87290e421da419087830f0e17f410283bd0b6a413c3bf90b1239244fc343854903da039c8cb8a15147e29ec5468a61152e28ac4fe84a107da0d5c20791cb861220e443651c98d7e014425a87290ed20c8430285fd040a0ef432d83d31dee19fc34381770a8606740de89c7151a294454b8a2b13c6098c1698ef5135202a40a28147075623064608850841f1c441078708a35726644db8dd9143546a65129015138119fe33f81f90a9203bc0204c1d947e29ec5468a61152e12841f68c1d0c3d413e2da805100a618142fe8d830a8a1c8439484b5096e1dfc37c86410c4e0f640bb803f209d469e3948da69fd736ec4b848f38dde012a3ffc7750e551986330915711e61c9425a876907be0f741f08be3007a109c7f5805300a2469c82f86810ffe1e6c37e83490c9e39cc50a47ff9fd601444798725096a2f8c82f868702ce05b40f6915707be0f74214876906420de425b87290e42198410285b5235a1e1c2a486671a3e3e84073919703c20b141778a1514c228ac4d489fd06ae0c2457288311079060e3ff8182a32328a41ab89fa9fd723cc25a83df007a2f8c392915720be1a048e186869ddb0db402548f3a2ae198447980531cc6360c222812f0ed20d2c21384251fd61e6c2d28eed0a8d3fae8ab88f31cc62f8c09784271d3a01c40298d83088a1da4190842906963bdc764811f0cc208142da91ad21da151c8c88667026204e472e86bf1fd6038c16282e31242261450a8a8d14c227f4515828b104e20845778ac30c32185c6279177834a39fe050892491e723cc8bb913c9b3b27fc63089aa91e739fc8ab86611b3a199421388f307a23a74887900722221e6c78191838ef24672479d15711e5367673f91570cc208146ba91a91b3a19bc8878427083646ac8d685c29cff455c8c18e7f0b463a9273fd1572306198473f8665084e461c479c3df17c600f447951c791ee26a273fd1571cfe1da47cf90b4a1af1d4c4fc4e7fa1ae455c33083dd0c9e1da43cd8a9b069239fa86bd157230616cc6c190d70a954716379836ca34f16948d351c381ea07fc2488548a3831a041258686a37f1d5c5065177a2ee168c8bd85450a8e109c2128be30bc604c488751bda3721b1c8ddc757142546e63ab8a0e83eb1bbc0fa51b78b6a012c8dac6ef233946ce0c38176a363014437e919aa35f151422384d7221e464477cc0510df9367632791a9025e0f6c8bd8ef9007a36728d6d1ad2163))))) (q (q (q (ReplayFast.packedGroup 6 0x2a62298c5a9114d109687c8a86883725144c28a8d138e14c45424131839e11a47fc813107bd09ae39884fc826304c463d42059b3e389a098c205039e2b6c0f98d250a7604c20f9c7290a723bba098c26b0c0a0a04212841b039e2b6c1a185fd0262081456f8317092607cc86a4f9f948e128451746059ff23e7a135c6050bfa3fe40e784691d3609aa756c33f04f240fa283c7310a0d09ae75686050bfa3fe409881cf08d2081456d85710aca1e6c13583d90836109480286f521aa3eac24950d5809640e60798d249d5b3fe40e784691d5940de4db81a313d90c3e1bb827904320c3a802cfab22d53fe62b581ce9f5714ec6924f9f979e073a795ca8f13922a5451689ff142e44945788d189e2f0cdc18d4f01936e29345248a1b198a274a77acceb115135ce50189b5147227ac68c8a1895f70534553494186862bea298c39913f904c60e78205026211a429a8fe30a6235cc1ef8281128135ce29a90251a4b0a047774ce385ce470a657c733206d30765278a5f13f623dc4d34acd9476270c4ef9129149909ae19b826b008119267cf918e8a7b274c0bf89b6875b1cd48d2430f867e0c5a135c1f304d5075e4fe83631455073e0e781310ed2075c1a1864683af1da429e81d7039e04c41d68205077a160c6da854b1cc603c418783110f220d0c3c087430e961d343c6878f19c6250478090cf02e21bd415d86490b5a012c129825504ea198c55c8c1d0ea62a3c5668a40983b2a544fc8dd71522289c1ca8711195e3ba2566ca871532128434686c11ff21c42324c34300820c8418283bd016e2b341ee80910852198c07090fd07c244643a9864913bd2b361de8e9d07a23eec7f88015159a30743a98a4114c63eac54c4c1d95162a3c53a8a39094243c44368416959b2a2454a8a3b14ba29dc1ca8ac19cd62f224a0c5fd0e5519264fc8a5d11ee269229ec1cf0262250432485450a8e41ac57e80f3044a111c2f7853c8c9304c41028648928304c41028cc6884f1bf48a2863f025d075e0eb8131040a109c324c64901751d062a5865586221a1a324c5410c4f0a04692442783ae04c40e7906b03f6151c0798545088e08145608afd044a17bc6948da7009506a60d4825283af075c87541d983560aec0ec817683af1e0c09881cf220603c407982810c4e075c1d682050cce19942138429083643b432485830b66168c02581fd062e0c841a18f2b0082057c1e880910caa1ce40d74655a17a278c06e8a5113fa471c530464985022b34323462783ae17f430286270caa43ac09881cf05021cac3ba82810a8a191c6c181f700aa0ac2313c131039e17f4140872b0c0a075c31390e70ed20d0c32385a10b3e16948d787408c8f15142a3845f01e20102314c9f906c6289a313c131039e17f4140872b040a40e488180f10502117c4a041d7826208140eb8d751e3e0de614082030627012c157c0f3063d075e0e78131075a0c4c0eb86470c920f741ed90b5007e066c14085ed055d075e18981cf026208141bc90b501e6189c60e864f22f6075c8734623891a124431d41d7835a17b414085a1009618a40fe81d704a6188c3954c1d850242d4078866f07a2250656680408c4f1cd48d085af0b6644c402586f31dd90de618981cf02620eb41ef83dd17c60de401f864f1cc615140cd862721d20a04314c5ed223e06dc02546278e6a16cc3138727228d189e2f6911f0c4e3bb2189c131062642d41eb80f1008210161a187688627190409881cf0bfa181489f854b05020abe39586290ed20c440bb41cf826212d41578be301760abc25a83df075a073c1ee86630852109c01e8be3042a12dc394872102620c1410283bd06261e443a6878f128246c420249418122057c07280b3080b0af487e83e121f21d4c4ef897d1282270c1cc89f887c326244a38a87139227941cc89fe86271e040e742af896a073c0988657227e02ec39281cf096a181474d803d096e085432b913f0cb219443948721075a08141de87910f021d2c3a6878f055e28ec5448a5d152a29dc6eb83951c2d0abe0488b83062646c488582ae8627057c85d80b3055f0af43a98a8f1392290453189ff145a0abc4d542158c7e192c1ee41cf880a073c3c1919f21d5073e09884b5080a2f8c05d8215080a199c09884b506f22f8c1f08205183a439c37a917906264734025816703ae073c1294c1d877a0eb43908729080a085409886670ed20cec19084b507be00f404883dd084e2f8c39282050f0a455c8e0815f1ae605dc0ec8843183935ce33381d3035630766b989e3222a294477a89a8842b12d420283df007e0de45f183e107ba04c41d686470c9e066c3b4821521ce45e43928f170b42307210ac3ad096a0f7c01f83dd0c9e066c1bc8be3026208148d682148c5740144fd44058c5610124b5c09d12d5307660e87290e4a1524249831121a9307639487250c4e12440bb83110a91085639487210e4a470460e8d57042a447a315c1310ed212d432083d908ca44fc31e86050e521c9410280bb183a439c8bc914d0b42152418881770c56189c1894c1d8e521c843929157063e05dc29f86270efd101625a91e907b2119425b8405227e18140988c1d0f261e148bc866d01761bd418991cd8e521c948e64c1d896a04c48f4913f0c0a02ec60e878321d5307625a913f026202ec25b87690e521c843928205077a) (ReplayFast.packedGroup 6 0x42342c189fd0ac629843cf8c61090622422b1c4b716d2152c1b98f22885317dc4a585f4869b2a341378a970d8e0ba44f1815b21d619941a6868b0d5e3f7c80385111d8e158c72e842916ba2c9c2c187570ee228541aa8626a00f298455980fd0d1617144d48985128a24842968a51200e1e5c515500780fa1e7c1e486c7200e224445f88d90b3a2eac385822f04c21f0462887cca00f0b5403e8b4517322fe47c0855e9fbf12dc2cf906b23010d362b2826f21d619940e7920306991efe3df88669e9f397426b46218ea6269219bc1cf21d609bc33283371e9e00f42229203239a129c310872521ce43227a7d0eb04de19940e78337200e0d34901879a869b484c3b44337a1d609bc333856f15b6487c8b842f588ba12bc242868082b743fc546826f152e1b1c17489e3130a251449090eb0cca48443cb8a7b0a5a0d348778a611e9e1a2c3568ab301fa15c40ad82f50a32294467e875707e20fcc50a80f11fbe0cdc03889fd0f3e120c44888bf09ce2bd45d5448387921d5c5c885f70302252c3d480a100de1fe469680eb17b604a447c877085eb4844546834d1e9e2acc0ad85710d5e00943458a6121d609bc33386650f2e43bc54b86c705ea007c07280e300e2021c085875714a233f450a879f07c6447c1de842f090605042e14f4fa1d609bc33387970eae2854873833b0cf62b6a1a6d0eb04de199c33292110f2e0bd400f84b70a1a3d3c875826f0cca143425b866724220bd400f9221069a09bc8758667241248427a7c6ad156615c40ad80e501c6021c0858b691e9d0d3619d834b069a11142a5919506520382910c56f15b6487e1a5867aa41348243b44f4f895e152c2a38be31e9d487656d86af1c0d484690890fea437146426a521994ee293452e858f1f1e3e447e18771242f0d94749521583560782908d0eb04de1994908879b0ec615940e79203242741148c0521184de1e6c2b2921115661abc9099180964f23e447d85a918ee33a4593521381e2447c2d085a50096080456c52118aca1da262cc4b518b1483e112822103c148362c78ee8a41741148dd4b278e1212543638131164d4816559876884d31abc10b826915aa1a1c24586fc85d343ac1378667240a0ba40c4920aa40f12dc8315205a1fe09bc87586650f3648149039180967b064c59e520b86922cf2459c1931165482656d87610cf709b40c341d3807a47bc1a88299053e074c08585490bde19ec0bb5207807a00ec10184aca40b159455981cf0ed2159477b8763240712ac8e65201810a2aca811d02305b605ac68d51ff83120a7a8fec8a123f53aa675490248abf00cc44f855ea3cf080c0bb51498bde05da089c11102260a6a137c26f1535450e28c8fec86e30dc4663471982d6059c38c50418bf22d0422c4f6b81e2152c244837306311c6e12483188e2f03d42a4426f84de43fa1bfc4b509a909be13791810d42073c7b5871b0d423dac823426f86fe4604350826f0e2e41aa7b5cadb0a6614d41a181fb22d61c9c18e426f84de1a841a181869a5f09fc697471b888a1c6a798c06100b625a41f684149d2b0bbc4d447178e4a080c38b86829acf0cf40c9827905311c6e38d846e830f061c8f34719895a19ae2228686895b09e46b3804088371c94660437f8e3243fc0e790eb0cd612b41bf856b0ed23cec08b875700820d0c50a437f8f2a4604875866b2292073c25684090dfe0c148fe89e306fe1e4c53d841b04fa432c0a1837d0096111c36e9041228607ec56d437fa1d619ac0e784ad23fa278c182914908121bfc3c98a7b083609f48658f3106fa0dfc3928f6a8837271c7458a8502fe28ac5288a8d130a24844fe81d70836068c7fa8fc707921b544178835173222ac146871d097a3a528fed1ef15b61c5c70351498f2a160c3c991d3096e4604835834303f6331c1408e071e620c740798f4a9e630dfc1be804b088e1b748a486849a5317bc1408d28894b00cc3e188810949314636a8f30894b2a9c2528c5086e70dcc1ba804aa3f7409483651f9803607328fbc05d00be0ea28face73141912b63508445095a15bc23751f3895a11ba8f8c27d219747a46b590caa3df3bdc3b446a38d4644628f4c319062e03c48f44edd8eae3b728f6c1a10dae18628f4c1fb0081476e00980110c3941ae56d906aa39b11142374563896a14442b14131877a323c0984e038f860ccc7018aa6a38f37d48e0c1530bad11de23b83b8a36301fc1978290a35f3cec28c8e5ca35b26fc63f89f4a34b024c06250eb953643ac8c051a1924a185a8cfcadb0ed1463e5488a771bae1c22875d0eb0d4e43fa8bcc5e70131455e0c5860ea29f025c492514d8a322a728a3c08505412a7625a8a9ca28b05b40da914ea26313f420f84f69ca31ef472850e9896a022c8744ced8e7e12dc2f38cec824b04b409280c4a253180c0984b1f963e0a2a19bc3372119447e83585490e5219ec18e508d84fa42320ebc1d71535440e8128bdea1d7073c87585e70c1e440c8028adb1cb20d140209119888a02ea802c5e7044a45548028e58a207179c38b8c9ca1e31d4c52e425385020c7c129909ea1db21140cc8adaa1d3409426d4f6b9ed6012a86ac729063d3fe602c84fc8ac7158c26a4fab89aa136c044852898f708948124605a3b637f20e7c1cf0ad611a41ef81cf0ad604c4234864107b117f65208a7d1eaa)) (q (ReplayFast.packedGroup 6 0x1c44733820f214e096c72b85d680db01b48948a15211a2a5c546815b0bce1a9c3c38d770c1e28ac0c889e30646455c33689c702ce21ec341868713fa1bbc222873919da012c203838904fe1cac3c284b505ea41540b280a9058501b6036878702b503a66fa8e4280db417c51580e9150a42343328667142a2a5c546815b0dda1bbc03687250e421ca425a84b714a229848d7811f03121dec0e981d9156643844fe81cf23de0c847d08357088a47343438549085607b40b680e703c20c2416282ef107a26a44188ae4823f298437786ed0096047c51586bf142a26144a2892113c60c8c0d789fd222a0d5c46083bb124a185c45f88c717222e6441b84591c023f1c0bc8429033a1a2c0bb87691a3e19fa036c0e902b62b7c03680e902b61bbc376804b14562a34542908d0cce199450a8a9713c63354530867d1456278c19186ef0dda012c08f86bf130a251449085470a8a366c0778139088a19d42418041039e27f488a820722a20d5c4608a51077624945a3861707820f2445f87a5173238043e2467d94c2285451589e306462a144c289451242153c2b58a510cfa27f488a83571a7901b6074815b15be03a40ad86ef0dda012c5158a8d211a19943338a9713c633545308a151456278c1918a850d16073c34b86990dde1bb4025811f0d7e26144a2892100da151c2a28d9b027210e424189fd222a0d5c8a88a51077623044928617117e2e6422c8e010be61f143ed87a49183096c0d288c10745381e58e884c89071ce413f900080db298450a8a2b13c60c8c54286970d3219c44c28945124214b42a7856b14a219f44fe911506ae0eec241806d0be6096c7b084be99ab42343328a1502b61cdc877913101561e142b580af135229ec52889fd107f0d5c71540e981d2417a41cc75b14290ca603f82e883e328ac1aa83570efe1ce44fe40e9a11a19943338a8d02b648243c381f10e4a1ca445092210e421dfc1aa8785096e298445087250f0e28ac5288a7b150a285454b8985128a24844f183231c5626a400f8329107227f488a83bb01d2335455980fd085222c445d8b91163a2b0c5eb882b0f5a23645968c15107d33561dd87691c0e467468f8041023e03f421488b111762e4458e8ac317ae20ac3d688d9165a20fe7938d3d1ea2395a074c52d0d161a6434b87690d061a04703919d1a3e07b421c8041023e03f43e287c10fee1e941e080e88777028403b8f3681d31e9407483ba86531c9402a844722e244d4138868920b60b8c0b381e083e3056c90e8545088a151c558908d0cce20fc559876303e2042c13d91fe83e3056c90e8ab10a8e2acc077804b045a1a2c5158a15211a1e1441c89fd06ae151421c80e72412294453d8671151a2a143328a97130a2514490852d13c64454191832914c20c8c1ab8d3d19aa1e7c8208077030207c266ac3c1097a0a2c4138cd5104134f67128077248120fe8cd919c86531cdc69e9131233a024c194868b055603f44178b91173217d42fb82e9051507c61ab81f1248215742ad87c1085222c458e8ac317ae2cb460a87cc902b452c21441f186ae1a5c036855d0f8a1f0440a9225208207c43d283bb86120fc41dd883ea44b0f043d2406d86ae3894241807f12961f04036881503e120e69128eb1009501b61918357229612fc2fa88830d2e2b0c41c87c1189e01b418452419c4a01fc214914b1296120e22c862d104e120c4104cd595de2b0c5eb8cd4a47b1aec91e523f95b61d840cc860ea47b063c307523b942626c462e8a00a473122c2254b759e762c9c5b38b750ed148de5459235945227ec68c89c4a4672a2451389f91a32270a918cb670ed2183c1128352a45f29dc0aa89a4a45b065c8ad522b8ad62d72914c34f2421489e53c8a4f145227845bb89a6a26b014c89a4eb18e720e1c3bf4d3d8e6e3ac469e52258e720e243bf52239cb2151c112810d0081455e35385e722ad443e222871683b312dc39082db221e418a0d7c6ed03b22acc33a854901de1dec0d741d98dde1bb43b4877b1a3e012c33f81d8a35f2b6c29b86af182145468d7837e95bf1dcc2df467d8ee61dec2b8867d04fe2b7a33ec7270cfa45448005221a43e2acc0c481d2a43f47bc222868091431c9456d85371141484e56d87652423064c8a95209896a15ac2a390eb2407151407784451566466a059c2dd016547f602980510df135de3768d76a0ab149c82a5171888e228288fc3f115e9443e02580a904ee400287fc135027e038a877c4b70a8e04e489850eba21e2d726acc7371ab143a62f38cc09ee33dc454650c995e230ca846c78302b541b681b82a913d9401e5ef8f3b027644425aecb5d17bd23b62f388ec9ff3111c8fe4fdf8b222aaa7b8cd1913f93dae39b8d3c9e6325e479889609e473c8c51b4f638e723d8a791ca7f17ea2962763ca4b14862f24517485781ea215a758c5af027e04ec2a6873722623fe262cc3831a512d768888f3a964f00ec874456384f606247b8448395de2b0c5eb83c119a9056e0ad8a9a869b021c62c422f95de33a43658619045e1c2a19bc6cb0e023ac455342e980ee252a0adc15b21d62a120adc15b21fd09be039855d1295056e546826f152e056c4d482e913c60d3453d833715661abc2b8879b004a120c5289181096a15c483682811ed5120e363918100fa03f43458985128a248429680f1223e) (q (ReplayFast.packedGroup 6 0x35a64ec898f1ad2272a93fd27d0ed204341a9527d88c61af293dc75724cd49e64d18991223f447c30c527794a649cc50b526d94a649b454c52759442289c9348a1899db28a41ae8ceca4e7298c4918947131226ac4f28a2d14fa11cc54c506d9436274c617906c97d31cc45f452718f023a92937c9ab13ca38ac516488b91162792936ca8714c62a3c53e9131148149ae54189e1134e28f44b189c4978b2f1454352698d1a3ff2933ca0b140e280450b89931f2e279a63aca81147631d44e151e5a3ca29f2932c4630c11498e0cb9152a4c3179c6884fe783223f9a69ec6c71a79262e03e82cb131538d603e87d7104a303471a8290a4bb182492e860a88e70c8c0aa807d05aa38ac5f98e2506b60d64410882917322f5c455884f08e60eac55382611be9497e3658aa6a4bb44fc73a525b9d26175a71ac1791c6949663bf9257827649562a38c830a99494e17c88aca4a31ccc3a84c3d859e30f2216cbe3085a121c203524f8be60a3a368c6d120b1493600e83251b91492e3ab8a7ca49309dc4a98fc0a477042c047520f85f21d428bcc92509c544ee03e8d0c9947163c7864bdf94fa26f45108a77194627ca036c06d0cba12d42b5874b09ae2f7c26a810b039e2acc330465d80da1e0432e513187da12844434b61938a284c5458a8313c228a45b09234a20b29644ea8a1d1372331452e4fdd93b61a344ef4ceda20a293a3d1c2df0f451976036878f00da197432b8ced17fb1e4432886590cae2ff48778f6f22721b1c7398a071362280c5058a0107da12841318cd59576235c3884bfda2523a943539178977344a416f827703222ff481e8fdd122f02145b3465d80da1e3c0368bb90e62335432e48b3949e18ac882465d80da245c459920f0cba1e4489c912f9ce626c44f38a011ede385e89190ee978b279452089c912c626aa5dcc91700da2ee4331865f24920a96877912f0f220a925dcc917116601b4907865d24963dbc3c88bc4922f01b43c7806d2262198c3998bb9122d2fbe5118a0d13b62a1c5248a7313420d747154917a25e01b4898866305ca4934924806d0e6614b40e98a631482294c53e83ed078e128423f8eb910da024c58e86e504fe2fba0e9c6c71d8e074c91d83c70942385c89d41d3922e25c451a81d314ad48ee3ab8a029d8f28bc5218a471cd63b1a898d24d0dfe0a8c459806d0cd21024898878f22bd44c639984b72262142c0ad84f3090e09fc69c85ef23c1457e8978ee51edf39cc5074ee58dfe457c3c88ce51ce644e44858959140e24bc4d88c4314162804363858f04c633f41f9924f1ede0c843b4868b24763b946344f6f84c60b4c928855d0ab63dba928c26305a6163c3168fc907923dbe6648b9b0d323dba927c2d30b1e153c56d862d1e1a3f2410383c90f8a1ef43f3801b039a202c4048b45167e2f5c7218f91014a34b2926c06d2496197c877524b80da483c32e90eea41f01b4460c78d0cd122ce036920f1182198c4599209249123064609248a41f483c924ca0f24871d5c5475209a4121e443c7912f054b490c5318a4114a628b453e89ff1c4e0f1c1f684a108fe221c75c886f10da21dc2a78b91163a1eb42fa86e50c2e0a9480152438d8e1d5c5038a031582282a459c06d05e2198c3989145061215bc2b88adb0a1e3bdc459520fa41e3a92920ca4114a63ff453e520fa41e2304921912f00da484c3c782f10cc649043ab8a07140a280c505858f16a949063c7827714c629045298a7d078e0fb42508eb90cfa024c77b835116d611149205247a39a47ba922c6c7143228745608a20a48701b43998cd4a483445c38b51e1889600f42b791e091832304752522594ba34b453b5221952a1a3462e8ee50bed483e03692098f1a43ba460c06d0f1a23043c8874d0f1e43bc19a8bc5978a285c4d889e7224628025e2cbc5225b29f44de89f3224628825e2c66918f2365c5e2905d8eae098c491894713fe32ac68c82cd064a0c9c419883119d208bc4288d9fa0ba2dca6cbc75713912f16896868b0d321a5c6cf81a31a3221ec1668357105e20cc41a883106420c9c5c88aef115621443b48bc51756476c6cb8c7f23ee153c3e1847b066d367e3ab89fe98f328b450e89e91366384c6cf858f18f10cd63c8878d04ee19fc39283350d5a2acc3b188d5053605940428fc0a3ff236c3884c93896a324a430c8611f8d455e1c4804a96c32d8446f514b870e397a8a2c731096e151c2a28059228134ee3998d3aa1df46ec54c508d95061b1c5434ef980a63be2445ca53111626aa82dc5e91a15415613d8d890e5605c49075001872a1b0454a4f77896a16fa7b0c06d0e5a2ee279bc4b70b7d3cd60c88fdc96a72d4c30b4e57896e342a700c27b17f934f663b8bc91485120e16f848299db1cc45dc4cd58cc62ee63a5830895cb1d5c54c4adf878e2902460c4b700da1cc42df41d3878e2f2464388bf0d321a5c0e9433584ee1ccc8a28b23066a04fc8908390907b05e403891328da32e1468c467f8e6616fa33ec3c705360a64038817917710c2625b830909ed120e6f187a283a72d140e984be88573ddc437436986d228120e9c1d309850c26279805902b5076651d86d11481074e083855e835f0b244f1406d80da417a0adc5451e6a153208fc4a1151a1b044c28945124229845e483ed118a31dc67e88751156236c2c8858d082a) (ReplayFast.packedGroup 6 0x46868c380b90eae29f454c8a4125062d545438bfd19c904de290801f0cc636bc2e18141026e354a8c3c2830eae49ca8bcc6c124d1452e8a5804aa2bb1e048ae4c198d1a30628a8c467095d450674985d4850b0a140ed8d3b942a1e1475a46ab979610da142c1db142a0a1421fc7871d690ba66db82a50f8637d45ab42a58d321aaa142c1db151a298450a8283087e28fc1f6852d145629ec5288945130a248432e8d3b152e0a9433890f7078e11fc898886f17222d1458c84c300ee041c14282e8a1ef339454250d98ed647722f0c73b0bc10c2e353830a89a31ccc26850c3896e49225bad23f16e942de2b590b6a14f0174853506785de419a800c6ff2001313639e8c4c9f9f0aac05180a1218534167e78d049c730b5471c4e03a3ee380a252cdbb0949205602e881490bf2fd442f4e0b85aa382a430c2c710c142ee2b59150884f122c21350b7a30e0dfa853c005214d0ebe2f683aea14b22b485d4fc98aba3f22187c03f061d19862698660a0d31cc48a050678966429262bc55118ad3ce62d78f38869b15b41a64c598dde3162800c6132001418e13d90f6a07b1c7c85b4c4d8bda31326d2c5e51b493dd639b8f749bb71cfc6ed4e0d8e6a3832594c73b1651368e2f78da2840b0c1410244778bd248f21bfc56b06fd113e22784769fff1c948d34aa18e7a2a827ecc27b20793dbe39990668773113c1dc422984523f62790ceaf079938ce2e583a890f3017402f83aa88e71a9c719443f9a76076c0368921128a26145288a7b14c2278c5158eb5152e0c8c23989a9054a21e421f8e9b80fe1574712487993c60b147459115138e007c414c7391a5e06ac1c3907a902b05342e591788fb3164430ec14d0ba110fe338832314a229845468985124214b421485e70d4e182c3048179077a0a2441388291732203c5778b59109e130c70280770316059c4e3868304661afc8d04429952e0c8c5288a61151a26144a28921150a0ba403b828b104e20844148b9915ce2bbc5eb8b59109e2cb42618e05085217dc34c843f1c3d10a60c085f3045e387a174c32305d2209c410882917322b9c5778bd716b2213c2148b2d1b6e381434c87c10f9a10fe3658f5f0c310ba6191828b05120604174843f0d2e156c40a443f86461f043e188790f3a0fc43ec88511c0a10fc462861d0c2e3d7c3eac6c9154d10fe42d87d509c6163421f47d987e22f6c63b87d9165a10fa707ca97130a2514542868d085134ee0ed8d3b14291b5e1b286d70ee134ee0ed87831d691b4e3698ced834a18625f7c75314590a9615b81dba4e21e3c1528731096e16fc036878d24e21e3c15284b70e621e043c881db061233942878bef1a7633b47078a0f140a282c5008993139a280c36384a102aa01f41e38ffd173a1a2c2a785450a8e1da486c826a9b5b37d46d64e17a3c628d450c89d11c56265a707c7571a771e04036878d24e21e3c15281db0f221cc4184850f14a6285c53e926f1c4e0cd613f8d3a83b712dc398878f0f22142c27b875102b61174222833517c6383c83480cd05f63b6c0ed854715b61d943b08186866b1cc42f386a71d3605a469c42a58f1a49c43c082a5066a14b40368ce521de46e40e9c1d3237d33962f38b2b8d4e497219ad2710f1a01b46728ff3251e339415287910f1a46ec19a8757141e282c5038a011326279c363858f16563ba219ad2710f020cd2672c2a50f0249c43c8878d00da385c2f386a70c12182c1e9817905ea3b94134852121de059c34186870d7e122c2038435002a21cc7398a0b140e28044d889e70b1e098c7748b3f19ca0b4c40481cc9dcb179c35386090c1605e41de87910eae28145058a071402264c4e6858f00fa0b546068f0d111a153c4158fff1cb1385e20482a50f0249c43c8878d00da3c8413491f521de39cc7b78a011362385c7724f21854a1e043c8878d00da33b493d8f21141e246c49f8979149629d45128a5b13ba11cc4d14f21854633b45f784090d8e3b9417290630eae242c4ac8a05125e282c5038a01132627342c7815500fa0b547868cfd0a9e15741f183f30a8a11745f18431002a031c3f687f10fd62d145cc8aef167e3e045d58f910ee208dc70f4ced99da284a152c78124e21e340368a6314a62a3c4918947131229f454c82a51fe62a1c93b926d148215742ad83ed16aa0f1c23f858d0b2221bc4368b91163a2c642fa86e51e422f2293bc06d24e20a947f9878d081249dc947c2f30a4210b43a88adb0eca1c8c946c18d05313fce2f386a71fe549de3c089ab24e20a943c68a9914fa294c5318791150e493419ac2df0669493651681551312248c50b8e2713fe30f4167809d105e20d44188b450fe621446db80c501fe0e9482c924c854b1e04938806d22720a945f8c5e70d4e3372152c78114fa1e3454c806d24e21e4489c927704d229042508a63151e0fb417c8a53150e0a941e3847f0e663ae44368093163a09fc5f8426985f214843a8871f0e4209a435386090c160f4c0ca8adb244509a617c85210ea21c7c3c8842d0ae22b6c3b2876104d2061a945ca7f2513292c943ca7515162a249348a38a50b062c65b528394c62a3c4a38989152a28b453e8a9914821b041f68d85094237a45a98c770b1a164446d85fd04c6096c62f4cb78e4a2c52216c5210ea21c842a2845d085909ae39884f7196e09aa940d23b0a8d)))) (q (q (ReplayFast.packedGroup 6 0x198c09b8268966f198c1aa862b0e6609f417287511ad6432c15e852115b611148e1453d837e260448f883117b62fd42718a3d0cd60fcc1f88663134e2a7c17c852124a227ea1e5c78d0f0206845218a4b1222259449a8a47143629245298a4f0b1e1b1c7638409166e26dc29e82d304c62cf434c83cb10a2236c47c87111f221b5c749815321390f2e3638b3d0d321a5c13182d30b52203463b85f904662ecc62883b70796218c43387cd00660d9c1978b9a967b3b9c6344b37949e1b1c2c78a1b12ca2444331898311f21fbc4188c77176631445d583f1033a2a7c4f6873304fa0b943a882bb057e14841be8093133241ec16a8155002a031254fc363058e3f3a4c1cee90ee227b44b5c35518dd21660aa87d91d2601ec4b584c0902f02742d487ef17b631dc2fa8f8718c211e430c83c100ea3f7a096c15500fa3d142e887ed16ee031c096907c8cd71f5c3f788251c7119764e182d31a9d113e009800f00221ec221dc70b0e12098412d8499046a16447e48cfd0f9200cc1f8881910fa10ec0f78672846b12643608aa71d26205c42c807f1f9239c43cf844f110619cc58e823515950c1e0258385060d158e8718cc68a671484331920e88530f948718c5906f10f9622386ed16210c1e0798626856f33f41f988a711b623e47e286d71f221f346f387c0856b0b1c8bb423d86520a220d0c2b5142a3ad43c382b5142a068475a41d38d4e06447f991290c1d068615a81d313c628540d0823d15a61de43ad8a930bce1a9c0fa921e847b0ad40e989e3142a068432e8ff3056d068615a81d313c6294450a8783152e29ec5468945130a24845308a850eb62a4c11e85830b1a164432e853308520c1c3358a3f138e0b7425083c7226226a460f83e503422c64553817d1be914ce5158a97142a2a344a28985124227f429989c71ee221ec4178833064e0c945a28aef1b6e31fc3e1925e8a6728ac50a89fd06ae2a5c5468945130a248429982c505de26a40aa8c3d013a149c4178835106201d403d8b4510b621446db84e907520fc41308ac68a6727f454b8a2b142a2a3454f80710a4e26a40428ab30a66007c51f83ed078e2cdc23f45339a4e2b6c3b28b3c8a4f05541678c3d105a3e1a11ec2b503a6278c50a875b15262a145288783152e29ec5468a6116aa28fc11e8739130610a615a81d313c61e0c54b83070cd60b74293802118f2153c6c5430785b62dba11ec2b5150a29840e989e3142a1e0c54b8a7b0eb62a4c51589fd087e26a411e89c7060e16cc2da87790ac60214559919c83eb14cc56d876103e90c1e50a8a51145610fc4d482ef151a19746cb423d93fa0d5c5468945130a098c7b8887b0852068c41983070d9608f26cbca15145610fc4d48a9716aa28fc4a2898512422a7c00f8071010a2acc6cb854f1a4f1da414b8d2703d601447d04d978982220c5a28bd7114a139c2718fc30b9e02841f183f1092a127c56384310d320ef43cf4d8b8cba362a63cc021056a149c32e8a8514f6074c4f18a8d14c229448988a3f18f2362e6a6840700a6121c2408717086e00f41ef4c79804215c43b2916302f218b41de8d4d1df610da335c66b1b1631e48888d270a8e1da490090c29b1709dc56d8765251919ae13b91330536059c2f78ef70ec619aa5b7d21316dd2a7e13d8a9e93071df42d98ad320ee199c72f82dd0a4e00844c14d2786a2443c77b4c7984ee1ce41c485bf057a02a48614b6f84ee1ce454f8b6f22221524223911323112dbe39c83891a5d1a7e2f3869e856b1e4415a4b6b93fe27244d58d9d03460b4404e8d8a96371f5c26042b59dca076c0e982b5140e27345058b1b0f1a284c63c8d93142e34743638caf16d606740498d2d16de225263cc2df0e66076c2d985b522952c6e5038a0b1402256448581db0b06279c3c68a130f02285c36383630ee223e45ed8c771a5a138c1f9911e90bf1a3414242b590be076c3c08d931a3a1e346ca8b1b1ce632bc5b5817102da0ad46c7808515aa3a9258dc7811636076a637c73305ca34ba5fecf850a95217e3c091a70f02217c9254ae5936644944f4485f90be074c0ed878d0f0239346ca8d9315ca31e46cb8bfd20ba1a2c2f78fb7243d2ff679590010ea63fd44fc485f83a61e047268bfd10be492a5fec2f117fa3f9a42fc1db22ba1e343c08ae52412102409b875713564934543443f98c231bc61e442984c634641668833106a20c44078aef10b62144596885f1826349a142cc5d117a31fa0e9c28503a6285421485a31d6910a60e98a15087e074c50a82851d6a16cc2da8ad308521d6c54986ef0d4e467284ac2e3212910a60e98a5114f6285451582850a5a3ad43c185831f922b4c3ad8429058a0b4c88a89c70e720e1c6975187950e1a9c54a41d38f1e074a8afca2d17e626aa3d0c6a70f41074e0e98ee5941e1e0492141d38f22074a456cbf91355074e142858305061e348c38a07142628047728781142e4684151873305ce074c5fe88ad19ca3a920e9ca171416284c5028a070b0614b450681d316aa04dc8af51a18d8e256448589e706c60b1c77488f922ef20c45ed8c1505520aac8bb84e29dcb160c5038a1305061e0450b86c724ce0a8c58d8cff22be2ff477290cc96371ccc6c982e516360e446974b1b8286050458d5187850a1e348ae858305061e047399187026e46848d3c75714c5) (q (ReplayFast.packedGroup 6 0x37e41748e711a5a47b43e28aa7013e1e92108c12d143a28943c68a29079628843c08a2d1c26163c67e83f107e649144ae890d03420c140df8211114e236c47c8fc50ea61dc4513835504d2265403e87dd04ca1c2c34c87c9108e0cc447b89e90e6609f41728d6b2196481c15e8adb088a2ff2132c2310e0e09923eec55d02a305442e8470783020a9410688bb0d5720ac147421192ba24345ed8c771a5a2eac0498af5033a18844f4412d87961e343c08211122625a449b8a5b14ae298c52f86c7025a12847fe868b0d2e1a6425285a917fe10ea252c8a711b61c4412d839d0b2a164c55391c71f690e7647c88db114e0e742ea443b878e12843eb882510e211fc20b83e7097e153c2ae8df50ed21f043dd83210f3a01cc00c412d8f1a084452f8a5b0f02298c3638a570796068421d885111b623e4096910513720b4c1318ff5167a1c444f7868b04fa10b41aa8e330ee110b688c90ca825b295c5318a31087623e425285930b0606fc46d88a710a2297c52d86c7126e25a43ee81530aba0cbc2eb8495085a266c16a8707025910b6331801f05f21484355842c8fbb295c53185930b2a297c52d86c71bf624dc4b489131f6a1c4438585c70b961a3434c92191d2609a41b2899b05aa0ea2252ca5f14b6298c3638ee90ee225ac4f7443b94be25a448985a9101a2094152843b13720b4c0bf82631bf207348d887c30f76320400d443b94b6298c52f8c771756067451881bf0cc610ec00f82f9026e079c0f4842d043e2b6a21dca5712d2244c335899a84230f2c3c68781042210ec48d893f14ea2a3c2c78fc9094a270413187dd166e229c46d881b1f8a311436786cd12e52cde1e3817f1eb11f764e0826302fe0b4c547858f1f9225e449f891b0fba21444538fc510361b3c36689730bee22c445c88bb17ae2d643f988131056073459b801b00fa3e2c7c08e1e966f27041698979127e246c3dc87bb0f9a1f0c0a6832d235125ce34c870111ca240e0a685d4903723e446d82630b1e3e443b8871118ba0d9434c8e928fbb098c0bf82d30b5220344128df91a02073403e801b20221eea252ca75151e163c7e4893f123606fc25284a10fba229c46d88f91f8a17540a6839d0d9e1b3447282610d3231121cec771073a1c423eec3c70fae21c45ed8c0d0986105c755807700321b963ce87b8894b29d4547858f034228e43a98a8904d2268c34d809d012624744fb443b83422ae410883cb0f02068422784a5103610ec2c786c71f922d543ee88a71fd60ada21dc6e5081210ea40dcb65169e2ed23eec5a9101a2ed43ee894d05a63aea3eecc77175606745ed8d2d012620c42c786c719fa0fc41f98a9f0fba19ac4d7898d0e6609f417382be8fbb0b4c13189028877113c182852d124626244e482d304c6240c42888db087619c43ee858d0b2225cc365881b154d2bee8e087c292e7098c16987110b960eac1d4832106aa331a3eec2d304c6240c453817f089e3f243ee86cb0d9225cc6348df9054a1c043e18afb0ba925ce45888bb17ae204c271861503891f767e482d304c6240c46d8b3d1bf61a643ee490382fe16a43eb880d104a340417481cd00fa3ec2252c3cb0422113c3c081a1094a25cc45386e50b1e1b1c7e48b551fd6243c15b46e5889e248c4c48a4116aa240c2c6859110de21b45c88b45163a0ba43729029179125ce2d4887117b631dc5da8f31165a240c5208d2d17662eac04983f1033a2bd431089ea92070fb423f44a587960844227878d0f020684182852d0812129442888a711b610ec13489730b1e1b1c7e48feb056e037c34d890292e706fc2278923131226ac03e82d502aa25cc2c68591166e1b2c55387cd0f72007406387ed16df2e445a282e8966f16340aa82d5089e37ec0968699166e15741978f5c966f16442c6815505aa01f43e087c30f9a1eec12d801d0e22031c2e38f450fd904b616a87090e16171c12d812c92e726ac34d8093013a27fc48ec1ab0c411a6e5bb8ecd09cd10ee46d844f20023afc21d858f0ea63f2448e82b68877236c8008ebf1bf6232c2278923152a1a3421d44a5881206fc0d085a917b62ed425282690a7a163c69686c701262f6c63b8b2d037e185c30c819d0c421a6c6dd88dd1d7d1a6e63b866b24f11886399827d18a914f64c4866b1355129663b90010c2e0f8c252858f0a7a1d4c4be453d97b6139c63b861707e2186459685a9176a198c20481bf0cd62bd43a989f90c421ccc1728d50894b16a45da8663081206fc4c48a950cd61a344d585f5003e14844b9421187961e043c681a11516437425289c502fe08445fa8ff7163108461698a7921ba3f244c0891f15322a2c29e8851114e23e43a98a910daa1dc459b82110d36115422d8f8e966f05fc1698c69199222c445c88bb065a2f5c5ac88131056138c6db8c810c2a1f0c7d890b88dab0d54315827d21961ab488c453d82fe0b4c4c0891f0b521f5c406882510622f6c63b85f91b6e34046968c51078201f40498a9f2022269c4fd87bb05ce1ccc13e801b057e067485c44a58f1a1e041e58a7921ba3f245458981123e2a640df853d10a2229c47c87531522129487a8a3d09c60f1c6ef8891112a2e445a28b2f0bea2c64606841304263d32252c78d0f0243745458a990dae250c48f8a790342102459b87710daa09a44d381551afa398419684a484d3) (ReplayFast.packedGroup 6 0x68412f8781025a27945ed89d90b1e2fd44e889071256254437f8c770be21fdc4d6842d1306263a216c26317b6163c27183f107e62fd4696880d0fae055416c80970b3a10b44808003039602f426147f797b627642c78bf513a2195c27183e31a5a024c63b87b90c4235a23eecbf9181a031c2ad87be8f730be400f85211aa63b5421a8b6307a6014c25747a7948221cc4ff47078e0e0ef425f84c30a9e01c409b4707803e3b5421b848117a612ba15ac913132104b6096821195720682096cc7700f2097c3c0810103420c14296812d179217c4383821117b63a643eb8b651ce231dc44f8871101a0ad447487a70fa60b4c131855b0fba05ec56484c282f71ee43e0801b02f607323eecc77104a17c444f83cd10ce1c7401947d39e6221cc4aa47a798ee23a413182d317b63a643eb8b65101a17c425f8e43113e24444b5879d0f4e00ac0a687b90fd2006c05281cb08f2240215acbdb1d321f5c5b28e71106217c41638c150fee156c3e984c300ee0ad43ee81a31e3a262215ac9c9129a0ad23fbcbdb1d321f5c5b28c77097e390c44f89110056127c75787dd11c227244558f8e8e0f2f6c74c87d716ca31dc3f7807d02aa2fe45bb8c0d0ab6025c44f800317ea2e5c2c789c884231f5c5ed8e9916ca26ac4a4898d0b1e0842096cc771792068408080790f0226e463b8bdb0e0e21cc520812d1a591c1e080807904be1bfc3c081a113720be432c8c7717b60c1438389eb13fe09a400f85211a5a27e40498c3f1aa62d8c0ce805120f51c1e5ed8e990fae2d947388871106217c42968c150e0e153c2ad87d3098601c409b8f3114820ad62c78363056904de17c9253003e04dc29087210a8e42f407047d398ee227c25e83cd0006218c05087d30fee03aa383cc7717b63a643eb8b650be212fc721889f12d6017438349b9837e31dc3f787d70be226e403e82d502aa2fe460680c70ab6227c5e487bf803a1efc1e649b98fae2d9463b8bdb106226ac4a4858f1a5a138c04983f307e22a7c3108990930721cc62d497387da36624b5c79d10c6000c790849f199e2382489c5e904c924462f8800291d326d443989ae913f0fc430b470798ee2f6c4188c150c2e186459683f11555097e38381a1157201e43c08bdb10621f5c0808b6504be227a34fc6510d3d227e03c8bdb1d321f5c5b287810fde04042f8878d134e440491390dd17f2025c5fa8fb31037156c00147dd98ee20c40d18c150c3e3f1c1af89248e0f1e344f0425f8f1a260454c90dd17ea138c51e83f307e221cc54f89fa825b024c31040798202292c096807910a2236c47c87dd04bd1aae2c885d484bf286c523812d04be26dc13187111f3e1aac43989ed0f02483452946ab948e286c4db82630e22127c62e89d30be246ac3c0832d065e1aac529425f948e097c38348019ece0de203cc12d00f2292c3eec6c70e0f1e0452943cb86ce485a12fc58f130501e608081a1149604b4412878114a634f45178657148e163c4188a1b13a617c403c89b705a6098c12f870710e60f2a383c9b705a627b481b8f1c8797291c2c78a1b12ca24444cc815507960cb4216832f0d5510b624f8ef51cc10f2e03983ab109a2cfc55d8f910dae249212fcc5d0ea6235c5268b3f0bce1a9c77487710c1227b41aa83d323e101e608081a1149604b43c08a531a7a28bc4e98a1b085a286c523899902aa0b542c78c770fde17c403c825f07961aac6138093013a27b4310cc090c411aae4b289110f92233c34e86711a950f2e3558e6084bf40c41e5884c80f3286c523899902aa0b5469e8a2f0cae20943f7825f065e309c03c82e9013a0a44063825513da05e400a8c40885b294c63b88311496274c4b2891110e627b4628861707e22a7a12fca470b1e286c4b289110a5a26640aa842d04be0cb4019889f0ac21744355c8a307972cfc4c1425f948e286c2c7899902aa10b416a81bf0be20ba4130825f0e660f2a216c49f1cc2237438443cb837e286c2f8825f04fa0b949038bc71a950ba63858cf7075509968ba82e5240d097e4b289110f92200441289ed030a1162096c78d149d04060d0878d0f0204044a8892b120e27744ea89d313b2273c4ed89e113ca38fc2c78cfd025a229c7e182b6825b0fc41f9890712a22f6c63b8d2d1756024c0ce8af513961ccc13e8621057e26b447491ed0b3a453a080c78d0f0206841e58101150e29fc48c893d12ea29645118a7321ca4234541812d137e098c10888db11f21c2c3a98ee90ee21a2c54089f506aa08c613e842c8423098c7e487d7104a2f6c271821111f623f467488ab0e163f1438e87c9119e1d4c34e421187e63e4436b8925154e390c38e8df4825b04b447c8ee90ee225ac4fa412d94b23f244ba893d123229fc4188bdb1e4634b4271866301260fcc1f88a9f13ea1ccc13e82e50ea20af4290835513421dc416a81551e1a167447f855b02533ed43d683a882030f2c3c6878103420c140968a25143a28b4510890d126225745148e130b1e08444d9817f013e229c46d88f91f8a1dc41188699025201fc2ae8e710ba2223408086aa825305fc2c78cfd07e20fcc3e187c90f82211c1988129154e47b445f8b991c8a1e72094c12b025234b444c87cb0f3908c663487090e1622c445c823104be2f5c5ac8d2d1ce204ac749409f8b1e33f41f883f30b521f5c5ed8c77054a))) (q (ReplayFast.packedGroup 6 0x13b6800828488f315c456d818d207d0406080800303420d0483184ad08520f342128279108a1a2c58b903f02f2059c6a4835508f23b8447c44ad800606841a083cd0dea09e416f87331b120a640c6816702ca2b6c2568d49063a2c8c422846306aa423c29f809308ce124c1f184e9112a2f6c57788f909da2a3c54c8c9f152913b61ca83ef0c2e43ca23cc58f07dd10a653a912d14f10fbe1ca8770879b068400183cd04f217bc10183ef0d4a1b7402580f3063a1a8c19f43ef8dbe080435243cd834210a42f781a100060f0e10182790682352418e80f1156640fc8aa871884d3048c50c426598ba26d2118cf2d101104b6892898c8203000c0d0827906821e04080812d04621d842b890ed207d08c64228b670d721aec07884ad16f207f41c9814300a6318a096c2df17723f9a080c5e70d4e43b4003c60f039e182a001c7810006298c08081a10f1a43c42f386a7000e1d9456d81fb22d6455403cc53b0635001e3538e5922324112001c10100f2000c4ee8781144a0684547812d0d7e1e341ca85e70d4e1a04341844503f6001a096ca75151e1e34545823113ee3a3c096827d0dea1a9c5e380bb0a6e111482342318b1e3f244bc893f123648341b182c711f223ec47e88ff0fae20944188bdb19d222ac3d68c150556138c7e28f5101421f14118825b0f4a00b41db84be846325e448d87c509c624fc47283ef0f4904b609690fa805b153c1d183a9064217345f0876880070684080802d000508465978e510fa106161c08d28805b1afc3c68781005a2a641ca812d8bce1a9c660402d8f021afc2f886c10d8e40048c390e8800704040d080030059037e62c8800805b28843c68781145a1d4c2c78a27005a33fc50c402d8d4e179c3c0865708e618241e99005000f41148cf400384221e0409688f90202068400189e50b1e1d4c3b8920d13be0d544e586a70461000e001812d11f2236c0d0802d000e1284560871104c62722016c003025a23e403c81010342001c01688f9241a272413189471246290416382a311b6229c4288c5d0e22037c4d58b6b02aa171c12f903110b1037e46d82630e2231743458851058e304c32b80b91c9e0ef41e990450ed22b6c06f82070b96097c1d5832f1d25037e46d82630e22127c62e8ebf03460b1c7e480df097e220c4448b1d1586203c44f82ad1c5e05ea06fc68b114e21442a785cd0ed20c84805402d91f2236c4538851005a061406f858f139227fc4d5905904c6225c399827d06aa0c8418c8f851aae0b0a06fc8db1d7e229c4288fc904ca0b540aa869b1e1a1754730800f01be026c2a784991f6a1c2c27683aa84cb23e446d898d1356264462e87530ee20e7413e868b134a0d5424a8d6b21962b6c1e991cc830b243c49989b51482265c1698c5d04c6163c7c886d702aa1c447e490311d2500b675f85f1017223a43d382d318ba098c2c787531f221b5c7e287111f92126422780490f9a233c34e802d0e3a208c0bd4003800606143c089d1158227920c2c7810309097e1af825b07510616001812d11f204040d089e50b1e1d4c3b889df06c61e342f3826904ca272a003c78d153243743a987710daa2a42001c10100f204b447c88db114e068400180070f022b0412f818502aa3d042048e7117f2156c3c68a99026e128435540078f02001a1b5c4a10569001e0038185957a220a003ce7115820fb4204800713fe2f2446288c710ea216c41b83c317ea30542c6878d026f26244a3892315323ed42fe40078172102432c81a10e6609f49428bc70f1a4a0a001c079020206fc09688f911b6229c0d080070f02000c441888d163a2b0c5eb882b113e04dc3d38a41058e30546ff898912463a640d083050a5a1e341348a99152a2b2c5968af5034a2aac3e387cb01d71fe407541379d32163c7c884e31b761b5c3b883f306c60612001c1a1020201e409688a711b623e4003878105f20dac3d3858f1f221b5c3b88355000636ec67e844f112a0fcc57787d10c3221940ce83cd097e130c2a78071085a04dc4f5442d8e6609f415d43cd825a163c67e83f111b604042f88f210f1a44741348a3c80071e043d3858f0dae3e4405c85f11d32000c46288750fa634b427183f307e21f1c3e887e910ca029403b8e430986156c1e6436b8546483432c8a4124a6148438f878d0e0d000e74c81bf00061e9c2c78f9109c636ec36b83f3030b012440386188007227c2f882a30f1a000c25f84c30a9e01c409b920d1481000e74c8e7116ca06142ad8003014234b4273847913122a642c885c7056b3ed4388418596ca390c00184511d5e3e3c54c4007837e1e0412f807d05aa05540c28883111a2c745eb87f5113e3a640038b77018e025c372801c830b097c0aa82d500fa06fc2f88185112a226457787f5113e1f720c2cb65037e17c412f807d05aa05545fc8c0d0ab61e340c288c50fe6031c02d801d0f7e1eec7d98df50b8e083c86e418582aa0b5403e81bf0be2227c3df83cd018e219c3f6880317320b545f98c81065a061212fc9ab0b1e3ba415a412d80f204040d087d710622f6c63b812d14422574498890d139e17c444f8781145a163c6968bf509c628641f1825f136610b44ca887313d20b2405181a301420aa41b58924885b2fe460680971035097e50c86570126097c4ca878d0f71097e049809d0c4227a2096c0790202) (q (ReplayFast.packedGroup 6 0x20c46b988fd115631dc5c180030b5a43bc8ec83eb0a1e06a43a68ce487d739cc64a436994960da483641a9894212dc63e854f0baa051c0729195012200f408b8e59089504de19a817503b6160c0018731096e04dc285866316fa0fac4598483085a23e447f87ef104a20c463b87ad08f206a41628750835310ec0d48bb307c613e404987070a6f0aac6e691d48907285c7138a5324de29f223cca0b148e28844cf89d906462fca21dc369143626644e98e6d140910b68de875723461dc21f5c66304d70be45f4413782ea4794752817503b6160c19a813707d606fc0018731096e16fc13543eb87d63a921e6ce17140509ae1358a171c4e49bc529426ba36e22cc13581a983522892135c3cd04d50fae32c8ce4826f05d40ed83350b06000c398850f05f2360475280b9037e12dc2df8136879b1d5c3638a03141a279c1e384a11dd20e747fe88fd10e21a5c34c88ab085a105a09bc3cd142e389c5478a53145a29f4491894713122a644ff8a4113ca2a1c16381370d920fac41888711f8e185423f43eb864621444538e050746377c7e18fb4826f0c8c52083c72082060454c8a7d09420b1c4c4894712463ff434586970876214445388db181638147e18137214e0fac5a943cd9dba09ac8db91b923761d5c1e6442da14e17521e6c6c7121624bc4ac8a0308f228321e1ca031eae26c219ac1751d4a0cd400142b385ca351a135c757140106a68eb89a313ba38ac5074175879a000c3d281750a1619740d480030a16143c216858307de23f4455853683530f343d2800302ea142c32e83950a1e06a486f82b3000612dc687839525161cc436f85cd0906024c135854d0a8a03c42a7856f02d63ab41e14483872a000c2418a79137a28d453b83c712bd120e30286f5147a269c4e2815505b2005c06287ed17222c640bc817f0906278237ac68d22f209944da88db198a16a44e885f702f2120a302ca91147626944e18dd7078e18147ab42658d1a45e413246df944629cc54189bf134228dc00b815505b212847ab8b5311b60f8c3f791a509f914de1ca90f90b9a1d4c53b922f1bae1752216c0030a16143c25b91450a9e2b6c29b83e3085919763d38a528a6f0e5487c85cd2512185c5c485368b9b286c93a8a288a6f1d4c53b922f1bae175a216c50f0e6241a427e80b1027e34920d4c73105ca1fa4287850b004606ac29b4175879a1e940018731096e06a40ba842d0b0616c405884f907c6173421286df0c330e541f788f911f631dc6748617144a1ee454445cd837e17345478a53145a2a1c53e892313122a644d58a950f4e40048bc8b7d0c2e279445f88c5168a2e643f98e388b9b06fc1ca83ef11f21f5c3f7882518ee17345a1861914962ecc5274619872a186432e84090dea2ecc5148a791302247c4f08e39134d1bd648d897914ea28944d18e3913b9197630b92868c33185c53f45cd8cc6185c945442d896e13dc76d80b10a9a151c0298c8282eb06a43d283cd0dea000c39884b704fa343c2e681750fee0df430c84f10f460e54216865d05be1fe67808a4e8f472a3c5168a871532272454a9001198a48844f281790f45197600187f700421fe4216874d1a9918660b882c2885b0df413e842d033a091c6a48317064244dc3a983951512277c91786191c0e19723fcc3950567160c3ee90f90ea629dc5488a3b134a2fac4e14175896e343c13e910902e205d415983f9211e094c18b822104e90ace39884b709ee09f433486a50ea21d9415983168b9b000c13e81a90f4a0f3439882e50ea2198c3f487f721be1e9c1ca85cd0fb91fde2d685b100951fa613e837d173d173635290230a9e43e41e1c75314ee277c51d922f134a375c1e3807d173906a61e690df079a1e9400181a90b9a10941e186df951e28b454c89ff13922a54800885e8787173439884b70fd20f0c36f47e985e61b7e36f91368f732a2c4e0868d18b91b7e21283950c221d4c5448ff5138518464e589f913d227ec66289ae88df1fa44fc41a980061cc425b82f903520f0e1a08d8883530f343d2800305f22fa433183c30e6206a436f41df8ed211bc82241a98e4e1e9c1ca87dd0dea12dc0b581750f72160c2d685b107de012c20188f911f613e44188ce9012618440d48adb0a6a1d943b091731ddd06a63ee854b1abe03c40af80e503be06a41aa830d0ed21a2c8c787e90f9627744ec89e113a245e44ed47e993ea27dc4f989fb22f227aa308c58307de23e441885410c220c7c3e387d306aa1f2a3eeca2924ea288a3e9cfdd13c11f2e16382aa8f8f27d44fc868d13f51ee625b84f309ee1a9420180ab0eca01541c983168f4f2a3c5438a7d153229048bc8a948c230e541f788fb19d21d4c8c74195832a18423d2c5e90dbd1c665d08b768e0f272c4f489f316ee26421f7c3ef0ea618a2372c4870a991b7e61c80028dbb15c456d8b671add1b56112819a8d57089c0cd46a5896e13cc02c85448d4709140f44621815a2d322e6c27d1bc60b9c09385ad211d0f361e680028a6f1d2c83d44ad806a0afa23cc3c709423ff434b8699094a1f5c4388417003240cc25f43cd8e6235021e1c50f0e6212dc6f180ad0b5a100c27c4101939225dc4d540038f221e040808a6321e2000c0d0878d0bde0f0a080c78d0f020f340d0800304f20d0483184ad08f22114080868b151e28b454c89ff1392) (ReplayFast.packedGroup 6 0x33bc02a80530e5214fc0dc901e80f31e3c03c430d94c627944ff86f7135502464568a5280f31e3432e85ed0f2201e432e872f05021cac3088d3901220154029839303720964326863f0c962e0c36f86d101e20c54186853902be05dc3b4874b0e9a1a2c11382bf1f821af40cd809301ca119c03884290d7e124c1f190df0a7a290454383c70f3d14f6708853d0d8619f451e453d8a7a3a4491244298852437c87c87530cfa28ea368c6d10a911b7e245848718991b4614087768d5728b46ee89c88b9b201c01a8b090c65024632e85ed00f20d5432e872f0502423c8678d390c2219542e6864d0c7e192c5c184011dda39041ba80f3027e04d40b6831d21be0c841a2834101221d2c06e88e9161e1b7c36845cd80f2197414090cf0c2219543978633006a0dd407985cc8cab094437d45cd8cba01e414090cf0c22423c1aa819d035a05b418e83210682195454c8a2d13ca27fc2e689c88cab1d4c32a89f88c230a047b991af04061da418e80f1156501e63c68078816b02d40b181448a7b29dc548881b15010f7e0b2860a80f31e4432e8079096e0c4e2f6870680f319742f6831300aa014c03c865d0e5e14f432583fb009a12141ef823f17963e321efc3130cba1cbc02a80530a7a192c02684850dd21afc12c819d07f601e414087a71aae08fc1908f8d07be11ac422861115321aac5164611a1f218443a9865593be289c54886291386173613188608a7b14f432e872f100114f632e83130caa01e41ee853d20e2121c0ef85490f4a014c58b815f1abe1e8c3268b830e961d3407285cc8f471cbc12c87631aad14f63d2831300a6197432a82810f4e02dc3d1823f170601e43fc848b0a9203c46af853c8ff30c4c029865d0caa0a043d380b70f4608fc5c180791c82355c190834502be02443a580dd11d22c3c36f87f794a629044f289c913562d4454347a78e5e06e4626884b0576122c67147a38cba0c4c03c83dd0e5e096442c86311aae12143b181de8d57279454a89c9198a2a1a32ac6e91a510c4e32e85ed0cba1cbc40083128a7b057c3a580dd0b990c4e29e80790cba1cbc32a86ab0c96322439481b70df607f47ff8317068635240cd41b78c6606dc0b683128d57197439786550a7a01e425887a70e5210041ee82af0df61e8c0fe8fff0a86077c6a486aa855f1cbc7208eed02da0aba3d3c65d0e0f1cbc64445cd8b9a1e9c3838a4f0d86294a383c7071cd229f2383cbc50d8649aa2e6c7f915721e9c3a98bc48a7b19742f6865d0e5e200432e88b30b9a102432681bf00f21cbc32a8c890e5208fc0d683e30c661afc37d80510f4607f47ff824523d603c418b91b302f21fdc0208321089a1084162890111d2241c383853d11fa222c42f89d51bde266a474ca1b143a288451689cf13d226542c788f68a7b23a429e89079486291c529885f13d914f629e87069203437460e89e08e0f29f452b89d913e6267c1b1898a8a7b23f429e8a6313aa266c1b18e0a8a7b157442f8923128e262438389e50b2216342e4853d1f6a21441d5485f8b1e217a47ed0d713fd23a652c8a8721ca27d466c89a088431d4421081e88cab23a439490cb0d5a11143b486550a9123a6395906b15fa1abc3b448b385ca35fa2e6c5cd0cb9217e5ee920c903711fc51d48078c6e093c31845cd880208fa03cc65d0e5e173403c48038bca10046038b1480f3197431f85e50e5e01e4029805504b2216440183fb209212140d68f8d07a6201a401c81b1005216624584870c61206e2b78807a08a355a401c54502ca32da12cc633091e18da03cc65d0c7e179412c80790c7e179439783d910032b6c0f98c8887b320040788b67202a182203cc6a708e60f643b2816700f21a1a1ecc6a71cb218241e9904484b3197431f85e50e5e0f64595825887b3197431f85e50ade2b6c1ec860c84b3179440080f116ce096430548018a92318c22f92648fef198c17c896e8f4b0d043d247e98502076a3dccb4f0be90ace39982b28f4f2b3454047a584f232a418b80f123911e8e0fe90d50a8d1c6e3908fe30a8d1b4653189ff0da22792383ca5314c627fc4f288f713551bd62f381fb0d521a1a36fc753149a31d44ef46d1931626aa32ec78f0959183630682270c11181617c8d80895b1e0425645cd896e0762256c791026d11e648c893d12ea1f3a21dc2cb190110a654c9241150d0da6398850b1a8d0cd639880ad05ce12b409341378f1a04da0edc71b063907662f48c88835328e40ec89b51fea27aa0bac07d018d04de0ba8335026e06a421481db142e389c5478a2d153227fc4e486d11355076e09b8335035205d40ed8583085a23e447f88310f5a11e421d836888cb10d42198465095d0da653a8a2523ae270482c89a2835304dc19a817500061cc425b81a922722a642df8f2a835306a4001850f026e0cd40ba81db0b061cc421688f9106244bc179875106d211e691b8a1286d310b447f87ad11f220c425b836908771b1c3ab81d286d328948eb89c113ee283c16682631b9a0ea4049814709f2108c07141d3940226c47fa89e68353000c2878137066a05d439881a922722a6479582f30ea219a42f381d2835304dc19a817503b6160c00181a90cd20da41f5c2f317d10da621688f9106235cc2d4836923ea0f1c7398c430bf106a60018731096e416c19a8175026e076c2c1842d11f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x459c1889045050211c46ac84871ec60c5c53083af13fa44541aa8a8d0bea1b044588b4715860fc47e747b7870a03cc77744fd84f21eda23ac155059e3e1a123c56b048e13f423a47b78bd21ffa27ec1b707aa17a45ba4475848e12d40db83d51e76392428c8e5d0a9616cc0db86a5089504b64d1812d1321091e27e856b08ea1e045498a7b10721e0479d80710b5e06dc8a68d8f135209e43c08ad3070616bc53085831a921e1c123877514560b0c0aa89fd059e3e1c3db87ea88eb11d427ec1b707a21e0454988390b6a16cc27e44758ad611d43c0905e88eb2b4c1c181b7096a0dfc79e90bb0a32152c4a0927d1f761da21dcc475077126fe39a89be938347bc77b9012937f193c0d885ed0c6526f668f8768931b199c01084308d4b00f41e885a3896a13547d38f3a89fb411437141b78f061e144c681b70b4601b427e84b50d4a26f42b585450a8e111407780410d52257a4dec56b036e1e045468a850d4a014c51f8a9714f612842d184fd096a15144d7917b14c23eac1f689e3137a1afc33a8c1b179222fc4628b9910ea3cf43b4840f00e20c8492749bd89fa168c25a92030a8d1a960db898d0b4601b435284fc93732f5c669430787ca0c1a4d9c7391a2d26be2a3840302721ed24cdc4b50a8e397479d498d89fa168c4bbd1fb080b15ac357840488af115c20746a5896a15ac915917b07ae488c23945a38f061e042d785a3036e160c27e8a3f15a629ec5468a61152e316437783ed0942408420783bd0ad612d479e837f232a14a422286a492df0b7415e46e1822e2442352c08715664662312c775115913f63c284fc8a0b27f47b88c3d1d2a271a27ec6e1036e1e0425a856b0f06151c3c385451456016431287370d4a13f42828edb027225ac9158d15025d25ae25a856b0a8a151c07883111ec60e046a491671cba3cf2312ca3f151a2a5c54986c114f612842b58985128a12d4530862507da3614348868f16a6231463b88751156236c2078f551eae0ef412d90a71f563cf42ea8f411cba164405c8c5e92bf17a40c7860a92232d9c0208769044a182a188c311160e1da242bc14d1f691b863c186e08dc70a0402581fd21c60c5a370c56b0dc61b843c085af0b4606dc85b87870a52215c1de8a3f14c22a4c53d8a97221a2a3242bc4b51f563cec04385e924611b8e37084b50eea0762370c1b70f02168c2d7863d95262a5c542868d0c4b28fc5308a9314f62a5c0918a8c836f215c0db86250b5e18f42b590b10bd61cd425a8ab10a8e401c09d89b50b9918f60db88570b5e189425a89b28c4b1b9c2f585af062a3fe4575804a836f215c2d78735096a06dc2f286250dc218f47b586e3137e1732312c857036e189439a85af0ad6179425a872b0a8a459c4dc46e58e6a25aa312c735036e179425a872b10ae16bc4b786250ada15a437281ad214118967b584b50b5e15142a389af200e04ec02589b512bd06de2b5873510ae16bc0db85ed1a7209ec4c641b790ae18942d784b512221bc42f681b7204a25dc1c2903892ef1bc439a8b13100d06de39a81b6922316bc18a84b515d6012c2b589768c4b15ac42b85af0e6a12d42a28547025e25bc488862523a243aa488c5af1335215e4de856b10ae25bc48890b10dce17ac39a84b51562401c20089b50c6126f642b896f096a24444d9d17b216215ac80348578f0a26f42f28857122225bc39a8781096a15ac3c38545136621646c149bd8f0a15ac4de49bf8e6a014c92c49bd92de24443c084b50a8a04bc7d5898d896a151409785470f061e1c4c6922a933f2a144cac9c7145633144f148578ad62652372c7810e6a12d43bf899f02de215c07a86e5214526564ca89b50e6a12d42f2872b122225bc2a290070efe26e60b4923908c6183a4dac603039d26ce25a85471f562d740779230935f12d42a2805500a2360c5ae49958f0626524cfc05324ad26562b587851329266e39a90070efd26563c084b5122215140978fab0a8e25bc3c390eb131b49fc029803f0895243e39a890e93070a044bfc5ed1d19244639a891092df1cd44b7497792be15124b7c4b51a0d257e39a895e92d712d40ec495f8bda21620dbc54701e606da48fc0f324a9246e131891911b6311451f49198b5217dc0bf89e2922747840ad49118b66243e2da8428921b06c431a490782a60e92189c4b5062502d607980b4822b04547f84901896a23f613f90ce91ef06cc83d48e986462e6a45ec40708c922ce7c282c2915b12d4645411582be044408a84d6911712d488190251e9d1a8e025824f0d450e2e89a838b006a25fa40dc51b096a3fb404482f31d52146c1798a9d039e1d42400c51716f91fe665885d48f4f0fb42508cd48f4b04bc342812f009e1a223d1c2f11acd09a65148269144d1c1e60d89a71522048c4fd870713891dde45e8f5684d32894510826914391c1e1f681a305a202746618c328c471bac7e946118e5e2ab229ec1b305ca25ec6914429809610048e2442185e617fa1b6c2f1084106de2f682810096438c37981b68227044c0af431587063832157c78100f319742f68078819b1794392872f07fa142c6a684f90ea2033401040798f221e3403c865d0e5e0c5414090cf1a7214fc1b680510286189c37d81b71e0a0aba1b6c72f009607f418f85cd04a2192c200836c848309141208632862b01e432e872f0c46) (ReplayFast.packedGroup 6 0x24c0b74235982a2bc489241ef951a2a5c3608985128a24841828a850d1a07bc2c8858d154e2dbc46c8dfb0e121c2c1308fb5046a39c45ac88cc83df2a3454b86c1060a33f40f7831084eb09e41a083ae83df2d1473881ee84a7399c1b541fd870601543bf871f0e421c8c1d787650ec60d0c0fe86470c1e0594129818b04e9107e3bf871f0e423a221a6c65b0dba0f6206ec787145603647068315048e1e0c53d80dd142a2a5c2c68591045a25144c287d10f7a2a9c02a84df0e6a1bcc126834d150a0e1c4fe892104920d5402885ed085210244df89c704c60b3420f884f11b20ea422985cb1c960eb220fc2cd04c625144908b45173236dc46f841f13c6214413d880d106205dc61e817923f1107e07f83ada3ee3ed43e1832507450a5619287c281bb03643c184df1c1a0e1c124824d06aa1bcc18a873500a2015405b85ed0c7617341f184e3069a10044488899137e107c2118b990f5a285454b89fd150a271c21f82cd04c6237c4d483a913c6051c13d80e301ba0a540bb434d8bca4132123c0ef14a107d613191f881b316cc2da804b0f0203620ddc5eb0c9a188a06cc78701b106c63538473136a183a06cc0d918b216bc07781a10f0616bc5308a9701b2316450a8a2b14f617ac39a86ef0b66160c0d881bb070e3e6c12383e3150a07d44e3834d13c6237c5f6882083eb03640dd86ef0bd61cd431985af0b6a16cc3278428836303bc52885af18b228542f587350dde160c4fe84fd1146235c426886d1f8607d44e383ad07c606c20facc59142a1bbc11681f50a6106c62f58623036242843278a8508fe28fa298c357128a24841318dcf11a60b3460989e3064a487c7498bc089fb2f5c5618a610bd627f4271835707c601a41d6819d1ba2271a1a6d18b22d10ac64d88c431e29091e6d2840081b31e1c3c18781069a16bc07781a107060ac412384fd01b10bfe13c8af681b3160c54680ef0b5e298454b8a930d8233f41f181a107060c445c88cff147e2a1434685f50bee0ef40bc838304f216cc077834116f20bfc7ad82990ed203c404780d901ae4544217434d848e0d3482f43b995262a5c542868d14a229845158a7b130a2514490840918060ee445888b91722156c2ae8bd711562364271843189420fa462288570ba90d361c182790699091e07785af048e10c45498a7b13c628ac0d0838305620c1454b8a8d0d8203bc52885830b5e29847e48985128a2484204822d0a5a33f41888b4503de17c43ba853109ce225444c8ce9106e14d435289fc8a6b0fc41f982c71dc6305443189251e423862298c6c119fa2614490822d0d4a27f40518e7e86231b0467e83f107e626144908891117e139c5658093033a2bd429889fc83df2a5c542868d151a1b044c289211722232434a869300661f2443e881903de0c42298c7390ecd10c682f838305020d36158897e848f03bc2d78247069a06821dcca3f15262a5c53d8a8514a231f42988c02869b16cc2d7890e862319cc1dc85f4848f1dd41c182ff0562091c64442ff95b614d44a042b18e5214fc58242478b660e0c6d080ef0b6a1c9c2f486e30ec60f740ef8541160907c60d9904283cb007c0f241e38e720e1c0da91de81df1e0c07741b792a23aec4a640ef8f0a06dc15880ef07a2091c0db8781096a15ac3c391ef1dee450c559808b04f626cc14f829b03120c020b7c3ab021b224c42840f59416264c6108a0081df091c21880ef096a0f9418840ef8f0206dc15883d5086218941e883bd048e12d42b585470f0e03d407980ef027201b40208ab30bde26cc3b4919b0642088411287730e5605bc08682ff03c62d847dc91cf215d043603684b50a3213dc45e801f209d03d625a84310ad615143c38547056206dc1e883d5077a091c3c080f5007603c41a6810d11161da434586750a0226cc4f18a15150a07c42d140f58082101407a4625836e0f441ea8247096a1cd42b590b10bd61b9c55891270b9a3b2477644318f0216bc0db8247056216d42d984b50f0e189421889b30ef20f541de89e3142a2a144fe8a2b233a0d5c34585a39f4a434a218c1b7048e16d42d9834d1566460a158c56b05610c46029844716e10ac62d18247036e12d455885450a8e111422e8311164e3a8c02086e5213e401c85885ef04f606340fc806d080e0ac40bb843103a223548f746e580a2316407a43118b460c440db460d8cb63cca2d1c5af048e06dc3c084b506fe3cf428c862500e21e1c4d98a7b142a28ac4fe8a610897149c4d442478f0a1e04123905e867b19042f2860c862312d490d899a848f0c443ff86e5048e09e4812833d0f6e168c3714247848e1ffc18881b707aa1b9425a85450a8e3cec4c8803f0b46112a4c8c63908c63cd24b5c56b16ce21123ffc311048e1ffc0db83d1077a1e045498a85152e1a3453d84b504f215ac3c385452286191c5158d83135225ac4e08d5913fa01c453084751f4a1fb23ffc311048e1e040db914d135229ec13c84b50ad61e1c1a088451d463cf44b58545145649f410e8a6100e227f41678475062e1fac1aa900e875f07f47a94311848e06dc18883d50ad60eba352c27d15ed168e02a81b707aa12d42f4860d031e07dc140865b05610c461238310875f12d42a380f10b450c463c08a8513c62a4c54b868d130a24840db84b50ad6151c3c390bb0a8a1a9407883bd1b06)) (q (ReplayFast.packedGroup 6 0x3f3c44f88c718ee1eb446d802c81d7068c8928af101d5092e4e3811f0cb628fa075ce710d822b2c7e38c7711b607f2037cb910dfe26144908a851c1e0a9434980a100ee1ea4075806e841706941af82a883e70984348870a82b739841d482611c0504a65bc877f01e21c7c5b388450a9e2be491f40ff82b61dfc24580ff15b607cc0ec40ff8a9217a4094402d81fe3afc5b2810d04a605bc7a8868f1f6a00cc38883a9005a219c2e584bf1f663c820fecebf16ca04341af8aa702de1a3c6e1416f9d7e2d94385870908a23ed20adc7210e3e196c36e8547025333740788b6682231be402580f3070a1dfc390871b0ade151a05ac787016a417a06ec277015225ba06dc1fd142102d606c878301de032c05a8f63070209f435f86f1009603cc5bc8ba7063e41143b181ed02ce05b42f6884b0da2117c42180a90c1e0c0c54b81bf087205bc2048921130a29ec5288a9314562a144f189a90d1a19ac4658672816b1cd406580ef016a0d541c280dd0bca1dec82490ad02520bf406d8a7b02b6294206dcb830a463fc40af8111016e036a094c0ef04f20d040c88b151eb60a644da8301122e183a06ec0b5070a032c06e8783152e099405a83850252092c07780cb14a209d45428283070a0d541828921128a261453d804b152628ac4fe89c708e21a341668c5d11b6238c2d487d70f5a1a4c2fb80ff041609ba13aca8504ca02d41c281290496265454942658f06099454b426f9c060ccc12b83a284cb036405a83850252092c07780cb06aa294439a8921128a29ec0258a93145627f454289c70d8a1a34166826304de17b41a0827905060fec23883050c761cac0b6816504ca0c747ad849300e21254253879f0e2618e41e488db11c6081c3eb87ad01fe380a137c9c704c627f416689451242278c48c895710a2236c196832f1b3d09962a18441208a0c72125c7350196193c0f1804a83cb429c20b41298f062a5c077878303ca29441a08279019602d41c2804b08e20d544908945130a29ec5308a93145628fc54280d10772300c614867d0b2222ec2ae855b0b920b1409441e58f062a5c07780cb0f0602d41aa838514a2012c2388921128a261453d8a61152628ac51f8a8513c603441dc8c03222a30a42c888bb0aba156c2e4812883c717b40d6825882b7298451589fd13c62b144d440b58e6a03643bf86f102b61c940f180b50c820f640f98ada816b078c0ad87290e6a03643bf86bf0f06032c06e80f30f6e2de418f831904e2059c0b68345016a09940f2824a84cb193c125ca97133e2a4a0f1c15b0e521c9439a80d90efe1bc406580ef03c6200c4da804b01e60c7c18c81670ec6183a0f1c73501b21dfc35f878301de2a5c0b7ca5114f62a4c51f92691509056e39a80d90efe1bc4065891f01bb1bc402540d1947e0f1c54240cb8f021e1c0b780d901ba298425b80cb1d621bbc0f140cb81ba298412586ef1ed6032c2f386a72241032e06e8a6101b212dc64b805101963e2406580d90f0629ec06e8a61192e2a5c0b78a2b142a27f41ab824b04ca01b425b80ef07c6034427b809302b611745f18437002a09bc4e3801f135205541678c3084df2a344fe90c91ee10346065816f14f603745308c97145628544fe8357049612dc0778a510a1a26a471585bf13c5032e54280d914f603745308c970f062a5c0b78a2b0496099403680ef0dde3dac02880550612100c29587b5019e032c068838b233a271c34587631b0e246a132ca8501de1bbc7b5824d14a217ac034912107c60ff43458a3f078e2e4c23f424ba0be05be06c8783152e037453080ef14a2325c53d8985128a014402a8c59070609d43c38a930efe278c515824f049605bc13e806305860c8404980ad205a26a42f48b77150a1fb43468b9117323d142fa826f0bed05be0778a5101b209d44f180dd192e1e1c5158a61096e1e0c53d911502de22243f888271bfe076418a89fd01de294454b8a8d18b22a4c36084b700aa26144a2892100a22a143469179198a28fc71c8f89135249541f1850d01ce1b8c64f8b4709ee0c844638093130e11620b7c0d9062a037464b8a8d0f0e298425b878301de294453d8ce915de05ba0f1c0551226078a123c6791d0d08d65028a0b141a11fc50141fd9406300c506416f83b20e0c7b586bf00aa036462c84b70e6e0c54028861707c61ed42798f89016211bc3ee8665019e034463f86a3138646b413289c4821b164479740dd8f0603743c38a2a81bb037426f80ef021a0682059c277057602cc161410d872e091c06e822d00a2015406c852d18b20e0c53d8a97152609d44f181ef03fa1dcc127824b0bd209d44f18a8d18b22a4c3608985128a0c141cb84df045a01543b5810d0b22163402487cd109205bc4e382631d1608d442788bf11b24494388836f1c6508d64f18397138e3a2c13186c1130a251449083050ed62d145cc8e71046a27f41b7884300c60c0c190904501720e8c2268851101a31dc5e4817a846b098c36091250e3a31dc74991fe82df2a4c0df834d023e28fa086c3830bd209d44f18c5915261b044c2894512420c141cb822d00aa1dac67e8cff06223f241f98a3f17320d344e382631d1605bc0248aa7109208d44fe836f04fa018c1618321012604341d14235a24a1c744628e931bea374a0b7c3971d16098c0a6823513fa09f403182c30642) (q (ReplayFast.packedGroup 6 0x136c2c18517034237a20f6c78d06aa389c13c8d4916f20d0403c80f10ad612d44b587691566087435e816708d60a643a784d4834301c40d080c11d9a3db20d0ca71062601e20adc9e5061a26ac41888511af905160008a08821b1de43bd81448133179c354809881ff17946b840ef800203bc86880010eb6285a077d0d1152903a65298adf150d039e16789a881bf42c41c380fe81b32fdc50640cb8c863baa000c785000102d62f28d0a80df209422c406d823640fa000c78100de28540778a5114f6000439b84b701b203a43c18a9700da3d9c376844716d22ac408683550f0e3ce4073876113c628ac1f183f907fe1a141918f6121ee28fc0f691cb08fd01b6074806f14f6000439b84b701960364077804b016a02bc07f83890f6a13dc0368f6b01be056c2f38ce5083218220adc3891ed61afc05787b507c62a343c38a2b142a03bc5288737096e2a140d0815b135209fc79b8f75057a278c0ce82c5064601f458f861a834312dc05787b507c629ec0778a510f062a5c51f89af0942153c44340b5809628540778a510e6e27f405a87b5015626a43c38f37145620fc4f140b5942a27f405a806d009603bc5288737096e1e1c515835703423fcc67289e302b638ac4d441a193fa285439b878714560d5c1f180b5151a012c3c18a9701de294425b8a8503421afc30b88c510ea11fc51f815b13523cdc88341a1809612dc0d08f6a83df21440388b1a816b012c3c18a9701de294425b90b10dce17ac09f8d9b016a1ed42a785f107c60ff40688a3f110a11fa074ca93107201be53d80010196036403783811ec603bc52884b7060e1e1c51580e90916123c2a2854d0f6a153c56d8093015a26a491d830f17b2278a074c04b210e03a2037ca7b00021cdc25b80cb01b21e0c0ec806e82231ddc63f406f860e2a4c54280ef14a21cdc25b8a970d1a01bc3da811103de2a348bc8f89147d04460498787145603bc52884b7070a2bac07980ab0d7e15342a38b79135210e43b289e306362ddc0f687ed119219ca037ca97060e2a4c0778a5100de2a34088917907f228fa037c4b707fe01ba0f7c4b7130506965718a0c834348746cd415b81563ca206fc6751d0d01be48f804a80030364077800100de29ec0d0873521621b9c2f580df088e35d40d28689152e05b431d83e307f628fc223868903da0d5450a80ef14a21e1c05a810d0ec228ac23f89e3116e21bc19180e71075037e000806f01b203bc0d08a7b019617ac0ad8a2b01fe27f4858804b027604d41aa86e70e6a285453080ef14a21e0c06f8a970872111405a81f303de278a0f9c5bf1dee228490f8ab3023a01c4042844a83df27f451585eb14c244541918e9b03de0eec0f940b5816a2a120f9c32317320a241458b450bd626144a289211b6e237c4e3818106521f043ce81ad0f661f6a0f7c82f109e344c6e7819d138e18cc829863a83bf2d145cc823d097d069622385eb161a36443d5416f80e235720adc37b216104a63658cec821b1bb43c38447083e44d413f8053021a1c941238ab10a9a1a143b29111023f059c14f410d888e1bb402991710d122b6c0b38649116d03fe8ab90b081d7068c0e540dfa22e22842a640b58d4e23b44da87a080df00041f2806f070a037a037c001016a1c7c390872300de1bb46bb8ab104523422037c06f0001037e065804a816b037c000406f81960de2000c78701de032c0008739016a068406c8f630f0647f41c0806f13c60444242848b0d7e2a5c13e8a5114c22a345158a7b0a5a03ac57b87250da203c429c8b6703be1da41de89b5208a182c1e98165147e0b0c1f684a101263ae2075ca9707022a345498a6114f62614490863d150a07bc204868d198a096c11789c70e1622243f8882711b638e463b89a915960b8c0ce884281d33d8c3c186f88167114c668406f9a9205b4059400180021e0c54b4001816a03bc0d089fd145600041629115059a278c4e3802d84f20d0482b400181b2032c05a80ef03421bfc088847114c22a344fe8a2b152629ec4c28945124200b44178891117e23640869125138e00044f1834104f201bc07e818921c100065498a8d14f603bc528810d01b2032c37f811108e228ac4c2894512420004446882b1bfe01be36081f30da63a4c55387090d1e1f0a000c4711ce2043436081fd000100b623880ef03422a345308b91168a00b4074889511322f6c57787ad114e0c1451580ef14a229ec4a2892100de1b4c2c8814d06c23f0c0ad40e9951a29ec086806f93c61b0451580ef14a229ec4c28945124203a44198ce915de07cc6c286d3113e1f4455388651bea01bc79084be81d3278c51580ef14a229ec4c28945124203640378a8501d20d5400080fd0aba2d9c260884500e22b6c0cc8f5a80031b047e782a90002227c0d28e3118ee236c0f940e981de29445bc812901e21dcc5b382ff0a722112037c34104f21b044c2894512421a3414285f7138e05e47ad829900e20bbc26089a90aba055440b88db02dd00b65a28471151a1b045158a6101de294453d8985128a24840168895113233a4577883703e6327c3698c15124a03a4553402d94c203bc5288b4514f639c42388a8d0d8206841828a2b130a251449080d90a5a043403785f101d6271c08f824b147e03fc1aa802d106633a457781f302de1b4c749868f056900b65cc8b450d82) (ReplayFast.packedGroup 6 0x2c5a046c3d907a23f445a48e3700823b6c3c085030966023426b87650ec230442148ea488172a645168a7d13ca27fc50b8e27189e2e141c543d987b20f921f7c78d0cb2198c326842320ce0fbc05683e487df1e3c3c8878109661cc4205857b1fb6332c1de83e5010e024c020846b08820fbc54c8a7d150e29045478a95094240043468ffa8883322c4de43ef87de110425343ef872a20cc4188aef11f20fbc2c18b4907c6185c87d4441872a124c27e846f0942236c46b8871167e0fbc2c18e3b1691102e3c0878f0f22140c2598731088213e427980930156160c225840b072a0fbc47c88fb106233a424984a709fa11be2378a2313b6120c4fa44fd93b2288424189f2894f18ac51489e10f9627ea237c46f188d124e4e88a1913d6120e1b187ca88df1f4c34687c70c521f2c513440b953229f45438a4108162a3a225c03b1566112c228c1cf06fd112e01d8ab30b821224608440b89422a54800868d0e12236c47085a918ee22ac2fa8617077a102c2a78fda888300fc3c0878f0a060f8c02c8ec91fb60dfc3b08c1108722a6453e8a8714822a3c54a84a12002306221cc7530eaa29aa214c28115d9108e2118fdb0af6140c33183bb0e9a12cc398802320a9108e326874d0cc60f941ec842304ee10a42bd8765232510a6398850309661e043c886590cc61d3432683e5015e10a427982770f1e332c04584391dee464c020443988d6073c42285c11a5e015468e44299d92100c2be846b00aa34bc4228390884712cc28186590cc6107c26b857d07b5107e046803d07b5106674e856b1cc90f9628184b30e623b4c5c543d98162014c0a0840316910eee259909683fb07f454d43b98d2e40320fec78d081203a45438a9903fa16a4529887109420ee420b8a8f163200542d4817902fe06044e48ed713fe17d441287d71312248c34584bf0a9e37d43b487bb064240d400c43b994a61f5c309865d180229c21d7c3210fae16a426184bf050e153c61a8e14875b3dfc538432b815a442a144c86d17ae3dfa05ec43f13fd020e395827b13ca09fc4ff8a1707aa2a1c1de84090976145c1d686630c962724547817f0592068c2fc8841017a323445d801b105e20ac3dd82ad05120a343ef806b0656020a1d6c5170e5609ec4f2827f142e1e3c3a887910f1a29f41628a2d1c4e2a64191838b10a2209414580711d3a36e21c5ca2d064639b4355853313550e0e4128bf314a50dee19682d5182e0a4403e8a531ede11644ff41c98976146c7798b7a817b22c445d8ac3102620ac15681c9017a0a320a8c55502a10de65248a670aa229ca1b7c75514d90d364ed8a67212629ca194c42317050c6e37b882d08e90c6677f80890eca3bdc18ac3d109b90c462f5830f8c9a14f2186c78106131d5454c4307878e3002182c3c717222d1470a883d09850bfe2618a5285fb01045b38d2a856b16f400085c284af095c1ac8e28854305e42fc4275811609ec80d803d1ded09be045803d1dee1d3c14d42658cae145c7cc425381160bcc28d901901c9092e16681a3160231fa123c5c514c636c466f422991122d1459788a5082e429c2eb421b94a603a4114821b14e108a654c8397139203a452085c5026e35d42588229047a153c1ee9246847b2224117c4bf14a508a62f5872f19d23d5c35f921f114216fa10dc9c914822a1c54c821b0aa2128425f906111122d1454d8a6319d22cbc45287311eae11fc6fe8c7d0d7e0f8c4d585830a1e0fac27986690e4a1a0c0b68f92843729f43c78a9a83db030475b865c81830b9417b80c100f2389c51682f113ca27fc52982f91356285c191898b03da298a060c2f105ca27fc17c82f7058a29c406081fd8f1e29f20f6c9e513fe28b44d58a530e6201e450b832317e620845618c4f01262e5424140c193ca28b44d58a53128e248c2e281550aa2426c8b28def111a2d143c6858b10561eb44528a991bfe097c60b925a800717143cd8a2d02aa17144ff809d09be0b3c001856b096a145c73e837f1d3a2a1c1de83d100e2411406087690fda1a2c7d2404f809e024c4f28a170f2228b419189ab0b8a1974529915f1732213c3c68483145a0b540aa8a991c160eac1aa8263057206cc4e4404f93ca285c3c88a2d064626ac16a815503da294c2b584b50f1a2a640278e7d148212840fe81a10e66086c26d899b00e2160c0608e530ba9086e1de827f0e5617942f38a8f1f522a520feca5314c62dec3988fdb0ea232fc894404f93ca285c3c88a2d064607b4529878d096a15ac0278a6316f61cc47ed8ccb0ea24644330812f0cc6239c68b8caa809f279450b8a2d064626ac16a8155213228b44f28a17064607b452984b50ad6013c74e8f3d0a2e04bc731821a809f279450b8a2d0646068439981ed14a615ac25a8e9d1e7a1da428b804f192107b651689ab0e32457a0d0c9ff142e279426f832306ae056a082c9ff145a26ac1678155013a26244a389230f1a2a640f681a1142e30f4293843f105e20d441880710b1a16445c887f310b622ac42880c509d2097c82c83a50fa22a9c4e48321020a1ef417883ad003a0a84813840d02f2065c2fd8a8683431e3454c89ab02aa0d0403c856b0ed206840f982f10e9e272474e905900e221443f780c083e709e414d8fe90116089c02041a180f20d042b58769096a1e344d584df08c611ac356854509aa)))) (q (q (ReplayFast.packedGroup 6 0x22428a85ae825b40948a1411d870e0e240f8804a81f7196c5d8403f8f023bfc309806d007e1c8474b880103520bb409680fb0af6133482840fb85da1c844008021096a01b43b4874d1566022c45e805301f6058408e41a99d2e3bfc036829b0f22022c2669205025b184c29a842d072a45fc47c81d3106231dc91a923315ca04b461e90d6807f01b40d4803f00a64444139403f8c2606a40458467007e12bc77f9063031a101c01082990e9a10d2139c1a90116119c77f806d00aa418c010818d05320bb413986250ad6134c6d8842504561d1c65a44258c261a2c35784250a6a186469a84ec8c4b184c3b48f030e9a1a2c3578db1084a14d430c8d5b09d914d67958a9889db184c216839511f223ec0e9883119d21c2491a44678af601043b4846b09a906a614f84d7031a15ea047c1550a6901b63c6862504f20d0403688450352119c276829b0cc2023a339c75513e113b623381a9055e01b4422878d0f021e44312827906820b7c276829f207e198691d8d65162d18a63b887550d8e29b2276c2790682059c6a4831d07b20edc0b5813b007a2c5c1c9868900aa1122233c06d108a1a9c0d482af04df1e04134c43914e21d6454a41a980da21141a081a916ce1ae404581f31eb61d3c30384dc835313b403688450f1a1984339816d035209a410186bc84d31894235846706fe09bc0108f790c5106a613488450d161e343c087910f1e189433c86bd08d63f6c1bf84d504de36c439287210c521d342918dcb1bd243f41ca917f03521c1c5ef467995661ab404588f48ce709e41a0874f18d51986276806d108a1e343c087910f1e09e41a08d49063a04ec330829b03e63f2c23584b506fe1d146c4466184f20c7409d82df1fc21d343a7874707b20e4c85f805522a218e439284b3096a18cc67c8fcb1f5a137231cc4d509ae11ac31c44ed80da2114345878d0f021e443c7862504f20d0401f803b0d5e087435d87a303e6352418e83b704d2008416f874d0e9e1d1c0798edb096a0dfc1c9872b07b601542f688bd08ca10945c583e30b0618644ff8a99139213b4547406d8f0209e41a086431f3a01b40fb857a80db059c03646498002190e2b580788c4b09e41a082f305360a647eb82af010a059c1dbc27906820eda134c7910f0228b413486248c5309e41a082990536059c04583b7a0963522137c34120c509a63c8878f0f0228b43c686290ad6211434584b504f21924321826f0a2e2acc1db82688c8715ac42287910f0228b43218e9c8c9315ac42287910f0228b4665864381162acc89b463d8a060ff43258ccd0c5736bc2324629855e18963aa8a1e8c371544787432998ce386c6fe41d587d6143c08986b1015a075419484f48b971a9c2f38e768b93190c2f286368b8715446f745bd914e1f5c84d45b58b0a32e22d9c72f0c8a37da2d7c57509ad14be28885751c9110f621e852e8b4700ec0fd8ad4841b2cd41b183a50752083412f84a10baa36b42eb459187da39ac5d9458d88d2332a2a6c4b322c1085e0b3821703c1150e1fe8d4c890b119424284348a831cec2788141100d0f3652089d1143212ec2e28997079a01e451985510a7f1624786407b80f61302072c50305e6094c04480e101ca1e4478c411385e609dc6508127026a044a29cc64d04ee17b429e453589420f1c6ea85d68a63008421b452b8e461c840458fd48a4f11a414f811b09a6160221fc9ff14c626ac516843f142d148e3998bbe89fb29c453e8a631b621fe47bf44a78e660b946c0449392da00044c4448d8eaa27fa241c28912e511ee13184a1002e05542eb88a7115220344388ce918ca105430a8f54864f229c5ed8c60852b0c9c14a446f9c6e1a020e0c8590381112e25a8b0a88831c940dc8dca8847364c68e81b9195d107e39281ad1b950fde3fa80c4876f09e48674095802e05543f78871018a10546fe83f7012a0edc43543ef9dba29f21ecc31d062e04ec7a5438f9c4e08148d1438b93e20d8c50f42a9840a0aa2107c705018d078e02980b0832b218c43387cd006611ec10740ff93e616244f840838a061cc41f7875104d62d0c1728083166603fc0ca857d0a0612cc1ed9096832b03fc1f7826b0a061cc43a882e501062ccc5a18fdb083e332a07fc3ef04d61e0428187310ea20b943c780831666008c5a187910f1a12cc0ca81e317164314246818b0bca12cc239860b1b6a1aec20c80ff0b8241bc028827083c702c40c581e3035a014423986fb2141020e281873107de1d44172826b010606541ea83d8832b0fbc7ed857b0ec20652041c5030e620fbc5a1826b0966020c84b408d86463824605408387de09ac398850316861d4417283d90f020b143c7878d07a202345928b8b07c60fe41c585c1071e04f4041841d1d49020e1ec8731164a0fe43c08b8b0f1e0f8c1c585c1027a0e3c1e88791010610768228d4281072e2c2c183d90e622c941f1842309661cc42f780828717160c1ec83d10f1e1e443c0850309661cc474e84190b6201c472e8db5083a108c54c8a2d14fa279450b8e27064638241c54423885a23e463b875714262ecc507441d850241148f481db07250236281873107de1d441728b4304d602342b58fd11cf502361f7826b0e62140c5a1875105ca0f643c8878d09663f445a4841d011a00ec2bf8ccb1f7602c4028827120de15fc3b4872b0bde) (q (ReplayFast.packedGroup 6 0xc6a279c6ed11e50f3688983ff189909a625b809904d1045608a8a5281630f3451740998e621e342f386a70d4618fc04c865d01621e043c8874b0f1e01642138039227e39540b3837b0d06112437e803d08c2014412880f70c4e48c201cc6a70b9602ec01c8bcf1a3e396202cc6a70bce01647678680884f13cc27c81410b761704244868081630264351874d1c01026635186a70e621e3428184b3178e1e0405883bb11e20262058c63f0bce0f9413f817301621a1c3418051084d1a8e398847319ca12cc0b48bc68d27196411f8693010619743518ce50c211a8e11f80830d6219746d94693810608fc32e87910cb209ac3c786930bce1e0469880830cba01b435187810eb210e453846b18f02000a351ca2714ee269453589df0aa23c342c4878115291a4e041823f0cba19640c58473162a0da43c084390d2508fe351823e877f161c1df46a387fa020c8564695941228144c9909b13990e1e1c38a4486eb3f4427c40bd942e26ac05e8a2c869b0dd41a68a48820304044f24611a0ca28443ae8a6a89db142c32583fd0c22124427646358f1e282a1adc27906823d6c18e810b076d0c961ac835b064a41fa315c5eb1fdd189679288dd1ead11968018f5684cb20344388ce904c9078e315846503c613d2065c5e5032e032c5b38763228d18060a182b48b5b02142d645b184c6092a2d6c2dd0535149e29387688a7348ec14d44fd89220ad2277c4ef0bce0abc224848b193913be2f38e7489a3193413544858bda372a231c60109b510fe2f88671230e179c30483d7085615ac74e86e11cb110ae2f386090c1639d40b384239f46122c341441d85a62d6a0eac27705ce049c3588bbb03a9102e13c831c86f71c941b6c68309161a1a194c6e91af10c6e39284b705571a0c3448463089109c628d82f30112038210dcf57145902d62a88a71097627942a7821b096e1cbc32682f11686000c29c8a4100461284138854720d248ec1f1827b053a05e405a8a4109762a1c074842b081d09c62d685b109de1a8c486804a84371714120821a848f000c292424185be430c03684d108464a0211ec05300aa0e4210dca6300da171412340cd93ca1cbc25d86ff0b8a086c52080030c96108428583fd0042033424286308437279425d86ff145a1024250824107d6193431f89c9150e03a411e8ae719d2300c5b98a950d16086a120c4a1081212ec51680231356340c45388a5115220344388ce9048203a45f2424193ca1cbc51686ff0c7e179413289c901960bc40cb86bb03d60904138426584c62dcc3458328848f10fc0828db0807f2a6453e800314822a3c01f8a530263197412381158aa229c201fca630006290454783ed153229f425082f91312251c491851b007e1d443028a87022a0dfc5388db109fa3dfc0a6815319fa224444a86cb0d922e445978aa7054a34fc3e14115951e0fb41de840f10de21b45c88bd702623df4538403f8a36298c5208a8f07da2a6453e84a10e3e1c8401f83bd081e21b458e8bd71b0a3df454a8a710ad63a743a180871566013e329845f122204ba01fca7d14c60dfc26a8a711b62153c31240038cc61e3c0278a5301063dbc28b878d0f220aac47387510e42000c00f811500a622f2001c04f14a60aac473803f13ca1e44516878d15323dbc4ff808314c61e3c53e89ab04ca000c0d042ab807e27940278a531ede27fc28b8791145a0b1c3c68a990106298c3c78a7d05f21d1c4d5809d081609941bf8e9d07a201c472e831b06aa1072132ca7d02aa298c04e82c7128e248c5388db11e8632e4448889917b615545cc88370f5a229c76c8c1506f64502027c03f13ca1e3c53e84bb009e0b9417c82f7018227fc4d58a2d0a1601f4531831b013a0e3c34d82af1b61013e25d803f0f1e29f4132865d00f217fc027426586d200fc3c78db1055604de3c88a2c807f0bc41b4878f0f1a04dc52988e710023dbc28b8265151e1c84391803f0eca2e1c77b41378f1e29f43c882f106d2298c03684bb06da36c409b85ff032604121b6c2f109761e440368a1706da12ec30dc65d1b710aae25d83970c6a1974538836914c627943c78a7d0aa21a54299873313fe0b1c352809309ce224444c8bdb0eb220dc4538a95055617441cd861a8d4b148400f910a8d2b29c453e85510976459231ac4bb0bfe1e3c53e836d22ca15445388079009d0db62ff836900da10fc0c9c78d08421cbc3318277210242140d98d1b027e064c1c88f6504a20db431a44fb955e13ea349c74f01811a4634b8229097d1a3e34b822886130c245364393863a0c5c09d83928cfb118471b46798eaa28b230dc989128e0b1c5a284c11732077c22c8a8702f2196423944c5869a13141e6434d93420d3451144c5898a278430d89d6898b0f1c33c84c5143e186c51446799e1e269a262c07d02aa3c2c262466193ae287c5328f0d133918967928cb117e9186653e8a2d1a062a62306ca8f145a27fc4e48d19142d15de1018ad88a8341ec02886a28a6b1c94294c3d50c1913b6862854122dd119e2b99074885b182c304819907ae0102212c08b0aee135a1c4c8dd0e1d0e1e2c48a4686eb2a1c539858914cd0a661ba831684e709ec82b41f189ba136c25985288123298c0488acf1b39043e5b484470b5a12dc2a2810f156635d20d4c4b50e623f6c665872b025e4654863854a82c3) (ReplayFast.packedGroup 6 0x45442f48bb08c231b1c30846e58a86282a1a9c5031a89074e3c081d283d70ef41dd41d38f1a285c50985dd1412283c36381d30e660d4c25a8d170245074e1a9878f14161e445008a0f13ce074c0f582b381060acc4c945dd8eaa285a1a9c65d0f021772110c51b0ea107ae32e83ef0f22073e28d856d05f2048c276856b06fe3a748c88ab304d20d4c0e7822108e607ac00f812e87df0fbc32e46e38e66324c091461185a636aa2eecdb3142d15862f580ef81de184224ec7cd113a15820a2c145142d05ce1e3869904c22f9446c8c4481b3282406c8a150f1e282c50689cd1406127470a81810a9e242c4ac855b02e512762a78a0d1216256434b86990f1e282c0b9cdf50f7605ca06dc49d082d03662a78a0901b612ec37f80d90d160f7413785438f1e285206cc0d9140505ce5018a0d078e323c3c88a0301b628341e387690bf20c844e684bb0cba1cbc2f58a01140612840008a17141a0f1c4858959125e310c0bf864d083e1cac1868173071e1a0c70586bf00323c6c252426fa3de491c01e844504dd05f634c817d1c29141e285873116fa0084642864b07fa148c0f185430bba12cc283433983220ce2370c5830b1e3794503414b8b2a052a369c6990d2e1c0c60984530f9d1b461318c1308a602cc3e683b916e514262848e1c841f083c26046c5a3b62b1a01fc78d007d064e7b7819281ff0b1c07f46538002194a046c2c701190aa615182a883db00040f64419896a1062220c4b70881107e25b841e8c4309fc310456d896a15b2138d1af04e116b613b85ac825b12d409646c1896a430a35dc6e718e511ee16c847a8c870fe428684f483ff08f41c8825103fd18762a8861c8c471d5c504404f809e269a1dbcbf514650dbe37786ed021a012a186c73d1a2d0136311804c82673eec2bb404d80961ba40264119823215ec2b58219076d01e638f87272011013e3c08a9900f2013c1b74113815a0b9c5c181132215013e28d8133061a29b425a856d009e073c5598122809f146c1868a6d096a15b400081330c8601e4091856b156617bc027464788be24422b6c0870ada135a138c57d0af61abc60881f906f61122099c51b06fe191a05bc2f30a362e0c6538271026602dc072c4b301c91ad604491588cf30b246f5425d85a61c74411825c8c8701e4321865d0c8f0c3453646438a421e0454c875514da0dfc27683d12415177e04384dc8b770d446c340798f0216ec03c45bd99ca048a2ddc781153216ec397875514da22b409145bb8f0243ba278c2bd01c6038487f808702bd13b628d81230ad60c2674e8087240901e654c91bb00f20c221ffc64b0bda0e52072c2f30a1e3fb407285df194d0cd639782e7015a0cd43948904866b143c70e8aa309da143c55183ff1c3a050c13f833489db13c442544c582861732258c64b21210dbe32e836e891b1cc432e83af0246043c0dd804a8873022478843ef85e212d440d851b01123fb4391912b18f60a721dfc51b05f23ada1d7c4b70a1e02ac7bd439589da2e8a1c3c2e51d6d0de673990cd22710d365168a7d1b8e2722195c99314160c9e4f382b39f2e281a14bc72f1fc909be2588da100a61c5a134c117044a0a5c1a9412384de0004752878d00da0abc32184bb096a1e443c78ab9070e0acc281851b0e96145c13483270ea62a645bd8a8f1bd229042c181230a8a266c345812f12be191a193ca91152a29745448a3b1bae0e542c783139d820e72159c26f00023a943218791070e01b46f6878f15720abc25a878d09aa3a741de90b500e203c40798e5d02be0c4c193808305f23adc01f87531522297454485911476354c15980b6864f37b41938a81138605fc2fc82d31be10c9e6f6875313922a6454382d30d1a05fc6f885f486270f5c5b3904684d309bc0008ea506260aba132c3270ba900e625984b70f0234c425b826501621e443c087310e4a12cc28782690dfe0cac1bc834d0b8a0ebc3aa848d0eb227245479139152a098c01c8203227e1ad472a86bf02f2092a1d7c9d714e229a44dd89f1071630bc3638af286f319e450f41bd849a06f2195c32b0c7e32fc58a8ce5058a059467882590c6e1afc37d83e3045a0de454c89e5022a27244ff8a5314e229044918947131228b413184a1121222244138853115239c4721871d18260efc63e438797de289a1bcc63f19ca10e2195c32b1a660d36195834d1432287c5148a230aa21624787434d865617141a6854f0aa20de45368a3313ae26ec1c583c7185e05fc1318b9b06420ebc3b488db11a10d361a6875514cd0d361c3834d1bc10e1e3aa89ba869b3c243aa8a328657279408a89c914a603a47838a8684d302c4394873105ce09a43108b8284cb1e3c13242698a1e12cc173832a84cb12dc55b40ff86c62e6a058c7910f1a1e3c3c084b3096e1c9405889cf13c2263c4eb89d913a627444f284a10aa213146818693114e22a413289ac81631e343c78781096612dc1f780b10b7609a41a683871a6613141e38a6d122a24e44b68a1f133a128416a815500fa130c4468b450fea1eb44528b771cde08342ea80931412247407f45bb94a629c44d581150b7a18621c3c0b10fee0d342dd8a1b13320e1c4db8beb149d16ee262899d16a226ea262c5510b121312134c78104d10fbe3c7878107dd0c6e53e8a5314e2170c4d5430f8e521c9418741ff83fe))) (q (ReplayFast.packedGroup 6 0x48c2f5878d142626c413182c7050625645068c4301fe18b419683bd07921f1416087bd0ade1d8400d82f5039a3e34638880882bf074c397875105f20a0c3c68195021302542de40e1914a3e3a04ac09503a61e44500872f0f1e1e0450b810913ce1d4c1878d17142102560708993012a27343c88a0105aa00840d489e70f1a284c3c7815e8353074c0d48901141106a63c085dc81c302540e983bf0a36038417383351d02239c65f8791032b27345018a13140e26c406c81d314020b4c131878f0f02282c50b84a10b1e43642e785eb114e22a44068ce905620f0c622819d0d7e1a2c7628e4081c31e443798a010a36074c86685eb01c218fc23986a7085639d4304856b0ada191a070c9e703a60efc4d8878d1426098c04a89cd18860e9c07f409583a6038404a83bf084202da04ac543012a0bb450082f11fc20b1407089e70e06057e4c98a0b02aa26c406c81d30dfe098c0a28a070c7a280c00b8d03114e22bc3f7880d0f5a03141538c64828b3e5c2da8144812b074c3c78a0b132603844f3809513620a5c2818a0702be0424184415f81b200043c58a090b6a280204ac78f13261e0407081d311ce280c3c68a130f22285c4f382d1141612840e98613121624bc500838f1f2e41641ce809510a103860e9819501c2133c47e40e183a603840ca82b305be239c65f81030b1a0f6a070c2df11ce09dc1df851b01123bfc5c180e104a6329c05483b50f1e057a0cac2df032a146c04484dd03521362159c50302070b7c13b872f020506560e982df032a23f40d4c277099a1d9414d419585be09dc3978fdb020706e415d8fbd164503662a187031416036450281d30e5e1e0450b8103032a154c50484b5024606a468b89e68353282c3c08a17020606542a98a0901b22814159876309da264c09186a703a617ac3c88a010a9e04247cb89b1140e0ccc0d442b381b228140e9872f14161e0450b8103032a154c50484b5024617ac39587911402116c226854f0ed247bc13f8321139a279c1c781091362098c4ab8861141a067431f8e7d0d46372a084ca171416074c1df82b28207036450281d30e5e15540818109020e282425a8791024628042f5872b04fe09ec4f3838f139a0b1c70483a4832b0654184c7911401065650580d9140a0654501830913260ccc4d88f6f01060c9a199ca0b132605541cb86ff03a61cbc32588e7121624bc0df8263004218f4503858f1f2e279c16f89cd06660f2c24a85d50e22229c35f86c317b628442f58abe8797074c47382df0a2e192c21b83d521b217ac5d784b51b650cce131815511c2238c45587ad0baa225c82c832d07950c260e980d9140a239c16283970ed60efc21082e7136227344f3838f04c60c2419984990d9a2edc67588fa8667074c06c8a05077e26c41318959125e0ccc1d183a7864213b46d9433390a220c478e8755033e1272184c39703a6304c42888311e3a14dc60a819d01262c8450341959416036450281d309420e742068195077e0c2438381d308120f0c3618a110bd612844d88b730d161afc397890b12b224bc2188a0d0c7e0f7c67843099416074c06c8a05032a0efc20684a113622dcc34582630a360e742a7890b12b224bc45787ad06120b9c65f8a0d08621da41b3814d06420e9a0cac40d01b228141ce8a0b08120e5c37f81d30e5e264c01181950c9a020c5038f9713ce0b9447b8753037628420cac4a10812242c4ac892f13620f0c5b980170d9e0ccc45788770e0e10542188195079d0cce16c801704c605543fa88130f5a031c5e6889720620a1c199440d81b228141ce8a0b0942153c4858959125e236c47088e30b5220344388bdb11561eb43838fb5081a264c0aa85d50b06163c5038fdb16920ef471d440d8812282c06c8a0503a60efc28d89b117060c2417383350dc232fc50385d5141a051c65380e3139a310c04982d3039a17e420684ea8613074c06c8a05077e26c428d83970ed6153c4f3838f059a1d5486683a314120c84184439d8812282c366839d0786235c47088ab0d9a164c59f8ee913ce074c7a48b35140e055419a8992891b26c436685930812074c1e18beb11ae264c59f8ee913ce0cd47a48a06873b282c2c984a103a60efc0418993140e05547a4902e81b3153c0e9890b12b224bc25d86e50aa2156c2ae8a090f1a000409187911426285c50082c1140612841ca8a0d01b222c445c8b910b5222ac46c839d140e1c1c2188b350d9a05541e1848d13251c1e2ca8902886312847da836b0e261b3c383439d97ae12842c78f4909c60e742ea84310d9e0534383c7cd07710e5631f8ce485831e4450081d30b8a1e340008a1714261cbc4858959081203d4506823f0172108429985ff139a310c4d882c505ce098c4f380ff06420cb43b487c30d161eec2fb801b0483329445d423f8002285c0e981230bd606c4503858f0b8a192c3c88a010f1a284c25d899306561c144d88241139a1a6c0498c4b10960f8c1aa84e3058241620d8c64b096e0e5207ac1d30c961e4450081230bd61e340008a1714261cbc72c81b11fe60c8407a823f0a660cac382c27f062103d64e6817903a6192c50085eb0002285c4d8826305a603fc4f38873132603d471a88508227143c08947038f1a284a37cc4c100e21be237dc55119c11be617990a501c2051c0498f3f0bad1bce3c08a168de3) (q (ReplayFast.packedGroup 6 0x6960d182c902fe19e4716412593921e44516878d1532098c09180e513ca27fc164850f087e05fc0928095071e23a2092c5eb0a99030e25d878f14fa048c06181250229030e04c8791145a2724398878f0976044c4ff82cd14fa29043c68a990942048c2878b8301861a8c31f8a8f0cba068c02c806d0df2335c30640598d4618fc2f386a70f1a1cc402c8039084d030e25d80e9018612fa092c2af0cba0cdc89c40c38f1a2a643c78a7d0f2228b45208a8702e612ec07489c91312248c4a38889168a33a4452821b069a1a5c07a8a8f1e0e033204cc79101861e3c4e4878d135628b416c8a7d02aa294c52080171312248c4a38a990246128404c8a8701d22fac6fe886f10ee21c45c88b450fea204c3d688db02fa38f418480c7024a319482c821b00d608dc23e8e308187272452089ab002e1e3c53e85030966030c0d2917d1692024c2c18791145a055418487ef114e1e34168ca7d16fe2a620d2c9c9148226ac00b878f14fa0f8c0d283bd05a20f94049841310ee1fd409b830982aa0b6406242d1818612cc47e41a5818612cc47e8503018606941dd88c10a06069425986510611030e06180990245030e25985030e620dd41ed89c9135627fc1688a41002e1e3c22580c30afa3f6a061c3e30966140c53e8a4113561cc41de84690826332c43b8b2f00e21fd445480c3018e024c0aa84f7145a160c3cc8c7d1531112e1f18a7d148226ac2a78fdb19960ef4038841310ee1fd40638155026d0f6e22583db0a9e40aa225c4b30a061cc41bac37516910f6e4e489ab13fe0b4425985031482005c3c78a7d0e620f8c3c68a990942105443b8b2f0fea22a41ed84d900e2030c0498f4709ed10fe543863f087d10e6341868709161122219cda70df9103635f812308de18c2126c31707b20e4c126863287ff423c18b435385e23602122c021064d035e32b83d506a6035c24b409b8136025c554423f847e2f5412288f687d70f2c47043df9b720f7a1d3c3bd074d0f7e0368094823b0474172827f1a450f3e5de899d1672287a1e5c2d9002e055425087f310ea22ac0638dfd1a0601c461b43c385ce0882132ca631b62099211fc72f1dae08fc0d982e517aa1c9c15d821f1ec90c3e140830e876b01b4153425385e6146c1298438875f12d43998d16824f09f4056812700f2080c84786432116122434443a78c7e37021cec61914810cce25687310666048a19bc731066717ac72b41db8666076c2a3854b0912012a199c0f315d10cae3278bd4864f0f5432b8517086e10cc24086f0861f112c15743098e66148c3349261024506662bd834f0af6066480b857b09a611da17ac27905ea15ec2b587610332149c23b42f584f20ce44228b670d72022c295837708c61caa176ce73055e0252118c23118c90b0636587d4856709446bd42b1933a01f452242a78eae025211fc64d175108d613e8f1f0176080c36f908f0096430442541d38e7e16ac4b341a985ba3bf20d2c5030e621d445df82e70775065603e820e821f39cc04a41098e762a9427c40f58d921c0457d833681c325ec15d40d9942a02560e980e113ce04240af8993012a281406c878f141603d4504800102461e4411f8a170bd628048d7862b036209dc5038ca3139903d6505810f012a28140e980e113ce04240af89930a5a03d416282df05ca2734621869500fa2d2a087ca0b0a5a074c07089e70212057c4c9864b0e5e1d443c8850b0f0228046d8810e82bf0b9c2ff410f81ea074c08480e113ce1e3404a8a0501b202e478689cd0a0e040a07ac10901c2279c04a8a0501b2074c43989930f021e3c3c88a171416043c50089cd01ea14fc50440f58f1e074c08480e113ce025450280f5024646bc18641098a86074c07089e70212051618788fc8213280c0a28a0d0f02285c5058109136105163c08a1703a618fc04a8ce52199043e31f82df1fcd04263c68a1301c2279c04a8a0501b2074c1e384a1097e22245a28b2f114a37f47c78993066a281a070c6f30f2228040e980e10c96280c04a8a050f1a284c31f8a0d01b2150c50581730c9a26c44858959125e12340848363059a214446d8f570d9e1b42084c1d301c2192c04a8a05140618fc50683c701b222d2070c791140203844c980d90212281c0a286348213042407082a30f1a074c3c7810f0a160ff40f1802103a21584594410f81c21e3c50581090f0228043c68a13132603645018d03115e1eb445387d7054602545028a17071e1d4c82c8a11136202641788a0d22762732084c0e11326280416782a30f1a284c06c81d30e5e1d443c787811416285c1c781550656142c50180231a06229c45788310f5a41641d489b104aa1d240f440e18f1a284c04a8a0501b2074c39780e1139a0fac1798421140e1d44501851f141612843c08a171f1e43444538ce50fae0692070c79101c2074c3c08a1702120ffc25b8db28213074c3978781142e13443c782830f1a284c04a8a0501b2280c1bc85eb0d4628341e3875514120ebc087880707c6221411a40e18f1e282c3c68a13012a281406c8a0702be148450181090942283483083c7141212fc0008b4501c2285a0afc095140a074c397878f140e280450580b90ea20be43c08a170b1e3f2409185eb02be06542398d370d7e30ac42f41958812074c4858a07012a281406c8781142e282c2c787551412) (ReplayFast.packedGroup 6 0x279404c8a8f0166005c28b8791145a048c54c8263017a0b4c0bf881310563c5446f819d034602544ff8101020b15fc2bd876503f63482080c7330a2e0404190904505220f4403884dc820309f43b486af0336345c39291e6817b12d40d283af13fd02ce04c865d0f1e29f408a8a7114a62a1c54789c900d627940bf80170812262449189470f1a2a64091809b1b7244e408085c30f2228b405982a305ce049c5318db10c5a3f241e480bd18d2332445c832d16b2390c75940bd84c605fc34c83b90f861f8c3dd801b039a202c4048811168a2f5c4558e431eda1f6405240b39392098c54389e502fe2624491894713fe0f840d18b030792071412e880b10222e4445580f518d1026e169813681331e34397806b0f1e048c04c8e731916025204cc1230bd61e443c78a99145a005c325872f00d627945438a7d13921ca404c815f037226ac12c809b012a0c8c28988de8137080c11a8add07fd026604c8729002e048c2f5878f00d61e44325872f1ce60254101824d0ec6411436a80bb0d060f440bb845d0c5e3e3204cc1230bd62a6403589e513921e4451682d3002e192c3978a8702fe1e3c04c83fd0a162e8c0d886370dd20c6c0ce824f1e2a02ac40584f51732131409e88df0c4e025204cca530f221e3c54c806b13ca27245168a87002e102453e89891246251c53180970172057c4ff9139055e29c46d881151f9202643eb88251c8612fc38e8eb2813328b47e489c904c60b4c0bf8923128e21444538c130ba2315c24f849901320cb41cd80b3033e2e3c78a4099939228b413182d31312248c4a38e250d56077c1af880b0f9a05ea04bca99145a279453e89ab012e0abc04a8323070621446ec409794fa36c408a916480d7005c03580990f22025a04cc4210f1a141a04bc01700d61084081806b0f1e005c210809714fa0414531406b84f61e4451680170f1e29f44e4806b013226ac036860d071e20c4428878d20b22a6204cc3df05e61974096808917a23bf204bca631b6201b405e406b80d61e44543801700da048c04a867f012e145c30d4097939228b43c68a9904c601b404a878f14c62a3c00b8a7d1312248c4a38099063212d474b89ab14e2055416c813102a217547308499012e214482c8325112d025e4068bdb18ee3df47b683f1012e026c4a782328263229c4578bdb0f5a3df42cc8f6d04ae453a04cc06d0c360252035c2df0f221e3c036812303aa19fc2598953164632bc05781fe80b3197408a40178f2228b400b89e500d626ac3c78a7d1482016453189c90f1a01b454c812302622a1c5f58db1013203940818104813329044e48a7d153228b45438beb0b063a5c2b580990a8a1a2c097826e82631e34091878f1532005c4f2806d145a01ac4d58059148229f44e485e70d4e020413a8339085a0f2c3a1863f106a344430640818f1a048c54c8a41072a039200bc9c9148201ac4d580170f1e29f414182d70102294c3fb807d0f2228b40aa820f022a19741ca81228103048c4e4806b13560b5c52080170f1e29f4040878d0f221a9c54c8a2d0262055443b87f510261eb40638bcd050e3762098c06b13561e3c53e8a4100b2298c4e48131153212844b9817d1bf904c64e48a4100d626ac00b805914c604c434f83bd082505f61d38a8e8103272403589ab14821e3c543817f010104c61f183ed0b662a3a04cca4114fa272451683eb0699020653e878d0f222a645168bcd17d601be4088e97079501ae3c6878f013227fc03580b713ca2724164851b00b229f45208a631532048c2508791145a098c0378a8f03460fb40408a870bce1a9c098860f000e0ef46d88b3082632724516826302f2059c0e28683101a1afc46d821a8103068c0d28e97118501be3c88a2d02462a643c7809900d602dc4f289c90a3601645318a4114fa17ac21f85f102fe39cc04a808114e204c4140820300de1e942ef8ad480df28b44ff86bf07b2086c190806f11b504c62a7857b0c4a1afc2d140818bd60c3a035ca5300b202644ff80b90f1e29f45208a63139226244918791145a0b343c68a99024612840728395150e03a48308a71055e02541c79139050604942a7855b0aba04c45c88b4502fa0bfc3e287e1010201ac61d8833106233a44288465069904c652089c9145a0b3453e89891246251c417884f10de2364154847f069a3d5c0cf83e90da5049625f888311122d145618b2f114a30ec23f84e118f903960728a5281331e4404c40c3951e19741d640998132294c02c8a410f1e29f43c68a99018603960988a8e81871e3c53e8a41013228b43c68a990942048c17389c9072a030c2a78115055e049434583dd01c904965438a5316e6236c46c81fd060a2792072c26f2271030e04c8a2d0f1a27243c78a7d14822a645298a8701d212fc4448ce9165e3d5c23f86bf07c6313204cc78d0f1e1e445168733078629f4520805914c6272454c81230942098c04c8a8f0cd21a9c1f686e30bce29c47bf8cd5112a1afc5978683081e059c1de8e5481331e3c3c881231706094c399851b05ce016404c8729037213c415d80a92112313420086df162208f204cc5eb0f1e45d408740598132143c0618a530966016419a81571da2387202cc9ff170602640618a5301ca2794259850f0f1e27243c687911532048c51682630ce2049454781a5150e461c351845100b1))))) (q (q (q (ReplayFast.packedGroup 6 0x257416c894904a60cd44b2906112d102de1668090816b013c058c2d301231e444ae408d98922552027c9850c8a260402c81bf00be017402781b71022203c40688ab10a6236c046404f930a19144c0805f00b6013c0ce81cb1022203c40688ab10a6236c02f805d011b1e444ae87810f1e0ea475f8feb0ede000a027c9850c96258432289810bd6016c030804f1022203443a88db082a0f8c72086bf1d7d013e4c2864b0c8a260404080290056010c0228047004e016423c81bf1c42013c13d817901220a7a027c64b12c205e4027895501621ca413c829312b2023410483bd078e25943a584d8811b0c8443b87ad011a017c02e8357074102c632581790c8a2604048874d053902464b08179009e17ac02f805b00ba01840388091041210541e385f307c6259472080b70d7e25243868b3b018d0246038805b00ba21bc43b8b450fea031c4a480891c462592027c05f00b601740308277189232bc591832106aa04fc02783e3082a21dc3d683a107662572046c34912b90206397898480b318fc4c2404f8bd6422431d4049877a0a8201fc0410ae62e1a00bc0f103b5000e3c7801714fa00fc3c68a990246012402783bf070e3adc14b843f1356020c4ff82f70be228b40aa800314821284132837f025e1062027c123002e013c543865917e1013e0278a8f00921e34091803f002e06fc2f880030f22290402c80cd096a0dfc097854523223654588405994c60fb454c8a7d094228b44a3898914e236c40468f7f19fa05340aa88950d961b24108404f802e020c024c78d153200fc53e8017037e294c0f681150092013c3988605150e000c3c88a4101d228b42508ae317ce05cc347404f80b2005c02482f9007e3ada024ca7d002e00fc0f681151356013c6d880810e5e0e1c0488048810326ac0278059802e29f43c68a9901ca000c520404f94fa005c39880810c9a016402740818e6200fc00b80c10ea1013e024878d002e19643318a4103fa229c3c8839c809329f4529878d007e005c4f2829716fa0d4c32e80e9022a12fc3c88b45114a0e7201fc78d0e9e01243978017024606ec01f8517148229f454c84a10a3626ac3c88a2d0102279416a81550c9a008c25d8b7b0a0623dc83d89ff033a027413282ad034220d420291fb1156013a040c0170092193401f85170a36008c1788cac80931e4401f851b135602044f280490f1a048c28184bb16f6145c5208a8f14fa28b40aa83af011b023453e408194fa00fc28d89ab145a05545478517148212ec5bd85030f1a0204046ca711b623dfc65882d0810300fc09187451eed013e2c182d0807f005c001879114fa00fc02788a70fae02042928a53002e1a4c3c680e9153208bc08a80b50cb9020601f804f114e2f6c3eb801713ca0bc45208a5314fa143c531815b0186045425f80cb01d100fe046850f016221444538a63145a29045298a7d002e06fc491894713121e3401f8a9902461cbc32684a10bd6315c53882af083e285c040830d0646081454380e913fe372c1638c0b033a38141d18e9b024a0aa4130855b1066429c7da8b2f082102c65208a7d010207f2046ca41002e149404688a70d2607f2027c9e5148229f405880b90a1e298c0ad8a71022a3c943c6804e82b7005c32e872f0c9a048c20f85eb04f62c2a058c9e5148226ac292833302b629f2046c9ab148229f414180b1011a27fc47e865d02b704543c68618811b26ac529807d14fa28b40aa808d142e1e3415781150739012654789ab13fe29f425d85030a2e07245bd8a411372228c42687eb10da01240ef8a2d02aa302c50b878d02460b442c189771b6101261f689ff13560b2c53e8283002e06fc491894713121e44516815508ea309c60b8f41050e056c1d5835f06c20124553881f0f86099c24d84571a05077e4ff81f50976145c5bd81df148107d64ff89ab0596197418d41df89be2a3c4d582cb08120fb429289b9104221b4146879900e229f454c84a1081e10541de80bf04ca033479d40078bce001a0eac94512422aa20d2c001127103362b58791034a000400b865d03da0abc50b878d03aa153c1c78565145a26ac5298a99002e29f471580cd048d069600080170cba19340f682af142e06943c681230bd61cbc5298a9903aa27fc543854f0a3e148453e80e91482128425f888311122d145618ce9165e229423f83e30c6e18c40ce86bf0f22175c2fe8a2d073e0aa20eac1230ad6000400b87050cb9069656d8477000215942b581a50bca12b454d41a5936a000436e80171535066e24c85870b9d05f62f3818b000d054673182b50a8904de2c5861c825b1f243e288470f7a07d41984101888a1ab42b78740817b17bc21c40b3844a045c020409b896a1fea035c65700d6048c04bc5e708e61a9c0b3860908461a1a035c06b0f1e0bb2035c3b5002f005c03586570246179c059860b032227243c68a99002e01ac32b81230f2228b413185e70166182c0bc860907a61e3c04c89e509de026c04a842b06462e6c32e838f02be06c404b40b380d61a9c09140998bce195c3538bb080d71e343c88a2d002e02cc28b8a8701322a3c4e4806b13ca05fc54c812304c602f408088bb118e31a42fc868b077a04b404a810513fe31fc0d286bf0835041613e81050ed2135436a83450e4a080c56b837b086504b6035878f1ce504064e48a8700d6) (ReplayFast.packedGroup 6 0x163c046400d801a003c60740618f1e0e5c3f5805b127e0164499864b001a003c49d80611256108416f8927061224a408e806d0325018603089350fd60164499805b127e003c5bb815f124d01863f5805b127e0164499864b0e5e00340078f6f078624a4493878f061224ea02cc053126e01644a380610812003c009878f1276163c04d405980c210240298937001e004c0008789127224ec02c809b89ca22545978dbc813313946968059011b06944a3405380b624fc008800d001e1e343c889431262014c19a84d1125a24a4166823080a71e344a1805b127e014c49c81230bd606c425b879112621e3c49d800d001e249c0aa8dbd10ee1fd406282cf11fa24b2030c78d1285017e2d3850880b7016c4a2405d8e7e0b8c310405b889e24dc008800d0026016c49e8781128e01743c689431756231446387910f1e21d44098837126224ec85c8cfb125224b404182e5126a0da423f893280bb0174495405b80b61e044a3405b80ba24ac02d892900220034009878d0f22250c49886c705a6187c57f8c6480bb1e0403689470eae24ba02dc44f0d2624da02cc5970b0a000c3c4893a80a71e043aa8946809f09ec0484047870a331a022c05100a60ffc1c9404394da1e34537402b8c9a1b9c2f5872f19e500a613e8310803b009c0028dc90039009e02d8985009e2534013802912da1e44091802b12920fbc27681cf208a1d8c88c402b80b225a44c280290f1e25c4058879112ba124c3c689811f2e3fac04c8954805302d43c08984804f2614013895100da016c32e8db3016d009e4c2805b0cba25b44b2878d1302010c0228029008e009c01588e500b225a4027894d00c20a0c02e807d1292017c17c89710162315c37d88a712c22f6c65986a480bb261402d865d12da01644b2896900c2017c4b885511786315a02cc05b130a013c4a68059058a0bc417c89511292020c32e896d01d2030202cc985009e2534041805f12e201644ae805b130a013c4a689650cba25b4046896100ba1a4c4ba408d930a013c1b4894c80bf1e3c4c2405d878e00a4015804f00c215441148ae280b703ac4c2805b011a254202dc9850f1a017c027894d0f1e1e4408089651d6e25744b8898101d60174030805b05aa0b1c4a489550a1e026c4b4410192ba25c4075804f129a261432683bf0106239c4a4896900463e5c11f895480b7013c4a6898500be19343c8895d0f1e25c4075805d00c2016c4b480b10baa229c4578bdb0f5a34b427191f701260f8c1b184fb12a9016e027894d130a016c0238045008600ac02e802700521a4c1b484d108f225844a483c700fa08246f980c680bf03ac027894d130a017c02d805d058a0bc417c82f705ca25444a4895d12aa0d8c1d488510fde20c44ad8969010605d44b240eb816e2612072c7251b9503360cc84db07ae3bdc80b40c3843a18e2058c5850b1e124a04dc58f0baa02664548ce9165e3afc35f804f129a016c03086c30d8e25f44bc81b30e7a17ac31d8ba907c6193c20a8960812306247e6404f930a02dc02780910cba030a048c0c1012225b42498123096a15ac058875712ea256472c85e702024112048c5c50132258402180450052011c013802b009e23943c68981037e03340728949090602444b484b30f22257423d83cb0a9e2154665809b0116481409140e597061e44129409185b20242066c951019a252416b80e4819b02644b08043008a00a402380270056013c47280cd12d20a2479840cd8132258402180450052011c013802b009e23943c6898100b601843c8895d019a10541f1815712aa184405b40cd80ba018443b8b2f102622a406685d512aa160c6f240e58132258402180450052011c013802b009e23943c6898100b601744a4848312d2140c07283e510ee024c1fb4099813202da074c05b00ba25942a88194813306fc3b580b112ea01ac04c81228163010c0228029008e009c015804f11ca1e344c086c71d7e236c40681bf0be202344a880b1036d0236036808c81cb08240f58f30819b010c0228029008e009c015804f11ca017c02d82c901d502d63aa8988809f013c05a40cb99ee0ea2061c75512d903063c78970816f1e044c440b58246261204dc321069221e44ae408d8eae2562027c04f12ba01663c88984809f0e5c0df804f00b225d404085eb0d4e1824239809702ce14b400086830d0e124c36d845f0eae1e6c4ac856505020c2c865408188e617ac3978781012e026c035839480b3013c2f581bf130a1cbc3c8895d00b20b1416982d9059a1e3c3a8895112922554290827712c22e0c3958441018101664c2872f0f22257402c898100be0174040806d0f1e25644b880b5075221e41ae8321011a124a05ac04f0bd6017c02d885110a6203467481cb16be3afa046c06d12b2017c02e8061016a1a2c38988db11c620343d68e21075205e41ab808c816b01b44ac805d00c21da42a78781000616241ae85d31d7a47da040c04f130a1cbc3c8895d00b226042f885eb037e017c0308951036e202c407880d1732214c46d88df10f21c4c75f895906421a2c35f85a30ed218c43408adb0cf901663c68984809f26143c7804f058a0204014802b00860114023802700b211e42f581bf0c8a192c4b08b83016a254403680b712aa09dc39580c10d8212d48d7821504de2acc3b185ac818325c4030896d0f22)) (q (ReplayFast.packedGroup 6 0x1cc45c88bb16b21fcc4158757023a025403689d680e7010c0018a650056291402d8a330a6626743c88a1f017200e4533878d037e2454039806b80d6275a039c6c70ab615740ab82a511f205f400b84990b8e18a436b8367013500663c88a1f008600ac52280b90ab6157400c803914ce29a42a781bf122a12843c080030b221b1c52a8ffd04d61a2c34c81b7133a1da40be83210b522094438847f07ce01ca00cc0430072299c5348791143e00ac52280b90a9e06fc48a866314660f1c3c78a65094215742ad878100061b1c7fe868b0d3206dc3b4817d00c20c842d4882510e21ef423f841707ce0064039c18300e602da015c0c70056267406b865f14da0efc53482f9019e1e0400185910106295204bc4a107da17548108415029a00643de80b08057052c534814501062954063809713e23e5c015414b810629543c68a6d0102031c2c88a33019e3dbc17b89f11f2e287a015c02b000502e63c680b881af016c17c8220817302e45228a6d0f1e020c3c0879114ca29540018a1f01ae267417c83bf019e164453440d7817229147cb89f105ca033c2c887530eae29a453580290129033e02d8a33177a351a05cc78f14ca02e44ce803914ce06fc02d80430a6628cc1e387810f22000c50f80cf14d2134425f8db10f5d033e01c8a6702e612841e386c70d223ff205cc0b913ae01b404a87810eae000a015c02b024502e603e803914ce02e45198d0d168a22943c88a1f0086340c063c78f14c902e63c8807d050602e401c8a67143e0b545fc888d168a20ac3d688a51f02031c3c0878f1b621982063ca1f05aa010c48a878f0d620da4532814b05ca05544f8838b04be175c0f580c0807300e404bc791143d00e601c80818f02000a01cc03900d701b46d940398f1e2994021876b00b6275c04086931376025c0358a3300723d5c47187ad1d0a076404a406b8d26035c03540978086048c3638a690c7e025a040c05b018e29a42f2863f01021afc0918d6d0d4e1032040c0c714d218fc2f2876b0f1e36c452a89d714ca1e341cb805b010207b417c860524a60efc1298ba9154206cc122848f019e1502129c39713e20e2c1638ee910be23e41f18831038e1722122c63f0bca1e345d48aa10366123c15c8ce50ca907b631f85e50f1e29944ce8f9713e209fc29e4081818e29a431f80810245031e3b5878f14aa275c532878d00861b1c06389bb04c618443d389f1146601ac4398244818f010c3638a550ed61e3c6d88a650f1a0e5c2f8805b037e07b44f882e5094e094c4ce80c7114e23e41e786291b6629141aa827d1b7e1a6a063c99d05aa05543eb87ef17b63b045de8a4505623c3460680c70ab63ecc3df425383da27c402186c714aa1dac3c78db114ca21cc51984a1062507b602186c70c261dac3c78db114aa299402d8f971dd2267447c925317b607b2127c7f917e9069e0588805034d093613f8fbe811b0234467869c81af020c3c6878f064e035c0104237811215ec3b28236848f12cc74f423f8312456a11ec277035108de17790a884670e044598ba6846302247ec422f8ec2465c559422b8ed208ac2bd42298f220bea10dc3890ba9085626e84770af5035e06b832684270224177901d228508462be86b707a247ca106c72901210826134860e840b05340a841ff8a3213720fec3d11d45001e25a8007191507d6101914883b729ec53091d30b0a000453741af938e06bc4fe4195896a076a02dc78d000e1cb4001875514da36cc03689d70e6229543978a690f1e3b746d8805b0e661e443638915143e0e2c1638ee910be23e41f883f3106206520f6c3b714d107ae197890683ab1d540014183878e2c642fa8213030504c604d8016804f009c0ea412d804e04b207ac02702610036013800d01e9077e00680270581073e00680270861072e013800d0da1072601382948377003419241b7804e0ee20d8c027001a1b620d2c00d004e08320d0c00d004e3aca0c1c027030506560138fce83270034013836a831b009c362417d804e0034252417b801a009c15b4175804e05ea0adc027153d055e013866a813f0034013809e82a300340138fb4824b009c2af411d804e38e208ac027001a0e62087c027001a3412080c027202103ae0068027129503a6013800d1dc5031601389248183003474940b7801a1e7205ac00d004e2a9a058c00d004e1f4204dc027001a1f3204cc0270f51023601387c88067009c0194061804e1f1202cc0270f85005e01387c0800f1e3c397865d000e145c03081230e5a000c153872f0cba005c02c40618e4215a45c3400782460184353800703221cc4397865d00c21c84353871f011a40947b48151088a05f4020872d021e47ec07886010c4d023603086a7031e001a030c72f0cba1c8438f878d024615ac3a2837f025e194c2a586af0c71016e3968003054e1cb4001873300b619cc00bc3450e461c84324801680b71ccc396800300b619cc3c6872f0e421c7c09186491566194a02dc7330e5a000c39786730cba048c2228059880a0102029c0bb08c202f2026c5731d4d004e32785eb009900460c682ea801f1d4c535400d928a1e3c49d800d17ae014c0468936801b00343c88930801b1fac02c893300a624dc02d893f0022003c0098061125a1e3c49d800d124e108449582c7055a20d442d8098811b003c00984eb1eda) (q (ReplayFast.packedGroup 6 0x9e003802681a3001c06841ed800e26320f5c0070a09075e00381d683d3001c88a41e7800e44f20f2c00721cd00de003803683c7001c74541d5800e23ba0e8c0070601073e00383028373001c4e341a5800e29ea0cac007124106460038a2a8307001c3cd417d800e2a4a0bdc00713f905ce0038a9682d3001c51f415f800e29820acc00714a1055e00389e28297001c4d44145800e19b20a1c0071519050600386648277001c5424135800e19ba096c0070ccd04ae1fc850d19b5049e26b84db0a023eb2091c5b90efa3582073c00713fa039c515411986820bd2089c001001d02160a98204810302142dd400781020a9c09181190f02001c08940958bde025208ec33f03e504663c082af02270754007410b82a20b1c1d5825f065a04c2001c003153504260bc8e54820b39842e88017020e3092066c4db019a0f5c30391ee820717bc66040ff84f21ce416e83810b5a2e9c7c182bc81c7022489540e186760dc206bc65b05f9033e101837a80531a9c014819123de0f5c72a40cb82163d6a063c2dd0461031601e8515010e23d205cc2dd16f202de91d8f5a8167028406240a9887a1d7a04ac28123cd008605b86410bca00841ea8bad02d23a3432085e5004211b45d88b6707aa0cf42bd84db0d4e1ae428c9083175a022c0b481670166397418e837880430f5401082150c82179425a8bb10a2e1a9c537875915250086390853507aa19045d681651b4a223c39485e51762132405480950042021c06486a922261952010c7290c8217945d885350e420f545d680b902ca369426480a9012a031c4478021086e1bc43c78797060502a61ea86b30e2a021c298409589921c8429a83d50c822eb405c81670e5217945d880950d7202a40108e5d1d06032c18f8d3a8197132429a83d50c822eb40b28da5111e17945d885cd019610dc04a8020819704d409d82b302ce2f4c38a84af01660c7408687970719031e32085e50e7a02f60dc80e081730f540c88bac816f17a429440a98452239a004c4d709aa021c1eb85e91221001600280090399027e78a8b8d1f8d02565b380870429023e0ac80a901c5020e0bf843a80e71b9c1e690b080df1544047406d835607d202dc4a30066220201ac1430069014e2598d16808700042f586e70c6618c41fd816d055500360b98b450d2e2294006403986921e1c3cb87910f2a09e401c804321ce15ec0fd8d6b06b60ec408c8b6c808709e4559834701160ec47ad81671a9100ae3c3879100560cec76f80398ad648140788281032900ae0158791230100ae3c88787153500a62be857b0ad607e405e401983ce087c0f4400f94de1e040638003001e26ec01c8a67003229140918db30f22010c3c6806d143e275c0bf802b14d2448c36389f1167a09f43458053133a00a45198bbd00de04141de83d10bf241144588769167e15ec31483551ad5014e02d806d0f1a146c1e18669020a0f4482287690996322a015cdb30246003c01c8073005615ec3b081fb00a501ce13e806d0bd608d435781b9040633d2037c019148a171474b91750bde048a014c2630b8a2fac0378c668033000c00c80290a9e00aa035c09b036e2dca015c0430072003c4f889bb14ce24546d9806d0f22275c50f838b02fe0b2413180ff06420cb43b4868b0bee22c445d8b91167e2b0c3d688d9176e3c9c0e540298006010c01c800f003227c453389bb122a36cc6dc806d0f22275c50f817f059237bc784826302fe03fc197832d059218b41e4812d10162d1472181a08033000c1da8003008600e4007801914ce12ec4dd891513ae00a45198791143e00ac4ce82b100d612c4534406b84c61b1c20e8b3d0fda213c45f88d90d322ddc6ec905923da1c44095832f018100ae00182e70c461d4c0938a6a805312ec2e2800f137600e4533840912c626743c88112803312ec001805b14aa006451980430b221d4c5348a6b0bd6188c13e903a803317146d88a55000600643c88a690086003c4dd803914ce245450f806b0d8e3f2404f817a8033000c52a85c51b6212ec01c8a67001e26ec02d864b02be267401482c505c20b7c50f89d71ce60064158817f012a024c021827d00560d54161819d1e2a2d6c405402b801e26ec02d90590ea6213453585eb00e500a60af899d0006003c4dd803914ce016c00c809300861e4450f82d9054e01b413e89d7057e0af40bf819d06aa3c545c09058803317146d8899d14aa1e4450f869b0206275a007c0190f02000c0148705001d00a63c0800300b600a45198533133a1e3c53280190c9a1e4450f878d13e23e5c52a850b06d20ff40848aa503c645bc0a081d10b82124483940298f0200640a28791143e1e3c53280190c9a00a4135899d02aa000c021802b148a02e42ad855d0072299c48a89f107160b3c04185930b2a054406581ce8107000c3c8838b143e1e3c53280190c9a00a4135899d02aa00ac5228043094200e4533805b0ea6175453588a7114617ac4388b3f08fe35543b84029800600ac522878f14ca010c01c8a67078e1e4405c855b003219340df805b14aa36c43a98a6b0bd600a4041806a805300640148db28107128450f891513e20e2c163807311462134410886d034a3d440f24073967e2f5c3b88d5509c500663c78a6914ca00643c0805b146614cc4ce8791143e29940158a45037e00e453389150006) (ReplayFast.packedGroup 6 0x122483c835501fd01e604481a502e605ec123815f00f20c841a08ef70ec60364027816901c609ec06e40e382e61c94390820d037204d443d81430d761b9c0e040dd8226136c56883bd02863dfc7488ce680f302243b581a502e619c409d817b0ed21a2c03c827b0a32084c61684dd037205e41de82630bf622ec5c888130f5a236478a8c1316e631740cf81a3093206c203cc7690112091c0ed81a502e605ec0b484a100f2036413d868b0112091c0af817301c630b477e81b9026a05945b988db1f5a20c426d80e503d501e60b48089048e057c13c807901c6050c65d81b8815f02040d48183034a0644057854f04e205ec089814b0b6a325c2df40af810206a40c180af018f044c05ec75d01b102be1a08845240a1ab408e808b03a206241bb40818f06000c0d486a105620a8203cc73500f21e0c13c80af01c6059409a848480f312cc855402980e6000c014820480e706643c280730bd204640458b6723de1da41eb8208809f0f440ff4023809e064403c8277058a008c04980810d6a037406c8165057e1ce40f94081858a06440a582d9037209cc027819102960b640dc82c500f2008c049827701021c7c5a6408186820364162804f0322052c16c81b9010207ca048c72101cd020613b873901ce019a03cc0c702960b640dc922d032e498c2f4808b1b523bda011c191009e008c03c81b905b2052c35a8089047a14641128ef70af60c5203cc023009e09dc16292290af6020400180910e4201e4045803f00821d540c18211039604c2048c2c5009e008c914857b042609dc0738079011601040fe80bc810348a42bd82770e72039c03c808b008207f4914857b0e72084c05e40798536136c1e88ef68047013c13b8079010206e4048804f00f202040dc8783058a008c09e85e1028220a209ec08103720b1402787390179039e259820d017b06ac12640818f0605cc0b48191009e09dc16281bf05b22e0c09a814b0d6a022411e8081044a04f42bd816b017a057c033814307da039c26e85150f6213a40d281c3112a128440e40e7898e1e1478840798322013c13b82c501ce057c39f84b30e5604fc0dc807905b202b40a5413f809e1cfc16290670046090c1a0823f04ee04fa121c2c504e504fe13481ab1a5e0afc0f0813f04860e4209ec277058a44cc14d82250af6091c0a582d9047e06e2073c0030eaa000c0c882c504ba05d4073808b0112052c16c81b9005a054c3a9817d240a072c77b40e782ea097426f8003009e09dc162829b09ae136c77b812f08d6003c10f813d0bb613f464d8204809f039c0278287850e0642051c59b0145053e0a7815084db05d41368e5d001e099c22f85d884db05d426b84db0bb6117c10f41178d7a01042bd84d7022e1da20d7c5ed22d9061e118821e804b03c46d14007800e1e540128007056e0d2c3b480070f0e000c3aa8007035e0adc132804104da0d2c012818704090ade15b8007004a1e1c3cb81e503cd0ade0038787056e000a12fc1fb22d60dcc12f8f16840308043778682855717ac37482aa856b0ad434042b78eaa096215ac1cb00810ace3b482b18eaa0972051c3e909d5009e05180a1004d05be2a884e70982024c0b74025800e1e1c00380030ea61d5c3aa817d01b22acc01282af81e215da026c467010e0132155c2310d010aa6078800e854f1d5400142a1908a05b214ec75502e9041e0838124853308cc422429782fa1e1406f40fb87aa05cc0a180fb0c1e06e40bc85b0852b0c8c06c429382260a463ac817c835305f410280030eb2044a0b6c75701b1058e13282590081047e1a08d4916f248ec08f407b8aba01ea0a9c21f230a003a098c2050005046e0ab8007051503e628c8b8681bf1d4c00140dd84fa0d040d440b982a6053409840af868209e4616405587e20f0463640538f060154029407580ea002a02ac68b01be014602880552369014e3c181570d16037c01ec73900a61e143c3873904ee044c08d86ed09e61dec7ba80dd015e0af40b280b90bde05b4343826b007a058c07c836e823716e439c82770efe444c4d9872506f61a040b381f90886010408d91ee81bf05f40b9868d0275015e2f586e70d061ce413b872b00ae0a4488980df02da462a148c6df0d750a260678562850f05ec16681b8817b1cf42f680bc846b1c2c22a871082bb057411a85e2842f147400f842f095612a410b90450451033639c80cc80e70ce403942218e76088201dc03b0de909d6296858081f314b407c40f78a5a03da137c52d097109ae2968448801f152c00742678a8e003a132c571001d097e29d800e81e303c400740f381e6003a12ec56b001d09662b7800e84af169400742538b42003a122c59f001d08d62b3800e846715940074231888e003a0e5c445001d068625b800e82eb12d400740ff859a072a002c00502e902ce05180b2819b09f4119403f8a2200fa039c1990199000600080fe80af015c03940438e6a010a022c2990089002e00581a0825716dc095406d850201b2072c72101c908a613e83fe844317ac19441fd8afa07f202bc73500ad08567618b108033007c3278018806b376c01a8214843f151400741b38a92003a00cc1b304fe0cac00c8f651a45085639f80ad05c60afa102c75302f907d60b981a51eaa05a20f9c7570005001e003918c835f001c0d741db800e076a0f8c00703e1)))) (q (q (ReplayFast.packedGroup 6 0x1a2c01f8553021d014602683f301663db46c68891112a22645ed861517222e646748837114e37ec15280e901720412009c1570c261b9c01b81851a522c440bd835521c60e14243801300d206e40ce817f013d013e101878300460e040c280630c4e13cc376904515ba04e420383d101760b0c15e845d0356073c0968dc4806b00a425987210e4a003c3c1802302ae044c0048045032a064409d81a502be05cc0ed8169006a050c373821500d21b9c0d681350c6100a600780290e6e322c022404d82522bc410540458526003a014c00f004600a41628007108609f40b88066805300240ed800f02be06444c18143052600a4026889109c6139c4178195041602ca014c009001e00a40af8983052604ec0a181db008a01364d9817a808b008c0ab878302e62e441528191001206940898195008a3df467e889917b61b2c3648837114e305401f80b50aa6155402c40458046055c3c1817317220a940d28191032a044c1f183f3009a052c28c822f1bd6024464681b90af615fc2be876502f2007c0fd8045045610d421781dd09a63c42026ccb918c202742a985551132005c41b80e8807f17442e7819b093e02e2014c00f0f06008c0ab8113001206540c88169027606940af817303b600d40a18759005205f201bc157058a001c1698037108500d62508f7f07da3384127889119fa154c5c886cb0d920a9405c40298e6a322a007c00302da000c14e800f0562000a007c02902621a843b49045054e072c0078025804a03cc8594029830600263c28793009e002425980650e7e13fc0e9802900be02b4025827f036a032412480350a5e013481e818f02ed00d602780090e7e00a427f84b3154609fc0e9805f009601940da80c906fa387401a803f011603ba01fc403026a17b42e6402980460024153805080130024153817480330b8c00c4009809e002401181e70aea144426a83d10b5e14bc13f90450ed200fc0488087035e022408b80a30052089c11184a904a6087c2f18e7901aa034c21a9215025900fe26a83d101023974044400980060a740118003009e05b4001857500ae00243aa803e80af057c0b9800302d215d409d80570a2a13540d783bd02861b1c643868b03521d543b4806b80e6411202bc0030eaa15d402b806b0ed22c5c04b40af88be4112004c515001100fe2ba80571cb21da401f80f116cd028e3b480c3045101ae2ba805700d6481204bc09708d6308a04bc27d0082087418e8e5d1e25013e3c2804e811715d4123808703fa0104259851501222acc2f781f90d0e1a0c1b6826b048a33341338ef92221013e0988003053a000c045804f0a2a15d40b6809181f208bc823408b809e000c102816d0a2a15d4045829d0011022e2ba80c5240a2acc822875500e7072c05d400989aa00241eb8603208d013e0278023000e06440bd8003011601cc0af408b82ae052c288895b105e2e643a9875502fa05d42d7807101020a541454089a08a0a0408b8ef10ed1020672e8132809f1e4c01181d70006013c039c75500a1013e011815702f6052c0b4857502be1bdc04e882f106620d4418875517322cbc42d885101461d4c0be804f1cb2015c0b6404f8046055c0b9816903220654003813b00e60c841d2828b009e02fc1e280da80e7008c0ab81910aea4814035808101b201c4191811a80d705d415480f1025e1764133403f82ea099c01f85d880af15d4136904480a305d42ba8065048a3974133404f87460e940a4814e808b12bc22e86ed0d0900fe0078db504cd00a60fb8429008a03da011c191005201e4011832106823bdc3b280df0ec6036401f81fd07a2057c027805102261e0c39c8785034a076c02b85bf0122050c0a5815502e606540dc8dd901ea21442ea8bdb092a138c1f181ec80a30d040f3404f8112013a01fc13b032a05a40f381130f061e140b981a5094200f40af81db00ae050c67083ed1efe230c127855519fa22545ed823902aa05343648ce9114e01ac04b402380f2038c01185750f0a14449028003053a1092011c0e3005201e40c8802301ca1ce4039803f04e216fa01ec051007900fe09d82770e721e0c0b98113047a052c0d28155032a1da4902868b0d5a022c14f829b007e05e416d81db037205940b380dd04c603342f785bf092a0364057905910a2214c2d48ce90bf631741de86bf09ba1a240ea826b090e07b2072c0790006060c35082b281c700a403c80e301ca15d43c28769240a396400186ad01160a7478940e582e605a411e814b04ee06440d2818300e603942a7857b04e2484456881b908f6050a072c769240a3eb404581f081c71e0c35082b3000501e614b807881bf3bdc1a083390d720f5c2f4820909b503762ea88dd16e502be39c835523161dfc35f82e90376086a048c2db012101e6149818302fa1e0c06f403f8966049a014c0790f0a000c014829d02c100a60d480790f0a000c2ba8029015e0d3c1a8829d007d02be13d920501160a7c14d818903a100a60d480790f0a000c2ba80290102022c90283411dee1d540ba81cb02a502063c280030aea1d540ba85af09b6176c097821e80f302040b981a9005204ec0bd8191032a008c0d28183022602bc03c857b0afe15f413887650ec208dc10381b904c609ec6168ad102f208640a1824b03461afc36586c9038a1a1456a880f101a09ac38f885311b6) (q (ReplayFast.packedGroup 6 0x6940ac85510322004c016c07f065e3892009c17b034a05cc08981590aa2066c09b802d0c2604ec0ca81130ed60a4433886e700ce37ec0c9806502d2026c009835f038d00b60bd81a502e6044c0ac8551033604dc309813b032a1dac0af81db18c2315c7b684e3093e02841f181a90ce201a4033819d00ca01ac7e3402782e6184c08981a50aa204ec0c88195168a2e64010855721360c1c72184bf029605a407583c1004e0a8c00c81b904c604043dd87e510d2178400d815f03b60734404881117ae22ac09b819b014a0fd2013c13b173205ec005801583020cb422c400d877a0422000c00f018e015c013800f022600240ac8191032a0a0c09d8025034a154400687830bc2014c000817302860364149803d15661d8c07e85ad002a052c0dc802d114e22942d487d717ca217401a84c0805b0b6413181550aa204dc2eb802d18ba0ba447181bb223500b624f86cb03be03040e4885d21b6376200ac2db04ee0a6c0289152801b003c08980bd008a003c03c878302e604ec0a1817b022600240ac8025034a15440138737032206541a08279008e13cc0918ba50efe012c1aa802d050e06e409681bd04c600340b483f900da14340958d4d0512025400a81790d16016a036c1b90322052c0e8905903de0a6a006c551060e2f9c0068110805b01e4004802d068215dc0c480b6808b003c089802700f2011405e4027801e044c01380010179018e3eb8bdb02dd009e0078113004e02f402bc00f068201e43538049808e13cc0814027804a06940078113001205640bd819103b604ec02b828703721e0c0b980490286068c2a88195009a009c34c803f114e1f5c40684bf0be63c52013c143009a057c2a8805503460a1436480271b19012600780790226012405e405b848217da02bc15f004a06940078113001205642a8817b0322076c65c814b017a00b6177802c80a301c40bc84c1169e17da027c025156a003a024c00f04f2044c0048048808b0d0413c80470e6e048c5d2804b15a201145598288809309bc5684045868208840b280cb0aed000613b800f00120d041c08001023d00d603d8074804b1e14007c2a7000605b400781310d4201cc098800f004a41142bb400f801e060a017c6a70d061a040b3913f1ca900a67e180170ab61ff2007c793001d00862ac8b56803f0d1407b8626801f000c0288003001e0084098400f801e000a009c3fd1f29003e028800f005204c2007c00300a204c40098195032205cc09d815f00ae00d40ab802f11f223ec47f85a9106231dc67487ad009e050c30b8bab113e31441f1819d02b605ec00781570276064416282d503c6052c0dc8217077a17e40bc8094801f06540af8c770286227c0c88157106231440ad817b02e62eac0ce861707c616a41528bdb104a00240ac84090b8a01146ff805f00b6095413181b9001e0b8c00f821700920782007c00f02bd013e0278130808b0d9412d84530e161a6402d402f82ae00240ac813b02e606440ca813100261d540228143005e0b1416a81e903c6052c0dc851d003e023c03184710b3631441f9908f0096231484a885b1979018e00981310eaa0b140f4851d003e023c03681e3058e3e4403188bf034e2eaa031cf9117222e64031406d8a3a08cc11686d70096160c254815d030e2acc0674063854a017c197807f051e05e4036402f8eaa01140a1802f0b360fcc67e402f832a1d54022814308121714031882f109e22fc46c8bab113e056c017836504b63d7c229832d00b500be7c8809b005e22ec4158dff036e31740d3402f813621fc20485c5054a017c01784a30e22098c0d340639f221d545c88b4517320a946ff805f04b6016c46d8c77113e018c1e486970be9018e0928e430319016e11a805a80bf02d404d8059036e301202bc17302621b1c0278142806b04c43aa834104660a6401a92050cee03c4205403585321abc01a40138262004c02f80028027015c00181310eaa1d5c06c806304660684009824504ce061c1a181fb01e6012c140831704a24672031c6af00c5015e004815902d2057c09d80d102e6000c0ca85c500ae050c36387551792326445f86990d2e2d1425f81070985015e001813100a2013e3aa80458bd608cc022805704ae094c2d1804f00960d1407887e880d71f8c04d835f0149019e11d81b080c71d54009c579048a06840098267039603c402040578dd61ba4031805680cb05440db870a80c7095c025405f8042014202dc05b0e21011611985eb008a015e37586e9009603cc0d981cb0cea411a028c7570a85013e55982b4808b168c01acb1103964114157804080431d54353806b004100a63aa8245046606840098267039603c48229204804308cc3b44013848a08cc0d0821e801f16740a54009801e044c00981910f06002414986a70bce0f54475868309e61dcc72a81650ef61afc010817b005202f2010c02101f500260048013001e1e0c02280c70bce1a9c01a804f09661cdc644404f828605a40b981a502be076c5fa8895165e339c1de86090c1e062c0a240358dce040a014c27d21820b0a011c3591d95004e00780c70046003c0ab811300121e0c01487250e421ca42598035008a06540c8813b034a057c0b981db0026050c027800702f60134101805109c633f4448889511322f6c35f86c9172233a441b88a715aa040c1528c1501fa) (ReplayFast.packedGroup 5 0x3c089800902b206440ca800102ae05ec003804f0aa201e400580d906460d5c712800d1c1620bc42788a51876381401183a3033602c404d82610fce00a42c28ea0801701e400285e70d4e003c0008157022600240ac817b0322001c0278551005a05cc2e2819504020064712807d00ee052c006882f109e224445288d9026e066c0098031040e098408583a3028e0d541af80b10fce005426f8737001616e4053814320f21dfc156804b0d7e068c055810d03ea06e407680d6802b044c2a8819502be3c9462b8169002a20540a140158c82010a009c191001e044c00481590aa2066c09b86710002055c0168195000a17c400d84df002601642269045002900360048159032200140008157168a2e6425f800d08b1006603c804f0002001c0bd8173003220bc45288d9032200040ab832d064200560c8800f022600240ac8551000a1a9c338800102ae00b42f88015003715442e2819502be076c62b803f093e358c11d808d0e150066002800f00f21a9c62981130012056402785510b8a2d1425f83bd000a179c353800f0226002447585cb06da11848718faf04e9005e0028e550d4e003c1c08cc7015e02ea00ac73705120762009c7e5016a029c76c400b800a179400780090dce396c0174005801e1e0c09d8005001e044c01281a5001205640c8800102ae1dac0b98013002a0b140f182d50372052c0058891114a22fc02e81a50aa2066c0a1801d032a057c0ed8bf500aa3f242e88169028e06a40b780630ce2222444d8ae7054a00cc04c818d10fa391c3ae80a8802b002400781130002055c0c8813b004a06940028173002605642a8800b1016213c44888a511b2005401681a502e6044c2a8819b032204dc0a1801d032a054400c801700c201640a587bd03be064c00d805d037205fc0e6401d8d2e0f243dc855680330a940c0832d17f5005e2a8815500fa170c037820f182e05fc00e4015834a044c2a8819b026e1ce40ca815f03b61d747868fc91eda315c06c814b0126127c13e8381057a0b0c0a882e3033a06e40bf81c48017003c00481130002055c09d8025034a05cc0ac855117222d1415280210015004e0a181590aa206540bd8007009a00b400988a5026e066c04d8015002e017c5a78556802b0a945a08014802705640168b91168a0a94005ce43001612fa002c00f022606440008613000a00dc05e4005801e0094004800102ae1e0c08981a502b204ec0c88027101620bc4278891114a236400985e103b63f240d281730aa2066c0c88137032a057c0ed8f251e1a315c2e881690296127c0428019037205fc0e68005038a006c04d8f5f0f760cb402c40138226))) (q (ReplayFast.packedGroup 3 0x6540008397000e05ec739801502b200340a181a3022a2eac45f88c5118e2e445cc88ab106e0a94041828d15c20ab403f84bd0eda0482006c00303ce1d54006400f8006003c0b6400580061d54002816c802f1e1c000401580560002009c6a7000200240b182590bce097c118803a801b0024132800c801f0384000400d956600042f581e50556096412f80408017000419d82790012099412c804103f635ac20583b10a710016002800980020cec1579204800b000419d826504b22acc33d80408003003c3c1800f0226000403c80bd001e00143538049070209f439c8bc7002e044c004801f02ca3dd4137400182e6) (q (ReplayFast.packedGroup 1 0x1400080070012002c0088162800f00043c382a6800b00043c3800102621e54002800303ce1d540094005801e055c00281b9027605fc00181a502e6) (ReplayFast.packedGroup 0 0x43cb8005000e005c00081a9000600e40b6400780021e1c001816d0352)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2175963 : (runProg 6 (evenMask 217) (s2175963,get4 s2175963 0) p2175963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h52 h58 h59 h61 h81 h122 h126 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2175963 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3495,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1045,Z4077,Z1045,Z1045⟩,(R (R Z1794 u67 67) u97 97),Z2577⟩,⟨⟨Z442,Z3696,Z442,Z442⟩,⟨(R u121 (R u81 Z1260 81) 121),Z4148,(R u121 (R u81 Z1260 81) 121),(R u121 (R u81 Z1260 81) 121)⟩,(R u71 Z1991 71),(R Z2747 u125 125)⟩,⟨⟨(R u6 Z647 6),Z3900,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1426,Z2251,Z2862⟩,⟨⟨Z863,Z4007,Z863,Z863⟩,Z1573,Z2377,(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3563,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u70 Z1097 70),Z4094,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1834,Z2623⟩,⟨⟨Z490,Z3756,Z490,Z490⟩,(R Z1321 u122 122),Z2028,(R u126 Z2781 126)⟩,⟨⟨(R u7 Z691 7),(R Z3933 u60 60),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,Z2269,(R u121 Z2937 121)⟩,⟨⟨Z905,Z4025,Z905,Z905⟩,Z1608,Z2410,Z3319⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3598,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨(R u71 Z1142 71),Z4112,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1880,Z2676⟩,⟨⟨(R Z550 u44 44),Z3787,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1373,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2807⟩,⟨⟨(R u71 Z730 71),Z3969,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u126 Z1514 126),Z2317,Z3050⟩,⟨⟨Z957,Z4042,Z957,Z957⟩,Z1701,Z2432,Z3372⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3629,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1178,(R Z4129 u60 60),Z1178,Z1178⟩,(R u70 Z1940 70),Z2692⟩,⟨⟨Z577,Z3831,Z577,Z577⟩,Z1408,Z2188,Z2837⟩,⟨⟨Z790,Z3991,Z790,Z790⟩,Z1540,(R Z2354 u62 62),(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨Z998,Z4059,Z998,Z998⟩,(R Z1745 u66 66),(R u128 Z2480 128),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3508,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1063 6),Z4081,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1799,(R Z2588 u122 122)⟩,⟨⟨Z463,Z3712,Z463,Z463⟩,⟨(R (R Z1291 u25 25) u58 58),Z4153,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u71 Z1999 71),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z653 6),Z3909,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1449 u25 25),Z2256,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u81 Z873 81),Z4013,(R u81 Z873 81),(R u81 Z873 81)⟩,Z1579,Z2385,(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3569,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1103 70),Z4098,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1841,Z2629⟩,⟨⟨Z506,Z3761,Z506,Z506⟩,(R (R Z1344 u25 25) u59 59),Z2042,Z2785⟩,⟨⟨(R u7 Z700 7),Z3945,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1486,Z2274,(R u121 Z2944 121)⟩,⟨⟨(R u81 Z925 81),(R Z4029 u60 60),(R u81 Z925 81),(R u81 Z925 81)⟩,(R Z1612 u64 64),Z2414,Z3327⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3611,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1150 71),Z4116,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1900 u69 69) u97 97),Z2680⟩,⟨⟨Z556,Z3803,Z556,Z556⟩,Z1377,Z2147,Z2812⟩,⟨⟨Z745,Z3979,Z745,Z745⟩,(R u126 Z1520 126),(R Z2326 u125 125),Z3088⟩,⟨⟨(R Z975 u52 52),Z4047,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1710,Z2439,Z3378⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3644,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1190,Z4134,Z1190,Z1190⟩,(R u70 Z1949 70),Z2696⟩,⟨⟨(R Z602 u5 5),Z3866,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1412,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2844⟩,⟨⟨(R u81 (R u65 Z826 65) 81),Z3995,(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,Z1547,Z2360,(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨Z1002,Z4064,Z1002,Z1002⟩,Z1751,(R u121 (R u81 Z2523 81) 121),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3514,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1074 6),Z4085,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1821 u44 44),(R Z2593 u122 122)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3718,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,⟨(R Z1295 u58 58),Z4158,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z2004 71),Z2757⟩,⟨⟨(R u70 Z670 70),Z3917,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1462,Z2260,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u81 Z880 81),Z4017,(R u81 Z880 81),(R u81 Z880 81)⟩,Z1584,Z2389,(R u128 (R u126 Z3303 126) 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3575,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u7 Z1118 7),Z4103,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1848,Z2641⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3775,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1353,Z2062,(R u126 Z2790 126)⟩,⟨⟨(R u71 Z714 71),Z3953,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1505 u62 62),Z2303,(R u121 Z3028 121)⟩,⟨⟨Z931,Z4034,Z931,Z931⟩,(R u128 Z1620 128),Z2421,Z3335⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3616,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1156 71),(R Z4120 u60 60),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1918 6),Z2684⟩,⟨⟨Z563,Z3817,Z563,Z563⟩,Z1383,Z2154,Z2817⟩,⟨⟨Z752,Z3983,Z752,Z752⟩,(R u126 Z1526 126),Z2330,(R Z3102 u122 122)⟩,⟨⟨Z985,Z4051,Z985,Z985⟩,Z1730,(R (R Z2458 u44 44) u64 64),Z3385⟩⟩,⟨⟨⟨Z421,Z3654,Z421,Z421⟩,⟨Z1213,Z4139,Z1213,Z1213⟩,Z1958,Z2700⟩,⟨⟨Z616,Z3871,Z616,Z616⟩,Z1416,Z2214,Z2849⟩,⟨⟨(R u81 (R u65 Z834 65) 81),Z3999,(R u81 (R u65 Z834 65) 81),(R u81 (R u65 Z834 65) 81)⟩,Z1561,(R u126 Z2365 126),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z1027 u5 5) u17 17),Z4068,(R (R Z1027 u5 5) u17 17),(R (R Z1027 u5 5) u17 17)⟩,Z1760,Z2541,Z3436⟩⟩⟩,⟨⟨⟨⟨Z162,Z3524,Z162,Z162⟩,⟨(R u70 Z1089 70),Z4090,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1827,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z480,Z3724,Z480,Z480⟩,⟨(R Z1317 u122 122),Z4164,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2019,Z2766⟩,⟨⟨(R u70 Z677 70),Z3925,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1477 u125 125),Z2264,(R u128 Z2896 128)⟩,⟨⟨Z889,Z4021,Z889,Z889⟩,Z1589,Z2395,(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3589,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u7 Z1129 7),Z4107,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1852,Z2645⟩,⟨⟨Z527,Z3782,Z527,Z527⟩,Z1369,(R (R Z2112 u73 73) u97 97),(R u126 Z2796 126)⟩,⟨⟨(R u71 Z723 71),Z3961,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1510,Z2309,(R u121 Z3038 121)⟩,⟨⟨(R u81 Z939 81),Z4038,(R u81 Z939 81),(R u81 Z939 81)⟩,(R u1 Z1647 1),Z2427,Z3351⟩⟩,⟨⟨⟨Z315,Z3620,Z315,Z315⟩,⟨Z1170,Z4125,Z1170,Z1170⟩,(R u6 Z1924 6),Z2688⟩,⟨⟨Z569,Z3827,Z569,Z569⟩,Z1392,(R Z2167 u122 122),Z2832⟩,⟨⟨Z772,Z3987,Z772,Z772⟩,Z1536,Z2336,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z992,Z4055,Z992,Z992⟩,(R (R Z1741 u66 66) u97 97),(R u128 Z2464 128),Z3403⟩⟩,⟨⟨⟨Z433,Z3661,Z433,Z433⟩,⟨(R u121 Z1249 121),Z4143,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1976 7),Z2732⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z3883,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,Z1421,Z2220,Z2855⟩,⟨⟨Z845,Z4003,Z845,Z845⟩,Z1566,(R u126 Z2369 126),(R u128 Z3245 128)⟩,⟨⟨(R u81 Z1037 81),Z4072,(R u81 Z1037 81),(R u81 Z1037 81)⟩,Z1777,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3496,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u81 Z1048 81),Z4078,(R u81 Z1048 81),(R u81 Z1048 81)⟩,(R (R Z1795 u67 67) u97 97),Z2579⟩,⟨⟨Z443,Z3707,Z443,Z443⟩,⟨Z1269,Z4149,Z1269,Z1269⟩,(R u71 Z1993 71),(R Z2748 u125 125)⟩,⟨⟨(R u6 Z648 6),Z3903,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1427,Z2252,Z2863⟩,⟨⟨(R Z866 u17 17),Z4008,(R Z866 u17 17),(R Z866 u17 17)⟩,Z1575,Z2382,(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3564,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u70 Z1099 70),Z4095,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1835,Z2625⟩,⟨⟨Z493,Z3758,Z493,Z493⟩,Z1322,Z2033,Z2782⟩,⟨⟨(R u7 Z694 7),Z3937,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1482,Z2270,(R u121 Z2938 121)⟩,⟨⟨Z907,Z4026,Z907,Z907⟩,(R Z1609 u64 64),Z2411,Z3320⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3599,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1144 71),Z4113,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1881,Z2677⟩,⟨⟨(R Z551 u44 44),Z3789,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1374,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2808⟩,⟨⟨(R u71 Z732 71),Z3971,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u126 Z1516 126),Z2320,(R u128 Z3083 128)⟩,⟨⟨Z959,Z4043,Z959,Z959⟩,Z1704,Z2433,Z3373⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3632,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1181,Z4131,Z1181,Z1181⟩,(R u70 Z1941 70),Z2693⟩,⟨⟨Z578,Z3832,Z578,Z578⟩,Z1409,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2838⟩,⟨⟨Z791,Z3992,Z791,Z791⟩,Z1541,Z2356,(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨Z999,(R Z4060 u60 60),Z999,Z999⟩,Z1746,Z2483,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3509,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1069 6),Z4082,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1800,(R Z2589 u122 122)⟩,⟨⟨Z466,Z3713,Z466,Z466⟩,⟨(R (R Z1292 u25 25) u58 58),Z4154,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u71 Z2000 71),Z2753⟩,⟨⟨(R u70 Z664 70),Z3911,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1456,Z2257,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u81 Z875 81),Z4014,(R u81 Z875 81),(R u81 Z875 81)⟩,Z1581,Z2386,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3570,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1105,(R Z4099 u60 60),Z1105,Z1105⟩,Z1844,Z2630⟩,⟨⟨Z507,Z3762,Z507,Z507⟩,(R (R Z1345 u25 25) u59 59),Z2048,Z2786⟩,⟨⟨(R u7 Z703 7),Z3947,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1487,Z2275,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u81 Z926 81),Z4031,(R u81 Z926 81),(R u81 Z926 81)⟩,(R Z1613 u64 64),Z2415,Z3328⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3613,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1152 71),Z4117,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1901 u69 69) u97 97),Z2681⟩,⟨⟨Z557,Z3805,Z557,Z557⟩,Z1378,Z2148,Z2813⟩,⟨⟨Z746,Z3980,Z746,Z746⟩,(R u126 Z1522 126),(R Z2327 u125 125),(R u128 Z3095 128)⟩,⟨⟨(R Z976 u52 52),Z4048,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1715,Z2444,Z3380⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3651,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1191,Z4135,Z1191,Z1191⟩,(R u70 Z1950 70),Z2697⟩,⟨⟨(R Z604 u5 5),Z3867,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1413,(R (R Z2195 u44 44) u59 59),Z2845⟩,⟨⟨(R u81 (R u65 Z828 65) 81),Z3996,(R u81 (R u65 Z828 65) 81),(R u81 (R u65 Z828 65) 81)⟩,Z1552,(R u126 Z2361 126),Z3211⟩,⟨⟨Z1003,Z4065,Z1003,Z1003⟩,Z1752,(R u121 Z2525 121),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3515,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1076 6),Z4086,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1823 u44 44) u52 52),Z2594⟩,⟨⟨Z474,Z3719,Z474,Z474⟩,⟨Z1301,(R Z4159 u60 60),Z1301,Z1301⟩,Z2005,Z2759⟩,⟨⟨(R u70 Z673 70),Z3919,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1465,Z2261,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z882,Z4018,Z882,Z882⟩,Z1585,Z2390,(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3577,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1120 7),Z4104,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1849,Z2642⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3776,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1354,(R u121 Z2093 121),Z2791⟩,⟨⟨(R u71 Z717 71),Z3955,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1506 u62 62),Z2304,(R u121 Z3029 121)⟩,⟨⟨Z933,Z4035,Z933,Z933⟩,(R u128 Z1626 128),Z2422,Z3337⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3617,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1158,Z4122,Z1158,Z1158⟩,(R u6 Z1920 6),Z2685⟩,⟨⟨Z564,Z3823,Z564,Z564⟩,Z1386,Z2161,Z2819⟩,⟨⟨Z755,Z3984,Z755,Z755⟩,Z1528,Z2331,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z986,Z4052,Z986,Z986⟩,Z1731,(R Z2459 u64 64),Z3386⟩⟩,⟨⟨⟨Z424,Z3656,Z424,Z424⟩,⟨Z1214,Z4140,Z1214,Z1214⟩,(R u7 Z1965 7),(R Z2723 u49 49)⟩,⟨⟨Z622,Z3875,Z622,Z622⟩,Z1417,Z2217,Z2850⟩,⟨⟨(R u81 (R u65 Z835 65) 81),Z4000,(R u81 (R u65 Z835 65) 81),(R u81 (R u65 Z835 65) 81)⟩,Z1562,Z2366,(R u128 Z3242 128)⟩,⟨⟨Z1032,Z4069,Z1032,Z1032⟩,Z1763,Z2560,Z3437⟩⟩⟩,⟨⟨⟨⟨Z163,Z3540,Z163,Z163⟩,⟨(R u70 Z1091 70),Z4091,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1828,(R (R Z2617 u49 49) u52 52)⟩,⟨⟨Z481,Z3737,Z481,Z481⟩,⟨(R Z1318 u122 122),(R Z4166 u60 60),(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2022,(R Z2777 u62 62)⟩,⟨⟨(R u70 Z679 70),Z3927,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1478 u125 125),Z2265,(R u128 Z2902 128)⟩,⟨⟨(R Z897 u66 66),Z4022,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1590,Z2399,(R u128 Z3315 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3591,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1130 7),Z4108,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1874 u5 5),Z2646⟩,⟨⟨Z528,Z3783,Z528,Z528⟩,Z1370,Z2117,(R u126 Z2797 126)⟩,⟨⟨(R u71 Z726 71),Z3963,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u126 Z1511 126),Z2311,(R u121 Z3039 121)⟩,⟨⟨Z942,Z4039,Z942,Z942⟩,(R (R Z1661 u41 41) u49 49),Z2429,Z3352⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3623,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1172,Z4126,Z1172,Z1172⟩,(R u6 Z1925 6),Z2689⟩,⟨⟨Z574,Z3828,Z574,Z574⟩,Z1403,(R Z2168 u122 122),Z2833⟩,⟨⟨Z777,Z3988,Z777,Z777⟩,Z1537,Z2340,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z994,Z4056,Z994,Z994⟩,(R (R Z1742 u66 66) u97 97),(R u128 Z2467 128),Z3405⟩⟩,⟨⟨⟨Z434,Z3663,Z434,Z434⟩,⟨(R u121 (R u81 Z1251 81) 121),(R Z4144 u60 60),(R u121 (R u81 Z1251 81) 121),(R u121 (R u81 Z1251 81) 121)⟩,(R u7 Z1977 7),Z2736⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3884,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,Z1422,Z2221,Z2856⟩,⟨⟨Z856,Z4004,Z856,Z856⟩,Z1570,(R u126 Z2371 126),(R u128 Z3246 128)⟩,⟨⟨Z1039,Z4073,Z1039,Z1039⟩,Z1778,(R (R Z2567 u52 52) u58 58),Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3501,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1054 u69 69),Z4079,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R Z1796 u67 67) u97 97),Z2583⟩,⟨⟨Z459,Z3708,Z459,Z459⟩,⟨Z1283,(R Z4150 u60 60),Z1283,Z1283⟩,(R u71 Z1994 71),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z650 6),Z3905,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1428,Z2253,Z2869⟩,⟨⟨(R Z868 u17 17),(R Z4009 u60 60),(R Z868 u17 17),(R Z868 u17 17)⟩,Z1576,Z2383,(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3566,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u70 Z1100 70),Z4096,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1837,Z2626⟩,⟨⟨Z495,Z3759,Z495,Z495⟩,Z1330,Z2034,Z2783⟩,⟨⟨(R u7 Z695 7),Z3940,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1483,Z2271,(R u121 Z2942 121)⟩,⟨⟨Z916,Z4027,Z916,Z916⟩,(R Z1610 u64 64),Z2412,Z3321⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3602,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1146 71),Z4114,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1886,Z2678⟩,⟨⟨(R Z552 u44 44),Z3791,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1375,(R (R Z2143 u44 44) u58 58),Z2810⟩,⟨⟨Z735,(R Z3973 u60 60),Z735,Z735⟩,(R u126 Z1517 126),(R Z2323 u125 125),(R u128 Z3084 128)⟩,⟨⟨(R Z973 u52 52),Z4044,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1705,Z2435,Z3375⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3635,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1184,Z4132,Z1184,Z1184⟩,(R u70 Z1944 70),Z2694⟩,⟨⟨Z579,Z3854,Z579,Z579⟩,Z1410,(R (R Z2192 u41 41) u44 44),Z2840⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z3993,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,Z1543,(R u126 Z2358 126),(R u128 (R u126 Z3200 126) 128)⟩,⟨⟨Z1000,Z4062,Z1000,Z1000⟩,Z1748,(R u121 Z2516 121),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3510,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1071 6),Z4083,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1803,(R Z2591 u122 122)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3715,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z4155 u60 60),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u71 Z2002 71),Z2754⟩,⟨⟨(R u70 Z667 70),Z3913,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1457,Z2258,(R Z2882 u52 52)⟩,⟨⟨(R u81 Z876 81),Z4015,(R u81 Z876 81),(R u81 Z876 81)⟩,Z1582,Z2387,(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3572,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1110,Z4101,Z1110,Z1110⟩,Z1846,Z2632⟩,⟨⟨Z510,Z3763,Z510,Z510⟩,(R (R Z1346 u25 25) u59 59),Z2049,(R u126 Z2787 126)⟩,⟨⟨(R u7 Z704 7),Z3949,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1492,Z2276,(R u121 Z3026 121)⟩,⟨⟨(R u81 Z928 81),Z4032,(R u81 Z928 81),(R u81 Z928 81)⟩,Z1614,Z2419,Z3331⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3614,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1153 71),Z4118,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1905,Z2682⟩,⟨⟨Z561,Z3808,Z561,Z561⟩,Z1380,Z2150,Z2814⟩,⟨⟨Z749,Z3981,Z749,Z749⟩,(R u126 Z1523 126),(R Z2328 u125 125),(R u128 Z3096 128)⟩,⟨⟨(R Z977 u52 52),Z4049,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1716,Z2450,Z3382⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3652,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1200,Z4136,Z1200,Z1200⟩,(R u70 Z1951 70),Z2698⟩,⟨⟨Z609,Z3868,Z609,Z609⟩,Z1414,(R (R Z2196 u41 41) u59 59),Z2846⟩,⟨⟨(R u81 (R u65 Z830 65) 81),Z3997,(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,Z1553,Z2362,(R u61 Z3227 61)⟩,⟨⟨Z1004,Z4066,Z1004,Z1004⟩,Z1754,(R u121 (R u81 Z2529 81) 121),Z3433⟩⟩⟩,⟨⟨⟨⟨Z141,Z3517,Z141,Z141⟩,⟨(R u6 Z1077 6),(R Z4087 u60 60),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1824 u44 44) u52 52),Z2613⟩,⟨⟨Z477,Z3721,Z477,Z477⟩,⟨Z1309,Z4161,Z1309,Z1309⟩,Z2011,Z2760⟩,⟨⟨(R u70 Z674 70),Z3921,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1468,Z2262,Z2888⟩,⟨⟨Z884,Z4019,Z884,Z884⟩,Z1586,Z2392,(R u128 (R u126 Z3305 126) 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3578,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1122 7),Z4105,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1850,Z2643⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z3778,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,Z1356,(R u121 Z2096 121),Z2792⟩,⟨⟨(R u71 Z720 71),Z3957,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1508,Z2306,(R u121 Z3036 121)⟩,⟨⟨(R u81 Z935 81),Z4036,(R u81 Z935 81),(R u81 Z935 81)⟩,(R u128 Z1629 128),Z2424,Z3339⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3618,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1163,Z4123,Z1163,Z1163⟩,(R u6 Z1921 6),Z2686⟩,⟨⟨Z565,Z3825,Z565,Z565⟩,Z1387,(R Z2164 u122 122),Z2823⟩,⟨⟨Z758,Z3985,Z758,Z758⟩,Z1534,Z2333,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z987,Z4053,Z987,Z987⟩,Z1733,(R (R Z2460 u44 44) u64 64),Z3388⟩⟩,⟨⟨⟨Z425,Z3658,Z425,Z425⟩,⟨Z1215,Z4141,Z1215,Z1215⟩,(R u7 Z1971 7),Z2729⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3880,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1418,Z2218,Z2853⟩,⟨⟨(R u81 (R u65 Z837 65) 81),Z4001,(R u81 (R u65 Z837 65) 81),(R u81 (R u65 Z837 65) 81)⟩,Z1563,(R u126 Z2367 126),(R u128 Z3243 128)⟩,⟨⟨Z1034,Z4070,Z1034,Z1034⟩,Z1769,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3439⟩⟩⟩,⟨⟨⟨⟨Z164,Z3546,Z164,Z164⟩,⟨(R u70 Z1093 70),Z4092,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1829,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z484,Z3742,Z484,Z484⟩,(R Z1319 u122 122),Z2023,(R Z2778 u62 62)⟩,⟨⟨Z682,Z3929,Z682,Z682⟩,(R Z1479 u125 125),Z2267,Z2908⟩,⟨⟨Z898,Z4023,Z898,Z898⟩,Z1595,Z2401,Z3317⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3593,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1132,Z4109,Z1132,Z1132⟩,(R Z1875 u5 5),Z2674⟩,⟨⟨Z529,Z3784,Z529,Z529⟩,Z1371,Z2135,Z2802⟩,⟨⟨(R u71 Z727 71),Z3965,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1512,Z2313,(R u121 Z3040 121)⟩,⟨⟨(R Z949 u67 67),Z4040,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1693,Z2430,Z3353⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3625,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1174,Z4127,Z1174,Z1174⟩,(R u70 Z1935 70),Z2690⟩,⟨⟨Z575,Z3829,Z575,Z575⟩,Z1404,(R Z2169 u122 122),Z2835⟩,⟨⟨Z778,Z3989,Z778,Z778⟩,Z1538,Z2342,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z995,Z4057,Z995,Z995⟩,(R (R Z1743 u66 66) u97 97),(R u128 Z2469 128),Z3410⟩⟩,⟨⟨⟨Z437,Z3670,Z437,Z437⟩,⟨(R u121 Z1255 121),Z4146,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u7 Z1978 7),Z2738⟩,⟨⟨Z633,Z3885,Z633,Z633⟩,Z1423,Z2222,Z2857⟩,⟨⟨Z858,Z4005,Z858,Z858⟩,Z1571,(R u126 Z2372 126),(R u128 Z3247 128)⟩,⟨⟨(R u81 Z1041 81),(R Z4074 u60 60),(R u81 Z1041 81),(R u81 Z1041 81)⟩,Z1780,Z2570,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3505,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1057,Z4080,Z1057,Z1057⟩,(R (R Z1798 u67 67) u97 97),Z2586⟩,⟨⟨Z460,Z3710,Z460,Z460⟩,⟨Z1286,Z4152,Z1286,Z1286⟩,(R u71 Z1997 71),(R Z2751 u125 125)⟩,⟨⟨(R u6 Z651 6),Z3907,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u61 Z1437 61),Z2255,Z2875⟩,⟨⟨(R u81 Z872 81),(R Z4010 u60 60),(R u81 Z872 81),(R u81 Z872 81)⟩,Z1578,Z2384,(R u128 (R u126 Z3294 126) 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3568,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1102 70),Z4097,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1839,Z2627⟩,⟨⟨Z496,Z3760,Z496,Z496⟩,Z1339,Z2038,(R u126 Z2784 126)⟩,⟨⟨(R u7 Z697 7),Z3943,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1484,Z2272,(R u121 Z2943 121)⟩,⟨⟨(R Z919 u17 17),Z4028,(R Z919 u17 17),(R Z919 u17 17)⟩,(R Z1611 u64 64),Z2413,Z3323⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3603,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1148 71),Z4115,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1892,Z2679⟩,⟨⟨(R Z553 u44 44),Z3792,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1376,Z2145,Z2811⟩,⟨⟨Z739,Z3977,Z739,Z739⟩,Z1519,(R Z2325 u125 125),(R u128 Z3085 128)⟩,⟨⟨(R Z974 u52 52),(R Z4045 u60 60),(R Z974 u52 52),(R Z974 u52 52)⟩,Z1707,Z2437,Z3376⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3641,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1186,Z4133,Z1186,Z1186⟩,(R u70 Z1947 70),Z2695⟩,⟨⟨Z580,Z3861,Z580,Z580⟩,Z1411,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2843⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z3994,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,Z1544,Z2359,(R u126 Z3204 126)⟩,⟨⟨Z1001,Z4063,Z1001,Z1001⟩,Z1749,(R u121 Z2519 121),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3512,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1073 6),Z4084,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1820 u44 44) u52 52),(R Z2592 u122 122)⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3716,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,⟨(R (R Z1294 u25 25) u58 58),Z4157,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u71 Z2003 71),Z2756⟩,⟨⟨(R u70 Z668 70),Z3915,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1460,Z2259,(R Z2883 u64 64)⟩,⟨⟨(R u81 Z878 81),Z4016,(R u81 Z878 81),(R u81 Z878 81)⟩,Z1583,Z2388,(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3574,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u7 Z1116 7),Z4102,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1847,Z2639⟩,⟨⟨Z519,Z3764,Z519,Z519⟩,(R Z1347 u59 59),Z2061,(R u126 Z2788 126)⟩,⟨⟨(R u7 Z706 7),Z3951,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1493,(R Z2298 u41 41),(R u121 Z3027 121)⟩,⟨⟨Z929,Z4033,Z929,Z929⟩,(R u128 Z1617 128),Z2420,Z3333⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3615,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1155 71),Z4119,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1912 6),Z2683⟩,⟨⟨Z562,Z3816,Z562,Z562⟩,Z1381,Z2152,Z2815⟩,⟨⟨Z751,Z3982,Z751,Z751⟩,(R u126 Z1525 126),Z2329,(R u128 Z3097 128)⟩,⟨⟨Z981,Z4050,Z981,Z981⟩,Z1718,(R (R Z2456 u44 44) u64 64),Z3384⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3653,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1202,(R Z4137 u60 60),Z1202,Z1202⟩,Z1952,Z2699⟩,⟨⟨Z610,Z3870,Z610,Z610⟩,Z1415,Z2201,Z2847⟩,⟨⟨(R u81 (R u65 Z832 65) 81),Z3998,(R u81 (R u65 Z832 65) 81),(R u81 (R u65 Z832 65) 81)⟩,Z1560,(R u126 Z2363 126),Z3231⟩,⟨⟨(R (R Z1025 u5 5) u17 17),Z4067,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,Z1757,(R u121 (R u81 Z2532 81) 121),Z3434⟩⟩⟩,⟨⟨⟨⟨Z161,Z3519,Z161,Z161⟩,⟨(R u70 Z1086 70),Z4089,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1825 u44 44) u52 52),(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z478,Z3722,Z478,Z478⟩,⟨Z1312,(R Z4162 u60 60),Z1312,Z1312⟩,Z2016,Z2765⟩,⟨⟨(R u70 Z676 70),Z3923,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1476 u125 125),Z2263,(R u128 Z2890 128)⟩,⟨⟨Z886,Z4020,Z886,Z886⟩,Z1587,Z2394,(R u128 (R u126 Z3306 126) 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3579,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u7 Z1127 7),Z4106,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1851,Z2644⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3780,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,Z1365,(R u121 Z2102 121),(R u126 Z2793 126)⟩,⟨⟨(R u71 Z721 71),Z3959,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1509,Z2307,(R u121 Z3037 121)⟩,⟨⟨(R u81 Z937 81),Z4037,(R u81 Z937 81),(R u81 Z937 81)⟩,(R u1 Z1644 1),Z2425,Z3341⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3619,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨Z1168,Z4124,Z1168,Z1168⟩,(R u6 Z1923 6),Z2687⟩,⟨⟨Z567,Z3826,Z567,Z567⟩,Z1389,(R Z2166 u122 122),Z2824⟩,⟨⟨Z760,Z3986,Z760,Z760⟩,Z1535,Z2334,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z990,Z4054,Z990,Z990⟩,Z1736,(R (R Z2461 u44 44) u64 64),Z3390⟩⟩,⟨⟨⟨Z431,Z3660,Z431,Z431⟩,⟨(R u121 Z1246 121),Z4142,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u7 Z1973 7),Z2730⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3881,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1419,Z2219,Z2854⟩,⟨⟨(R u81 Z840 81),Z4002,(R u81 Z840 81),(R u81 Z840 81)⟩,Z1564,Z2368,(R u128 Z3244 128)⟩,⟨⟨(R u81 Z1035 81),Z4071,(R u81 Z1035 81),(R u81 Z1035 81)⟩,Z1772,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3441⟩⟩⟩,⟨⟨⟨⟨Z187,Z3550,Z187,Z187⟩,⟨(R u70 Z1095 70),Z4093,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1833,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z487,Z3749,Z487,Z487⟩,(R Z1320 u122 122),Z2025,Z2780⟩,⟨⟨Z686,Z3931,Z686,Z686⟩,(R Z1480 u125 125),Z2268,(R u121 Z2936 121)⟩,⟨⟨Z903,Z4024,Z903,Z903⟩,Z1604,Z2409,Z3318⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3594,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1139 71),(R Z4110 u60 60),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1876 u5 5),Z2675⟩,⟨⟨Z538,Z3786,Z538,Z538⟩,Z1372,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2806⟩,⟨⟨(R u71 Z729 71),Z3967,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1513,Z2315,(R u121 Z3041 121)⟩,⟨⟨Z951,Z4041,Z951,Z951⟩,Z1698,Z2431,Z3359⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3627,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1176,Z4128,Z1176,Z1176⟩,(R u70 Z1938 70),Z2691⟩,⟨⟨Z576,Z3830,Z576,Z576⟩,Z1405,Z2170,Z2836⟩,⟨⟨Z789,Z3990,Z789,Z789⟩,Z1539,(R Z2353 u62 62),(R (R u61 Z3129 61) u62 62)⟩,⟨⟨Z996,Z4058,Z996,Z996⟩,(R (R Z1744 u66 66) u97 97),(R u128 Z2477 128),Z3413⟩⟩,⟨⟨⟨Z440,Z3689,Z440,Z440⟩,⟨(R u121 (R u81 Z1257 81) 121),Z4147,(R u121 (R u81 Z1257 81) 121),(R u121 (R u81 Z1257 81) 121)⟩,(R u71 Z1988 71),Z2742⟩,⟨⟨(R u6 Z644 6),Z3886,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1424,Z2250,Z2859⟩,⟨⟨Z860,Z4006,Z860,Z860⟩,Z1572,(R u126 Z2374 126),(R Z3263 u125 125)⟩,⟨⟨(R u81 Z1043 81),Z4076,(R u81 Z1043 81),(R u81 Z1043 81)⟩,Z1789,Z2573,Z3491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2175963 ok2175963)
