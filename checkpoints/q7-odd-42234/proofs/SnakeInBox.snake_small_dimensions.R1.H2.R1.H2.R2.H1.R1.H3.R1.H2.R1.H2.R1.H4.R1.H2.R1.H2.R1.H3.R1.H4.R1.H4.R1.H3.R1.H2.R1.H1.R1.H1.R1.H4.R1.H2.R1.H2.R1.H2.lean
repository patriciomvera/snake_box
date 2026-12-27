import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2469668 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3457387) (lf 286727) (lf 286727)) (lf 8486285992611741450374) (lf 918844288368394372) (lf 7047028777)) (node (node (lf 1433735) (lf 16644087928) (lf 1433735) (lf 1433735)) (lf 7449485359) (lf 13758980293) (lf 7449927727)) (node (node (lf 720660063086346376) (lf 98966247473176) (lf 720660063086346376) (lf 720660063086346376)) (lf 66524279136309) (lf 5839167513) (lf 17114587327)) (node (node (lf 1318945) (lf 136352864600136) (lf 1318945) (lf 1318945)) (lf 1135011022429913260) (lf 1827025) (lf 3309867))) (node (node (node (lf 73733) (lf 3408249) (lf 73733) (lf 73733)) (lf 6789194545579406164104) (lf 127008023060679) (lf 1925227)) (node (node (lf 1543675923) (lf 13422878792) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 7449731147) (lf 7449944113)) (node (node (lf 102814874558611) (lf 11274977320) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297269) (lf 122610379350219) (lf 3482023)) (node (node (lf 11208532131) (lf 138552827412566) (lf 11208532131) (lf 11208532131)) (lf 69823216672815) (lf 1876069) (lf 3162431))) (node (node (node (lf 1630343) (lf 3441023) (lf 1630343) (lf 1630343)) (lf 102816082649251) (lf 1044949476249747592) (lf 8389501035)) (node (node (lf 83417800140907063963435012) (lf 16912539772) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3691405331) (lf 12396576851988690042896) (lf 2089143)) (node (node (lf 85837127663781805736280084) (lf 126455917625396) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105016045559963) (lf 68725718556701) (lf 3293455)) (node (node (lf 99517145063587) (lf 139653412798566) (lf 99517145063587) (lf 99517145063587)) (lf 4228358193) (lf 127558718357668) (lf 3195211))) (node (node (node (lf 1417361) (lf 12483338298) (lf 1417361) (lf 1417361)) (lf 7315234853) (lf 129207314800843) (lf 130307900350669)) (node (node (lf 100615582834835) (lf 14362484822) (lf 100615582834835) (lf 100615582834835)) (lf 103366241058964) (lf 6241820741) (lf 16980484317)) (node (node (lf 2080595991) (lf 109963645616186) (lf 2080595991) (lf 2080595991)) (lf 4094074925) (lf 69825364418639) (lf 3195173)) (node (lf 56627600613411) (lf 13624713411) (lf 131407143297191) (lf 3440987)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375473) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 1026932878649892996) (lf 136904835915977)) (node (node (lf 1695919) (lf 17046741118) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 15906513101) (lf 61030076833871)) (node (node (lf 828750302635262088) (lf 10201235480) (lf 828750302635262088) (lf 828750302635262088)) (lf 66524279136297) (lf 8120868937) (lf 2072825)) (node (node (lf 10625473221738958618640) (lf 14630469716) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1564735) (lf 1810593) (lf 3473717))) (node (node (node (lf 1122437) (lf 3539321) (lf 1122437) (lf 1122437)) (lf 8560118009301034107016) (lf 1646665) (lf 13355938164705535475754)) (node (node (lf 5570224147) (lf 14362402902) (lf 5570224147) (lf 5570224147)) (lf 401453) (lf 14027448519) (lf 1657385142991847472)) (node (node (lf 120409073901723) (lf 126455112319016) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280873) (lf 122060556427466) (lf 3211529)) (node (node (lf 1351717) (lf 128657491050586) (lf 1351717) (lf 1351717)) (lf 105015911309471) (lf 13134568226422340206660) (lf 3440961))) (node (node (node (lf 6198790635083801870468) (lf 1089543) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 837765199746654370) (lf 58829979623499) (lf 59930565189709)) (node (node (lf 99516339658901) (lf 11274616849) (lf 99516339658901) (lf 99516339658901)) (lf 31339638579237) (lf 5839167571) (lf 1144050660230742198)) (node (node (lf 14832345243) (lf 139650057355316) (lf 14832345243) (lf 14832345243)) (lf 104466222637210) (lf 14832853149) (lf 3162395)) (node (node (lf 125906229436579) (lf 138555109113976) (lf 125906229436579) (lf 125906229436579)) (lf 1441185969645944864) (lf 57731273482279) (lf 3375437))) (node (node (node (lf 1679533) (lf 1089620) (lf 1679533) (lf 1679533)) (lf 12684992683) (lf 1053962173398212802) (lf 139104127590605)) (node (node (lf 118209782145171) (lf 15302008932) (lf 118209782145171) (lf 118209782145171)) (lf 34638307581975) (lf 5839151175) (lf 2089087)) (node (node (lf 6375596055) (lf 125356808634426) (lf 6375596055) (lf 6375596055)) (lf 8389107741) (lf 14967070935) (lf 3162407)) (node (lf 56628003266595) (lf 55530505150531) (lf 66527500755045) (lf 3342687)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (lf 89464347826477860678565896) (lf 56630687899719) (lf 136904835899561)) (node (node (lf 270353) (lf 11274616839) (lf 270353) (lf 270353)) (lf 11879702695) (lf 8707854109071898132676) (lf 131407411994831)) (node (node (lf 32437539397651) (lf 128653061865496) (lf 32437539397651) (lf 32437539397651)) (lf 8120639541) (lf 1794139) (lf 3195139)) (node (node (lf 2885984291) (lf 16643981396) (lf 2885984291) (lf 2885984291)) (lf 4228309039) (lf 7181475939) (lf 3424567))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (lf 58827831861283) (lf 110514274869385) (lf 131407546245323)) (node (node (lf 10403094675) (lf 15301927012) (lf 10403094675) (lf 10403094675)) (lf 97318457376912) (lf 14966972619) (lf 679987)) (node (node (lf 1286173) (lf 139649252048936) (lf 1286173) (lf 1286173)) (lf 1116994424628641944) (lf 122060489179290) (lf 3244301)) (node (node (lf 29140078370853) (lf 126459138850916) (lf 29140078370853) (lf 29140078370853)) (lf 140200551833775) (lf 13134568226422339960868) (lf 3195205))) (node (node (node (lf 630801) (lf 10201636888) (lf 630801) (lf 630801)) (lf 3288703019) (lf 12175328513094859710530) (lf 8389501029)) (node (node (lf 1237015) (lf 12214255633) (lf 1237015) (lf 1237015)) (lf 11363464596172608782356) (lf 6107619411) (lf 2039993)) (node (node (lf 14832345237) (lf 117659958689846) (lf 14832345237) (lf 14832345237)) (lf 4094124085) (lf 16980353181) (lf 3293467)) (node (lf 125906229502117) (lf 4765294659) (lf 13208364209916567371814) (lf 3342673))) (node (node (node (lf 647185) (lf 14630821978) (lf 647185) (lf 647185)) (lf 12684992677) (lf 7315497035) (lf 1067481769849749676)) (node (node (lf 7896026205551422750854) (lf 15704662122) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437260579666835849238) (lf 52232641470535) (lf 210015244501054)) (node (node (lf 12819112095) (lf 138550948364346) (lf 12819112095) (lf 12819112095)) (lf 103916399665325) (lf 14967038159) (lf 3326247)) (node (lf 88859811084653856798556166) (lf 55531042054213) (lf 7047274537) (lf 3457381)))) (node (node (node (node (lf 1597587) (lf 3473779) (lf 1597587) (lf 1597587)) (lf 128105521160357) (lf 98531217821735768226848774) (lf 1117020816129425576)) (node (node (lf 1319057) (lf 12214255623) (lf 1319057) (lf 1319057)) (lf 12819226795) (lf 6376005711) (lf 1144045712696983758)) (node (node (lf 10404224882845128286226) (lf 98967321215016) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8120639529) (lf 12765570287955625001034) (lf 3326211)) (node (node (lf 3422871587) (lf 125358687682646) (lf 3422871587) (lf 3422871587)) (lf 8523341855) (lf 6913024067) (lf 3391803))) (node (node (node (lf 581639) (lf 3539325) (lf 581639) (lf 581639)) (lf 129204361732267) (lf 1044949476249747652) (lf 129758144315562)) (node (node (lf 46731190509587) (lf 15704580202) (lf 46731190509587) (lf 46731190509587)) (lf 3557187619) (lf 16040845519) (lf 2040023)) (node (node (lf 6241394717) (lf 12080283700) (lf 6241394717) (lf 6241394717)) (lf 11584834534455804051498) (lf 51133398294557) (lf 3162383)) (node (node (lf 88253503491431971867082756) (lf 139653278580836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1144019321196298398) (lf 130307497435301) (lf 3227975))) (node (node (node (lf 630813) (lf 12080685108) (lf 630813) (lf 630813)) (lf 3288703013) (lf 120410282221763) (lf 8389500973)) (node (node (lf 30238650327059) (lf 13422960712) (lf 30238650327059) (lf 30238650327059)) (lf 103915996881045) (lf 6107586579) (lf 68726792364093)) (node (node (lf 2214846491) (lf 128655075131446) (lf 2214846491) (lf 2214846491)) (lf 33539064504365) (lf 69825364451415) (lf 3244321)) (node (lf 8412526040113556504708) (lf 5570617411) (lf 16040927463) (lf 3424599))) (node (node (node (lf 1302673) (lf 15436128358) (lf 1302673) (lf 1302673)) (lf 1433647) (lf 6241755205) (lf 7449960551)) (node (node (lf 2214797333) (lf 16912621692) (lf 2214797333) (lf 2214797333)) (lf 1515577) (lf 14430036119) (lf 2089199)) (node (node (lf 12819095703) (lf 119860189937736) (lf 12819095703) (lf 12819095703)) (lf 139100906021021) (lf 140202699612367) (lf 3162411)) (node (lf 127005338443943) (lf 112713432342723) (lf 7047258153) (lf 3457383))))) (node (node (node (node (node (lf 286739) (lf 3195245) (lf 286739) (lf 286739)) (lf 8486322021408760414342) (lf 8412634141899923931268) (lf 136904835916005)) (node (node (lf 1695879) (lf 16912449541) (lf 1695879) (lf 1695879)) (lf 3154468903) (lf 14832738507) (lf 8523735119)) (node (node (lf 828750302635278484) (lf 100065759117336) (lf 828750302635278484) (lf 828750302635278484)) (lf 3825655849) (lf 8120885321) (lf 140203773386943)) (node (node (lf 2214846493) (lf 138551887888456) (lf 2214846493) (lf 2214846493)) (lf 1135011022429913244) (lf 1826977) (lf 3375413))) (node (node (node (lf 172037) (lf 3424633) (lf 172037) (lf 172037)) (lf 8560081976655523119240) (lf 8486466154191170060422) (lf 59930565173291)) (node (node (lf 1812111379) (lf 688135) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715651750) (lf 6375989319) (lf 1657385143260479568)) (node (node (lf 120407060603027) (lf 117659019165736) (lf 120407060603027) (lf 120407060603027)) (lf 101717107875993) (lf 122610379350171) (lf 3547567)) (node (node (lf 11476967587) (lf 139652339056726) (lf 11476967587) (lf 11476967587)) (lf 69823216672799) (lf 57731139264549) (lf 3350935))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (lf 129204361715875) (lf 1044949476249731208) (lf 7315742797)) (node (node (lf 86321931657363) (lf 17046683655) (lf 86321931657363) (lf 86321931657363)) (lf 3959840803) (lf 14027448521) (lf 1892567)) (node (node (lf 10805813403) (lf 128654940913716) (lf 10805813403) (lf 10805813403)) (lf 103916399583387) (lf 12839352759550854397980) (lf 3326223)) (node (node (lf 125905424130211) (lf 136355146301546) (lf 125905424130211) (lf 125905424130211)) (lf 4094107697) (lf 129757741613220) (lf 3244363))) (node (node (node (lf 1679505) (lf 13422362629) (lf 1679505) (lf 1679505)) (lf 7315365933) (lf 129207314768067) (lf 130307900350637)) (node (node (lf 118207768879251) (lf 14630469649) (lf 118207768879251) (lf 118207768879251)) (lf 846777897163456660) (lf 6241820693) (lf 16980484285)) (node (node (lf 4228112411) (lf 12482936890) (lf 4228112411) (lf 4228112411)) (lf 4094074909) (lf 69825364418591) (lf 3227941)) (node (lf 30239724216359) (lf 13624729795) (lf 1071984270166769830) (lf 3277149)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (lf 26940786663461) (lf 1630279) (lf 136904835915945)) (node (node (lf 927837191354318982) (lf 1105937) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468967) (lf 14832738501) (lf 61030076833839)) (node (node (lf 1269787) (lf 117657945423896) (lf 1269787) (lf 1269787)) (lf 66524279136281) (lf 5704851481) (lf 17047716088)) (node (node (lf 10805813401) (lf 15301640276) (lf 10805813401) (lf 10805813401)) (lf 4228341815) (lf 1712289) (lf 3522869))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (lf 1400875) (lf 44535120453701) (lf 13355938164705535279146)) (node (node (lf 3422773267) (lf 14630469639) (lf 3422773267) (lf 3422773267)) (lf 401449) (lf 14966989007) (lf 1657384043480219696)) (node (node (lf 120409073868947) (lf 128654135607336) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280857) (lf 122060556427418) (lf 3227913)) (node (node (lf 29139809902627) (lf 136354072559706) (lf 29139809902627) (lf 29139809902627)) (lf 140200551866551) (lf 13134568226422340206628) (lf 3522881))) (node (node (node (lf 7379454313395251101828) (lf 1089553) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053937981860438178) (lf 58829979639883) (lf 59930565189677)) (node (node (lf 702645114753925252) (lf 11275477032) (lf 702645114753925252) (lf 702645114753925252)) (lf 33538661834789) (lf 6107603027) (lf 2039929)) (node (node (lf 10805813397) (lf 102266795671606) (lf 10805813397) (lf 10805813397)) (lf 103366643761306) (lf 139103053766861) (lf 3195163)) (node (node (lf 99517413531813) (lf 139654620758136) (lf 99517413531813) (lf 99517413531813)) (lf 1441185969377509408) (lf 61029808365607) (lf 3178833))) (node (node (node (lf 918828892453732484) (lf 14362001413) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218155) (lf 1679437) (lf 139104127590573)) (node (node (lf 6715326495144419672198) (lf 15435874321) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11437260579666835947558) (lf 5839151127) (lf 69826438225983)) (node (node (lf 6375858207) (lf 126456320278586) (lf 6375858207) (lf 6375858207)) (lf 68723570810925) (lf 14967070927) (lf 3211559)) (node (lf 56628540137507) (lf 55531042021443) (lf 57731273498665) (lf 3375461)))) (node (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (lf 128104447402149) (lf 56630687883331) (lf 128108474212521)) (node (node (lf 401425) (lf 11275395112) (lf 401425) (lf 401425)) (lf 12819243183) (lf 1695823) (lf 131407411994799)) (node (node (lf 50031738724379) (lf 136349643374616) (lf 50031738724379) (lf 50031738724379)) (lf 66524279119913) (lf 52233044189259) (lf 3219847)) (node (node (lf 3422855203) (lf 16912449620) (lf 3422855203) (lf 3422855203)) (lf 4228309023) (lf 6778806339) (lf 3473719))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (lf 10994520702001000833058) (lf 128107132035271) (lf 130307900137643)) (node (node (lf 10403111059) (lf 15435874311) (lf 10403111059) (lf 10403111059)) (lf 97318323159184) (lf 16040714443) (lf 203416228479026)) (node (node (lf 1946378261) (lf 100067638165556) (lf 1946378261) (lf 1946378261)) (lf 1531963) (lf 1810525) (lf 3260685)) (node (node (lf 55528357437477) (lf 128658162139236) (lf 55528357437477) (lf 55528357437477)) (lf 140200551833759) (lf 130307766132933) (lf 3342661))) (node (node (node (lf 237573) (lf 11274616837) (lf 237573) (lf 237573)) (lf 3020251173) (lf 12175328519692063703115) (lf 7315693645)) (node (node (lf 30238247673875) (lf 12215001142) (lf 30238247673875) (lf 30238247673875)) (lf 11363446580124630417428) (lf 5839151171) (lf 16712016057)) (node (node (lf 14832607389) (lf 119858981978166) (lf 14832607389) (lf 14832607389)) (lf 4094124077) (lf 1135028616763637916) (lf 3522845)) (node (lf 6641602578041397330052) (lf 5033730115) (lf 13208337187768711561254) (lf 3375445))) (node (node (node (lf 385055) (lf 15301640197) (lf 385055) (lf 385055)) (lf 15906218149) (lf 5436448837) (lf 1135037413930401964)) (node (node (lf 1253401) (lf 16643981329) (lf 1253401) (lf 1253401)) (lf 11437260579116744491030) (lf 52232641470487) (lf 1720444884026638398)) (node (node (lf 10671579287) (lf 139650460008506) (lf 10671579287) (lf 10671579287)) (lf 103916399665309) (lf 17114587351) (lf 3375401)) (node (lf 96218610196643) (lf 55531042086981) (lf 66527500754985) (lf 3359079)))) (node (node (node (node (lf 1597603) (lf 3539315) (lf 1597603) (lf 1597603)) (lf 128104447385737) (lf 113812943986883) (lf 1049465172316979368)) (node (node (lf 1450129) (lf 12214919222) (lf 1450129) (lf 1450129)) (lf 16040452267) (lf 7449747535) (lf 1144045712696983726)) (node (node (lf 10404368998033204142098) (lf 100066832859176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120639513) (lf 12765570287955625000986) (lf 3350935)) (node (node (lf 6644097059) (lf 126458199326806) (lf 6644097059) (lf 6644097059)) (lf 69823216705591) (lf 6913024035) (lf 3440955))) (node (node (node (lf 1122439) (lf 3359103) (lf 1122439) (lf 1122439)) (lf 102815948431523) (lf 936859236700815496) (lf 130857655943338)) (node (node (lf 46732801122323) (lf 16643981319) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 8781650092566125297862) (lf 2039991)) (node (node (lf 4093878293) (lf 117659824472116) (lf 4093878293) (lf 4093878293)) (lf 11584834534455804051482) (lf 68725718605901) (lf 3211535)) (node (node (lf 88255274378863047984037892) (lf 128658296356966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1144019321196232862) (lf 129757943210180) (lf 3293511))) (node (node (node (lf 630829) (lf 12214255621) (lf 630829) (lf 630829)) (lf 4094042157) (lf 129206375243971) (lf 68726792429613)) (node (node (lf 47832446984211) (lf 688145) (lf 47832446984211) (lf 47832446984211)) (lf 103366442524836) (lf 51132995625029) (lf 208915598770268)) (node (node (lf 2214846487) (lf 136351656640566) (lf 2214846487) (lf 2214846487)) (lf 33539064504349) (lf 52232909938719) (lf 3277089)) (node (lf 8412526040113757855876) (lf 6644392003) (lf 131407277777063) (lf 3473751))) (node (node (node (lf 1433745) (lf 15704342533) (lf 1433745) (lf 1433745)) (lf 3288719403) (lf 7315497029) (lf 8523735147)) (node (node (lf 101715094462613) (lf 17046683665) (lf 101715094462613) (lf 101715094462613)) (lf 3825655861) (lf 122060220711062) (lf 2089183)) (node (node (lf 14966579351) (lf 125357748158536) (lf 14966579351) (lf 14966579351)) (lf 139100905971885) (lf 140202699612319) (lf 3195179)) (node (lf 127005875314855) (lf 125907571876035) (lf 66527500738601) (lf 3359083))))) (node (node (node (node (node (lf 548883) (lf 3309933) (lf 548883) (lf 548883)) (lf 8486322024707362447494) (lf 1026930679425286276) (lf 128108608659657)) (node (node (lf 1433759) (lf 16912523388) (lf 1433759) (lf 1433759)) (lf 4228243499) (lf 15906480331) (lf 8523735087)) (node (node (lf 828746454143238280) (lf 102264782405656) (lf 828746454143238280) (lf 828746454143238280)) (lf 3825655833) (lf 5839069209) (lf 2089213)) (node (node (lf 2214846489) (lf 139651399532616) (lf 2214846489) (lf 2214846489)) (lf 1135011022429847708) (lf 1810641) (lf 3391797))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (lf 8560118005452542083208) (lf 8486466157489772093574) (lf 61030076801067)) (node (node (lf 3422724115) (lf 1106004) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 7449862223) (lf 1657385143260479536)) (node (node (lf 120409073885339) (lf 119858042454056) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297241) (lf 121510733373595) (lf 3383707)) (node (node (lf 11476983971) (lf 125358956118106) (lf 11476983971) (lf 11476983971)) (lf 96114251522628260181950494) (lf 59930162520101) (lf 3375425))) (node (node (node (lf 79791760533807327459983364) (lf 3539327) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167055019) (lf 1663051) (lf 7315742765)) (node (node (lf 99516071190675) (lf 17046757502) (lf 99516071190675) (lf 99516071190675)) (lf 3959840787) (lf 14027432137) (lf 1892535)) (node (node (lf 10537361557) (lf 136351522422836) (lf 10537361557) (lf 10537361557)) (lf 105015911211163) (lf 14832853197) (lf 3227925)) (node (node (lf 99517413499043) (lf 138554169589866) (lf 99517413499043) (lf 99517413499043)) (lf 1441185969646010416) (lf 1892455) (lf 3293515))) (node (node (node (lf 1417373) (lf 13422862408) (lf 1417373) (lf 1417373)) (lf 11879686315) (lf 981897982156300482) (lf 139104127639757)) (node (node (lf 100615985504407) (lf 14630920282) (lf 100615985504407) (lf 100615985504407)) (lf 1499191) (lf 12544200348022960848916) (lf 16980353213)) (node (node (lf 6375596059) (lf 117660227125306) (lf 6375596059) (lf 6375596059)) (lf 8389107765) (lf 12913148743045081579550) (lf 3309861)) (node (lf 56628003282983) (lf 111063963566275) (lf 1908841) (lf 3277151)))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (lf 89464347826477860678582308) (lf 56629748359235) (lf 128108608430249)) (node (node (lf 1187857) (lf 1187975) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 15906480325) (lf 69826438291535)) (node (node (lf 32437673631771) (lf 125354526933016) (lf 32437673631771) (lf 32437673631771)) (lf 3825639465) (lf 8120868889) (lf 3162371)) (node (node (lf 725166411895472272) (lf 15435874388) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228341791) (lf 122060556337312) (lf 3359031))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (lf 58827831877675) (lf 5436416071) (lf 13355929156955920744490)) (node (node (lf 5570256915) (lf 14630838362) (lf 5570256915) (lf 5570256915)) (lf 97318524526761) (lf 16040730831) (lf 811091)) (node (node (lf 837756402579759250) (lf 136350717116456) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614182553) (lf 999920078253801626) (lf 3178765)) (node (node (lf 55528088969251) (lf 138553095848026) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866543) (lf 13134550210374361710628) (lf 3547567))) (node (node (node (lf 237585) (lf 1187973) (lf 237585) (lf 237585)) (lf 1053944579064422562) (lf 58829979607107) (lf 68726792478797)) (node (node (lf 810733704834072708) (lf 12080021521) (lf 810733704834072708) (lf 810733704834072708)) (lf 29140480991253) (lf 5704933443) (lf 206716307046456)) (node (node (lf 12684894365) (lf 109963377180726) (lf 12684894365) (lf 12684894365)) (lf 104466155389082) (lf 139103053766813) (lf 3244315)) (node (node (lf 125905692598437) (lf 139654889193596) (lf 125905692598437) (lf 125905692598437)) (lf 1441184869865881632) (lf 56631493189671) (lf 3211601))) (node (node (node (lf 253969) (lf 14362386518) (lf 253969) (lf 253969)) (lf 11879686309) (lf 5167996997) (lf 1135037413930598604)) (node (node (lf 7896026202252887867526) (lf 15436226662) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11437260579666835947542) (lf 6376054855) (lf 210015244632158)) (node (node (lf 10805829787) (lf 128655343566906) (lf 10805829787) (lf 10805829787)) (lf 68723570810909) (lf 17114587355) (lf 3227943)) (node (lf 56628540203047) (lf 46734412161093) (lf 8121032807) (lf 3391845)))) (node (node (node (node (lf 1597575) (lf 3391859) (lf 1597575) (lf 1597575)) (lf 128105521160359) (lf 56630687948871) (lf 136904835670185)) (node (node (lf 663569) (lf 12080021511) (lf 663569) (lf 663569)) (lf 16040468655) (lf 5436465227) (lf 140203773485263)) (node (node (lf 50031738740763) (lf 138548666662936) (lf 50031738740763) (lf 50031738740763)) (lf 66524279119897) (lf 52233044189211) (lf 3227907)) (node (node (lf 6644080675) (lf 17046683732) (lf 6644080675) (lf 6644080675)) (lf 8523341879) (lf 6778806307) (lf 3522871))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (lf 10994736874783114616866) (lf 128107132035269) (lf 130857723322570)) (node (node (lf 84672462880915) (lf 15436144742) (lf 84672462880915) (lf 84672462880915)) (lf 3691421747) (lf 14966972615) (lf 2089209)) (node (node (lf 6241361947) (lf 102266661453876) (lf 6241361947) (lf 6241361947)) (lf 34638710399019) (lf 51133398294605) (lf 3293453)) (node (node (lf 55528894308389) (lf 136354743648356) (lf 55528894308389) (lf 55528894308389)) (lf 860289795624386718) (lf 130307766132901) (lf 3162439))) (node (node (node (lf 368645) (lf 11275378728) (lf 368645) (lf 368645)) (lf 4094009387) (lf 113813212455107) (lf 7315693613)) (node (node (lf 30238650343447) (lf 12482723857) (lf 30238650343447) (lf 30238650343447)) (lf 11363464594523139899412) (lf 5839151123) (lf 16712016057)) (node (node (lf 8117414157133615939732) (lf 125356540198966) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094124061) (lf 1826911) (lf 3178785)) (node (lf 8412490009117514285188) (lf 5570601027) (lf 13208364209916567142438) (lf 3391829))) (node (node (node (lf 647215) (lf 15301910628) (lf 647215) (lf 647215)) (lf 15906349229) (lf 6241787981) (lf 1135037413527748780)) (node (node (lf 1677910037) (lf 16644186232) (lf 1677910037) (lf 1677910037)) (lf 12819308727) (lf 12617996332616565440534) (lf 1720444884026638398)) (node (node (lf 12819095707) (lf 13422461000) (lf 12819095707) (lf 12819095707)) (lf 139100906021045) (lf 14967038111) (lf 3424553)) (node (lf 127004935774371) (lf 97926090784102505085681668) (lf 8121032805) (lf 3408231)))) (node (node (node (node (lf 873787397950718084) (lf 3252619) (lf 873787397950718084) (lf 873787397950718084)) (lf 128105521225897) (lf 118210990497987) (lf 1117020816129196200)) (node (node (lf 1712273) (lf 12482723847) (lf 1712273) (lf 1712273)) (lf 12819226791) (lf 5302214727) (lf 1144045712428351662)) (node (node (lf 102815008792731) (lf 102265856147496) (lf 102815008792731) (lf 102815008792731)) (lf 101717107974313) (lf 12765561280206010400794) (lf 3416479)) (node (node (lf 3422904355) (lf 128657222615126) (lf 3422904355) (lf 3422904355)) (lf 69823216705583) (lf 7181459523) (lf 3522875))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (lf 129204227498147) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 46732801155093) (lf 16644104312) (lf 46732801155093) (lf 46732801155093)) (lf 3959873587) (lf 1712209) (lf 2089191)) (node (node (lf 6241361941) (lf 119858847760436) (lf 6241361941) (lf 6241361941)) (lf 11584825526706189451290) (lf 68725718605853) (lf 3244303)) (node (node (lf 88255274414894044026257412) (lf 136354877866086) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1144019320927797406) (lf 129757943210148) (lf 3342663))) (node (node (node (lf 9887797121271134814212) (lf 12214902838) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7315267629) (lf 129207314784459) (lf 110016824868412175078228012)) (node (node (lf 47832447049751) (lf 1187924) (lf 47832447049751) (lf 47832447049751)) (lf 103366442524820) (lf 51132995624981) (lf 208915598770236)) (node (node (lf 4228128799) (lf 138550679928886) (lf 4228128799) (lf 4228128799)) (lf 68723570860085) (lf 69825364451407) (lf 3293473)) (node (lf 1368103) (lf 97322144410151951708749891) (lf 15638257831) (lf 3359067))) (node (node (node (lf 1695889) (lf 15704563818) (lf 1695889) (lf 1695889)) (lf 3288719399) (lf 7315628109) (lf 8523735143)) (node (node (lf 101715631349909) (lf 17046839422) (lf 101715631349909) (lf 101715631349909)) (lf 31339772813353) (lf 5839167561) (lf 2089151)) (node (node (lf 14966841503) (lf 126457259802696) (lf 14966841503) (lf 14966841503)) (lf 139100905971869) (lf 9371950412022486253726) (lf 3244331)) (node (lf 100617059360931) (lf 125907840311491) (lf 8121032777) (lf 3391851))))) (node (node (node (node (node (lf 548899) (lf 3285391) (lf 548899) (lf 548899)) (lf 8486322024707295297670) (lf 1026932878448541828) (lf 128108608659625)) (node (node (lf 1695903) (lf 17046683653) (lf 1695903) (lf 1695903)) (lf 7449468971) (lf 14027432133) (lf 69826438324327)) (node (node (lf 828750302635278472) (lf 109961363914776) (lf 828750302635278472) (lf 828750302635278472)) (lf 8120639543) (lf 8120885273) (lf 2089209)) (node (node (lf 2214830105) (lf 14362001492) (lf 2214830105) (lf 2214830105)) (lf 1135011022027194524) (lf 14832771233) (lf 3424565))) (node (node (node (lf 565253) (lf 3473785) (lf 565253) (lf 565253)) (lf 8560118009301034123400) (lf 8486466157489704943750) (lf 13355938164705535475786)) (node (node (lf 1812127763) (lf 14362001415) (lf 1812127763) (lf 1812127763)) (lf 401455) (lf 14027448523) (lf 1657385143260282928)) (node (node (lf 120407194820755) (lf 125355600674856) (lf 120407194820755) (lf 120407194820755)) (lf 101716973658265) (lf 122610245001371) (lf 3178761)) (node (node (lf 93469629776035) (lf 126458467762266) (lf 93469629776035) (lf 93469629776035)) (lf 105015911309487) (lf 55531981545509) (lf 3408193))) (node (node (node (lf 110512261243017) (lf 1105925) (lf 110512261243017) (lf 110512261243017)) (lf 129205167022243) (lf 50033081294923) (lf 68726792478821)) (node (node (lf 99516339626131) (lf 10201735192) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 941365585509941392) (lf 1761463)) (node (node (lf 12684861595) (lf 138550545711156) (lf 12684861595) (lf 12684861595)) (lf 104466222637226) (lf 16980353243) (lf 3227927)) (node (node (lf 125905692565667) (lf 139653681234026) (lf 125905692565667) (lf 125905692565667)) (lf 1441185969646010400) (lf 61029942616163) (lf 3342667))) (node (node (node (lf 1679517) (lf 688133) (lf 1679517) (lf 1679517)) (lf 11611234469) (lf 1053955576194228418) (lf 139104127639725)) (node (node (lf 118209782161559) (lf 15301640209) (lf 118209782161559) (lf 118209782161559)) (lf 30239992635415) (lf 1761367) (lf 139104060407996)) (node (node (lf 4228112407) (lf 119859250413626) (lf 4228112407) (lf 4228112407)) (lf 8389107757) (lf 12913288357382309134366) (lf 3326245)) (node (lf 56628540153895) (lf 1613893) (lf 7047274597) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (lf 89464347826477860678582280) (lf 56630151028807) (lf 136904835899593)) (node (node (lf 139273) (lf 10201653272) (lf 139273) (lf 139273)) (lf 11879702699) (lf 15906611405) (lf 69826438291503)) (node (node (lf 50029859676187) (lf 126454038577176) (lf 50029859676187) (lf 50029859676187)) (lf 3825639449) (lf 8120770585) (lf 3187075)) (node (node (lf 2617548835) (lf 15704342612) (lf 2617548835) (lf 2617548835)) (lf 8523341883) (lf 6913040483) (lf 3408183))) (node (node (node (lf 1613957) (lf 3375485) (lf 1613957) (lf 1613957)) (lf 58827831894059) (lf 128106595147973) (lf 13355938164155175485482)) (node (node (lf 10134659219) (lf 15301640199) (lf 10134659219) (lf 10134659219)) (lf 97318457409680) (lf 13893198023) (lf 811059)) (node (node (lf 981871590655615122) (lf 138549740404776) (lf 981871590655615122) (lf 981871590655615122)) (lf 1116994424628740264) (lf 120960977551514) (lf 3195149)) (node (node (lf 55528894275619) (lf 139652607492186) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866527) (lf 13134568224772871192612) (lf 3391811))) (node (node (node (lf 368657) (lf 10200743941) (lf 368657) (lf 368657)) (lf 1417261) (lf 12175256455500821782594) (lf 68726792478765)) (node (node (lf 810733705035423876) (lf 12080783412) (lf 810733705035423876) (lf 810733705035423876)) (lf 11363464596172608782372) (lf 5704933395) (lf 2040041)) (node (node (lf 12684861589) (lf 12214501430) (lf 12684861589) (lf 12684861589)) (lf 1548349) (lf 16980353229) (lf 3277083)) (node (lf 125906229469349) (lf 1597507) (lf 13208364209916567371846) (lf 3244369))) (node (node (node (lf 385041) (lf 14630469637) (lf 385041) (lf 385041)) (lf 12685025453) (lf 6241755211) (lf 1135037413930598572)) (node (node (lf 7896026205551489900678) (lf 15704342545) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11437233557518980268054) (lf 6376054807) (lf 210015244632126)) (node (node (lf 10805829783) (lf 136351925076026) (lf 10805829783) (lf 10805829783)) (lf 95509714816837451367415836) (lf 14967070879) (lf 3309863)) (node (lf 88858040197222780681601030) (lf 55530505183301) (lf 7047274569) (lf 3424613)))) (node (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (lf 128104984289445) (lf 98530627489893313900199942) (lf 1117020816129425608)) (node (node (lf 1187977) (lf 12080701492) (lf 1187977) (lf 1187977)) (lf 11745452199) (lf 5436465223) (lf 140203773485231)) (node (node (lf 50031738707987) (lf 139648178307096) (lf 50031738707987) (lf 50031738707987)) (lf 3825541145) (lf 50033349713947) (lf 3293443)) (node (node (lf 2886000675) (lf 119861129461846) (lf 2886000675) (lf 2886000675)) (lf 8523341871) (lf 7181492323) (lf 3359035))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (lf 102816082665643) (lf 128106595131529) (lf 130857723322538)) (node (node (lf 1220629) (lf 15704342535) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 16040714439) (lf 2040039)) (node (node (lf 4093911069) (lf 109963242962996) (lf 4093911069) (lf 4093911069)) (lf 34638576115755) (lf 68725718605909) (lf 3326221)) (node (node (lf 55528894341157) (lf 138553766936676) (lf 55528894341157) (lf 55528894341157)) (lf 1144019321196298414) (lf 128108474179749) (lf 3211591))) (node (node (node (lf 368669) (lf 12080021509) (lf 368669) (lf 368669)) (lf 7315234859) (lf 120410416455883) (lf 8389501005)) (node (node (lf 47832447000599) (lf 12483436602) (lf 47832447000599) (lf 47832447000599)) (lf 11363464596172608667668) (lf 6107586627) (lf 2072701)) (node (node (lf 1302559) (lf 126456051843126) (lf 1302559) (lf 1302559)) (lf 8389107771) (lf 52232909938767) (lf 3211553)) (node (lf 8412526037914533249156) (lf 5033746499) (lf 13208364209366475784230) (lf 3424597))) (node (node (node (lf 9961593105864873607174) (lf 15435874309) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488486564) (lf 7315529805) (lf 1957999)) (node (node (lf 2214797335) (lf 16912449553) (lf 2214797335) (lf 2214797335)) (lf 855785096552431766) (lf 122609976533143) (lf 1720444884026638398)) (node (node (lf 14966579355) (lf 117661166649416) (lf 14966579355) (lf 14966579355)) (lf 139100906021037) (lf 140202699612375) (lf 3457321)) (node (lf 100617059377319) (lf 97926681079912863791333380) (lf 7047258185) (lf 3424615)))) (node (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (lf 128104984289417) (lf 127007083520195) (lf 1117020815994978472)) (node (node (lf 1204243) (lf 12483354682) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 6375989323) (lf 7449976881)) (node (node (lf 120407194837147) (lf 109962437656616) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974297) (lf 12765570287405265141786) (lf 3449251)) (node (node (lf 6644129827) (lf 136353804124246) (lf 6644129827) (lf 6644129827)) (lf 69823216705567) (lf 7181459491) (lf 3277117))) (node (node (node (lf 1368199) (lf 3408255) (lf 1368199) (lf 1368199)) (lf 129205167038635) (lf 1044945627757707400) (lf 7315742821)) (node (node (lf 46732801187861) (lf 16912449543) (lf 46732801187861) (lf 46732801187861)) (lf 3691405347) (lf 5436448841) (lf 2089175)) (node (node (lf 6241624093) (lf 125356405981236) (lf 6241624093) (lf 6241624093)) (lf 11584834533905444192282) (lf 68725718556749) (lf 3260687)) (node (node (lf 95119098552483) (lf 138553901154406) (lf 95119098552483) (lf 95119098552483)) (lf 9371806279240076607646) (lf 1062977070777794724) (lf 3162443))) (node (node (node (lf 1286289) (lf 12482723845) (lf 1286289) (lf 1286289)) (lf 4094009381) (lf 120410416439491) (lf 139104127639781)) (node (node (lf 84023517438318590189256710) (lf 14362001425) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101167217803412) (lf 46734814781461) (lf 208915598639164)) (node (node (lf 6375612447) (lf 139650191573046) (lf 6375612447) (lf 6375612447)) (lf 68723570860077) (lf 69825364451359) (lf 3178789)) (node (lf 30239321546787) (lf 13356277955) (lf 128108608413863) (lf 3391835))) (node (node (node (lf 1302663) (lf 16643981317) (lf 1302663) (lf 1302663)) (lf 4228259887) (lf 100344827939109294114947140) (lf 7449927759)) (node (node (lf 6789122479188201341064) (lf 92369177608216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772813337) (lf 8120885333) (lf 17114587327)) (node (node (lf 8191210140627843104918) (lf 128656283091016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 851282596235411612) (lf 1827037) (lf 3260715)) (node (lf 127005338427555) (lf 125907840344261) (lf 8121032745) (lf 3441003))))))
set_option maxRecDepth 524288 in
private def p2469668 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10841f388ed0cfa143446386ef108220943eb882309ca278c05b82f902112bde04e80970bca17b457b8440965f1c2447a850911b92cb61ca8b2b8d8e234a407c811101d2ca64658327119d2c9e1c786ee964b18fc591c5910b552c8635782ea963f0bb451582ea8e7b1cf403b4b1d8c821b6a3d5c01902561eaa51aca350c512c6e4708b1989fe237258bc4ff11c12c5631e85bc96270d7436f4b11948a20ba3c5c8390f160b3a41dc83b161f20f44044b0d8d3a18d2585c60b0dbd2c2630586ec960f27ac3664b058cf2165c2e74b03856a0b3a573c099012e0be4183831b15ce234a580c1b514812bfe1a488d695fb082c3524afb8c061a7257cc63d0b512bde21088ec95eb027404b84210c121102579c1e70ba1299e0f386b30ba2299c40a4af1872a29a4577c2eb15db21043c8c8250f212bae4208ae9904a1fda573c8c701ce041a074c05f109a039c07480ca95cb026404b82f906362b8e08388c695c3079c155820e95bf0f9c205843a95bb0aac3524adb8cf61bb256cca2f0b551eae23385308e471c8c3d54ad78d0e173a56ac2bd05d927a64f487ee95a710442e941fb8136025c0fd822095a31a1c2e84acf8aaa14a2566c0d715970e2c1764ac98c8e1b72324c5910c920fcc2d44ac78b2218fc2fa85a88e2320b4388472f8e5e01da562c25f04b20f32561c2b505d92b06317862908e2113a55ac68714fd2ace1a883c694230c4415b8351059d1cb6396805c93d727ac4114a0187e216a23fdc389068d1c3e3878a108fdb0d9436f4725817a0b4238fc22d0462146c28c8113022e11342248a0c8de70e3c379471d8b22191c2d487eb0fda1fbc392871d0e3e1fec4058835146e1a8c36d846f092a28023dfc82b0f7d0e0e1f08481080d0e061c1806507012abe36f882f0e4a20ec4fc4a8f89161002544c48b080d2a1e2e08874943b153450e4a7f872a1bba431c86b109f13fc43347d38db6182e52e882e85d30ba443f86bb0d721adc35a86cf10b6221c433886b09920be4547884f01a2211c0138023060613bc27e885314d2218c41d80470e121c9408388830fa6162430584e485d321fc17488570e121c1c441888714fe0e5455a4a69872a1bc23ecc8250fb10ba65578ab5156613bc1ca86f110761c943b98a6905d22a244294a698fa61dcc27584e7151e213c19580d1108e009c01186b710ee219c27e84e510c614cc534870910a6220c023860b8a6e182c4374a69804a00842f88a868c17041c2c1858b0a52110422183e1095e109a174c5e50c22182c561887310ee0ba42c7867d14d2294a3f8cac110ed1c863f886ef0e42210a561c5e50c22182c439887714a62adc5364ac194a621ca54ec49915392afe21084408e871fa438dc0770e361d0a55ec35d06752aee34686ec95470ad41694a8f95462a3a55cc12b06992a3e5598a8f10fd1dd64128774956f29743f54ab58d76216a559c6b910d52ac655686de955f1c1c4434a53804e00945294aad93d21e1a555c67d1553163c2e74aa78b1e19f4552c5e70ba12a8e06b885b0a0e1aec43f4aa1853a022a54fc7850f4d2a7624d86ec8f0b20cc3c24a9b95221bb254cc8330fd92a5e4f1867d14c1175e34385d68f1b1e3441e87a4952b278c549c71f10452a4652f89e28e9320ac3a44a8f8a1a219a546c17d07792a2e37884a50ddd1cee03b811b0e761d2e416874a951317940128021150f0aac1084a858ca2179c5204a838d061bb2540c375069129fe012802306ca0b5c3c187850f0e1c9438e871f10761e9c41a86ef078a1a7c36e4a7d839e184c2de4a7b904e1fe42e84a7986ae1b7a3bbc7210eed29de2b4852a94eb19ac0354a738dbe29c64108a6f906620c2536c67d0ddd29ae502878294d31fb42e88a678e3a1fd2528ca510eed1e2e391878a94cb1c9441d86ee94c72084419878505a51f5641987d48f1328943c44a618dde297e40f8a5d907a20ea52dc65110e52966522881e94af1aa452ac823104a2032529c58f0b59294640888268edb20743b64a4f86721e5e3928796949b009401182d28f7320743dc4a4b8816173a524c5330a3128b651687848eff1d3c403877e948f0adc1ae82ce948b20f43f94a4387e216b2520c58f0b5528fe13d8232947b17042de848d080128ee123863a9473164431f8628946f16443238626946b20bc519c83d0ff528c6242826b00d528be3f68a2d90662082515c0dd01b627c23c9c7930ff320443fc4a298352170a513c12b0a55289639087f09447035c1764a2183ce0baa50fc5c30b7618440e94a0b801206dc5054a1d8a9601aa50dc37913fd286631b863b04ea12140354a17853a069a397c73b0e270174389872e942b19e42e84a138e1e02ec508c70d0011283e2318638941b0024505c05d0e1a20ac3964a0985d6281e40f8a05907a1e32501c5f50b55280622784c10f7e20ac3e549ff8cce199403549fd88c227ee2bc852893f30e6c37749f78ca227d61b286dc93e7106c22f83e493e307ac0f689ef801201dc388882d0e7527b639d807693d71b6c4f4c71f1069279e1f0863493cb0c8c08349e38bda1b324f0c5f50d99277e0e785c093bb17b44a049d393a6275418381cf13b70c6448d49d98bda26324ebc94d0a0625424eac2f905b6274e1838311126527464e889b50bce26f24e8c5f50bda26c24e7c02b01620514096807900d5) (q (ReplayFast.packedGroup 6 0xcc0104015802a022a009c01301150046008808a803b22a400e483d914a0072419c89b003920b6460801c905722f400e4825918a007240ec8b90039206e450801c9033225c00e4817911e007240ac8b50039204e458801c900f224c00e4803913e00723f3c8ad00391f7e446801c8fbb222c00e40818102007203fc07f00390106020801c807f00fc00e403b80760072018c03100391e8e423801c8107020c00e403d807a007202ec7a300b900263d180088ecf1e8c3b347718f461dc203bc7e700ed1c5e3f387168f8b1f9c3e247bb8fce1eea3aec7e70eb91d463f387508e67201c3994719900e1c6238ac81d0e291d8e40e87628e8f20743a34745903a1d12395c81d0e551f2641688028f8320b43e0477b905a1dea3b0c82d0ec11e8641587a08ef320ac3bc476990561da23a0c8250e811ebe419881487bb20cc1ee47ad90661f7a3ccc8330f311cfe41e873e8f3b20f43ee41418f5a05023a9c7ad0f391ace40d86b28e83205c359473f90261aca39bc8190d6511fe3e4847e87bb1ebc1ee41418ea6050203bc74100ed1cce39f807680bb1cdc02e47318e62017238cc73300b9002638c80088e2f1c5c00447158e2a0022515c035145527c601b89f089f317bc27c470d804a1c322ebc5970bad2a3e1968b80898317ac58040df806a037a0c4c091031106f601281bc837300940dc41bb804a06ea0f8c03703e107be01b81ee882f00e420b4419807210621fbc02707ed0fd601383f4808b0254260402180420112060c0230181076613381d884cb026c1324a89805e2a3a51fc02f1511109e020842688470104211442580821092202c02f0809012e01d804a898f027426340cb8056032a066c02b01990ac604d82b08567026c159418d81320632024c03b009109461288a3e81d700f407540ef807a03ba076c03d01d9081601f820481e300f40784401805e1002067c02b019d0abe04d82ae83b700b40ed4203807e080a103c03f040d080601f8200880f00bc2034403805e100a204c02f0811075601681d483af00b40eb41d3805a074a5c3c02b170d2d2e2408b4a870700bc1c1470d8b1e16642cd800903761c34415875e97731abc15f81b90b55099613282ae976f19842de4bb588c214a25d9c83b0ddd10ae21586a297632e544ba4baf88c21a4431a481188c212ea400c81110012eb62aa858c9757011c0844ba9859e1e1e4128786974f15644c44ba590421ff641987fc8843108421c4ba387fe16fa5d0c6610c6a12042dd4831906220825cfc17706912e762688986973708fc1a347398e7201da5ccc26b04950a2e146828b05d52e5e09e82d08e6b01743f38734972b140c4c34b9395261b325c8c6410db92e3e2c7898a8e231c440044b8d848a0d1a5c5c34f068d1ec641687b0971318fc4c74b878162051406641d98346076207fc04701fd2e160d28346970720ec3524b81808e041a5bfc0d7121120c641988310db907ae0f5859b0ba12df634386ec96f711742944b79848e0d1a5bbc5ab0d4a17440d482a503ba0882587c40b161d2dd62838908961f12f421d47f3961e1fca5b9c4d113112dc635286dd16df29bc4054b6d87fe16ea337c34d068e051c50c466d8cda01a433747b590561ed25b5c5ab0b62164c1fa47f7904a1fdc2e84b698bf22b725b3c2bd07360cea1dcc06700ca19c21dbc3b9010a0eda5b2c5630de11c76357871d0ddd2d8e2ea8b618fee209442086ee96bf28b416745518a9e15440354b5d80ce01a41bf4b5b86ae25b251eca3d005e17025acc30316af0af45aac38b05d5205640a86b296a7070c2de4aa1807e2a825a8c2b7056a252a3c4c1b50f122c025a7c6b50d7e267a5a6c58f0b2226ea39cc82b0e711e263c482ce96970f8423347ef856e0b3a2a9c5530a8e1fba5a4c2b514452d1e32386da968b0aac3554ae38bce16a23f7c8f911ba023435b88ed09ce027404b888d00fa14cc38388fd168a23645a388e90b1e19442f38ae30db6102c41a843b104a0f9c3f785a8968f183c221844107f6109a5a2c4fd01191f5e41287d6968720943f7471d8e3a210a572c39515c92cbe15583ca811b238404686b911e92b9615a87ed05f6208a571c65115562c4436d408d811a2382500c5970d0e2bca411c8350f220bb23cac7ad0f291c763fc85ce89f3163c3288a00811b1b1c5a1808d11a50c2e4118825108229fa046c5c506162cb447c8ae50aa6144404e8097011a01ec030884d00fa018c35f84f911fa1a7433e8b2f0d9a0c2446e88cb0a12236421d844107ce184c47484070cea0f3c4f3871d11e10c2e59688f915ca026404b807b00fa1b0c35f88ed0d3a23f433e8b2f0d9a0be41858ae2965f154c2998821104620cc412883110822c7436d86df0dde27e4478863d069e0e2446b86350a4a0d22596c5470aa52b962fe8af711b1154e04c809700be018c59788e911ba154c382870911fa23d42fa84ff11c22cb45a286ef10822094411850d0d9a231c17c830715ca042407488d2968b19f45a1c6c311d92d0652f86ec967f2ccc3784b3d8bce2aac57586f096772bac3764b2f80be018c5978552967329e459bca710d992cc633b86ee95ff0e241c78afe965f1c2447a88e50a662cbc46c870511fa237427f84cb11c22bdc5968b310c0a184c47688cb0cfa0c6459ac6ef1667297c3664b31813a026404b84410886) (ReplayFast.packedGroup 6 0xd744738c6f11d6180c63687a90f4e1e1c5378a470dba06a458a4c6f8be219f45d98c7c8a2b14543f1cc6f107114563f188a30a29324e2cc87408a2b157c2ae835d056e2c4c1af85150a7614f419d87130ea627b4422839c984b0d7415b879714ba0cec1ce8a8b02ca3092648c6510d45323e15b835d191b138c1684c8b905e1e7428c4c899176321e27f88a298c71d4c41c41ab8bfe222c528820e81f303e40d58709125d1c9618787249883132449041ab81f20adc5ee8709117e23dc1c78351061a06aa201c42f07be100a592c4fd13051d762fc875c8e871d0c2b2475d836a2c923a3c6ed15b619f44dd40f9856e0d6449788c9112224b45df838f06a203e4378839d0dde2a2c33b867b0cfa24ac494875d124e197c6318637123e08ac2fe83390e8e1b323aec351056e278441087850f32284419c833b035e06dc0b28c4081f30d4415b8841107e21143c38a930f321c8c50882d113c20ce419d83c70322094c099815901f206ec0c4875d0ec932163e5804499072b1c640cab715b506ae0d58c6a866b0cd43774c7f944a1cda63ec09501261aa21cec39d18f71a143774a758cd229d263cc727004131de2cb87ae98eb011402e87d0984f147c28c8117022614d4506435b856e0d6c6134a1394261cb2639c3f30ca62fd2638c63f0b510d6615b830d17ba31c445d88f3071e0d62638c88b105231be3918c6d871e31aa5eec30d071e31ac5e986f086b32f741a881ab8f521e9c3d287870f3229741ac87ef067606ac19c4c6b86a22f6a5eec35117b90d7e1af8c698cb21b7257ecaa70ca22bf45204c6783ce12d2632c59b03c21742631c65f0c0a315c31b4c6187c212042014b6b8f621c4c0d98b6a989708d419c4c3f84fe083a507cc4b0311188e3a78781141e18e422e8c5d03520b5405d84dd02361d04039819f833e188a143c78705a106ae54586ef0356059414389ed0cf630fa62fca6f0f1d31762de85c30c1e1002556caad05a1316e35b86bb12ad2f461a88bd098b312bc2334c4d989a14a262bc84d0b7931563bc823498a7270c2c889b498a312fc32186a2989f146c237851e989b05dc2974c4b8e661d6a624c7990f4d311e2f981e70d9a281c25a4b97856e2e5a39dc2b705a20cec19c80bb02ca1cea622c65f0dcd2e5e1ad8b96988711f43894c4193da30fe3bd8234987b197c2e14c3b845618da61cc35f0dba095c19c483d8cb620f25e6c2bd179930de4678011002a004c4094c358c161bc2619c67d131930c60b080a70235293e2c785eb0b591f8e15b835d16261b7423e8a4f0a8604d409e833b05a21e1c3cd45438a861c643f14c2f80261f7a616c0131035293e15b8a4e98571a1c4de46238c4608d2614c1ab1419309615b835d0e661ce43a78c2516261b7429f85410e5a293e1ac8257149e1e0a612c2b7106a20bc3c38797184a0cea312c6250469309e05f82d4984b0adc60082d10176046a611c7f90e6d308633e8940983f16542c98710983b13342678710983706941244c198992268a60bc38b12bd305604780930421304e19d8c11821614aa607c34f181b042c19d474795261e6a06fc2ed05161d1c06f477f82361dfc11a4c0b8cf626ca604c5911339301e266859d0e81301611e8636980713243a04c01856e0d6c5ffc0bf05a12ff600a8011007d2fee31484710c5d2fe633185c297ef2a645fac1b50b611cee143873a97e712c45a54bf18b32166c4f74bef8ea621121acc2b706b1137e16986ad09be16b25f6c67d13f12fae205882c97d31334267870e89b3136438a4b3f871e0c6459f4be791d622cc3974be58b3a2f8e26b87ae97c307940f089ee96832d043664bdf8b8216ec13981d297bb2f444964bdb85560f121acc35917b306c41674bd789b2135c08a89ee97ab0aac3544bd38e4621125e8c2ab061a0f125e7c6030c1e25f25e6c39b05d92f2e2cb868717931ebc41f86ec91cb045c506484791ca005400880130f451ece155884687ef0fdc00487b2978f0adc3d747478e8e1cf25e2c8a917871ebc41f4bc18e2a1f0a5dfc319062224625decbbd06120c4c4994bbd92320c0448d44b5857a0baa255c4ab096a11025ddc2470cdd2ee64ac864712a92e0614d829f034d2c0604484b10c7621841244ad1896a109a555c59715a122d645a88c5871e1bc245ec8bd138e191c4dc48c18cf2189a45ec9c7115a26e245ccb4d0c8e16a245aca69129522c640b87e7115b16442d448a987361bc2452c96b12ae0af41cd8338914300b401582de913f17e42ff89b48093025c024489b9136246c18288fe91370c5c1818902912f190432889b291272c4c36d8651127d22161ae8651110a2ab436e488f80ce04b2446c63510c219d2426c1a31099222e2ff86cc910b06d4523487d85be0b7413881d490e30e2c18183c490cb118c1f248618c6a09ac31d484d84ce074a423c2bd07160c0c0f382eb0f1b1e341e2483d83662902419c2b517711e262f58788905b179c555401d90da0072415c8691079209642e8832903b2214416481b910220aa40cc8891049205e43e881c902b219440d481390b22062403c851102d200e43c88148fcf21d440947df90aa201a3eec86110051e8e43887e6851f21343ef426590961f7201dc029007500c6424803083b3007c3d1408b805a0762025c28f04c90126014804a806700a40244021811e))) (q (q (ReplayFast.packedGroup 6 0x1ea4549887910360e8e00f88590056003c006800b005a0b7c6708851064e1f7c36685fb074621d243cc85d05d60bb400f88590056003c006800b005a0b7c194832b0fbe201c0f380d710f21b0c00e4cfd8a6e1b7a07bc85d05da007c42c802b005a0b841a780f699f70b7c1708329069e2f6c3ef4bd986c22f6267cc3ad068d2a1e1b082cf14db09641e2486d848a0d32425c763037505be25185ce803f007c444800b001e00340b786bf00392126383888080531e9c53787ec803f002c006800f14da20741b2886d10a205bc42e82b505f6212c424802b00520e5400f82ed01a204040c083c70f521e943c38a5d05a21bbc54581690142037a00fc3651096212400f878f0f2229bc3c287a9108227d43f682cf19e20f1c37886ef1516098423e81390502057c3974a6d90ba1c1444483950016003c006816f003a0bec384881b150e1b3440f8a5d001e003400586c314da200a67bc2970c6d33a63b681f090d30a841de416f90d205bc6744cf3848a0eb41a6416f801e0034005886d10a221a4273816f065a1f7c42e82b505f60e54679881d19ea1bbc67c8cf705d533e63c7879114de1ea44fa869f19e133de007800d001621b442884e702de0cb43ef885d03ce1adc43c4cf586ca0e5415a82fb108221143c387910e460b3c175820b19e130d629b8559186a1fb2679c70910d133c61b283c499df092c1a5486990d2003c006800b09fe206a614c2b505f60e4c06e82ec836306c46144bff86c62ffa559c2fb07162aca676c67b0ddd05be015802900160414084816f01e121b6007800d001621b4670881a90db1c24005800d001e20741b2885d0d7221b406b82b505f621a405e82d10f0628141768ceb872a33a6383888899cf0b443c388350fd92ab655686dc874700bc01685e50b8105a61d182ed02d21bc2672c0a3023131a61b58c688f3f1c643cf4ce38016003c006882a99c314344344cdf8a7e1b6a66ec2ed14d729ac16844a18942336e1e9844e950f1794017802d0bea2a1a66cc57b0a51335e27f882a99ab1b34669c73f103d29ee0f3830914f6222a533c6790b2e299a07bc0f7078d04de1e5813707890a2e153828b0d4933461ab86dc997300bc0168cb8999f0e8414586ee999b091431b40f783020344015802901ee04044284ccb872a0baa664c5fb036a2b6656c86cc998f1d7c0dc4cc58b2616543874cc38cfa2dc2660c1810b1932fe1558870997b10445824cbb87e60fac5064cb98c7a194465bc5c310e932d639f882e964706dc5914cb38cc619840354cb183ce16641778caf81b61c52656c413082a27ba655c37b06fa01aa654c38b05da1e543594ca787be109a652c4d10e81328e1a4826906991e2615a83650f1132861ab87b2993f1a8c52a86cc993b05b42c64c9b8506065c1194c9986920d2c14c8b98992f073c2de4c95855617fc3544823872a0ad441189f498ff17e42c8867b0b522dae5b48a9910152bf60228b6b0f9911d636e86db06d20d9c23a8c7494172d0c3c385ab0f631abc16744e198fe16a2215c59505721d021fac1af14150fbe2ca82b90f5d0f06328858f0bce19f421586ef07de173c3fa8ae914de203436e83c10d490fbe33e842b0dda179c2c7865107de128c57e880d10162d0c53785a90db60f441fa87b709da105a1fac4790f6213841fa4afd8cfa10ac37684a307de00e43778c9502d6179c2c7865118fa1a8c39c87cb15fa16a451288370db611d40224afd894611cc022442b8cfa179c2c78651108220fc4218b4315d229bc4078a410b52294c5538afd0db61b7463e825f031e11e409f87350eca27d40dc43ef8cfa179c2c7865107de1bb442088431686203c21585a887df19f464b867d0bce19441f7842d0d450fbe01c867d0bce163c328880d101620245a18a6f14ba29042d48a530db61b74377825f07de04fc64a87131919325e2f38c7d101a2d0c27c88da992b19f42f38651051209fc5538c8f8fe61a92075c17301d532362518c6f82d627b262bc613008e10fa50ac597142930962da85b709212c562fd86cc9123004c00a803c90a7157455d479b8a1e14144cf46238ab226621acc4cb0a3503e607c8001071e2244464835d056e24841ac892d0c461bc41ce86ef151619dc33d867d125624a43cd8835105e1e1c3cb83390676059439980770e9e1e045ee82d506b602ec08d85590d72248a3cdc35d0dba18f432889270c6e180c62b462390a623241ae82b7108220fc3c38a6f0f322c4c36e835f06720cec29b853f0a8218f432886410456249438c8735124e188c495435992422244464835d056e30941ac8835105e1e1c549879714ba0ce419d839d151605944f68761177e2c521acc89110a623241ae82b716260d7c29f85410e261e6c3c3835919191e6e3cd884106760e74545816513d931b651682d0984b248442988c906ba0adc3788841107e1e1c5498a6f0f322c4c1af83390a7e150439a8765162a0d665de84ff06b12f760c8825304692c564f082cf0322094c0dd4885924613fc49047e38bea249a1acc6c7124506560ca81ba800303e41ac8bdd071e0c340004515826a150a000c8850fc6145458a80010f0631b2000cb130a820d7c29f87350f020d7436e86410a6e0adc3cb8a5d184a0ce41ce8001046931b628a8c8f1625145658a88850a292c5615b8a4d0f0a1e9c6364885910a) (ReplayFast.packedGroup 6 0x1ec03c806100be01f458c88e1011a2bdc2c688470aaa14dc26580e909ee29a437888d301ce0c7c0808387170e2bfa27bc09b11f2018c46388fd0aa623d404c809d163202342c6807900f601f457b88470a6e132c07488e115ce210441f8a9314de2afc36687ed11da17cc59440e98aaa2c64470809d0132025c0848107016e03a427b88d30a1229a446c884108761f5c1f384e48aa7231c47e8063013623e404e80990aa616342aa88cb06561ae435d8d1a919701ec03c807d186e2c5c192832d11a6232c596ccf514d12c5e04c809700be042408380af01992afe58b809d012e2b9c28486cd11b2179455f4b2b860e0bc2397c2a70e5d2bd632c82a90d49231e38388f509fe027404c88e1011a15cc2c6406380c6140446348f1860a02f41b282b514d6233a474c68507421bba031c8c7013623e404e8099012e01ec03c807d00c623840468b2b11ea163438385550ad223f44238537165a23a428588d915ea183c476869d088619f41fd86ed08ca20fc5378b1d0db623c431e8634965b349c4768af50a162362595c50d118d2c6e24c84a50d45026e04e8099165a1c2438288f5175a026a46bc67b164d233e1ca8a2283f7118c294409b91fa2cac474809b07120e541c788d311ae233c376867d03f52bde04e809916361632467cb2d00f601e403e88411526233c6228375186e0c4457b48cf9086203c4208a9311fa01ec03c806100be23c433d8d31119e0dd46868a810496005c0e4812f05b6151c18e86e7119618f4699c5ff15b934c618889e303f71b14476409b91fa2cac474809b012e01ec030807d0de221045748a9315ee0be418383190622234c46588cf039e08a40fd82db04421794476869d0dc60dd40ee8c1b155618dc4784b1b8ad22c6a57bcb1b1a62236457b86cc9a6317f43664b2b8bea2c644708ae70d9a207c52e8a69165534be12e83c49a5b04ac1a54d2b8c8e16aa690c6511a4216a2694c5370db5349e384870711f20f0447e4d25825614ba691c80b14de2c72690ca25106e1b6a68fc2bd184534762688bc31101346e04c809700f234660848107015e03c268bc441194e110a68ac0771a271dbc0f74d118cc20ff431a84b707c9343e1ab894a9a1b0dd41a34d0b8c7e189a684c94b12e628044b64d07908a1c8c1e24d058032032a624c38b057a21c462483389a07091c31c4a1785be0b6c0a78a169a030b6c1b9c37106e601aa67fc2df05b616f42e0814f091a285e13a806a8c6318c41398a170cdd33ee12286970c6d31ee1a585270c7109fe13f8c7a94ab0d241a6815304d201aa26cc2ab11162954352448f891e054c03544d789ae136267bc8d30026004400a882485031bbc5458875050227b2675c027004a16c2671c02f057e1c52659c9e1145e2b1a655c8c700260054008880698df0ad417d82ea98cf19e44a14bfd9336319c4b2472f85521cba005c00b19552246005889094eb002c53a4bbb801632ca5afc00b17f928c60058bba8103002c040407f801601fa01ec00b0079020e0058082807f002c01f4041801601022a8c00b0aa119be005866e943b002c50e4a1f801628c250dc00b143d01ae005806a9433002c50c49ff801627fa3c4c00b14350bf617e8788939f15643764849890211923fdc26f055d1e8e15282228bc7051c096456384ce09221fac301056a2d7c366428f893231ba007c00b051e199c382855100160a3c4ff837d0e12206c32f85630fce2064007882513c20fd433e86c51005158e17c831b05ba032440343f5801e209440c881f14ba0fd4675400f8e12206c40c865f0fce0c1c007839514c22782007c70510320e54005865f0fce1c2440d830713c2207c52e867705ca0a3c4ff837d0cca199c01f8041103219f440185e30d8600744408503001e1e8c40a88b50c1a15540ea852b139e0b821fac00b051e2c9c3ee837507ea197c33389ff0ac61bd444085550f4604941a58633143a14b22b1c00b06ea00fc01e8389072a2a04412814505ee0b8418e81d487eb002c0408b990ff61bba00fc56307321bd2007c00b103201fc040828f0cfa19ec401881713fe1b1441283bd072a2a0444081250f4500361f983eb07e9002e00f800f001a002c6718849103613fc675c6c7003933363498ccc99c3156456d4cb986c206dc16b4cb784020a7c67b48a18d0e1bba444c3990e5d22062ac86f090f314a425c863490eb05740af86f090bb0a4c15748598cf22156155836516e1212635d801e8f2b29bc3d340f7851203da1d1c199031e0b3a07bc27d078900be160802d899e1eba015c0a11419007e005800d001e007c42c885d01ee0af43ee8875103a00ac01682df05c20d3c0178cb90db900be42e802f11120e543ca801f10b220d441c8a930e460e8c1e2888105560ca442a402f81ee2124450834f00160034007801f10b2217415e87dd10ea207436e863d005e00b443c8cb69143007c42c802b005a0b8243cc00b001a003c00f885910ba0af43ee8875103a194436e4875805600b4428c37505c121263ca883515260e8c42440f790ba03dc1ca88890016003c0068705103a32e4007800d0016214440d879507462084537801f10b200ac01682e1069e1b72428cceb10b903de07b8795803e216417c88a081ef007c42c802b001e0034005802d01ee1e443ca87a910520e8c67d888081ef003c006800b01ee)) (q (ReplayFast.packedGroup 6 0x1bf400d840108461204681852d0d320d142ed81a69be316dc044801b0d8e14a429586c308ae0d1420081a70c2608126f7cab70b51378e2b586fd1bc61c2a6f6c56b0a5137ae16d82e1064e032a6f4c9cd1392271464189b69bcf262c4ca898f190626426f2c99f13322b1c4ce4de38a52115c6f0cd990dcd177e49d89450a0624da211c5b70036100424084870a5a12ec1a284230bbe069a6eecddd1289377e4e289b7062232ca6eec933128624fc6edc307196537661bc806a9baf15bc0b8858c9bab04940a7834a9ba727c41754d6587821f9a0b9c3731ac902ce0b980b301e137464df8537134d29662f484f714b21b326e7c4ff0ad2268a6e6c1e50d1617426ddc0131b7529ae2cb8a6a83eb07040fa4dcb8bea0c4459b89f69b93254427f894e9b8f13fc4a84dc583960b8a472c11311c92f6e18c8bda9b87190442a475d8eba18fc5b54dc186ba2afc631cc63067536fe0fb82f69b7b143428489069b77004400a88189b7318fc5b585aa9b6f1d8c3984db585562dc26d9c14d031936c600a8011002600726a7c8270c82353a6d7c5ff125136b653c833b182314cc608426d844e089413682ae9b57074450b85c29ad715bc6b54281831e0a0c12982809b53032416e4da78d9a13fc4cc8da5860e3566363895499e314dc28e4c43891a01aa2e5c52b0a52049422e806a850307c46ac81ba80570e542e58599005509761b287a9106a210467883c713ea1fb412e82810272310a6d1c7910e82166458f4a9f878a2a7c1674b9b86ee2e6a09ec31b060e240a015c36505f60ad43778841107e21143c3879114de1c8c17582ed0fda27d454382d1074604f423e802a9b43070c2e04b3b8d0e2cec5554d9f8cfa266a6cec1c105b535de1c58d768487090c0094cd38b2e334a6cdca750dcd36661bc8d9786ee01aa6cac3191245364e208855912f134be1318d2e94db097c5364d9186060afc0ef8cca9b1f1b346c6ca5f164d18c617c82df1779017e02f8630891f017c2474a5580be295250bc05f142d340602f8d0099ff017c67f400b80be002a53ac05f14e92eee02f8bba9463017c518401380be004a008c05f0021005602f80148aa3017c2a8466f80be19ba50ec05f1439287e02f8a1e8067017c019406b80be01aa50cc05f143127fe02f89fe8f13017c3c44d8b899a133c4f84a098be6079c50486cc9b1317a40db8a4104c60b3a6c3c58f0bd216a26c2c31113c5360e15b831119a7334c4f14d818e62043439e4d2b8b2234aa6bfc27305c130b602f8015185935f602f81cf192e17042468a169af713fc4d14d798d5e0bba6bbc307026a1b321b9c05f06e502e63e587cd0f9e1ce438981e901721c526bac05f13fe18da617c05f002a30ba5b7cb6f0d452e7e0be8b9e9ae72bac27b48cb8cfa232c5534d71872a1bd256cc5f515b135be02f8011002a003a6b6c6390c6a0a6c12447dd80be004c00880150fb935ae02f845d00d6152408f852a9ad3070c5c04d3182e634c26b3c64112853596092834a9ac708fc31b4d619202143449c4d5f928a0c1c4994d5d808e34626adc35719f935663b4875e9aaf132c3d74d55927613fc49c4d5386ce0aa41e24c558e2e1d9209ac8290e46207c50288210f3229bc1ab82bd14f233441af84b506760ce423e81350c821cb407b819718a9339628e851902ca33926a8c04708750bce1cd82bd05e5353e40786a496132c2436d4d4d8db6182c5344d4b964e182c66841f583ea08926a4c09f0e1d351e02f846308ba0494095806b0c6202026a2c3c11281350e6688d418c16231269fc935057a24ca241c48308cd34f617d8aca9a7732d436d4d3985f60c3448d4d378a6214a40a4812c9a6b19444b44d31816604b2633c939128213e449b489180be00444484ae38b1e2b8a611cc67128129ae6118b04944729ac5114d2780be004c00a80111039346e023822698ff0a7c5afc05f16bd0bf632882fc94cf17c45334001841200025a4c63f18fd233e18288ce9173188445c4b2385fe2d22325c64b16451a6e02f814500d51a6634c80890d352bf604a8afc984f132c6134ce38d5e338a688c65116e10036012800c94f717cc53d4cad807232b207cc2c701f12f8601b8be088ab1154688482385f6208a664c31319912f9e43b8be69a170ccc45a4cbd8b22342a5ecc30d17b131ce2fc8c72960312e45804ad78b2e2b5a41ec5eb107932362f78cbc851f02541474c1b807232320cfc257033d2ece14b8c1a8ac7068c2b140eb816603aa254c43f0952110a5d6c05f0026004400a88029543017c5504b5f80262d7a594c1d30b852c660d483e70b7d2c5e1c486ee962b0d94581c2fb16052bfe1a783f48df71bec2944af786ba2ab2573c357197d2b5619382de8f170d943c54abf86ba1b7212dc39518dd083612f825b041923f61ab8cd10f2a32fa47cc1a303a91e7e1ba86e686df1e7c1b748f5949610ea476c0db05dd238651288270d9923761c58ad491b30ad417748d38b2a063c2d548cb95d61bd2463cb0b0ddd154e394802089ef163c2e840e983b6069a073c6470b222b242d5834f03520b6a04ec3191629026e32a872c81330e542c785eb03ce2d842e840978cf62ecc5b4408d83ce1fda02fc05f11b901f609c83c680f70d9403cc2b505a1018e1b480618a821b7a02fc8c711fa154c47a809b11f2018c04e8099012e) (ReplayFast.packedGroup 6 0x3872258c0110962349273dc81b105639e627f801c9c4b272c71286cc9cd713247354e43938a25744df8a01125d299e5338e431275299e5a880f912da37fc4a5896b14ce2472721c9351266250c49c89191c86250273bc96b1a12247273ac56b002a004466bccd71b612ec67258bb09ccb39b44ca4bfd89020f8420043b78cfa25aa1dac96f139603e44a2432192a22ff449142f59cba186c2db83890bca0ed41db83bb01122d2c732855506421b9c297834f028e042c70a812d00321b1c36782f505be2d7472b84010de2184c420883f15261e647348e73977e1b32734c96f128a0adc19d4e1d84ee01aa190ce650aaa0ed41db861b0b6e0e2473486110c1e15a41908e1d12e2273407c89469c3b387473686f1108a1c8c73784fd12c224dc5e8891e9cdf259407c893a86430c8416d834f1cde39c64c98b25964a2682737ce1d1cda1bc441f8a6f0dba19044bf84fd133939b64c284fd134538764c789631c3a2652735c641133939a61da870a967f15546e78e4b12c62cfc4904e679af62652732ce5d076a0eec0448b4b0a51398e4e589c31302267c4de88a108222bac56b4e618c8225b237fc641138d0ed637f83b49cbf259428389049cbb021c5a58e189cb70adc1a8833a9cb3165c5e188a09caf391c4ca43b58d8214ac2948175169602241da4e5196960f840414e4f9346261428189ca9c9327144ae8947134226fc48a868716462bb437b4e2592be0c044a448b1864e0b7230dc8b10e120e0c29486ff0aaa186c07483e71bce14a437f85551c3215a42b58e4f1c8d22c630d8e49070638640748389116239447298e571caa15541f385e51c4a101272bc6bb1ca139562b580149ca70e0c2944e5191620e0c70c83e70a5215542b58dbb1c9f00540088c2d102e320c3f34e4d903638c627f8db091630e0c70c83e70bca0eac4fd8cf7002a004469384051056205c3f386bf0c8e36c445887eb148a13fc61686090c2a30bc5d68dfb83ce285230dce4907060e241d683a70a5e14a41a086e70c35375e4ce8501122131c618882fb12b5186e1f385e50c3631c430486151c6131c62aa856918e1186e2aa85e50ad231c435b85e51bca186c6eb86f1084621040d48dfa9bcb271c71c89a3138226143f58a45191931c66f38ddb18e21bc44208b431bca13fc6294e4b89fe14244bb488f802a004444784069c930e0c29486ff076e1aec1c185290dfe0edc2aa838907ce17946f386c50ad22d34638ce470de221045a18de509fe26d463889c29c8f268c27f89ca9c8b051c6984e258c1218547124e1581623852721c2bd0992299a720c9b718e2271244bc8970db938fe4f48cd09c7b264c27f89a09c7725fc284898e9c7322f44e64e37886a121c2044e3580ce01a41c24e33885e0f7c2024dd7969a17946eb89b7139a2714378863f1bdd375e44b8dd70de2210441f8b4314de16a436e8de386ca24fa6ebc9b9129222f44f489f696930c1c5994aa1930a140c4d14345912e378c4db40e9868a006c6eb80e90b6e2a8414e8013025205f42968b4b08ba091c20086370c0a1a7214ec29d156f09040d34aa1875a0ebc00940e99bae0d1400d838907ce17942038383080a019c0348d03086e14a40be8013154209041d683a716922adc30a8e310f3e03a2718c5551c4b2d347128e2d0de221045a185a9112e378e31f89c4956f05f400983a7075a090455085551a06005c1c485e5156e1e7c06681a70352076c10c856901e204146f38ddb1bc6387c4cf8e2f8a02244a70fc13d0d99378e5a68821103e2a6452e85ad1bc61bd26edcddb13952ade68185550712179455b8de71bb61bc44208b4309fe15a46f24ddb9372271c6ed895e9c2f0be416d4df7939a26e46fb8e16969309042aa85e50c1218346f386c3034e06a470f86f110822d0c6f284ff136a24b45a489c29c3f26e44e389cb0b22387a716c927136226cc4aa8e2b91422bac5004e29969226ea712c931139a27044e3895f117a079c3f58a451429386e04e89229c2f02744984dd7868a386c21a8e250b6e385c5a58e271bae004a713c2a1053218da70bce171c5205f47134e298a5a047c713c01315420a640d34e258036101c1c180671c2d388e1ab8b909c4324c44e689b9138225cc4e382ab0cf20d5c6884e1f8aaa16b43f58a5d0de2373e6e78994956f2adc4e54e1d8c82350a70dc01b0802019c2408e179c2e38660be81750a59385e00b812d0a5d38560a2812c95a7268c4e08ad31309384e0a1858c9c23250449d8943191a24da707c1a70d8208121a2c3450112021c37e83ba9c1b24a44b58bd112812dc670584ff124626844cd8b711339382e4de892d138627245b8c2ab0cf219045b84e09820a041c0a580cc9c0f165c2e84e05931e165c4c64e0393922714497895d137e380633c8a7b8b2e29ea6ffc9650992258a6fec4350b1937ee5a68b4315d216b44d98999136225ec2088ad69bf32ef43664ab7938626d44de89c911422adc45c4df7945e22f2615cc2b1385378e4d98687136136761948d9c88470ca416d42fd926226e44e0894905fa257a1a2cde30846183c2b583449beb37d44d145059306268428289149beb261428289168847378c37e801b080e0e0c2028487085e18242b58422969b2d344d98597136137ce1e0893e9be326844c985db8a022452211cd030d3212ea1a2cdf10b6e)))) (q (q (q (ReplayFast.packedGroup 6 0x1b34773c81f14ba3b965938ee389fe2592758cd7b1c51390e7218aeb1d612b4e4b989c7138224c44af8c19057a079c2cb8ad30e6d1e6e483879b0a0e25da770c38f12c13b6e3788edb1d553b7e5af889105ed3b7618f8b749db71a1c7564eb38c821a92715c96f1d6638aa76cc9cb1c03271c4e089311c02257a76bc9cb1dab265428489849da70c445a04ed192da03e44a14e0b9c1625bc1ab89c89d9f15bc2964c17982e25ca766c96f071e398a569c7f915a53b261c7896e9d8b25cc4e686ff19a1306660c89949c9b3b24376487988c221e2722c3111291386618e82da972f2e5c2a1424397fa100430d86350c720a6c03380170486021c34e4dfd8ad214ac72284fa823f37b42b7811f0a5537b62308dec9a1718dc63f8e4d0d39336638589fd8e0a27f22bcc52b0a5e15e45a54b759a1638645ba8986846b0cf419d8285046927f64fe857b0a5633640b68dfd17f93a9e0088123047201aa3eecec5185a004c3ee8d2719ee07641328d7696e3293442b432192ca25441c5832093fb15b444785b70bca1afc35e85290a562ff470a8437086a184c2c68143031a34c408282f90d8227f4701832f05c20d3c70586cd16e204d646d886712c6253c6df813493fb27f472f83ff0a561be409386371d9a01ac11c8ea69d9b0194091808104913a964b7892d137a32844ad4e5f97fa186c14d80129ca736dc0dc4dbf8716253a64ec2ab124d318615e895a911f28fc4478c4d18c210d42b78c9d0a5531b663686cc911f223c51f84070706019c034852f025a005c6b647038e06342e4cf8e2f13211c0e381881f1c3d1c0e52e8e5f1a161c0a057c0af0079223e7528a3f01d2394c2b6856b0ad22d2c2978177080e223c766806700d2186469886e70d920dfc18e8dbe9d9b101c202806700d210dc306812d1a62005c37386c50b060dfc080887d866221f2765c56f1d71090e0968243097214b214dc635053618e2764c67d12d622a44ab4d658022349c5d680131aca36ea763c1f3034d3b0e0088ec29d8b1a5c09380809d87349c5d680130fce19446c3411f810a1a7408f4ec1810a1a7211cc697047218da5dac9b513922ed44de4ebf8782255275ecc711bb93a96752870a9d7715bc69fc56b002530161ca894a824f090c31b411f823e049c602806a82ef14a40bb852e980b301403f4b5196a234fa75cc52d193a04b26e7cdcf139505de0bb8e149d6f0be45c94df79bee272a483c90b0a06241a75ac30718e224ca759c39b12b538e64dc89c7139a38e44f48b469d6325c44df89c512ba1a1c4fc4bb992aa25645dc88ac9d5f0e3c4b44ead871e25aa755c38f12d93aa60da89469d4f00440964afb92e22724497895d06120e2c57d4ea5947e0e0c37d49e793ce1b7c5a38b5a9d4719f433d89ba9d1738445888e8a81d31b3c0744ea18ad612ea74fcb4d106a20dc5a188010b5226cc46089b09d3b13f44cf4cef874e33ba380c9b5138616443804e9b847e18e2604cc0913313a664e18981137a267c4e48b1d1622323274bc9a1128e257459189149d2b15e434a88109d27389c11f86370c72118434e4e2b9396270c49689bd1c56256a748c64112b13a3e53788598fda3a2a37ec9c3125a26f44a2864110b103a607486fd1ce939be73789a28a43148431a84b90d3928261848a089d1b15240354e619d1a398436d4153931e054c4ca4e8d96263a2e58e89429d1313f449b4e879322267c27e89809d070b8416d831f0195054e450898c82a305440a982e09cf70c7416f4e79938a260c4d08c8d137d39d62a3870a9c9b069c0404e2992c6265407c89389c33143427f890a988f02d403f4bb58b1e348257dc97112ba26fc4e48c47125d279e53c896882fb0d140be4701936a34844e443bf925238a44d843ab931e0bd627f899c8527264c4d084ff139105f654c8a6f0db63902074c293077e389c17a80e90e022ed40be84b10756183c1fd89e71cf50eae5da817d05ea0a4c1df8e2709621c040748bfd0c6a12e400a881515f60eaa5dac293077e389c2db82f501d207ec51385291d0620ac041803d0082117462e8c2d09f639e2380c70105ea0ebc14983bf1c4e16dc07481fb144e14a4415808308ba1afc62e8e4c96030dcc17049e78d8e0ef2381c9a30a0e245a2bbc3070d990efe17a829301d20e0c70c8d250a520efc31a87030972005420280830aee15a473d45778c121a721dfc2a113ce02021d5c01107550bd614982f51c4e03a45da817d1602005430d860f02fa004400a8577077e1b1c73d4577802230b42bb8e74976b0a4c17a8e2701d207ec30d842f0c1e3a0c5da803d1d0b13ec73d4bb5976a0042741c1750a55186e5fe861b08010bd607482f505253a0614388409cfb25cc4e0894913c60adc6364e5d936a272c4e483c113790bd61c18e1905ea397458085289cbb0e0c447852e8c3701a46b642f5854218d2149c2f505261b9c1a0837706f201ac240852e8757020c40d85030ad236c2149c0e90c3616dc17a82931cba0e242f28e7d0c0618443078bfd1a4a0eac35d8e7f002a15ac70e4e7f904a206440b87df1c56200a647caeb11410eae69283ab13f633dc00a8d27175a30bc40b8dfb055619e43208c8e9cfb03a430d85b705ea0a4c72e8e7d1c3a12c472a8e7a9cfb15a470eca271ca214a2149c08905320a4c5a58d250a5e02041a0812507fa) (ReplayFast.packedGroup 6 0x14a45d784450d8208ec0df8e85068e07741a78377068a37745968ddf1d3e225a623ce5f0d912fde4ca8bbd8a1a245a2bcc0af100e16dc0ed85790e161b9c1bb8baf0ad615a42b78efd0d912ebe294852b090204940354b2d965a256a5a5ceb50d9a2084413881f14de1fe452e8b4b1d461bbc5888e0717070e544ac4b4b9292271c54489cc8df72efc5a04579815e201c0ed86fb0af204942db8481169601ac044823b1c1e184c5fe4b2d93863a544e4480783b602bc0a880e90bca38742aa8bf31a4a206c4098803102e0cbc2b688190d0e2d02197c03d007e0be418082f71049076e05780e903b62ebc666832f048e004c094834c865f076c05780e9065e17643738b9b0c6a0de4240806a880b02bc2e583770dcd0cbe19788070c1a1012403c1db0d7a0cbc057815107ce179440385550d8a0e0c5de4807944e206c40987df0fce20741898bf711150cbe0ed80af01d20cbc2ec8a30865f076c0578ccd0d8a18143038049175e05445968c4506ee0cbc2e585830ad215bc2588db11a3220ac2808806965b076c0578ccd0d8a1af43038baf02a203a42f28b830aaa2ef4240852706920d34134806b029e2cb40bd8c46965b15542588c371b7633dc6938b2d185d2ef669286351036206433b8bbd16812e0e3028bfd0a51177656d867b170507fe11d834706ee1c2a0edc5dd015e05441f38407080a0e0c034860d1a4a313429481db0aaa1af4641856b156e07fc0094c8390361f9c40b8c8310313a1611d81a68bbb181430380af0b6e05445fe8d25189a14a435e85550ad61b142f285dd156e3bd440d8817177a19ec5a04a358c8228d45c84a6b856a29aa719c213054538b6754892e842f085c1514bf78ca22fdc4104b11872a255a544c3651721148e123834c83ab25541ca8e2c82a302bc07481d5091628fc54483730b6e10bc307834706920b8416d81510256148c34d80cb01f608ec74241d5815e03a40ea83e70bca2c4420384051c6e38cc0348ecd0c2a1824692879f0e0e3b3c73d8d03169a1a647508d6504820d1c1a78db505663a8c1df82a303ba07f42e88e210fea29bc44b49e9917227a45644efd802607f455b4efb872a256a767c1291d9d3be64c68ef789fe266a73fc98b1b8713fc4cc4b11815e03a40ea8d250b6e3b3430186110c1e31740338487069e34943cf87071cbe3bb435d852f068617946da8b1103ba069c77b8e7e962317946da8ea31b862c4453f8841107e2ba45378b911cf12c464ab895d142a2c445c84dc392fe26ec4ce89590822370a6dac9cd138224c44e386ff0cf236d277bc39510492ade55b80129deb206455b8dba9de725f4281899a9de3256c1ca8e629d9b02bc3cf8ecd0e153bb668180831dd718d414d869c9d9b02bc07481d50df53b2e4e48eb9932614244c14e95972220d45748a93142a15dc4de4e5193ae256a0eac48107060dcc2db834706922c04095869b047e08ec72840af815e1c240ea4e7b8102020c03f8d649c4326fc4db892f12ba350633e809897730f044b4488f94ce27320eac1d5015e090c20286090c2a0e0c51f888f161a179435d8e211a82390a5acc835105e2d0c5748a5d177227e473b41d5815e090c20286090c2a38dc44780e9147e0e0c203806900ce38d41598b5903aa068c0d080170c723b2c75c86990ad60a8c6b2424384861c240574e0b92e6270449887b312bd370e1ca8b629a83299c6a080f906ae250448c87b31265350648e896b12e624d44b6867d1b852e4e4ac89bb0f6624aa586c29b10f22c32533c973138224c4650895e848702bc30786030b6e223c62e8a890486183c5fe8a890b6e183c30886030bca38d45ac86b90d76299c5694b5982ee0b82447c707015d121e17082db0656032a057c4870a8e121c44780af0c0a2a22550c72317a127f66a08a7893a725bc3eeca790c162c9a057c0af0e1508f633e8b2684733b8c4b140e583ce2d62057c4870916223c2db80e907ce179454486bf086e10bc21a8613015e15240358991133e13244e4896f0a663a947058a7904723a5441a87d70b1213945ba80b70202039444840af8916152403589fd0a6615b42c480af0d8208f2190c835177e2e4a11ecafb026a20d454989d30d9904d636f86db0c822d6a057c2391d2a0ac413b823d015e2efc366881f140a1b0457d813509fe0c82057c6c10df218d429282e105b602bc198817f018a1f724fec48b0a9201ac134834f0ada14cc2c489fd15421b042988e0301661b7c41a8a931c3e1b34706c2f9020d33663668b3f86322212550c53316961b040438e030dbe20d45498e1f0d9a0be468c49fd8df218da243c88f154227f42438cd90dce3834303834f0bca2ff459f896f1386272c496867b164e21143918cbf0d8a256a59fce5f167e14a2550c9fd090e223c66c86e71c1a179455089cb1d9a2ff472f4aa193fa121c4478cd90dce383430e85b70bca2ff42008b5d1cbe2a8473d8ea313ae0c2e18585769cf705dc73d4e5f8ad214a2243ceeb111e27f466c86e71c1a121a30dcbbf0d9a20a43918eed01f224641c78bda890f2ebc5fe84010c36397c0338487002e3b2a777c81f105229743918b271ddb24744a5839517b53bae44789fd19b21b9c70682429d63258428189649c1b179421786050c260ffc0058dfd076a2efc71486cd10521c8c7588ee90cfa3ab47064ee9977e)) (q (ReplayFast.packedGroup 6 0x93622f801484870d241a58299049508e638a877c840309c41c3412d937a2b5c4e140af815e122c06685e3019a1af4096417d802a04a4298412d9cea02ba074c4ff13150336057854704721c1c0be80af0916033420482390c2a101c00d80190706101429980e907ce179429885491a6204b404380851dd6080436a8e3905ee390c7518b5913cd05f6057848b019a102411c8615080e38dc1c18403080a14cc07483e70bca14c42a4812900d63a6c34c84bb002a08dc34c8345169a38e40be8ea3077e1fd440585d103ba0a8c15286a484730334057848b080e006420484370706101429983e70bca14c42a4870b0d7e090c698812d02da0a4c5da823914f220d454986cd1c1a2dd2121c0af09160334203870b0d7e15240358383003214cc1f385e51d361864035824306e6072c6f542438d820a4c3808ddd1d7a0d9441840fb86ca2512066c0af0a8e03ec38380af091610142db80cd04860f8407d86110036006429985e50a620524096806b010e0214775824d056209dc1a786bb1c16390c09a8ea3106a20bc5748a5d164e39da07dc0af0a8e03ea200c38f182d0c864b6897312d62ad44a540fb819a090c1fd80af0a6603ec35f85e505263a1c360823914f2275c538857682a3248c4cd899d12a2079c70340fb819a090c1f084050a6200640578149025a021c1fd83df0a663bac07d8e4f1d320a4c75187dd047103ee0a48d3109f50336066870701f6151c05740fb819a02bc24580e90bca03ec1fd86130d7e054419085490c3e01aa190c533064103ee06685b7080a02bc24585330bca2ff4200861d003214c40a4806b1d361afc07d83731bd503ee2ef8e9906223a6414986cd06ca29ca066c5b7080a02bc24580e901f618443078c5d17fa00641ef86bb0a620524094806b1d360ab42a3814900d6179435c80b301990ab61b98486819b1a6400d82030032033415684bb002a08dc151826f068d0ab60248533097a161c08085051d16216441b882f101e29741b28db51d461bbc35183951d2103ee0578547015e122c07480fb00d6049452a40fb880a02bc07480fb085e10d430f8699055a182425d42ad81d202bc07d83fb0c3e05443098405091614cc2f287ab055a0c8619082928903004c66b43218dfa0c8442c42ad8c260fec2f286c70c06380c76c823b1d460d1c1a789070dbd03ee057848b00ca101429985e517fa100474d801907be03ec1568e870526177c42c8311166d0ab607480af080a122c0328bfd08023a6c651812900320f7c07d85330a22139c363861d0bca3b2c42c82ad106a3a8c5498e24855b1a642f28859106a20dc4178a93101e297471281db0aca005411b82ad054612040ee834f16962cb22b2cc7d0dde05ac24984bb097a1aa4351856504fe19043f488b70e3503ee2db837316023a0c68080cb01f613ec3644907906a20bc5498a5d1ce6389477d86ee90f324840f3894e900f09bc151461f9d3618262928ca28c07010401e84fa8bc7180c30484088bb3270449889c712be25cc6fd879301c915e64b0891f12fa03944a644058afe02be36780ae843f15ac2b7801482f705ec456894282f722b45fa892a815f02bc0bd83e10a5108767558ead15561fe44138e731d9105ee05783e1003205ec10e852f189a178c373421d8ada1c2a0fccedb0dd907de74e899082f715b40bd80e9015e0f840df81f70a5e049420283f90dce0d0c1f385551bce1e7c00c80cd189a15ac2b480151c8e17942aa85790c2e187c0fc85830bb20a8c10e821f0a1a042448341f7815e0f84297812503ee05ea2bcc9c3136a18fc2bc440587fa07de6cb86e682f715b405783e1037e14bc0928c4d0aaa0f9c2f2817b080a0d146f381f707f21b146ed85791cbe392a0fbc5e507ce10142b5801501d201ac20482370c1a37dc0fb8373068d07de36281f68af3270c4da8c811159101607485e50c0e0ff4362806b0af20dcc20245799b9e07de2aa81f7128a27244e1892d12b633d456d41f78aaa37e440f8a5d03b72b6c0ed417b815e0f840df852f024a31342aa80e907ce17940fb861707f205ec035834f080b10141a341f7815e0f840df86990a5e049462680e907f60ff430e856b00d600541568237054607dc6234481846e38cc13b4405846e39520ffc30713b5076e5348958837f313443c829b002905ee5a681ff1d461bb4420883f168629bc44b8e40815f1b3c0df81db015e054407485e5080a05ec0df887903b603a4057880708090cbe1fa882482f715e4240856d0af2149c2918555069a08fc122806b029e0cbc0bd84b0865f206c409880310320cbc45ec67d1681201e2b68eeb0a4e0d222bcc52f068618e20bdc17b016910160df81db015e054407483e70a5214ac2e5840508c208fc2bc8347047e04a451382711a1604a467d8c2d175a30dc1888ec3145e278a2bcc1bf015e14a4230852b0252172c11f86370b6e289c0ed86f91a15085e092838683ff26e44e389e9139906fe0ed8579037e02bc40380e90bca07fc5f98c4d117a1b9c07480af03b615e440381bf03fe2fcc626852f0d3218641a1856b0ad2004c36481f3042e3bf245ec55507ce37a445e8897069e0d1c1208d3e917b20d44178b4314ba1d1c45e41ff83fe2eba0dfc0af100e15e40ed815101d2179430c856d037d320e4e189c913d226d2418c3451bbe20c436641bf87ce) (ReplayFast.packedGroup 6 0x7bc11681990f5d08b625184f107b2105a10ec48d019908663fc88271b4d05b60b68143828606320fccdbd1212143c4ba41d380d236aa070c319063623fa05cc0e11396270438585b30172197c0e985c312e606a40fb89491b0a28b450840b981c2178c07089cb0bca02e40fc832f0bb107e607089cb0e16074c53a86690b6a2c044ca80c9177902e607089310556272c18c861d085227044e385970cf2230c44388fb0e1617944a48d85104e20a440787f90e4632543528b05142a11dc24b863d0c8a074c3f48973069e360c15b8c6b07b231b41c68045017226520fbc1f90459038638585b314ee038432f85c3043226f433e821d0c26070c0e689811ada287422e8c4500d6051c0fb852a843b24b44b7865f0fd22c9c1c781f9108a2a844a242198b661c2c070865f0b8629dc10e81c3039a086c10c8d6d143a1174622806b029e053419b86c702122dd219bc45d00d6051c50e852b0ad21b2210ec5b30e16038432f85c314ee179410e422d83a22874622421d8cbe1fa41a781f9109a38a430d86370cee1b1c77441f984e2197c0e4800b08ba35b2070c1f9138629dc4b789bd081a0b9475185e5071e2c9c420883f108621145748799101e1c8c0968aab043a251407086130d8e398a070c70b0b66179449682ab0d4a1aa431e84bd0fd20d3c00583c50792152c24882f9062e060422c85c31226072416c810301c2206a10ec8f3117621fc2f282b71cb60d445e88339125a0a0c0cb822d0c2607bc4c0876d18a2103c6c041f9881a1c2c2d9821d03f2073c70c837d14ea170a0fcc40d03f2210454982578bca0cda0fcc40d043a1c2c0fc86690b6a1b1c76e8a1683f329dc4188eab03f2187410e840d1d461c2c2d987e90016152c2628491088a095a21bcb2712c5095e75685e504ae0cde3638cd884af165c0b585111042209c3fe87f90c4e18bc3638ad71556095c142819709462cb427887af066e235421b8232843b0874309840d0df621042a646fb8d8e2a4c5748ef31b0a38422a6c21d14ee20c43098ee1081a1b1c2848b94843b29dc2f2861d08523a8c7688e730df6209c40f880f0ff2297463e8831164e05ac10e8ead0512227448e85970b9e0aac64a84a30d4a11dc39c8c84881b3a8c53b870b0b66179459989bd12de38ac4e1895b0736184c2cb89f91302398c420883f0f222ba43cc87fd025a1744206840f16b22e3431e8a750c4e15342228e5e971b073c2e14b5992de23cc43f894513e30af472d8d3d02c2029c4f84b3394ee179459986131d460c8442089079526241a599cb3314ee1c2c2f28b5914ea16d41be8ea30642210454986cd1c3e0be41714b599d46151c373834f1dde2d64190838f108a1c8c2bb8bdb12352cce53b8ea30bca3ad45998321964e0c8253bc70b03a6197c53a85b5024a15341bc8a7710a22a0464c80c9053a2cd41de86c716e92cd62b7852a94ef1c2c0e98a7506f21534092865f0cd618f42f28b350c2629dc363834b069208ac14c8389075233bc73180130ad614b42228ea3171a20fc3fe862b075529de5d78a771de12ebe75a8bae971b2e343a34b358e16074c53a8379024a197c751863d0bca2cd44de89c30b2e0d2c1a4822b071218a44508bf39002210a59acea306922efc1c48b34975f3a8c5a08b8d8aaa14aa5acce7715d60c825a5c56909f5052623186fd03f614c40a48bba966f038401e4b2d91be229c3a14b178b6a198450b42e381920b8a57fc67d12ad2afe2cc85ce94f72c6c251880d15d22b5a523c96b123a25b453d894a920f1b34183890694531e145378abf148e18f451449db93b62582517c6cd15fe14245174aff926e0c044a64a2f92720c044a749fb857a28224f9c35d056e0ce24f4c59b1961279e47f850d1241276e284896293af079461f4907929a14244a745b38b66033242cc6f10dda19f458848319d461bba3c9c26b068d187e77d89ca896312c451343bf877e27ea0e9c0af0e16074c2e186fd0c3e2874622837900d611746928eec8c3f09c4749861f1889178e3098ed683a7074c4e5870b015e17942e181a90e0225242f18613039a393c50e86c70dce2bfc4af45e383a6272c76c832f8d8e399a109c4ff1329074e38580af0b86084c0e98613038607344c08a1d0dce0de403588591036289c0fbc56903ed074e10989c3137a1c2c05785c30d32179430e892d0e0221344a285470dce0de41bb82b3061a01ac0e98793098a06844ad849108ae1eac1d483a70025084e38580af0b861c040d48ea30bca20c430981c3039a084c10c8a1d0dce0d3c1bc806b10b20cbc1c483410a5615542b486f510822ba47698e10865f0cbc51385690d92178c17b432f810601fc04088131dbe0cba42cc56508b2160461248318e1602bc2e187011d461a642f2861d109a20c40e381a1143a1b9c1bc8bbf056601ac36684c5103e124452e8457162e1eaa418c5c30e02074c13887e98a8e1b9a3c9c1e714020ad43c98cca8f570d34151812900251c063cf81d114391bf623183e50c6a12dc77546d59a06091c0d384610c6e0a7c34e46098fa61bba2f1c0e116e9107620e83e48bbf216473c45b78a0a189a2c3c4030a5515962958529024a116403545058a661114294445f8256289c6518402886f1dec60d443593e6020a217c4030a51101e0088c2c880b389c5c644038a8a3a321dfc45f0105))) (q (q (ReplayFast.packedGroup 6 0x1b32116c4291ac236147518827103e203c3fc8a5d18fa186c20e83150a1a08b44c7441d92220c4411641438a1a2632075c0cd01d62dd208fc2b5196103ae05c86171cea0334057841d0a1e15a408f852b0286163421980ea8e0708fc69641a5852e069410343d99042207c3fe8a5d197a2b6c2228ace843708ac51c41098256020a066c0cd0212270c31f89bd1d4602e430b8619008e003c38585e50a8e086c59388a112de0e2430f86c706460f641a38d99098a1b8c05784911a2a10ea1ecc22b0096022c51c82210ffe07745748aaa8437179438140cd8bca02e430b8429001e04245a68ea30a2203344a089bb062218fc3f440cd8172185c10d8619001e042475180470e1623d431f89431b0a2084413881f15321fe452e80cd164e13146cc896c8437179405c86170852003c0848b4d1d46144410d863d07b225044dd83110fd332cc3668c9f1682208423984990ffa011431387cb0f7e336a1ecc63d11e90426007870b0172185c08489bd128a28743f442838cfa163c4a288bb10fe25bc1c782b7164e210441f878715d21d043cc8aa7105a0f647348339015a065c14187170ede1e040f78bdd1605287637185470cfa163c057850f1b3226444b782b7164e21045748741105a13242058dfd133d1fa608489bd0cfa02e430b8619008e1c2c2f28547043618f44ff86670fd225bc59387039082210c5a18ae9101e1c0a3f4c1250b9615ac2b78407048a0d2a10dc7e90e15042610d834f001e1c2c2f28511021218f43c488f51455042605c861704360d3c73a8619008e003c38585e50a2202bc2878d99145619f450e837f0316053c084810105f20c8c06886cd103e29745028b27126a29b44a54a2b91d622cc4a0898d1d5a25ac18882b70d9a31b4410881f017e1e143cc8a5d164e1bc4545873a943b287433e858f04de09c44108827103e2a6440787f914ba28145298c7d154e20b40ee840b044237f41918b27126a25944a58b5908260e545158c8094db0e54640421b9cea003c38580b90c2e18642f2812d03161b9c31e821b11ea2504756896b06220d4415b86cd18da208405b8799181a055247ac0b90c2e1864023800f0bca23d450ec6cd143a1b1c75a4a1d9b0a355247ac67d0bca20844138a99101e1fe4381c6a3097a033210dc18b00ca019c02385e50b9615a42b5856f0b02085417c86cd1042209c54c87f91df203362f2858f0cfa033447a4215820e346444883a70df505de5938a7f129504b64ff86e6801f02e430c85110bca0824163821516ee244c007812d063a1c2c2a389c30c7e26f433e858f04360dd44b78b27108220fc5a187fd0b56189c0d4844502ee0b7a10dc0b90c32086c70c412d938618fc4de867d0b1e256c30f83051142210441f8843108a2d0c57487fd101e1c8c2d485ab025a07ac31386a308e629b424b81b919b61f143b2421b81721c2c37383b9138618fc30b86190bca086c381400f842a2ddc4de867d0b1e1c2c05c86170c3217942a38d0b00ce287447f896f0c7a2c9c4208b43019a16ac67d81a9001d2dde05c86170c32011c1938215137a19f42c7870b0bca08744e1863f1cea2e341ba896f164e21044218b4315d2203c5bb4b8d938618fc02383270dce0ee416d8703937a163c0d481cb0b5601ac3f584c5091a29145c6843a8643397c242867103960b6a10ecbab1a15085638583210172185c30c821d16e9003e1be85e51c321c0c2aa81fb00ce23fc1be82db05c208540638145001e14b431981a6943b151c03388ff00ca28740b985cb0532091c2b5856f1add08762f28327008e2eac6858b4d1886002c10e800b098a011c2a3843b1a2a1b8c2484d1588ae11642134c438a8e1b9c31e82db0396310c0d481cb0b5601ac3f584c5148a10ec5f58ef89a17151c4ff80af1a161b9a5d5c3270192062c5d54d0b8a8e002c371850f898a143a5a5c6e7116203244ff43218e1602e430b86190bca0c82075cb4b0d8e03aa190c5690a8e14ac72f838319f61b1c1904cfb8ad2151c2958e5f083a117400588ff0cce27fc34d812305c20704301422d845a2df25a4c1cb00d50c867518445169232f440088430dde0c841c48d0d0f3e049450f4b49970625645a48830832729bc36e80630f5e0d9c39881930ec606e2207c40f131533be25e86a2999b14344874cb18dde1ebc14481991a2932061808ac2847b08f44b8414b8296053416e4c6b920a29e448a4c519bd637541704c4d8782264a623c3c113410cf600182c303220ce419e838d023530fe20983dc985f0a641a44c2d856e1cfa612c237068d137e54c878509be1eba60dc01701952fd6193891297b7118c43049db94f2276a5e8c45d1a052ebe0b9845d0c7105ce0b9806a972b1ee420b4b8d881604b219bc397066d2d6634684150b9d2cce1d483a7080d1076231841c95f30dcc37d4aa18122024c1e54a77802230ba516c4970b9d287637d8b9b1bb123fe00586e691f3236c27f88de8df70d241a381250df507960f2868f09ed222628689148df708fc035407d90521c8c4108a6f06d201f436f461b807200dc2e945e3943a172a2a6c68f0a970e5c377450f88ba1242207c50d121901861b68060819b17941f38af90199103613388f8866f018c444432f893e336a116c6870d9a29644108827103e1fe452e8ad711422ad4251839702d601dc39e876f0f72) (ReplayFast.packedGroup 6 0x1afc0164631854e1a04688462d95ba247230bc9bb12b2039449545e3860e25622dbc6791335161e20a8b04826b04d4287c70500591076622852b04f709c40a3806a84af0f141e3827b02b21dfa09ac5e5083a04d430e842904ae220c45f88f7137e25c449789c50cf2165c18c82ab0d9a209c414880f0ff21c8c64a86a5160a373423b8645092e01143e587cd0e721c4c1c6813689430adc63b4257805a107409a82570bca1b0435f8cd9104229bc711847996b62e4a12bc5e508f225ac48e896d0cf2095c1558d4e88670adc53787991cc2304455e4301896e12cc1f28082826b04d43098eb9026a184c20e85b3005a179436086bf1d62394418081cf0866170c2948485142e0c9c3cd4301945e208441387f91c220c0451444338a66100c21981d31d6e20d220ec02d0df21072240c0150022120220ec02d026a1284287841d0d822bea287c5b3010a0864282c6630a0910760168135094210bc2d985e50d82107431e85b5177615242958e15028e18c417086cd104229bc66889f5126910762e186350c6e086422e846304ce10742c3442f8d2a11841c2842e8a0b100c6b58528894304d42d984a10c26100c6f685290a5611742638e1300d5136e2cb8c2c894307345fc4479948e25ac33c896c88671b6c31e85c3039e398220ec1271d4e0202207c59711810e162308860843b2eec10e43158b6e1b6a09ac135005a064e35f8e3c826b00b42f2840f03260d1409a86c10d7e0e1209acb4d081e208453783150a0a04d2207c8eb10ee25ac6bb89570d8e3be20c9c02d0df2064a1c2c5771b91064e01686170c3208242f285110d82064c3668e1f05f23ad45d5838505b6072c2018b7b00d50e1650c82690709064e20781931041103e43988e712d235dc4aa419394de2a640c9417182e205e4083419394a60f64537832313ee064a1ecc65119a1064e2c78a6f1532235469a8a850dba064c6c343238db61b7c1ab8d34864335445ba431594de1ff436e88c116b5085610a89bc85130ebc22f807e8507115c035427d92c621e425a894e843b389c10cc6370ac6170a08fca9914de1ff408f421581ca256a0dfc35714de1e6466883390c7a30ea0c9c47904be04fc2a184db0325063600980150fcd047e5a388b91592191c695802708f20d3c09f825f068e1cb411587bf0c52128431640eb875a28c404040e388c606fa066c0c9116100f6071803c81731fe4407868109ee09f4352400d81760032016c0b9001e26e44e0858f1396230c47d870b0c2e10a430c82090bca00b44e3863f0cf2033408f89491c8a361456c8cb314b2327c413881f035e11cc40787f9140a1a9458282a707a203aa08fc9c1138e19e42a389b91396395c72f811f088a1b1c65e8ba51c3d047e19385471cbe0c84242800a819b271c33c863f0b1e230c47d84290bca02bc4ca80cd129239146c28ad91966296464f8827103e06bc1f983eb101e1fe450286a5160a0a9c075c497008a1f2c3b487b50e7207bc6148416819b26544e386790a8e1e7c47f86e7098a12442228cbd0ffe2ba458284ff081637f44d1402d801e02e44dc89c10b1e272c46188fb0e16185c2f280cd0c7a27fc09880eb129236144108a99132a08b415d802c81d71c2c05c8617001e272c30c821d17ed03362a380af0a1e265447f89491c8a03ac48b80cd017a25cc1a88e7c81d727042a380af0a1e23fc4a48d8510521c8c40f8a0510421e1454c8e45132a26e4461888711f6179407980cd12e60adc1a88c011b1239f405d822d0ca61c4c3ab84ff13461b1c4af8ab31a7a014e0ad8188801f1c2c05c86170c32003c4da89b10cfa22bc47382090bca14440298b4d136603ac486818d127e0c543668b411042209c40f87f914ba2b5c50a88a1094605ac144874309e2047c669418d8a8e0c6c366881f14ba22841c48eaf15021e7c092818c81d719f445788e70412179428880eb127e36141888821104e207c5a087f914ba2b5c50a88a1156a128c0b58397196213c43a140eb808e151c2f28bab1316086456b840b01d606344208a931b4d06365be88a10aaa0e247578d0d143e14a2075c547015e23fc262843a80a71794029893f01d6243418a86cd103e29742a389b10cfa2c9c4b480cd0cce172c2aa86ec81d726c4029893f0a8e19f40238d85103e29745938969019a19944ff86670f12062c2e585550ad215ac2b78d71042a0c8c4aa40cd8a8e02bc2878de080a7342c5d5840e801f014c07580cd001e251438585e51226264405e89bd0cfa0c3c0c6896f056e0d447408b26831b151c4e189bd0cfa2dd42b4818d024a14aa0c6c63f1cbe15a4222852b197a04a43fe818d101633bc2c6422d8b1e290400685a881d7014c4de800f019a1c2c05c8619041203ac3338b750c4225142b485e312de0d44141405380a603340a140538bca02e430b800f019a1864214822d083a3a8c6b0863d041236142c78821104e207c1ec8a99101e1fe4502804d00a601645208d870d4a1a8c30d882d154e06bc13e8497008a0f443e587690f6a1c3c39c81ef082e0aec1838393163d107605c86170e16003c066822d0c7a27fc0988d61085217946c283d98cfa20844138a99101e1fe45298a411b0e31f4351882d036e11cc24b8c748287050c487422d819a003c05c86190412185c2f280eb169a3a8c73a822d1282243c4dd831507b2)) (q (ReplayFast.packedGroup 6 0x3fa0a4c3291af902b605684db0866306473581488867136c2198ea3164e352c420863d1d220af464b86168867257c4e38ec5057a28a2059c6bb01650cd62808900821b0cd44ca40b38e0e032c5a8810d0166217c46a896b113a37fc4b9893512960e544b440b386ae00b421980b310d6237c45389511276268c33e838b05f6352c12e863d0f0e18662de81a9160510ce1ab8b5110ee22cc475898d128227044ab88c11d5a03e417d890f0c32097419680d10f0e2c0c16881a9016e16f4081818b177502ce1ab8b51005a144421984c90166215c44a88cd129224cc33e87b3164e352c3ee8919108218f432b86590a6615043a085bd03f61cb42cc859b0386352440940b386ae2d44059838f0cfa03fe59387dd107e14cc3cc8c12816700b45a88511086613241ab85010f1218843688a6712be305c48b82fb0a1e23d431e85bb0b7a070c0e6840300d635b4295818b17fa2e1c05980fe91eb0bec1ab8cd115ee08e441a882f107202fc3a087970e46166c47a833892d30bec12e87910e8200ac637443386ae219c46d88a3132a24e44a78dbf0cfa2abc17d825d1a9611f43c38659172d04365a88707021a217c46a896b113a37fc4b98935129625b41ca82fb12d1043638384db0866268c0868a2f133910ce51a84db015a13242194a359292308c517894289b727044dd8ea3145d10ce0e984db071e10cc59344db9d8a271c26d882e886710cc41f40ad931a26544c780ad145f19046a548c1871e2302515c2fb060a24024b4c96904b928a62cb8cb48c2f1e443a085970c2d287e0e48a3c943b2ff44f8c29b0ac618e24b4c5970e8123d66a9825681971ae40658993134213244df89b70b1e25c438389cd047a21043a082bd11431aec4ae40cb8d72032a30cc2bd05f623d2065c9f10196266426489b112d20d5c47388730a221c1c4dc85b31d5e1bbc6a587dd108220fc32b86590a821e6438c87350e9e1e043cd84f98f220af45b38741067230c40cf81ed05e5032e065896b0e0e1da2065c9f1019613e4450899a89f3032c38384f8819700b406586190d76194466888390e46255c5738a1d1251186635d80cb005a1c1c30c8a1d808e28641efc58507be110a50cc5290a560e0c0598047151e162c22140cb8196266c487865106ae1b7441a8791095e316a460c357056e2302257c2bd060a2b32065c6bb0196311c38389a28197163c36889f1143200b4065852b0a6216141c1843907c612bc2134a1989922d4450bc741106a0f624f8c98d13163134383899487bf11041ef8a3e8a2b30e428a833a92ef04d44c64911989a262a47ec74104b923d612e87911a79230618780bd050f0a1c12e42df899209ee4628145978e20fa065c0b105ba0b7c71a827a816302c40a280ca917324fc31f8942809324fc5b48918805b00b43848048843325f427e898c809301244c6802d04322f3c35c84fd13350866024802d04321ae44cd421980922634016896b0432255c45c89bf1362194447e892891731854450c4fd12f91fa625e8cc0809300b438380488f1b1e3463746479122004470440498fd2012401686470c1e18447148e6f1d122284308860f01f23992450c4fd12c11f9e1c589f089f31da427c898b0f6b25ec27e89988da71ed44dc462d8cfa27322d9c67d137111e60438ec087a7319c49f439f932a0e764d183358a02245a10cc6bb0059074e7518679138d01263f38048826b0f4c4b14049805a1ae401686470c1e39c4024802d0c8e184430785e50a221aec56981d312ee25fc2cb813483a73a8c0e9896d123a34243208ae9101a18b20e9cea3066a074c4ce815115d608620e9c1d308f10cd6320847884331bb4377839d14f60e7c59641d38b2e32343fa87f914de1ff44218b91066a18a2024c02d0c8e1ae402441498cfa352a024c02d0d76184430780490b661b4c0a481d3162e170c0e48d6d08c2117410c806b010a02040a580c70246346407780b484331a7410c486187e22612323c6470fd31ae40164647805a191c4c989a10e0e00b427e89830c2a273401686bb1c411f9e383802c8f6b26544c283f11bc9191e323898b133200b43da861509fa25ea3dac969005a249c1ab87b30f371aec4aa4647805a1c1c01686470c2a1da427cc6510782265427c89848f1311742a285288c8f00b438386468eff2dbc36d46478c8e00b23b4cbb912e5191e35d86198782223a0c6c011031913e671f84f887a72484650894e807f068401f438d9882248a073ca9914de039a118c8350db904d648f897f12ea25844a684c91a3e2802086c9a30d0e2672056c98f0d0e2652016c02d0e0a02b411881350c8e0432118c135139200b43608ea4821b184c74340ad826a02b44b78619041200b42f285110e0a0432006c0bf001904364da89c30c7e26f433c858f11e622ec43f89c919a20d5c6888835106e320c51a863105522d0c407880104622a14351840f08e60f4c24a8cdb0f8e1d9c02e871b001206e41c6810d05763702287c0db01763372056c50f01590f563608c610e8102b609a89b5139219444b7802d015a14ac08586c112b608e615e835719a20e2c63140ad826a26d44e486510bca14cc36d8bb5106a20bc3cb89c9136a26f45a18a8512de18842c7802d0bca0d5c31886c1117621fc4ad82bd07160cec19c874103222f741ea80ad04711b7e601899e8c8f) (ReplayFast.packedGroup 6 0x25747488cd0826b264c4b48135065613e2359c0ad0ada1aec4478619865213e63088d7c87030e0427c8709137d13e64d880ad0ada27042aa86511a850e0638480ad0ada0e044d184dd988e26621c0c0ad0ada0e042aa851109921374357858f136e26e4473887306ae27f46a1838f118a14fc2a08841107e29bc3cc8c390e5a1d243bc84f90f3513761c084c9015a15b42aa86bb09b9171e35486530089137626e82d50a2b3afc4ae44dd939a26e44af83570ca20af4267ccb50db90e0638480ad0ada0d76488899485bf02b42b6856b0ade155442b88cd128224e461b894904f20e3c16f86af0b2e166c384894718420d5c4fe8d430de6196429f8541107e1cb43cc877918950b7e056856d129224ec2aa893909920b5435d893285ab0af45e242918c2635f2112c1cf019608a41128291040d09ee2f38b690fe62bca11accbd0c92113a007c061046a15b44e5800f12de26444cf84c9137a155413d858f0b2e16642cd89b513860b5436b85470cbe2b3c0718ad10b0203e422080471c5d0b564e5838f06a20adc45d88f310fe27246a189fd118a11f42a08841107e1e1c537879918721d4a13dc27b1395018611a85550ada0b7c357806112d6163c2cc859b0e1225c44b9896311aa217c44e867d0dda210441f878714de0d944fa80630fda31a423e875282ab163c3da40618e121abc2b6856b0ade1554288851500c221dc4758bad138226fc13c8ead13fa350c378853f0a8220fc5378799187227cc091c7350f02067a030c5110aaa15b428a86af0b1e018473280f90f6a184459288c5107e29bc420878706ba2c4c668863d0b7a06a427182d4821b13f44bf40618a2215542b68515058e0e04357856b0ade043446280f9108220fc30a878714de1e642c1857f0b02018409183510e4a245435d832d1ab9048e1ae8cd10c7a16ec2de83ff194e0fec0d481cd0386110416a806b007602dc091815480c3166c2cc858f0d5e0b1c4db8eaf11ce22bc439889306ba018461c853f0ea504364d189cd021a1aec53386d1008e160c68c433d8056332a16fc2350ada155419e898d133625ac16f89c0867b08d42b68555067a37fc4b982c70cfa1bb442087410d762d4219ec709046a15b42aa82b70a22145419e88df134621ac45389a113fa0e3c1a8853f0a822314420883f0f0e1d045378799099e133426e8c3906720b5439881910e290cf626482b7067a0d7439f87af105e1e0c41f84fd19a218f42e3827b0ca226e435d860f0c32257a2e3c8c51309145615b88db10ce26544c9835113fa0e3c6a188c508fa20fc53787990a290d6e008801506b510760088015002620521adc01310550cf64d082df139908d605689bd005a0b1c11a8547067a163c2cb89b5138628bc6228b5d08390cf611a80ad12de267c4c884c9137a1c144e58bc70cfa20fc5934235815a26f419e85971386163c4da859b0b3225bc4e4899f1322132401684fd16ea26042e38235026202fc2a08063177620d43eb878709ca2c641ad45c78b1e26d415b824f0cb20aa41af8403106a20dc3c3880f17b224b402385c7097a1634221818b07fe01aa2e3c6ab0b8e1a9a11ac9c906a20adc45d88f310fe08d44e5867d1a962c9c32b88410f0e1d4a11ac9c906a20adc45d887f0a221d3c29f87ed106a20bc3c387910f2e1acc11a8afc962f15245dd46b38ec61acc38a42358e9a1df461882348e9f0d4415b88bb11e621fc28887530e321cb43c1874f0ef228143cb823518622bf65238af78d82256a3a9c72d0e621c3c3b186b381760b4416a830d03750cf6056896f13920d4415b899f13221324479887f0a221cfc359882f0f061d4c36e8a7900c611f427182d105aa0c3413087190e621d3c3b1833d0ca206ea569c655036e2902567c9c9143a26d227cc39b09f1025e31f809689b30c6426c40b3856a02ca566c5f11bf52b262658cf0957b0bb406e80db1ba51cee252873a956b33ac57e4475812a11d2015c03700551e3617d878c89b317e426c483399d620ca318c5e70c6102e62f380b8955f00546b24a6d8c66351a02fc24700bd0006163800083d3166c0f441e58bd60792529c5971b99291e15a8d3c81d71a5c07541d38b8a074a200c33308010cbe236832e947f11b466d484987c22122247c275091d28d60488093079928be32f85bc83d31a040f485d081ef1a0407b85d0945319fc4f6468b8d1607b47034a1d8cbe16ec50e85bc815b1c240564a23871e2c9c5f78e5a8bb327042ec85f11261229614088a492ef1b8c5d1800a92d3261c48484af129d23d624286709183258c4b2850112091ece5bf8986815b1ae405647898bde17c448f461792ba039449742ff839e3862065c1c919fd02ce05e82ff144502b6065802d015a25c44df89a101661c1c4e6862d164e21043c888a10a1f12bc0728915125e0cac6be40b3815a268435d8971128e0d4415b8993099226fc45f895d0e0e0e2c17d850f139a08f40008841108a1e1c3a087230fde2a1c38640ad8d76032c0598707005a02b44b58973129619f41ca86ef10821e445748149123a03fe2f881e706062c8457940ad805a032c0598707015a05244478977071e03fc4ab8929057a2b9c3d387a5037e297459840ff871e03fc15e82c3058a216c4688899123619f42f88d4b0fba1c7432b86590a821cb4387841312a103fe1c7867d06ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x180407381d483b32d341e783e5089e0f9c24e85af15f9055635d8151003a15bc2b585550e122abc1ae8245164a39b426e81550a020c0419581d906e605cc680827318f50766034845d175e18ec31e886917161b3a0aacb6b06ba216426e8841107e13245a18a6f07a60ad43a0815513ee26c20a8c01d0aaa168438486bb0da600c47328ea310b2076442088430c322ba4407860102a204343208add08fb248427e891e821b04344c741d9806221640ec85df10822114748847d1ace1b643c387910e460ad41ca8cf518de0bec581818f078e2a845268d2f037604e46db46d38d761c2400e856f0aaa11544f98bfd0a4e286c1de8e27163e18f41a78e650d9f216441f8a6f0dba39c22efc747108220fc5748a6f172d14965bf85bb090a01aa26ec4dd13350c0648783c11219017e0fd8a271dda2584296401d8e122e4c35d801d06ba2dac592805f068a2d343698ea3072a20c45be883f0db61ff42998529088a189c4dd83c11365017e02f8545080608fc0918869077a3a4c5c68a6d1119048e37d8a55091e149431c405f944e14a46f685cb0602004c02f840504e21b5200ec6bb17261c2400e8123003204ac22f8a270a620ef42a2808908cd048e3848b930d760074401852902461b3c40989c1134630644c289c712be177c4a446cf803607243678a3c90272ff4222803103b2204c5d188310c7a3a4436c88410b861e1c57481a916063842409cea316222e0c2cb86410c4e1ffc4008ae9106e2e5a091c7090d762e4c00e88030246205a401c0310a6615142a4840304ca076474589c1134630644c289c712be177e2f7841114d509960e882ac83b300c42ef883116222e0c5d28b1c824738742b286cf16fd00c64d089bf139a260c4e28b1312b9007600e83bd1c4e198c015c4030b95007622a845f0df62be4204801d0a4604945dd820118b90076409882b103a209440a81d90062200c00e8265103217bc33e841109920e54091802b16c5102623181fb0806123c74d43019cf6118c0fd85450812223443283010849177e420883f15d229bc2ef4ba5906a2df45748951191a25325d1cea30dde210441f8ae914de39e45cbc9f51c21205e40b88151006007440c8825162710442f78b1290eb21d41e34a1b8a462be4651834d0c66286a5c9c70902521aec29585310a6615142018a5517fa1b3c5bf835d16d62c945c683450da62df436d4b8d9d2608fc247834a96ff170413985ba96fb20bc52e8b7a8da7270436985e713712dee7518a7e96ef04a459a4b6f825214aa5b5c95f0a2a255a5adc2b505f6339a5a3c94f0a02240a0bec17d0252117c291807e82fb0214043817c9663328c2018b34965b19444dc4b21928225246f989468c2f185c4b84b1f985e0d2a58cc39505d90896308832904491e265af826c8c031e24494860112f9120e29884830a552c4e1ca8b0c95fb3a8c4d8895512f60e542f78afc961b323c56b4afd936226cc5b08ad695df24a4573c63f16d102664dd809912552b3e17d830312312b0e37384911b312afe17d8ac2957b255431f8958819f053c06746f58dea2c4437a8b7d17051c064ac8701123529e60e685bc94cf2c2c42c4295852a089a4fec275070d27ce58689610a5d25fe57786ee92c304945dd48fd99c61f0a449c2c10e291bfe37f89c083ab26c44dc89270be2075237acea30de9215e194861504d90d761ae898c8f6b38844e6479b8cf21bca3a8c06700ca19ca3a7c37300d6049412147018556177237fc9cd138e257c49886ff03a61bce2f88acd0fe62b72290c32b0d651156330845d05363bac586852108aa14c40958eec8d670dcc68082dd03a20324035457b8cbe1c04057c5c3015e16f22bccca30495143e1c882a7079513e635d895e89b7104c55f4433824a0d3219ec2b505f60cf40914381856a1d0216fc921061a253c43c82b519950b565b584c085130ad41ca82fb157906fe15386a4833f0ebc0cf40eb81d604ac679419f8252148c042857b051205f6231817c81d71a5c12280eb08c618ea09ac6771461048e15a839505f623f2063c2b51a7502b6056856d0ade031c4b5893512c625cc09186bb0aaa259433e86ed108213f44b0860f0f22252c28089050656160c68c8135008e1abc48e81e70606332a09acae91afa24742f88af2824702b42b6870912d61da44b840c7815a15b42b5855505be0e0438480c7138226fc1c789fd1a861bc4299863d108a1c8c26d80e31dd6117462e81cf12521aec5738956818f1aec16a80ad0aaa1acc2b688c5107e1e6453788410f221abc2b5856f080204d406388df10d626846d88a7919a20d5c0318c3904f214fc0918338818f15542b688c510821e442cb86ad0ad613f4219819f018e143c4ae40c788021554462883f10821f643c880c6833f183c3088578818f1e6453786af18721ab42aa851114f233441ab8063037e14cc29f863d06720cec34e80e31dd616f4085827908ba07440e4819f00d602043c08779018e027c05a875101a2046c27a806d0b9a1cb4179885a886725fc4e2860f08650b5635d80ad0aaa1acc2b688c510821e442b5813505aa26844a88d4301ca18f44918611192d0b5627c84c9118a13f441f8a6f05aa1ebc42d88d1113225744a682c5058629e4668806306be183c29f863d0e6216ec775871507ce111461f44f98992231441f8a6f05aa) (ReplayFast.packedGroup 6 0x27044d188871372271c2f381d301ce1fd44058b050d46102c20a84bd08ea10e441a83e7168622b2076c7090c3219b41a28b6b072a20c441f8a6f112e1b6c1a7853308460d246ce81cb025639ec3a783f9098a116424840c78c320ca4384835d00c22dac57c817d00d2151422e85cb1bda3bac2978555018e18f405882dd069e0e7405ac3950a4d018630c870916d614444d089bf1106273445f89b7099218b42c785e7072a01844e28831161a210441f8413082a2d0c3a087fd11fa08d2030c70913422be40be85451bda031c2ed405f803a017c1c486bb016a05440b880ed0e1203bc03082fc81db007402f86bb02a205c405a83890e122dac1ae80ef05fa1374264812302aa071c0768c2113ea0ad41b288350f0e1e443a08b0301e2163c0da8928838f18f471341558aaa0bf41c483bd010e1a745b78533080608fc0aa80ed184213bc57241558c7a18da0a8c0b50d76017c1c487091be209340aa8de306ca351205ac6bb00be0e2400e860f0e1202d407781f302a209044188533108220fc5bb879114de0ef416f838701120a6410286dd069e34b4369801b053a109c58f81c7024a01ac26283ff087108167488d670c8239ac43d88b711de0cf20f9c9c112be252449883650556079c3c64151871207cc713863d0cc62eec2018125163e0d3c29385550b9503be4df89cd12ba251c497862d159e0ad4067c1e712fd02d6384801d0c1e1aec02f838902e237c4102824d048214cc5bb83bd01de0a640a8812b1a5a033c05a424d932a268c4af8949122e0d94059424190623a3c41f420580be0e2435d8709003a05c46f882051c4e18f43318bbb080604942958555163e0d3c293839e840b017c35d81f3877a15bc28281f284032d1c4a841f39d26100c5bb4171808e0cb40b883bd0112031a0ebcdd7131d05fe2f8885480c30d14751806101db1bbc41f884314de203c36e8365009101864df89b7128e0b54497405f8d76017c076870916d60d741ce84dd099201845a6817f034f1404180417f928e2dec0b6c2b51785018602f80ed0e120d741ce80ed0e12018412286bb00be2e2c0aac4dd16d60d740aa8301072a02cc6f9894081db018404280890d76017c00e870906ba2dac06387b505fa0e5426e84c902461554076817e82472dac3da839510b221043c880f10ca20f042938365128103c64d88873115e239c19e893e81db09141a3824501da151409140ed88be07ec0408433170228c2063c615008e0cb468b858b1a31018600e80610e121aec02f80f10d3203b4557856b0986117c0d38e7b018e0d241a3816d0476100c2c640c7868a2d345b5834f1b66163429981d718322734063894883af2dac7518155072a231a0aac39502a9069e261841b049a3a82078c70900be05f4557856b08c2117c0788e7b16f2148c2128d0281e315ac0fd84090a8a1bea030c6bb00be0074384835d16d6018410287b505fa0e5426e84c901e205fe5a683451d4620c442088430e82203c15a804881e30ac40be8aaf0ad6117c0788b79048e10cc0d340f1898615ac73d81d7083607ec40884090a66100c33b823f04ee1bbc31e87d280c31854023832d07be09b450c8ebb040d017e00e860f0e1203c40bf803300be022468b85850b02289c120405f82fe03c4384801d0c1e017c35d820501da01842b5845f0401017e07887090d76017a0bfc0f10e12007430786bb02fe0214077829f02a204ac05a80cf163d0546042808902a202040f981c3156d054628883fb0b762dfc31e84030aca19cc2aa846b073e21640a8883f14de1b7436d813f066a219c46d83670a850cd64fa833512750e1e4a08a8913750a7e122829f070e2ae4040438788c60fec37e8b1713e50a7e6b48a3082ff007435d80f10e12183c02f80ed00c215ac22f817f070e070c3a8829f0b822e141ff8e8500d50e1e5a9817e853f1d444fe417f886a0fec04140ed8ade04a422f80ed02fe162459a405f82fa01842b5805e82fb15bc0be40f18e12007430780f10b0619bc044829f048200640958b1f19460d341c380670806119c2d742418da609041a3834d086604944fe85bc853f0224122844f053e1b3c55c86d28d9f1b3c5bc46d397be0fec04046cf88662ada337c6bb040a183c38485830cde15ac22f820100bf118402f8549021a100a100c2010daa1b4c1fd83ff0b721b3c04146d38da6170236ac5bd0da721341a342018da617042dd875104011b4e1fd83ff010610cc2de86cf9d0a19ca219c84d08660802337cc371b762eb467b8a771a720e5415a81e70cfa25fa2c1c129166103c635d860f008e0cb433780851a32160c22f80f11c1119be136820703862e143fd82288bbf08ac15145af868614ba243c349068e0494095840d090d0b7e4c682df1271149e378860b0db9113e122866e884b04944fe42ad84e60ab21e9c7b310450766201856482ab26844c98947016624520a8c95d072a3922056ca27048208dc2b2808080c3349c6d8835b1b7633dc65588f1186d0076365801d00630184056401d806215fc00e410d847e2eec31c4031803a15ac212856f0aaa0ccc28881510d7605547328b4d1d461c24557835d068a2dac01884dd04f21bd42ef86cf16121324420883f069e14fc3d78b430ffa2c7c15f8501021a049409585270602189c3148367090e0cac11981a90f021f140ec8e7b0382)) (q (ReplayFast.packedGroup 6 0x188471e8dc9015a064c15e8ee2832702b4183829910521c8c40f8a0510421e640c98357071609345aa8acb00fa0ce419d8197014e095a0c9cee3015905ce3038c96807f03ac0cf835b0d7e38c2018c6bf007e2bdc01f89c30d7a26f433c87051392190401886f3125900c601f887f1322270c0b987051392267c35e89bd053a0ad44a282bd12de0afc16086790c82124c45d8511006220d441b8b4315d220042078151045609ec4da81cf062a0dc40c943159a5a314213dc5e715c6136c5e08a3e806300fc43f88f31322270c0b987051392267c35e89bd053a0ad44a282bd12de0afc1608087117600c458e8b910506018c299834f06ce12c439683bf0ef21c3c0e08413062a179413d89d0862b19e43208b050fea2ba43fe880d02a20944759429d8cf2165c26486410e821ffc41a829c82e71afc01f89c30e0a27243208991133e13240b9896f19a220d435e89bd0b2e0f5216ac2b70e4905ce018803f080e0ebc094856d02e50a962b68328832715b40c9429d8ada0c5214cc4ff13c6266a01fc6bf007d0a5e18381d98d8a254208fc0450d4500fe08f81d90d7a1b5c360803e83b307641d542838cae337a0ecc6bd03b2124c08f829710d6261c4cd85b70a1217b43208283060e1b044a842978dae13fc36082d48507327c4f18a7108e909ee6f58751192d09d606e82f0846f11d45a241e383120f2a0ecc03109022ddc13d84028327100c29482830a55047e3828192815f0aac0f18a0f079500c635f8030815b219c46d8963129e27646bb40318d821af438280ad1322270c4cf895b137a272426485970c8200c44b782bd196a3342018c0ad0df20eb435e89bd138619e438289c90c82165c4798511006227444da811f05321fd440588371c0e20040ee82a4815b1af438280ad007f00fc43588df12ca26844a8899b0bda35da056c6bd0e0a02b44ce89a112a2266c2f68577104229bc14c40ad8d7a1c1401fc4ff05a900c61d6856d0e0a117c0188297068e00fc057848f04ea19cc2428528807f15b401f829d03b100c61d6856d0e0a117c0448237053a07642018081015a0724018429d84e20a7214cc56d163a2e44299834f053108de1d6856d010a022455b808103b20a7411b880685ab219c4c9898f129e26344ec8641060e1b3428186791042209c64f8a6f0ff2161c23a417382e6006c241424988c20e1431d82d5002e09221efc68107bd06860d08206850704941414267839e25dc70c424b84ce092a20dc1cf08130c9c16d43f18f761d921f2c2a90c8a1a921efc1ed09ed0f3e1408338873f13fc453438d8bfa17fc48f4387835202dc4284205913e1f8c4964203840a080c4c0435393020fc44da4335931a253c4c585e90aed0ca6537879906ae36b2102c5f504090c06550872f0e260d4c1e242fd86a61c4a152c6a50c520a942ef4241848225ba173c48f1afd0b7e4db8aa9137d0b5604384611a6d0ac66388d5e855b184c6d0429f8392170a14ec3ad18490a660568cf8852b298c366427b875e04a4651427791fe002c6bf426f883e0f92135c19f080d099631e8c96849b0d7c3ca8d528483256c10a84af17ea24b210bc5ed042d08d653a806b0dce09c42de421f864e35f210bc5fd12f908162fe897a840717dc4da41fb86ca2d6a0f9c5f91a4107563c48c7f0529071e3c88abe834f2c2c376417d872a25720b9c579069905c64988b691371055660589b8826b1adc00e40f184760d2a073c67b0c7e1644071c62717e61bba065c67b131d031e1ca897e816b0ffc6cc401d8e0e007204cc615065a346a030c047065a382202fc3c112f9007635c801c80631eac1a3834d04de085a00ec6cb0062017c03086bb016a0e24063801d0e1203b437f8b6b03aa3a8c41888430132203c1e08aee803b017c35d80b5018e007438480e30ea2032c1b9867304ca09ac69640cb803a017c03086bb016a031c071863d0e121bfc076860f071211ac2a284c507fe12145bb8439077a102c04484270a520f3c2aa80ca81c7183c0aa40cb9062210441f88430f221f64574880f01e229bc29386db027e05c4751812312460e3449584f50bae0b9c63b40c78e12032c06380e306e619d403287030559038e2a2845d1d9e21a41de82990c75032e22a80c70cc6100c0b982450c663b3c1de40b58d76018402f80cb090e0d3c1ba837306e22dac3da80b5112e20bc52e8b7b0dfd02d62a287b516d6117469280e30c7a02d44e089b91262163c13d8677146220640fd844f043d02d65b58395016a1b742aa882f0aca297473d81350ddd038e22e8d2517a2038c73d40cb8d76018402f801d0c1e1c24073869901da05540be84c507fe110c01980cb0dfd05f61b987930ce505562de85bb039207441ff874e8197183c290832b00ce01a42358545098a0ffc06582b30a4a16ec21c82030a5218f42058ad10aaa0f3c10f82a304563a8c376883f14de1b7436d813f1086203c3fe88410fb21e44078815502e321dc45988eb1336263449484c906ce364427a8caf0e6105560a88123125505462cb8628824717c456e40f192ae246c2f8870081db26fc4e6892f12ba27145bd8aeb1599039e22a8af880c3017c00e86bb0c321c241ae806102e2039c1ce81a709b9039e2ed89a0818f389c74983bd080615bc2e5406180be007430c861506521c241ae86bb08520184063834501da) (ReplayFast.packedGroup 6 0x35c0f3889b0a6e0bc462f86da8bd30f0c33e86ef0a4f20fc4218a6f101e048c49789211a5224921e1c9bf12ae26346e885811a990cae2f88b4484fb37444c6414b8cbe176c5dd863d0d721aec30c814b0a660ebc447823d0656182433e85808297176c5dd865f0c7a1b440a586190d761ae41d7888f047a0cac2aa85810b1a12f413e867d02ee20fc4218a6f101e1b741e186a686571aec35c8e4d0a4e20fc1a78a6f06563344460423d937e185c576823c84fb09f44b585811a8509f633e8177108220fc421879114de203c13e86a31a52177e2f889248bbb070c76345db801e197c09a870a8baf081c42b4447888e3392120c24118dd0df61be82dc8b972ac416745c18f161fb22dbca2b12060c3c499437f872a2522138c067077223fa0a7c14f04e20b641bf40c78cfa031a020c5c5123225246108395008116be38389c0862b0c344fb8365062a20d207cc0f912d508f611e89be8b3f19641b38cc28b3b12dc27d458b8d2a1a5c0084587934e132c4c64585934a132c4c5458392e60adc4a44249849226522c0c99b0ab2269a0d9c623134906b62fc863f15ba2034549809d0eba25140d68135127906b63ae8097072e0e6444a88cd0bf218fc56e880b0ffa28e465e844b13da1dec2c081b3035a08ca24fc49f04661e043e280770abe0cba2c0c5911b7115e629b89208aeb17942f885bf039e24b22b6c49518e9130600d8a1e85c7073c0b98a750dc60b8a23dc0c9063e0b7201fc66b007d0ca619482da86570cac6d442d7861a06d42f5858f15321e1426085ad19720b4c23d83eb0d620b5a2b2cc8b0db5150e2f3867f145a1a8a298c58f0b2a07c20b8c5a102e224c424d85f916890a1e3d488351aa6018c1434083810e020a297c93d129224cc49d89390ab214dc6a643e98e220fa438945058c6e12cc31c416d82da29a227bc3a710d902ae2c783eb07e6009c57484cb154e19f441687410c361bb40cc883f10861eb43fe880f06b2146463e80ab093a1c543be87c308a218fc2ee8a390e3e0942165c5e700562b8c329845081ef06642f3858f0a6a14e412c873119761db42d68e53059603da12cc5e715a6195412c40f78332394c15a82c901ee07ba02fc98300be25ea1dec2cd09c905d61a5834702ea0ef2279c67d139d03964e0895f126203944b94247848e0d2a26ec59917c50756136808503a9134e4e489d3139507e60fc89131322142c4c044cf8db62732258cceb10e512b60f882ea819b019c00580cc891f15644d64487936e17e44974483890213fc2fa8998890317d44c5445f92ca0af44a844558aea0042227ca5d140a22a42798bcc8883132c69d441d8c26087a146c6ed051a1bc2203c95f139e25421e8c95f07a20ebc683817687671a7c1e6432587660042041c089077902064ce8097124501fe041808100fe0042184cb8913150a1e1418712844b2aec34684a30ba9059e35782b905761c545f0873d0d1e1742083c6790245023640f8a0503ce0c2441387f90be6174435782ef05d6059c2cc85d518ca1ddc28180d701b632b43878c7913ad0186188825c8083079c01dc6ef12fe005642086af0119004e1ca82fb056a0a1a008c04100260054008803b11222d7c41580611b6213f4280841d19560894083864703021aec42b86b719ee00743838a770556211c6dd83030ab20e545348bd3079508960208013002a004441580611b621404655832519ee0cac61b82b5065a29dc17c86b7003a2eb442381e7031a1c1c6dd418d8ab22bc2030c6b90083101c030801300220054020818d0c061b0c2aa8bad0d7e22f46dd418d8902101a030c013002a004418388250d8e335a020c44f175a01042f684068083113c5d685e5002600540088041007622442f385ef0be2063420e87df08821aec112882b00c232ac2808db10b02180a227c013002a004422786b71035113e0088013002a1b0c66b443980ca08fc6ba44358cc6358a219c4d30b3a1eba217c0d10aaa071a0d0c1a10451022e045822180960882213c4ad0881077e18682ab036a0e5453482b515e2210454f81df16861e1c3a0836106c631cc16985931425109622586890c4d100e53986cc800b00140518ac906b2127c2284231941608c21aac82f14ba22d217ec35505f9100609a89ae87ab3064007826a87a3343c4ae43bf86960d1c0ba8868870b0e241a383ae84d70e141358986875f305c2008c04875b0e544a9438584d62dca0e3ca69072a071c420435b994a26ba04dc65301350ca60e8806a862b06d42fc865114150c161e8841684b3290435288d304b2082c72942d78f0a1ebc1f782d705761c3c1b1872c854b167c3d7428786ca0a1a14ec06b14ea2db213dc9bd142a270a135c4cb0992265a12bc4dd1345093630285ba814b029409d8a0c8493132c4d741498c2a0522014c365055600a41e242418f2209720cfc15d02b60bb20c9c2ab026e078a075c04503721d9c3e8403198aa20ca016c99510c226e2015c5910c7e37bc56d400f8e0e15b4018842f005626442b68705139203ac4b783570d7a1afc3608b4f137a00b4752800f12b613244a2838b057a0a943c782411afa26d42c78651099d0426182891281d700ac01880eb04d500fe0e885bc805700c401f802b0ada022434a82488057118434a856d147600ac2988bdb021100fe36080310d7a1c1401f85110d7e))) (q (q (ReplayFast.packedGroup 6 0x8f41228843101e19b432081230c0508f64d48537131d075e58e81d680531aec35b802880ff13141ff844280672e9c4c340298052183c2de85bb03a207241e883ff00d60fec041803306e601fc1a44033827e1c24014860f0b760f44019823d0c6e12dc21343d1803a2124775423d802a00740b8822b0d76226c11e835707a224a4122867d0fb90f461558c4915fe0f4209fc7090c1e04fc26786b7005200742de85bb07fe0fec290835b13e2158c0448848899f1adc384813f0c1e00a400e83d58b7a16ec42683ff07f60d6a1d4ca2f0cbe27c42dd884907fe0fec044856306b50e9e1ea895e82e305c41cec9850d72268c27e899482e30e744dc8709139a194435b89c1126217ac2148887074e289454c8837101605c411b43a78d6e27041ce87090c76252449884291372273432885eb0b1e2a1441e85a903520e9c36e834f0da20b6a1d3c9310556273432889c10bd623ec44388c3106e20e4407872315ba1aac0b8868108e601143e587cd0e721c4c0c18369079a0c0c27c439d8c1e1adc38489cd006200a42dd85bd07fe00744ca81a90d76223c0d089490a421ae41ce435b8c6e18e4259846484a715c43544149868e0ea41d38010827f04fc0a4835b027e052435d8253026a254a129c031027e05242d786bb04a61adc200c01d04fa177c4d342538d6e186400e893d04a626a21adc135135904fe4c9813f0061094e1ca8a890c161bba09fc5af0d76253c4c78641072a1bbc41f813f0c05052626580310b5e1aec0a4825306b6190429b8b1d105e297467086b90c0624ec203859707ab0ad439f435b84a600c40a484cb0b5e144435d88a1128e0ad408e86ef107e29bc63b86b70c4d094e01886bb0d6e186407fc0ed0a6e03fa0a4c5af0d76271429b8b83118e0d944a186b70c3203fa018c7090d720f540188949139a271c3208401106a1aec0a485970c0505261c0895e8063100441b8801106a2ba45a188871186271c2d786b70d761ae44e0895f1346165c6468acd130a24c43848149139a0d144dc8135146e054454285e7135e0d6c226825303220b040184401932a19cc4e386410dae100426746738e1227322d7c6b70b5d19be0d487a28cdb1adc75141d383a627022d7c66d1d4616ba336c70703a5100629b84008c5b18b44df466b92b22c144ab466387d616b22adc67b1979155e2ab855b0e791986341855d1681191e0348669165101064a089190dd217c4020463b939a18ec4dc427d8dfe3a8c07f824504fa0aac32385371c0a253c43c898f072a2cec320851301c5191e4a989a91d661fcc50040ff81fe246c4ab89591d22348c08340ff872a3a8c4188609108219043c88ae9137603fc495463b862a24c2020c94112662b3c02046338d0228a2313c9bf0dae26ec13e8b1c8c4708ac1a54617826a24e4694893c8c232b742b8c83b139d11be1cc887488ab15c422a42a5857e0a9209fc6b90d6e007413586b50d7629bc3fe86dd0db6184430b834f027e1a1c2cb815118ee0af41608627045609540ce801508de188c43788e30e6a1e04119827902e9188e2378537089a236c45188671419185e4a78d2912a518464c78d291351180e35b801d0d721ad44e089bf04fa3a8c2c08b0882df2aec346816e80c30e5403045e98abe0e643784201920a0054100896e8bb70d9467e40158d6e00522e6c561150517062f885b594421abc5794015803a259c00a870712e6156435c8964802b1aec4a585b5123a0c0c4b581e70be21c1c4b9867d14d2005406340cf8cfa033a2dac01d12ce25ac2da885f11aa227438389730ed219f435d817712961ae430c884112ca24d43c884d106790bbe35785cd05dd033e18682b5072a033a26fc1af09be0fba2dcc67d14fd16d638489708aeb07342a8454b8bfe0c2a1b0c65506c206dc3d88a028a870e645b2452f8d0a152a293c2bb01760b4a26fc6ad0d62137a254c76f03e10fa660f85ab0b5206bc1f444258bea2552057c303015d0f7e600873a84b3016c12c424185f609021e9c6af13d10f0e2c78542814b008c05243b78bda15d21bfc58f15490abe2cb8424825f179c56941218bce0f7a03fc12100fd030e061807e818b031403f412b825601fa04fc09f00fd006600c812e802f005c09742458af22492100c50d12c505fe4e6862d023a1bba0bec04713c9035e2ed8bbb0cc6197c31e80d700521ae4383817d128e26b44c989a1139a156427e89830d7625740e38df101a2062c547417d8c2205f419686bb031614bc0bf80471cca0f0c33e89f5105e29743778395080e0eb20d0c9af12be265429b82b505f617020bfcd19010a0abc0d0826c82fb1aec297817d073a0f0c33e89f5105e29743778395040105f64ca83d3129d03be37688c5076d00a635d87070cbe035c2ed863d005203bc08ec17d139903be0a580ef023a2c420a5c37f1265028605088d8823b19f41ca817f123503be461888711f627044a489af1262257c12489950a6e17c415a81fb072621541c88d3b017619fc5f840298cbe035c38385db0c7a03bc35c85e90a5e26bc498895f132a14dc567802881af1c1c35d814b0c321984290803306e6176c3318bbb0cbe18f435c80d707120e141a482450d3604740088b010b7216d42548df5075a149c2fbc559072a2542293c3c30cfa149c42c40d78bd227344e0895f132a26bc49889171346) (ReplayFast.packedGroup 6 0xe5402f86190e1224dc61a8e7080bf1c2402f42198d721adc10c403b826a007435a80310d721adc01d447d8492069a01dc60104320e5433e847d1246079c181803a88fb11f433e81e706062d8c6c98d7110821e4457485c0843308644cd43819a3a13f45c741d7937e26dc4d689470b1e13441c0407190821abc3fb4035806a01c2026c04d03ad0656026819480c300d40268060894b00d4026863287d3013401a83e8848300d40268240893f00d4026849e84b3013412c42fd809a0bf207bc035009a03da04dc04d01350a1e02682868363013401a81b085af00d402682d6811b00d4026808c814b00d402680a482cf013401a8166802700d4026801283bf013401a81de892f01347294301806a0c02057c04d006a02ba247c035009a1d4a1fbc03507ed0a260268288867b00d4026833c890f00d4026872e801b013401a800c845b013401a822c88db01343f34443809a00d43a14337806a013419b4427806a0134472425d809a00d412e4423806a3312200c035009a368a1efc04d1b150dbe026836e87ab00d426b43d3806a338a147c035051d0f4601a83d2875300d40268c26874f013465643a5806a30721cfc03517d10e7601a8c1e8737013401a83de81bf00d402680de86e700d438b4009806a00221aac0350e210cfe01a804d17ad0b7e01a8714851b00d4387427d806a01344f64261806a013439e4249809a00d439c4245806a013438d423d806a01343994077806a013403b420f809a1c620f0c04d0e690176026805c83ab013439841bd809a1c4a0d3c04d0e5902a601a870c803b1aec00e870912b9007635a80310dae1aec35c895118b61adc00e894f12a614dc2ac80a9129a1454014867d0c32069c1b2893281531aec35c895109fa253a04acc6112dd024602680350f320af44fc88a907362f346678169094a037c03b80a9014e1e043d78b67067e0954312408f818a0b7201bc08709fe00da043c5ff124500e601c888b124500e627f86cd006f17fc4904035806a22cc451803711761b0c1cf4037806a1adc4594035810e22ec01c88a7012a00e44538091011e021c45d8037006a1b34413881f0ff228146bc861a811f021c0474095860e02463638898810f00e435c88a6807300e44618707010e023e2f688ba807300e404788ab09a200d42ac84f50fb22104273867d0479021e04788ab09a200dc01a8039190e22ec04384f50fb61fe42ea87070cfa230a047cc890b8a0072043c5590e0e00c2038c2bf112501be3438b0d07ae038a036c085010e05240ba4051891e2682027c5e103a901360de88f700da01bc0278071009a01441228be703c2237c04888f3011e232446d801d11c614dc04a88fb0ab20f0433e88e7034e186414641e181221ae447941bd8122092204ac0910e0e23ca049c5f50c7e327a048c07100de01b4028804d009e09f45f381bd0122024c04a867d0bda295c4f141bd91f61afc47c41ab837216b2048c30711a21b1c47c408f85be23cc18c808f00da01bc0278071009a01441228be705be23cc2f9867d18fa2a54406408f91f601b4037804f00e20134028824517ce0b7c479808f119a06ac0f386c111a1023e16382df11e60d5447b806d00de013c038804d00a209145f385f30126023c04880950632278c13088271052203c3bb8723168a083c51a83cb0ca207840f38357037a0e943d0875e86ab1c1447d42df80da01bc0278071009a01441228be70be21c1c47d867d18fa202452e86ef072a1aec468428d86ca233213ec6c311f106ae049808f062606aa130c6cd14a230520fbca2f03ee197c2dd89f107522ff20fbc57b03ed092638488f2848b1adc36188f911e508f645589cf114d06861938bbc82e32654723803182e20e7430a8709139a08f41b28995026a09144d7803119fa20bc35d86b703420e9c4e081a90b1e26e406b85bc847b05c44a480310c421adc4e086191372179c38489cd0ca2163c35c89a30d76257c44388c311f6265409a8245135e08f429b8a450e7e348436d812105820afc1f983eb106e1c5440787c30aae0f0c2288564848b04d4124423d8fd620bc2d586dd03520d3c21141f38ca2262a0f2c58f1331075e45d887f13dd06561308db70b4a06520d9c59505861cfa0b1c355064500ce35b8032827f24342808998806700a42148171003a0d7409f80330dda210441f884315d229bc3d6880f0366220c45f88f7125e26dc4d689bf090e0b7c1558add02c61aa43298655092e01143e587cd0e721c4c29c810f06b106ce031828301da239c4d289b1124e21cc64e85850a6e17c42cf86a90ada1462019c35d0cf618b433e85871ba224a44d3887711d622cc4d88651006603b20b1c1e50d1e0e5c5b0413f805205c400e86b901ff095c0d985810ab20f044d640ed878219446e886da80671594417879d0a36194436d882f14ba20d43eb86ed0de20a34341816313da1f04019846d07d61142019c1f309ca028c60f402b805602ac42040298d7600a4307813500660f5435b80d680671c240b886b7006500a609a86b9005100ce01980ff080203b2019c0ed124226342f8827c80531c2409f8df10d7605c4014866d0852075c019823d0dde20fc4218a6f101e0914492899710de26a42b08641055611d435342458ab214dc58e899c847b17dc1d641d7805205c4384813f0d76076c41f8a6f03ae)) (q (ReplayFast.packedGroup 6 0x3e007826a8763132c1f6432d8c860ec2011c023065906c601281b085c70c9c1714497804a125a1fbc02707ed18ee70d859e81bf0c7c06f42fb863a0a4203dc2fb00f50656012819481af035c2594087810e167a319cdc90b6d109621285b6890312042c545e38bc61702313c84f0bad189671d85c08c3f3914018461d93b2162a30dc9dd0b0d18665df85de8c2f0dcc689452d8a5a09b230ac947062216d2308c5ed0ba1007600e8c2a89af007426b42d7803a0b5a158c01d0561081600e8204813f007404f460f803a21f204ac01d0129013600e804c8c17007462943b7803a0eda269c01d09a5080e00e820283f300740fc427b803a09ea1a9c01d06a50c8600e83208c0700745994215803a0852300c01d0dbd17ee00e861e81f7007407d45f7803a31c22f9c01d1cb917ae00e8afa876b00741da45e1803a227a198c01d0661177e00e892c8baf007443f45c1803a270a2dbc01d12b516d600e89c88b5f00744c0459f803a267a2c5c01d1321161e00e89448b0b00744894507803a1b2226ac01d0c3912fe00e89bc896700744da443d803a274209ec5a30f61042600e813d0212256a1edc01d15d22a4c366827a8703131421e437d803a2dd2149c01d05250cf600e870a83030af465441038302040a174c00f04d90a56064837c84971ea4420813707962a2c2f483808347068c1254161867a08ca053c2b505f629a40e3816d15e2210441f82e903361e1c3d6851b0a32029c0b083db05be1d3405182950231101606d839c874f162c4344015802a25ba018c03113950b460d48c3c859f101431c863702ea12cc0a4429586c60b4209dc1b519920a54167813b01350ca61d382bb09a9065e0f78197000e2b0206fc00b08f62d2416d4091863e002c23d832880072a2c15e80910006037a135c6bf04d50eb615d82de847b08f43f2426d8b0a09b428389af05ca12fc1d689a68b0b1afc13645818352072c50185510c7a1e7a2bdc0b7037d15c61cc844282370e2c1a882b51042207c3c28799140a2ffc5238b5705a20e8c19d80bb02c2046c3d7874d099a0b7a1d6c01d1356254c18383ad152d15b618f8a810acb02c442844d589aa1eba2abc38919d909b600e826d1355148606d83a68a2f0e4c13e451599d20982175c8d3057e0baa283c6c712a509b6136898889f3269400789b885af256c4a7850d1205010e2c7867d0bf221044218b430eea2ba440785ad042220b435483e700862c3a097c3f307d62a6416b812f0659135e4c884d1899631da267c53f037912fe4c4801d13561b0c13644b78d3e12940aec3c502ba0f32254caf50ba207540c7884a88ff0c642f981e70d9a281c595441583120f32106c659041a1b72208cd99188a15d451743ed889214d428c4241872a09021f0c5e910a609221e9c2a90b3d0f06013802309c9028e051813302310eee15b8b271446210441f87410ffa132c28b855b131d0ec629a83ed097e112423f4381831208f43ad405d808a01743e8435b83fe00e21a2c3e10b750cf63bd827c865b02ec05f8218864b0dcc2544313937232cc4e342cb8ab22d0214ac3130bf606d414a426d89fe265a103c68304f907966b986ee80e301c437741e184c21db40f7416383c21a540b141e188f20eea0ebc1e1100a19720e1c67d0c2106fe1938dc4810302044cc417f807a04020b1c3b1064904fe1248c84826b165c33e8a7b0dda210441f8ae90ffa173c24e840e81ff19f4413881f101e297413f86a4813316bc04c40ed89fe1b1c4ce40d7921a141c4cc409f939626e452c89c0813319ec4e1405f8d0206fa028ca21015100ee5c7898c806707944cd4029948a28142da401d8d7204d4135801d0d6a00c401d805f0052219c1ca87091326014449c80330c322442014c0290e121ad401881350d760eb4437805f00761ae4135801d135a014449e8033078218644d2405185f609743c8833c8053007435a8031072a1ad4018805f007604d400e86b90d761adc38480290066186402880ff0a6e0f040b18d4d14ce18f41a2834f027e367420280470bad01464db858f110600c402889a104d605fc31680331a82232c59e8d1d108220fc42188451be21854023840b082610541608b4315d21eb44078723087e0f4c07b851907ce1f0c16540298e121ad402f8135003a1ae435d86b7005202644d081d7108205fa04cc0290e12017c35a80310d6e14dc33e8031118e0d9459040298e12017c01d860f0d6a00c400e86b90d761adc014867d0dde20fc5378099056a2d4449d89470c2e33f431e8d670a020d3c2de8901080a070c1968047040e09b204cc6b500621aec33e86ef108a1c8c41f8a6f10821e443c380290c1e1ae409a826b0d6e1d0463b84dd0b3603b406b85bb0b7a0ffc1fd81cd0386027c1ad806b034a012c09880990b6e3a5c6a98b710506086614681a681db27144ce8c351285017e01d86b500621aec35b8b110e121ad401886b70d72266c09a89a7131a220441f8a6f137e03b461a89b112821864014403b8d721ad435b805f00761c2412b403b8d6a00c400e86b900be0e5401d82190cfa04d437788410f2221ac13586190e1224ec19e8e7080bf00ec35a8031043219f435c813504d6007402f8867131225d41ca89cf0bde1044420871d0f220e0438486191ce20cf449c405f80761ad401886b9026a007435b84fd12f2) (ReplayFast.packedGroup 6 0x129c32644b59a0a306c21343cf92ca25441a88a11071612d465f83ce8a4306a451743ad85720eb228ec593064908f611e85668a2f0d8c04d44fd87de0ca227ac12514e9130e1c78964878f220454b899a81af387c2fa80d682c3058451c423b8d8a10f20c2c3c5030a0f1a0c3c90b1102245a0c2c185030d03c647085b080db08ec078806d002d12ee0ed837a85c31ac428e41c585c2071417081cb0c1d127e24f899d11ae259224fc88119c23aaa042c01b193200640428b9900d9076e2ac81da86f726744a8839519d9086e40583890ffa086c68641bf86f606fa230c3730edd061e0c3848688830e4428b43a188c209b20f6c537088107961d0868f03da07921eac3d519260b7a16ac29b00221524136410d88c2043416a42078d0a081a234c63504b201aa1dbc0dd01b6013213fc2b50f5e1cfc39b84e1101620fc3f588010d4a2b6c4fc85ab0c9618a42ad827f035e127a1d4c58f0cfa2f2218fc06b024a14aa16ac1d108c2151c13642b384b209b2151c28d013508be2f885ed0bbd05f6360895c80e716d44df86151535004e2c5863d002619b42be85b50b82191416a859f00e605f43828031097e19e42cb864305ca175c1518603002a1a5411786e6854718f4009866d0afa16d42e082d50b3e01cc0be870500621a6432182e5063e12a4373822f002a36640f183770d5a0ffc262849108b207f621d834d025204ac00882ad03fa0acc151422f897e19e42cb859f0992175c5938841107e210c57486010ffa2f1c4078c8d058a0b0c2c385af00160ffc26283b709222aac26d8b59088a00241b9862f0fa21dbc117804517aa07ba18fc63d0cda15f42da85c10c8a0b542cf84c900e605f43828031097e19e42cb85d70ab2273c5e58841107e2ba43d684fd0b5e0ea43738469002a2f1c18f82c50586161c29c800b0d0e0ffc14683b709b511a66cc879f07fe1314248846900360d1430986468753175c299854f063e0d6400a810b1b320d220bec6c5002501ce00986c50ce600c404c85c105aa1484336857d0b6a004c25f8699075201ca08cc2df0f9d01ce261859f099201cc29984a90afe16242ac89cf108220fc3ec8ae90f5a146422284bb08162b5c27a85f106fa03440be85de80e700542cb84c90c8a175c31e86e70f3e36642c383ff1586111422b8559139e2f2c41f82b905761eb43fe85190a3e18bc29c86870e921de408c807304650ea62e084bf0b2e19cc018809905aa1484261859f099219142be85b50cda175c31e8697164e210441f8ae90c021eb45e382c30b0e23fc1ff83b70922136c22284570ab20ea234bc5c1097e165c339803101320b542cf86450afa16d42eb86958a6612a42ac831e8ce715f438285b48a430b54290464f89fa167a326c4a904d91486356859e85ab1b1c0094285850a0b52247c59f08c716bc27e858a884f04ac295431f89960e3c37b883f0f5a0ec421342798996175c3d6842706b20054085834a84830c7c35941d188c6148403540138cda16dc13c8587056a0ac40e882e90bf61704018858b0bae18f42d080130b6a12a4346809919da1914321897f10821e1c6038bff0d2d004e2c382b50bae193c32680fb04ba09040098787180e0e8c05f848e84f3074434a863d03c619ca105c77904f208ca0f1c4a90f3d074634a858b0b6e17042eb863d099615f42da866d0e0a00c42fd8ced10821f5c06c85870f3e14cc2a8854f03a22c0405b84e507ce170a06ccced108a1c8c265883f054a21043c887870c86191415a85f704b62afc3d78be517fe008c34381bd05a60a343ab81950416036406981e28d5b13f42d743e387c6316234ac095002a162c2db85c10bae0e2c34a858705620d44336857d0b4216d432286430e0a00c404c8ced12fe21043c38c0718021a5e1d1848e8d2b19b42db8015071602542c585c10c7a15f42da86450c861c140188ced108220fc4228791180e1e64391869502e612fc2cb84d70c0212a42a286e7181e14aa34ac5b7002a0e2c04a85d70bbe05241558d91163221c409b83cb05fa069c3ab828d01a6014a198c2dd05c2073c1984285869e0d4417f858682c30a140b046078c0e29e2344c46b0d122fea346c34f06ca1b9c2da4689845636641a346878c8a190c0d341a386962c7c0d14675810a068c036431d86ea343454080b105ba0b8418e840c80f3161c2db82b100f1109e3d68427089a1462213c7ad0f5e0d6416184268ce715f42da466d8b8218fc25945e7933a18fc4cc457d8c8217022b7c4ff0d8624ea0f4c4170f6e1ef41aa81e9048915ae2c3893909fe1afc49d45698d9a14a636382b0887716ec2e1861310990c0e2658cb519f905260ff85b70606177a097c6a508ee1aa202bc0470876315c26284c3011636640a44027804e04ba02ac05700a9070e2f881c284ef01a413b410d80ca0432288c5110af9005e28880168033144400c44658a221192234c51108d109b6294826c8a5714ac136412b825609b2092c12504d904a6094826c88b3116413645498ade09b22a3c56b04d915162b4826c8a43152413644a98a8e09b2231c54504d91186230826c88af115c136445d88c609b212cc45d04d9009601284a88157179c055405580aa0962028c6af00a10fa667583e8835b19ec0d640058a6e00121f6c0dd0a41058e150816286c30c441b04335866a162a135c8630bad)))) (q (q (q (ReplayFast.packedGroup 6 0xc6416d81cb1245054e2ac8b4105f20b6c27f81cb038102160428e668257214406bc2db064e09c2042c081005a3a8c31e843d169a0dd4042899d1332266c1858951090a0be418c831b05b6248c485858101be1fac262848d064229145f540859d4618f45a680d70712343411584ff06ea263c4c5803d025628e470c80850ffd035e27f8b4d06ea262c01e812b02a63864420808596861602040c375010a1e7c0f185330aa2093c04085c10062162c04c84b30c16167c6708559107e1eb43fe83b1147208ac13c40819cce0dd406b808107120e54686840d05b615b46e3803c8103020427f81c1861204aa06bc37503960b6c193837c810b00b404280310966035c07ec6c50bf5035e2e08375012e177c07e837c810b399c31e8375005a035c0e08389072a343420682db0ada2e0c4aa891b0cf61362036c3750aa212a4173806d010a031413841c18c7a00b406b808109fe04ae065898b09b22482093c7cb084d035e1dc83750d8a03f406b8271103e21440e28a5d0346070403588f506f6076c095848d04dd03f630683271162011c16d81f5034609cc062869b083e0fe41c0403d81961204185894e805b00b407e8031024e197c26b84bf0cfa118c2cf803d002a0e3c5938841107e1e1c3cc82030b0e0adc1a8833904561b1c31c85b717fa0b44581420389ae03f401884bf0cfa00f400a8b27107e1e6442087d7071e049c0168a1d09aa118c2cf865f0b1613040e784cb187a0f9c5fe8203188a14cc2a884e50af607e2101c65f0c7208ac00a834f0ace0ce201ec0fd005a00c409384d708c6167c25f867d0cbe0a842c38203007a2104166c1290ddd080e32f85510dca152201ec7870cbe31143468d99040600f40fc4203987a06a4581820285430dd42ab42038d8e16da093c0fd090e049c094c6c70bf5049e24380fd0966162c1a98203006216bc2eb802d09ae12fc33e85650b0e04a425485450a56042c51180150a2a049a094c58f0cfa132c3778841108621145a187d715d21d04407872314860dfc15d82cd036a03dc272412789520d0c23485450a560e8422e8377047e04a4008812b068e0a84093456581fa12cc26b84bf0b1e00c433e84870b160d4c01685650dde21045a18ae30c7a130426587410acf1b1c04a456586ea14542abc79f0aa2152611f82ce8a2b19f431e872115c5135e3618486891f29745028a8b0a5e17a428a825a890f03f424742d58b26165400a8a5d140a150c2978261076e1db429882f2853712a424382d50a92151c21c82fd00220de40928b1e81fb03f476a403d97fa0ff431a829b1dd6340c01e84550b391306254834304b223fa07ec0fd17620e5426085090acd11a62a88545068614ac12c812500d50cee1ba831d08f604b216ac6930d220cec2a4801081fb0b54377884115262ec426b850901fa11a226bc9750bfa135a02ec05d0d51135e2bb84c0890f12a419d8439048d0cee3498691002204a429542d585aa0cec5d844698aee159a213c09b008a121c355433b8cfa1424361897c86030cec18383008677150c4a8430189fe117c0b442fd93fe11a2088c2fd0602044419d42d5976219f4361898c848f12a4326825908ba36640358427024a091a086c65f021a12a419682d504b23662244c54509520d0c2958259024a3664096402d8c4a00b476a8030865b12a4373402d891200b433d832d002a2c9c41f86c70026025427083e18ffa135c2078341888a0d0a196c0fd0b1105ae2aa864c805b122401680130b8216bc0188099068205ac1f085570b8200c404c85af00261b1c196442d95d210b4582432d8b0e162c26580310bae0ac42fd85b719da0ad4420883f1086211452e84d712fe1e1c3c882a5101e1c8c1968bff150e0a2c56e8ce903a90f862d783e10aaf17bc270c6c3097d0f861ba86c7006217ec6768843101e2b742ef841b03f10d0601680310132162c2e0801309120ccc10183530966182c45687eb153228cc405855b07ca11141a085870686132c4568a9910161fac5198a5d09c20ae40b043438a8a19321a0c02d0b8212cc01880990026080c2c58353115a1fac5198a39045629742ab8d0c805b18940168ed482d7151425483430a560d040928d9a805b122401680fd8d86085a016c67b005a03f424485650a1224dc188830b0d9a2d044108827103e15543fe880f0ff22974676852f0d860e240b5897d0686165c0b78e0707c2132c3d78689033207843e5857f808a32521a1c4a9096a1b9c136852b1b320de41a18bfd0252115c22c86c30022109c2ee84d50a4900b607e857f0c3e00b22bfc20301fa1224199867b0afe180e184898b127216441c6c3110d9a2b644108827103e06dc0d787fd101e29740b040fd891203f4301838d1daa0dd433d860f0616253417f891f0632222c30ac2ab0cc22d04413881f0abe203c52e812f192a14bc09f460f8a121592301ced5040612242c4c67b0aca15fe284830b0acf1b1c4a645658cf6131e18584c18d8e253a242c59106ea1b3456c881f0352297416d85570ad903f61ba84890a8a12a40f1826d0a561214253867104ee09cc07e82da896b29d4371812506910e361ba85e5071a085c26082e3039e05cc2b28c98894f13d40f144899762123a0b0cadb19da19ec58d816b02c100b6016831284e3306c0588c9881fb09c41ba86e7096a03f42c68489098e) (ReplayFast.packedGroup 6 0x35e10486c503e2096c4a840979316261c49c898d06220a6c4f08559103e2974534806c812719f40248dc30cfa0124015803d005a10a415083750c7a27fc370809310822a4c27f850d0c762d2c485409382620dd434286830bd2092404282f906360c1c16e80c91206061c1c4831c810b17d426589e11042209c54c87d5101e12c409383f30a6a03c41c384e4809300ac01e8481130e263415086e10092210454980818aee01b6362894e809315644408a6907120cec4a7403d86ea12a40f1812d0cce04941238b1f173e151c008402b805a00ac01e80490b8200c404c84b30c1600540368587071e039c1dd834080db00b4015803d009200c400a860b096602642c585c1002610a4163809f071e2c9c0738097108220fc4218b430ffa203c32480eb0b55012602489c7132a26e44b9863f0b2217d4040806d0b06252430f835106262b640068c6c80db0b1c04289b9138e139c214831300da278404983e7104e12f4407842115ce183449840818d86074a024c08100923abc49f8311152e1b0c4d840498bea0124076811f1286035c4b6411f885218fc361813481db1b0c75140d78622363a040c08102aa035c04fc6c3087902062fa84290092020475580ed103e2974361883081030b1c33d863f013e210441f884316862a4c3fe880f0c92020404e855b01d728e435183e5092a0644075409f8cf61b1c0bb40498196131a01ec02b005a00f40b880490b160264305859f0b0e005459384c9028901262418e7f075610a431f804900df0c446aa403d82e200ac016809f169a10f4751803d0bae004c2e0858b096612fc00a838f164e025c037884110862ba430080b904f60af407fc2c3058a185a01ece7f1d4610f401e896d1b1a03b201ec43d1d462d34214863f00920c6418d803d01fe21044218b4315d2203c56384ff0d460f9c491899b097a292c19040ff9d463b9201ec63f1d4610f421b8963131a00f4490890910820e3c02380df16862c342628adf15c5027e015809f0b160264305859f002a132459388410e821b1404a409f89060eac33d830b013e13fc0ec409f8d8a00f2024c67b0d9a2d046598c9f1042207c24c8473008a1ff452e87cb0ab6127c3df832e805700b4214802b09ce012401889c7132a26e42fa863f0b22027c30f86cd0626209c1f986c3101e1fe40e989c10d46173c1e1811e813f0124018802b09ce00b421482c70d8601b4042c3070d8e257a036c9c103a6271c4dc85910c7e00c42fa86cd15b20c4c04f8821104e063c54c880f0ff2015457385cf078606e41f88304809300b401584e7085202143618b4d087a3a8c0248013061222e418886cd103e297403689bb0b721b1c4ac406d8d9a208454c87f1103e297441387f9101e18fc1858b410dde04ac29789b1073208242e8816f088609840f084cb18ee001c1d64049805a00ac04286c3087a2d341998429009201b4259858701fe1b1c2fb40ff8b8212fc2c585d7041203fc420883f10862d0c1ed83e109be02e42d482b5057607bc1f5846081ff3a8c166406d80920824751843d169a139c03680ff136626ec4a183111b0a2b6452c8821104e207c0d78a99101e1fe405c8a5d0b5220b41e185b907d6105c0f787710f7903fe751843d169a04d44d8893f0622361464f8b41152e208441380ff051e1ff440787f90ef618a41f28c9b0ba104d609a8841152615a209acea30dde14bc1cc8529193e32cc54e83f3027d04ae33d863f0c8633b42978c9d07321aa454e813e8093081402485c1096606b42ef40499ce62efc0368821104e207c54c8785101e297402489b3128624ac0bd8361199206d463983eb0d5e165401182d280931ff433d80490d4a0aa464e812989be0582042c02b0d8610f4751808500261b1c1858abc810b00b401586c31d4610f45a684e7066610a404285c1097e04d40948ced161a01bc420883f1086105c57487fd101e1edc13d862907ca1dec64d4085969a139c2148085131e26cc4dd80ed1042209c54c880f0ff216a4351882d07860fcc08fc305008a1ee43e740ed931e1b3407685e2810b021406bc30b1ab102161ba808519da21045a18a9314061b340d48e16810b0dd41c48d0d0d8e08ac58881510ffe2d0c5498a4113c606a44ea40818b22280a015c02d005602042f3802b005a020400984ff061102061998429010a2d3421e80810bae1704018858b013212cc2cf84bf0b0e06b409a84c90256210441f88431686035c40786490f9e047a095c5c10992026413f84bf026a175c4e7801f0a5e09f403b82610f821dbc06b87f504f607840cb842b0ffd035e54c87af115a0fac1d640819cce10f47518081133a261c4cc899b127604d41888d8501ae2a5c5a080ff099615c2040c43d0101021619980850b8200c42c5860b0b3e161c083884101fa33b2083c4c90e820ad4074c6c50b6d035e4108827103e2a643fe83ef101e29743258160810b399c042899d1332302449d85f50719021607485f5010313fc036c603131d00ae040843d010a004c2e080310b160264259859f097e041c2ef806d0f3e078c29985590056273a036c3b900da035a083c0970436041a06bc3b9087a035c47a812b035229043f58a5d0e8e273c0b5412b86ea04aa06bc37504e6035c13b4085810202143cf81e30aa2399c21e8ea306ea054c4ce85e713320c2c4a8848505f2)) (q (ReplayFast.packedGroup 6 0x10fc282804e80d3012c113822903962eca024c033004e005401e8b27108a1c8c421880f0b3e162c26484b30bae00b4214804900da01a403a823b00ed01b600a8b27108a1c8c421880f107e1eb41c784b30bae08142ef82ab15ba1aa41e281370c7a19541a7805d065a1b9c2b08495149101a61728b2710822ba441f859f0b16132425985d704121b1421e84bf0b1e2a9c26d80ff0f5d012600a8b27108a1c8c421880f10821e443ba838f0bae02542db897f0e822c64467819b0b1e164c06d839d0e521d5c0108043064a17e41558add0b4a0842021c2a70a1e04dc029403d8066167c2598027005600b433b867d0d061a1425f803d1082010c36280e90b0e0be43c8858b0992005404a85b70212052402c8741008e18346ba85950b26012c1db822703ba0bca021c59f0b16132425986c50f2202542db874116321654024403d805619f425f8677002a0e3c01688810952010c0748587007a1b1402cc10917560522021c6850d06150c1248755002a0e3c33e858b099212cc015806d00b2010c3d286a1079604dc034406d8d8a12fa021c6850d06150c1248755002a0e3c44084a9040e231433b858b0992010c10482ab076a00f409880590f4a0f2c034c501031101662db8095002a28140d9873f163201262c983b6808716dc04a87550ec200541c784c90bae010c3f587a50a0213bc5e681810f1e16541ce87990222016c02c83f30ca606242d88ab30371010e2db809505aa1cfa019c027005600b40198e7f008610f4024896513360e3c5938a9710820be4188831906360c1c574893b1246242c4a88aa9154e011c06f840b03ba13143328321070627c411086388093189c024884110862d0c5748a93101e02744f084ff0622258c01d898d066a24841be89390c22173c26d80df00aa102c27684e9098a0ea419082c3058a0f9c1468cc70b59015e07580590afd010e02189650bea2c9c4208a930aee0762021c043009313fc21b40339cfe00cc6cf84ff186500ce0138033130e0a5c4f08a5f12ca0e3c4f08821103e2814024850d00060762024c6c5060100ce019804390822a4c02184ff0101010e27f8480806713fc019403d93fe0bf403488fe8067150c103896300660c1c03640338c4e2784410881f00da281415e844f11ba10143d74027805600b421480270bae162c259859f0992012401e85870146210441f8843108a2d0c3c88ae9101e1c8c019843d097e163c5548aa709b62d6420581dd051216dc02b807707de180415d83550ed607bc15581b50085015e2c384b305f20c3c18685850bbe011c02b808b07ce0e0c2d4863d0c7100ce013859f009200f405188410f0e161c2c584c909660ccc015802d053615640748033020e1b1435785a30b6e0b4c27180a68067162c2cf84c9107e0fbc07485590b8a21043c8803300ea1b1426485d70bf616dc55f8c6f03be05b406d851c806721043c8859f01ce10a42eb8843101e211439180770b3e21043c8883f0b1613240194077872e0a9c09b86a50caa0172019c3ef0b8a09f403b80330ede06d40f886c504b616da051c5870b1612cc01589cf053610f44e7829b097e175c310809280bb04bc02e409784fa09240de809b07e62b8a049c01f139e1bb429785cd01261fd42768aa8812709f43e082610b1e132454c83ef0f5e0ca41d683eb07ba16a42388452807b012401384b3005600f4421880f06ea0a8431e86e116d2028c2ef4049804e162c2cf84c90966175c199802b005a19f434284bf0536156402488410f0e025c2c3842b01d2024c2f081070d8a1abc2c985a30b6e2bc4293832481d31b142fb40938b3e21042c387910cfa12fc04980e7985203a2049c5871086203c41f87ad10821e1c3eb859f0ab219f425f858b0992175c214809306c602fc3628078812f00b401580270b3e19dc33e84bf053610e42a880491086203c41f87ad10821e443eb8b430b1612cc2148375054204b431e80e7012e140417c82950b09039e1ba820501472d2c1be409782620dd42ac84c90bae0ccc04983990a02161423d80c90b6e214406e81a905da1abc2d540938d0a1a0c10382490e96049c1f98535189e028c2724049897e03f444040338bae2a643c283ef0a4e0e74331804c804f01246e180970092024c015802d0852039c4108827103e1fe452e84ff12760c444358a990bea1bb4377852f09be0e641ca811f133600cc52c816f03c206d40138a4e823f2a643c283610faa17d42e2829b0996198413e824504c21ef420c80f10d5e0e745ff8527017606f42d3853509c903c626587d515321ebc1d683eb07ba16b428983bc81db096424840eb833207ba04bc049012600ac01e884116862a4c6e183750bea13fc4f0863b0aee0be44a882db0d8a00cc2c0403d807a1bbc1c483951736101c2a8833a8093024c01588670902262c4c3804912720c444f08821104e207c3fc8a5d139e007c14d803b131a025c2e740d793c220843c28a99049204ec0f088d30a2e0e8a04bc6ed0a5e13c427e4049930e262c240809300560dd401e8049139e15642c7884116822d0c17c831905b616044904093805619f404980971b86039c40f8a5d01ad039e27f89e1062224ea06bc67d1dee17d434286830cfa0a6c26585e9040e01dc3b784ff10d624ec18889e11042207c54c878507de281406b8923036a149c1ce866306a9) (ReplayFast.packedGroup 6 0x4c2e0809919da210441f88450f221eb43fe87230056161c00d8559076214042c2841d0bbe0aac09b83c507960dbc12a86290c561abc225818d033e02ba015cced108a1c8c264883f054a21043c88787056a30a455f825b164610cc3a08bff01b60a341b985970eaa1dbc0218189165e07c200fce6700560ebc00f8027005a019402d8a970065019601583af004e007c32f802d02ee22d433b85550c6a18dc03283c70c0a28bc5d083450ac6022423240658cbe18dc31a84a9065a0964134806b028e14aa02dc963129e2a5c15e898d0c0a07dc517893903520d4450883f5153e1e0c3508a64805700ac73340598cbe10e431b8551087602d4622402b803e009c017802d0056015e27f895113360e5454b402f804e197c150802d0c0a093451783ff1b32104442682ce8057043432f8987129e15641ca86f1152e21044c68a930c0a093401c83ff0821007e013802d003e399c1d7802b152e00cc017817680671684420883f108a1e1c3c88a930f321c8c01c84ff06fa117c1e7841d127500ae4c780cb12c6253c6768a970616210401985ff0f22248420e8968803f399c013802b009e3bdc00f801b152212ea00fcea3009e3bdc2f689e3104e207c3fc8a5d06f6007c37a86270992136c2b0805593c6207c52e8a970a5e2e0c0a58261075a334a027cea3129e1874185401b89520dd425381e306922c7c00d8c988057009c01685c50c0a00ac25d884110861e1c3c88a93101e00e41be8633008e0b8c1ca807f005e366401984ff133a21ac49d80d904b632040ee80d1009e00f42558b9f0a21013e37386070aa100f653a86e1031604042c680b7097a2a8c33786a6805700b401386050056171401780331b8e12a430283950dde21043c387911526143427f8039121624ec023825b190201fc0ee80d1046a0194092818b020202dc55181a90446012c42e834c8067219c4c789871272253c15a8395061625fc37785ff108220fc422879108661c8c5918c8101b613ac152832505be1d64021402f819619ec17a402b89520dd401f84a703c62a041218b1f003719a454680830036119c2964027804e1b1c01782f9007a12cc2c58031004e00ac01682b10292016436189ff097e1304019867d0b1e132c04a8bc302ed00be01386c7005d01262f488530a5e0782017c03d0966162c01880270b6e00bc00a80950d8612fc2c78bed10821e44574874111ba20b426580d10816151427d402f807a16dc2fd84b30b1600c42eb802d0056009c04f84e708521224265804f0dde210441f8843108a2d0c57487ad101e1c8c02484bf0b1e35040f2882d154e07ac3a0802f01ee015415a805700b6157c28c835901560f5c08782a30b51016e2c7824903d21d7c1f581aa809f00c433e84e0807b009c363803d060e0c6401580271b4a0be4016809f09ce10a44af82b10292253c42d80590d8627fc4ab84c10cfa163c265803302ee252c420883f108621145a18ae90e821eb44078723105a2a9c16280f700aa015c027855f022a0d6202bc55d093a1462027c2c5058607840f482a707ae017408982e080670dd43cf803305b500f601386c7007a013c4b989b9132a009c04f86cd103e281441387f91042257c15e88dd01a2015c36189c10b1e2aa420584fb1aae151202bc02b004e027c366881f140a00f4027897312be2d5c46e89b9132a1b0c4e080e50b1e19fc4b982bd110e207c50288210f321ebc26684cb07be11b42548545068614ac0ab80d51292096470a8917019a06fc035404f807a009c363809f0d9a207c52e83af02ee2a5c04f86cd103e2974502882109ce1b0c4b58c3312ae0af40b480038a1a000a01ec0270d8e013c4dc80491382163c01580270912265404f86cd104e1fe44af803d15e624c44108a990b1e132c3d782b50a1a252448b83750b02102201ec04f137200b40158027013e01244e0895f132a122427384290d9a209c3fc81210b1e132c44388290e4620843d7802f056a0afc4a4803d0726015c49882ab08fe056c1e5405786ea208454c858103420b6a01ec67f0996209c40788210f5a1f5454c84a5047a00f41aa853907d6146c09984e4809f00ac0138489005a027c21480490d8e1b3440f8a5d09ce013c4aa85b91361013e366881f14ba21644108a990fe214bc33085e904921f2c130876d104e1fe4407804f0dde0e54588894f0b1e2a9c265803d00ae1eba027c6cd10422a643f88661103e297429785e904c21ee413e88290e4628143c2867d18661bac20c8957009e250415a84df01e22ffc55f825b091e0e7406980ae809f1bac33e86cd10422a643f8881f14ba14bc33085e9049220a4391804f12520aac09b809b0109013e375867d0cc21b3440f8a5d0a5e17a4130876d04fa1d84502882115322a4c104850d04961a7c15482eb106612b2024c6c3004f009c0b8403d8492025c02d81268067072c2a84027805600b421480270066175c2c584b30b3e0054264803d164e210441f884315d2203c024804f00d208142ef82ab0d5204bc36284bf0b1e136c6328b590f5e0114162811880d30b945938843101e21045748b43107e12cc2eb842904121b1421e84bf0b1e2a9c26d805516b21ebc5e382c3058a0a341b9875f0f961dbc0dc81ef14820a9c2e3404f85f212cc04a82b1021205243a08059008e163c4ff84bf0c1a01a431b86390706))) (q (q (ReplayFast.packedGroup 6 0x5e02d810d002e31145cd8550802f36641bc83ff0c8e005c291401192522c44530888a800f0004363802d0002009c00d80070562002c0a440078036001c7008007003600b42148ea30022278c2f68827103e203c3fc8a5d0dea16e44ac891b0cd6294c6768c950556128c1cc812f027d001e00c801b0002009c0168613000e26544af89c7138225244f182b5104213442548545068614ac092852507fe08d2003c01b1d46082400c802d0002139c013804f003e278c2f68827103e1fe452e86f50b72216c4ac866b142a33b4251852f0732110c0f084cb000e015200fc6131376255c43b894116220ad4377897f1082210c0ee87870f22203c55f850d01a2243c023807f1b32007c06c802b00671b9c2ba85bc805729d401e818b08aa04045c38b1e803f15141a183e309f5006e3618000803300b400084e7004e10a41ba801b0d86002c7008ea30022278c2f68a971042209c3308b83070a0e641cb87fd0ff2165c582822b04c218bc1eb8b948023255c2a5892880170dd4309841d039e0cc40588a8106962c7c0418a8d00960694008822302f213ec21882ad193216fa000c027005a007c00082f90016006432f86c5006600c42c58015097e0e3c33e86ef1082210c4228787101e1c8c01583b50b0e184c1428b53145e16ec2c281cd07f6011c14e8b3701860412015c65f05f207dc01585e50bbe0c5c15585850d52024425e80670a9e0ffc0968c3d053e12441a782d908b60f2459b8102806700b4013801f0016000400c806f0d8a197c17c802b01c20244033854f098a0ffc14f8491196e116c59b82f702c6087200cc0330062162c2cf80130b82026400a84c9164e20fc421880f00321b142c384a1097d006601585df062e2b742c285e5003100ce0378b3f0057184c1334019807e0244033829c80170004013802d0016197c02d82a10c322efc186858680170ccc00082f9003e009c01684290016175c018858b0b3e004c2e0809909921b1434c84bf0032161c187830d0b0a177c023861300fe366401584f30ab220fc4218bcb0f5a1ff440782b90762103c0a882af089a01b2015c033065a20fc53a87fd024a188c0a8401980260dd403482db0bbe068c0e184a68017000400f802700de0be41ba806905ba0b6c07080c90346072433a808f0032129a000c01f004e00b401580310b16167c2648045002a0e3c03286c5097e19f45938841107e210c4228787101e1c8c00580430b0e0d4415b80010fde2f1c5118a87022e02a2021c67d0c4200541c785d70b421b5c0fb82fb0bca177c15581c3026e04bc69781d68017197c00a84a9065a010c1a7800b0b0e01d41da4065806200541c7858b0b3e132400985c1013233b441f8843101e1b1425f859702462f1c2ef8587083a0df2022c02b0b16167c26480310bae007c01385a1005a10a436b806b0c42197c086802f00b60a842ac84bf0bbe08bc2c380590cfa13cc15581c3108220fc129878715d21eb423b84db00ca011424984950d3a147c08584f680d70ccc015858b0b3e132401885d7003e009c01684290026170404c86c50d3212fc0358559139e070c5e5883f1086177c3d687fd101e01a41d8840f02a20abc2c3844d033a01b615d828d06e61f2c3c0804504a21a9a035c5c101321b1425f8013006620fc42187fd101e0544091822b0bbe184c1be804700fe366419684f5069500ae0158e6680cb1f343e787c9075a2f6432e405b8cbe184c5b684108057007c032802b00b61b1414c881f14ba0f1c0778559098500ae03280270056197c00f802d09520cb4021834f0016016c36282991042207c3c2879914ba03bc035806c80eb1fbc309852080db3b9c14c406b8cfa1bac610839b12d50196013802b0cbe00b4214810d005e0a8402c867700d60a6440f8a5d139e1bbc1c480651736184c14e8067082101ae4c3861d059500ae00f802b00d625941c78a970d8a266a035c01f005613fc02dc963071e2a5c362898c8057007c013802d085200ac02d84ff133a19ec032806b10822a4c362829880d7082433d84cb09fe0b942f4852f0dda1574130876d0d8a0a644cd8821104e165c2f68c770ff203ac2e8406986ea0bfa032c0871246185401c405b805a009c00f802b0d8a1a6414c881f14ba00ce36284a910620e2425a879f065a0ddc6cc84c507fe124422c845703f900ae4c780cb130e00ac49c86c5131e032c4338e05131a18744f18a971682209c1cc83970ac21fe413085cf09b60eb42788cd28057261c1ba82ff00722484413881f0bfe0aac4078a5d0d4a338431e81e2803f009c016801f0562042420e8148803f009c2d0802d003e00c42c5859f0bf616dc0198015012a00ac2e0805b1102063468e8841107e211428087870f221e64391858511ba036c032858706a2000454387ef067202a41404065802a07dc20e8605042a177a02dc0270cbe00c42c5802d09520cb41a780430016161c1da80b30c2616145178235008e053c0a68147020210bc2954043898a0ffc076402b8992175c676802b108220fc42285870f22301c152872311ba12bc06e80db0b0a0a3420e87550326177a019c58b099216dc2fd80310bae009c19980330cbe043401782a11102156425f8587108221140e380a702da166c2cc82b50f0e1c8c06d85390a6a2a1c10c4033866616dc2fd858b0062175c013802d0dae) (ReplayFast.packedGroup 6 0x85c02282e90d9a208453780510a6e276a028c6c70159012e028837d008a0ba4028807900961b0430980ad0a6e019441a8a9313c63332032c00304ca1b6a025c0450ae60ba44f380651042209c4148a6f101e1c8c03685370a1a012a036c04505d217fc006898d10ce258c668835705562ce41af806d079a14cc3f48c9480a3000c2148079008a0ba4079841d00fe00e44108a6f0d82014203fc00300f210740798429008a0ba43638065104229bc028c07f1ab601444c6407f80ca209c3bb882114de25ac42f8963129624742f6806305062b840f3820d00f706f42a94079808a0ba421e86cd104229bc191853712c60f644c5405394fa000a028c921129e36fc4fd4041858e000e00180258d7a0112011c52f00cd007e174804480070114174856b00de0ac401280410bae03ec25f85b7056a000c2c585a10bb614dc181801f106a20dc41c81fb0b9616642cd8791101e1c8c05d80bd07aa0a341aa87590ebe008c02885f10b9202a446c8053158901462cd807b0376014403c885480f7354c57a80798cfe1102011c6570cb2008a012c02500ef006c35f8044804b01bc15880450ad60ba4012898d0bb620d454986bf05310096022856b06ca01bc15880030b420ba42f68d85001a100c4108827103e20a429b853d14de1e1440787f9140a1c8c433894f18d227d458a807b056a01b401284dd0362079c0504025832a009203ac6790c82054434581eb046501ce2c78a1680df1b04022406d876612dc09c81bc80d707ac1f685d480d315140e882b3063d019e330800d08f9019644589e3125100be0178509007d005e00b803e80c3059428c40018002047202dc00109a50166000825680ab00045b5404f80020d72025c00118d5012600085f2808f00042f5404580020cf2021c00112b9010600085b4807f00044c9403d800226fa019c001139900be0008982805b00044db402b800225c2013c15d0829006632d86dd04be16aa006c6570a762c1a001c001000612cc2c380190be610f400682b1000216d42c582e90a6e12cc25f858f0ca21b6c41a8b43150a0b243638600801b00042da858b05d214dc25f858f0ca2161c69086db07d620d441b883916862ba44078a85035e003407d805f155a0aec1e1822d009a060c08781408033006400180e90b0d00660008003096616d4328858b0b0e006417485370db620d43c380270d8a1b0c2db859f162a168c08340278002000c2da84b30b0e19442c5801905d214dc36d8835005620bc3ce8837101e1e443c387d71686132c2e285d7085600b43b580fb062a1b142db8079056a0a2c05f80bb03da07c4211859316ae31bc0d382df08821d3422340198002000c00c858b0b0e12cc2da8027106a1e1c07d86c30b3e04f40834027800227dc2da40198002000c01884b30b6a19442c585870bae00643d3880b107e03ec4fb8231106a06bc0db8b430fae00b4297846f004d00b61d2802d0a8202fc00f84e505760fac1aa402d899e06f41f483f301761392015c36b036e282a013c27d040e2a7464840198002000c25985b50b0e29bc4fb40038002000c49c898b1b96264a001c001000621cc4db893f1bc60c4400c843d1362100c366853f0a6e15044108827103e2a4c17484f914de203c3fc8a5d04ba01842d9854d07a60cdc0de816f153a08943b5859b192a07ba00cc4ff004d000e015843d00060ba42b583110d9a208453785db00021b3440f82e9099626fc2c7873f056a05f2001c0011642372c000843d16420c44366882115321fc440f8a5d104e1fe426f862d139a26fc593807314b21bbc001858f0a9a05bc1ca83990126110c06b804904120062015c56f1b961b0c00d40278d86266200fc36d0a8202fc673401b80020a4a00cc0010b1e220c4978e2d0cc6059a00bc0011111000e4108a990c7e192c001401189962e72005c79b097d00063828000800f17ec3774003903e2974413880f10421ff4094400180021b1c00180310002009c01685fb0b6e006c25f867d000e161c15882b5019e177c309800b0cbe1bbc5178033108206a41a78ba88017004c2e08ced07c220fa003c0030062006c25f867d0bf6009c01680070cbe1bbc1508841002a07dc3c882150c26177a003c003003612fc2db85fb006200b40008027002617046768841107e2ba41f08acd012a002c2ef400380061b1c0004003800e00041d786c300062d44008801712be27045048930802f0ac40208a9701f1004600182b1000e00b4013800100221b0c32f861316a600cc51785bb069e2d74372814f03520fec11a814d002e080416b814313c617b440f83f514ba2fb44a44017808e05fa001c02d004e000400380110d86197c1d784e703ee13042f2861302921b34410881f14ba2814072817701de2a5c619855f12ae000c4b54011800e0ebc00080270b421b0c0088209002e2d441588019110e26544af89c7138225cc4a4859719a6278c265811a80330ac45a88ea30dde210441f878715261e64366861b152e255c4b5897f14220d444524011875e17640a48ea30dde210454989e30021005e016802700021b0c00383af083a042400b8019132a257c4e389c112e6132c15e8cd280333a8c377884115261b3430e850d152e243a00bc1cf083a184c25485450a5602c44bb8330800f0004013802d000e197c01782a100b211e400b86c7074d)) (q (ReplayFast.packedGroup 6 0x195c32c859f001e0ba42c585b70036005c014882f0ee6009a00bc001001a12fc03785b703ce0aac1c880170f222ba457985d500d60bba00bc00100ee003403785b70722162c29b87e1101a20d43548063002d006e000800d0c7a01bc00e86bf0b3e003c25f85b70bbe079c0a4822f0cee19fc3408635088a007c00d879115d2100417886af057e0fb42e9401b800201dc006801d05d201bc0a4858b097e1f84143801b0949007e000800d00ee12fc340867f0cae19640378149045e177c2c585b70726110412481bd0e4e018c01088350eea2b8200ec001097e01bc2db85df03ce052411780310bf619f403880c6803301dc00080090b1601bc2db8083011e184c029809f05f202745db863d0b0a0f9c00182e9001e14dc36d88350fae1e4427280b701ea022446e8014800701dc00080090b1601bc25f80310bf619f43048d4b0a6e00540018506801701dc00085c10afa01bc00585b680130034000807700de16dc25f84b3009210f4328858f05d20064199858b0a6e07b469086db05820afc1f583f3106a20dc417837300122ba4407880101721e743c087c70786013400d84510cf20f9403a401b80ee14dc2658061159100660008077001a012417484b30ca210f403785b7097e005404a83d906ae0e2c11c8073106a20dc417863116862ba4407879714820f0c19c8191067d005e0de805d051e125428c4013800201dc00685970b160ccc01885b70bf6001c3048e59107e14fc2a082bf14de1ff436e8629069e0d9c11581a7041605d2008c00100ee00c4009801d1a9500362eb8001808a000435f837c800701a4042823f077e10d2000c00300361afc001800d008600cc0008a970d8600f2006c0030d8e006a001c023003e000c2f2800d00320044048835b104229bc36d85ff0af1004600c800d0006007c011848100da14dc4f5802a801b000c2f28023005a024401b40038006006400b84ff0c4e253c2bb8821104e29bc40786dd069e00344c580a1124234cc5a2849b0a0611d2006c01f0006005c27f8019129e0c1c583853d0c4e00342bb882114de1b741b381d50eda1d8c0d38827101e2a640118011005e34cc5a2849b0a062ad2017c577104229bc36e8367103e2814413880f15320c1c4198cd50516108c29888ec802f0064001801f0046254403389868007000c00b86bd0046000c10986bd1345005e00c86590c7a007c00180230dd200bc31385590072024c0ff835b1682208400b868514de018c01f4039805e13fc0f9402f8032194431e801f0006008c079899912a2024c1838577103e2a4c52e892312a214bc1558395049500663628002802f196432b826b103e29744c38995129e0e5429785cd0a8601f423e40038046005c0018019003e00bc4338047130e24844c6806500721b044108827129e29bc407808d0a0619fc11b402f803e006400b8003004614dc27f8d95160d006600b80030046082402a802f007600640258b0680770154028402f8d820154011804e802f00bc21e4003804603cc02c800303fe0d6c410882714de1ddc13586570cb2221400b86331df21424013c0630075005e02c800303fe005c013840300460d6c413877701e6261c2818040802f008c02c800306b607fc17488851cce008c02b826b129e261c4c68c330119000e02c802d002e000c235801f0cb21b0401180651af6008c59f8065004600e43308821103e29bc52e826b066e0f1a032c023008e261c4c689950ab222f202cc02d00ab008c04f8bb080a3008c174804f80a20162016c02303e619446e140238d8600b4011802f842e027c03240238d8e008c01781ff160e1b3440f8a5d003e14dc35f804e805f008c01680a1013e0d3c36e89071069008e361802f00ca1afc363802f03fe1b3440f8a5d00461424027c94f131a16e44ca40238d8e007c079802f03fe009c20186cd104e1ddc02084cb10421f541e088290e461eb4131865700460da40ea820f0e561d6c010807f0a1e00fc4e08ae1126100fe366881f14ba00fa011c6cd103e29744af83690bd2008a020c26310ce253c490898d06d2195c01dc07b15c1009e0ff80f30a6e14ec29e86d910ce253c490861d0aee19641558829041e1c8c3ad8026805f005c016863d0102020c04f809b0116170c1fe8bfd012e340c017402d8d86007c363802d0d7e013a00cc43d0a6e14ec29e8867129e262c19a803b131a0c1c4108827103e2b6454c8a6f101e1fe45028019078606f4020844105d5013e21e804f00aa019e29b8086805b1afc596801f009e14dc3638055087a0e542bb830700fa208440f840315322974131802d0bd223a40334087860e2c1a002c005010d00d620980348007090400140a18836000a04fc41d000502764ef800281371acc00140999a02000a04bc0c50005024e0b980028083010424b4091843e000a047c2910005022e56a800281132c04001408780820302042c3710005020e0e7800281030c9c001407f8312057c0ac835880f315141364017802e01bc02286bf009501b6183842480cb17b46d7405189fe013a025c3070c65010e1838042808f0c64490403f8bd2019a017c6410c4900b652d84b0802f009400b402b8d9a12044f08dc2802f012c00b804b0036012c0178003008a012c01e802b05d21b1c02182bd007e278c02384cb104210743d7858f0059012e0258bb10096) (ReplayFast.packedGroup 4 0x1280010b16002c2d780050012000a002c00100ee001425f800b0b5e17bc2c585c1000e19e417485370db61dfc21688348007000c002c001001616bc2c5800500120072002c001001616bc2c5800500131afc32740058002003403b80090c7a020c2e183e70cae196432084bf001616bc2f7858b00de16dc01885fb0cfa1bbc420883f0fae2ba453787ad03d6018c0d381d50f7e0e7c3a2800f0a6e142c00284e4801f000403b800b001218f42be80830b862ff431a8eeb097207e40058bfd0012020c040826d000212fc018867d0a66122c04c805a8017000403b800d0b1600242d0806f0b6e12fc214800f0afa170400585970bbe027c2c28109000e0ba4265853703da1b6c16082bf106a20dc41c87d710021c8c157840f089a11241aa83f7088213946a980a50309001e03b8001097e170433c85970afa162c03780310bf60044003860901c6005442085330a6e111403c80130d621802007c00100ee0034214858b00de16dc25f80190bbe08bc0a481e7003a0ba435f85370b3e003c36d8835106e1e44574880f0656048c02f849b002e09841e881ed006a174a00bc00100de16dc1c98274801f000400e86bf0b3e162c280800100ee00342ef84bf045e01bc0a4801d0d7e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469668 : (runProg 6 (evenMask 217) (s2469668,get4 s2469668 0) p2469668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h32 h44 h56 h58 h59 h61 h106 h112 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2469668 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3806,(R u1 Z10 1),(R u1 Z10 1)⟩,Z947,(R Z1741 u106 106),(R u56 Z2666 56)⟩,⟨⟨(R u71 Z309 71),Z3934,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1120 7),(R u70 Z1938 70),(R u56 Z2813 56)⟩,⟨⟨(R Z575 u108 108),Z4016,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1379,(R u44 Z2227 44),(R u123 Z3256 123)⟩,⟨⟨Z739,Z4110,Z739,Z739⟩,(R Z1529 u96 96),(R u128 (R u112 Z2469 112) 128),Z3524⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3859,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z998,Z1780,Z2700⟩,⟨⟨(R u1 Z370 1),Z3956,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1156 71),(R u7 Z1974 7),(R u56 Z2866 56)⟩,⟨⟨Z612,(R Z4037 u106 106),Z612,Z612⟩,Z1405,Z2304,Z3335⟩,⟨⟨(R u65 Z821 65),Z4130,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1552,Z2541,Z3606⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3883,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1041,(R Z1850 u108 108),(R u56 Z2755 56)⟩,⟨⟨Z442,Z3976,Z442,Z442⟩,(R u57 Z1232 57),(R Z2033 u48 48),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z656,Z4057,Z656,Z656⟩,Z1457,Z2348,Z3388⟩,⟨⟨Z873,Z4157,Z873,Z873⟩,(R u32 Z1589 32),(R (R Z2591 u113 113) u122 122),Z3663⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3912,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1076 6),Z1892,Z2785⟩,⟨⟨Z503,Z3996,Z503,Z503⟩,(R (R Z1320 u89 89) u122 122),(R u44 Z2128 44),(R u128 Z3198 128)⟩,⟨⟨(R u7 Z697 7),Z4078,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1492 32),Z2399,Z3489⟩,⟨Z902,(R u65 Z1673 65),Z2639,Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3826,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z951,(R Z1745 u106 106),Z2681⟩,⟨⟨(R u71 Z313 71),Z3938,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1127 7),(R u70 Z1947 70),Z2818⟩,⟨⟨(R Z579 u108 108),(R Z4021 u106 106),(R Z579 u108 108),(R Z579 u108 108)⟩,Z1384,(R u44 Z2237 44),(R u128 (R u112 Z3302 112) 128)⟩,⟨⟨(R Z761 u48 48),(R Z4114 u106 106),(R Z761 u48 48),(R Z761 u48 48)⟩,Z1534,(R u128 (R u112 Z2477 112) 128),Z3568⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3864,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1003,Z1799,(R Z2722 u61 61)⟩,⟨⟨(R u1 Z383 1),Z3960,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u56 (R u32 Z1178 32) 56),(R u71 Z1991 71),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z622,Z4042,Z622,Z622⟩,Z1416,(R (R Z2323 u105 105) u125 125),Z3352⟩,⟨⟨Z845,Z4135,Z845,Z845⟩,Z1572,(R Z2562 u58 58),Z3616⟩⟩,⟨⟨⟨Z188,Z3897,Z188,Z188⟩,(R Z1051 u69 69),Z1860,Z2759⟩,⟨⟨Z459,Z3981,Z459,Z459⟩,Z1271,(R u57 Z2067 57),(R u123 Z3050 123)⟩,⟨⟨(R u70 Z668 70),Z4062,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1477 u89 89) u125 125),(R u112 Z2359 112),Z3441⟩,⟨⟨Z880,Z4165,Z880,Z880⟩,(R (R u32 Z1611 32) u64 64),Z2598,Z3671⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3918 u106 106),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1091 70),(R Z1904 u69 69),Z2796⟩,⟨⟨Z516,Z4002,Z516,Z516⟩,Z1339,(R u44 Z2172 44),Z3211⟩,⟨⟨(R u7 Z704 7),Z4083,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1497 32),(R u112 Z2409 112),Z3498⟩,⟨Z911,Z1699,Z2649,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,Z977,Z1754,Z2688⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3945,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1142 71),Z1952,Z2844⟩,⟨⟨Z586,Z4027,Z586,Z586⟩,(R u32 Z1388 32),Z2276,Z3319⟩,⟨⟨(R u1 Z798 1),(R Z4120 u106 106),(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1539 32),(R u57 Z2493 57),Z3575⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,Z1022,Z1829,Z2729⟩,⟨⟨(R u65 Z399 65),Z3966,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1214 u96 96) u120 120),(R u71 Z1999 71),(R u57 Z2928 57)⟩,⟨⟨Z633,Z4047,Z633,Z633⟩,(R Z1426 u96 96),(R (R Z2328 u105 105) u125 125),Z3375⟩,⟨⟨Z856,Z4147,Z856,Z856⟩,Z1578,(R Z2567 u58 58),Z3633⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3904,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1060 6),(R Z1875 u5 5),(R u56 Z2764 56)⟩,⟨⟨Z474,Z3985,Z474,Z474⟩,(R Z1292 u58 58),(R u57 Z2076 57),(R u128 (R u123 Z3085 123) 128)⟩,⟨⟨(R u70 Z677 70),Z4067,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1482 32),(R u112 Z2371 112),Z3447⟩,⟨Z889,(R u1 Z1644 1),(R Z2616 u59 59),Z3696⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3922,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1100 70),(R u6 Z1915 6),(R Z2802 u120 120)⟩,⟨⟨Z526,Z4006,Z526,Z526⟩,(R Z1347 u59 59),Z2181,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4088,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1512,(R u112 Z2413 112),Z3506⟩,⟨Z921,Z1707,(R u56 Z2654 56),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3839,(R u65 Z32 65),(R u65 Z32 65)⟩,Z992,Z1771,(R Z2695 u120 120)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3949,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1150 71),(R u7 Z1967 7),(R Z2853 u120 120)⟩,⟨⟨(R Z601 u5 5),Z4032,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1393 32),(R Z2297 u61 61),Z3327⟩,⟨⟨(R u1 Z806 1),Z4125,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1544 32),(R u57 Z2502 57),Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3879,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1034,(R Z1846 u108 108),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z428,Z3970,Z428,Z428⟩,(R u57 Z1225 57),(R u71 Z2004 71),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u6 Z648 6),(R Z4052 u106 106),(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1450 u61 61),Z2336,Z3382⟩,⟨⟨Z866,Z4152,Z866,Z866⟩,(R Z1583 u96 96),Z2586,Z3645⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3908,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1069 6),Z1883,(R u56 Z2768 56)⟩,⟨⟨Z486,Z3992,Z486,Z486⟩,Z1312,(R u57 Z2083 57),Z3178⟩,⟨⟨(R u7 Z688 7),Z4072,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1486,Z2394,Z3471⟩,⟨Z896,(R u1 Z1655 1),(R u123 Z2625 123),Z3719⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3928,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1110,(R u6 Z1923 6),(R u56 Z2807 56)⟩,⟨⟨(R u44 Z540 44),Z4012,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1375,(R u123 Z2216 123),(R u128 (R u123 Z3242 123) 128)⟩,⟨⟨(R u71 Z729 71),Z4104,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1517,Z2422,Z3517⟩,⟨Z931,Z1720,(R u56 Z2660 56),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3811,(R u1 Z15 1),(R u1 Z15 1)⟩,Z948,Z1742,Z2675⟩,⟨⟨(R u71 Z310 71),Z3935,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1122 7),(R u70 Z1940 70),(R u56 Z2814 56)⟩,⟨⟨(R Z576 u108 108),Z4017,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u32 Z1380 32),(R u44 Z2231 44),Z3257⟩,⟨⟨(R u32 Z742 32),Z4111,(R u32 Z742 32),(R u32 Z742 32)⟩,(R Z1530 u96 96),(R u128 (R u112 Z2471 112) 128),Z3563⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3860,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1000,Z1796,Z2707⟩,⟨⟨(R u1 Z373 1),(R Z3957 u106 106),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1158,(R u7 Z1976 7),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z613,Z4038,Z613,Z613⟩,Z1409,Z2306,Z3339⟩,⟨⟨(R u65 Z824 65),Z4131,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1553,Z2545,Z3613⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,Z1043,(R Z1851 u108 108),(R u56 Z2756 56)⟩,⟨⟨Z448,Z3977,Z448,Z448⟩,(R u57 Z1234 57),(R u112 Z2042 112),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u70 Z661 70),Z4058,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1462,(R Z2351 u48 48),Z3390⟩,⟨⟨Z875,Z4159,Z875,Z875⟩,(R u32 Z1598 32),(R (R Z2592 u113 113) u122 122),Z3665⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3915,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1077 6),Z1895,Z2786⟩,⟨⟨Z504,Z3997,Z504,Z504⟩,(R Z1321 u122 122),(R u44 Z2130 44),(R u128 Z3199 128)⟩,⟨⟨(R u7 Z700 7),(R Z4079 u106 106),(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1493 32),Z2401,Z3491⟩,⟨Z903,(R u65 Z1679 65),(R Z2643 u113 113),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,Z952,Z1746,Z2682⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3941,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1129 7),(R u70 Z1949 70),Z2819⟩,⟨⟨Z580,Z4022,Z580,Z580⟩,Z1385,(R u44 Z2238 44),(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩,⟨⟨(R u112 Z778 112),(R Z4116 u106 106),(R u112 Z778 112),(R u112 Z778 112)⟩,(R u32 Z1535 32),(R u128 (R u112 Z2481 112) 128),Z3570⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3866,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1004,Z1800,(R Z2724 u61 61)⟩,⟨⟨(R u1 Z385 1),Z3961,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u56 (R u32 Z1181 32) 56),(R u71 Z1993 71),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z625,Z4043,Z625,Z625⟩,Z1417,(R (R Z2325 u105 105) u125 125),Z3353⟩,⟨⟨Z847,Z4137,Z847,Z847⟩,Z1573,(R Z2563 u58 58),Z3619⟩⟩,⟨⟨⟨Z190,Z3901,Z190,Z190⟩,(R Z1053 u69 69),Z1866,Z2760⟩,⟨⟨(R Z469 u106 106),Z3982,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1274,(R u57 Z2070 57),Z3052⟩,⟨⟨(R u70 Z670 70),Z4063,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1479 u89 89) u125 125),Z2363,Z3443⟩,⟨⟨Z882,Z4166,Z882,Z882⟩,(R (R u32 Z1612 32) u64 64),Z2607,Z3689⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3919,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1093 70),Z1905,Z2797⟩,⟨⟨Z521,Z4003,Z521,Z521⟩,(R Z1344 u59 59),(R u44 Z2174 44),Z3231⟩,⟨⟨(R u7 Z706 7),Z4084,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1499,(R u112 Z2410 112),Z3500⟩,⟨Z913,Z1701,Z2651,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,Z981,Z1760,Z2689⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3946,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1144 71),Z1958,Z2845⟩,⟨⟨Z590,Z4029,Z590,Z590⟩,Z1390,Z2278,Z3320⟩,⟨⟨(R u1 Z800 1),(R Z4121 u106 106),(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1540 32),(R u57 Z2496 57),Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1025 u5 5),Z1831,Z2736⟩,⟨⟨(R u65 Z405 65),Z3967,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1215 u96 96) u120 120),(R u71 Z2000 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z638 6),Z4048,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1428,Z2329,Z3376⟩,⟨⟨Z858,Z4148,Z858,Z858⟩,Z1579,Z2579,Z3641⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3905,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u6 Z1063 6),(R Z1876 u5 5),(R u56 Z2765 56)⟩,⟨⟨Z477,Z3986,Z477,Z477⟩,(R Z1293 u58 58),(R u57 Z2078 57),(R u123 Z3087 123)⟩,⟨⟨(R u70 Z679 70),Z4068,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1483 32),(R Z2380 u106 106),Z3458⟩,⟨Z892,(R u1 Z1647 1),(R Z2618 u59 59),Z3707⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3925,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1102 70),(R u6 Z1918 6),(R Z2803 u120 120)⟩,⟨⟨Z527,Z4009,Z527,Z527⟩,(R Z1348 u59 59),Z2183,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4089,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1513,(R u112 Z2414 112),Z3508⟩,⟨Z925,Z1710,Z2656,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3841,(R u65 Z33 65),(R u65 Z33 65)⟩,Z993,Z1773,(R Z2696 u120 120)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3950,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1152 71),(R u7 Z1968 7),(R Z2854 u120 120)⟩,⟨⟨(R Z602 u5 5),Z4033,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1394 32),(R Z2299 u61 61),Z3328⟩,⟨⟨(R u1 Z808 1),Z4126,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1547,(R u57 Z2503 57),Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3880,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1035,(R Z1847 u108 108),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z431,Z3973,Z431,Z431⟩,(R u57 Z1226 57),Z2005,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u6 Z650 6),Z4053,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1451 u61 61),Z2337,Z3384⟩,⟨⟨Z868,Z4153,Z868,Z868⟩,(R Z1584 u96 96),(R (R Z2588 u113 113) u122 122),Z3649⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3909,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1071 6),Z1884,Z2771⟩,⟨⟨Z490,(R Z3993 u106 106),Z490,Z490⟩,(R (R Z1317 u89 89) u122 122),Z2122,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z691 7),Z4074,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1487,Z2395,Z3472⟩,⟨Z897,(R u1 Z1659 1),Z2627,Z3721⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3929,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1113 7),(R u6 Z1924 6),(R u56 Z2808 56)⟩,⟨⟨Z556,Z4013,Z556,Z556⟩,(R u32 Z1376 32),(R (R Z2218 u105 105) u108 108),(R u128 (R u123 Z3243 123) 128)⟩,⟨⟨(R u71 Z730 71),Z4106,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1525,Z2424,Z3519⟩,⟨Z933,Z1722,Z2662,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3816,(R u1 Z16 1),(R u1 Z16 1)⟩,Z949,(R Z1743 u106 106),Z2676⟩,⟨⟨(R u71 Z311 71),Z3936,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1124 7),(R u70 Z1941 70),(R u56 Z2815 56)⟩,⟨⟨(R Z577 u108 108),Z4018,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u32 Z1381 32),(R u44 Z2232 44),(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨(R u32 Z745 32),Z4112,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1531 u96 96),(R u128 (R u112 Z2475 112) 128),Z3564⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3861,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1001,Z1797,Z2713⟩,⟨⟨(R u1 Z376 1),(R Z3958 u106 106),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1163,(R u7 Z1978 7),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z616,Z4039,Z616,Z616⟩,Z1411,Z2311,Z3341⟩,⟨⟨(R u65 Z830 65),Z4133,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1560,Z2548,Z3614⟩⟩,⟨⟨⟨Z163,Z3886,Z163,Z163⟩,Z1045,Z1852,(R u56 Z2757 56)⟩,⟨⟨Z450,Z3978,Z450,Z450⟩,(R u57 Z1235 57),(R u112 Z2048 112),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u70 Z664 70),Z4060,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1468,(R u112 Z2357 112),Z3415⟩,⟨⟨Z876,Z4160,Z876,Z876⟩,(R (R u32 Z1609 32) u64 64),Z2594,Z3668⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3916,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1086 70),(R Z1900 u69 69),Z2787⟩,⟨⟨Z506,Z3998,Z506,Z506⟩,Z1322,(R Z2142 u58 58),(R u128 Z3200 128)⟩,⟨⟨(R u7 Z701 7),Z4080,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1494 32),(R Z2404 u48 48),Z3495⟩,⟨Z905,(R (R Z1687 u105 105) u113 113),Z2647,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,Z973,Z1749,Z2683⟩,⟨⟨Z315,Z3942,Z315,Z315⟩,(R u7 Z1130 7),(R u70 Z1950 70),Z2823⟩,⟨⟨Z583,Z4025,Z583,Z583⟩,(R u32 Z1386 32),(R u44 Z2239 44),Z3317⟩,⟨⟨(R Z786 u96 96),(R Z4117 u106 106),(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1537 32),(R u112 (R Z2483 u108 108) 112),Z3572⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3868,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1013,(R u44 Z1804 44),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z386 1),Z3962,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1190,(R u71 Z1994 71),(R u57 Z2926 57)⟩,⟨⟨(R Z627 u69 69),Z4045,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1421,(R Z2326 u125 125),Z3372⟩,⟨⟨Z849,Z4138,Z849,Z849⟩,Z1575,(R Z2565 u58 58),Z3620⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3902,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1056 u69 69),Z1869,Z2761⟩,⟨⟨(R Z472 u106 106),Z3983,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1277,(R u57 Z2072 57),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z673 70),Z4065,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1480 u89 89) u125 125),Z2365,Z3445⟩,⟨⟨Z884,Z4167,Z884,Z884⟩,(R (R u32 Z1613 32) u64 64),Z2610,Z3690⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3920,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1095 70),(R u6 Z1912 6),(R Z2800 u120 120)⟩,⟨⟨Z524,Z4004,Z524,Z524⟩,(R Z1345 u59 59),(R u44 Z2175 44),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4085,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1500,(R u112 Z2411 112),Z3501⟩,⟨Z916,Z1704,(R u56 Z2652 56),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3835,(R u65 Z27 65),(R u65 Z27 65)⟩,Z986,Z1763,Z2693⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3947,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1146 71),(R u7 Z1962 7),Z2846⟩,⟨⟨Z596,Z4030,Z596,Z596⟩,Z1391,Z2280,Z3321⟩,⟨⟨(R u1 Z802 1),(R Z4122 u106 106),(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1541 32),(R u57 Z2497 57),Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1027 u5 5),Z1837,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3968,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1220 57),(R u71 Z2002 71),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u6 Z642 6),Z4049,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1430,Z2334,Z3378⟩,⟨⟨Z860,Z4150,Z860,Z860⟩,(R Z1581 u96 96),Z2580,Z3642⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3906,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1065 6),Z1879,(R u56 Z2766 56)⟩,⟨⟨Z480,Z3987,Z480,Z480⟩,(R Z1294 u58 58),(R u57 Z2080 57),(R u128 Z3096 128)⟩,⟨⟨Z682,Z4070,Z682,Z682⟩,(R u32 Z1484 32),Z2382,Z3469⟩,⟨Z894,(R u1 Z1649 1),(R Z2619 u59 59),Z3708⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3926,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1103 70),(R u6 Z1920 6),(R Z2805 u120 120)⟩,⟨⟨(R u44 Z531 44),Z4010,(R u44 Z531 44),(R u44 Z531 44)⟩,(R u123 Z1355 123),(R Z2196 u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z726 71),(R Z4102 u106 106),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1514,(R u112 Z2415 112),Z3510⟩,⟨Z928,Z1715,(R u56 Z2658 56),Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3854,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z995,Z1774,(R Z2698 u120 120)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3951,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1153 71),(R u7 Z1971 7),(R Z2857 u120 120)⟩,⟨⟨Z609,Z4034,Z609,Z609⟩,Z1403,(R Z2301 u61 61),Z3331⟩,⟨⟨(R u1 Z809 1),Z4127,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1549,(R u57 Z2505 57),Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3881,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1037,Z1848,Z2753⟩,⟨⟨Z437,Z3974,Z437,Z437⟩,(R u57 Z1229 57),Z2011,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u6 Z651 6),Z4054,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1453 u61 61),Z2339,Z3385⟩,⟨⟨Z870,Z4155,Z870,Z870⟩,(R Z1585 u96 96),(R (R Z2589 u113 113) u122 122),Z3651⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3910,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1073 6),Z1886,Z2778⟩,⟨⟨Z493,(R Z3994 u106 106),Z493,Z493⟩,(R (R Z1318 u89 89) u122 122),Z2124,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4075,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1488,Z2396,Z3473⟩,⟨Z898,Z1661,(R u123 Z2629 123),Z3733⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3930,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1116 7),(R u6 Z1925 6),(R u56 Z2811 56)⟩,⟨⟨Z565,Z4014,Z565,Z565⟩,Z1377,(R u44 Z2225 44),(R u128 (R u123 Z3244 123) 128)⟩,⟨⟨(R u71 Z732 71),Z4107,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1526,Z2434,Z3521⟩,⟨Z935,Z1725,(R u56 Z2664 56),Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R u1 Z17 1),(R u1 Z17 1)⟩,Z950,(R Z1744 u106 106),Z2677⟩,⟨⟨(R u71 Z312 71),Z3937,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1126 7),(R u70 Z1944 70),Z2817⟩,⟨⟨(R Z578 u108 108),Z4020,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u32 Z1382 32),(R u44 Z2233 44),(R u128 (R u112 Z3296 112) 128)⟩,⟨⟨(R u32 Z751 32),(R Z4113 u106 106),(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1533 u96 96),(R u112 Z2476 112),Z3566⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3862,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1002,Z1798,(R Z2721 u61 61)⟩,⟨⟨(R u1 Z379 1),Z3959,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u56 (R u32 Z1172 32) 56),(R u71 Z1988 71),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z619,Z4041,Z619,Z619⟩,Z1415,Z2317,Z3351⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4134,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1571,Z2551,Z3615⟩⟩,⟨⟨⟨Z187,Z3896,Z187,Z187⟩,Z1048,Z1854,Z2758⟩,⟨⟨Z453,Z3980,Z453,Z453⟩,Z1269,(R Z2060 u120 120),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u70 Z667 70),Z4061,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1476 u89 89) u125 125),(R u112 Z2358 112),Z3425⟩,⟨⟨Z878,Z4161,Z878,Z878⟩,(R (R u32 Z1610 32) u64 64),Z2595,Z3670⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3917 u106 106),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1089 70),(R Z1901 u69 69),Z2788⟩,⟨⟨Z510,Z4001,Z510,Z510⟩,Z1336,Z2170,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z703 7),Z4081,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1496 32),(R Z2407 u48 48),Z3496⟩,⟨Z907,Z1693,(R u56 Z2648 56),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,Z976,Z1752,Z2687⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3944,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1139 71),(R u70 Z1951 70),Z2824⟩,⟨⟨Z584,Z4026,Z584,Z584⟩,(R u32 Z1387 32),(R u44 Z2243 44),Z3318⟩,⟨⟨(R u1 Z795 1),(R Z4118 u106 106),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1538 32),(R u57 Z2490 57),Z3574⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3873,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1019,Z1828,(R Z2726 u61 61)⟩,⟨⟨(R u65 Z396 65),Z3965,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1213 u96 96) u120 120),(R u71 Z1997 71),(R u57 Z2927 57)⟩,⟨⟨(R Z628 u69 69),Z4046,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1423 u96 96),(R (R Z2327 u105 105) u125 125),Z3373⟩,⟨⟨Z854,Z4139,Z854,Z854⟩,Z1576,(R Z2566 u58 58),Z3623⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3903,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1057,(R Z1874 u5 5),Z2762⟩,⟨⟨(R Z473 u106 106),Z3984,(R Z473 u106 106),(R Z473 u106 106)⟩,(R Z1291 u58 58),(R u57 Z2074 57),(R u128 (R u123 Z3083 123) 128)⟩,⟨⟨(R u70 Z676 70),(R Z4066 u106 106),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1481,(R u112 Z2369 112),Z3446⟩,⟨Z886,Z1640,(R Z2615 u59 59),Z3691⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3921,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1097 70),(R u6 Z1914 6),(R Z2801 u120 120)⟩,⟨⟨Z525,Z4005,Z525,Z525⟩,(R Z1346 u59 59),(R u44 Z2177 44),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4087,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1506,(R u112 Z2412 112),Z3505⟩,⟨Z919,Z1705,(R u56 Z2653 56),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,Z990,Z1768,(R Z2694 u120 120)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3948,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1148 71),(R u7 Z1965 7),Z2847⟩,⟨⟨Z599,Z4031,Z599,Z599⟩,(R u32 Z1392 32),Z2294,Z3325⟩,⟨⟨(R u1 Z804 1),Z4123,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1543 32),(R u57 Z2499 57),Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1032,Z1841,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z421,Z3969,Z421,Z421⟩,(R u57 Z1223 57),(R u71 Z2003 71),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u6 Z647 6),Z4051,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1439,Z2335,Z3380⟩,⟨⟨Z863,Z4151,Z863,Z863⟩,(R Z1582 u96 96),Z2583,Z3644⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3907,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1067 6),Z1880,(R u56 Z2767 56)⟩,⟨⟨Z484,Z3988,Z484,Z484⟩,(R Z1295 u58 58),(R u57 Z2081 57),Z3158⟩,⟨⟨Z686,Z4071,Z686,Z686⟩,(R u32 Z1485 32),Z2393,Z3470⟩,⟨Z895,(R u1 Z1653 1),(R Z2620 u59 59),Z3710⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3927,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1105,(R u6 Z1921 6),Z2806⟩,⟨⟨(R u44 Z534 44),Z4011,(R u44 Z534 44),(R u44 Z534 44)⟩,(R Z1369 u89 89),Z2214,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 Z727 71),Z4103,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1516,Z2420,Z3512⟩,⟨Z929,Z1716,(R u56 Z2659 56),Z3787⟩⟩⟩,⟨⟨⟨⟨Z35,Z3858,Z35,Z35⟩,Z996,Z1775,(R Z2699 u120 120)⟩,⟨⟨Z368,Z3952,Z368,Z368⟩,(R u71 Z1155 71),(R u7 Z1973 7),(R u56 Z2863 56)⟩,⟨⟨Z610,Z4036,Z610,Z610⟩,Z1404,(R Z2302 u61 61),Z3333⟩,⟨⟨(R u1 Z811 1),Z4129,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1550,(R u57 Z2506 57),Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3882,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1039,(R Z1849 u108 108),(R u56 Z2754 56)⟩,⟨⟨Z440,Z3975,Z440,Z440⟩,(R u57 Z1231 57),(R u56 Z2023 56),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u6 Z653 6),Z4056,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1454 u61 61),Z2346,Z3386⟩,⟨⟨Z872,Z4156,Z872,Z872⟩,Z1586,(R Z2590 u113 113),Z3661⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3911,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1074 6),Z1889,Z2784⟩,⟨⟨Z496,Z3995,Z496,Z496⟩,(R (R Z1319 u89 89) u122 122),Z2126,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z695 7),Z4076,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1490,Z2398,Z3488⟩,⟨Z900,(R u65 Z1670 65),Z2630,Z3735⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3933,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1118 7),Z1926,(R u56 Z2812 56)⟩,⟨⟨Z574,Z4015,Z574,Z574⟩,Z1378,(R u44 Z2226 44),(R u128 Z3247 128)⟩,⟨⟨Z735,Z4108,Z735,Z735⟩,(R Z1528 u96 96),(R u128 (R u112 Z2464 112) 128),Z3522⟩,⟨Z937,Z1731,(R u56 Z2665 56),Z3805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469668 ok2469668)
