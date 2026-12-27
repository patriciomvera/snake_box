import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8255266907) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 2064391) (lf 1368103) (lf 1368103)) (lf 14161600707) (lf 69825364418591)) (node (node (lf 1695903) (lf 3490079) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 125356540198966) (lf 3020251173) (lf 3020251173)) (lf 120410282221763) (lf 107598678058756990325784612)) (node (node (lf 7896026205551422750854) (lf 3375445) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550824083) (lf 16644915306) (lf 12550824083) (lf 12550824083)) (lf 6107619411) (lf 109412288176133265261609034)) (node (node (lf 2214846487) (lf 57349) (lf 2214846487) (lf 2214846487)) (lf 846779546229620890) (lf 136903762043033) (lf 140203907735783))) (node (node (node (lf 172037) (lf 140203773386943) (lf 172037) (lf 172037)) (node (lf 100617059360931) (lf 14630920282) (lf 100617059360931) (lf 100617059360931)) (lf 15369609413) (lf 140202699612319)) (node (node (lf 82814444134824463330082835) (lf 3457321) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288719403) (lf 16912957498) (lf 3288719403) (lf 3288719403)) (lf 7315497029) (lf 13208337187768711561254)) (node (node (lf 101715631349909) (lf 3539291) (lf 101715631349909) (lf 101715631349909)) (lf 11437260579666835849238) (lf 46734814781461) (lf 62129722712165)) (node (node (lf 14966579351) (lf 14227767301) (lf 14966579351) (lf 14966579351)) (lf 1564735) (lf 104576584825608357357961242) (lf 9372026984762097385646))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 92369177608216) (lf 92919941079177) (lf 92919941079177)) (lf 127007486173379) (lf 8302034753247350751392)) (node (node (lf 46731190542357) (lf 3359031) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452267) (lf 128657222615126) (lf 16040452267) (lf 16040452267)) (lf 6376005711) (lf 62129454243881)) (node (node (lf 102815008792731) (lf 3539303) (lf 102815008792731) (lf 102815008792731)) (lf 3825655849) (lf 972894631594852500) (lf 139104127639757)) (node (node (lf 2885984291) (lf 2031621) (lf 2885984291) (lf 2885984291)) (lf 105015911309471) (lf 990912328639266970) (lf 1085498367919587536))) (node (node (node (lf 1679493) (lf 3260687) (lf 1679493) (lf 1679493)) (node (lf 10994520702001000833058) (lf 116559507521576) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14564335753) (lf 15772459235)) (node (node (lf 47832446984211) (lf 3547567) (lf 47832446984211) (lf 47832446984211)) (node (lf 1080961229026295952) (lf 16107962480) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 16040845519) (lf 136904835899561)) (node (node (lf 6241394717) (lf 3424627) (lf 6241394717) (lf 6241394717)) (lf 94905178124558541550665754) (lf 999917878962176150) (lf 62129856929895)) (node (node (lf 1351717) (lf 14362001415) (lf 1351717) (lf 1351717)) (lf 11806195463340117327904) (lf 139103322218709) (lf 1859795)))) (node (node (node (node (lf 1204357) (lf 16980476124) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 10200743953) (lf 56628003282983) (lf 56628003282983)) (lf 8338874188302428700867) (lf 123710025195727)) (node (node (lf 270353) (lf 3244321) (lf 270353) (lf 270353)) (node (lf 11879686315) (lf 16644489270) (lf 11879686315) (lf 11879686315)) (lf 129206509461699) (lf 130307766132933)) (node (node (lf 48932092846103) (lf 3490133) (lf 48932092846103) (lf 48932092846103)) (node (lf 3422855189) (lf 16913399920) (lf 3422855189) (lf 3422855189)) (lf 6107586579) (lf 131407546245291)) (node (node (lf 6375596059) (lf 139269) (lf 6375596059) (lf 6375596059)) (lf 4094124077) (lf 16711885013) (lf 140203907735727))) (node (node (node (lf 1220741) (lf 140203706269886) (lf 1220741) (lf 1220741)) (node (lf 6715398561535624495238) (lf 15302008932) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1630279) (lf 8265145767599913156766)) (node (node (lf 14161191059) (lf 3195179) (lf 14161191059) (lf 14161191059)) (node (lf 3154468903) (lf 15034122324) (lf 3154468903) (lf 3154468903)) (lf 14832738507) (lf 131407277777095)) (node (node (lf 7969822186296669536392) (lf 3342687) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015777091751) (lf 51132995510293) (lf 59930565189677)) (node (node (lf 2214846489) (lf 14630469637) (lf 2214846489) (lf 2214846489)) (lf 8523341883) (lf 122610379350219) (lf 62129722695729))) (node (node (node (lf 6198790635083801870468) (lf 3383707) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160357) (lf 117657945423896) (lf 128105521160357) (lf 128105521160357)) (lf 14027382981) (lf 1013430876934635680)) (node (node (lf 117108257235091) (lf 3506487) (lf 117108257235091) (lf 117108257235091)) (node (lf 8781505959783715651750) (lf 139652339056726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6375989319) (lf 15638257893)) (node (node (lf 102815008776339) (lf 3457387) (lf 102815008776339) (lf 102815008776339)) (lf 466985) (lf 52232775721031) (lf 132507057823917)) (node (node (lf 6644097059) (lf 17046683653) (lf 6644097059) (lf 6644097059)) (lf 140200551833775) (lf 51133398294557) (lf 1085498367650955440))) (node (node (node (lf 918828892453732484) (lf 3162391) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102815948431523) (lf 125355600674856) (lf 102815948431523) (lf 102815948431523)) (lf 1044949476048404616) (lf 15504007363)) (node (node (lf 84023517546408279781031942) (lf 3211591) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 483379) (lf 126459138850916) (lf 483379) (lf 483379)) (lf 14027448525) (lf 16175145129)) (node (node (lf 10537361557) (lf 3252619) (lf 10537361557) (lf 10537361557)) (lf 105016045559979) (lf 1777753) (lf 62129856897071)) (node (node (lf 55528357437477) (lf 1835015) (lf 55528357437477) (lf 55528357437477)) (lf 11806492700915523780640) (lf 139103053717709) (lf 7852564565)))) (node (node (node (node (lf 1335431) (lf 139104060407996) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 12215001142) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 55531042086981) (lf 140202833862871)) (node (node (lf 1319057) (lf 3227941) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 117660227125306) (lf 11879686309) (lf 11879686309)) (lf 1053955576194228418) (lf 1062977070778040484)) (node (node (lf 84628054252196339615170568) (lf 3424599) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11363716797751540088852) (lf 17047715966) (lf 11363716797751540088852) (lf 11363716797751540088852)) (lf 14295916691) (lf 131407411765419)) (node (node (lf 10805829787) (lf 10200743941) (lf 10805829787) (lf 10805829787)) (lf 499757) (lf 15101272217) (lf 140203773485263))) (node (node (node (lf 73735) (lf 3195139) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 16107044881) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12027664488512300269574) (lf 9371950412022486253726)) (node (node (lf 12013756563) (lf 3457327) (lf 12013756563) (lf 12013756563)) (node (lf 7449600047) (lf 131955623329876) (lf 7449600047) (lf 7449600047)) (lf 15906513101) (lf 1071984270166999238)) (node (node (lf 50029859676187) (lf 3424613) (lf 50029859676187) (lf 50029859676187)) (lf 105015642742935) (lf 102762974726246480931749908) (lf 13429734148748914294828)) (node (node (lf 123705863954585) (lf 15301640197) (lf 123705863954585) (lf 123705863954585)) (lf 8523341871) (lf 121510733373595) (lf 111225898279995991998988336))) (node (node (node (lf 630813) (lf 3178765) (lf 630813) (lf 630813)) (node (lf 8560081976655523119240) (lf 126454038577176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14564335815) (lf 6778806339)) (node (node (lf 954846693886673028) (lf 3440955) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3288703017) (lf 128657491050586) (lf 3288703017) (lf 3288703017)) (lf 14027448519) (lf 132506789404841)) (node (node (lf 837756402579759250) (lf 3285391) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107875993) (lf 52232641372183) (lf 139104127590573)) (node (node (lf 11476967587) (lf 10201653272) (lf 11476967587) (lf 11476967587)) (lf 1144019321196298398) (lf 139103322218715) (lf 958515))) (node (node (node (lf 9961593105864873607174) (lf 3375385) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361715875) (lf 16644374568) (lf 129204361715875) (lf 129204361715875)) (lf 1663051) (lf 8634112179769926238370)) (node (node (lf 118208171548823) (lf 3244363) (lf 118208171548823) (lf 118208171548823)) (node (lf 3691405347) (lf 16913301604) (lf 3691405347) (lf 3691405347)) (lf 15101206733) (lf 61030211084363)) (node (node (lf 12684894365) (lf 3416479) (lf 12684894365) (lf 12684894365)) (lf 103916399583387) (lf 14564384981) (lf 61030076833871)) (node (node (lf 95119098552483) (lf 15435874311) (lf 95119098552483) (lf 95119098552483)) (lf 5033746499) (lf 9298167940976408625308) (lf 16712007896)))) (node (node (node (node (lf 1597603) (lf 14093889002893577273406) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 14228267092) (lf 127004935774371) (lf 127004935774371)) (lf 14295802051) (lf 122610245099727)) (node (node (lf 1812111379) (lf 3309863) (lf 1812111379) (lf 1812111379)) (node (lf 15906218149) (lf 126456320278586) (lf 15906218149) (lf 15906218149)) (lf 5167996997) (lf 1892455)) (node (node (lf 101715094462613) (lf 3359067) (lf 101715094462613) (lf 101715094462613)) (lf 30239992635415) (lf 14698569923) (lf 1071986469458493610)) (node (node (lf 10671579287) (lf 12214255621) (lf 10671579287) (lf 10671579287)) (lf 103916332482716) (lf 52232909905995) (lf 9372026984762366017742))) (node (node (node (lf 1122439) (lf 3293443) (lf 1122439) (lf 1122439)) (node (lf 89462576903014139050622984) (lf 2064401) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15503777987) (lf 123710025179345)) (node (node (lf 1677893651) (lf 3424565) (lf 1677893651) (lf 1677893651)) (node (lf 12819243183) (lf 119861129461846) (lf 12819243183) (lf 12819243183)) (lf 8707854109071898132676) (lf 1071983720075411622)) (node (node (lf 50031738740763) (lf 3359079) (lf 50031738740763) (lf 50031738740763)) (lf 855785096552431766) (lf 121510599237829) (lf 132507057873069)) (node (node (lf 1008894837821472912) (lf 15704342533) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 69823216705591) (lf 120410684874907) (lf 132507192107217))) (node (node (node (lf 1417361) (lf 3326221) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 16912678936) (lf 1400875) (lf 1400875)) (lf 15638077637) (lf 6913024035)) (node (node (lf 47830433718291) (lf 3375425) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030849705) (lf 139652607492186) (lf 132503030849705) (lf 132503030849705)) (lf 14966972619) (lf 136905372803301)) (node (node (lf 2214830107) (lf 3457393) (lf 2214830107) (lf 2214830107)) (lf 101717040758936) (lf 12617996332616565440534) (lf 9298240007368015970476)) (node (node (lf 12013854883) (lf 12214919222) (lf 12013854883) (lf 12013854883)) (lf 4228358177) (lf 121510733455517) (lf 811091))) (node (node (node (lf 1302663) (lf 3522841) (lf 1302663) (lf 1302663)) (node (lf 1053937981860438178) (lf 116560447045686) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12175256455500821782594) (lf 57731139018789)) (node (node (lf 118209782210711) (lf 3211601) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550856883) (lf 16644882534) (lf 12550856883) (lf 12550856883)) (lf 5839167571) (lf 59930564976683)) (node (node (lf 14832607389) (lf 3441023) (lf 14832607389) (lf 14832607389)) (lf 102816351084699) (lf 136904298930391) (lf 69826438291503)) (node (node (lf 774711505958748292) (lf 16107044871) (lf 774711505958748292) (lf 774711505958748292)) (lf 13624713411) (lf 52232909938719) (lf 136904768684216))))) (node (node (node (node (node (lf 548883) (lf 8255266875) (lf 548883) (lf 548883)) (node (lf 30239321546787) (lf 2064519) (lf 30239321546787) (lf 30239321546787)) (lf 15235342531) (lf 12913148743045081579550)) (node (node (lf 1695919) (lf 3522847) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 126456051843126) (lf 3288703013) (lf 3288703013)) (lf 129206375243971) (lf 107598678076771388835266596)) (node (node (lf 1253401) (lf 3391829) (lf 1253401) (lf 1253401)) (node (lf 837769598262853778) (lf 16913350762) (lf 837769598262853778) (lf 837769598262853778)) (lf 5839151171) (lf 109412288176133265261609002)) (node (node (lf 6375612447) (lf 1105925) (lf 6375612447) (lf 6375612447)) (lf 855786745484361882) (lf 15101272277) (lf 132507192058063))) (node (node (node (lf 303109) (lf 17114710238) (lf 303109) (lf 303109)) (node (lf 127005338427555) (lf 1835025) (lf 127005338427555) (lf 127005338427555)) (lf 15369674949) (lf 140202699579599)) (node (node (lf 10134659219) (lf 3506473) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 139650460008506) (lf 3288719399) (lf 3288719399)) (lf 7315628109) (lf 13208364209916567142438)) (node (node (lf 101715094446217) (lf 3342685) (lf 101715094446217) (lf 101715094446217)) (lf 11437260579116744491030) (lf 51133264076869) (lf 62129722712141)) (node (node (lf 14966841503) (lf 14228168788) (lf 14966841503) (lf 14966841503)) (lf 4228341815) (lf 104576584816600607743361050) (lf 9372022478413690945710))) (node (node (node (lf 9739988966106397196292) (lf 3482023) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101716168335497) (lf 100065759117336) (lf 101716168335497) (lf 101716168335497)) (lf 127008023044291) (lf 1013431976714764448)) (node (node (lf 5704458261) (lf 3408183) (lf 5704458261) (lf 5704458261)) (node (lf 12819226791) (lf 131955757547606) (lf 12819226791) (lf 12819226791)) (lf 5302214727) (lf 62129454227497)) (node (node (lf 120407194837147) (lf 3359083) (lf 120407194837147) (lf 120407194837147)) (lf 3825655833) (lf 990909030104334484) (lf 139104127639725)) (node (node (lf 3422855203) (lf 2031749) (lf 3422855203) (lf 3422855203)) (lf 140200551866551) (lf 999919527894007962) (lf 1085498367919587504))) (node (node (node (lf 1417373) (lf 3293455) (lf 1417373) (lf 1417373)) (node (lf 10994736874783114616866) (lf 117659019165736) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15638077577) (lf 15369789635)) (node (node (lf 47832447049751) (lf 3178821) (lf 47832447049751) (lf 47832447049751)) (node (lf 1080961228892078224) (lf 2031840) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 8781650092566125297862) (lf 15638241449)) (node (node (lf 4093878293) (lf 3473779) (lf 4093878293) (lf 4093878293)) (lf 94905178115550791936065562) (lf 972895731106496662) (lf 69826572574827)) (node (node (lf 2751766563) (lf 14362402902) (lf 2751766563) (lf 2751766563)) (lf 11806492702015303909424) (lf 123709890928797) (lf 1859763)))) (node (node (node (node (lf 1335429) (lf 16980476092) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 10201735192) (lf 56628540153895) (lf 56628540153895)) (lf 1613893) (lf 140202833862875)) (node (node (lf 401425) (lf 3277089) (lf 401425) (lf 401425)) (node (lf 11611234469) (lf 16912924726) (lf 11611234469) (lf 11611234469)) (lf 129207314800843) (lf 128108474179749)) (node (node (lf 48930482233353) (lf 3539285) (lf 48930482233353) (lf 48930482233353)) (node (lf 11363464596172407341076) (lf 139654083887216) (lf 11363464596172407341076) (lf 11363464596172407341076)) (lf 14430150867) (lf 130307900334251)) (node (node (lf 4228112407) (lf 1187845) (lf 4228112407) (lf 4228112407)) (lf 4094124061) (lf 14564368537) (lf 140203773485287))) (node (node (node (lf 1351813) (lf 8658083953) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 15435874321) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 56630151012419) (lf 9371954918371161194654)) (node (node (lf 10403111059) (lf 3244331) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 125358553464916) (lf 7449468971) (lf 7449468971)) (lf 15906480331) (lf 128108608413863)) (node (node (lf 7969822190145161576584) (lf 3514795) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091735) (lf 102762974726248130400632900) (lf 62129722662989)) (node (node (lf 2214830105) (lf 14630821978) (lf 2214830105) (lf 2214830105)) (lf 4228309039) (lf 122610379350171) (lf 111225898279995991999184976))) (node (node (node (lf 237585) (lf 3178761) (lf 237585) (lf 237585)) (node (lf 101716705222793) (lf 119856968712216) (lf 101716705222793) (lf 101716705222793)) (lf 14564253893) (lf 1859683)) (node (node (lf 117108525670547) (lf 3522871) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450033) (lf 15034171482) (lf 1450033) (lf 1450033)) (lf 7449731143) (lf 128108608659625)) (node (node (lf 120407194820755) (lf 3506539) (lf 120407194820755) (lf 120407194820755)) (lf 466969) (lf 52232775720983) (lf 139104396091597)) (node (node (lf 3422904355) (lf 17046741118) (lf 3422904355) (lf 3422904355)) (lf 140200551833759) (lf 1567303803656044572) (lf 1085497268139327664))) (node (node (node (lf 253969) (lf 3211543) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 126455112319016) (lf 129204227498147) (lf 129204227498147)) (lf 1044953874094915720) (lf 15504007331)) (node (node (lf 100615582834835) (lf 3227975) (lf 100615582834835) (lf 100615582834835)) (node (lf 417827) (lf 128658162139236) (lf 417827) (lf 417827)) (lf 15101206735) (lf 16712016041)) (node (node (lf 12684861595) (lf 3449251) (lf 12684861595) (lf 12684861595)) (lf 105016045559963) (lf 48934106603545) (lf 69826572574799)) (node (node (lf 6778331173) (lf 1835143) (lf 6778331173) (lf 6778331173)) (lf 1597507) (lf 139103053717661) (lf 958565)))) (node (node (node (node (lf 1597575) (lf 2089087) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 12482723857) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 11953868503918561476612) (lf 123710025162911)) (node (node (lf 1450129) (lf 3162407) (lf 1450129) (lf 1450129)) (node (lf 12685025453) (lf 119859250413626) (lf 12685025453) (lf 12685025453)) (lf 1053962173398212802) (lf 1044961022799544484)) (node (node (lf 84628054252200188107210760) (lf 3473751) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 11363716799950563344404) (lf 14698602707) (lf 129207851638955)) (node (node (lf 10805829783) (lf 10201636888) (lf 10805829783) (lf 10805829783)) (lf 499741) (lf 136904298930329) (lf 140203773485231))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 16107315312) (lf 1384489) (lf 1384489)) (lf 12027736546106338197510) (lf 123710025212121)) (node (node (lf 14161240211) (lf 3522863) (lf 14161240211) (lf 14161240211)) (node (lf 91277957943850287122169894) (lf 16644735060) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14832738501) (lf 1071984270166999206)) (node (node (lf 32437539397651) (lf 3457381) (lf 32437539397651) (lf 32437539397651)) (lf 855785096552530086) (lf 119311307530389) (lf 132507057873125)) (node (node (lf 123705863938201) (lf 15301910628) (lf 123705863938201) (lf 123705863938201)) (lf 8523341855) (lf 122610245066955) (lf 111225898279995991730552880))) (node (node (node (lf 630829) (lf 3195149) (lf 630829) (lf 630829)) (node (lf 8560118005452542083208) (lf 128653061865496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15638077639) (lf 6778806307)) (node (node (lf 954848892909928580) (lf 3506491) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7583703085) (lf 131956025983066) (lf 7583703085) (lf 7583703085)) (lf 14966989007) (lf 16712016103)) (node (node (lf 981871590655615122) (lf 3375473) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297257) (lf 12617996333166656897094) (lf 9298240007368016167116)) (node (node (lf 12013838499) (lf 11274616839) (lf 12013838499) (lf 12013838499)) (lf 1144019321196232862) (lf 123709890977949) (lf 1007715))) (node (node (node (lf 1302673) (lf 3408153) (lf 1302673) (lf 1302673)) (node (lf 129205167055019) (lf 16912810024) (lf 129205167055019) (lf 129205167055019)) (lf 58829979623499) (lf 1876069)) (node (node (lf 118209782161559) (lf 3293515) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691405331) (lf 139653278580836) (lf 3691405331) (lf 3691405331)) (lf 16175079633) (lf 61030211084331)) (node (node (lf 14832378013) (lf 3359103) (lf 14832378013) (lf 14832378013)) (lf 105015911276715) (lf 136903762043093) (lf 69826438324303)) (node (node (lf 125905424130211) (lf 15436144742) (lf 125905424130211) (lf 125905424130211)) (lf 5570617411) (lf 1826911) (lf 16712007864)))) (node (node (node (node (lf 873787397950718084) (lf 115457138711704186097745982) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059377319) (lf 14362001425) (lf 100617059377319) (lf 100617059377319)) (lf 15369543875) (lf 140202699612375)) (node (node (lf 1812127763) (lf 3375401) (lf 1812127763) (lf 1812127763)) (node (lf 15906349229) (lf 128655343566906) (lf 15906349229) (lf 15906349229)) (lf 7315497035) (lf 61029808136231)) (node (node (lf 101715631349911) (lf 3391835) (lf 101715631349911) (lf 101715631349911)) (lf 11437260579666835947558) (lf 14698569875) (lf 1062978719843958954)) (node (node (lf 12819095707) (lf 12214902838) (lf 12819095707) (lf 12819095707)) (lf 138551150198956) (lf 52232909905947) (lf 9372026984762366017710))) (node (node (node (lf 1237127) (lf 3326211) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582308) (lf 2064529) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14430101703) (lf 123710025113761)) (node (node (lf 46730922074131) (lf 3473717) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040468655) (lf 15034138710) (lf 16040468655) (lf 16040468655)) (lf 1695823) (lf 1908841)) (node (node (lf 50031738707987) (lf 3408231) (lf 50031738707987) (lf 50031738707987)) (lf 855784546461073558) (lf 121510330671253) (lf 139104127639781)) (node (node (lf 1008894837687255184) (lf 15704563818) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 69823216705583) (lf 999920078253867210) (lf 132507192107185))) (node (node (node (lf 1679505) (lf 3162383) (lf 1679505) (lf 1679505)) (node (lf 58827831877675) (lf 139648178307096) (lf 58827831877675) (lf 58827831877675)) (lf 15638143173) (lf 7181459523)) (node (node (lf 47830836387863) (lf 3408193) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030833321) (lf 15302656100) (lf 132503030833321) (lf 132503030833321)) (lf 16040714443) (lf 16175145189)) (node (node (lf 1946378261) (lf 3482023) (lf 1946378261) (lf 1946378261)) (lf 136351858360472) (lf 122609976631447) (lf 9298226494919463764140)) (node (node (lf 15235080355) (lf 12482723847) (lf 15235080355) (lf 15235080355)) (lf 8657559613) (lf 139103053766861) (lf 811059))) (node (node (node (lf 1433735) (lf 3195163) (lf 1433735) (lf 1433735)) (node (lf 1053944579064430763) (lf 117659958689846) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12175328513094859710530) (lf 107598678076773038304280644)) (node (node (lf 6715326495144419672198) (lf 3244369) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388643) (lf 16913317990) (lf 12282388643) (lf 12282388643)) (lf 6107603027) (lf 61030076801067)) (node (node (lf 8117414157133615939732) (lf 3473791) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844221098) (lf 123709622509721) (lf 132507192090855)) (node (node (lf 1026913085091496068) (lf 16107233392) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 14161584323) (lf 69825364451407) (lf 8523833451))))) (node (node (node (node (node (lf 548899) (lf 8255135803) (lf 548899) (lf 548899)) (node (lf 56627600613411) (lf 17046683655) (lf 56627600613411) (lf 56627600613411)) (lf 14161633475) (lf 12913288357382577569822)) (node (node (lf 927837191354318982) (lf 3178785) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234853) (lf 128655075131446) (lf 7315234853) (lf 7315234853)) (lf 129207314784459) (lf 107598678076773038304034852)) (node (node (lf 18143619768341) (lf 3424597) (lf 18143619768341) (lf 18143619768341)) (node (lf 3825623077) (lf 139653681234026) (lf 3825623077) (lf 3825623077)) (lf 5839151123) (lf 109412288176132714901618730)) (node (node (lf 2080595991) (lf 1089543) (lf 2080595991) (lf 2080595991)) (lf 1548349) (lf 136904298930389) (lf 132507192058031))) (node (node (node (lf 565253) (lf 17114710206) (lf 565253) (lf 565253)) (node (lf 127005875298467) (lf 1835153) (lf 127005875298467) (lf 127005875298467)) (lf 125908377247941) (lf 140202699579551)) (node (node (lf 10403094675) (lf 3522857) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 117661971955796) (lf 4228259887) (lf 4228259887)) (lf 14027432139) (lf 13208364209366475784230)) (node (node (lf 101715631349897) (lf 3162463) (lf 101715631349897) (lf 101715631349897)) (lf 105015777091763) (lf 51133264076821) (lf 62129722712109)) (node (node (lf 8191210140627843104918) (lf 14362001413) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228341807) (lf 104576584825607806998102042) (lf 1974385))) (node (node (node (lf 9740061023700435124228) (lf 3514795) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128105521160359) (lf 102264782405656) (lf 128105521160359) (lf 128105521160359)) (lf 127008023109831) (lf 1013431976714698912)) (node (node (lf 5704491029) (lf 3424567) (lf 5704491029) (lf 5704491029)) (node (lf 16040452263) (lf 16644751446) (lf 16040452263) (lf 16040452263)) (lf 6375989323) (lf 132506789404901)) (node (node (lf 102814874558611) (lf 3391851) (lf 102814874558611) (lf 102814874558611)) (lf 3825655849) (lf 990910679573102740) (lf 139104396091621)) (node (node (lf 2886000675) (lf 2064389) (lf 2886000675) (lf 2886000675)) (lf 140200551866543) (lf 1810525) (lf 8892402629997261095088))) (node (node (node (lf 1679517) (lf 3326223) (lf 1679517) (lf 1679517)) (node (lf 102816082665643) (lf 119858042454056) (lf 102816082665643) (lf 102816082665643)) (lf 1044953874766020804) (lf 15369789603)) (node (node (lf 84022336846697872777953286) (lf 3342661) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 2064608) (lf 1466419) (lf 1466419)) (lf 1712209) (lf 16712081641)) (node (node (lf 6241624093) (lf 3506547) (lf 6241624093) (lf 6241624093)) (lf 94905178124557991190806554) (lf 999917878962077846) (lf 62129856929839)) (node (node (lf 6778298403) (lf 14630469639) (lf 6778298403) (lf 6778298403)) (lf 11806492702015303909408) (lf 139103322218701) (lf 1728691)))) (node (node (node (node (lf 1597573) (lf 16980345020) (lf 1597573) (lf 1597573)) (node (lf 56628540137507) (lf 11274616849) (lf 56628540137507) (lf 56628540137507)) (lf 46734412128323) (lf 123710025195679)) (node (node (lf 663569) (lf 3178789) (lf 663569) (lf 663569)) (node (lf 12684992683) (lf 139650191573046) (lf 12684992683) (lf 12684992683)) (lf 129207314768067) (lf 130307497435301)) (node (node (lf 84626873552489231146975240) (lf 3359063) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11363716799950966112292) (lf 2064632) (lf 11363716799950966112292) (lf 11363716799950966112292)) (lf 14698586323) (lf 131407411962059)) (node (node (lf 6375596055) (lf 1089553) (lf 6375596055) (lf 6375596055)) (lf 4094124077) (lf 136903762026649) (lf 131407411994831))) (node (node (node (lf 1613957) (lf 3162371) (lf 1613957) (lf 1613957)) (node (lf 8486322021408760414342) (lf 15436226662) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 56630687883331) (lf 9371954918371161129118)) (node (node (lf 12013723795) (lf 3260715) (lf 12013723795) (lf 12013723795)) (node (lf 4228243495) (lf 126458065109076) (lf 4228243495) (lf 4228243495)) (lf 14027432133) (lf 131407143526599)) (node (node (lf 7969822190145161560200) (lf 3375461) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107859607) (lf 102762974726248130400632852) (lf 62129722662957)) (node (node (lf 10625473221738958618640) (lf 1835013) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4228309023) (lf 121510733439179) (lf 111225898279995991999184944))) (node (node (node (lf 368657) (lf 3211529) (lf 368657) (lf 368657)) (node (lf 6789194545579406164104) (lf 15033630744) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15637995717) (lf 6913040483)) (node (node (lf 117108525703317) (lf 3359035) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719401) (lf 125358956118106) (lf 3288719401) (lf 3288719401)) (lf 7449862223) (lf 136905372803303)) (node (node (lf 120409073901723) (lf 3539307) (lf 120409073901723) (lf 120409073901723)) (lf 3825541145) (lf 52232641470487) (lf 139104396091565)) (node (node (lf 6644129827) (lf 1105937) (lf 6644129827) (lf 6644129827)) (lf 860289795624386718) (lf 123709890978005) (lf 1007733))) (node (node (node (lf 385041) (lf 3227927) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 128654135607336) (lf 129205167038635) (lf 129205167038635)) (lf 1044953874766020744) (lf 15772442819)) (node (node (lf 118207768879251) (lf 3342663) (lf 118207768879251) (lf 118207768879251)) (node (lf 417811) (lf 131956697071716) (lf 417811) (lf 417811)) (lf 16174948559) (lf 9150666052579048063144)) (node (node (lf 14832345243) (lf 3187075) (lf 14832345243) (lf 14832345243)) (lf 103916399648939) (lf 189121973354520) (lf 69826572574767)) (node (node (lf 6778363941) (lf 15301640199) (lf 6778363941) (lf 6778363941)) (lf 4765294659) (lf 8265136760400524181660) (lf 958549)))) (node (node (node (node (lf 1335443) (lf 14093889002893577404510) (lf 1335443) (lf 1335443)) (node (lf 96218610196643) (lf 12483436602) (lf 96218610196643) (lf 96218610196643)) (lf 11953940561512599404548) (lf 140202833862863)) (node (node (lf 1712273) (lf 3211559) (lf 1712273) (lf 1712273)) (node (lf 15906250925) (lf 15033909306) (lf 15906250925) (lf 15906250925)) (lf 1679437) (lf 1062975421309026468)) (node (node (lf 84628054252200188107194376) (lf 3490135) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 11363716799950965997588) (lf 14430134467) (lf 1071986469458690250)) (node (node (lf 12819112095) (lf 11274616837) (lf 12819112095) (lf 12819112095)) (lf 139100906021037) (lf 16711884953) (lf 140203773452495))) (node (node (node (lf 319495) (lf 3227907) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 2031633) (lf 26940786663461) (lf 26940786663461)) (lf 13893165251) (lf 123710025212113)) (node (node (lf 7748434236364146507923) (lf 3375413) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702699) (lf 16913170516) (lf 11879702699) (lf 11879702699)) (lf 15906480325) (lf 1044962122311188646)) (node (node (lf 50031738724379) (lf 3506533) (lf 50031738724379) (lf 50031738724379)) (lf 855785096552530070) (lf 121510330785989) (lf 139104396091627)) (node (node (lf 725166411895472272) (lf 15435874309) (lf 725166411895472272) (lf 725166411895472272)) (lf 34638576148527) (lf 122610245066907) (lf 111225898279994892218925104))) (node (node (node (lf 9887797121271134814212) (lf 3244301) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123400) (lf 131951596797976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15638143175) (lf 7181492323)) (node (node (lf 954848893111279748) (lf 3522875) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 7583703081) (lf 16644784218) (lf 7583703081) (lf 7583703081)) (lf 16040730831) (lf 136904835915945)) (node (node (lf 981886983818403986) (lf 3408241) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614297241) (lf 12617996333166656897046) (lf 9298240007368016167084)) (node (node (lf 15235063971) (lf 11275395112) (lf 15235063971) (lf 15235063971)) (lf 1144019320927797406) (lf 121510733455565) (lf 1007699))) (node (node (node (lf 1433745) (lf 3424537) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 139649252048936) (lf 129205167022243) (lf 129205167022243)) (lf 58829979639883) (lf 59930162520101)) (node (node (lf 100615985488019) (lf 3342667) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959840803) (lf 128658296356966) (lf 3959840803) (lf 3959840803)) (lf 8855446076609906966672) (lf 59930565173323)) (node (node (lf 12684861589) (lf 3383707) (lf 12684861589) (lf 12684861589)) (lf 105015911276699) (lf 119311441764505) (lf 69826438324271)) (node (node (lf 125905692565667) (lf 15704342535) (lf 125905692565667) (lf 125905692565667)) (lf 6644392003) (lf 52232909938767) (lf 16711876792)))) (node (node (node (node (lf 1089541) (lf 14093889002892771967038) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 14362484822) (lf 127005338443943) (lf 127005338443943)) (lf 125908377182403) (lf 122610245099679)) (node (node (lf 3422773267) (lf 3408169) (lf 3422773267) (lf 3422773267)) (node (lf 8707709976289488486564) (lf 131953878499386) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315529805) (lf 13208364209916567371846)) (node (node (lf 101715094462601) (lf 3440987) (lf 101715094462601) (lf 101715094462601)) (lf 11437260579666835947542) (lf 8043744303020015894674) (lf 1071985919098699946)) (node (node (lf 14966579355) (lf 12482723845) (lf 14966579355) (lf 14966579355)) (lf 138551150198940) (lf 50033349713947) (lf 8855513644349823500462))) (node (node (node (lf 1368199) (lf 3350935) (lf 1368199) (lf 1368199)) (node (lf 89464347826474012186542088) (lf 17046683665) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 15503843527) (lf 123709890961617)) (node (node (lf 5704425491) (lf 3506485) (lf 5704425491) (lf 5704425491)) (node (lf 11745452199) (lf 125358687682646) (lf 11745452199) (lf 11745452199)) (lf 5436465227) (lf 62129454243941)) (node (node (lf 10404224882845128286226) (lf 3424615) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515577) (lf 990910679573217476) (lf 130307900350669)) (node (node (lf 1335331) (lf 16107044869) (lf 1335331) (lf 1335331)) (lf 69823216705567) (lf 999920078253867162) (lf 132507192074449))) (node (node (node (lf 1286277) (lf 3211535) (lf 1286277) (lf 1286277)) (node (lf 58827831894059) (lf 100066832859176) (lf 58827831894059) (lf 58827831894059)) (lf 15637979273) (lf 7181459491)) (node (node (lf 47832447000599) (lf 3440961) (lf 47832447000599) (lf 47832447000599)) (node (lf 797232803100295312) (lf 15436873830) (lf 797232803100295312) (lf 797232803100295312)) (lf 14966972615) (lf 132506789388457)) (node (node (lf 2214830101) (lf 3359091) (lf 2214830101) (lf 2214830101)) (lf 1531963) (lf 122609976533143) (lf 9298240007367613317292)) (node (node (lf 15235113123) (lf 12483354682) (lf 15235113123) (lf 15235113123)) (lf 4228259873) (lf 139103053766813) (lf 679987))) (node (node (node (lf 1695879) (lf 3244315) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 119858981978166) (lf 1417261) (lf 1417261)) (lf 120410416455883) (lf 107598678076773038304280612)) (node (node (lf 7895918115861830975622) (lf 3293521) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12282388627) (lf 139653412798566) (lf 12282388627) (lf 12282388627)) (lf 5704933443) (lf 61030076604459)) (node (node (lf 1302559) (lf 3506559) (lf 1302559) (lf 1302559)) (lf 855787295844221082) (lf 16711885015) (lf 140203907735787)) (node (node (lf 1026915284114751620) (lf 2031623) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 15235326147) (lf 69825364451359) (lf 8523833435))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139104127525053) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239724216359) (lf 17046757502) (lf 30239724216359) (lf 30239724216359)) (lf 15235375299) (lf 123710025195735)) (node (node (lf 139273) (lf 3211553) (lf 139273) (lf 139273)) (node (lf 7315365933) (lf 131953610063926) (lf 7315365933) (lf 7315365933)) (lf 120410416439491) (lf 128108474425541)) (node (node (lf 31337759301653) (lf 3473749) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094058533) (lf 16644964464) (lf 4094058533) (lf 4094058533)) (lf 6107586627) (lf 131407546245323)) (node (node (lf 4228112411) (lf 1106053) (lf 4228112411) (lf 4228112411)) (lf 499771) (lf 123709622493337) (lf 140203907735759))) (node (node (node (lf 1122437) (lf 17114579134) (lf 1122437) (lf 1122437)) (node (lf 127005875364007) (lf 15301640209) (lf 127005875364007) (lf 127005875364007)) (lf 8412670172895966150788) (lf 9371954918371161194702)) (node (node (lf 12013707411) (lf 3162411) (lf 12013707411) (lf 12013707411)) (node (lf 7449485359) (lf 119860995244116) (lf 7449485359) (lf 7449485359)) (lf 13758980293) (lf 128108608643271)) (node (node (lf 7969714099905612644488) (lf 3318163) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107957927) (lf 48933972254741) (lf 59930565189709)) (node (node (lf 1318945) (lf 14362386518) (lf 1318945) (lf 1318945)) (lf 4228341791) (lf 122610379350227) (lf 62129856913457))) (node (node (node (lf 11342651529) (lf 3547567) (lf 11342651529) (lf 11342651529)) (node (lf 101716705222821) (lf 116558433779736) (lf 101716705222821) (lf 101716705222821)) (lf 8486466157489704943750) (lf 1013431976446263456)) (node (node (lf 86321931657363) (lf 3473719) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040583343) (lf 16913186902) (lf 16040583343) (lf 16040583343)) (lf 7449731147) (lf 136904835916005)) (node (node (lf 120409073885339) (lf 3441003) (lf 120409073885339) (lf 120409073885339)) (lf 3825655833) (lf 1761367) (lf 132507057823949)) (node (node (lf 3422871587) (lf 2064517) (lf 3422871587) (lf 3422871587)) (lf 140200551866527) (lf 51133398294605) (lf 1085498367919390896))) (node (node (node (lf 1679533) (lf 3490067) (lf 1679533) (lf 1679533)) (node (lf 129204361732267) (lf 15033761832) (lf 129204361732267) (lf 129204361732267)) (lf 972891882010476680) (lf 15772475619)) (node (node (lf 84023517438318590189256710) (lf 3162439) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 450611) (lf 17047486590) (lf 450611) (lf 450611)) (lf 1513254010252525584) (lf 136905372803241)) (node (node (lf 10805813403) (lf 3539315) (lf 10805813403) (lf 10805813403)) (lf 105016045559987) (lf 999917328870719638) (lf 69826572574823)) (node (node (lf 3020234789) (lf 14630838362) (lf 3020234789) (lf 3020234789)) (lf 11806492702015035408416) (lf 139103322218653) (lf 15168323762)))) (node (node (node (node (lf 1204359) (lf 139104060407996) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 11275477032) (lf 56628540203047) (lf 56628540203047)) (lf 55531042021443) (lf 123710025162959)) (node (node (lf 1187977) (lf 3195173) (lf 1187977) (lf 1187977)) (node (lf 15906218155) (lf 116560715481146) (lf 15906218155) (lf 15906218155)) (lf 981897982156300482) (lf 1062977070778040516)) (node (node (lf 84628054252200188107210772) (lf 3408215) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11363716799950966112276) (lf 17047683198) (lf 11363716799950966112276) (lf 11363716799950966112276)) (lf 14295916739) (lf 131407411962027)) (node (node (lf 86441664369572614550798358) (lf 1187973) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094124061) (lf 16711950553) (lf 131407411994799))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 8486322024707362447494) (lf 15704342545) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 56630687948871) (lf 9371954918370892693662)) (node (node (lf 14161207443) (lf 3309867) (lf 14161207443) (lf 14161207443)) (node (lf 7449468967) (lf 128657088397396) (lf 7449468967) (lf 7449468967)) (lf 14832771277) (lf 131407143297191)) (node (node (lf 1269787) (lf 3391845) (lf 1269787) (lf 1269787)) (lf 105015642841239) (lf 102762974708232082422267924) (lf 13429734148749316948012)) (node (node (lf 123705863954589) (lf 1835141) (lf 123705863954589) (lf 123705863954589)) (lf 8523341879) (lf 121510733439131) (lf 111225344864161882050265136))) (node (node (node (lf 630801) (lf 3227913) (lf 630801) (lf 630801)) (node (lf 8560118009301034123428) (lf 125354526933016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13356277897) (lf 7181475939)) (node (node (lf 702645114753925252) (lf 3391803) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7583703087) (lf 126458467762266) (lf 7583703087) (lf 7583703087)) (lf 14027448523) (lf 16175145191)) (node (node (lf 120409073868947) (lf 3342701) (lf 120409073868947) (lf 120409073868947)) (lf 3825541145) (lf 47834326425623) (lf 139104127590605)) (node (node (lf 11208532131) (lf 1187975) (lf 11208532131) (lf 11208532131)) (lf 1144019321196298414) (lf 123709890977997) (lf 958563))) (node (node (node (lf 647185) (lf 3277079) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 131952670539816) (lf 102816082649251) (lf 102816082649251)) (lf 1044953874766004360) (lf 15772442787)) (node (node (lf 100615985504407) (lf 3195211) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959873587) (lf 16644866148) (lf 3959873587) (lf 3959873587)) (lf 132506252353743) (lf 1925227)) (node (node (lf 10805813397) (lf 3219847) (lf 10805813397) (lf 10805813397)) (lf 103916399648923) (lf 123709622509781) (lf 69826438324327)) (node (node (lf 88255274378863047984037892) (lf 15301927012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5033730115) (lf 9298167940976811278492) (lf 136904835801273)))) (node (node (node (node (lf 1597587) (lf 14093889002893577404478) (lf 1597587) (lf 1597587)) (node (lf 100616656707747) (lf 14227767313) (lf 100616656707747) (lf 100616656707747)) (lf 13758931139) (lf 140202833862815)) (node (node (lf 1204243) (lf 3227943) (lf 1204243) (lf 1204243)) (node (lf 12684992677) (lf 125356808634426) (lf 12684992677) (lf 12684992677)) (lf 5436448843) (lf 1062977070777794724)) (node (node (lf 88520954929301) (lf 3211609) (lf 88520954929301) (lf 88520954929301)) (lf 1499191) (lf 14430134419) (lf 1071986469458690218)) (node (node (lf 14966595743) (lf 11275378728) (lf 14966595743) (lf 14966595743)) (lf 139100906021021) (lf 1794139) (lf 140203773452463))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 57727649128485) (lf 2031761) (lf 57727649128485) (lf 57727649128485)) (lf 14430036163) (lf 123710025212065)) (node (node (lf 1220629) (lf 3391797) (lf 1220629) (lf 1220629)) (node (lf 11879702695) (lf 139652204838996) (lf 11879702695) (lf 11879702695)) (lf 15906611405) (lf 1071984270166769830)) (node (node (lf 50029859659795) (lf 3539301) (lf 50029859659795) (lf 50029859659795)) (lf 828762948696850582) (lf 121510330785941) (lf 132507057873101)) (node (node (lf 1008894837821505680) (lf 15436128358) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 34638576148511) (lf 122610245001371) (lf 132507192107241))) (node (node (node (lf 1286289) (lf 3293453) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034107016) (lf 16644243480) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14564335813) (lf 6913024067)) (node (node (lf 1237015) (lf 3350935) (lf 1237015) (lf 1237015)) (node (lf 132503030849709) (lf 16913219674) (lf 132503030849709) (lf 132503030849709)) (lf 13893198023) (lf 15638257833)) (node (node (lf 1286173) (lf 3441009) (lf 1286173) (lf 1286173)) (lf 136901614182553) (lf 12617969311018801217558) (lf 8855504637150434525356)) (node (node (lf 11476983971) (lf 12214255623) (lf 11476983971) (lf 11476983971)) (lf 4228358193) (lf 139103053766869) (lf 1007667))) (node (node (node (lf 1695889) (lf 3490073) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 102266795671606) (lf 837765199746654370) (lf 837765199746654370)) (lf 58829979607107) (lf 59930430971941)) (node (node (lf 118209782145171) (lf 3178833) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959840787) (lf 131956831289446) (lf 3959840787) (lf 3959840787)) (lf 1728595) (lf 59930565173291)) (node (node (lf 14832345237) (lf 3408255) (lf 14832345237) (lf 14832345237)) (lf 105015911211163) (lf 15101272279) (lf 69826438291535)) (node (node (lf 125905692598437) (lf 15704580202) (lf 125905692598437) (lf 125905692598437)) (lf 13356277955) (lf 69825364451415) (lf 136904768684216)))) (node (node (node (node (lf 73733) (lf 14093884496544365527102) (lf 73733) (lf 73733)) (node (lf 127005875314855) (lf 14630469649) (lf 127005875314855) (lf 127005875314855)) (lf 14295867589) (lf 140202699612367)) (node (node (lf 5570256915) (lf 3424553) (lf 5570256915) (lf 5570256915)) (node (lf 1433647) (lf 16644522042) (lf 1433647) (lf 1433647)) (lf 6241755205) (lf 13208364209916567371814)) (node (node (lf 88520954912905) (lf 3490139) (lf 88520954912905) (lf 88520954912905)) (lf 11437233557518980268054) (lf 1744981) (lf 1941613)) (node (node (lf 12819095703) (lf 12483338298) (lf 12819095703) (lf 12819095703)) (lf 138551150084252) (lf 104576584825608357357961290) (lf 9372026984762365821102))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678565896) (lf 17046839422) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15503909063) (lf 1013431976714764496)) (node (node (lf 1946361877) (lf 3522869) (lf 1946361877) (lf 1946361877)) (node (lf 12819226795) (lf 126458199326806) (lf 12819226795) (lf 12819226795)) (lf 5436465223) (lf 57731273498665)) (node (node (lf 10404368998033204142098) (lf 3457383) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 466999) (lf 990910679573217428) (lf 130307900350637)) (node (node (lf 2617548835) (lf 16107217008) (lf 2617548835) (lf 2617548835)) (lf 105015911309487) (lf 999920078253801626) (lf 132507057856721))) (node (node (node (lf 1417349) (lf 3244303) (lf 1417349) (lf 1417349)) (node (lf 58827831861283) (lf 102265856147496) (lf 58827831861283) (lf 58827831861283)) (lf 15638143185) (lf 15504023779)) (node (node (lf 30238650327059) (lf 3522881) (lf 30238650327059) (lf 30238650327059)) (node (lf 1080961229026328720) (lf 15705309290) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 16040714439) (lf 16712016101)) (node (node (lf 4093911069) (lf 3391859) (lf 4093911069) (lf 4093911069)) (lf 94905178124558541550665770) (lf 999917878962176198) (lf 1957999)) (node (node (lf 8338730055520019054755) (lf 14228185172) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8657559585) (lf 123709890928845) (lf 13651140117477859147826))) (node (node (node (lf 1433759) (lf 3277083) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 15033876534) (lf 3288703019) (lf 3288703019)) (lf 129206509478091) (lf 107598382910851810972958756)) (node (node (lf 7896026202252887867526) (lf 3342673) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550824099) (lf 131957099724906) (lf 12550824099) (lf 12550824099)) (lf 5704933395) (lf 58830516477995)) (node (node (lf 2214846491) (lf 3539327) (lf 2214846491) (lf 2214846491)) (lf 855787295844155546) (lf 14564384921) (lf 132507192090799)) (node (node (lf 1026915284316102788) (lf 2031751) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 13624729795) (lf 69825364418639) (lf 8523833403))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27ac4d782ff00361f940a08adf10022b2c3fd8ae70c3e121c2e18375104d120e0a08adf15ca200456585db144a26bc2ee8069072a120c1bd828f1015120e388814115be2b944008acb0bb628944d785dd00d20e543fd8ae713d60f1c1e183c5010a29fc59b8483070216bc0a783a113d626bc5b6801b16c22b745b9c66b0fcd2d865b88adb0ff62b9c5b78ae10d7a2d825b8c6650fcd2d863fd8ae716de2b843908b6096df1e1c4114b6189762b944008acb0bb628944d785dd00d2175c55485c50ff62b9c3eb87d30f9a208c3af84df0f0e2b845b0840f067e19ec4968849118224e418e869d01ae10b42b38aba96db12ec1d08ae510022b2c2ed8a25135e177403485d7155217143fd8ae707d6208c3af879509be1e1c56e8ae116c3202c3a88adb0d7a0cfc57187d7144627a44d68b610416299c5b4884911820c7406b856715762dae07180e116412da63ea87cd12021bac3f885690b2a14b45b3c0c314992d863eb87d3169f0c6c34f8b49918e24fe4ad893e9643083410788339642001a241c26906ee120c2e1471182822b7c57288011596176c51289af0bba01a41ca87fb15ce27ac2d485b107020df413283c7010a11fe26d8822828305043888ae682832b940a0847f04e609d41368a2513d626bc3fe8b491596123424584850906006c0428069029e0c042ee8832968b02dc188471188fe05043888273144a27ac5a283c7010a13644114b4588fe0504388882490670df40d185bc8913053c2de414188fe09cc13a8a2513d626bc41984890fc21f9458d848315961ff45738ae5168a1c5438f873b0e6a2b6c570814106fa0f1c1e1808514fe2d8400d851107422b943fe8ae7169e2d762e2880c969f1c7c5548adb1576208c2f984dd169e2d745714b65908624ca5aecadb0fa61f345ae4b6187422aec3f087d30f9a143c2008aa9101a208c2e285f315c62d3c5aecb5d16c219f437581eb14cd2d863eb892d109223043758b6114ce29341a28b6381ba0c725b0c7d70b2a1b4c37587f515ba299c19e8b5f84160c6a5aec7f10ad21f543e68595149a03745acc0c30aaa14b45a9cb5b12192d3e35d86bd0d622b720a0c9af13d611fc13a848909062b943f08b450e2a28945958833016605045a7448995ca20cc4068489144a26bc0b68b2b1066202a5a2c47f10662d645724489906611fc13a826d09122b2c3fe8ae715ca2d4c5a28b598e12202a5a9c70b10152d1641283730fcd122651289eb135e170457284890bba01a2419c83315c92cde310861f010920ce59b8ae708fe0da41b6838504ea09b451289af072e2d5403488330fce1c3c412485d8cce1f9a419c495144a27ac4d787e116361c5455d875f168a1df43c5817d15c22b7440488270b8a17a425985f303422aa45ae8ae316b21f543e987cd13d226b45a988b5117a2124422893910ba242434f842d04020cec53f820d041e082c4198a67000e1bac05e87f10ad214b25aec33d067e0cd453f4b5b909224025acc6bb0d7a1a3c56d4b538fae1f34186830f03c2030c34a8a4d15b616540f587f506ae299a42ec7d50fa62d62419c7d70faa1f4c3e68a2313d220b4418882f1066214442e8071085e2d4c18688b510922d6648689390aa61a742b48b578d761fc25a9c7d70fa61f3451189ad03c21a5456d86bd03da1a7402a8939018a212445a830e9667001c0f68b32966f11fc1b8827504da28944f589af0ffa2b94565839700d212262ed85c10907146c28c801a88ff28944d78b3709061f843f1838108fe122457387fd15ca2b2c1cb83950b822d362ed8068891311fc59b84830fc60e041c18a2513d626bc1e38b4516ae1c6223fcb3709061f8c1c08383144a27ac4d78b4915ce0f1c1e2808508fe2d4a241cb37144a27ac4d78b4d15ce120c5a2871d16b20e041bf82ff0602122400d4b5993d628945a68ae709062d1438b89af16ad120e5a68ae7166e28944f589af078e0dfc1c182ff0602006c241871b16af2b945aac3971655120e51289af09062d4e5728397072a01a25a6cb37144a27ac4d787fd15ca2b2c5a6848d16920e0417f830100352d26572839716912d3638d8b2b072e17741c087e50b812d0638b871d053612ac0344b37966e05ac51289af16822d3259bca25135e2cdc0a28ae5168f2cac4054b37935e27ac59b82ff06ea006c5a38acb169e1ff40ce8b51904e2b9a5a3ca25135e051c5a08b38966f26bc4f58b37144a0dec0cd8b470e2e1c74255848900362d3c0a3848b00d2021414c82c303bd2d3e0a9816d101a2b92244ca2513d612342448acb010a1ff41e28ae6968f066c51289eb135e0b1c042879109b62b9c5a387fd15ca2b2c0a38b2a969b2b945a38a25135e05ac1ca806909522d2e4048ae4969328944d787fd15ca2b2c1ca848500d12d1e51289eb135e1c6c38c866d0cde006c0a7814915961ff45738b458f261e440424b4390ba214e02a883310a52d065958ae4967f1d8434f4b3d905e02f459dc82d000d2ce6336848d0e352cde336866f00352cd60038b3380aa20b44b68850966325d44604b2f80e2139c596c85b12da23da595c7430e8201a2594c7e316292c9e1dc8816964b10fc2af4b23886a121c2044b2180e220c44b7885c963f21740384b1d87fa0fe438a4b1b8a2a145c00d4b1984321ad258bc0f30ac52c5610f86b496272bbc57c86bd160d) (ReplayFast.packedGroup 6 0x1ac2342c9c10d0a00044c88595031526862ca87f6907f16043fb483d8ece305a355c6bb0dbe1b4c355468593821a143f687eb134226c400089910b1a2e52342c00113222f8c4d28865004600841aa8357133226541738311116e22f441f8845113a242441e87f10ad216343424bfd8efa208a5f1c001132216043fa800113221604011802106aa0d5c4cc899505ce0c4445b883f113a1fc441ec023003e1aec41e4b1b8dbe1fda4d4c9711139262e4ba892c93130ebc40c49819736154a488c96b122124965a9855290e725d448648658b2a1fd241ecc03047920de5c3892c8d571aac4da400180022702355cc3b1361120e33087e687bf25b449243db92520426038883d10c900066118109000203741ed8023004226b42c289a10fda2ff448389091086211449988bd06160c441c2838705ca1f6c4e2899d13160094011801d0906202c406816d0e3e12dc03486830ea226c21edcc2d1331000606b89a5000226b42bc8be313921ff44d482398a263062000c9a5000215f40c5c33d0fe900064d2857d134a035c60880d702122694602818b07422624000898107620ea41d7899d133203a417c833506a60cec4368995040220dc11c885f109201c44b98c3d0d5626d462483df07b621ca355c2f90676260c00e82251636158c35587f0980b3014608c9c9135a2f8e4c589830c22159441388230e2206545f14c058fe230443f886d30dd630b44da89951332082c6024c498eee2052084c9c1021215a408187f50fe230b4623c6eb06b131160a783828e8f1d1c03448a5908e229244fc96b113d310e5d7892c987b17cc2fd8c3d0ac108e60118021003e226c45a823907ae0c2a620c3530dd61fda61fc5690fe130f628989a8987700940118baa9873108c3474c158e96305261bc767186b193434e4c338c9a1a82342cbfd134119fe33f87cf0d0930c610f86b2985f0be41e1837c985b0094011801f0fea1fc41a986bb0dca1b4c36f8995137a26d44d882d50fd6193411f8681185724bc44e4c298c46309e3ca8822984b10fc3584c23867a0d345e4899490e7008c010801f022a0c2c60d887298430b0c0424b5b96b625ca60fc6d90fe1307646d8c1b92e222da60cc6070ac1305e5d78816925f25c44974c158e9a01a243bc92b10ed30163f886e50da630144de89b50ece205a609c6e50fe1304641586e5137930164bc8841118a3012607c76f0d49303620f853c981723044ba88d8981320642668816980f0e144064c0585ce0c6a43dc96f10f5300e35d8023003e082c11f89b505aa1b344de4c01891a17025ffc76b10292ff6012802117e9120e4c5801d09052fee2c787f497f313bc3e34bf78b0a2e525fac4f90a5d228642188a097e71f7c45a897512b92fc630c848b0b852fbe308882697db15cc5ca4beb8ea201a25f4c65f0d8e1ac25f3cbaf11692f962b987f697c715e430886470aca114c3f84be18ae61fc25efc43f0ac92f7636387f697b710fc2b14bd98a16158a5ebcb3111692ede3758bb697ab20fc49d4bd38dd61fc25e8c50b0ade18442b04bc78a1a2f1a5e7c35317912f3624685c2979710e45944bc98dd61fca5e3c5cd0b7922fe42388be978b186c4134bc3908a24225e0c4290ac52efe2978bbd9266256c4834bbb92122ee649588bc920725c44814bb78afa1fda5dac68117672d9445d4bb18af21fc25d7c97512e52eb630d8566975719343404483901a0e0440585e7096e120a5d4c5850fe1225e2c18648862b25a444b430b86161f4418a48cd909223325d3c6c70fe12e9639d880a974716243f84ba18afa1fc25cfc42f0aa6133434e4b9d8aa6207c5cdc91112d625e25ccc43f0d6923ae4b488ea972f16245cac6df0fe12e4e214869c972317142cf4b8f8a1615c42b14b8d8d9a1fc25c5c43f0da615f435a87e10ac522b64a888ac97130b9c1a0820b06221a8445a8b8792ea24e25c2c64d0cf92e0e2c987f496eb12a45ba4b818a1615cc2b04b7f85ce25cc4bc8849108222d446c88c5061e0f94082831c85430a84130471189be1c425bcc79709be02125bbc2750e392da632787210e052cde10c86d50d69250e4ba89428e230b1c04245298956120e147806882832b94241880d166e14a4241814115be1fec5738ae510022b2c51289eb135e0e5c1ca806916d216fc23e871110512da60a08adf166e14a43fd8ae706d620a259bc14115be200456587fb15ce27ac5128b37078a14a44124b518ec22b72294c48302822b7c5728801159628944d7880d072e0e540348809095614a43f2836f0b8114a60a08adf0ff62b9c4f58a2510022b2c5a88b370f2e2b743c48ae115ca120c41082c1101a0e5c4d7839500d220243a78adb0d7a12d438f83850c362aec16286210be61d7c1c1814f0b6a2b8c5bc8a7f067e2df45338529109224345bb45298fae1f4c3e688b5125a0c3c33d80b70a862aa42948b6896fb0cfc35e87d305aa082c0f5869f16f708ec49c897511352de619d833306aa03f25bbc7d50dd61fc43f985690b2a0d4c2aa8a4d01ba29fa5a8c48302822b7c3fd8ae715ca20045658a2513d62d4438884db0b7e0dac4064b75895620225b6c7e506de16f25a8c14115be1fec5a8448382822b7c3fd8ae715ca20045658a2513d626bc2ed85dd00d20e542418711104e2cdc2d58b6184ca0dfa388c3c7078a0212241c4830602)) (q (ReplayFast.packedGroup 6 0x144c2af494992b625226a7c0470259353618688b992d622e24a2c9711289352e0b6837c8e7306741be47378e6e1ce40344d4984da0dea42dc85b00e1351e14782789a8b0ac4157831a9a8707441bd485780aa249c42b4d418bee14042a94d3f909a20c641880069a7b09cc1bd49a18dd6268269dc1d103f934e60ec81d706f534de4b987ac9a6b011c2ca812a9a6703745234d318ebe20a2697c20d0cb21a7a696c4f10c8134ae3b78814965b2cb40384d2984ea0dea693c41b0d1d349628987e69a471b843f94ca58f5624e6652893896831404553475588421a3a3a4c38306f605ac5a047478e921d1a3a9c75300ce1d5203ac0b300e9239e4b688e69a4319343b3869e9a3f087c1994d1d8d86326268dc2250675346603280630ead345e28685d7101a317c68ac5bb053605ac5ba80689a27197c1e8c43d0d690f3e1e8807f079d34463008818990719ac6414d0f94ce2b845738a9505aa0ea41f14d0d87821c42685c5eb0bd201a2684c5e50bce01a2683c06500ce0e62682c3550fe9340e1a28d0185de33fe1d1831a92bf257c3ef4cfd83e61a42610c03d184133ee3c483c510490b6616c87890f9133e6014802d0a8133de36c869699eb0f2c4134cf385260e62678c2e905ce29da677c7ed0fd62aaa676c50b0ae614fa675c3cb0c4a209a672c1eb19ca016a674c017003232fa202c5bd0b7e10142484ce78c9a193c57a4c2b985608f242dc96d10b533965d9830c99c70fe424848378d3a20dc33d4ce1805205d460a48438fbe210c2a94cdf805200b42a14cdd85d20c3266dc52b177a1a0266cc3c30675335e660855299ab0b9c5b14cd38d7a19ea482c96b1209334617c87e6926325ac498487592d621d2667c2d507cd28ee2b88a3a919723844654ccd8cc21a3a665c017015631fa664c7fb102d1c4e3898382998f02c40a84cc58f16208a661c7811045330649f8912997f0c0c3f34cbd8d7a30dc64f88189977327c40a4cb98da61fda65bc6c70d6525664ad89589773142c2af490992122ee41874cb58752205a659c721195132c606e834719360ebc499831c995f005400c851c995b2cc44804cab8db61f2a654c64f0cf9329e18e8b6b0635217e42f8070991f1b143474bc18e8a202a51dc50b16490de600b814f18fd01de3f2848d16720de42e1407383c219f202bca3b1782015c03b80730bae17843144bc19782323c51d497392e632964ba8952992b1e8438a4c8f80ae01dc03985d70bc218b25eac7610caa1a725e0c611144928fe06b8bc0945b0b9c18648c1816e23024c5c69f07421d7c41248c18816150203ac8450fcd016e3f581eb170901664c588c080af016c02b805900ea184430d85ec94531b945d0407580ea289250cc7fb191d283e38f867a927b10fc369857d08d9212606183109083082c34f4075947e016450c85f30b8a18cc3038a2109f61ff451b87f50fe22d6436f80750dd6283a03acc95145a28a432687ed0d761d9c03a8a1105ce023e10587df0d3e2f544af40758ece1fb404a808f06aa282c061882b102a25cc4bc88491082240449e853100ea1a72651c82b075e2624650c31b12f223164b588c4993f25e45d5c96b12792d6636987f0943b0c442938680942b199c38a4933922a24ac464490d8dbe1fca02cc0591449211600a80170ce1210e487897112bd01663198a370fea016450e8a190be61714048808f00ae263c4218a0b024e034c00b87f1012a023c03b89cf00b6263c36f84270da6111c23348438fda13e42b580c3190e24044838849108624344998c9b14220d4c50787f10aa621143698a2c908b1aec2148095011e1b7c2338a29081607ac5d54075881610a42334059946e28642e285f30fda035c50e84f900b2282c2b58b5880b302440478057131e0164075835501a604b202cc0d71432287427c80950122023c03989cf00b6263c508810105ce005400b80a3015602b4096833d06ae283c02c88c9108a24542ac842908da1b7c213846680b301d402c831f063a082c1d083af074628b451f8a15104a0e0c3c58278993b1fb45df4c9b81ba1552648cc91061d326616a87ac992f17144044c958dca28ca649c4f90a5507560ea87e6992321cc45a4c8f8ec62052646c51b02a1322e1a9833699130e144074c8789f214b2642c2250d71320e11286b4990317444064c7f8922170a46fc97f07ca211e42388de98fb1dbc34e4c7b8b1e289263cc2ef063931de3b7869e98eb0c6c11a83e298e70e8c18e4c7184161a82637c64f0e4e104433d40bf835602fc0874895800e2254418c96f10612d0e5a1807098db0b9c18e4c6b8e0a1c0c24d847897eb030c5fa4c69870e0f92428c85100a9319e2f98644977f13e4061852c96772efc33d482f905e2cea632c0c3061d2fc62898bf098c7096c12f85a10b3e04d409d847708e62cd2630c82b0752206a1cec3f9094e109a1cdc39d00c60e6a62fc50d0b793176406880b0bd6305262dc0ad01f5316610f825498af12c4256868e98ab1e1411186b298a72dd4247475b896e01a42f3875a98a315f42c78aba989f12cc2134c4d8f0a1f22625c65f0d252d362ee8b4c987b136c26787c898771e1c27687c8984710f435849a98fc2150245bc9a9116d2f662ba8bd898330b643e44c178f960aec3e04c11842e0cda602c4230a89300e14b806897c70ebc40b49a58cce) (q (ReplayFast.packedGroup 6 0x367463a8501155227a44d68a2315be36dc56e865f0fe60cf46b68979120a22e446289111102154c2aa865b0cba10a435a82011b12293406180d9190e0c3c41785c90b8e0e344284d89867a0d5453f83a91b0131d61748aa714ca2b4427c8db7159e1fcc19e8c751496030c6b68979120a22e42978311081607846254c75867a0ba41ae835514fa36241d4838712f225fc45c88c5108e31d466e4dc78cc21cec404880b0d1e12cc6e2c1790bd9370e5cd88149b8336645cb8ae29b7f211c4bf4dbd8ad22e526ddc2d506920f8a6dcc3b9063936de32a876f1b6b24644bb88149b67197c61c4db18b1a34126d7c13b166936b62c48b589b571b3456e48ed922a1684476859e90cb0d544324a219442004c0078011124d36a61c38da785aa26aa20ac415000e23926d2c8cb0635368e174891891db154c2aa88ed030a246409e82eb106a21f26d0c6d31b3f0d543f94d999b3a3662476c64d0ca623b26cec7ff100a2b626cccd9915b521b6436885e9b3336645334d9b923225da6cccd831b1a2b9a6cbc71f1011365617487df117e2762476c037098610cc00388ec9b271b4c3f94d918e3e325a6c7c83511e136361d489d917cf2f9c40c4d8b90f62c7a6c4cd871ac927661c389d89b0f1ffc3fe8a929b0b1ffc6b24d8395ce2b2c2fb8aba9b030bbc18d426784ce1c626bfc4d309ba11b26becd710806158a3a4c2750e9135ee0ce81529af30b0416281de9aef088c35c4d758106136438e89cd04ed35ce36786b09ae300fc01d85629adf13742234c778caa31da6b2cd651adb0ea440c4d6b8ec21c026b4c19d02a135964c48a769a77193c33d4ce587722062315c07f0c5d189e31580810c4d316e03e80790c5d30de0d080fc9817107c2334b518832119a503c1a10201280e33486b093ff2d4456f49fb8d862bba4fbc00900160c0a4f9ca4b01ba29f24f7c54102ee14f24f5c06502a1279e01f803d0d71278e38a89cd0eb9271e0e889c693bf1af453549dd95020d5452749d985d20d240f5830c93ab0e8c1a283e293a3123420449cf8b122c6a4e6c715051e1c724e3c28b03f126ae17783a3068a082c18d898798160f8a4c1c6bf19c925d635e8c36803726fc00d496f934e25ba4b6c9a312d925ae4cd896a92d3271c4b44967935e259a4b2c9c312c9258e4e5896292c326ec4b0495f9326257a4aec9b712b9256e4d9895a92a3265c4a8492b933e24aa493c9ab124d02164c78084923f263c48f491b931a246a01cc027007100be4c2802e91af007446b49718056316a049c2b50125012601380488087021c0214045810e0112021c031008501160188044810b261c042401380260212008c0110109003e0078084803727ec00d496f93c6006a4b6c9df003525ae4ec801a92d3280c00d496793d6006a4b2c9ff0035258e503801a92c327dc00d495f93a2006a4aec9f30035256e4f7801a92a3275400d492b93ba006a493c9e70035247e4e7801a9237273400d407b80f6006a03cc079003500fe01f801a807b00f400d40398072006a017c02f0035235e4c1801a80fb01f400d403b8076006a02ac8d700a9001e46b800680e3249c0384839924e20e247ec92711f923ce49388f290ab254442a483592d220d2448c969112121b64b4886c909f25a442748ef92de23ba454c96f1151223e4b7888e914f25b4453489392da224a434c96d10d122064b58880923325c44af491592e2246a467c971119d219e4ba886691c325d448c486191c221820c7c8e1031d235647088d490f3238443c485992562162050c92b014122ce495891e916324ac48a42b392b60aca3efc9670fbd220e4b287de910325843ef486792ba1f7a431c9630fbd0ace45882b290c322cc159418f9106063a42cc881031d028643380a080e3218c038485590c201c202ac85900a920ee42a8054800f20ec00348399072001a41ac835000d2dde3378b7698c7200c6314b7f86862dfa672c7eb19c9336e3f48cda906f193441b4b6b80662daa590c035164101d605880749997146c66543798a360de2416c023105902fe1a580be98c31ffc6304c0f8caa303a4d0c3571341348635e8d209a1b00fc6864d138d92344a68dc2fb1a3534d61ab8d3480b71afc02d4c558cd63152637c7e918dd2de601f8b7881cf00cc07341ad811206b2593c7ff164d07be01181ee81d300cc07440e580660392109c0350425084601a8210886300dc2184433806e10ca20ac0250829104e012841289cf02342734b378cd62cda021c01f0085011600f804498b70a2c69d409381263592627c02d189d13d601d8c5a888f00fc22342e3812a13d2067c029019d034601480d081a700a406942dd81260b72170c09305c10a8604982e2836b02440da41b9812206e2024c039009106ee04881ba84ff09fc1504711807e1c4207dc03b01f503f601d80fc81ff00ec07f422f807a08ba114c03d0451040601d810081ab00a406a42df81260b7a0ffc02b03fd06de04881b6845b00f41164231807a08c2115c03d0455109e016842683fb00ac0fe41fb805607ea0fcc02b03f1338e2538ce2873b00b41ce4d678dc21fda416c64d0cae196400381ef105a25b44464d6585120b7a6b1c2f91a3d35860bc85f11abf019c1cf4d5d891616ea6adc4450d7135664b988169aaf1f0c26a87ca9aab122c333878d0e29354e24584e29aa3) (ReplayFast.packedGroup 6 0x29547028a871356082c1668d81163e230c418865712313a562e8864310122034749c1711d230a6c1cc4e858a1a173429f46038d8632ca1edc3db0c05392e1c28cdc9b1b366c40b42379baa056411b8a33161108de11b8a338692392a344c5e10a161a2211bc7ff05d20d741d483870692363440c8aed12f225fc45c88c51756211c66e830f07c608dc11a8d81150e28cc2c985851d0928ce4df8a331a0a1fc452a86c701862bdc5588c771a2e366457f4cb383d632ca747c58f172937566ea8a709d1b23dc2734c099812374a745c4e50c8d3a265b288629d0f023404587b287771ffc1dd8e818eda205a5f5c74f17d5025615781eb144d015e02b8e80812300a401689a30bc2151202bc091012a015c3244e8594aa030c5584e838bc2142c29f4dd59baa2c326fdc5d11bf53a0604880950c8d39fe2f0880c9cfb195448c4e1f8b4a167c09d81350b8e2cd21c7c2e9071e387a59ecb3d10a119fe208872b0cfd38d632f8e349cf7171c2954e4b8ffe0ea46e98dbf103137561d48e4b1836236c6ea4e4b87521ffc72588171cf625fa725cb070ebe1d8c3b38b0115f227647258aee9cf7211c6ea4c0991ba236c46c88b9119e2ebc1c68cdd06c230241af4dd3870e374a73cc9d9155539de4ec8acc9ceb030c2974b258aee2c926eac3871ba938e617d8e389ce70bdc1b042058cb2081434f4e4b8cce1cec3648e4b0e2d36ce3648db29353162436f842313521a4a738c4230a8515c628585710a7939be2ba853e9117222c0d64e6d91720c3a735c59516353026604881703c606241558b1f0ec622a2734c4a70b81399e36f8690869b0d346324e658a1614346c14e6389f2154a730c6df0d25397e3698c249cbb23a42184cb98b2a32e272dc57d164939661d48dbb870e36ea72bc4d105c535a66b485c09cab16247114e5399da38dc62f4e5189ae124271ece3d0b75393e399868e9c9b1a544e3871a9c97271c3484e498a360bf43f34e478d8a197c3a286909c8b2c043278aee9c870bec720c66f0fcd38fe0ce80b49c7b06742e0488b90aa222a71dc2270d7138e611083329c6f05a405280ce9c6b1b246124e338e76203a454c8a904c536e61778db89c63142c2a0413f830a026c09f4e2f8c9a1afc3404e2d80222542715c01112c938a63b78af88003008400f80010221389e21186969c4b22f443b81109c47108c29e4e218a0a026c2aa441d883a14f270fc0c50625387628985811bc1386e6908e19927e218a265c4cb0aa526062ff89811891385e33386b897db10445a14929901a202c3a88b4c90f7194c328883082b32fb41ae8ae5144a05645548d1715c505665738a67144626b44f482e90b2e0e1c1a48ae3021227641878adb0186383c526410986920e1c1d487ff05d222d445e8c1b119a2ebc5e188db06c20d7c40b881907ca0f8c0c482ab099a0564168885b163e0424442885110f624a40d6813f0c06030c2b58505190e127c2974e1595c21d8c56f44fd89fa13fc4184e138cc21a42708c1d704ed383e2ca8b949c1b13e45644e0b87462a32704c909190d381e433892d0cf938162c08d049c072d9433e4bdb8afe2f6a157c087011608fa153c2a7055e08ea436c31d1a8a21b40734e018afa2d624ddc9b30e761d144dd8763137d37fe576876315d537f63278ac09bf7144c68a438d871a079c66e4df98dbe1a5a6fbc59516b137d627e865b110137ce337826b0e2d37c627c85549bdf13e44404ded85d20e3c6f3c0c5061d3706009800f00790d8e43d88a904c60d8c04c813e9b7b197c36286908cff07ac33f4d15901a202468a85bc9b5313646714d178bae2034404829b0a1a337c68b8d0f02ea01a45ba85c1014a35a2687c50d0bae162429f4bed97da2b8a63ac77b0d612fb65f68aa9159613ec5338ae505d231d42a38d9d06ba379c6e08adb1b5229340618dbd1bda22d445e8c1b10ce2f0c46d852d0b8a343c56f865515ba1b1c62887f09bdb0ba41c3830e9b5316043f887f50d8e1b641aa8add15c236a453f4deb91aa25fa6e0ca671bce0ba41ae89d9116a22f460d88671786236c326864f15ba2b7c68785c51bd629342c08b8d1b8137ae061852d1bd315a45ac4d0f901a20241c287351a1d379e19e834d0fea16045264de595ba1d9c570452186221f6429086809bc71d9c5934dab8afa2e525f6cc751b3a2fb45728acb15b62b8c1748a6715ce0d742b987f517c20cf46d58adf075227641c38d8d116a306c4668baf11b60d841af88171a1e166c12c875f0e6a219c32587169b571aec19e857305d2299c0f5850b0c9e230446d897715ce0d741d48387102e343c3b78daa8e5f1cbc02a894e945728ac4f88b42918324bc60d868111820c425f6cbed15c5378607985609bbf196c6eec5071231376e1048205106537662ba853c9baf1a4c347829903f137565388dbb160d374e16a83e28d131a2429f4dd181e60cd25f6cbed18e9366639d8d991a1620226e7c20b18ed373616a87b29b830e1c6874d998ea219844058297051a1a5438b871b083a136c6294c898042008c18846898a7a02dc3448c89061d31d66cc8dc115ca31d45714dcb960e1d8c5804dc99012202c5ba8dc498eb31d45734d8991a22474631835e98eb2aec36f8dc71b0636741748c750ad22d646c484f915be36dc56e4d89954e2ab455785011b6d31d61748dc71b06)))) (q (q (ReplayFast.packedGroup 6 0x26ec34a4ed98c16209a76bc2730e2d3b561d7831a996b1ffc65a4ed389e611ba768c1a3033a0dfa767c61516dd3ae630b808484af1bac12b49f78ca2194c417425780be009c015825304ae0adc16f4325864a27dc5d04eb58b0239861ab87f497f7184441149f78d760024005800d12d20c9475a89a30fda0b942be86df0dd61b4c37287f5136625444ae801b067a07ac4fb893700b61c7c40583851d720c344cd88bb0416228416a823a93ef0cf41928eb513461fb417288a5117e0c44061899306aa266c16a820b04750c96006800b00120c944b449d585aa2752192c9af17f626bc192880d070a202438f87e519be268c4d382e5001a002c004833d1d72266c4fb85f31cc226cc64889930b260d5c4a889831d7b2d644db4c918fda13e42b580c31922326a658c56b196139de0f586c305aa39dc46e83e293ef00240058325101a3ae4181800d13ee2db44934eb980be017475c49f7867a002c004800d135e0c9440682e5070a1f9466f89a30fda269c73089b313ee25440f5830d116a2ebc404871f130626dc4cd830306b23af42c989cb171a17dc3fe89891c3720ac00d49f789f20b94006800b00120d4c1ab899b0606257c75e856b139617dc6584325935e269c006800b001217142f085d11346249c27c8ecd067a39844d9858f0fe22d6435d86e50dd6257400d89510c9a386c192840f085a3b3c2b5899306aa266c10582d503d62dec35043258c9a1fa419e84f905ca002c00489f7064a15ac4c9835513360c0c1058ebd13963b1e3fe8ca29c3700b4013800d0c6a329e6b7846693ef19343f484f9001a002c00489f705f20d544cf895f100a3b1a4fbc64d05ca266c10589f713961ff470d49f79d7a27da192c33d05ca26344c2801d0bea17dc4e588271d7a0e84192899f133620147558ca69d9f07ac66d4e618fc600b40158e609d9b2fec4d74ecb801a002c00486bb0d8e1b3436a89b3003632cc4a84ec988d6395c2374ec789f20b944418bc3177d3b1639d8e669d871e2c4124ec18fc60c9c3f786b49d7f1b4c3594ebd904e208c16387e300be00b4030802b078e0d9c042880b0f0e1e447308756994b329434e4b358822103c59a4ebb89b2170275cc2f907313ade0cd83cc9d6b1f942b98cf8995307b46544eb38e7e1cf40344cc18aae33043504eb18dca11ba757c40109a2111a756c42d085e20ca601c80b10121a440bc8c0287b324044858b3110f20c741ec810e9d530e541cb8ea89d57232c3ef4ea99a1601a4753c4b510113a9668b85d7101a20241ca8397096a01a273ac4f90ad639d2751c4f90ad6030c484852e9d4313cc2364e9f87ee111a74ec4f30c913a6e14783809d330df414683829d2f0aa40e282609d2b1b0c32787630cf63a2668e892f12a932ce3f5864f1d1232ca73cc31d10d20eb442d4e77926222e433e87db06190aae2f08809101a0a6c15580690962389631f8649032e06d2155c17102ea0aaa6fdc3c306f5374e0a0880515293226744867a98eb2894008800f12cd319632982eb11012cce0f28b329813199c63a4bbb8ca60bac48c4b81861e2cfe5dd852c9357066407d48a98cd219ac4b04869863a0ab418f483d81720bb418746fb8dc6011c23546898caa2cfa2cdc011002600ea1ddc5fb18910d8e014802d0a890d361888bb31c5d098e2a18aae846f13ec2d041c18c0e37ea0c5c1c10502098a00fc021003e1a146448e25132105fe0ac8dd5046e29cc537817f0b1e062a0e6cbc31105062e2f989d3141a1ffc174835d1d2a0ea41c3818b14ca17ec2fe85f714c60d3453084fb06c622d460d88cd175e219c46d835f0776205c0e683e3163e1d8c16988a886c7298c1c383a913a628343ff82e9061e37b406180bd1482381452e8363118a21b418e881701ce25fc437884710aa0e3616783e286c70ea446e897907ca0eec445417f8ffe0ba41d48387103225e445c817f0b2616145208a61059b0d2c632417f870e0ea43ff82e9103225dc467836112fe211c4bc88c51172062c18783e5059a02dc0ad809902fe298c7418a61018629040d68e05110a297443480e706390b36537838707521ffc174881912ee233c1b0835f12fe211c4bc88b913a60c3c66e83e507c602dc0ad809903820a040d3817f059e0aac53084f90186220452081ad105a34144428a5d1126084c65142ab8bc2151432484590fe108de6ea87ff05d2056411b82ab140228e458483a9070e0d2460442ab8b1e0aac2f9835d1d2a062c1668c1b11b60d8a1a6c5e11d062e041a681170c850d8e1d48dd2869b17847418b810c86028c0b780ce859b0b343ff82e906c617ec2fe8b95071a39e41d4838713b2374c187834d13da289c55e88dd11b202f452788c5175e381440b886d15010e36174838713b20c3c55e80b71d050d8e3ff8e770752374c5d388d9107a2b3a166c7ff05d218042ff85f713ca287c1d483870692374c46e88db11b222e44678baf19ba0c3c1c683610776205c0f1815b163e1d8c1b142ab85d227e44de8a31070e0aac2c985850af229545588ac3069a17dc08442ab86920e1c1d48a3113f217cc3ff82e906ba3a5456985fb0bfa17dc56182cd116a306c4668baf11b60d7c1b0881707c6166c15582d110ce2c7c37d81cd11510b363f88349070e28c44de89f905d2276466e830f15da078c5d3868915ee2ac427d834d017a) (ReplayFast.packedGroup 6 0xe141be4f01940e26cc4c6801d0942103c772cee510a1266e0148165001601fc07c899a9dfb17fc62449bb84560b144dd4edd8a023b72772c985003a0bb4175882e9d9b003400580091d9a2592643cc870051021601483c1077e021276ec5f70aa93b6e36984689d973b8c4b44ec58786209275cc5850fe9397e3fe85f710312f260058009001a2f241a489509793270c19e8bc89c6310a42c7846a9b4b16ec2708714994f1e4430f882885bf0ae416f423981e615ec11c4c8787920f2c0424c71805201744118827058e1e741e584d518cf06d43234c07858608aa503c9c3140e2e0e3f8858f135d281e36f89c2933708ac19d4637855a18da353c1c7037e0c3231bc2a307c515d617984ff12310f660d38c66864b185475c42838ba2182c3218827032a06d211ac56b193500a601489ae83cf0e440f3830c83270e44186828307c504b62ba8e30812309cc1c14061912207ba015c4c90d3900a6006800b001225a40c989cb00120034005812d12de00ac30389270ffa0f644c9809109f6266c1d787ed0af60b9c19f80291056270c4df87f506ae2e34192895112ba1f7c1058da48053064c4e58009001a002c096896f0056181c49387fd0be6266c1d783d9132615ec173833f0052009c4c4897912fe2314423831d01ae049c0d38637180e0f92015c99b0326272c1d783d913260024006800b025a25bc2bd82e7067e018406b831d118e24fc015855f085208d44ae896502ca003400580090fea0d5c3f887e712a21aec3258c70846b05944e187f10d4e1f9a015c99b05ce064c4e5833f075e018406b831d118a25e4461823507b2264c04887ed00120034005812d12de15ec3f084f70a26249c3fe8919064a205c015864d136e397c4e149bb857a1c5a015c02d00563b6a192c00d0016002441589c3137e1fc45c686d91e01018611a83d913260024006800b025a25bc2bd8029004e049c09482390ac215940d381b10fc213dc030843b010901860c989cb0012003400589270ffa266c1d783d9132602443f6812d12de15ec173833f00c2020c247832512c9263e18a8212864b272c006800b00120d5c4a88a29003620ac16a817f07ce24ac46e88811dca2584139871c846b266c0c989cb075e0f644c980910fda0024006800b025a25bc2bd82e7067e059402e8029004e1d7c4dd8127025208e42b28325034e06c40a984df010a0b044c7838312f225fc4cf88b9118a211c1c38cdd06360f8411a89c306ae265a4ddc3d913260024006800b025a25bc2bd80f11376021426a864702361fd44b249bb83260f644c98009001a002c096896f13360b9c4e5833f075e035c18e88c512f21d7c2bd8083131e144c2e885bb190e20224c7c00d0016002449387fd102e20ac4e18c13137d18ee16383d483270f644c98009001a002c096896f0af6266c173861110463bf40c98964864b15ec4c78029004e049c2b281b10e21064e006800b001200ac5c18357064a2542096c3d91326266c173800d0016002401585471e0e164c096835712a226ec4e58efb1dfa064c4118325864a192c76e8ee513663b144b0419393360b9c1ec89931e0e003400580090a8e164c096835712a226ec4e58f0b0326268c27c802d0052009c3058a070a3a049c765863b194d3bf64cd816500ba0034005800907420e8c41388251256185430b860b1df93c2e3e98f0b104e0e841924f0b82ca0174006800b0012185430b860b1af602144938801100a25844958ebd84e60f141c143258b261fc435d88230ebe0c9475e49bb801a002c004896913360ebc006800b00120f644c98f070a8e164c096835712a2064c4d184f90fda0b9c19f802b1e16249c28e87fd0bee3b2c4ae820b0636230c462891912f2192c326881f136626ec7334ecb82ca003400580090fe23b2c42e89609e173c1c4cd83af001a002c00483d91326151c2c9812d06ae25440c989a30fda0b9c19f85d11dee202438f8f0b0636082c4db8ba7171a26cc00d882b1ced3c2e2e88ef71186306c18681eb1d1e26ca784c27907013c1e006800b00122592782c2e7067e0eb4071831c9bcf1fb41c98de698d30cfc1d18c689e071d8c6644ed3805a009c3748ed283270f644c9800d0016002428f809112d104b60148027001204a4096819302013c064d9864d12b93bfe36a87f687b30034005800907b2259277ecd7b010a3bd6160838287b326bc4cd82e7067e3bd44d380dd1df63b8c3f680c30ad60f646488909061e17cc2e288bd10ee163c08781a70c850f6677a89a71df63b8c2b580c30fda266c06e82e7067e3bdc1ec81609df70034005800912d12426061856b12122efa77cc7f50fe21b841ac4ef7801a002c0048385101a25a2774c6e51dd13bd62bc8ef38206311e3fa8c470fe13bc62c787f09ddf08a435c4eed8ee6216a775c8e31096010c06184129dd300b401384f30aee11ba048c009001a002c4b6858701213b9e2b9850b19f13b96327865513662e9c4db4ee3801a002c004896d0b0a0242770c31d1dbf2f5c18743ef87de11e2659cb31063d321e00680610e0e12425a7c6c319650c961058341169d0596006800b00120c944b241638ec219540474161801a002c00485c50ba2249c27d852c82bf0f9c0af83e282bb058c1f2816102ba321a0b1c16502c6321a76ec00d00160024327864d12c21e2c4db4edb9366)) (q (ReplayFast.packedGroup 6 0x317613a871a98b70bfc180896a854b0a947404c378ad63272263c50b0ae614f2158c4b702f201a20c3c9150fd21ff42cf82371032131c0c3809902b60ac442a885f163e21fc41a887b027a0bd448c4c1597f2179c4c9898518070e544054bf9901a20241cb898497d713cc2c1863e979308743594a1194220044007801312d52f165508cff15152efe35986b10872089401f4b9f8a1a3aec62f4a0b815e30da4afca0b0022004c007895e971b0b9c19f831a970711bc757846a96ab05d40674b4d85a62d0a004c0091d492d1e0048ea88b3700242cd4b3380122faa595c0091d65281e0048b46838300240e049e78012300a155c0090555272e0048d149253002449449c3801237024dfc0091b311d26004874880f7002403d49b78012316a03cc00900f100ee004803a80fb002403e403d801200f24d9c0091ae100fe004803e935f00244f3499b801235f24cbc0091a151d1e004874693270024684473780121cda4c6c00918b91d6e004875a930b002460a491f80122d32294c0090a5101a600480688a3b002459543d980122d521b1c17902da0dfa192c3250b122592192c0090a3a0c941b1891f130a305459583d9101926163f283250a7e259e0ba880c8a3b0c943f28e5512c90fa63fe85f710290f6614d87e50eae346420f853d0a86162c067436390120c962f08966854f129c247428782d60542141c5e11011095e1458276821f0024087416582da054a087c75f0ece279c4ae410b8c020ecc40e41098822103c599405d8aae13242aa402784120a9c34f401d8aaa0f64087400d801200f401d82e505ce0ba44b58cd91255002e0f282eb06210026004800b001a259401389cb003a20ac4df89af005b1b947784027935e009c4e180298b1e2d62013cefb0052009c2a38a0702ca0174006800b001226bc4e18ee30b1e147c68282831336147427587e7190e19c441288270f260c92013c00b001200344b789af005200b44e185791c0a2d64013402d9dd2270a013c00d0016002400d801d1056272c3088bef104631c43c88c86803b00b42b4801d067a270c4d78349132e3b4c12b401d801a002c0048965005a15a4014801d1882265a00ec02d0ad21fd450389b303d60a1c0168029001a002c004835512be15ac061896f004e257408486bf113a236c00e805b0e3e0d8c514801b05aa08fc08583e886c700340058009070a2fe200eca0713661fac4c68985003a24d449b8bc3117e0c4418580850fba0bb417583931dee171459a8530850f00b4006800b001225b44b4856906c617844d7402d8052003400580091d9a00b41438992934f199c3c78ed69347066407e469b8bee286211cc7b90c89017e3688c30805b08e402f89b71d9a040c119835b0da62e0a013c6d3005a009c21f857d08d50b462c78b8c84733b34014800d0016002411c899680bf3b34014800d0016002402f823986a62592042c39103da0c2a02fc00d00160024783805f1d9626ba02fc00d001200a47668f0706aa021402f851f0a3a08e44d74085935e00340058009010a249c168896d12ca161467c42d180be269c50389b3001a002c00489511d9a2f2401487e90d360b4449a8937178622fc4e1835512be07ac0618bbf0616171477b469b9d9a2f24014800d0016002444e89c306aa257c061810885a3281c4d9800d001600244a881eb001a002400582d112be281c4d987e900be269c28089510d7e193434c8bc9131a261400e8e2f081e270c2c7899b0186139427981090036243c49d895505aa2e7c4d1823b0f66376c34d80d90aad268e06d85f91be10b46006800b00123b341438028810b003400580091d9a00a404289a3050e08e20f4c2d103d208ea11ccecd06b6163c5e4800d001600244a8895f018604244aa8ecd06b6017c50389b30d7e1a6411c801b05aa266c27287b30ebe1d9c4e5899f8c16208a4cdc05d005a009c0068467088e35bc0408c66847300b401384f31d6102162e68cde80bf3b340148bc900be144c04289cb135e181c11c800d0012002c4af8951140e26cc1ad8ee70af2268c2af80c30852042449d89751dd226fa143c35512c9042650389b303d61fac4978c1b00b638bc1858311050e0e4c780408580be021401483c31789021602f800d001600244a8899f140e26cc35f87eb13b2270c77389a30afa3b3445d893f0b2e26344c2801d010a04244e540858a2600a450389b30c9a186c2af856108520cac698869c80bf0034005800912a202144cf899b0e3e017c02e800d001600241cc8bf9901625a24cdca0713662f240b0c38705d2260a042c009001a002c4938a071366254435f8ecd179200a402f899b07420f0c04283bf13960b743f581eb17f22e1449a893713862f0c45f83551dce257c4d18969018626bc18581611ded2fe60058009001a1ff44a88ecd179200a438f8f0706aa3b9c4af89a30186325c4bb88170ebe1d9c4d78bf9137d325e27d8a07136607ac3f5864d131a0074497890318362464717852d0616128420785c907223b924cdc0090d3201744cd8153192e0034005800912a2281c4d98f0b1766016a64bc00900ba1a644cd8153001a002c4938a0713663b34014871f0fd63c2c45e8bc313860d54773895f1346030c27d852d192e25a2785c00d001600244a88ecd1792281c4d9802902ca07ac78383551dce257c4d180c30616) (q (ReplayFast.packedGroup 6 0x3bb63ba8eec99db087c19b44c799da131c0ba84b500d13ede2de85bb028e121403448938426224c0f74e11872a1f94405828f02ca02cc1c049cd8fc21c744e68e109f6b146428d895c9f670f8c60e830c9f630d541a980489f5f15cc5dc4d49872a35227d6c6eb0b120d4c3fb4fab900620045494fa98b12304a7d3c1f30d2532ee3b78cbb18ed3e964ec87eb0c9a2fca138c27100213e8e3cb88249f431b2461145358fc21a5421285351f3f203c7cec3971f370e540344f99901a20241cb8b329f2f11cc5a14f9582a601a40cd83951dc709a41bd42b181923b8a02bc0570561305602b8c1497f3015c5fc400980ae00225a3c057168d2cce02b8b329657015c5954a0780ae281a0e0c0570381279e02b89e68557015c15549cb80ae272a494c0571251345e02b8d16937f015c4df474980ae1d22008c0570021003e02b800e8027015c009499780ae265a3a3c0570e8d343602b8d0c9327015c4c9473780ae1cda670c05719c1263602b898c8eb7015c3ad498580ae261248fc057123d2de602b8b788a53015c294404980ae0122388c0570e2101a602b80688a3b015c28e43d980ae0f620b2c38106f6066c0b24f93887a1ada7c8c0571386003c0098011007e1ada2ecc7350e31175602b85d90baa01a27c7c3511ba13e361a5883c9c57015c0098e2a9f17209478a833a9f13015c4cb87589f0f0ebc5854f85875e0c72229c61117de208c16383cd1e7a06542b284530c8d3e0e02b86d308d211942ca80489f03015c28e87169eff015c1cb839506d601a448f84850b7d38b602b80131c593c6e02b83370d6a3c6c3594f3989b6144c2e18bad0b7605b479c4f7d814603ea39cc1a30e710f5e1a0820b0d7e19343f581eb0d0224b449b8b31114a22fc18d823b07ae0c327bdc7e30d6a280c7bcc2c504513dde02b85df0bc601a27bac82b075e20727b9c51b1ee314644b44f6f96221ff456b42778e361c5416082769edb015c008800f002624aa7b5c7150e3219bc15f82769ed3015c3a2875513cd3d9e02b84231c461a3c34989ef096e0a640344e3f8fc61f840d08e3e9ecb135c1ff848e9ec7015c24280690ba6050c2de4f618daa1aca5ccc6d717313d7e07b833a9ebb07cc6bc4f5b802e03f27acc79710513d5e2bb86429e73066479c4f5582de06d27a9c6c90d65224e449888c9ea3067c05a424b80ae092c0244d4f86ae353a191c3b905de0c8a7a7c09d02793d362bc855e9e97089c3594f4987723d1e48c8f4592ee207a7a1c76f1d493d06254849098e70cfc6394f3f952e07ac52f4f3d833e0f3279dc0630be13ce605581509e6f015c4138f1b1045166e02b800f0b353cd63268f3499a719346694f358d3a1afc799c6bd14dd093e165824e9e6312942e185bb02da12bc2f844a5899e12941714f2f873a170c2dd816d096617c270cce1917a93cb610d8332837306dc0dc816f008e04a2795cd35008e06dc0b781289e530d4c1c181d704553c8e1e48f229e4f188c792c79110453c8e3c988249e430b1c3ce401d85ce13e406e80c30ad60d0c5b188c31192240c43b88b10a5a171400e4edf9dbe2d8a78fc0570022004c00789689e3b11ac23684ad084d3c6e0cf87109e330d244c14f17808e095278ac2c513853c4e07c85609387015c4e148ed8fd623b270fc8051c3d058e360816282ff1fac0bf4e958466042273bc7211d2934c61a38d3099230b9c6484cd586863352654c7291951180e3f586028f37015c0b480688f331e64041879a91db14044764e1f89f6387a460c7eb118105fe1a48e768213204c0bf402380460422756c0371d593a564158e949b6f1fec6db4ddb806a376a484c7ed12113a8e3f68ea299230d0c6484a2b936a28aa6c2c35d1b09319e3278c6690931fb44244d6d8ffe35b20b0c34902c1079e1a481e698cb1fac632467f8d8619fa654c7eb19512eee3f58bba9bbf20046ef4d7589c235d263ec65518f9266e3f0899a9e231dbc664400b8fd6002a1ddc7fd077537b63f68dec9aef19ac6bb4ce58ffe33924ecc7eb13b131763378c5c9d0715bc7414dfb85f237ea708c2bd1c21095e0e88256935702ac4d548a98cce22a2787c0570022003c009895c9847308c78649a38156268a786c057001e004c00889ae9843015c61049c38022270a485c1f90d2921e643c890a9e170d547354a2d867e28b2783c3af04162e32780c2ff0fcd3bee17c83c306653bde00a80ce9dd3030c1a1830e9dcf0ebc5c64ee583b208a25c9cb9308cd3b8e2c5853e9daf09d438b4bad8a262eb2769c21706653b3600a80d298f30e8c63c4ecb85ce0c7a44ac89504213aee00b80ce9d67193434f4eb183fe077a757c2f91a493aa639688509d4b0d141d7864d0d7e082c34f8941127e232c4bd8ed50fae205a6acc7631ab2347274fc73510113a063d08716969b0b3c5a64e058d8e1fca6e0c3d51b33075c1c14d7d8a321f9a266c0db0c021552265c4cd0995122628d8488831f0ecc0c74d71898213343d54d31875e2d8a68ac48d0b752c563658b149a17100c22342458676091419a4d098b2a162406a4c7b87fa109a51bc14f0b81289664f881680af28dc02b8a24946f31ec51b4cff9232230c5b14cf98a02366c72f4cdf9a7208a2056c0af015a1f9a64ec46d1d3e11ba64bc8990421321e3738c7186a61fca633c7210e01301e19b8c070669) (ReplayFast.packedGroup 6 0x41a61ca8397084201a2833d03d20cb327c7885063891241342dd5061801e136451bc51b146d417e5818a8b15f6373c539505d8fda2ad282dc5670abe16044d550598f3e3c326eaca9f1baa2c3a82bc1091541415655081091621414e54c8767153941465708add15be29fc81e8a66a097187c78f4991953e0ba41b0439b81960e6c14e8068800300044c84169a02205a281dc2e9070e0d8281bc7ed02b140b604183cc82d305a4286903b02de3f8c0a7904d0b760dac40783752056412c81b902d07a9413e3b7881ea06f0f1481b504b877e0f0c825850d161a1f9c1fe89b70ae626ca826cce307f201f2825c6091e3d41263f58af0a08f1864009800f1365411667185baa07f2c0c3b78afa9ffb02947fe503b82d23f8c0cd80a50a1a3ff20b4c80902d13dc64d989b682d340ec0b4839d200205bc81f8f7107a93bbe36a8eeea087003c00d4f71961a3dc41ce90012086004c3048ae4a0871b4c3388cd10a3625a2820c3750fcd3dc61ce84891ee216ea81fc39d200240de81b8f1ea07b082c344503b82d20e740b7901d0b82053c1ba902da05a01ea81cc33f151140b61fe87e682d305bc0b48809073a40041e9839d206e27ac81650378c3e40d62dd902f8a32146c03e502d88fa3c7a4f5c013001e27ac2135025850e203a0b4c80902d13fa67f487ff0ff62a6a7f4caa310062c120b4c16f204a3fa2052c0a502d13fa61ce901d0b7640b480285f30742102c35d8b0d0da63fc4588902f20663fa2816d0330792186c58686d30dd640b2819caa110062c0a816d00515422c0c55a8afb16122a2c5398ac705de13e40b150258dca2c3280ec5190a3601ea7f4c8191ad325e4498895da03a2bc20b7c16f12ba40ac0088d69205a40947f4502d8cca1a2c8114fe99ad205bc4ae902b00220f147f1836b101e143467185bb0be60bfc1df83a108163fa45b9902d0dca40c6588902f90562c22816cff120161aec7f986e715e22c445818b0910321c843f58c429fd335a44ae8fe91fc535a60b7895d205635a4008502b8346066c62f502986561fd2813c7eb0d01406e80d8af09ad335a4812c66f201135a603f895d0a1a00547f181691ff925760b78d6912ba19943459017204600440a681a30b7e338c13a87170d921b6c3d0502385fe0b0c810c26f03bd405e1e283c7002125766b482ff02de00642058427073a019403384ad18ba116c22e895d03460044610826f078a405c37586e5203e4064758501fa00a39de5888af1160629cc73b8b08a03b19ec80dcb030e422c2280bc1a300220efc1e2826f184217cc17f8015161a034c80c81df03fe092480b810102522acc5878ac51512295c27c82e71961405e2899016a0331f8480bc80f06d617024aec95d0c7e2b9280aca6915d22bac5408f11193e373a809caf71cee2bd27ffcaaf14f22aac5588aad14c21d8c7524d69803200547ff87e10d0e109c1ce80651ad216ea7ffcfff20231b7c7f5500f8ffe2a82806cde5102d402616382bf0e2d3ffe0b78019084e0e740328fff00ce4022805ce291621402640481ff200f1bac586500595e21fa455a500399120bbc53f4fff9ffe40060d1819b0b7d3ffe00a80111842054415f85c10fca077a0eac3cb079200420b7c1d502de116c040850d002a2e7c29f816982d205427fec45b0a7d3fbe0ec87e682df3fbc332868b1cce3faa095c129025605bc0694ffb8caa1a7a7fccab109f22b0a7fbcaaf0caa2ab27face6716193fbe0ea80830102006400a8427073a01940a883d308fb187c2df41d583aa1b9423e4fed83d629b2714c7fb160511f67f6847c88ff38a4580447d83aa1b940ea86db03aa00642138067095a1ba423e84e101060b743e341d585fe3fac23f850d173e0dac0a383770dd6107c03481d51fdd3fce5788afb14e62a2c1ebc2e707ad3fbe04182e1053911fe7f586df08fd2d2e5858af719762bfa117c22f03bd11fe7f5847f0032109c1ce84ad089a1b4c7f7860916953fc66738aeb0caa2ba27f7cc5d0f32138a7f6cfe9173d310e621867a9fd72024586447d88fa2c327f4c36b10222c3223fc61f08fa2c3436f861f1fd2143423f85ba9fd3006430f847d161a0f0c17f8083084e0e7403385bb0b7e1b4c37587e106ee08bc7584f9f95762aa42b58a4c88fb257423e8f9e92bb16fc1b5880e91530e5c034410f821e1d9c3b188a912b92c86590831a9c57003c7154fe7833e06641c14d15833202ac080423d83d60d2411e43b78a3234521dac3b5076e2c7a7f2c6130c1e258e00889629c33195470c4b3b8fd22cea7f1c50d173e338c2e04fe18bae143449488090e762ccc0b58175173e170467185429fbf1f1c3e082b505121b7416e4fdd8b063f5a7edc65f0d961aca6d7c1351b5d3f6616182289f43197c7d04fd78cbe1b247b34f5f8c061c847444739833a0be41c18739051a09e2113c2fd001e089c7af4fd5807a0cea7e9c2fb00f13f46079857b0aca2fbc41183cb0e213f3e3c4882493df0f241e58012819f15044f780ce9f9b086c19c4bcb8dae2f2a7e5c61510453e4e3ca8f929f93110c01f4fc79e2a1ad258ac65f16293f1622186b89f870ae43e34963801e004c4b14fc18f1e1e342cd4fbf891a09da7dec171036925be009800f002225ba7ddc069084a14f27dcc66b0cd200ea7b1c43b0ac9224e3068f62837f06fc15482811125))))) (q (q (q (ReplayFast.packedGroup 6 0x146c3f287e11af225a286acb0b14ea2a34869c2e702c535e641388250c3e35e43ce50d183d629ca867c2e7169d433603d807d00f241627c3cf87150d432e1d78a82842b1f943f08214a19309d41c1501595020ebc80a4215802208548104f43957e298c5608f4314f5431e0a6860d0b7d431680e8278a043408400850c398ba01f4860c71521121e8285fc159213e428454b8a5f217b1d8c7af509ba13603f2315c0830c5542ee58890b995f62bc45848a73151642de3b38ea4a16b14348388fe319c642ce04080a4a1632a1457a8da714d932568448da5192942a634387e6976b42a485886d3176942c68548d171012202c627891f052e1a1c73350af8e1a1f9a5dad0ab2152412420586bb0dd62ed2856cae913b229aa5dacaa115f62bc4539864d03d62ed44ec50ab8dbe42a67368fea9b77211c6dd4d038416340a659ccb31201429e28986070b754296199811906750ce64e1859b0671428e28d9096a143042454e509f82122a6a84ec0ab0075382e7058aa2a13706840cc85be9c1b383455b4fdf9fbe1c5a6d2c48b1b4937ce1388df2998f05ac6635099891618242dd4df38e2e3c546f987a0a12f1f9419d89c3212600f25facaa915762fd45265095958a2acc2b58a56a1271f94110833aa1231f946bc901ca11f1eb4846c2d514d1422e1778a889aef3c346bb89ae8147028c01d50898e2a0b0438d4ce5a1121d9c5438ce51539422654c8ce51505421e10a81dea10b2b1c55a8bf514b1420e03f87a0a103052c03c4fd385fa3f4a83fc7eb15dd41f61d78a76a0f719bc1388716a0f319bc135871aa0ef158c3f380f70cde00ea838c5bb208e1702833c335066600ec110859aa08f06740525041993e207a784caa107722a2a734c45b08b218fa345ca9715363cfc327868086cf175c62742b1801e0542133c5cd189d05a60b484b304ce3c2428c83f907fa0ac473490470d163344820906706ce0f5282fd05f0ece1d8c57a505f95ee1dbc57f436785720d9a823cf090832099c78482b10a3239a41fe83f920e205a4259840b0dca1bac36986bb0a3241048338cd1208e401482f50758c12138a82fcb111fe209dc49d905ea08f33441ca83d5163a411c3f35067923e01a42e98ae4a08314648339040a0e70f041df8f1e9e1341c478486870d16399a1b3c3670fcd3c260b484b31cee109a58ec2bf05720a721bbc3bf05f23c22158c3fd07f2146438d9009163a0ddc2e181a3056141c60b48267161a41be601891ea0db19ec49789550f5a2c22833c3c50c3e004a820d0410b85412e136871a9cd3068c7344dfd9bfa2af2823c2ff03f540de5638a8b19aa2962815c61b1aa140a638b871b09161e8280cc19f0b35404e5878b0114e22be458390671511403e48f839512510d9e1b983670539401e2d4871509c21e82801d00f162105be28c8017091a05ba7facae710562b827e1caa3206e2ada7b5c5d300d13cf655a84f9158d354e54880dd1489099e133868b0d0e354c0b44e6d88ba2c326f9c1df00f5354e7338ff508bb174457142b189c2004a133c2b102d211742d482670346354c1e985d70346412a6a9c4b3189e31ec00c8d75002511761588169089a116c22c8fc30a1a14ec2eb85d5083211741e78e6d161a354c16383d29aa7354c6f98f1f2012099c03d9029200d39b6721819f033601e417e80b488bb05a41588fc30a76116422e845b089a175c8018f6b0dd6208c16383cd1e7a1fd40ca8e6ca00f1f8c2d880b4a0070f2c1e490030f223c7a801cd531e3d3f0e1ce8c4f002e14640b74f7d858e3f0a7b5c5d716190ac60b482b11cef175c2e68ae49cdb049c1ac416f82de170a734c0810336338c2e1432f858e208a158c16909660e742268c4f18f6005c28c845b02de0ac419785c29abb020c1e9432f9aba068c28c83d303461744041862f079e349419785629abb146400c80170c3e27bc65f495d94d6404c57442b182d2313c259844d073a102c22c8c7b0562401458686e50dd639da158d033200a005c0b785190d76170c0d188210c36187c3058c21002627bc35c82b91fe21f1c80d8aa115e22ad456384f9200509de497895c82df05b40cd815082d305a413b82b10d0e05bc7198395072e0da403484a70e3505be0b482b10d0e402413b816f1aba068c830841b12d1357613b816902de0edc62fc48912d10ac613b8d5d0a1a0ac44078395072e0dac734806885633574815827718be0ac4830816f1ed50ac662f8d5d2056143413b816902de020c1e283bf200e116c2268459056214fc7be80cb171e39b262fcd5d205609dc0b4816f076e122462f807b00fa0dac4078f1e9abb09dc0b4816f073a400451b8d5d200e411c270801312d2406438d8369101d411e38a87190fc20ddc2e05007858e2c7403d4d5d8b7616fc3f083770e3509de0b482770d0e40240b78d5d034635d44048f1e9ffb144c8234d5d82d209dc343900902de0edc36f839b12ca146c6ae800e8737066c03c851b0b7909de404839b02de05a413b902b0a1a401c0078ffd173d401e0b7816904ee3dae20c8968873705bc0b482770a1a0b1c1338b1d090a01ec22d839b0a7d39b6712862e93d739b44bc439b85720afc404839b200e07ea13bc39d2002099c13b902f0b7635d42708c7b00ce3daa13bc39d13d6004c2e084270fc2019c13b4267858e099c7b5506b901e) (ReplayFast.packedGroup 6 0x439e2ed8808a02702043068404a01f1b8c586900f16660e5c0a386db0e76417c38f86bb15f22c043fd865520260be41c0837d04b20e843818f1121c725244bd50139af2404a86fc74520d940a606c8eac81d703ac01d4d718cae1a72264cd710992255c5d58c7c830726ec0c18221205111562b384550ac1044e0c681128307075c4dd41138306044a86ccb0915f62a2c3b38f749f0f206440a8f870ece432a6bccd79161d43062488a36a17f051c1cf5061a0c21222855c61f16dd42861ba84870b85403e586900f101141b62e88808a09b0f041df8010a04b082c6e782e716923b527fdc2ff07060b240a680109ee31234204871509be43027b5cc5d04ea077c2458717058a1e8279dc5190b7a16ec0a3848100d13a8e0a784891d320df42e185d512ba05e425485f096472c8c03e445f8c8a117c3214e6d8fca0e0a62dc2f918b534f68048d3c92bb173c7b545b78b9a14f22d4c4870025138e0338f3a88b70a5c1cf439d8cc6199401d42cb95f231f4580427782d21b4c73642678a32004c0a685c282d3099c0b4882704ee116c13385a90b6e12cc85584270a321bac372839d0b8617442ee801718f63fd41658151010243047f6445b8b6e117413b42cb8b6e41bc13bc5b7096616a485584270a32099c0b482771db23cba13bc2770b5216dc25990ab084e146400b845b08b20e741338f2f0b86174c0a881910c8d09de2d485b7096642ac58686eb0dca4014213851908b231ec1ce844d04ce05a420586bb1e5e170c2e9814d00d2412c3cc84e3002609943cc901b1fe240c4588827720be257449d89550d3e080416482cb20da1eb45764e778752382a6b4ca63157e2b0453d820b1ff51a1e3f285af1d3116ae01f803b0ac9169e2e186871d320c04826426784ce186c2db84b31cda16a42d585a702d2102c1338ed90c3e18848718c7b084e116c00b801900262b9448f880b0fce1fd45b08aa9070a32fc172833d06aa336e55d8ea31499099e2db8e6d0dca099c7fa85d1206116a673b85b68a730a3438d42679cda16dc2d585a90b4e12cc0b490d904ce181c30d86190c3a14e422d844d0dbe1bac369856318f6166c8608fed15ca2d8448f4bb595621fb4850468b94de2bdc543820b169514e6133861b0c0e16dc2d585a702d214e42ea8419176a3a6434383011ee1099e86c8e6d0b6e169c2e2816908161aec1338ed91ad2247c2eb880b104a0e141ca828d0ebe2ed459c801700320ff481287e7197e0b9436f845b0dd61fd4682833d1f3e336c677868a99b72b045618abd14c62afc39089828d173fc457090bf192613e4480890716ca1a2c66d880310cd336e66d8aeaa17f29845578f5f155535a613381691db22b92133d0d91cda16dc133891f0ba2175c6b4862b07fa438c37586d3200e300c7f6cfc319de42fa66dcfed19b5099e1338ae49ad316dc2d5816921bd099e87190d91cda16dc2d485f308161aec13385cd07fa3fac80290890da635a2871c6df1cd9437e5da86871d320c044db50d98dca39b2857c2c1057a1ae2812c61f0c423e8c0094b61872a2d82736ce6d0b6d1a1e17f8269070516de2db80170a320fe41fe90250d0d42a61aa909aa04b203c2e08e3d0fce0dbc143501f89c21e7a7f5c6090c1a004a343c68715c936965588ac3150e324452a46878b6e0fe41fe868702d236947f584190dd63b64205841b203d3fae3728da49f6b0b9c4c14da58b6e0fe428c80171b4a2c342e08e3d20493e6e1d18a969dc72c3c740c82b160d36962db84171b4937ce0f58a609b4b16dc1fc85190b82051c5868f9b101d20a640c882914323e1a6bcc3af1511317e26984e10f8d20a64c48a848d0f146471e8da52112004a2dbcfeb1af22ed40b4840b0b6e317c41484890b7616f483190df16da338c1b88b73072a0a5c0418687073a116c375853f045e2d540ed8df28d0f1a1c370822e905320245da8c5f1af216dc6d485c106de051c51b8feb02d220a45b990a90fce076c7408d5f084d3a06205845b0dd614fc5aa8df3a14a3fca6b4d00b1fe22c4482f8d69102908be668822e98bf16dc6bc8bb502d2203c62f906321be0bfc7714c5f90520bfc1bd81dd0fcd20a66d490e88b6f3fac6bc8bb502d216dc62f84890b7616f47db90d916da053414b8df3215e20a26f9c6e509162ed44b4866f1f6a37ca62fc80902d22ed48738c5f0b6e438c0b48bb521ce43a40b48bb521ce3fac6bc84d90e261b4c74087e698bf1b947f545b7976a05a4694880f0b6e317a871d0e312d116de0b48bb51a5243a42db837d060225a2874ca3712d1439e62e85b721911c4e3f185b70e2534a617f8d289d030c041b6807b1d0143961b8871aa1930bfc86450e38c420c040a78ebd20c1092610b83330492077a870d05f1029437e2dd85bd094e051c03450dd875e2a1286dc14d070543666bc8bb51f6e0e5440750d786021f9a69bca190ec634da810c4dd09c21ae2808c66b1e013ed6335902104460042734c2ff219935e65da816908161f843f2850d0a363fac3699011073a1bac6bc8c5d211200f401d895b00fa01e47da8951067639a26bcc8091af141d61738a870c062972734c3d7142135e65728d790a3640442868feb0da61b944b48799089a0e7422c87e5176a05a486390751e3e09bc1c185b51cd135e67f5850d20221bac372842700ce1b4c0b4880903fe)) (q (ReplayFast.packedGroup 6 0x7047fa41cd839a14aa6cac1670dca2a745858ab115da29bc7fc87ff0fd219346ca4c8da002323289ac57d0abd44ce56d8ae714ce42dc53f4bc595f6059c36f8bc4930f261c5c6512f8b36003c0954bc5a25e33c40b386eb15422bc45398a8b0682082c5e2913197ae2762897d12f02ce05a441186eb15422bc4539847902c21e4480d512f82ce1bac0b49031209241525dacbb5161544b65848767162144ae576876715e5420e0409082929b253452c475d896e1d72894cac31562242452a5127904e208c2438f20a24b417c3b08b04a24714342e685850a79410e0089042a2433cdc2af48df801e237a22ec5931a0905a6372816782d21174586816715c541e639d880888bb05a4586907908ba2c3288fc50d0bae272a873c74f21cd41e67f18ae28b5b247c2d6874320f144761db90810b7943fe40182e90fbe218c46a8949207614a409790fe849303141244ee181c202f4770511b91a20d8288ccdef1589445e3a881f50d29445657b8ff91ad62bfa889c4db092144465438d0314dd443e57a8a851a0629b2880cb33101e1a54879c2970731429e5608b6314a540b600c8663197d3f8e2e888231b4640b428d8c81104e0a1c7f18f20a05b17444e54fe389b616fa243c081205905460408017090e05442e14f8d82d601a20b3c5d108be208c3c8879302ce3d462df8f398e0e2022740c3a316c5128e24f84a29b770e8c5084da3810201fc3ce4d8f8b8641e48404d6b8caa248a665c4df1e7131fe0558ccb0b8612a42de49eb85162ce2294c6551ad5115622a882688f3209c163852888ab0b1c289847908aa1c4479c859a93a30cf419b494d956a30dc56342b1929a2be20c8c51b21e5059e0c8816705611ede5fc891f0e9a300a22ec16908ba1eda4a6cd031511248e401910091bf0044009895a912b0ac40098c7e8f6f208c3db88088b6f0f2441245519e6e1582294c3cb1e3d11e630d819f08a90fce1e2874900f50b2e30d8822855b14644e8416982d22c3a151c93f12b21da475982a30f59092605e8022848b363c23c4181830206b20b4c1691ea23a020b4cdbb15de1fac6dd8aef15c60fcc0b48b0d0ba2368c0b48a571566030c58685d11ea236ec1f982cb1a322c1c580872115f21d9c3268a3513fa270437682330d76165c1a58551158a425427c8fe316760e4c0d5840f0b6e0e846bc8245055a2252122c7e10fca146428d8965048a0924294909a8b6f237c78845518ff6429c4918471153e319c8718cb485971aec6dd8f510dda08cc5868169160e0fcc13b8ae314ae16dc55980c315f21d9c1a582cb153e0ba41c389eb19690b2e2e88b010ff62be43b382cb0a26181c49181470b790b2e52b85b71566030c2e88b010e421fec57c87670c9a28d44fe89c10b2e2b1484a84f91fc62cec1c9840f112a203c7ce84f1097211c4633894710ea2eac05f85510595225627c87fb197634dc6db8c9105460bac1768894855b0e4c27c834b16021fec57c8767146a27042f986010b7611c46338947129a241445c8bab18ca211c0ae8f8d05960ab469049238e42144c85386070aee11c42de8c67029a25140da895512461902883c64d220d443628e85dd22170f644065107970a008c33d4fe38186193427c8b3b08221d9c7f1890f127625542668d210f5a0a8c16988511f6e216a7f1c34b0186240c60d8c37010a172a6d1c5831d0a16dc71b8fe2855b0ab47564b938ffe368a0b4cae31ea22c1c1f98b010e422be482f8dbb0dda011c58686bb0b2205a465a8d2b1e222a7c2f983a11af20d4417c8b9306f6441c7ce4b938ff60964049897116d209344a38201175631da0b4c6bb02d1181610b824c87e72c346dd8f510dda08cc3778af9160e18141c2809f07b22e4a04fc7670c9a27f44e08a9f0ffe0ea41748cb512f225dc45c8bab1102233c690897507e626441af809f038a0aa441c8899115e08440c58a2c9727439c7ce4605961a181428e85dd101918164058b0c82d325e44bd8931175625640b443df819a3a120b4c7ab09ca1aec326876702d22e4a089c85110a60f7c4268605008a044a491c4e50f55172e02a89230b95442613a81dea20f173c278863e9ea33d445874ce199c22022882c2ff07013d466dd8af915de2c347a885f315c617448838a9f0ffe0ea474f8b010ede207c4bc88b913b21ba45384f51a20a2c3457185d110121efe3df8f511309441e2e88bf8a20b44145864dcf85ce1fec32681eb0682373c290893aa20b32045715103857e0df2880c2e910cd43fe23885be991b16ec64685be977b2ef402d50fd84ca0dea87dc01318e914864978c1b0a422462422c84521ad43e6286853c9a571fec69550f785d22a52769c2fb1da53efe00c866d1f7d3d460b886449d470c047518f51001d43d645c89d897e3144c0a783011d462fc41c1861d04e6003a3a4c66f05fe1d22879c3011d453ede3bb842f0d3938b6044808b07cd35260078e2c91533edc6a488a89f6f0df41bd81471f6d274633689d0a1e308243bc8eb28947128c33d4fb784da01a2350c037006a1a82507c91f1f6d16de28685830b6d05a635d840b141e05a21f7c4c507dd43be1c9830aa1db06440b381b4a1d713cc2bb863ea1d303dc21b803ea01f2bdc63b8afe9b772c3c5868dbb15c6437c7404dbb8db6403c57c8b070ece1b8c5388a9f160e32d41d48dbb12fd) (q (ReplayFast.packedGroup 6 0x61a7f6c349228136264008d88845f2dcc1174fe58fd6441a290c7eb0a413f7e7fa8fec88a715dc2294829902620a2751c14f1d4535663fd8d58930f0cfc4c34e098fda38225facf9f17e93f4682e90849f2b19847ef41559f2a0552155c58505552606217898094f31ffc53c4edf8fda3b7a151c6bd05453e261a490249cd31f8c7344cb189f232c239cc07f0e710b363f682cc964740bc5914f7b8d7e43c229dc53b21690e6e0d1839a9ebb14648514f5380323dea639c2e718e5371e4df8dc6871f1fb41c743df8b0e0f7a1f9c79307e53d4634c9124898f0a6c2634c858cd63212749c65f1ea539de3088fd09c2712dc7c44def8cca3d726f5c35d1ced365630391469b1f199488b44998bae43e21f7c49907dd331e3f09090941718447f2436f86de331a2adc55b14150a9e1fc82a680af0a6c02b4bfd90061ffc5808bfd161d323639d8e1298eb1da431b869e974301d457141c18e8a20220b3cb0d00eb059c7788ba1229207040b38075187b1cec330868f02df10844f34075987a05bc03a8add1fea2b8456d8cef152a1d9c3268aa9080f1ffc1748406987b05bc5734a79875232d46f5903a948f25dc4f7c7ed1725272e5528a471d0229e23bfc4ab0ead11862be856121d2157a203ccb51bde2aea0e0c16f00ea45240b3823103821fcc7fa8353080d11567fa8407952a101c0ac42318ba23204404829b1a0e36541cc41c1a292059c0e08809139620343f08513070a1fcc11890e7166605ac202902f1c1e33c419e835903e62aa4349840b19b508c68a48809101a0a6c03a8d070ead07060b78fe900ea45240b385c50bb617741188b3313ce192c3f8857d0b2a0704203c7ed155108c603a816f02ce08c47fa914d1fd90a1e7ff8ab6846317146778ff102de3fa403a8167174207067fa8cf11f3e2a545548e77157613e448c886712ee2404806852d0186296a03ad14902ce01d439a8e9f101617142e88385145207046cf87f3067a2a5417484548383201c74f87351016247c14987c30efe1f2c14b87f30fe20d642308251046216b43378fee80eb452403a85d119022024683898502e205ac32284ef080901d68a481670fe207045148074838324a43a28809080e247a03ac16f2292059c0e087f3067a367c14385c50bb6177448f898510160e1414987c31aae1e8c03a807f058e0b1407e833b05ca11520e0c1670382201e2ca87f0838328a48a48cf102de059c54a8e7703821c3649487451012247c3f8840785260a5c3e5845719ed0a1e40489cb101a26143a5851902d61fcc21385bf080a30f426b84cf049611a20e0caa91a6613e455d416fa292208c41382c702de0f2c0e08c750f221744640800f050e3d420e0d149104e208c0b783cb0e22059c3f98fb10fe2101c2be8fe31e421354234840b0e1a24a487381c1100e17144f3864b15762a543f8856915522b7c27c880305d21fb40e6470d9046136c64685dd226d05be8a481670fe215f44118827058e0e844f783cd03363d442ed85dd123e17440b78a070a3a0e141468d8f0e1a279c2ca8cef19e22aec5548e9314fd27be8938407a292208c41382c702ce28a45fe90ab13de0f3420381950ba208e440449ef8fe60cf46cf89ef079607544b7895f001e3db4787800d12da13e40618961070e19543f6915b861e32fe49188b4880f45245fe8a2902ce1fc43f9833d1046209c16383a1079a066c20387e109ee165465f4d3399de3fc46998a7914862a141c38f689a6733bc7f88d331fe20e1c7498387158229247b4c923116a0b32749cedf149934ce5528a471a662aba65fccf11ed23fc46778cbf152934ce66a88031d5532fe53f8cbf063a230c48c880315bd32fe65f8a4d070e3b7c55d4cbf9a662a92203d0ab17fa272c2e18e930bb601d42488019080e32fa8acc4ab0d1d127e24f85ca9dbf030c1a18ede9a9f16546a751578caa219a8a4d14915c945562c987bea2a70784516515185221f2a8a7c8c7114208ea12bd08904ae1c6a8a6c3570fe531d663a8822a05b0d5c7354e938b7a170c25484911d2640b28a5c1670fe145260b38ef0a28f144c2bc85611e6e3d32740c2ef068e3a028a2c59514a1450e1778eab1a0537be6f78978a27b0bbc48c88c31a612f1627c8d6d172625da3dfc3570fed07f600c81fc82d312dc25787ca82cf059c5e28d1702d107068738929104e208c4e588090a321cec59991131e4205ac23e416982ce1b7c5e281c102d21744640880905361efc1cc8fe302d63d420b4c1670dd605a222acaa9157624245264169838205a489e882308aa44fc678875f15522b746778adb152a299c55d8a7f0c9a2df44ec84f917e53d467a88822a283369c16a8a8103d63eca6c7cd8f0fc21c6a89fca6f153a2bdc5769131222144f60e08bc502ce208c0b48455104e219463a8f2109b632342e291291e332b7c56e8a9505d20e1c56d8a670e423c62894ca6f153a0e1c1a482e9225144ee54b8a5f1ebe2a6a89ccabd14c63d7c560407580ea3a4a63ac82707960b1c3c889ef18e944de627851902a13a4e00b851b2226170a646c827101234646464d9582d605c420285bf099e19120e0c1670dbe070222fc38716fd07060b386eb03822f146ca85d11902117c74988089b2b2b6c3d287eb176b3fd40ac8a948383059c375816703821b9457b41c182ce2f146ca86e5176a) (ReplayFast.packedGroup 6 0xf247e7470d8d7a347449c8840813f101c04f870d0c162a7c5598ac509f21fb457c85f31396193432a8aef1602242458649cb961e0ea43ff8b9312ee35b440f8b0d10561dbc2e88b071d3e2c023dfc3511f991c365718407813e101c3df870d1532193432a8a9715362a84484c5d120f11c363ed87cf0c1617cc48485d1190220241c2829b073205c438689cb15ee2ab457e882b1ada04244bc88b9059a268452849cb8fb61f3c326865513962922386c70d1d3e3fc24e5c9cb0b1e36445ca912b15da31844158979021222e44d08bfc94933fdc39d8aaa93972bcc39d8b0492132bec2f9860b156a1f3c304860d139640c458881090dd6163c3fc89a106a624224e5c6550c96272c5248733160529262c786e50ff213cc60b87cb0d220044148824703f1272e3268af08f7f027c203860b0be6272c5568abf15322bf43f684f905d21ffc5c9886712ee22d41748aad070e35b4166882b14a22bdc57d85930e1a42b437387be9397027c203860b0c1218342f989cb15223db414f8a8f15421744404880d05360e640ab81710e3e1fb45518a13133a276c2c78d910c922a74272882b0ece29247f4873b152e1af43d5895712a624c45d58baf0cf640f47db810b17d9292640a897b12b22d5c3d549cb813e101c30585f3178a1744404880d05360e141cc817102ea369c4e587ed05d2163c6d28d331c1a13e47fc87671056318408489791a9e22e41668a489b4b1c7c3ff8fe90e762bcc0b08bd314e934ce2c789cb0fda0ba443387df123222d446589771b4a34cc704845d1bd636ec8884e0985d21fc436f8ba117f934ce1748d3314ea11746818a8c9b4b0ba46a78bcf1a6637ac6d28dbb8ece207a4e5cab715621ffc1d48767103e25e44bf88c5108e39645308d4f179e272a6d3c5d1101a202414d839902e236462c78e9c978b027c203860b0be6417455a8ac709f22f148188d9116222bc43ff83a9172625dc40f875f207e13cc7ca4d9189f20ba46c88b110ffe219c45a89d9134229ca6c8c4f905d22c4452c83870ffe2fcc1664d33859a296a60bc6e509e6305a5fec2cd149d101e04f840715ba19543268bfd152e2a6c36f8c3d15412ff65fe87cf1a6619543268ae51fea056456d86e1187a2b7a699c64d15ca1c3456d4bfd8c42187c572864b0c9a195487d8adb15be1cec3c99009104924265638a5915160e1c6484407880e2b72448cc3714b5101e54a84071c1e219456d8a7f1342299c4ec8bd71a05101e55d809f0be62244554840715ca3fd448486210c3e34cc494838509f23fd43f682e91b76293487d8f2317fa0b32699ca4d21f634cc7918bcf1e3124261c38da5179e3ba46c8440791222aa448487ed15ce2b843b384069213027c4488aa90c3e18844848e0f10ca0e1c3f68e0913423da46d38a669ed30e1c1748a11150229747f6816107421c844128793216138264d0913e9213027c310861f155217cc5728e0912520e1455d84f91c121fb41748a4d06960b3448488b50b8a248c404873b15bd3ba63f682e914aa44a416685c5116a202439d91149c132aec6dd8bcf15b613e43f68ba1116a248c56f8f2321f536465768a6f225236440b04a43867e0d2c5214dbb949a34ce1c38c9114fd307660e89d891232a5455488910b962aec57284f90fda0ba41c38a4d06960b3448488b50b8a248c4338e9f0ffe2c12448c5cb013e2aa45728abb0c42187c372838709f20ba43f9833d11220d646998e9f1e461714484895e9a670e1c38687ed05d234cc5278f6915d534ce3f68ba117fb22d44918ade91231c3464388911a660e847e78dba978b1fb45638bc516212e861c382e9059a276452048919d3e1cd43be891f05b61f0a386c6d90e19201e373914c8b971b9440344a389620b8a0b3c7ed1dd102fe4a48862813f2e8403a8af902ce174404f864d0caa128c577409f9742059c2e88075158a2acc04f80bf15de437c4048b070e7620ac7f18b0e817f174454f838705d213e43f68891160e2ff44158b01161e267c3c987911c5643a452b82cd116a2cc47408cf51511027e5d081670ba201d454f82e9158a2acc27c87ed013e2bbc86f80bf094741e458040bf960e2a7c57c86ef10061d847f18881161e25e465a409f9742059c2e88075153e0e1c1748ac5156613e43f68af9146a27042cb867311222c1c5898bfd1602027c587899f0ebe1e4c3c88e2b02fa42d40de90e914ae425406182cd069622ec45e8c1b1c122d9449f887711b6128c81e869d18ea172c81480bea1d316440d88642a16b0edc4b2851b2239027e5838a9f070e3a5404f4bfd960e174454f8af90dde1c847f190ff07522c3a448c5d1070e0ba427c87ed17fa219c45a84f3059a18fc2c88a5686271fb4428883b105e224405e830f0626428e1a481eea1230e9c81d5085818a14b281ec72d03da2e120c3c4fb030d3fb61c38fec845f0bfc1174ffd8ffe44f2770c7ed1dc1373e3f68dce803b1fb400e4d598e4235627cac7331f29055600a815499f31ff467c4edf85ce3b7a734c3011cd13fbe30e8ffc8e73068c39c4cbb8ff632ea72cc82b1cb13f86360903c9ceb1fb473a4f518f4a3d42263c057098d26fe7f089be85971e2c16586671d8630a441186251fdd40963c588230c16199c30a882503463fbe61086b91e1a0afc38e900909563d92590c31d01c6038459041878042)))) (q (q (ReplayFast.packedGroup 6 0x2b1c55a8f3b9dbe2962132c48904de099479d807a9ebb156c7ae505d83220e7407e8f5ca07f19841368b2b0e3540ae45a8a2c91c7238c4065029a1aa2c120b3c2e702cd405617c8c171c8225a40a781910b86122c8394fd5a0be205a6e7c7e520ce425c1aa89a2873b3db417c8cd10cc60e747ea4d918d260a643474be3a0be2f8a6bec30109052fb65f6814d0322432403c4bed80fe02046be40ef829a01fc17c83c119360e0c74c819106fa03bc4ae909b17da404c032839e8aa317446408d91072e3e742588b750c8a18fc86385930369027e04f85130806186c2be855120552d0e35f8dce937326e44fa8a2f168540264d889ed144e2d0a7ffc4b70eb13fe601f803b0acd3fde2058ff29e330d0c4244dd181e60d5478c8dd086730f4c19c4f71952a29fc6818a669edb19947804f41a2060e02783cafb14e63c1c5454f338ac2157c0768437073a3c044d94ee98f961f0415d82dc8807027c51484029d13144c82d85c29c830bfc72044558a26157c2b08f6d08763cca201c45508063ba46d5809e895b11b423584ad05c5393e5408d0314d1339652f8a971d4a29da201c455080601d42f98ff5013e33c475a8ae719ca36164bc88b91a472a545548a4d070e0b32672cce51b0a41f440e483f86ae20fa22ac40308aa187404f4403813e15f420140d582ee035264ac3531a45100e2018c951fea3a245ca8bd31c9d3cce4d58f2b8b863d042de4e89992a100c7fa809f172a18747f7905f15b61c365818b091ebe29ca30ec353176d100e64a809f0a262c6c422857d192a2c6c04f85130e1a100c79585f30c3a03ec2b184291d111a2e3458af49d133fd45738e8912f22eac56d8add12ea2b82795c5130ac23db44d580fb0b8616f40408f4088071c3458d8c950f32027c28982f919a231042018f2b077e3ccc2ae8f709fdf2bf48048af29ee3027c30c80490a2633446c884a308ce12d463d4f339336076c19d43fd88d60ff478e4f2d9ebe29aa6a8cae919762baa201c51319a20be46a884031366076c0ee843b209a3fec1bd829305413cae30c861d00223fba75ec2f9077e3cb270ed06518f91c3658d8c951fea027c3868ab71c3a3ad47ff4e1d9ee2387407983550c3a3caa386cc9516363fc47fa809f0a263fdc7b88ebd1ff23ccc57e8b0b151a29d45828f510e193cce2f98f710047417c75e9007067e3af482f90071d1225ec4ac901500461a2c7528f328d172bdc53587211a39008e75e905f200e1fa47f88e8912ee40543fd857512fe211c1d78e2d12f625644bc88b912621a2c3908d1d0cfa34ec1738de713a6008a80acaf51d4a29b27fccff915fa40265858a75160a3d447af4ff9a0be3fe4803ca85150e3d7c52e4ff9875e157c2b0842901ae31b482f88c7118a24fc4bc8f3519922bd27fbceb5013d31b619f8c6c9d133a248658e891a5643727f6caf714de3e2457f4fcd8bba247c5998f9583ee1a427b6c5130abe15841ff89ab0b853dae14b81fe830709d40c18c5d0e2e369c24582c70f413bae14c81fe982303cc6084c959dd63fd404f8f6d1e522bc457d8b09217629cc89682450e3e3254336866f1f29325617c809f192a3e5413a8f6b18ba1c5c0ff848b0f420a5c69e4f958afa144c4b484611fde0efc5f84f7185f2387407983551ba218648268c069edb027c7b4c57d17a53ca68868d909e33308419b4efd807600f419b4eeb813e19847578e0f0afa3be2089c113209532866508816994f329c78f4e4f962240fc7274ee99fea2b748998ae09d7b2ba45768af314d21b0480a4e89a0be2072727cafb15e22c445398ea51515325628c848d192a3dc484490071e5d382603280630eb1044e2d8837e813f044c04f8b1b15c933664e180130b36284462d8cd89be33a6413c4dbb87560b3c1f34da785f20cca6d2cf0b151535c67858a8c9a9f26845264c8b885a35c2524c6d914912f561d58eac965b18841e38826963724a4471d0e71f39104e1ab8b1a82272b6c55d8add08262aa427c8d4f02263fd4677809f0d7a05044d689e914462b9c3b388e314ce0b54122872b0e5a2f544ab89790f66042c8068efd09ce0ec45964bd583d60d243268931113e22e44408c651c5e08fc176840f105e214477590ee91c705044718979201a0ebc472cbcf14fd238e375823313d226b40a0864d09f221d45d5888118ca25d469082ed05ce10b4100882f14fe212c1a988e3008a1fdc06b85690b2a2934061834b0221238e17c8c8a8827353c57040278ece0914396872b05aa0d2435e864d1262227c5d59027004e25d47db820507da104c47188e510b620bc02a83b305da0e4c7d942459d12016a089cadb15ca027c6c8910d0e3e353c2cb8aa91fe2204c6778add157605044d689e915c227fc56f86bd09f2044c53382d50c062d3c496892f05d60bb45c3894312aa2f5429487af085e10b424b824482272aec27c86bd144626b411986eb179e26843f98a7f149a3e7c19e82e701ba219c48c8c891c3224b445a8871121e1044217903d1bce044c6f84d91a0de20221f9c3f30602053c75e4d7d891a099a1f9c79304e60fcc336848d0e391d76271875c9a9f027c699c7b715c9326e17c83351e520cea630c819102a0e843af8748982f19b46be4bed891a09d403c4bc58b1e2c6a528c7b30e56139a524c6611c9d1c36390870c9267326c4998e809397) (ReplayFast.packedGroup 6 0x64404f802304ca1d7436983670e9210e473490cd0fce2db42d78ef50f3d0d9e0c88bed134e004c008803f06cd09961568191004611543698749087239a486687e716da1e7c6638e6d04ca051c22d837a8e931ad435882c50f3d11560c8802317da0edc3698367007e1d243c7801086cf3f1c6bb42ad813e008c22a82ad0cd219ac3338b610bb60d9c1718379007e3e0a5b0c0230cce19ac33487e1091216ec831803f094a3e0a156c45500460ab448f81130d0e33443f38e690da610e47a945b1923e1a1c08984090b622d84609c79f1ddd2fc670a8ae691530ebc65042ad88aa027c011848911521b4c15687e50a3243345b6879f04ca331c1bd839503fd2db6359822303ae436c7c84455813e008c36a84550fc219a43358667129a176c1b38a0f85c60de401f803908d1253624485bb20c600fc01c84a508d1115601186d508aa247c34387e7022639a421c894d0d6a087413341138bb63e7448f85dd0a3a09b4089445580462f1436a848911520ab43f28519219a0864359879f04ca0aec1bd8455070a2aa45738abb14fe29341d78ede855b1f9c2dd85bd055a39a2454ca0f0fca22a43a08485101e43942df4a0f8fce283c5b68be38e86203a5e2c3531ac5253648f83ff0b621ac45b0879e80ef147403b42ad87fe053410ac6b51e2a1ac204fc0230cbe1b1c04f85131d5e3db43f383011ff23f2435a86b11d123d4c10e84db091a1e7a04fc0230d8e197c04f81910fe608541e8843d1c1e426c59b822506b1085601186c7013e1fcc707821506b20644363865f20ba2efc03f8bed0f3d085604f802303221b1c32f821509c635841568fff0d221a3c0f9841b21990ab60c88bed1a523c7c03d843908360ab210ac19100461b1c32f894d00ea053478f8215043a3db42dd86b507fe01ea4a6c19117da0edc78f8def00f5027e01186c70cbe027c040808307a2238c21e8fa109aa25342538f830912108484d8f9d1a71253632f8fcd043240d2471c4db09ae1ac2253c5db123e3e743438cd119bd027e0118f290d8e197c04f891f1b221a1c20d8e690fcd027e03a8147166641ac34740758b7e101425391588047008c04f860b00ea3b641e388230e2215442c787f10fea1b7c372877f09d61e4431f86470ea6174c13b81b5024a119a3bfc3c70dcf0f1478f44558dd60d5c78b44078dce4552051c3531d79008e0118a29013e008c30380750aa2144c2bc85611e9a40c42038ab5087610dc0518799108a00fc17f87e703ba076c7f3859b08aa0efc07d8eb52189115617f8ffb06f60e0c14990be8147035c2898e41202a25a40518a8b17e20c040a780ed1d460cfc17383a11e820c741c288c31836059c52c44078a26181c7a685791eda3ccc21b846108aa35f401f4023880e027c2c78c1300451a3632a8702845f1b0464c422da01640c457d8b11161229cc5458b0317c6327c7f040efa0622c445788b0914e635645814023813e008c1d080ef045a08bc7ae849f0ba220344048dcf072a3e741b584ab03fe17043f09023203908be07780230742027c2cb822f030508b607780230742027c471822d093f40c457d8b1116122a2c7838a73225a0cfc17388c70d82082c49f869f0fa63282116c09f11c603bc01183a10b2e3d740c1421580fe020c80e81f30429060e5638ab5138a2c4451c8a8b14b2419466a856b07260e444618903129a127c7e840ef8046027c2c783c1077e31040c1822f206208b478f8609218a0f041df8f1f20620be460b9015091603bc3f0851b205e0ca486182751dd6077a116c09f030608bc818858f1882012401183bf07820e8436f8bc5065208b457d8b1116122c0c78f8a7309d61b0423684291c3908b617c86610906305c7248b830cc23c7c4b4848b04ea077c3468c5c8307117404f40efa02a122c3f0902f16ee060c3af871f15f62bc4584824514e5008e07790b1013e008c1178a8b156a40c46778b11158e13e41168ff11c522f8c143c2e71b3508b60778023013e08bc55a8a8b16222b1c27c822d0be643644bc8911046a2962116c09f004608bc0c88fef04e603bc5458ac720de0e14694837b12d20b941db85c514b225346568d30804703bc858809f004640c47ae90ba80473fbc04180ef2162027c2c785d10aa220344048f29134217cc1c283951f3a1c7c3cc877f054213c425a9079059208b400c844708ca1aec0118afd15e62a3453a833f1f69008e011828710563fb2143c82b150d008e01182869fdf03bc858809f1fde08bc81890c70dd642ea863cef1013d41be5459065875e41927f7c0ef2162027c6e790312176027c7aec58f1cc1373e2a88f291342182430689631e1e004400788df1a921afc83740efa162027c2c78c4101de117411790311b9e3fbc82f8dcf013e163c620870d8e1a2bc26e7c07f01060be41398c170706053c6e78e4100f508be2c785d1101a0e5c7ce84f11c4903be2c78c4105f211747ae80ef1e3e1824275819101fa326c19d814721da08ac69c81cf03ae0e7c32081db0d0e08ba7aec5511e5218243068feb1eba00443388cd0a18b2bc4588905f0e1903be30680eea16b311403d4def85fe37bc3a450b19d1e027a84dcb23083601f2622c3011889238e2e888e2a0f309bc1b890c50b8141ce4d18382a0df35240098f0f14223e244b050678f9218e631c87f09cdb099473685bca0cb)) (q (ReplayFast.packedGroup 6 0x8c01e866b00ee00443ca8c22807b028c03b8023007a1f8433486670cbe00fc01c807d129a313c2348191895e0b8a01ec03d030606dc7ac801283071e5422086b0814701dc011860b1db2309c2a886e680ef008c03b80a30cd219ac3338183029a068c0c8418385a20e740c187b700461b3405186670cd619a43f1807707fa18641b3800f077e089a1fec62f0c5626dc26e84d309c2053c83086b701de138c10f82dd06ee015c3e2439d85a2060c3db80230146199c33586690fc60d9c0a7839d01063d0422a8d612181047632f87e1087e15f41fe85630fee047402442d180460b440c1c0230da6060a253c8c518d90e761ea80ee86df2dd451b4183804601dc778836f09ba060a1b7c0230146197c333866b0cd21f8c03b836f0106134c270807d029e41840778c4f0be20f521b7c36f1842169c35b436f86de3e4435b807b057a31121b7d01f058242d2133cc911499064603f8079060203ba0c1c43f0c5d028e03b802301461b343db8113030631540c8801084cb0ebc5454183804601dc05181830f6e06463068ae483071b3408981b7030600f40078a0f1889060e3668113002e004c0c187850576419a089c4dd09c21ac2051c0770046261c05182ff16e616d44d7807f034643243cf86d316d9028e01180a304ce064401180a304ce261c03b836f029a068c03c81130da60992089c11318010996051898706de008c133826500f10dbe011807704ce1f9c253803d030608542e883ff19020dbc2e040a3930e01dc01180a30fca16d41ce89af00fe068c1c190c903ae1e7c75f49af802209bc1c184138da606da1cecf730147008c80880230da6028a0c1c62f1f920852051c0a315c903be6f883828147008c4c380770b2e181c3068215036e03bc4d78a0f014631141ce803f07ee375c0c18593082526be3c782730e3a3114246803e81df18347f5800f0079028e0518cd101dd028e01180770c1a261c82c80a3135d0aee15d82b70d65283e15e82c10d6526be03b86070b2e45540c146338c661fc24c3c0770046020c81084dd09c21ac436a89870fce33447724987810602043f2902f0b6a08946e048a9957a2a0466a8a4e8d0744e4561430992621a0c184888091232adc4488ac88ebb2aac2d78bfc80ef01dc39bc0290045060e5888a8b075e060a343cdff15e51296224864088ab01946af409f971a29fa03bcd3300ee11543f080230cd619a403e814f0b86135c26d84a50cbe122462780830102027c1ea86d30be31adc10f8f828b53193c3b1840488ab027c2d4802300ee020c04083d5044a11522d8c4db09ae32122d6c269070116a604f8077205e099c3f390a100f901de03b8ae4894f1b4c01143758a32146c01e41b7842a308438886b280ef008c369802300ee197c333866b0cd206dc2ed8c4f141d01de01186d3013e008c03b82ff16e60dd42d386b31842053425345a7858e1e7a253cff50046027c03b82ff16e60dd482683a1040208640eb8381070a3e742ed80750b7e11c42538b0b151a261c53a44a7894e2b6a202c7fb0809129e7fa8ae115be116e3b187fb0e42193c202c70121c633221bac2ff1efe16b413a880f0702051c28e407784ce01dc0c8c5191e52433203bc26703221f9c66883750b7a170c2ee8077219a0ffc60982c705861ae203bc37300ee3e0403c863a84cf146c86b4191807a14643f384a706ea17742e1807707fe1d2204fc09f0f6e064401186cd06ce099c04080830f06308a1b3c6690cd625a2133c7b700461b3413382ff18aa2db4008877b029a3a641be839f00ca05e420242678f6e064401186cd06ce00f428c84a708b60ffc13385c30f0a051c35985f1056e12dc25787c4807b00f401f86b4894f16ec2de814d042a0ffc01f436783222fb41b3877b0e6e3c344d78147203a2f3222dc7b709c6008c36686b50d621e1478a8279029a35841bf44558da60f42132c4390e9106de01187e10cd219ac3338b610daa253204fc023013e06dc289845b04ca06443ae8f2f08aa129c6aa85a6894f008c0db851304ca064422a809f1e5e116c3ae84a70b4f3c0427190cd1f92102425485f106c642bc13c44a78322144c5f689a706f3004c0088ff884cb008c0db845b0a260994222913484cb176c28982650cce0de422a4265923e176c289811319a234941bc82ff1cd209947e485a70b621d2222dc513091216f413284558cd219ac7fc42658fce334417f8fc920b506de0118265036e1f8c334866b00fa053c0c884891d32247a0dbc2650106020404f80230da610f461184d508aa06dc0c8845b00322cdc6278f8288b740bc7978b22836f11542e2802304ca020c04086d318461e343af83d10402238c21e809f0bba247c25381b70d0e2f1459b87e70b86345417283011a6a2c8c6778f9f0816116c55b8ac9151a296c649833f01ba32ca22dcff515be1fec53f833f115111561328023010602043698c230f1a1d7c1e8820111c610f404f84890b5216ec734807d09ee116c69c8b37070a1152077cb1115160ebc07744559fea33bc6568455161532b656d9007195a193c3fd82e71232230c19f8ed4995b2bfc86e8a6d130f0b544c345a98106020428c85a90b7516be1738a8088b708946428d1b0666136c8544455960a29d4156cf5f15e5099604f8023055a064413287e10cd219ac7978f31007e00e476d4265855a) (q (ReplayFast.packedGroup 6 0x259259ec5830bc2388a4b8c06304da3e02281c5030cb624622efc57717bd024e4b88093049915762ef8d2c834315740d0821484070d2416a81eb075e26241738ca312f23ecc1018931117222041c883930cfe0c443288b3c830f1ff40c388149e9b3de435a4f39809211ba799ca8d15922adc52d8aa30ad624ca64ecc9d010235fc798c63f0c8e3cbe0b981b49acf0d4c6b3477188ea1dc4380453980ae05e4336869509660fe429c80689d0b161474245ef80c617ba795c25d06bd210e1c588429e2f29fc5268e81152938363358b23179201f47c84e0b9c1a01d45a04cf587020dec0cd863a96832d0467a8aa49bd7382c6f5907c9aa736046a9832093e727cc55c4f0d875e29f25a0ccf516813c1e2f08b2c9e0326241d784a7894e25e277accb520fa205a775ca7f075e31b2772c7fb0ffa2b422d6c2ff0b593b6e3f5830e9d531cac7544ed9901a1d0c4c94eb783c20c2a757c58f17a53a8e3078f629d23202c404839513253a2660d891917760c2c1768e6d905e0e4c4284e698cba246271ec6671c5b1b541ce4e2991c6124270ac1a10c5137be30f8b048c5f10d458644e98872106c234443580d22ccc3aa44098fc61f942044417882e004c21a84e88c5318a403a862e896f12dc2f64d95960e2be43448b0099eb13ec27c8ab889d313a42344ccb802e0402640c65f0d921a3a621c809096219225bdc4d509c2191a4f5c2dd056a0ae41bd499f868a082c5bd8840930f13ec56c460b8a26008c3038b2488fb07643f287e307a21acc3c787071c7a004223cce7f101205d4599444193d63efa1bcc15f0f6612fc10340cf8c9e1c846218a1880eb033c03a860b06f2008c01e902504621104411847900ea0de4067802308fa033c1bc803d00ea182c011902504622a8454582ef1b2a2b1c55a84f92066401460987df11963a046fb8a5888fb163c5d3437980ea0de423e8791133d11f603a860b06f2208c41387931c562c3403a85d1133e3ce480044138026410a1bcc379082642ac583441386f21e94586844100ea182c23e8fe286f30de471584131619258617482cc9117004c007801112c11ede27387aa8c431bdc1af447d80ea182c41385d1133e136c23e836b1901186e2c8863e882701d430588270ba2066c8008b752025081e16a820711160f9a1bcc0750c16267c1638826865f0cbc5f74075819e01d457180231d861e2c209882280eb033c03a85130c36208c41382c7130e0de470a8cca80eb2b9406780750c422b8c01184410f6e43ea310c62119e9345622886b680eb033c5718023088238a468a882710461e5c75b8075019e37bc0114d15819e2b8c0118e290c4238b41e68d151bdf2aa455d8a9509f237dc6f74e2d8c4211047d190fa9c53033c70ac03d15c537fe45c8a2c9be33f4c5e584391f0501d6363865f1252439c03a805713cd37be55d8a7f15be293456d82ef10063a043f4864f1d5535f64588556975b3dc456e49878a26067c0cd898717590de600783788ed31da46be4dcf83ae08a2434c93f1081017641d8851106a0174070886885170a2c13c4dc185a61c943d64d7d841e3aca6bbc21f1fb5017642d882f01c201725e6cb33179a2db26b0cf9b1501357e1e188269aab19ac10c83d09a732c1c4fd8a709a672a541d18a7e9a4b1e2441143899c5a2d34429838907c5210e1c488528c3f200c32788428827033c01186670c42187c2094d15819e008c310861f0d8e197c0db8fa2935f26bc54a421d8dae087267dcadf15b6180c5334cdf901a2d565aa8808912b09c438e414b802e052c44a4c55843e3e4a4c3cc550b85025604a8a0c819f261c0674cc7808e3272659caf11c5e29ca656c6e31f4d033e0678ae2930f182c4c344d789d6135c320811f08cd329e364865f1b21315626b83ff1e55313e1e290fc988b197c3f34c139606193c5784c01887210225f6ca811f3622a25e6cd07101d2f26334866b00f5261e88f8986976719940fa869096db2ccc034880f052e1a425b0c2ff002209bc80b837a96ab34647484b2d968e20320a5c14b1e552c8e334866b00f1293e5848c9914e528de3cb8822936f2c245818c6715e126be6808a7e930f033c58641838cd2060a067c58916b2033a4a6c9d91766180a10ec21d0d6d24e61ff8a028f6f0f247d146e785f62dca2f8c3491481138e49c822e87e70eb47568cc0819f033c2718b2d1e520fcc65380cf09c63ca437385f110451b9e30f877e8be31e443bf44e389c61614305914a819f1434067861f1046136c2dd85cd0be11b362c68e608be3447c57240cf819e3ea43ce8823104a18842f886cd0b1a00243bf46cd801e150c3bf45f19a2e3c7a067c5f11f52033a30cd0ad153117c628685cd2246182c82240cf819e20941e284e2819f033c2c68ae50013002424c40cf85820b1c28685f10a8616245cb87f10ea609dc06745438a1a175c406800916aa150a2f8cc4509c516d62c48bd289c7345c57244418c3e309a1fec78f17910e7610f83531e36347a1b3c8e307fe0852113c78f0e3900f603b8b2d00ee008c01e86cd19f642ac3c08f90807b008c3698077007a187c0118367044e0b4400743678cd60bfc00890170f2e2db2168c3c51f45089e03b803d0c3e028c01190fb0f2e01ec21c8a02807b01dc011822705a21b4c01e42d1804601dc1138c27001d089e1e28f58807b) (ReplayFast.packedGroup 6 0x209c16383a1078e003c3ca87911ed22d045658dd314fe2b7456f8abb0fda0b9c32a87df119633546a74a0b807a3da46c1495f976e360a20ec58512be14fc20e80cb819601e2504c2e71e3112261db848900f1270e5308aab155a193435f867c92df09d4882496d8cae37724b5c5110a1e01e43f08969884632b2221c6690886258e2af860f0343158c0d0855e92bf3ddc7dd495b801e08a481042158226085203ec6b307a21e7a03dc51b0a3201e603c807d00f6003a4a8c7850f06003a499c5f715ad24ae2e38850924f204c6788d8315762aa453f8cb11499246e56d86c314cd237e57886c314e5235e797863e917b161c69644fd9cbe2e6c76e43ed906213f41f6852e91630f241e58c55001d188e3128623001d228e01980351d96275a44ec6e31871222e00786151e490d360f587eb0bc234b429e80b708160d3241ece911666179c1cb880c8fb729544d08a6e8d47282450689a1146916ae2c78ef28b370f2c0074551901a179c503441399de382c43388b519de0e1c1868413174237ca24cca6513b22b32209cbfd15550fce74f89930e6a202c14685d10efa3b3c1bcc8090e2e1c642f2866d091d0ce6243882509c2209a197c08307a90c962c48498864314f429f84b50f350c7e2eb807685e715cc21f86d3147635fc25641a7801e0bfc0d38b608387184419741a780ea09bc1e2839702a60e0a0b2c7db05d60bb441a8ddb10be1de434f40a3900239f201fc73b0cc23932017c6cb0cbe1ad200dc1a71d21004e28e880e801f38ac006c0130022003c2d5801b005e00344158962801b003444e87f0801b01d45108013001e0044006831719b224ac40290fb007e25bc28080391e1e1bac7478d4903c6256a006c0110026003c2d5801b12d200e487d800d007e25bc03a8a210a023c3c508833f02ca3a44051832512da1fb40d3888b1002058c50541a787b23b620b2ca11067e0044009800f0b56006c01c90fb007e25bc03a8a210a023c3c209892b079a209c2f9893312be164c7308d4905aa0bcc681410f91621552051c0391e1e004400780131d221c7c0518385072e2ccc4ad89831415028e4068165132609b46a34039805243ea017c03f12de069c4b190fb0022003c00985ab0036166c4e180391a9200bc4b58339021e0d544af80a3196a24ac62d833b0742397c40e89270be615444b440a392d60d541a4801b05aa25e44bf8905108e39644958c5b06760e841f18969070a203415585c5186e25b2017c0391a920d24008800f002616ac00d82d5007e25bc0d3896321f6104c48d802f075e0b9c087831f12be164c3f886bb0146288428087fd0bee397c4cd89b312f225ec4bf80e31222256442383790aa5028e0078011002616ac87d8039034e258c00d810f063e257c2c980a300123c7a051c96d01461fb4084892a8073070c50881a712c643ec008800f002616ac00d80390b36043c18f895f06ae1b342c9812a863f069c4b183af007e25bc20980130022003c06e8cd5119223144b488b112f23b746648b27124e222c794892a8387069c1a98338834f43ec2c780130022003c0d38bd312a1069e01f896f00ea288428090fb0022003c0098b591e1e069c66c892b100a078c0e140b985d2140409d80d9017220f405088bc83c70ba47d241a78022003c00985ab00362d6478786c1007e25bc16a80751442140487d84131236235c1a2820b034e038407182f3171a0e841d58825104e1d7c2f9831f1d5a19640f1899e863f335c35142f38416004400780130b56006c36088c7114208ec0f581c39d1e237a0d3cb591e1e082c1a28011001e004c2d5801b0d8200fc4b782d500ea288428090fb0826246c46b81c31162155c2aa85f30bf20bcc46388c512b22374413882307421d7c1f387b3034e3a2a179c31f06420bcc1788bd48387082c1a288a3119208ec18f832103861f6c17983ab07e526ce76e85f71b8522762c790fa903707ac460403f8afa0044009800f007e166c2b2881b0c2243ea40dc013001e00444d985131442258c3fe85ab0036043c01f859b0aca17cc3f284f7113a25b420989c3105628744b59097066e37441d0833d06a6257c3f6881b1a92030c4bc897f05aa241442383e30a5a0e145ae8968943b004400780130b56006c4b1882b021e00fc2cd889d0072270c5c58f0f172a256c78e8ea514171bac4a8489d8ae622722d5c0110026003c01f803921f6163c2d549658bc23a7a19cc0130022003c77e82f90671227628589b288273c7c71584130ad20044009800f007e00e42cd90fb181639fc71182ab1f3a3d4c1cc44138ad20044009800f007225b4209896f0ad6257c8978011001e004c01c803f0ad238ac4b6841312de43ec2d5801b0ad6257c4b2833d06aa0d5c5088d490fda0b9c16a8a0b0dbe1b4c4ad8f0f03d6082c326823b113a24bc60d8a1c941738ac0088013001e00e401f856921f63a3c78e499b8bee3b1a2d5c6e51d41104e87d8e2b002615a4007801108261fc42d58a0b0dca386a209c99b082628a4715499ba1f6004c2b4800f002238ac4d98513144216ac50587fd021e18443d285f30b36266c4e18b8b1e1e1e8440a897b12b21fc436f86eb12b63c7c6a48c53045e1c7c3908bde9ea703340d981269c4739fc2f0829b1011302e2788c0a9a5b178429f4bdf8e2a222a4b2c6bb0ad20044009800f0fe2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x114666b863905b10ad67e781dd99ae209a0bbc8131452382c03a833902d2186413d87811fe233c422b8cef08a103d60a5874d0e6a05a43ad899701ea1eec0bb8a29104a208c13d82b90c520b7411a8c87067105de0a5874d132e247c0b487350eb628a40bb8235190e201c356417782d2052c39a874d0eb6247c514899701ea015c38f817703ba171415a87f10b963fc45a0887315b22c14400878490e73fc45a08ee50f0b2b6c677886316ca1e146f989c28f0b220c5e1886316ca30dc3c2805b22891e162ca8a408b972b245528a63157a2afc53d8b4315810ad617289eb19e107760ee817782d2052c39a874d0eb6247c5148997168203d43dd898502ee05b46f482dd05720adc15a82bb0d6e0d8c32587e10fc619a4706842908ae02d406b90f719de31c455d40f582961d344cb891f02d21cd43ad87f30fe203d4403823506a6172c2be86ad9682360c4938f328b97052c39a874d123e265c0b4875b01ea08d422b87f306a633c44038cef102628a461d8e0b0c3209ec3c08ff108a31f7c45f8d2284f720940d1882281eb1fcc0b4814b01ea09ec51485cb08a1186600786291a4911463a6899710261cd47f8833d130a05b448f875b00ae0d64617837688270cb454b437788ae2a54196c2e9082509ee07a81dd0fe21fcc2ca835883bb052c39a81691fe21fc42b487f3067a1d344cb891f0eb6171438f8d9f0afa077477281dd15b62d046778add14ce360c02d86bf125a24d449b8b8710e623844338877114a3dec17582ed00022aec04a85530aaa3ab426681850b42292a0eeca7515e62bf45de889081eb1fc42be86190fba0b940a587350e9a247c02b898502da1fcc6ad81dd08ae05a40ff87f102ee05cc4cb875b0e9623cc6c18627130e0ddc196843908a21f2462689510d5e1ab413d80f503490dde2b483a106520ddc3af87b9103e25e44888abb0f0a154a4c3c2e9154518660a587350e9a015c4c2816d0fe6356c0ee87f102ee05cc4cb891f02d21d6c3a5857d0c3223ce4e58781198630ec00781a3104918665a0845703fe360c3138adb0c320cb421c845108961f2462689510d5a1abc13d81a51be203d60ef803b81ea00ea196cec111e635cc35b8a030fc2383419680b491e71ee44a88f83034a31ec19686b48c3315a467783a106520ddc3af87b90c321e162148f8318f61ad230cc619154637bc56446198c323d1a1bbcd150f91077617c837d07820e041bb832912a2077435946d98c9e429a30cc7d3173a37f222bcfab153620145684327930e2ada181c3b9209d091e55f85f7159d0766678861903b22d7c76d8a6883b32a0452e81eb0fd60c320a5c4571012202c0bc87f30fe2091c19e80691f3a0a4c3e587c31aae18f43af857d0b2a16242288dc500ea100c60487850d6a052c0ec87e706ea2cdc641835883b30c9c0ec83028297080403a8fe9002a392428d814b045237ac2f981b9103e25e44628d5314fd115e404880b02f21f843f8824700d23e7414987cb0f86355c31e85891a1211446e28075080630244a88785164638fc0a5424782f2019c2f285e9095e3ba411a839882d31b643a281690fe620244058179052601a425984af19ee091c77441698e8a1b643e587f11012202c0b4817900d2115c14b8cf6898b15f4369843f1cb613840d043ef898a098445788f300e217f41f74e4d80160214736830a9c5717844084e1b9e9a1ac2469c36511a6168a6eec103035912de40684b7101533ae7938f2319d6003a677c7ed19dd32e61ab8cb8807f00fc3a044ad8afa1b7c49e843f1c6a13542564ddb9e42208c0d186289ba320ac65a4dc5901237144054dc38cca07e26c0c29105b9323e32f8c8e8f9f1f3c3e6872504b61c0a020c04108cd35fe4c988089afb202c40687511325335e30a8cd69abb32bc7b64d5b8fe637dc1ac4cef99de2aca6a7c827104a368c6a4c4e10c51351e5f785790c220f2c3fa882306561c442b24cef9a8e1fc436f8cee9a8f163c5544d358dc23bc23a0c6610e762e94404817900d20a5c733403f8e8220245ba84b3007d33665ba871499af185c00748d39166234a658c7cf080931d6180807898e335f44414c5b854e136c38b4c559a5205ac8644c458fd20214188800b06160bb41c98b3489430d240f586bf0c9a1fa44978c1b00b6409c04283110942103c3eb87dd1d112efe00a8c83177e137c3cf4c298a2e31125fec6d718e12f7e326865304250cbe040832e97ab15f428b8560971b0d04173805b00b22d7a5c5cb4910812dce1778eab1b012d863f08b5d8e2e136c38d4b538f1a356a594c7170e3a12ac2474287850e262228bc5170a2a01e2048c3bf0121288616a86c3047523c60408d5c83731bac7788ae68257165402386eb025634d400b81b90102111c2564307965233b204ec64d081e10440128bab09f61ff4690876712ea22043508815038e25dc4bd8915128a256411b859f1d0e02742618835115623c423d87211a6e2da4631827e860b071c35e864d0fd2171c2e48a0b10762cd418a8681060e0c12505c6bd20790c160e382e7060a31d410843d587020dec0cd83d491cb1d9c1f4423591ca26847b48aa9141600f42e28b410469287617f8caf16e508d655d8a4d186e2d4c11a4625985218941e383c5001d189661488271f4618940074a118f26188a505caa90be600f450588231abe) (ReplayFast.packedGroup 6 0x113c57044c5895a0e541ec8997101112b640685eb140d12ae3fe8286889f1fac1248e9100362b4c38f801d15fe1404327837488130b9c0f5886720550dd617381eb1c0d0dbe333878b1d86409466287bb04f60f144ad862909b22dda0a8c6d317b60544076c0ed1f7106de0d181b686cf1b4c18fc43f023a320c28b81508163019405842bb8b9a181c41f8e5282a3131461240b180ea2c4203bc06515ca008c36a8ef080cb0dbc15d80650bb617442ee891f01ea0c7c011807500ee1b1c32f87510d1e2ecc1b3837500921f9c05884ad081102c61ba807501620fdc0a8874881630dd471480790162170a204c62b0226003c80f87490d660fdc7e9822886df01942e8831f004601d403b84090daa12ac22782e519e20e741a9898706de347c676861d11e2385463f44ab80ea06e2227c0650ba201d418f8077152a01942e882bb00ea03d47fa831f00ee2b841d48d8504a1102603285d100ea03d418f80771fbd0aee03285d105750d9e32f8fcc80cb03d418f802300ea01dc03283670b262e9c66f436780ca0aee07a831f00ea01dc67789a1176909467818ade84630d4c77f406580ca005c18f802310121024363865f21ce2ccc3f98e491c5209441ac4065863e008c1b7807500ee10243638bcd063e008c20486c706de0d9c03a80770576019408983d104620804112889080cb03d418f802306ce10241b782510092019439b82e3127a0c7c39b80f5063e008c1b3840905760dbc12886c700ea20343f9816b06b216fc3158bbe85771b1c1b782ba84a303d418f80230d8e01d412882bb86ea17040b5892884a31b1c0f98d5504322cdc6568f61089e1e7c15d8250881303d418f807500ee337a1b7c6690cd601e21b3c80901ea0c7c011807509561b4c1b389391c1a38a21b3c4db0f3e444c03f8bc906cd0c960ba90f2863f0924192853b1a1d0c062f98f00803b007403a900b1fd2092603a831f007a0024406858d1f3a0dbc2a1401d88ae26bc124801d04c610247d183008813115c4d78249003a098c1e2830199ae0502131c827184e28dc1e3800e8493249c581401d935e115c07a80ab04922bd45428263003a069e4f58e0f06b2243200ec249135e2bd407a845701562a141318aaf126a2bac11d8a6d16463a444d08d19034e294c1d083c7078a06d40078fcb16f613542bc801d1581098e22b89af01ea24d45648aeb047616d4536423b85aa082c360833f0fae08ea124c24908ae20044d780f5015629f449a8acf0ec216d45328b7d1451092622b89af100203d40558a7d159e24d41808aa7138627ac1248235101a0e147b489a11572353c52583a11dbd092607a80ab14fa3a444d08d1914960924413882517de17cc66b8d7b15720b04648838506fd092652583a1078e0f140da800f1f9613545bd801d0af22ae20d3c71f08ae03d44d780ab150a0cfc57a8a2f13ea0c0449a87d70fa61f34413882509c21d7c6d1800f034e0b0403c88451f3220345758d19070a3e7435e815316ea12d41c187e5081210a434e8837127624bc60d8b85061e092405b8262908b015c1b1815306fd0c0618080f508ae26bc0558ad1157e29f2180c457135e211407a80ab10022bd45428a0306012c8e0a0845686030cfc07a8935135e1f5c53686c104160b541808aeb047707ac5be823b0ebe226c4128b3107422d7a180c457060200547cc8b230ea22ccc02b814507023d0413c4b2388ae20f47cc880b1b8a0e5425981f91bf12116288884515933e644cb875118052afe22b893510022b3c50189c294532e5c5664a0388ae1bac778814093d720f411a8f9881570be41e18d5f104a13846d1879d1f160b046fd8383072e02ac0a949c3900229943b08ad716fa2b3441e8140935f3b94582880115b1262e07a8ad314de2bfc19f82e70146082c7c48655118624ec585898b16bd263617383af10563eca46bcb7b09aa235a4c3c7e50fc238b22f8c34b0be124d6569880115fd249e4008ad691e729fc5338adf21a62b82470c7910f26003a448ca7f05ce0cfc6918bd7135d21de4ac886290e708645cc480788ea3e5a3ddc6671d861e2c66281a30c520ce46ba84dd19091e164058d071b891e061d18b7281eb1b9407a475b959e13ec55646d9959a13ec55546ad94ca13ec5304639957e32ec560461994f6140453e45cb9592140456c43b9954e20140bb432d95e62a8c53a8afd1b3a078a0bbcaab151e29840f18aac82d326342f08ce11a59052e1dc8b6281eb05a40a5873501ea2fe40bb87f1174615f40168595065a204c7f48adb0b962aec56d8a9519de2aa417484f917e62e821bbc08100fe1e8a196c17701ea1fcc0a587f10b2a0d64016857d17460cf45fc874d0e6a05a4196807513960b744798ff106ed0cb67f48af3160a2a8c327832c856b3b3c15a89cb0b35172e3278ade88070ba452f423987522a4a0bbc5b50b9608e427b814b130a03d44068bf9190e05dc39a880702d61d2c2018a290d5902d605a80788807100c2e085bd09b212443348ce88b9708e43f880f517f2052c39a85790b0a2d04118860d0046182431c845192a230640074239805a052c07a8bf9190e05dc6f587351fd21fcc19e88070fe233c40b4857d0b1233bc53f8239116a348a11cccf11662219c36c8bec82ef201c07a8bf9190e052c4c2880d02e21cd411c8fa902ed08e622882391045)) (q (ReplayFast.packedGroup 6 0x211454c845d13423392060ca9507be030453b863300461d0454c8a93151e33bc27d888b0b1e2a8c4228a45152e2a743b38aa11882297c2f88f3f227609142a880c30e3e0e14404830b0b8a2cfa1efc741154621143198a45151e030c2b480c114ee008c3a08aa31b0e2a645498a97133a284c4ed8c4114be1afc250893b12aa25dc7bd83bb11162a741ef876705aa34742fe87b30e562cba060c633148a008c3a08aa31b0e2a645478a9309f633bc54b864d062e03042b48cf110ce22d45048bd31e7d030654c802315261d045518d870c66222c3e98317148a2a8c54784fb19de2a5c326899d1426276c54e86bd0ece3bd485b897912ee25fc4988905175622042ba88471a4234bc182852d0a5603045058b348fa7211455146338e822a8c54b87d3108a2a644d08a5f216e18ca3e9ca7708ba2a523a0caa1152e2a3c0118a93153213ec54a87378c9a05fc2c7845707fa1fc42a88a770dd60e142048a5e8c6720fc550448381a6120a2d5c34905ce0ebc1058b5f1942231c3e988688a4307942908bba88af2a7c22b8e8f152d115e07a8a9d00ea2a4c54d817f08ae20944118cd70c220f245488a770a0216ac2f0863319de00a43758a9914be33c40b145ab8ce603d466f445781ea19cc66f85e101ea16ac53b833919e2115a2d5c5e1151e171407a8a9d153611746a38a45152230dc4838b650c06297c2c78c4088af00a403a8a93151e13ec6778a9d153605fc54c8f2102c6209c52f86eb0c6505fe550817f07e71f5422b417f82fe1cdc55183f307fa2a7453b8a9f1012409446485e515321d7c3a08a970b562df45228f5d14bd1cde0bf906d1b0d05fe0bf83fd1546361c54f8d170e6d05fe54f88210a3a1cec54b8735153a1c7c2a8838502ea235c1db8aa31bd6361c0bf8e8514be008c2d58cb91489235e1d088d7079d20863a189930e6a2a7428e882b15462a7c1db8551119220840b8858f0c8523265508551070a1f5c1bc871f0e762a5c1fe8a77067e2a7c8128a991306232452f48d795420ff454b8551070a2a740bf8a5f153e23264d085ab14890de62a880751afe0a347e5837891773a0c2a8880902ea147245bc21f05fa0cea450c1f71325224e1d98d1091231db41d888168fab01d47f4431185da02f418845218faa1f643ee852087fb0ff479181dc911703d455042d999861b4466b84f305b121165508a9f105620fe07a8a9c906f226410943b585de20d4418885f076a3caa40dc8b905991f6e2bd8de0868b05143f340278fd6009a103c345040d104e2f884128af340c42bc44098fd610221bac7eb06e902ae03a80aa86131fac184479b90263e1a3b8c33f13191da607a8d4e8e7f034c83b43038ff60c0a399d0f71a451cbe1738ee08e0f33bc5fa462b905635620a5c2ef0295178e32a87708bbb37a457145db85f63042221c515088517562f08bea88f3178423c45c38d7a1da2230c51708c1024617c80908b731e2c50a45119212019217ecbcb01a5051628782fc81a70bec0694079828a01e20a4c14900f103de07b8078818f031c03c40c9819201e20a7c14f00f1029e0538078816702cc03c40a9815201e217ec51100f1034e17e8078815f02bc03c4097812e01e200bc01701a5054e00b8152802b00540a940fb802a03ea07ec01501f9040600a81008b27235c41145799ede2c448968265102d146e06685e31809127e39d80ff1a6a2b921efc8151ada414a07fcb9701fe1cec399903119de127c1ef873b002203fc7b78b2b0e661c7c3308b0915f62b5c539912d20aa1b046688a4f12a62ebc1f48817158e0e8462a85168a33010452a449f8e7603fc588410f96822b5c5458ab5206e296456388c901ba15ac2fb810e88fb099424f43df81fe1cec1ef826584ca2c421efc7330e76127c07fc3df0e762b92056c0ad01fd1076066858d024d0f7e1db83df07fb3c8c1e5888a87bf383c2c78ef887a30edc1e383c511150ede41388250f26335a111c5f7075e29ea0f9ce491c8601e2008c73b00222b920a1c3fd089d03460f990868023164c39f895d0022005428d841d0e6d004639f895d0cc2004403c8519076e12347f5841d00461b1c50782268023004439f895d0af22cac39e86610f36050c74280230d8e11f43f385b907be1e344e683d080231cfc4ae8b2b0cc2034428680230d8e170c2df848b0e0e32dc5f482230b1e073c0088c4b035e12922e1c60d0c1216cc1efc03904e2089a068c73f12ba2cac2e0909911261c1c007822300460f7c0688e848447088c74940d18e7e257472a80d08af3164c01e8b2b028e1cfc2bc45938e762c322bcc50d0baa170424684830a870bfc63a453b870a3ada227c00f0f1a308a212c5771d450f5e2f990e086831d3c21285e909710926173864d06821afc40d41e989f62ac20f3cefb0786209c41286170c2a3c52020cb09089e2b0c75a8a6f069216546fb8af7020621943fa87f11c1e2a1c35d8aed227e0b9c10587eb0c9a07ac1eb824908162b4c020898b09ee13ec55888c1025a24ec08c8c3308522f62020c2e70416079c1eb840b161207ac32687eb06921bbc2628ab1082207a40ab8de7018a281c28e88bb17123e7440488a1085212bc020823c83d328c44de883b0e5e213c5c280431855079e3f5834903ce22dc0f4444f961216546fb810313421f6c4328a870fe2383c35d8aed227e) (q (ReplayFast.packedGroup 6 0x2b4c0f182d50182267c0f38a7c815302842c787f5067a1fc435d8eaf00b2005c66b87930f2e3fc400e878902c601d405380c105d221e408d8cdf0bc202a422e81eb0fd63fc44338b4f02ee22d44248a5281530ba43f58919169e230c88740a78142029c4a3858f0fea0cf43f886bb1d5e016400b8cd70f261e5c7f8801d0f121d7c0b181e706b2040c02080a90e3e3a4480d40a983d61fac1ba867d1332275c542893705aa2d3c63388a5047e0bb417584771a7e010a050c0a7128e24740b187eb0b1e1fc435d8eaf00b2005c66b87930f2e3fc400e8789053e17cc04a875f00ea298c4ca8a0d13a629945368a6f0a02319c5b4872114e611d423b847301520d740f3834d14ba0b9c43188831c060b9c28081e503da09846f988af10ae20e403880c50262038405040a98182337c2e28c62814f058c3f5858f0fea0cf43f886bb1d5e016400b8cd70f261e5c7f8801d0f12025403a80a903d6298c5328501014e22040f38402815322e449887eb0cfa1c7c80d8e911016392c06040a79262220483a82e71509025e30c850110822b3a00bc059104e0b1c1d08097012a058c2c7807510261fc43fa802d16b23abc19e820b024a030413d83fd0aa20f341ac8385032a44fc87486470bce17842318cef1c16049c05b80171d9a029c05487e70c9607644028acf14fa08ec53241d999e2246443388c3116a076213dc58f1e42368c243845d0b25049641380590416163c3f886bb1d5e2d6401687f5012a058c03a881307a20f0c1e38e91069a00747908ff106b21c4438f8cef1c1613ac5bd863f024a264c2f284671c2231ec20587e705ca3222105c58f1d5e2d643fa882700b2082c1e1877f078e13ac5bd84df1e6204947fb84668417163c3f886bb1d5e2d640168059012a1d7c0b18075018209ec1fe8a8b15f629cc326820a84f7030400e81d484172e2c681409780b2025c080882683ab2b1c08dc2e9111504061639018812f01642c7808109d62dec798811b0fe9025602c858f0c221fd404a808109d610945bd811b1e6102563088bb1012a2f54413901703aa114a04acbb10da6163c02c8095012e070c00740979b46067c1db40958c221e243c387bd001e191c0ca8bee80b3163c3fa833d0fe21aec0da85b70052104c060807510261b94757820b104a208c1d085f30c22016400e8ff119be17142f08cef1c16219c3ef8881125a226c45a88cb0d56025424c910f11460e1c6c440598b1e1fd475781b50416209413d8fcb001e0d6401488230c220afc1d0833d0fe21aec2db84130182058c03a88130aa20de41c2871f0a3a015c0ab81b302ea192422c84630a8a049c70583b901ae332c0808c53012e1c74325805913062b3c54188c706e901665358a5d141a274c18e80591fc9082e757858f0fea0cf40da802902c641244648a7308260304105816115f5082e1db882319ae0afc3088413018201d438f871715ae2bec5638a8b0c96231c280820a919316dc01488c917f62b1a464c01d1d5e163c3f886e50d76058c03a888ba0363fc4824888b0a022b5a445c867125a434433e487994de078c57b45b7882606d46784413904a208c1e28cd6836b3f2c13d85b7001d058e0b184130792335c411816308260f241e5800f19ae163c5bd84d50c7e05cc22e81b48827058c2c78d0502c6163c5f781dd1882058c1fe8ff103ce01d456688c71026104c1558af083cf0f0c0f38d5f104a2fbc1aa861719ae1854160887882c7058c3aec0f515e1058e2c78af10fe2058c67782ab1cfe1784711834d073206cc066864908b215121a6c5e11cfe0aac2c787f51e0e3e742a281211885058e1a68aed150216bc03a8acd118e1d7416883d115d22bac0b18eaf14d11d7603a8acd118e222c578834d0b5e26c44f68a270182358419c83870eba2bac66f85c51b1217cc413882300523c823aec0c100ea2b34463888b11a2358481d813b027204d41c388dd0b1e1fd45768a81067e26c44f6902515d21d7432b86591062221c757908d06b237741f0475d95022ba41c38af1069a0cfc2d78075159a231c433820b116a29a44d0875c918f007440283d102fd222e1a685af11160b441e88ff11101222e46288b915e2163c06083870eba3984727802915d11d76155875c869b01d456686d90a020d3455e487985f241cc7c5420b84161e020eecfa303b90b4613182d119ad21a68249056908b199c17c8cd1134e051462e82750b6241340078fe71a3520fe64c882192e60fa2125c24b19391f563098f1282cf0b9c5f9816685e31b4410f86b6842b0bc473440f18eee158a076c7770ac6157c07880ed04291dde3f08b190a2d13b636784ed0f8106663bb819900291dde84e819902a500ae624877700551f4e78d83328f77030454f47418af62c5a220c5fd07662062165c2cb0f7507ce00881f308821a4239bc5f3147507ce33381f28c6707844d445ab833e03f20fcc1cf03f115d617e8e3c818303040148a948223147c67781108177147c67780d9017604462978879022114ae2ff8bfe81832a5474780c085c7108c25182e318721a5c0338dc286171d9c360882b0b55030606085b501822a5418582ab15410d363088bd11e6e3eba185c0c106162a5475c833d0b0a2a6454b8a5f1b622a84678873709ee0d32185c88b06150f7e5a8873e86172a8c5508a9515322a743b380c10556) (ReplayFast.packedGroup 6 0x7ac3f58fb28117163c51c82331d1e022c50d87f5067a172c004804d009e01ac036806f0096402400b8a3d145603d451886c103d60abc00d855103d2131c141408b802e28f451c85cb0012287c035806d009a01bc025804f145603d451887670d82022c046882b080518661d78f108bf3106429e42af809a01bc027806d009601ac4dc808b011a0abc44f8957147203d451882290e421eba2e5ca350052288a26ec5cb146220ac26e45cb81ea28e22dbc28d1325164e07c8fc08a232b5c6a08ac6837301a47bb8c0c816306e405841b793fa27044194113822606da26eca3d002e288a269c68f1b221d6224cc65305ea219a231d10b1011114e00c866f08a508b614b817500d1088e40a8223102d02560ea8ab514b209945458ac7102e03742b589791366231456b8e81012907ce7bd8779076228920eacf6f007a400a07fc6df01fe118a008cdab03aa01241e690310dbe33bc058801103e600f456b8b09156a2b1c52c8b030d3615ac4bc890512223f446a08ae5081638c20f9d03120a9004611686df0cc21264011803d002207cc640807b1906112c5ac4499879a40c46779055079a198411681d50dbe334417c8caf08c6375c24f8b2b0816106c03c80af0122113c1e0838306fa1c240b88be9034a10a42f98ab516822b1c52c856b124a39d2116c1d5079a40c436f8cef01620d6408480c1007a08b42318e05093d118e3308462845b0f340ea835915ca163c5ee822c8447088c786448989e2108423741d59bee0f340ea86610dbe03fc011846388c61a421e6cdab0799121e3308c8d0e76118e4e3868f18b61c6a1e6c4631d1e0cb424386df016230f47cc83cd0b8a383c5658aa9149a2aec1f48b5b186d121e67780c10dbe3bc4196815888c733bc288803d087b0cb40ac80c0816302c4573432d95ca03d47fa4327849224ea058cef10dca02c474780290b1e2c44004801b01820c9c21e832c864f00a47478ef10dca2c44058801b0b1e002422e82ab064d114e38b871b09b6123a21ec02d002e02c4229843d0dbe108c07f8ccc88a7005c6ce8f6f098a05fa21ec01715e62bf453a80b11622178426288bb0182172c0f141e9805a3bc436f86d30182005c6ce843d15a62bb40f48878887b33bc21e432d99de44fc21e8327864e0cb221ec82b0211109e4998ac6880720843d943d18d6a075c70d42c386f633d41ea82c30d650026004802286f30dec18ec3c1077e003a188c08300fe18c2179c58f183d07562ca82f30a3e075456b8b5900450bce5cb8ab483ab02c4581851f19de13ec1148f0b0b2a1b7c00e8da5138a280451c82e72062099419f8cc9194225e44bb897f040222e44628df51102245405188470326379c636864b0cba2bec700807d158e398414f8f0501c20424417892b03a90ab64798adc81632c445828b0b05e62bcc0588ab7055a16141a682ab018239844a68a7485e702c455b8bf7055b02c455b82f306220ab40dc8a74855b2bf4582822916161b0432a8ff5055a0b5418e8af3139e35c40918633133d0c763908244825b1b7c2118be5024604b2156cff504662c2c0a882ac86232adc1148b0b160a06e453a804902a23fd415642f39b5a2ada121c0db01b220ca058cae70a3e02c456c83271de21b7c579822916162c14390851f19de28f44e48a05003a1b4c3758afd14ea40a402d834903d61174496893714b6250c45f80c318ce0c4423b84731c9908a608d80290639060e458835305fa347a08dc31d079a0de43af80b10236100c5f8411b82360f341bc81831746382a0c1c75f06f20c7408d8ae505e60f4441187f1104a16240d187f30c52020c26e81131f26060c269866b0452090c19c8469046a3a9c21343d185e60f441e6801d160a2a340dc8687219e29d2179c11b063a0f341bc875f0cbe2fa4749843d0872114c22c81b91fea3f0c1798d5d0a8610843f380b304523e747a04459904606dc41244538b123f5c2118145039e312a1a1cabb14fe2b2c56d83431499100e41188250792068c3f9800f0652137435b42f38d26073c6eb411d89ba208a08dc11b063a0de43af8bb11ed23094179811c8237046c18ec3cd07a20c7400b89fe87a30f34585801715c10bce02482f2879b204c82f802917e10ee64498b9b0999046e3af811a876f03dc2b1437986f21b4c82f43798da60de400b89ff15c10e6e5658a6715be2b6c53f85010e42193c1ba43438fd614041a182e719fd0de658586d3063b3d4457e427b85f2305c13d42e3a25a2bea13dc50d19a2390c244814f012217045cf800f07361c4a130c4d90e39082e3fd876318cd079e3f2853c83b31b5c62c41d5900e168c2cf813d0bf6362a0bbc5f50bf2217a0b1c8e5193e34820a8c4230dbe1624237846b09a20b8a092c6d71861046e3698c250fc20542053c6111ead0286033874f1215025e4118825078a188a04ac03d018101665a48b5e802f163c5ca858f0fea0cf43f886bb1d5e016400b8cd70f261e5c7f880950ebe058c03a80a103d6029c27b87dd1682230449d811b03ce025c6b4411b80ea02540538b410b1e1fc435d8eaf00b2005c66b8793003a1e5c3c4816301820754054c5e119bd029e0508059002e335c3c48793012a058c03a80a915722b0456180a7129a0302054c163014207ac2c787f10d76016400b8cd70f261e5c7f8801d0f121d7c03a80a9159e)))) (q (q (ReplayFast.packedGroup 6 0x20e62bf8315042120d639d8db28e971d2c40847cf84ba096c3c942fb818203d4114885f1ba225fc4238e591072216a0a5c979118a052a125c2fb04951346211846b08de13446858b831ecd125e3e7849719de2e5c824483382a233ba3e7c497106603d43e788590082225c41a801708ba02c4428c8510fd606da44bc49710b21b346774859892e1f3c67782ab10a5016602c8fe0907703d467785e1069a2d5473f48358f9e214a3e8c423139e395436f8b830a8a25ac41a47cf8f9e33bc2c484968f9f125c36f87f1092d1f36768862c825b16d407a8e8f02a204b4024459b802e1da407a8dda892f33bc586849719de41fc5868ac9153e20ec56a883315f21c7c599874502ae17ac583880d02e205d4571859b0ff229c22cdccef070a26fc58087611382166c16a8859028a06f43e689550f5e139444b47cd8ec211cc23b87d10f9a233c4a287cf0d1a1aac12e8361074e1e4a42ccb3d19dd125e40485e115c500de37185eb166600da098cbab1b29036e3b385f707d225e44bd897d175625d41f884c312b21d9c3d682a30f560b4c24b84e711ee23e447384dd093e10c409881a90766036c42c488b8ece20fa2f7c50b1cdd019e03385ee90772c3483f847119de14342eb8e710a1a175c58d9070906720ec41986c920fd21ee3f58aea904317a4410486d8cce21b243cd03110e3005c572486d8f1a1c7242fc7eb0eb9216e3f58a6890af16343f848538fd62b6a428c7eb150120ce419883b9b5a33ba419d07f161a197c419868f19de36444cb874f0d26215c6778997045b08b4406483390a241fa2cdc83b19de108c41d883319de214c59985eb12ce20ec4298833166633bc2f5859b10af151442ac58315c5214e41d88330d7633bc404880b132e0a5c7134851884633ba421cb1d21f903765268abb14fe037477545418a8a15044cb8d8f028904b6096815090771aec6778ba320fd20e62da8cee8d7f1afc36189de8d7f29bc35f8af6906b048c0244833961a166e677858916ad0f261e4859a906304d43c9482f89ba3a32416c4230ae1208620f8570899319543fd8767099220544bc89771756251434e84c30a51201e1148dca8ff325ac73846e18b122c320bbc337066a08040bb42498492230a095c0b11b060cb43cd8979118a2d0477580d719de220402080b1025600440db864d048d04ae1ab812a807f371c370803e82ef0e840bb47c98b5611923aec75d15d91ef626e8464848f2d0467789b5159e091c5568a6b0ffa20ac10141b795d20c2c5344177a0823aca025c04b036d00c6018804b02ed090e018804b04850ed6018804b07691e4e0258031100d0fbe018804b07dd0fb601883ec8f17012c42143058062012c182478980963aa2250c031009612823bfc04b006231120c3c0310096061a0b2c04b006205923bcc03100962cd2101c04b0062080a02ec031009601721c4c0310711081e0258031040d1c4e0258b20862700c40258312882b00c420a4027809600c401347118062012c5a646b7809600c47f243db809600c41ed46ab8062012c6d746a5806227da351c03100963bb2350c04b006239e234dc0310096387a343c04b1d59192e018887a8c8f00c4025886c8c6700c441c40078062001a314c0311061176e02580311b11172e01888348b5700c441745858062012c58f457f8062012c42f44dd809600c442d44c78062012c42a40718062012c038405580960152254c04b1075127e025885288cb012c4284459806223b2229c0311059101e018804b18c50cce0258b6a854f3174254845284970cdc2d58332847b219c8458a9e82871c7426c8b28822b1b5c333814281db06642b1408b8c1e184c0074031806227f201ac43f0dae1ddc59240338dae10fc2bf80ec806300c44f886d31de227a2018c9fd006208f408a4031806627844fe80310c9a36ac4f64031806a00c43508941114a08f44f6808b0d42250446589fd006627845db833d06a6228a11ec9fd006636ac4f042238c1e1f6a08ec3510bb504564f686bd023900ce4fe803308c900de71381f7132d00ce4fe89e9006e00d411189e50a0200cc2fb8559122624fc60789f5022a092c352864d047a27b2125c037006a088c4f28501006617dc2ac8913127e303c4fa8459022a151c34c875f0ece27e415389ed0d7e274c2c784f3080e1fe412587c8854f198424f8a490f8213bc153871488b3116450044658162005c4f4445993fa088c4f28501022a00d4019803708ca27d432a845888cb27f411189e50a02045401a8033006e30f44f6864d08b330fc660423d987a2802111c9fd0d3227a4500800980461614004411d93f203d45004115822a1b7c4fe411593fa1aec01a803713da30cc4a088a50dd627b435d80350062022e11e89d281131b2432f843f184a1ad42328c4b039e135428b81a0810f01fc040837907a901be56980f515a901b67b289e280d7088c01e8ef4809f1e2c33386b1023a1162026c2f91c79012e51c804b146a022c2da8a0c8097285c02580c30099012e51a80f51462012c026c08b0d45012e51a85cb0046287c50b84dd1436131c035806d009a01bc025804f1456021c044856b069604545118871002e2ebc4728a3c89bb28d40458f691419131e26e8a3486431f8428b81cf0d2105be0b78c80855f0a3c19041e781a610640f3408b946a022c511408d85d2) (ReplayFast.packedGroup 6 0x754677810f15e22a2c17380951c022bea04ac64d1b3615e203bc1f3156a21c4001860b00de13ec58481d519de043c5788a7311be01dc54582e71c022bec171864d011d01de00181f306ce07cc438810f15e2434458488df14e621e455a80030c1601bc27d81d519de2c444e28afb05c6008c4978bbb1966282c33f840f0a1e1282011c64d127625544bb802b1ef620542fe84dd1a3a0b5447b8a50800721c481881f3000600f44388b11158e33bc087802320aa07cc01e887116223c2454580c1156a26841c38f3a804700f4011886880db243c488890312f2324c296840f030d000e4388b11084e01bc5638b0903e62ad4677810f15e2271443c806d12f225dc0018931175615a42b58a5900ee2bec0b18975040210a404a8a7321a238bc29384a0812b1bac023835704a608e40fe8f1c80ef21c4588842710f22b1c0368979118a24440f98ab5000615ac52c80950ad2227c0378f3d19de043c082823100ee2a2c60984aa820b1b4c43c8871162207cc79e8b0903aa2ad4677810f15e22714539870d20aa434410183490cce2a2c510835505f208043e9409590e22c4456381f31e7a33bc3af82e304521b4c33382650d6610a421c82011dce156454580d70aea0d547a580d320aa0cd41e08c2280db21e4438806f162207cc0ea810f131235b41f4881915162a843af82e304520e8417c8c610da6199c1328f4b087201b4611845502920df2001c879158e2c2443881f303aa043c588897912ee25ec488894512b21444001876b085e12fc2618afb136e01dc53988df1b9901de0f98871162215d44d080948007043c57881f319de2ad4563887100de25e4482810703aa3cf45888427020a2444288842912f6256449888791612271403b849f0e5a0b4c0e38afb0da6000c21988e711ee099427387b084cb1d7c4d28228800721c458889110a2224140f98f3d03aa2ad4677810f15e227140018005081e194418483ec80ef043c57881f319de2ad4563887100de25e4482810703aa3cf45888427020a24442888931161223a403b872d038e10cc2078651061214ba0e3ca0b1611041e20885c7192504164bb891512f224142e4852d02b6168203bc8e9158e21c40378b1112f2244476e80d70a2225fc423897b10f2109c0f98f3d1612075455a8cef021e2bc44e28465020a296403b8a8b01c21a94255410588ca24141dc80d90e221614352876d076222040e387790a5e041c08283e680ef24c443881f31e7a2c240ea8ab519de043c57883550b2a01dc57d84330462103c32890d111be1a0203bcb091622193489686bd11020b940bb4023804615d403b42438d4611920f9cfa9031f21c48188dad04ca29cc438810f15e22c4457d82771ede07cc58482d500de1af432682e305e629644e2847d1e6a08141ef8ac7084e2394201888b1f6e322c4bf849d0486139c47b84dd0b5604dc0d4818e88fb2c4457d8f6f03e62c2416a86bd05c624fc5d5897b12ae0eec2208d1d0f6613743958e8c87bf142c4388b11021e1624179826514e62c2416a90b9009209dc7b78af115f61af41718429177217cc40a897b12b234743d9901b09ca0f7a193c4e700aa23fa132c87104ee3dbc037810f15e22c2457d86bd0c9a0b8c58885891f5a412454582650af20b9c67c897912ee246456388c5175613dc6368a3f186909de13b8ae485771934193884084ef043c89182bb0ea609dc5d442bb90e20b8c08782bb2246102c2e6904920aa09ec7f942bb9d0a2c24179887116223eb43758e3704ca2a2c15d8bc7206e17cc46289791ee90bce4d08db105e5068e0d18c2085e70bcc42b88710dca11f2179c6d310ad0926173824916bd043e6d5810f05e62b92087c871172e225c008902d14b22ad4545887116222b1c132810f1dbe00f41c380c0912f2e5c486835310e20044016c02d15c91f462c487d0906f18a472e473d857a373a386c87904521c32354c79717c2188c3548fae81df01fc1e380ee87f3198c1fc868e8bd305ac0cc450f817a03143e444e3892e32c225ac633106d12c656e8ae114ce138c82841978bc205d414d8069188612c431f8197096a14f42878fbd0c7e065c0ba8069023e0e64605841316f235ba0aac5e9132e175c7ce81550b591c4e3f0853e88df14046e98918856724bc3404291875233e212acc8b0e2508e6129829104a9052e44b806e811b202c68c84b680df0acc037873d159602c42378a6502962b3411c862b15a2154456b406f870a1cf406080b108de29940a58acd011a29f456b806f105630744ea408d870a2b5c39e80b104720304565846f14ca052c566806f08ba0b544158a4b069e023239ecad7159602c4037801b10561cf242cc0b1003a3dbc00d8d86908b1dac2c2475985f2199c42283450e86089413a8eb08e7b1e942378a6502962b3456882291ebd129e205902688df1bac7788aca88d73644347846f08d6315c3ac446b8d1e11bc235873d1cad0d1e7d884d083973da407a812d0021052e44b80b110b20c5c1d78e0f02962b3c56b806f0396226c41587671ed2205c4f984a682972b5c42c8e0f1496225c0588dab15722b2c3638347075e01bc61e883d10562b44060814b1e05226e532830b00dd216644b8a7d192a216244bc0171595216656b80f5172e0f32159c06f15ad072e56a8acb003a005c00d8d870161071e0e381cb0565)) (q (ReplayFast.packedGroup 6 0x197c363839d07990c46004832c851f0ba409c888122350396004885300ca052c28085471fe203d4114801d0012246417482e705d60bb43dd82530156104c6c190e112f2244414785691366154c21683110c520ec4167886b07c60d2c072428f8a8e0194004801d029614047f8891905ce094c17487bb0156360c07a841321c225e45d582eb128a08a41478253003a0cf41a487f70d763edc34f883918820aa45348b6914d90a3e00e8065029614047f8891905ce094c17487bb0156104c2a380091b0603d4870897917560bac14783e307620c444ba8ada851f0b3c16a831112ea310453441538156019417c841d132e17ac0aa8395068a202c338828f0702021c0a9441d81ea36c417c8809165a346420e40ab81ea02aa026c04d0eb110762c48dad0a8a3bdc75d867106890e6e7f8801d15b62b741a18abb0d7a1b341cd441381622c3a201c47708e61f22179c99705e50f5669e871b0e2e0f5426d837887e30e4c18743ed8cde3b5a188c68705da0c42002c211038a001463543df81ae31e20f4c77d03d220921dbc2ed0b950eb628b827516c105562f58154833b1384841862c81df0674077414b82962b5204cc0990fb50d9e27983358aee3cc2179c1450bf20bca188c50512310bfe27986db0f8109061d6858483f30dec1c183970331024617c82c1058a02441bd85e9067507561fe84130156209c3cb8cd683a7209c5b783c8831f0f0c17c87871a9238540ce81d482470bfc884411980062c32017c6c90cbe30e4017873b03f100be0c782fb08461b2432f81191ece16246538c390246384c3fc802f019618ba017c6c90846063c0918c4b0872074c120802e83f304643708f6683a704647ee84230d92197c61c84e91802133c251418f8d92197c2118c4b1bae074c32f87e70233108c08c818f0a822e5c586418f8b122152091c6c90cbe30e43a28dad161904664b58423194e1b2462581f91d26344c3f2865f187214cc0918119031e03348528b2b0792169a0c7c6c90cbe30e44b58423194e312c0fc8e930a66048c29b81451dee05d4406818f1619048e21187470f72033479c41198a6625ac21186c90cbe30e408c81070e9e012423c8ec8823314cc4b586c90846197c08c846b0092048c7358b0c82331b244b5865f18722c3400b89cf06220d6409181210232107459543118a6625ac2118ca70d92312c0fc8e931a26142c28681450cbe30e43cf8e0909a60c4477b8489023e1572184c71b0e2e420c26d8f1485f719944b442f3828a14f429f841f019601a2171c4cb0eca1612158c25315110aae19c859a84ef1044207892f0942282c2874253801229fa122c8011102176a0fed131056107ce62f8b6e83d30f1c1e2800f0f0e1cd45b784d90e320da440541d58e72366419d41c799de2acc27d80a2830f083c1d5831a80c3018425441618aee10fc3678c830886145c1db415b95f2043e0048adc8213005c56e4107966603342a041059f3a38cc4508c8c81ff11cc2e3859e8133047428b409597363502042c4410776137203bc00f0c1e3cc2037c09902b604f2020c07501fd00b638883e2805733bc41582e90ffe374453c897912ee22044a284fb0b3a082c557402988ee11cc12d87c88013005c058800301ea00a42c787f10fea1b7c375802b020611740208009036e2772004c0170162214403780170fea0cf40048859016203d441581090182006c7488229005a1c7c122406f802e002442c80b101ea29745348a6b10560ebc173864d0ece042440b8ce512f20d3435688808057000c2c787f5067a1fc437586df0d76005c014800910b201bc05880f500560c5c61680951fe208a403b8a6f14da29a45358a4110b620ac39084c9021203041a68a610d5a030c00582eb05da021410585a9128e0ec41d98bab107231da042c7211056132423b847301b618a447488f90862139c65240778b1e000c3f886eb0dbe00a40048017016203d403b8aed15ee217c04280c103d2058438f8282810b03d401580770b1e00a457b80170a32025457f87f10dbe2bb41148ff10fea0cf461686bb0012216403780b106ba3a441a6871f1562016c27d80c3125a24dc5c3894310ce22fc80782050e021c0c17680851d2e11dc2e588aa80ef03d404a82290b1e00ac3f886eb0dbe00a400b80b100ee2bd4575887b1056427c122871f1d2102562c787f10dd600a400480170162006c15581e880ef163c3fa833d185a1fc437586df0d76005c014800910b201bc05886ef0ec63fc403b82eb05da0ba40608e910e3e02548468ae910561eb42648d3712ae25542fe8bab128a059434e83f10e0102563b18603125a24bc4a1895504162da423a847708e618a42e588f91156139c13f87ae80ef005c05887630b1e1fc436f802900ee2ba44158f5e80ef005c05887630dde163c3fa833d185a1fc437586df0d7600a4004885900de03d403b882b012a030417d8108812b005c058882b0b1e1fc436f80290dde3fc43b186bb00122164748834d10761c7c36c8877193101de3908603169e24b428085070a122e1c4a18c35040a178c41b402d95062ba45358af715ea0b9c0f587eb0c062d3c49b84f70eb622fc5a28d2c8057163c6234003805a2b94001857d00ee310404a400b8d7a193448c8867127625dc45a802b1a422244220800b1071025600181f3156a21c4305806f09f6) (q (ReplayFast.packedGroup 6 0xf640088463046a14740b6814900f203d401e86b907fe1c741398373104a0cb409641378a86001c05583d90022118c11a851d02da052403c80971f8a04da0a4c73d1fb20dfa09bc0f500221cec01e800705ca0cb409b41438fca396a03cc7e300f104de0a580b10ffa094c6778de515522b6c56e84fb075e19346c6412d87d6094c09682e7000104b621c80ee8003360c5a0814b01621ff4129812b0f363e7c521897910ea23144888add00022aec76a855513020cca077ceef0d6103b62af85670b0213d2055c0ab07b214744b7816d08c502ae008803d04ea0a9c404406789c21354320404d84da0dec1bf87e30a86412c59c83ff01d900361e383c5001900e607a8002802313140014007800e004401c827b0bae000a01cc01100ca000a008c00300220f0c01c8bc5000e1314055403980220f0c00382f9009a04dc03388251abe265c26284e101de0e5462780390155019e0038137028a0134008801700ce04b41e182f91bf630bc0b6819906760af4115885d04f104de026800705f20554001412d82f20e7a026c01100060f0c00b8007104a357c21784c50d521e546a48e151a361ce2008c0071f5a000c07a8311025a001c008804d084d00460018011025a001c17c80f51f5a16240fd82f302a60e543a1826d053a210c170412d8006001c17c8011068a197c09689cf0b121b7c1a340118006001c17c815500222dc4285802f0fa100460038fad0022001c17c800302aa0c4407a80090236048e114841c823702447b58be303fd024633781228023000c18880f50012052c05887fd000e0be4100822503b6075c10b87e709ee39942858011004e013c630830912ee25ec38f83d9122a2564694896f06620ca409785a508e21c743af815b02ee423c3ae404f804e000c07a80b10ffa08a48708d51169618e44bd816312b21a2a013c00301ea1afc3ae8ae90d8229a2008c00705f2000c0ed87e70a1608940aa87d0800f000c20a80f50012001c08d8aa9004e02ac18880110839009e0038143001200f417c8027009e0f0c4128d5f01de3522027c39d0161009e01e8a1c800f00f40a1800901ea10540a5819d000e013c0488d9f004e2094058831115c21ff456d8aa9135a246c5338add1bca2d9c2508022804f10542f880091f3e00f407a814b19de0e841e180b10622360c3fe881912f225dc482887517562b740008de515c2009c53386c1040a2b6c13b8706812300f409b83bf012104de20a80071b3e01240a180090ebe00f40a4804f045604dc1d083c10786343400780b10622360c26a881d08d225e420589050e0d04de17c8137067505266578e42826f00f40488415000e367c024804f028603d417c89a303f243241be870f1f3a1f9c057855b082e357c841404f800e00f40a1800902960be442e8667195e04dc02780b10622189c3fe8da11f3e05243af84310012001c17c885d0cce00f40a18caf026e013c3138da10292105419d86af08c603547ce84af09663e0a0a4c2f91e961ac46118439029202bc1be81a5072e06ea09bc667000e0f041df844e812b025472f40078da6001a06acd4b096d01b67ce83d919b1001e003866d0cde1f8420a8009007a219423180d5026e01b406b814300123e7c01e814b07420f0c19580b106221fd427e8c5080db118c004803d082a001c3f0866f0cda067443280d5026e035c2e281431f3e2d040a58cef05f207e4387882501620c446c18adb15522aec0368554826f118c17c80b502da147450385ed06d60dc45ba833b0e320244115400781ea105435d803d02862d04004814b05f21f9c6578137180e0cf41aa87ef1f3e118c61685c503220e841e083bf0786003c05883111b061ff4806897912ee25ec4bf8911122a256456e85a115763504216800715c1064617c833b137608ac28e827306c504de01e8143195e03d400480af08020fec0e5813706aa1fbc7d88f5b08ce118c0408190839700f40a18caf015e0f044328f5a826f105401e82f903f2369c139822a800f299c3b384bb07421ff4377812f026e09641b480070b3e171455d880f0e3e20fa09bcb6107b20e02003cbab14ce0b541028c99093611ec47a88ef000e04dc2c2820910c1009e5308aab154a07ac013419d801200f401f4143882a00f40a1819d0dbe121a0cec19d0c4a02aa0cec1cb0287002407a8415063e050c08d80ab062210720a1c57d063e002407a8415007a050c0ce8cd11c8219b423080f70e7e10ec1f6807f0782052464d43ed80120034791862c833b03d41d6851704ea0fb482682a7012210bc3d041438e860f640ff84550fc2145c28a8275024634a48268dfb066210ec2b2819d028511561ec851d05f2334472080798cda1c2c03c8380882b000c004823517fa00f42178463082910be23180aa882b052c0588311001210bc3398d671ed215a46c18b410ffa03d48708977122a25e44888905001233bc56e8adf155226b455d80a301fe268473182ed05d61c1c2168414885f00241888353046633bc0a580b115b62b7456f8aa912be13ec07a800915c21af44d68d2b1976033c6db897912fe027417689311756211c182439d800603d4114831105f200240a5851f0ffa0e746d0831f1f3e10bc1a98ced0863035c4d98aba885f000c07a84278452002420ecae115b6107456f431f8da6187418f441d9ebe299a1cec2f901ea) (ReplayFast.packedGroup 6 0x2194526403d8012009c67780010879009e0048a4d0b1a299c00180f50a3200040608349004e2b740168413003a36c428582531a6609245cb8ada805b39643b38dbf1ba1009e0048a4d0b1a36c4129801f174e214a00fc00914ce000c07a8519003e2e9c56d401f80120004060838705aa07ac4a6877115be0b2c209401d8012293434c8001003a230c4d088651759007660d89a10d32002403a80010182299c432800d007e276456d4017801200043c240118442022a006c0010555001e0e8828a800300e40008009065a01d4013801f001a001c43c8d4f07422b840088aa915920e6a008c00100120cb403a8027000e007c0068d4f07422b844d68abb10f22b7456f86550b3612ec1148253067e0b9c0a5851f0fda00b42378adb118624ec35e82548003016400b8003001208d40088d970001004600f810e80030004006800915bd00060068011000603d41148059007a00245708027168233bc00f800119ce19cc003801d04a60d74036859b097602347ce849505ce1af44408919128e255c49d8b690f5637043448e97115e23f4273401180b2004200bc04f002e00340008673000603d4091404f80b200f40a5802719de003400f800119ce19cc003801d04a602c41d78f430bee206467c89790012013c46283191dd5016601c85b5001a08a402c801f0002339c3398007004e007412986bf001201e480d806502961a0c28082e70fd6023c0358a6e80f3007c00086bf001a08a400384b080b3000400f800d15ea00e41148af70b6a3cb2000c01f0002104c084803900f200042098003002e009c00f800d000e094c3b483a115922b8457585af067e01642da8a6880f30004209801715b600b60018007034d000600f8007004e00344098003001203d40328d83005a01e40008adc80f3001c1738252805b009c0048abb000e094c0018009004e007c006801d075e03d48068977122a019457088131b06052c1ae8501005a171403c8027003e1f44574407986ba001c129800d003a000c032814b003e009c00483af01ea40344bb89151026360c5708501005a1714173822900f2025c3e88aea812f138c05140798e3e0034032814b0a02009c00f801d000e094c1d780f5201a25fc4238977122a25e44628ae11026360c1ae8c6d1e0a00b434285c5101e0e143e880e4804f00e47b48dab003e00340038253045201e42858573012e21e41a68add004e2b6c15d8a66812f00246d5800d04523da420e407980122aa401e814b19de3da400f800d003a001c27d82ac80db001c1298009001a00f40a584fb19de007c7f8801d01620cb4173891912ee1862035c72114d900b62cf849700dd007e6d6800704a600440018009003e189413185f3005a08d465c880d070a099c55d402d800e37dc1ac8d92803f000c07a80091fea001c12980b1001a08a400e83af102e25e400180f500122b84498801f001a0f3467d401f800e094c058800d0022000c07a8229001200f40a584fb19de00747fa8f6900d6360c4bc89770136231404f85c70b922aec56f89ad1dd6038410a82e7072237d43e4401180122aa2006c009000601e4006832d005a004401e814b00f2003405887fd000e035400f80f508c6202c11a8385012e1e6c40a86670ebe01b204bc03d000e094c1ae897f108e2b840a58cef075e0cfc1f182d50d5a01ba006c097001a2844413402d8be600b40768412805b007c405800704a6004401e814b075e0cfc17389ad0bfa17ec07a8ae115521ff41c28f9d092a02ac40b897912fe22e44238de7005902ae1cb80ab00f2145c07a875f1bca199c3f3836d1f0101e603c80d58b8a118a04fc0b102961ff4129898912fe211c4bc88c511720ebc67780dd013e0b9c516833f02560d5c10081e107c61b541274079802201e411a8462813700f45a0814b19de001c129835d013501e600f8011007a035403c8add1b9216e203cc079025a004401e8b4101ea052c677800704a60d74058809b95c201be3fe82e7067e262478084ab194625e44bb8685039222e448a85a10b3e026c0c283f50b9621f403783f10279035603c8011007a007c003880b070a0352096c011007a17cc6c180ed9046003441340018d32052c67780b100021ff44b689770f35035607a8ae104a60b9c34c8b41029633bc01f802701aa02c400087fd14ce1d9c32b808e81ab2b8456d825314ce193411d840880f3004401e8b41003e03d400382531fea00fc231880b046a0e141b78add15b619340a0840914cd007e05580f5002200f400382530e3e0f6428e873b00f2118c11a816d0292007c3f380d507023d0428b83a10e1203b41b78add15b62e3453340ef85ce2202076c03d000e0e84570814b19de094c0588d830ffa0cbc1968819025a25dc07680ef036e0b9c123896d000103b675f8446803f1474231816d07b203d400387e5026e1c241bf82c7001a007c0a1808109c2137c07641438e12004401e87a10f9a050a00fc011007a052c09b851d08c605b41ec870906fe003405887fd07421d7c2a183eb05ca17140ab873b000e0d745a08d8302a6207c2ee897912ee23144888df7122a16846778a43157622a400f8e2108b1054e01e80f5000e0552006c791001904de2a183eb05ca147400880ab07b201e407a803d000e04dc0a98155104a208c1b9826100190556196800082a704dc2a180070156))))) (q (q (q (ReplayFast.packedGroup 6 0xaf40ad8e4703c228b445a88cd0c42248a15ec65522850aee047806b09f61eec1c383f30562016406e8408855b0d841af8139026a1bcc12e8465103e17ec26e42ab8a8a14f405b87e10d2a203c056853a854f00fc38f828302310a761c387ba85171b04047403b8cbe1b2c13c8d77043e2c54347879507ee2de41e480d300760cea13dc16f023101f610f807c84f3199467e41d389ba074a13bc65f0d963e52139c50b1bb1099e17487ba83a71c943918464831f074c0c78ec480ab01544a78730829707fc823814a84cb36a467190b303f9098e33586690191098615880ad05ce3b6a12ac35f06ca1e2c09c858484a7200448a825308ee167a129c915123208dc17a86aa84a301e403a872100b102be12580af066d05be364865f02dd093e0e989cb0c45092634786950dc6271a123c06d05621eec06e850116e508f6174915a84771eb424e87b2847306cc4c28808846b161c0db81688463022c04c41a792ea327c47240938b22011c23386fb09e213ac0498f9d02ed02763f4809c804b00940d340418fba01020cbc197050508be41590bc833313640cc40bb8ad602ea07fc80101fd060e1e181828457018c81f42298b2e18c2113c5970bd900562cb80148413165c24742058b2e124a0a5c5c1029507fe2dd814a83fb16f40a5414f829e052a0a3c147029505360a6814a83f716cc0a541f98902052a0f9c60d029507a6304814a83b7181c0a541d98ba6052a0eac5d1029507462e7814a8397122c0a541c7891a052a0ddc485029501ee03d814a8373144c0a541b78a1a052a04ec6bd0139069e3f68276834b200c1da40039002000a020c7d70081065e0cb8e7e83471fb45c041678fda059a0cec0250efd06662c884d6810b1ff404240bb89fe02ea0cac583037103fe27d80fe8043008428741918ffa11020c4c82b1121060e60a81d482ef0be41bc41738f0613b20b6c58b0a35034633280d082b3199c5a941559002178a0a9c66519590546333822682931fac50541438cd621ca0a0c1951f7904f63198c968263011c36b8130825b3e3c0d1812c826f16fc0a54131843e0bf40ec823905be347a08ec0f3023a145c3ed87410116086c3df812d057e0b1c3f180d307fe1c72096c0f306a20cda095c6630cca03da091c07502b6023c36080d48003000423f4115800207f2087c001038d0426000907e81eb000469c40ed800208f2025c001009503960008ee281bb000472240d580023652060c001223102c60008d78815b000481c40ab80022642051c0012129027e0008dd4813700044fd409780020d6a047c00114e1023600089c080f30004580407580022c1a036c001158901ae0008ab280cb000452b405980022bba027c0010dd901260008b128083167c2d181891e9d00fe0008ae2807b0004586873510163a7c39a81e90efa01d40bc839905260a340f98f810cda314c2ec40398dd2331a013c0010261007e3fe85a4803b00044e08a9f160204ec09a8402802f162c268400d85de3aac63c400980ea052a001c7030f9e1c02000c009004e00e4570800314ce0004060800d01620cb40168ae502b228cc56e8cef10a620d40328d82801b00040608009070e0034001801702060d640138abb00722b84533834f0092007c00e803f02a21b1c03a800121ee2aa466d840b007900fe004800314ce005c1a7803915c2009c55d801f003a0004060807502961404081804915ba20cc0a880410e662b7c6b588b4803b01d40a5850100020304402838721ee0b5456d885303d625347d98adf07423b0c00e401f8012000c53380390002030403a814b100a009c55d850110f2013c56f82cb007e007a027c0390012000c5338ae10002030403a814b100a009c55d8501070e003400b810306b243dc1a78049129a2b6c4198b970dbe2aa43998cdb116a102c01e915715b900f632f8dd7195e1b9a013c00900722b8400680170006299c081800101820d647008add005a104c6758adf129a36ac56d400d8012009c004800d01620004060800314ce00f446e8e58807b002400080c10006299c48690f515b5009e01c8ae0801b000406080750296201400680090006299c3f986df0da6007e56d801d83c62b72006c009003a00246c98add0fb2005c0018a67069e26b400080c100722b8416a86c1001a02c41d48de51ba225e44bd897f17562564423869d0d3e08bc3d983e307ce082425f849d0f1606a42c2400d8012003200ec32d001b1fd403a814b0a0213ec55d85731551000e7b48039179e00740048abb002e040c00080c11a663c5c4628979000602c419687ff2019000e00e80030002030403a814b100a002400b8d3315ba040c006803f15b619341a1401d80122aec00b80010182007400f82531a660e1c76f85b51551007e36a8182803b000c0048abb0162000406083a9065a1b5400b810301ea2b8400e806504a2052c4bc88c51e2e0d4c118856909fa025406b8429060d007607a8009157602c400080c107520cb436a80170206199c2ba8115079e3c5c05688c512f2397c65a8d6d02961d7c13285f30d6610e410c908100f606942de81730375005e0048a4d1342000c07a8009149a00040608a67004e33bc55490f7070e0d2401e80750296005c40284fb0e3e013c129801d0b02007c56e82ad130600fc56d401d807a000c0048a4d003a37dc56e404f8012) (ReplayFast.packedGroup 6 0x2e4c3dd41239f3a108427884b9040a006433183f90dc60282076c7fb0a3e33bc04685c50bca094c11b87bb025e3e741be40b380f2056c32a851f19de02340048e91101206d422b83c9100217143ce8827053e0e1c17485f31102091448e83a7046e20c42cf403b8e3e015413d8250800f0154128811900c21c7c04180ed0246197c68986c9190200ec11286910842106c00380d3026a1eec6688f9d01660e0209ac35d01ca147c677809e8247046401f81230e3e3a443dd412380f2056c32a805501da104c403801100da13e403a80f9948e3742079c5f704a503b625d801100da13e428f8cef00f2015403a87230e4a094408c803f011a1c7c0048e911012185422b882702de20042e283a102b60ba41c380ed0caa2344147903b06be04d412e81d28077197c01d86cb00f903462bb82ca802300fc0308011010602042758577084a03cc03b401180f2015403a872304a20464030803f0e3e0adc00884290526104c403807500f210fc2bb843702b6034c07c80d10fc204ac3ea833b0ac2039400782010be6086c0918c9f143103e621f815b08521aec371808f082631f45d58957127e25ec3fd807501ca0b540c48e1d1a561ecc1d984c1105d034606984130d221a3c21080e501a238741d487bb19a23e746a1851681a301d4360808f0fce09e428b40118e3e018402a8251007e15dc165808f056e0a4c209851f19de01d4170801101f204ac00780d100aa039416b40118ac60cec2b280110a2d0b863f282e505f21d043dd80651cb20e1c40d88dc81a3034466842dd870e258215bc055007e0184149851f19de01e4128831d01ca0adc16bc05504a2018401f871f0aee027c165c6e304f2145c2b1812b1a4e03da15bc29301ca0c743dd83a1082601d438f8429087e10dc0ad80d31c3a3c4435d86c10f5225e44bf808f1756211c13c8387181e03dc1f1820113a10a4e1e48bee84df053c0fe41d98fb61f547de864282e713cc3e387c105261ba416e40d18fca145c13790931c7203cc068405580aa046202fc65f0d8a05cc03f805f05ba13cc3e2417392a2017c7a5800f09de36043e240b58a3e33bc65f89d880ab1c7c404871f016a05cc01f811903aa17840358cef132601e40ec8413016a1714030815b0002015415b85f7059601b215bc65504fa02341298289982a1eea129c4fb0ff60ea440f8977122a03fc129405580f2056c32a81d90826000401f811903aa178403584fb132609f467787fb016a1714030871f0be6317c30782b705120a4c02a82e500b21c9c16b8977103e0e841d4837b0f750b5e27d808d122a094c11b87bb025e0e02165c081084a03cc1b340b5807e0b8405a42c58d8a45446de40b5807e02d431a85f30b8a01e4046871f19de01ac16581db0c22022c309880109f6104c08c899304fa0b5c3e387cb0ebe25440ad86550db6016439382c48597018401f82b500f200fc05a85f319de0bfc40082ef00d601b427c86350b8a023438f84130232264c02a827d00b2037439382cb0f760ea41298977103e1d7c36787c085df00fc05a86350b8a0bbc17fc1d502310bbe03c815b0caa01ac03684f919de17cc046871f10020764209822900020ddc3e086db023201643938729058b0b2c3dd83a904a63d120ecc061056a00fa05ac1d9016a0b1408c80558ce601ac03684f919de17143d28061007e01e404682b503aa264c41e8413100209f43dd85f707520e1c1748055056e03fc37b892111aa0d7a162c1d900d602d403684f919de1714030803f00f2046406e82b503aa264c20985f7056e0b2c13342b79002220448e85a10b3e04bc3788f4707420ea43dd82f91d3102d60ec806b19de1714030803f00f2023438f82b70232016415a81d50e4e1ca42098801182a202c3dd838507520ba407680b4856f018401f871f02320adc0b082b50f460bfa15bc061007e15dc03f89930e3e0b143ed80f30fca145c15b85651b1e11247be42c589e63cc2068c0d1012d0ade19d8221058a0adc28b85610c7a1f1a0ecc2e1007d07460e881d900d10b862f0811885bf1b7404742d989de07a432242858cb60a12030c061007e046416c883d04a10b6603081190597305401f42bf89e632aa156c3ff1ca10a9e2f981fc80ab13ec02a85c9026a03b4468891d06ca1be42d142858cba0082076c4fb1bea220432e86f70dea1aac46940b591a225e4156406199e21eec1f982a700d633bc1588079011a1c7c1d180ad070e02d412880750ce60464392872300c2104c07288071e0632844bc88b91bea37b4353831280c319cc3dd838705620e8c0358cef011a002427d816f02b619548a18923047a2dcc45a80c5041a018451640b5823200fc38f80b503aa202205ac7bb070e02b415883a319e20fcc153806b19de01e4046871f09f60afc165815b0caa043c076828f047a22040068b73127622d405b80c511a2035c107820d145a02ac1af81e1050a04bc37980b50e4e19dc01084650d3a10ac26e40b580b21b7413c86910fc21f8c33180b485970afc11982a700d613ec3dd8387015a0ac41d18cf107e633bc01f8079011a1a6416c841305962e4c491888116e625dc45a88d1145a0d7c14281bf0e4e0ab2165c7bb070e0ac41d18cf107e60a9c677807901ba1bdc723835f03c237fc46842bf854e01ac27d87bb070e0ac41d18cf107e633bc03c808f0576)) (q (ReplayFast.packedGroup 6 0x23c12c821700fa077c0248072802301b404381b7082617dc3fe805900ea02340848145037a01941a580110f760ba41c383a91ada02e467c897912ee25fc32786511172233c42385cb061a0d7c1f188ab059e062a008c05900da01d42098109010e051400c81b70bc2005c2c181e7020625e4498801100c609d42a2840b083e3e7440780130e3e032c669815a802301b4209810312ee2514032805900ea023400380790022082c02480db02b501fe112811b00fb0d44098401180321f8411280af012e1b5c03e807f077e0042043c5e1002e160c0f38b3d1a5a14f40848419009e1eec04f841300da016417487ff070e0ea404380cd0192011c1a8819503e2067a043c0b700ca38dc1a58edb116a2ebc72f82a71031013e2f085830a7a106420f8d2d167a079c7ce880f0296131406680c9019e06a40ac8095010e0a6414a84eb03d207fc32082ad0242047c2368605009d052e29e8419083e018c71b81a8820717dc3fe83e918c2201a067c26319a1025640782af02ed005e2f080171cfe20240528095130a05c42c18e9c814b142c2b7861103c9025600b85e11012388c73f80090b060bcc0cb85450e260064211841f168e0ce40348757041205c4321861711c22252019c80502fd005e2f081af0b0e005c27982390c91005e0d785870bc2005c28585ef104215c441680cd0816106408480c9014a104c04a8deb0296027c1588033019d02962f085ef0ae2106406480cd104201a428584c50a3a19bc135871b0e2e2d7410481db147607f484180a4812b01a42a18f9d04d2021c1bd81db065e12440ff4017835e0ac42098075012a00bc00b815b0616023a04ac1c505620b9c0368075082602c404681af020602b42f0851f021201640fa87e109ee06dc0a287fd0bee266c67c81bd1e020154100865101c2056c31489170ada025421486b50dae046c04f41f5882606bc2c385e1117a14f426280b7019a10643dd8013032a03243ff8387051a19bc1308f8103ea22d20e2c2b105ce01b403a8413016206bc2c380ad0bc201e440387fb1e0632844bc88b9118a31b407081c5084605b459982aa838b01e400384e30ff63c0c4bb8503128a25e4046805901ba18ac5b48881055207142a7854d197a12d20facbaf0ebe3bd20d7c5e10b0606bc0e5c4f31c4a19240b8880c835f160c05685e1056202c4209806500ea072c0368e83105a066c71b81090ffa06bc03187bb070e2dfc6b28de30be628ec0ad41af905a04242b884191042142c0d481af08be1eea0e5c2e700ca160c2f08d311186231460d89791e06397c03c81b7167a34b408480b700c60a7418741af90521cdc7ea41a99f3a150c0ac8e9b101d018e71b806302ea0e5477b82f280c7004c4b7806305e505a6285856f02d1033e02c87fd00ea01e4003880701ba116c067859900c1066e0db85e11d06076c71b81fc82f70f8c1f281a90395052e0db814b0a7d032e0fa8209019606bc0bd89a30336346a0fac5b110d9021e13485ad010e00520a5c1b70296099429e41e5a24215820e9ce7f007d067e10b8ed3066e09340cf82b907a507463198898839706ac388417d875609020acc75700d2265c29f8175101d00a640086ef000e023438080290e05054e03584fb19de20043778007011a218c4408f47129224741de870300061724203415185621eec6788f48826b007418185f321d503ce1d487fb103e094c4bb825b128a1a3200ec01d02b61b3c27986ef02a6037409a81510f7600740ad89930e9a09f42f0806b19de07542e287c10ebe058404680f300d9054e00e815b13261d342f2865f0d8a279a09ac01d02b6264c3a681351c8e197c3628277191e07d416284491c3504d60a8801d02b607542f089930ff633bc03584fb19e21bbc06e8867116a22044a3805905621eec003808d026a02b46f681530ebe25440be800282a71d343e182db057505464c9874d1d2104d635d86d106ea023a00ec76f0caa07542f0806b09f6264c13e8cef0b8a1fec3778007011a04d444088d1128e1c043468477182a1eec1d4825304be17f400e413593261d34748826682472024406829b03fe07f45ba8f8c81fb072c0ff401d8f7601e4003870304ba1c04046800308ea00741c58e73009500ce019804881f3422462e800f00f607cc0ff403b839608ac62e803a81db1db442240e38c1e11140ac855f0432145a065c00f04e20542059c0e301c2012a030c2e71232219c4318c8912aa25dc49689490f5a2864593867d19521c0c10582a503ca0fba02ac64d0ece36d201dc1d100f6072c0f481fe806f108c3718119006e1fe401d889d0d261d3c116403b823200dc3fc82fb0cc6032c5998808802f1b8c0178047002d001e38f803f0232001c141806a802303f468d40078e3e00fc0308055023201e403a8725002201b427c8007007602cc20980ed063a03e43dd40ed8e3e00fc030805504a2046403c80750e4a004403684f9000e00ec05980e508261e640ad87610caa03b40ea880f01f21eec7ce83950ff6108427884b908e207e4091825904921c143f08665129209bc4bd83d682470be41c1814d029e003c0a9822105420b2207cc15b0ec2195403684f901f103b638f803f00c20154128811900f201d4392801100da13e4003803b01660394209815b0ec2195428f8cef0bee0fa46db897705ca2454076880f0246) (q (ReplayFast.packedGroup 6 0x1cb41c28071012a203c2ff84bd1721002e18b80751ba225fc4238979175625dc036806b09f201640468cef04660064024815b0c9a3484645800b12310066488890512620ea4036806b09f201d40468cef0cce1b5c10f807d0d6a028c03280190852398c2ab85ff01b2161426e864b01fa0262021c7bb1ba225fc423897b12b225e4462889f0752023467882b1194222047c28d310392193432880e10c962134443804300a212d436182d5193219d411f4051859e36ec0af8180805701b403a8035016e00143af87670ed61db40ad866700a225e4015866700da004403584f900b2039467780b3118a33c415888811f0a194c0484051800a01d43b3815b0cce1d7c01580750eda1dac07280a509ba22142bf884f0f7603b41d487670ebe004403584f900b2023405b8cef01720ac404b805111b2026c3d383e702be0e2402281ad082202ec3258ffc817300140ad866701ca004467780b3824a027a028c0750eda1dac07280a509ba1eec0768d6d002201ac67780510466027a04bc2b119e21eec598849910ce3e14048c651016501461588cf1110a1eec1d484f9011a02dc048892d1202236404c856b0a9636e400688c30c96233c04b8051035a31a204cc4f902ba1e241c484110cf614bc05e864a81230ac467880b7019e219a00cc06b00da13e4051801880e308ec05c404f8b0a137424f87890822334a01ac01b000900ae0568349009d009e0dd84b8800b03940088005004e01e42098075100e016406e87bb0752116c0158090805f10fc10e808b0069009e002801108260394035880701ba01b43dd8cb509f2291a005c2f505ee04f2002c413000e001406d80491fe201c403a805900160cf41a5802f0159002e03c87fb02b60044035808d04660394677800b12f225dc4bd8931004e024c29082a30cf60b9c1768211081e0742005c0e500f2056c26487fb011a08cc82f8547199228640c480b107660ebc2f983db0afe026427d806501f2030c49d800b01aa0bac41c40db80c201c603a807900b208bc0474061887e15dc01a81430dae184c045844301e208742a1909d01ee0b0431d8382800b004400380e519de036c7f88049011a01e4209807500d6201c02c806d02b61fec11784c909f200144bc897712f624c407c895918de23ec3db400580f213e403a88070ff601840ad84c9011a0fa408581890b0a01c42bf88ef113203e449d80d510720014632894681f324bc48c8d3b081e01fa06dc35d01ca33bc03c841300ea01ac403805901ba01b43fd822f011e03e407e89791e06036c058807d014503f627c89051172220417382b100fa0194061834b1cea19e40ce40db811e13e420987fb00ea02340728f03031214ac08583a1016213746b188b700fa036c425833d01ae019420780450186044207cc06d00d613e43fd8075011a33bc03082b100fa028c03283b901862cec20780db12f225dc4bd888118ca25144ac807f16d21eb4455827e81b71fec34c8f03031214ac1d0857f116e23ac03f80d7086631c2054c8f70151003e0ea81b9005a032c0ed81fd01fa071c1ca826d029a003c0a7854306f60b1c83d40cf8ca2194c3dd80b7175e2cc405281890afe02cc18a8bdf064503360dc802d038e120a065c99303b606e401681fd0376051c03440c99ba2205c3fe803b02fd02e619387b2816f1ffc0bf40a98f1202a2057c4fb082239ea054c4e70e221ed2052c601112635b40bf40978f160e2409983608077198439d803b03aa025407c81bb1f3902560ea880e812725140878529012311c4016402f9d7a08c4032402d83b607540dc81fe803313340324011805a13142568d070022002401f85e11c460e640ba81710b06190c17987130c2a185c00c82710412238438e402d807e00442f08e7f1c46160c05281970a8a108c78380a9073213cc0b8864880230044072803f182a13cc01685e10b0600bc13985ef0c92033408b81d3130a33cc5c7844d0f95021e3af842905e1020e0f08c8c80ff0bac1db4073811a001c03c87610005018e40281392121013e092808e806f0e941c6401780fa0192009c5c31692061a008c03f0bc2005c00882b51cfe060c711880907fa341c034875702ea160c21185408023004c0b48010802700442f081c1002500be11a85870bc217542798649036606c44c282291c56020c2708172802700444b28c15005e08d40848012805f0044016c5e10b06072a009c41300da1eec06e82e905210046008850b167a005c00880130bc215bc285853d162e0fdc06987d50446003c74180c9044242941df8de1025a042404f40138022142c59e80111d06005c2b7850b0faa3d540cd85e10a7a02dc009802d0be6104c02c80650f761ff41a582e9070e0ea45f38eda805b12942af40138a16013a008c0170bc2160c0f380870fc2051400884230a8a363c009816d020e4404034853509e2073c1a090a503324132009c5830bc200442118545006e00bc0438145002e079c04b8e371dee092c0ba81d70702104c03a815b011e00b43dd4011810e05140db84f70fc2005c084841300ea01b402c87fd0bee004400987bb013e0ba403e805502b5004e3fe805900ea04242f080170b06079c08189791262004c03f804902b6069c0b1864d0852080408d809106a2024c0f084a6802725dc4a289791262016403a800700f203744038f5f16d2) (ReplayFast.packedGroup 6 0x33448418517075a413400a40258e76198406686e3004e00da00cc02302b61d9c035808d0aee33bc00380790ff6195401587bb004a006427d808f05160b5464c84c91a6e255c4aa85fd175622044a2816508ee14a2015c3a905d200ba00cc23300f21fec0038767062e01ac046854719de0d74012802b00ca00641d983b100760bac176803512ee2514294815508ee012a01ac3b107661fec3b383bb010a131c2bf884b11ee21fc4378045006900ee1a584fb0caa22043ef8947117e1a342948de710920a043c9403581860d2c176807f01d211dc29489471296251443a88b312aa04341ee81ab0f6201042e384e680330d2c03c8655000e1d9c046802f1e06101417582ed12fe11d4239884702f60e4c1c88402802f01d4209800b000a03940088cef01620ac400b815b0ece02b4173830b011e1b8c017873b0cc20324646801912f207841c28d4c805f001c03c87fb1e06024c4bb40178016001400b8035005d008e2bb86c90886034c0114037991a034400c8257086e10ec6838208806b198439d85771c6a1b2421f80890f1a323422180710842082412b402f8aee38d4364843f0cbe1ad44b187490a2e0c84040842501f61d4459989930366019a00ac02700761cec2bb80151c6634a44c985e70a2e013200ac6611f3a0e5c21080a1002a4322015c2f91f1e0efc11840258372076c668812b0ac1008e364843f190630a200cc80f11421a4200bc00b0aee00143648089088610842a18f9d0d9210fc32f806107a20b0a005c00501ca0044677800b00460cf401280170e76198400c841300ea01ac3dd815b016e0ea43b3881712f222e404f86e305ba09e4646868f00ca07dc20d8591008e10d407580c70251008e005800501ca0044677841300ea01ac03684f9004a1eec1d480170032056c3b38cb512f225dc4bf88b9108e008c1c382e91d2a33744f78a79032604ec22940238e761eec04a83850046027a00bc4130f760ea4008806b00da13e403a80e519de01e47818977002e056c32a8b92802f104c3dd83a900ea039403c8f0312f222e4008806b19de1eec072809f05ba005a012c83d000900660128018804f198439d86e30eaa0412012c6610e761b246408c8d0842106c12b88e30411008e66e86e3010500660ea873b0046025433086c9190232345b6841b04ae05c4069885d00f607ec641844b0949002e05680050ce603940088cef082601d4035806d01620ac400587bb19e202dc00c8079004a397c4cd8cf912f225dc4bf88b9118a233c4238c7901c20e1c74a819319ba0d7c22981be804b0014330873b082602dc008806b01ca33bc0ea8095070a008c04f8edf0dc609e40328c8d16da01ec2c88047064a05c40b5812703fa035c180402389e210840134019811a0062005c01100d613e415880b100ea104c046800501ca33bc1ae80230076002c3fe8e5f0bee056c4bc897f1e0201bc14386590cae0b9c45c884701c217242e381930f91008e15880b1002201ac03a8413011a0394677807900333c0c4bf884709f21fec4bb821512f2231445c82e71e0a31b47738cd50a0622046f380e10b5618cc32a8885113201440d68ccf0425003e330873b12e21c5c4c9824920d238ca005c0050cc21cec3648c81191a108420d8f9d020a150c4e383d4800b0014005800f00320d2c1a48065023a023a00cc0ad001f0164008806b00ea104c002800b0aee0394677802f006e056c3b3864d001e1eec65a897912ee2eac4ba842900e213ec5c9400f80b200dc0ad864d00d601d4046803519de003c3fe84fb0032220402a886712ae25e42fd85fd125a22d40c48de7005500663fe864d0ece0bac00c8023004a07ac159401985da0bac27d87fd062e0234047811d00ca030c00c8d21127624fc5d5892f120625ec4ab819107760624015804b0b92010a00cc2ed05d613ec3b3807d12f225dc4bd897f126224145d5891512b2211c0a48975060a022c2988019107217f404e407d8ffa06441dd8189107100be02c801100d601d4209800b0aee00140728cef01620ac403e80b70f7633c4017815b0c9a378c4bc88c51756220463c897509f6035c21481db0ac900be67887bb082602dc158802f102e32844bc8201118a0f7c048402f8ebe00bc04f407d856202c402c801100d601d42098005001600d40728cef001e1ff427d807d102e25e404b815b0c9a03ba04bc0b108260014005800f0ffa039401a807500b20ac403e881712fe211c4bc88c51172004403584fb011a33bc030808f03d6080c1738de71dce28242fd85fd040d01f6209875f0ece056c030807d011e080416a81eb229e3b9a045c7fd0bf6130c2cf40718372076c2af4037806e022c03840918bbe01f4045c78f011501f621f8e1680e300dc2c985de806f199c01b4043881e14c201bc43f190a38ec28b808b164900d62bb86bb009203d421f866701c61ddc0d0400f81961d0c007400b8016104a015c4dd009e014c0544019859e18dc1c9807080170014072801119de00d4035806d0f7613e4015800b067a02b404f80751ba225dc02c801902b619345c940198cce1b5c10f82fd0fa5002e03a80350f7600ac6e8897f108e01b4008806b09f2016405b800501ca33bc021801900160e1c01b401980ea1eec6e8897f108e25ec4ac8977122a0ea402c808d016e03d404782d519321ecc1f1815f0e3e)))) (q (q (ReplayFast.packedGroup 6 0x13ec046867319de05bc599805702ae05c4053806d0e5e00644618f050036171c00f88b51172233449185db0cb6197400e401f80a60e8c397801911863c146808c7311b63b7c1738a2d0d4e007c32d85cb0b562224446818103de0b541f0401f8b8e13ec0e68881048a1034468801d8bea069200dc08d07461cbc00c88c31e0a243c17384fb003622d4466892306be196c32e825b00b9006e04683a30e5e00644618f051a0231cc48788db1dbe0b9c27d8a2d061e1a9c00d865b050a172c169888903020f8200dc08d10c622044a488d100520d7c1718281093d00661d182e709f6306c46789151bbe085448c8a2d06be172c14086ff04ba00c434d4017802600045e081c102f200f40048011056a093c113818f1a0d005627d88010caa07343ef840b117e454c34b40058e76198400288091afe1e441468026802700fc0008009002233bc046806b00b213ec0098183056a06d41fe800b0f760fcc03a80490ebe001c03c80dd02b60ba400b806d0182000c70c8c89123a251c00a401780020ff400582b5036a368c3088e770526135419a400385d213ec04680c110ce23444a3890100c600ac001401380020024008806b09f601640468cef056202b417380170dde00f4812801b00ea01240ad87bb0066004c326886711020e8c1c3892d116a23441878cdd06be379c05e818b0d6e229c3c4401780020ac417380ad0012004403584fb00b20234677800700f20374400801d0ad2005c0ad810f10ce218c461892d116a25240c3805b1bce007c0aa808f003218445f78bfb03ca0e843af851718da1c040de879301be100a00cc15b0ad20044035808d19de01b40518f05009e01d400c84f30071005e056801100d600040048cef03ba0b4419c83a10f76005c006c38710020ac417384fb011a01b4006823d0a961494122401d8002002403c880101ba001c15882e7015a004403584fb00b20234677801d02b6043c433888310c6230c48088b5116625240c3802b015e055400f8465093e1a8426e817d030a037c0c6831b0b4a0834201401f83da0e44516401d815a0004004801100d633bc0ee82d106720e843dd8387002e1eec03c880101ba0ac417384fb00b2023403682470e5e24644338863051e08f4461890f120222d44a480c5015e3374353802903da351426587bc80333b3c00040178c222fec08085de802b2da42918549080d003e2b4800117de39dc14981c3079613ac03b400b836a07743ca83c8800b1cec4048ba502f2198438b8715051a2dd40344001807e00446778005002e104c03580010e6a005402c801f02b6193400787bb016e0ba41c3800b003213ec0f187df011e22fc08e82cd00c900662bb802e80171eec17483a9016e056c326873500da030427c897903c6023c0118024800300440358413002e00146778079003a002c2b4802d02b6000400c800f0f7600842f984f30c7d0066008806b19de0064144402d8016104c0028079003a004400b81610ad2028c27986cf0c9206c40d98951130a1f02005c41300f2001400e801100d6005c677800f0f76002c0ad8001003200842f985f721d601b2010c4fb00f219541d487fb000e02340798f47103e172417a82f712ee2514014401980f2056c32a80010ff6007400382e9070e006401681db037211c43ed870100ca206c4a3401985d2056c32a83a90ff601b406084f911a2251c7a3903b0e0217cc0978471026d002e00787bb000a01e400b800b02c20e1c174801100d613ec20983a90ff6001400e801719de01b42fb801900b21d147238c8f10220a5c205805f0ebe054c40f865d0cb625e44bb8905119e2454297835f01fe096c010401985d2104c1d487fb0c9e00d430f8f47010e023a005c7bb0826001403c801d003200142098079003a070402c80dd002201ac036800b09f202d404740358c9e02d2017c1d50372076c0ec8810802b1cd400a402b89f61724842400b8da213cc0054017800a104c05880170e6a00ac00ac809002a0752015c2b105ce02b439a86ef002201ac6778059003e056c3268c150f7602dc1c38115011e009427d88810fbe1e040068167051e23444bc88bf041e02ac1af802319ba04ec073818b115a21ba012c1d51d3d008e3fe85f7103e1d7c27986e90f81007e39a877b0cce009438b40178826001403c801d038201e4158801100d6104c0028cef01ba005c0ad8001001e1eec678801f00da008c08789770269007e3dd87fb003a0ac427c8ffd02a201942f984f30c35005e02c80dd082601e43fd8007056202c4008806b011a00146778699001e1eec678801f00da005c27d891910ce1f7c44088c3116a23544a380ad070e37b481d8063059a000c09d87730c8d007e67887bb0ff60ac427c891910ce1f7c44188c3116a2354459801f015a0e1c6368ee71bda276481d835f0d4e04fc12e898f10f9007e27c8cf10f761fec04685f702a203fc3b9877504aa096c37e8407003e172409c8242802b1cd460a8661174a20240128d07002a264a013c71b04120a5c29c40259d3e16dc2a8402383aa00660dc81db0245005e0ea81b903b600b40fe8019055a005c2af40199a0e1d2a00bc5670af626aa00ac29716ba1c6c29c8208801f3054002400b83aa2034404898502e20b6432281f308a100160088cef01ca0014005841300ea005c01180190e761984012809f001e) (ReplayFast.packedGroup 3 0x20f40094003807e0004001801705620b9c004803d00f2200400981c10b8a2f041c28745002201ac27d8cef107a264c3dd82971c8e056c15e82df0029000e00c8003007d006e05f870280070004004801100d613ec0098cef107a35f400581b507fa1eec019838502b61d7c003807905d21954001861117de39dc1498065028213541a580c30c8a17140d1401980260004004803f107a35f468380050562000401f8013107a1eec1d18d7d070a002401982e7015a01d4008806b09f633bc03c801902b61954431823d051e2524062807280330ac4000803f002620f43dd83a31afa0e14004803305ce02b403a801100d6)) (q (ReplayFast.packedGroup 2 0xba432a801b1246030412d825f04ba22d4468894700c6055403985851bce0e3c44790a2800b00fc0098001001235f400a8d07000a0ac400a87bb0746005c0ad8001002201ac0568003001233bc03c8655001a2fbc5fd83391e41005e00980011afa000c2b4865f03ba05bc599805702e2190c3648112802b) (q (ReplayFast.packedGroup 1 0x2f040e0874502f200fc60a8cf3057d000601f80010012004403584fb00ea001400180130ce633bc0058183036a0ff4007803308ae056c3af800700f2) (ReplayFast.packedGroup 0 0x8c80130002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h26 h32 h48 h59 h60 h62 h90 h100 h122 h123 h125 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z3122 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z898,(R Z3975 u62 62),Z898,Z898⟩,(R u65 Z1681 65),Z2401⟩,⟨⟨(R u71 Z312 71),Z3465,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z4070,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1883,Z2565⟩,⟨⟨Z526,Z3707,Z526,Z526⟩,⟨(R u121 Z1261 121),(R Z4159 u60 60),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u57 Z2076 57),Z2721⟩,⟨⟨(R u7 Z691 7),Z3895,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1479 u125 125),Z2259,Z2837⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3257,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z935,Z3998,Z935,Z935⟩,(R u100 Z1731 100),Z2424⟩,⟨⟨Z391,Z3512,Z391,Z391⟩,⟨(R u7 Z1113 7),(R Z4088 u62 62),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1924 6),(R Z2618 u59 59)⟩,⟨⟨Z565,Z3741,Z565,Z565⟩,(R Z1347 u59 59),Z2126,Z2754⟩,⟨⟨(R u71 Z730 71),Z3917,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1534,Z2299,Z2857⟩⟩,⟨⟨⟨Z141,Z3333,Z141,Z141⟩,⟨Z980,Z4015,Z980,Z980⟩,Z1784,Z2483⟩,⟨⟨Z434,Z3572,Z434,Z434⟩,⟨(R u71 Z1152 71),Z4127,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1967 7),Z2654⟩,⟨⟨Z609,Z3792,Z609,Z609⟩,(R u26 Z1377 26),(R Z2167 u122 122),Z2787⟩,⟨⟨(R u1 Z798 1),(R Z3933 u60 60),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1572,(R Z2327 u125 125),(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3386,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1025 u5 5),Z4037,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1843 100),(R u121 Z2519 121)⟩,⟨⟨Z490,Z3620,Z490,Z490⟩,⟨(R Z1214 u96 96),(R Z4143 u48 48),(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u71 Z2004 71),Z2688⟩,⟨⟨(R u6 Z648 6),Z3837,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1451,(R Z2219 u123 123),Z2807⟩,⟨⟨Z845,Z3959,Z845,Z845⟩,(R u32 Z1608 32),Z2367,(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,Z3979,Z905,Z905⟩,Z1687,Z2410⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3471,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1086 70),(R Z4074 u60 60),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1890,Z2579⟩,⟨⟨Z537,Z3713,Z537,Z537⟩,⟨(R u26 Z1277 26),(R Z4163 u62 62),(R u26 Z1277 26),(R u26 Z1277 26)⟩,(R u57 Z2083 57),Z2730⟩,⟨⟨(R u7 Z701 7),Z3899,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1483 32),(R u100 Z2263 100),Z2841⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3263 u123 123) u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z945,Z4002,Z945,Z945⟩,Z1746,Z2430⟩,⟨⟨(R u65 Z403 65),Z3519,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1122 7),(R Z4115 u48 48),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1940 70),Z2626⟩,⟨⟨Z577,Z3757,Z577,Z577⟩,Z1353,Z2135,Z2760⟩,⟨⟨(R u32 Z745 32),Z3921,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1538 32),Z2304,Z2872⟩⟩,⟨⟨⟨Z188,Z3341,Z188,Z188⟩,⟨Z992,Z4022,Z992,Z992⟩,(R u100 Z1826 100),(R Z2487 u128 128)⟩,⟨⟨Z451,Z3578,Z451,Z451⟩,⟨Z1158,Z4131,Z1158,Z1158⟩,(R u7 Z1976 7),(R u100 Z2676 100)⟩,⟨⟨Z618,Z3806,Z618,Z618⟩,(R u32 (R u26 Z1386 26) 32),Z2175,Z2792⟩,⟨⟨(R u1 Z808 1),Z3937,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1578,Z2336,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3422,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1035,Z4041,Z1035,Z1035⟩,(R u100 Z1848 100),(R u121 Z2528 121)⟩,⟨⟨Z500,Z3644,Z500,Z500⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4147,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,(R u100 Z2038 100),(R u100 Z2692 100)⟩,⟨⟨(R u70 Z664 70),Z3854,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1456,Z2223,Z2813⟩,⟨⟨Z858,(R Z3963 u48 48),Z858,Z858⟩,(R u32 Z1613 32),Z2372,(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3210 u122 122) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z919,Z3986,Z919,Z919⟩,Z1710,Z2414⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3491,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1095 70),Z4080,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1901 u69 69),(R Z2589 u122 122)⟩,⟨⟨Z551,Z3719,Z551,Z551⟩,⟨(R u26 Z1293 26),(R Z4167 u62 62),(R u26 Z1293 26),(R u26 Z1293 26)⟩,(R u121 Z2100 121),Z2742⟩,⟨⟨(R u71 Z714 71),Z3903,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 (R u26 Z1492 26) 32),(R u100 Z2267 100),Z2846⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3319,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z950,Z4007,Z950,Z950⟩,(R Z1768 u36 36),Z2434⟩,⟨⟨(R u65 Z411 65),Z3540,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1130 7),Z4119,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1947 70),(R Z2641 u123 123)⟩,⟨⟨Z584,Z3778,Z584,Z584⟩,Z1365,Z2142,(R Z2779 u62 62)⟩,⟨⟨Z772,Z3925,Z772,Z772⟩,(R u32 Z1543 32),Z2311,Z2883⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3372,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1000,Z4026,Z1000,Z1000⟩,(R u100 Z1830 100),(R u57 Z2496 57)⟩,⟨⟨(R Z471 u90 90),Z3593,(R Z471 u90 90),(R Z471 u90 90)⟩,⟨(R u32 Z1174 32),Z4135,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u71 Z1991 71),Z2680⟩,⟨⟨(R Z627 u69 69),Z3823,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1409,Z2188,Z2797⟩,⟨⟨(R u65 Z824 65),Z3944,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1583 u96 96),Z2358,(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3432,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1043,(R Z4045 u60 60),Z1043,Z1043⟩,Z1852,Z2537⟩,⟨⟨Z507,Z3665,Z507,Z507⟩,⟨(R u57 Z1231 57),(R Z4151 u62 62),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u100 Z2048 100),Z2703⟩,⟨⟨(R u70 Z673 70),Z3875,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1462,(R u100 Z2251 100),Z2818⟩,⟨⟨Z872,Z3967,Z872,Z872⟩,(R u1 Z1653 1),Z2381,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3234 u59 59),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,Z3994,Z928,Z928⟩,(R u100 Z1721 100),Z2419⟩,⟨⟨(R u1 Z373 1),Z3505,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1102 70),Z4084,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1912 6),Z2594⟩,⟨⟨Z556,Z3733,Z556,Z556⟩,Z1336,(R u121 Z2107 121),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z723 71),Z3909,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1528 u90 90) u96 96),Z2287,Z2853⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3325,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z972,(R Z4011 u62 62),Z972,Z972⟩,(R u100 Z1775 100),Z2466⟩,⟨⟨(R u26 Z424 26),Z3566,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u71 Z1144 71),Z4123,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1952,(R Z2646 u123 123)⟩,⟨⟨Z596,Z3784,Z596,Z596⟩,(R Z1373 u123 123),Z2154,Z2783⟩,⟨⟨(R Z790 u96 96),Z3929,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1547,Z2320,Z2888⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3380,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,(R Z4030 u62 62),Z1004,Z1004⟩,(R u100 Z1837 100),(R u57 Z2503 57)⟩,⟨⟨Z478,Z3614,Z478,Z478⟩,⟨Z1196,Z4139,Z1196,Z1196⟩,(R u71 Z1999 71),Z2684⟩,⟨⟨(R u6 Z635 6),Z3829,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1422 u90 90) u96 96),(R Z2196 u59 59),Z2803⟩,⟨⟨(R u65 Z832 65),Z3950,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1590 32),Z2362,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3439,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1053 u69 69),Z4066,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1874 u5 5),Z2557⟩,⟨⟨Z519,Z3690,Z519,Z519⟩,⟨(R u121 Z1255 121),(R Z4155 u60 60),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u57 Z2067 57),Z2710⟩,⟨⟨(R u70 Z679 70),Z3883,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1471,Z2255,Z2824⟩,⟨⟨(R Z892 u90 90),Z3971,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u65 Z1673 65),Z2395,(R (R Z3104 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3123 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z900,(R Z3976 u62 62),Z900,Z900⟩,(R u65 Z1682 65),(R Z2404 u48 48)⟩,⟨⟨(R u71 Z313 71),Z3467,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),Z4071,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1884,Z2566⟩,⟨⟨Z527,Z3708,Z527,Z527⟩,⟨(R Z1263 u90 90),(R Z4160 u62 62),(R Z1263 u90 90),(R Z1263 u90 90)⟩,(R u57 Z2078 57),Z2722⟩,⟨⟨(R u7 Z695 7),Z3896,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1480 u125 125),(R u100 Z2260 100),Z2838⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z937,(R Z3999 u48 48),Z937,Z937⟩,(R u100 Z1733 100),Z2425⟩,⟨⟨(R u65 Z396 65),Z3514,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1116 7),Z4089,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1925 6),(R Z2619 u59 59)⟩,⟨⟨Z567,Z3749,Z567,Z567⟩,(R Z1348 u59 59),Z2128,Z2756⟩,⟨⟨(R u71 Z732 71),Z3918,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1535 32),Z2301,Z2858⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3335,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z985,Z4017,Z985,Z985⟩,Z1786,(R Z2484 u128 128)⟩,⟨⟨(R u26 Z437 26),Z3574,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u71 Z1153 71),Z4128,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1971 7),Z2660⟩,⟨⟨Z610,Z3801,Z610,Z610⟩,(R u26 Z1378 26),(R Z2168 u122 122),Z2788⟩,⟨⟨(R u1 Z800 1),(R Z3934 u60 60),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1573,(R Z2328 u125 125),(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3388,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1027 u5 5),Z4038,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1844 100),(R u121 Z2522 121)⟩,⟨⟨Z493,Z3632,Z493,Z493⟩,⟨(R Z1215 u96 96),(R (R Z4144 u48 48) u60 60),(R Z1215 u96 96),(R Z1215 u96 96)⟩,Z2005,(R u100 Z2689 100)⟩,⟨⟨(R u6 Z650 6),Z3839,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1453,(R Z2220 u123 123),Z2808⟩,⟨⟨(R u26 Z847 26),Z3960,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u32 Z1609 32),Z2368,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z3980,Z907,Z907⟩,Z1693,Z2411⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3472,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1089 70),(R Z4075 u62 62),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1892,Z2583⟩,⟨⟨Z545,Z3715,Z545,Z545⟩,⟨(R u26 Z1290 26),Z4164,(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R u121 Z2093 121),Z2733⟩,⟨⟨(R u7 Z703 7),Z3900,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1484 32),(R u100 Z2264 100),Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u32 Z3273 32),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z947,Z4003,Z947,Z947⟩,Z1758,Z2431⟩,⟨⟨(R u65 Z405 65),Z3521,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1126 7),Z4116,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1941 70),Z2630⟩,⟨⟨Z578,Z3763,Z578,Z578⟩,Z1354,Z2138,Z2765⟩,⟨⟨(R u32 Z751 32),Z3922,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1539 32),Z2306,Z2880⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3351,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z994,Z4023,Z994,Z994⟩,(R u100 Z1827 100),Z2488⟩,⟨⟨Z454,Z3579,Z454,Z454⟩,⟨Z1163,(R Z4132 u48 48),Z1163,Z1163⟩,(R u7 Z1977 7),Z2677⟩,⟨⟨Z619,Z3808,Z619,Z619⟩,(R u32 (R u26 Z1387 26) 32),Z2177,Z2793⟩,⟨⟨(R u1 Z809 1),Z3938,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1579,(R (R Z2353 u48 48) u62 62),(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3424,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1037,Z4042,Z1037,Z1037⟩,(R u100 Z1849 100),(R u121 Z2529 121)⟩,⟨⟨Z503,Z3645,Z503,Z503⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4148,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,(R u100 Z2042 100),(R u100 Z2693 100)⟩,⟨⟨(R u70 Z667 70),Z3861,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1457,Z2227,Z2814⟩,⟨⟨(R u26 Z860 26),(R Z3964 u48 48),(R u26 Z860 26),(R u26 Z860 26)⟩,Z1640,Z2374,(R u57 (R u26 Z2955 26) 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3211,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,Z3987,Z921,Z921⟩,(R Z1715 u36 36),Z2415⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3498,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1097 70),Z4081,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1904 u69 69),(R Z2591 u122 122)⟩,⟨⟨Z552,Z3721,Z552,Z552⟩,(R u26 Z1294 26),(R u121 Z2102 121),Z2745⟩,⟨⟨(R u71 Z717 71),Z3904,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 (R u26 Z1493 26) 32),Z2268,Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3320,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z951,Z4008,Z951,Z951⟩,(R Z1769 u36 36),Z2462⟩,⟨⟨(R u65 Z412 65),Z3543,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1132,(R Z4120 u60 60),Z1132,Z1132⟩,(R u70 Z1949 70),(R Z2642 u123 123)⟩,⟨⟨Z586,Z3780,Z586,Z586⟩,(R Z1370 u123 123),Z2147,Z2780⟩,⟨⟨Z778,Z3926,Z778,Z778⟩,(R u32 Z1544 32),Z2313,Z2884⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3373,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1001,Z4027,Z1001,Z1001⟩,(R u100 Z1831 100),(R u57 Z2497 57)⟩,⟨⟨(R Z472 u90 90),Z3595,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R u32 Z1178 32),Z4136,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u71 Z1993 71),(R u100 Z2681 100)⟩,⟨⟨(R Z628 u69 69),Z3826,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1410,(R Z2191 u59 59),Z2800⟩,⟨⟨(R u65 Z826 65),Z3945,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1584 u96 96),Z2359,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3433,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1045,(R Z4046 u62 62),Z1045,Z1045⟩,Z1860,Z2541⟩,⟨⟨Z510,Z3668,Z510,Z510⟩,⟨(R u57 Z1232 57),Z4152,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u100 Z2054 100),Z2704⟩,⟨⟨(R u70 Z674 70),Z3880,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1465,Z2252,Z2820⟩,⟨⟨Z875,Z3968,Z875,Z875⟩,(R u1 Z1655 1),Z2382,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3235,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z929,Z3995,Z929,Z929⟩,(R u100 Z1722 100),Z2420⟩,⟨⟨(R u1 Z379 1),Z3508,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1103 70),Z4085,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1915 6),Z2613⟩,⟨⟨Z559,Z3735,Z559,Z559⟩,(R Z1344 u59 59),(R u121 Z2109 121),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z726 71),Z3910,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1529 u90 90) u96 96),Z2289,Z2854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3327,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,(R Z4012 u62 62),Z973,Z973⟩,(R u100 Z1777 100),Z2470⟩,⟨⟨Z425,Z3568,Z425,Z425⟩,⟨(R u71 Z1146 71),(R Z4124 u48 48),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1958,Z2647⟩,⟨⟨Z599,Z3786,Z599,Z599⟩,(R Z1374 u123 123),Z2161,Z2784⟩,⟨⟨(R Z791 u96 96),Z3930,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1549,(R Z2323 u125 125),Z2889⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3382,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1013,Z4031,Z1013,Z1013⟩,(R u100 Z1839 100),(R u57 Z2505 57)⟩,⟨⟨Z481,Z3615,Z481,Z481⟩,⟨Z1202,(R Z4140 u48 48),Z1202,Z1202⟩,(R u71 Z2000 71),(R u100 Z2685 100)⟩,⟨⟨(R u6 Z638 6),Z3830,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1427 u90 90) u96 96),Z2209,Z2804⟩,⟨⟨(R u65 Z834 65),Z3951,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1591 32),Z2363,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3443,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1054 u69 69),Z4067,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1875 u5 5),Z2562⟩,⟨⟨Z521,Z3691,Z521,Z521⟩,⟨(R u121 Z1257 121),(R Z4156 u62 62),(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u57 Z2070 57),Z2713⟩,⟨⟨Z682,Z3884,Z682,Z682⟩,(R Z1476 u125 125),Z2256,Z2833⟩,⟨⟨(R Z895 u90 90),Z3972,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u65 Z1675 65),Z2396,(R u57 Z3116 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3124 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z902,Z3977,Z902,Z902⟩,(R u65 Z1684 65),(R Z2406 u48 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3469,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1076 6),Z4072,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1886,Z2567⟩,⟨⟨Z528,Z3710,Z528,Z528⟩,⟨(R u26 Z1271 26),Z4161,(R u26 Z1271 26),(R u26 Z1271 26)⟩,(R u57 Z2080 57),Z2726⟩,⟨⟨(R u7 Z697 7),Z3897,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1481,Z2261,Z2839⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z939,(R Z4000 u48 48),Z939,Z939⟩,Z1736,Z2427⟩,⟨⟨(R u65 Z399 65),Z3515,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1118 7),Z4113,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1935 70),(R Z2620 u59 59)⟩,⟨⟨Z570,Z3750,Z570,Z570⟩,Z1349,Z2130,Z2757⟩,⟨⟨Z735,Z3919,Z735,Z735⟩,(R u32 Z1536 32),Z2302,Z2859⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3337,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z986,Z4018,Z986,Z986⟩,Z1789,(R Z2485 u128 128)⟩,⟨⟨(R u26 Z440 26),Z3575,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u71 Z1155 71),(R Z4129 u60 60),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1973 7),Z2674⟩,⟨⟨Z612,Z3803,Z612,Z612⟩,(R u32 Z1380 32),(R Z2169 u122 122),Z2790⟩,⟨⟨(R u1 Z804 1),(R Z3935 u62 62),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1575,Z2329,Z2908⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3390,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1032,Z4039,Z1032,Z1032⟩,(R u100 Z1846 100),(R u121 Z2523 121)⟩,⟨⟨Z495,Z3641,Z495,Z495⟩,⟨Z1216,(R (R Z4145 u48 48) u62 62),Z1216,Z1216⟩,Z2011,(R u100 Z2690 100)⟩,⟨⟨(R u6 Z653 6),Z3840,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1454,(R Z2221 u123 123),Z2810⟩,⟨⟨(R u26 Z854 26),Z3961,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u32 Z1610 32),Z2369,(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z913,Z3981,Z913,Z913⟩,Z1698,Z2412⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3488,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1091 70),Z4076,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1895,Z2586⟩,⟨⟨Z548,Z3716,Z548,Z548⟩,⟨(R u26 Z1291 26),(R (R Z4165 u60 60) u62 62),(R u26 Z1291 26),(R u26 Z1291 26)⟩,(R u121 Z2096 121),Z2738⟩,⟨⟨(R u7 Z704 7),Z3901,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u26 Z1486 26),Z2265,Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3317,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z948,Z4004,Z948,Z948⟩,Z1760,Z2432⟩,⟨⟨(R u65 Z408 65),Z3522,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1127 7),Z4117,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1944 70),Z2632⟩,⟨⟨Z579,Z3775,Z579,Z579⟩,Z1356,Z2140,Z2766⟩,⟨⟨(R Z761 u48 48),(R Z3923 u48 48),(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 Z1540 32),Z2307,Z2881⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3352,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z998,(R Z4024 u48 48),Z998,Z998⟩,(R u100 Z1828 100),(R u57 Z2490 57)⟩,⟨⟨Z460,Z3589,Z460,Z460⟩,⟨(R u32 Z1168 32),Z4133,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u7 Z1978 7),Z2678⟩,⟨⟨Z622,Z3809,Z622,Z622⟩,(R u26 Z1389 26),Z2183,Z2794⟩,⟨⟨(R u1 Z811 1),Z3941,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1581 u96 96),Z2356,(R u57 Z2915 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3425,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1039,Z4043,Z1039,Z1039⟩,(R u100 Z1850 100),(R u121 Z2531 121)⟩,⟨⟨Z504,Z3651,Z504,Z504⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4149,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,(R u100 Z2043 100),Z2695⟩,⟨⟨(R u70 Z668 70),Z3866,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1459,(R (R (R Z2249 u36 36) u48 48) u60 60),Z2815⟩,⟨⟨(R u26 Z863 26),Z3965,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u1 Z1644 1),Z2377,(R u57 (R u26 Z2956 26) 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3232 u59 59),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z925,Z3988,Z925,Z925⟩,(R Z1716 u36 36),Z2416⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3500,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1099 70),(R Z4082 u48 48),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1905,(R Z2592 u122 122)⟩,⟨⟨Z553,Z3722,Z553,Z553⟩,(R u26 Z1295 26),(R u121 Z2104 121),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3905,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1516,(R u100 Z2269 100),Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3321,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z952,(R Z4009 u60 60),Z952,Z952⟩,(R u100 Z1773 100),Z2463⟩,⟨⟨Z417,Z3563,Z417,Z417⟩,⟨(R u71 Z1139 71),(R Z4121 u62 62),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1950 70),(R Z2644 u123 123)⟩,⟨⟨Z590,Z3782,Z590,Z590⟩,(R Z1371 u123 123),Z2148,Z2781⟩,⟨⟨(R Z786 u96 96),Z3927,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1545,Z2315,Z2885⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3375,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1002,Z4028,Z1002,Z1002⟩,(R u100 Z1833 100),(R u57 Z2499 57)⟩,⟨⟨(R Z473 u90 90),Z3596,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨(R u32 Z1181 32),(R Z4137 u60 60),(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u71 Z1994 71),Z2682⟩,⟨⟨(R Z631 u69 69),Z3827,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1411,(R Z2193 u59 59),Z2801⟩,⟨⟨(R u65 Z828 65),Z3946,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1585 u96 96),Z2360,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3434,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1048,Z4047,Z1048,Z1048⟩,Z1866,Z2548⟩,⟨⟨Z512,Z3670,Z512,Z512⟩,⟨(R u57 Z1234 57),Z4153,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z2061,Z2706⟩,⟨⟨(R u70 Z676 70),Z3881,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1466,Z2253,Z2821⟩,⟨⟨Z878,Z3969,Z878,Z878⟩,(R u1 Z1659 1),Z2393,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3236 u59 59),Z35,Z35⟩,⟨Z931,Z3996,Z931,Z931⟩,Z1727,Z2421⟩,⟨⟨(R u1 Z385 1),Z3509,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1105,Z4086,Z1105,Z1105⟩,(R u6 Z1921 6),(R Z2615 u59 59)⟩,⟨⟨Z561,Z3737,Z561,Z561⟩,(R Z1345 u59 59),Z2112,(R Z2752 u125 125)⟩,⟨⟨(R u71 Z727 71),Z3911,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1530 u90 90) u96 96),Z2294,Z2855⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3328,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z975,Z4013,Z975,Z975⟩,(R u100 Z1778 100),Z2472⟩,⟨⟨(R u26 Z431 26),Z3569,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u71 Z1148 71),Z4125,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1962 7),Z2648⟩,⟨⟨(R Z601 u5 5),Z3787,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1375,(R Z2164 u122 122),Z2785⟩,⟨⟨Z792,Z3931,Z792,Z792⟩,Z1550,(R Z2325 u125 125),Z2891⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3384,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1019,Z4033,Z1019,Z1019⟩,(R u100 Z1841 100),(R u57 Z2506 57)⟩,⟨⟨Z484,Z3616,Z484,Z484⟩,⟨(R Z1210 u96 96),(R Z4141 u48 48),(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u71 Z2002 71),Z2686⟩,⟨⟨(R u6 Z644 6),Z3833,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1428,Z2214,Z2805⟩,⟨⟨(R u65 Z837 65),Z3952,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1595 32),Z2365,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3445,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z4068,Z1057,Z1057⟩,Z1880,Z2563⟩,⟨⟨Z522,Z3694,Z522,Z522⟩,⟨(R u121 Z1258 121),Z4157,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u57 Z2072 57),Z2716⟩,⟨⟨Z686,Z3885,Z686,Z686⟩,(R Z1477 u125 125),(R u100 Z2257 100),Z2834⟩,⟨⟨(R Z896 u90 90),(R Z3973 u60 60),(R Z896 u90 90),(R Z896 u90 90)⟩,(R u65 Z1676 65),Z2398,(R u57 Z3117 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3204,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z903,Z3978,Z903,Z903⟩,(R u65 Z1685 65),Z2409⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3470,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1077 6),Z4073,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1889,Z2570⟩,⟨⟨Z530,Z3712,Z530,Z530⟩,⟨(R u26 Z1274 26),(R Z4162 u60 60),(R u26 Z1274 26),(R u26 Z1274 26)⟩,(R u57 Z2081 57),Z2729⟩,⟨⟨(R u7 Z700 7),Z3898,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 (R u26 Z1482 26) 32),Z2262,Z2840⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z942,Z4001,Z942,Z942⟩,Z1744,Z2429⟩,⟨⟨(R u65 Z402 65),Z3517,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1120 7),Z4114,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1938 70),Z2623⟩,⟨⟨Z575,Z3756,Z575,Z575⟩,Z1350,Z2132,Z2759⟩,⟨⟨Z739,Z3920,Z739,Z739⟩,(R u32 Z1537 32),Z2303,Z2866⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3339,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z988,Z4021,Z988,Z988⟩,Z1798,(R Z2486 u128 128)⟩,⟨⟨Z448,Z3577,Z448,Z448⟩,⟨(R u71 Z1156 71),(R Z4130 u62 62),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1974 7),Z2675⟩,⟨⟨Z616,Z3805,Z616,Z616⟩,(R u32 Z1381 32),Z2170,Z2791⟩,⟨⟨(R u1 Z806 1),(R Z3936 u62 62),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1576,Z2334,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3408,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1034,(R Z4040 u48 48),Z1034,Z1034⟩,(R u100 Z1847 100),(R u121 Z2525 121)⟩,⟨⟨Z496,Z3642,Z496,Z496⟩,⟨(R u57 (R u26 Z1220 26) 57),(R Z4146 u48 48),(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,(R (R Z2033 u36 36) u48 48),Z2691⟩,⟨⟨(R u70 Z661 70),Z3841,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1455,(R Z2222 u123 123),Z2811⟩,⟨⟨(R u26 Z856 26),Z3962,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u32 Z1612 32),Z2371,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3209 u122 122) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z916,Z3982,Z916,Z916⟩,Z1701,Z2413⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3489,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1093 70),Z4079,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1900 u69 69),(R Z2588 u122 122)⟩,⟨⟨Z550,Z3718,Z550,Z550⟩,⟨(R u26 Z1292 26),(R Z4166 u60 60),(R u26 Z1292 26),(R u26 Z1292 26)⟩,(R u121 Z2098 121),Z2739⟩,⟨⟨Z709,Z3902,Z709,Z709⟩,(R u26 Z1487 26),(R u100 Z2266 100),Z2845⟩⟩,⟨⟨⟨Z88,Z3318,Z88,Z88⟩,⟨Z949,Z4005,Z949,Z949⟩,Z1763,Z2433⟩,⟨⟨(R u65 Z409 65),Z3524,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1129 7),Z4118,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1946 70),Z2639⟩,⟨⟨Z580,Z3776,Z580,Z580⟩,Z1360,Z2141,(R Z2777 u62 62)⟩,⟨⟨Z769,(R Z3924 u48 48),Z769,Z769⟩,(R u32 Z1541 32),Z2309,Z2882⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3353,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z999,Z4025,Z999,Z999⟩,(R u100 Z1829 100),(R u57 Z2493 57)⟩,⟨⟨(R Z468 u90 90),Z3591,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u32 Z1172 32),Z4134,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u71 Z1988 71),(R u100 Z2679 100)⟩,⟨⟨Z625,Z3817,Z625,Z625⟩,(R u32 Z1392 32),Z2185,Z2796⟩,⟨⟨(R u65 Z821 65),Z3942,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1582 u96 96),Z2357,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3427,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1041,Z4044,Z1041,Z1041⟩,(R u100 Z1851 100),(R u121 Z2532 121)⟩,⟨⟨Z506,Z3663,Z506,Z506⟩,⟨(R u57 Z1229 57),(R Z4150 u60 60),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z2045,Z2700⟩,⟨⟨(R u70 Z670 70),Z3868,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1460,Z2250,Z2817⟩,⟨⟨Z868,Z3966,Z868,Z868⟩,(R u1 Z1647 1),Z2379,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3233 u59 59),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z3993,Z926,Z926⟩,(R u100 Z1720 100),Z2418⟩,⟨⟨Z368,Z3501,Z368,Z368⟩,⟨(R u70 Z1100 70),Z4083,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1909 6),(R Z2593 u122 122)⟩,⟨⟨Z554,Z3726,Z554,Z554⟩,Z1322,(R u121 Z2106 121),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z721 71),Z3906,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1517,Z2276,Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3322,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z964,(R Z4010 u60 60),Z964,Z964⟩,(R u100 Z1774 100),Z2465⟩,⟨⟨Z421,Z3564,Z421,Z421⟩,⟨(R u71 Z1142 71),Z4122,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1951 70),(R Z2645 u123 123)⟩,⟨⟨Z593,Z3783,Z593,Z593⟩,(R Z1372 u123 123),Z2150,Z2782⟩,⟨⟨(R Z789 u96 96),Z3928,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1546,Z2317,Z2886⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3378,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1003,(R Z4029 u60 60),Z1003,Z1003⟩,(R u100 Z1836 100),(R u57 Z2502 57)⟩,⟨⟨Z474,Z3613,Z474,Z474⟩,⟨Z1193,(R Z4138 u62 62),Z1193,Z1193⟩,(R u71 Z1997 71),(R u100 Z2683 100)⟩,⟨⟨Z633,Z3828,Z633,Z633⟩,Z1421,(R Z2194 u59 59),Z2802⟩,⟨⟨(R u65 Z830 65),Z3949,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1589 32),Z2361,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3437,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1051 u69 69),Z4063,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1869,Z2554⟩,⟨⟨Z516,Z3689,Z516,Z516⟩,⟨(R u57 Z1235 57),Z4154,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2064,Z2707⟩,⟨⟨(R u70 Z677 70),Z3882,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1468,(R u100 Z2254 100),Z2823⟩,⟨⟨Z884,Z3970,Z884,Z884⟩,(R u65 Z1670 65),Z2394,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3237 u59 59),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z933,Z3997,Z933,Z933⟩,(R u100 Z1730 100),Z2422⟩,⟨⟨(R u1 Z386 1),Z3510,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1110,(R Z4087 u60 60),Z1110,Z1110⟩,(R u6 Z1923 6),(R Z2616 u59 59)⟩,⟨⟨Z564,Z3739,Z564,Z564⟩,(R Z1346 u59 59),Z2117,Z2753⟩,⟨⟨(R u71 Z729 71),Z3912,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1533 u90 90) u96 96),Z2297,Z2856⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3331,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z977,Z4014,Z977,Z977⟩,(R u100 Z1780 100),(R Z2482 u128 128)⟩,⟨⟨(R u26 Z433 26),Z3570,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u71 Z1150 71),Z4126,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1965 7),Z2651⟩,⟨⟨(R Z602 u5 5),Z3789,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 (R u26 Z1376 26) 32),(R Z2166 u122 122),Z2786⟩,⟨⟨(R u1 Z795 1),Z3932,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1571,(R Z2326 u125 125),Z2897⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3385,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1022,Z4034,Z1022,Z1022⟩,(R u100 Z1842 100),(R u121 Z2516 121)⟩,⟨⟨Z486,Z3619,Z486,Z486⟩,⟨(R Z1213 u96 96),(R Z4142 u48 48),(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u71 Z2003 71),(R u100 Z2687 100)⟩,⟨⟨(R u6 Z647 6),Z3835,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1450,(R Z2217 u123 123),Z2806⟩,⟨⟨Z840,Z3958,Z840,Z840⟩,(R u32 Z1597 32),Z2366,(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3446,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),(R Z4069 u48 48),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1881,Z2564⟩,⟨⟨Z524,Z3696,Z524,Z524⟩,⟨(R u121 Z1260 121),Z4158,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u57 Z2074 57),Z2719⟩,⟨⟨(R u7 Z688 7),Z3886,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1478 u125 125),(R u100 Z2258 100),Z2836⟩,⟨⟨(R Z897 u90 90),(R Z3974 u60 60),(R Z897 u90 90),(R Z897 u90 90)⟩,(R u65 Z1679 65),Z2399,(R u57 Z3118 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
