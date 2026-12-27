import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2459416 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 811059) (lf 155653) (lf 155653)) (node (lf 96218610196643) (lf 3424627) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405487) (lf 136904298930391)) (node (node (lf 1433745) (lf 141303956250849) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 16912523388) (lf 3288719399) (lf 3288719399)) (lf 13624713411) (lf 69825364451359)) (node (node (lf 10805764245) (lf 3227941) (lf 10805764245) (lf 10805764245)) (node (lf 103366442524820) (lf 16107315312) (lf 103366442524820) (lf 103366442524820)) (lf 58829979607107) (lf 6778560549)) (node (node (lf 12819095707) (lf 3244363) (lf 12819095707) (lf 12819095707)) (node (lf 11584834534455803985946) (lf 119859653066816) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8855446076609906966672) (lf 62129722662957))) (node (node (node (lf 1597603) (lf 2072763) (lf 1597603) (lf 1597603)) (node (lf 97318121808009) (lf 3416479) (lf 97318121808009) (lf 97318121808009)) (lf 9371810785588751548574) (lf 1794139)) (node (node (lf 1450129) (lf 3350935) (lf 1450129) (lf 1450129)) (node (lf 12819226791) (lf 12886007872) (lf 12819226791) (lf 12819226791)) (lf 125907571876035) (lf 122610245099679)) (node (node (lf 972878685320413320) (lf 3211569) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 104465954168998) (lf 125355600674856) (lf 104465954168998) (lf 104465954168998)) (lf 14027432139) (lf 6644359207)) (node (node (lf 15100813469) (lf 3490133) (lf 15100813469) (lf 15100813469)) (node (lf 35738221977629) (lf 138551887888456) (lf 35738221977629) (lf 35738221977629)) (lf 12544182333624451366932) (lf 139104396091597))) (node (node (node (lf 1122439) (lf 141304224653533) (lf 1122439) (lf 1122439)) (node (lf 10994520702001000833058) (lf 1187845) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691421881) (lf 121510733455565)) (node (node (lf 84672462880915) (lf 3211535) (lf 84672462880915) (lf 84672462880915)) (node (lf 132504104607919) (lf 16107233392) (lf 132504104607919) (lf 132504104607919)) (lf 47834057990211) (lf 12986944728738332016672)) (node (node (lf 1946378261) (lf 3211577) (lf 1946378261) (lf 1946378261)) (node (lf 11511308765289750364200) (lf 131953475846196) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 7449731147) (lf 8120999977)) (node (node (lf 11476983971) (lf 3277151) (lf 11476983971) (lf 11476983971)) (node (lf 139101174472885) (lf 136353804124246) (lf 139101174472885) (lf 139101174472885)) (lf 52232641470535) (lf 69826438324303))) (node (node (node (lf 1679505) (lf 140203773386943) (lf 1679505) (lf 1679505)) (node (lf 7315267629) (lf 14228168788) (lf 7315267629) (lf 7315267629)) (lf 9445602264933595545760) (lf 9298154428528259072156)) (node (node (lf 117110136348821) (lf 3293463) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959840787) (lf 12886089792) (lf 3959840787) (lf 3959840787)) (lf 99135164195684672269221896) (lf 9445746396616225063072)) (node (node (lf 1302559) (lf 3506497) (lf 1302559) (lf 1302559)) (node (lf 136901614280873) (lf 139650191573046) (lf 136901614280873) (lf 136901614280873)) (lf 53331750412361) (lf 13355938164705535475754)) (node (node (lf 125905692598437) (lf 3211625) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356211759) (lf 128658162139236) (lf 35738356211759) (lf 35738356211759)) (lf 53332287348821) (lf 7584194641)))) (node (node (node (node (lf 286739) (lf 8120901689) (lf 286739) (lf 286739)) (node (lf 819750800968704134) (lf 3252619) (lf 819750800968704134) (lf 819750800968704134)) (lf 106115691372703) (lf 16711885015)) (node (node (lf 1695879) (lf 9482770506747171700960) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 1187847) (lf 4228243499) (lf 4228243499)) (lf 42336097181763) (lf 105785658228184424664121374)) (node (node (lf 14563942551) (lf 3408169) (lf 14563942551) (lf 14563942551)) (node (lf 1499191) (lf 16912621692) (lf 1499191) (lf 1499191)) (lf 129206509461699) (lf 15839568068)) (node (node (lf 14966841503) (lf 3457357) (lf 14966841503) (lf 14966841503)) (node (lf 855787295844155546) (lf 131954281152576) (lf 855787295844155546) (lf 855787295844155546)) (lf 5704933395) (lf 68726792429613))) (node (node (node (lf 172037) (lf 1925339) (lf 172037) (lf 172037)) (node (lf 828755251310133384) (lf 3539325) (lf 828755251310133384) (lf 828755251310133384)) (lf 1581121) (lf 50033349713947)) (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 14228185172) (lf 1450033) (lf 1450033)) (lf 117111747322053) (lf 8265145767599913156766)) (node (node (lf 50031738740763) (lf 3162419) (lf 50031738740763) (lf 50031738740763)) (node (lf 104465886920854) (lf 138549740404776) (lf 104465886920854) (lf 104465886920854)) (lf 14832771277) (lf 827465)) (node (node (lf 1335331) (lf 3424599) (lf 1335331) (lf 1335331)) (node (lf 68723570810925) (lf 123159530176596) (lf 68723570810925) (lf 68723570810925)) (lf 119311307415701) (lf 9298240007368015970476))) (node (node (node (lf 9740205138888510980100) (lf 69826438225983) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204361715875) (lf 11275378728) (lf 129204361715875) (lf 129204361715875)) (lf 106115691389089) (lf 139103053766813)) (node (node (lf 46732801187861) (lf 3326223) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607913) (lf 16912539772) (lf 132504104607913) (lf 132504104607913)) (lf 113812943986883) (lf 141302345490653)) (node (node (lf 4093878293) (lf 3440955) (lf 4093878293) (lf 4093878293)) (node (lf 12416639157) (lf 102266795671606) (lf 12416639157) (lf 12416639157)) (lf 100949364644900102929465414) (lf 7583899689)) (node (node (lf 55528894275619) (lf 3408225) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100905971869) (lf 125358956118106) (lf 139100905971869) (lf 139100905971869)) (lf 103366625961301253300994070) (lf 140203907735787))) (node (node (node (lf 1417373) (lf 141304358969585) (lf 1417373) (lf 1417373)) (node (lf 90673421238059478307651620) (lf 14630821978) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1597507) (lf 53332690034767)) (node (node (lf 47832447049751) (lf 3277083) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638579237) (lf 14228267092) (lf 31339638579237) (lf 31339638579237)) (lf 114912455598217) (lf 6778806307)) (node (node (lf 6375612447) (lf 3424579) (lf 6375612447) (lf 6375612447)) (node (lf 16711688377) (lf 117660227125306) (lf 16711688377) (lf 16711688377)) (lf 62128917192777) (lf 1941613)) (node (node (lf 8412490009117514285188) (lf 3391851) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823350956063) (lf 139653278580836) (lf 69823350956063) (lf 69823350956063)) (lf 66526963769431) (lf 132507192107217)))) (node (node (node (node (lf 1204357) (lf 17181909176) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 3449251) (lf 3288670247) (lf 3288670247)) (lf 105015911309487) (lf 136903762026697)) (node (node (lf 927837191354318982) (lf 9482770504547611443392) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449600047) (lf 11275395112) (lf 7449600047) (lf 7449600047)) (lf 55531042021443) (lf 123710025195679)) (node (node (lf 12416360585) (lf 3195179) (lf 12416360585) (lf 12416360585)) (node (lf 34638307581975) (lf 100066832859176) (lf 34638307581975) (lf 34638307581975)) (lf 1679437) (lf 129757741613220)) (node (node (lf 53330676293661) (lf 3260753) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738222026781) (lf 116561655005256) (lf 35738222026781) (lf 35738222026781)) (lf 6107586627) (lf 139104396091627))) (node (node (node (lf 1220741) (lf 25502392428) (lf 1220741) (lf 1220741)) (node (lf 32438747504683) (lf 3441023) (lf 32438747504683) (lf 32438747504683)) (lf 35738356162593) (lf 1558295504352788506)) (node (node (lf 3422740499) (lf 3227913) (lf 3422740499) (lf 3422740499)) (node (lf 62125695672361) (lf 14630838362) (lf 62125695672361) (lf 62125695672361)) (lf 7822338331541218279556) (lf 9371950412022486253726)) (node (node (lf 87421711769747) (lf 3506485) (lf 87421711769747) (lf 87421711769747)) (node (lf 66524279136309) (lf 105565196386356) (lf 66524279136309) (lf 66524279136309)) (lf 15906611405) (lf 925737)) (node (node (lf 2886000675) (lf 3178841) (lf 2886000675) (lf 2886000675)) (node (lf 106115557187757) (lf 136353669906516) (lf 106115557187757) (lf 106115557187757)) (lf 118761551593620) (lf 69826572574827))) (node (node (node (lf 368657) (lf 1720444884026638398) (lf 368657) (lf 368657)) (node (lf 1053937981860438178) (lf 12214902838) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197728441) (lf 139103322218701)) (node (node (lf 12147925139) (lf 3227925) (lf 12147925139) (lf 12147925139)) (node (lf 3691421747) (lf 11275477032) (lf 3691421747) (lf 3691421747)) (lf 927851487757353094) (lf 123709890961617)) (node (node (lf 14832345243) (lf 3309885) (lf 14832345243) (lf 14832345243)) (node (lf 136902151184567) (lf 117659958689846) (lf 136902151184567) (lf 136902151184567)) (lf 16040730831) (lf 61030211084363)) (node (node (lf 55528894341157) (lf 3539297) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808194401632412) (lf 138553095848026) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 12617996332616565440534) (lf 140203907735727))) (node (node (node (lf 253969) (lf 141304358904001) (lf 253969) (lf 253969)) (node (lf 12685025453) (lf 15301910628) (lf 12685025453) (lf 12685025453)) (lf 6644342851) (lf 69825498701911)) (node (node (lf 14429642899) (lf 3277089) (lf 14429642899) (lf 14429642899)) (node (lf 11363464596172608782372) (lf 14630920282) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 972888033719779464) (lf 7181459523)) (node (node (lf 4228112407) (lf 3342661) (lf 4228112407) (lf 4228112407)) (node (lf 34638710399003) (lf 128655343566906) (lf 34638710399003) (lf 34638710399003)) (lf 132505178595529) (lf 62129722712109)) (node (node (lf 30239321546787) (lf 3342701) (lf 30239321546787) (lf 30239321546787)) (node (lf 69823216705583) (lf 139653681234026) (lf 69823216705583) (lf 69823216705583)) (lf 66526426865737) (lf 141303419347121)))) (node (node (node (node (lf 1335431) (lf 140754200232120) (lf 1335431) (lf 1335431)) (node (lf 89462576903014139050622984) (lf 3187075) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551833775) (lf 15101272265)) (node (node (lf 401425) (lf 3219847) (lf 401425) (lf 401425)) (node (lf 12819243183) (lf 12214919222) (lf 12819243183) (lf 12819243183)) (lf 97926090784102505085681668) (lf 140202833862863)) (node (node (lf 972865490509791368) (lf 3457325) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11437233557518980268054) (lf 116559507521576) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5436448837) (lf 909383)) (node (node (lf 12953329823) (lf 3375445) (lf 12953329823) (lf 12953329823)) (node (lf 68723570860085) (lf 125357748158536) (lf 68723570860085) (lf 68723570860085)) (lf 48933972369429) (lf 130307900350637))) (node (node (node (lf 73735) (lf 208915598770236) (lf 73735) (lf 73735)) (node (lf 32438747488291) (lf 57349) (lf 32438747488291) (lf 32438747488291)) (lf 11806208975238779568160) (lf 123709890978005)) (node (node (lf 82814444134824463330082835) (lf 3260685) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106114751783085) (lf 15301927012) (lf 106114751783085) (lf 106114751783085)) (lf 43435608825923) (lf 1585320401457315920)) (node (node (lf 981871590655615122) (lf 3424567) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35737953542185) (lf 119858847760436) (lf 35737953542185) (lf 35737953542185)) (lf 6376005711) (lf 8121098341)) (node (node (lf 6644129827) (lf 3440987) (lf 6644129827) (lf 6644129827)) (node (lf 103916399665309) (lf 123159664394326) (lf 103916399665309) (lf 103916399665309)) (lf 52232775721043) (lf 69826572574767))) (node (node (node (lf 630829) (lf 141304358887647) (lf 630829) (lf 630829)) (node (lf 3020251173) (lf 12885991488) (lf 3020251173) (lf 3020251173)) (lf 106115288670369) (lf 9298167940976811344076)) (node (node (lf 117110136283283) (lf 3162391) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 12215001142) (lf 3959873587) (lf 3959873587)) (lf 44535120453701) (lf 8302034753247350751392)) (node (node (lf 12684861589) (lf 3350935) (lf 12684861589) (lf 12684861589)) (node (lf 106115288703145) (lf 128655075131446) (lf 106115288703145) (lf 106115288703145)) (lf 16040845519) (lf 59930564976683)) (node (node (lf 99517413499043) (lf 3359079) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738356244535) (lf 131956428636256) (lf 35738356244535) (lf 35738356244535)) (lf 118761685827734) (lf 1144045712696787118))) (node (node (node (lf 647199) (lf 141304224751809) (lf 647199) (lf 647199)) (node (lf 15906349229) (lf 16107217008) (lf 15906349229) (lf 15906349229)) (lf 5570650179) (lf 52232909938767)) (node (node (lf 100615985488019) (lf 3457315) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363464596172608667668) (lf 15302008932) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 50033081294923) (lf 6778806309)) (node (node (lf 10805829783) (lf 3342663) (lf 10805829783) (lf 10805829783)) (node (lf 34638576050203) (lf 139650460008506) (lf 34638576050203) (lf 34638576050203)) (lf 132506252353741) (lf 68726792478797)) (node (node (lf 3691323431) (lf 3457393) (lf 3691323431) (lf 3691323431)) (node (lf 96111964126363120197550110) (lf 138555109113976) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 119311441764553) (lf 9445818464107209818288))))) (node (node (node (node (node (lf 155655) (lf 679987) (lf 155655) (lf 155655)) (node (lf 100616656707747) (lf 3473779) (lf 100616656707747) (lf 100616656707747)) (lf 106115691405471) (lf 15101272279)) (node (node (lf 1695889) (lf 141303956250817) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 17046683653) (lf 4228259887) (lf 4228259887)) (lf 13624729795) (lf 69825364418639)) (node (node (lf 12416376981) (lf 3309861) (lf 12416376981) (lf 12416376981)) (node (lf 101167217803412) (lf 16643981329) (lf 101167217803412) (lf 101167217803412)) (lf 12175256455500821782594) (lf 59930162274341)) (node (node (lf 14966579355) (lf 3260747) (lf 14966579355) (lf 14966579355)) (node (lf 11584825526706189451290) (lf 123158187999296) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 5839167571) (lf 68727060930637))) (node (node (node (lf 873787397950718084) (lf 2089195) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6789194545579406164104) (lf 3441021) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371810785588751483038) (lf 52232909905995)) (node (node (lf 1712273) (lf 3416479) (lf 1712273) (lf 1712273)) (node (lf 16040452263) (lf 13422362631) (lf 16040452263) (lf 16040452263)) (lf 117111747289283) (lf 140202699579599)) (node (node (lf 1269787) (lf 3244337) (lf 1269787) (lf 1269787)) (node (lf 104465954168982) (lf 128654135607336) (lf 104465954168982) (lf 104465954168982)) (lf 13758980293) (lf 1612349146315407398)) (node (node (lf 123708011454621) (lf 3539285) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311925) (lf 139651399532616) (lf 68723839311925) (lf 68723839311925)) (lf 1531270608053633044) (lf 139104396091565))) (node (node (node (lf 1237127) (lf 141304224522429) (lf 1237127) (lf 1237127)) (node (lf 10994736874783114616866) (lf 1089553) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421873) (lf 139103053766869)) (node (node (lf 1220629) (lf 3244303) (lf 1220629) (lf 1220629)) (node (lf 106114751766697) (lf 16643981319) (lf 106114751766697) (lf 106114751766697)) (lf 5839052867) (lf 1585320401054597152)) (node (node (lf 4093878299) (lf 3277113) (lf 4093878299) (lf 4093878299)) (node (lf 11511308769138242404392) (lf 136351522422836) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 6375989319) (lf 6778593321)) (node (node (lf 93469629776035) (lf 3318163) (lf 93469629776035) (lf 93469629776035)) (node (lf 139101174472877) (lf 138552827412566) (lf 139101174472877) (lf 139101174472877)) (lf 52232641470487) (lf 69826438324271))) (node (node (node (lf 1286277) (lf 1153061708313116862) (lf 1286277) (lf 1286277)) (node (lf 4094009381) (lf 14362001413) (lf 4094009381) (lf 4094009381)) (lf 9445602264933595480224) (lf 9298167940976408625308)) (node (node (lf 7822230220957683957892) (lf 3162395) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 92484965266054652776169490) (lf 13422362641) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 119310502125765) (lf 827491)) (node (node (lf 2214846491) (lf 3522881) (lf 2214846491) (lf 2214846491)) (node (lf 16711622837) (lf 105565599039546) (lf 16711622837) (lf 16711622837)) (lf 62128917192783) (lf 13355929156955920744490)) (node (node (lf 125906229469349) (lf 3228009) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356211743) (lf 131956697071716) (lf 35738356211743) (lf 35738356211743)) (lf 48934106603593) (lf 7584194609)))) (node (node (node (node (lf 548883) (lf 206716306915384) (lf 548883) (lf 548883)) (node (lf 819750800901554310) (lf 3375481) (lf 819750800901554310) (lf 819750800901554310)) (lf 140200686117047) (lf 123709622493385)) (node (node (lf 1433759) (lf 9482770506747171700928) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 1105937) (lf 7449468971) (lf 7449468971)) (lf 46734143692867) (lf 123710025195735)) (node (node (lf 14564139159) (lf 3424553) (lf 14564139159) (lf 14564139159)) (node (lf 34638441930775) (lf 17046683665) (lf 34638441930775) (lf 34638441930775)) (lf 129207314800843) (lf 15839568036)) (node (node (lf 8191210140627843104918) (lf 3457359) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548349) (lf 136352327729216) (lf 1548349) (lf 1548349)) (lf 6107619411) (lf 110016382146554406048989228))) (node (node (node (lf 303109) (lf 1925307) (lf 303109) (lf 303109)) (node (lf 828759099802173576) (lf 3359103) (lf 828759099802173576) (lf 828759099802173576)) (lf 35738356260921) (lf 1558297154224275530)) (node (node (lf 3422724115) (lf 3547567) (lf 3422724115) (lf 3422724115)) (node (lf 26941189365801) (lf 14362001415) (lf 26941189365801) (lf 26941189365801)) (lf 125907840344261) (lf 9371954918371161194654)) (node (node (lf 50031738707987) (lf 3375413) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515577) (lf 139649252048936) (lf 1515577) (lf 1515577)) (lf 15906513101) (lf 827433)) (node (node (lf 2617548835) (lf 3473751) (lf 2617548835) (lf 2617548835)) (node (lf 68723570810909) (lf 125358553464916) (lf 68723570810909) (lf 68723570810909)) (lf 121510330671253) (lf 9298226494919463764140))) (node (node (node (lf 13490266249) (lf 210015244632158) (lf 13490266249) (lf 13490266249)) (node (lf 129205167055019) (lf 12080021509) (lf 129205167055019) (lf 129205167055019)) (lf 141300197744825) (lf 123709890928845)) (node (node (lf 10182836931262867980292) (lf 3490067) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7084346957107568115856) (lf 17046683655) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 118210990497987) (lf 141302345490641)) (node (node (lf 10805813403) (lf 3506491) (lf 10805813403) (lf 10805813403)) (node (lf 136901614297269) (lf 105565330604086) (lf 136901614297269) (lf 136901614297269)) (lf 14027448523) (lf 8120770601)) (node (node (lf 29140078370853) (lf 3440993) (lf 29140078370853) (lf 29140078370853)) (node (lf 7084401006900703232156) (lf 128657491050586) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 12617996333166656897046) (lf 132507192090831))) (node (node (node (lf 1679517) (lf 141304358969569) (lf 1679517) (lf 1679517)) (node (lf 11611234469) (lf 15033171973) (lf 11611234469) (lf 11611234469)) (lf 4765294659) (lf 69825498701915)) (node (node (lf 10256632915856606773254) (lf 3178785) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 31339638579221) (lf 14362001425) (lf 31339638579221) (lf 31339638579221)) (lf 972891882211819716) (lf 876643)) (node (node (lf 2080595991) (lf 3178821) (lf 2080595991) (lf 2080595991)) (node (lf 16711622825) (lf 119859250413626) (lf 16711622825) (lf 16711622825)) (lf 101553901283135817486237712) (lf 62129722712165)) (node (node (lf 8412526040113556504708) (lf 3441003) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 34638576148527) (lf 131957099724906) (lf 34638576148527) (lf 34638576148527)) (lf 66526426882121) (lf 132507192107185)))) (node (node (node (node (lf 1335429) (lf 140754200232120) (lf 1335429) (lf 1335429)) (node (lf 3825541159) (lf 3473785) (lf 3825541159) (lf 3825541159)) (lf 105015911309471) (lf 14564368585)) (node (node (lf 1187857) (lf 3162371) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 12080021511) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 46734412161093) (lf 123710025162959)) (node (node (lf 14563844233) (lf 3244331) (lf 14563844233) (lf 14563844233)) (node (lf 93694038668630720082395158) (lf 102265856147496) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 5436448843) (lf 909411)) (node (node (lf 10625612834976808796176) (lf 3342673) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 68723839311931) (lf 117661166649416) (lf 68723839311931) (lf 68723839311931)) (lf 6107586579) (lf 132507057873069))) (node (node (node (lf 1351813) (lf 208915598770236) (lf 1351813) (lf 1351813)) (node (lf 58827026571307) (lf 3473791) (lf 58827026571307) (lf 58827026571307)) (lf 35738222010401) (lf 12765570287405265141786)) (node (node (lf 5570224147) (lf 3178765) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446953) (lf 15033171975) (lf 62126769446953) (lf 62126769446953)) (lf 8412634141899923931268) (lf 1843297)) (node (node (lf 102814874558611) (lf 3522869) (lf 102814874558611) (lf 102814874558611)) (node (lf 35737953558569) (lf 109963242962996) (lf 35737953558569) (lf 35737953558569)) (lf 1695823) (lf 991305)) (node (node (lf 3422871587) (lf 3227993) (lf 3422871587) (lf 3422871587)) (node (lf 106115557187741) (lf 138552693194836) (lf 106115557187741) (lf 106115557187741)) (lf 120960574849172) (lf 62129856929839))) (node (node (node (lf 630801) (lf 1720444884026638398) (lf 630801) (lf 630801)) (node (lf 1053944579064422562) (lf 12482723845) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115557105825) (lf 139103322218653)) (node (node (lf 14295408787) (lf 3277077) (lf 14295408787) (lf 14295408787)) (node (lf 3959857203) (lf 12080021521) (lf 3959857203) (lf 3959857203)) (lf 963883583378350214) (lf 141302345474265)) (node (node (lf 10805813397) (lf 3162431) (lf 10805813397) (lf 10805813397)) (node (lf 12416639145) (lf 119858981978166) (lf 12416639145) (lf 12416639145)) (lf 13893198023) (lf 61030211084331)) (node (node (lf 88255274378863047984037892) (lf 3375461) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298010295745849426076) (lf 139652607492186) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 122609976533143) (lf 1144046262788374734))) (node (node (node (lf 385041) (lf 141304358772929) (lf 385041) (lf 385041)) (node (lf 15906250925) (lf 15704342533) (lf 15906250925) (lf 15906250925)) (lf 5033746499) (lf 53332690001951)) (node (node (lf 12282224791) (lf 3293473) (lf 12282224791) (lf 12282224791)) (node (lf 11363464596172608782356) (lf 15033171985) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 972891882211819656) (lf 7181459491)) (node (node (lf 6375596055) (lf 3162439) (lf 6375596055) (lf 6375596055)) (node (lf 33539064487963) (lf 131953878499386) (lf 33539064487963) (lf 33539064487963)) (lf 132506252353743) (lf 68726792478821)) (node (node (lf 2751782947) (lf 3285391) (lf 2751782947) (lf 2751782947)) (node (lf 69823216705567) (lf 136355548954736) (lf 69823216705567) (lf 69823216705567)) (lf 66526963769417) (lf 1153054011731837136)))) (node (node (node (node (lf 1597575) (lf 2089213) (lf 1597575) (lf 1597575)) (node (lf 97318121824421) (lf 3219847) (lf 97318121824421) (lf 97318121824421)) (lf 140200551833759) (lf 16711950553)) (node (node (lf 663569) (lf 3227907) (lf 663569) (lf 663569)) (node (lf 16040468655) (lf 12482723847) (lf 16040468655) (lf 16040468655)) (lf 97926681079912863791333380) (lf 140202833862815)) (node (node (lf 972878685320429716) (lf 3522861) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11437260579666835849238) (lf 117659019165736) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7315529805) (lf 909351)) (node (node (lf 15100813471) (lf 3391829) (lf 15100813471) (lf 15100813471)) (node (lf 68723570860077) (lf 128656283091016) (lf 68723570860077) (lf 68723570860077)) (lf 48933972254741) (lf 139104396091621))) (node (node (node (lf 188423) (lf 17249050845) (lf 188423) (lf 188423)) (node (lf 58827026554915) (lf 1105925) (lf 58827026554915) (lf 58827026554915)) (lf 11806208975238779502624) (lf 123709890977997)) (node (node (lf 10134659219) (lf 3293453) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 15704342535) (lf 132503030849709) (lf 132503030849709)) (lf 47833655337027) (lf 12986944728738332016672)) (node (node (lf 981886983818403986) (lf 3473719) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 66524816023605) (lf 123157382692916) (lf 66524816023605) (lf 66524816023605)) (lf 7449747535) (lf 7584129097)) (node (node (lf 87650737709102135901454371) (lf 3490139) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 139100906021045) (lf 125358687682646) (lf 139100906021045) (lf 139100906021045)) (lf 48934106587159) (lf 8523735147))) (node (node (node (lf 9887797121271134814212) (lf 141304358756543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4094009387) (lf 13422362629) (lf 4094009387) (lf 4094009387)) (lf 141300197630113) (lf 8265136760400524181660)) (node (node (lf 12147990677) (lf 3211543) (lf 12147990677) (lf 12147990677)) (node (lf 3691405347) (lf 12482723857) (lf 3691405347) (lf 3691405347)) (lf 48933166964805) (lf 9445746397716005191840)) (node (node (lf 14832345237) (lf 3375425) (lf 14832345237) (lf 14832345237)) (node (lf 12953526453) (lf 131953610063926) (lf 12953526453) (lf 12953526453)) (lf 8781650092566125297862) (lf 61030076801099)) (node (node (lf 125905692565667) (lf 3408231) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738356244527) (lf 136354475212896) (lf 35738356244527) (lf 35738356244527)) (lf 999917878962077846) (lf 1974385))) (node (node (node (lf 647215) (lf 141304224686305) (lf 647215) (lf 647215)) (node (lf 8707709976289488486564) (lf 16643981317) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6644392003) (lf 69825364451415)) (node (node (lf 118209782145171) (lf 3522851) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973625493) (lf 15704342545) (lf 101716973625493) (lf 101716973625493)) (lf 58829040083011) (lf 59930162520133)) (node (node (lf 12819112095) (lf 3408201) (lf 12819112095) (lf 12819112095)) (node (lf 32439015923739) (lf 109964048269376) (lf 32439015923739) (lf 32439015923739)) (lf 132506252353737) (lf 68726792478765)) (node (node (lf 3691307043) (lf 3482023) (lf 3691307043) (lf 3691307043)) (node (lf 96114251527134608856825886) (lf 139654620758136) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 136903762043093) (lf 1153054011731607728))))) (node (node (node (node (node (lf 286727) (lf 203416228479026) (lf 286727) (lf 286727)) (node (lf 100617059377319) (lf 3506547) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117051) (lf 136903762043081)) (node (node (lf 1302663) (lf 141303956119745) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 17046741118) (lf 7449485359) (lf 7449485359)) (lf 111063963566275) (lf 69825364418591)) (node (node (lf 14563860629) (lf 3162407) (lf 14563860629) (lf 14563860629)) (node (lf 103366241058964) (lf 16644186232) (lf 103366241058964) (lf 103366241058964)) (lf 12175328513094859710530) (lf 13134568224772871192612)) (node (node (lf 12819095703) (lf 3342667) (lf 12819095703) (lf 12819095703)) (node (lf 11584834533905444192282) (lf 125357211287616) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 6107603027) (lf 68727060930605))) (node (node (node (lf 1089541) (lf 2089179) (lf 1089541) (lf 1089541)) (node (lf 828759099802173604) (lf 3473789) (lf 828759099802173604) (lf 828759099802173604)) (lf 9371810785588483047582) (lf 52232909905947)) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 13422878792) (lf 16040583343) (lf 16040583343)) (lf 125907840311491) (lf 140202699579551)) (node (node (lf 50029725442067) (lf 3260721) (lf 50029725442067) (lf 50029725442067)) (node (lf 101167352037526) (lf 131952670539816) (lf 101167352037526) (lf 101167352037526)) (lf 15906480331) (lf 925797)) (node (node (lf 15101075617) (lf 3359063) (lf 15101075617) (lf 15101075617)) (node (lf 68723839311917) (lf 117661971955796) (lf 68723839311917) (lf 68723839311917)) (lf 1531272257522401300) (lf 139104127590605))) (node (node (node (lf 1368199) (lf 1153060608667254972) (lf 1368199) (lf 1368199)) (node (lf 10994736881380318609451) (lf 1187973) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115691421857) (lf 121510733455517)) (node (node (lf 46731190509587) (lf 3260687) (lf 46731190509587) (lf 46731190509587)) (node (lf 132503030833321) (lf 16644104312) (lf 132503030833321) (lf 132503030833321)) (lf 5839118407) (lf 123710025212121)) (node (node (lf 2214830101) (lf 3359035) (lf 2214830101) (lf 2214830101)) (node (lf 106115288719541) (lf 138550545711156) (lf 106115288719541) (lf 106115288719541)) (lf 7449731143) (lf 8121098313)) (node (node (lf 1351717) (lf 3342687) (lf 1351717) (lf 1351717)) (node (lf 139101174472861) (lf 139652339056726) (lf 139101174472861) (lf 139101174472861)) (lf 52232641372183) (lf 8523735119))) (node (node (node (lf 1417349) (lf 141304359002361) (lf 1417349) (lf 1417349)) (node (lf 7315234853) (lf 14362386518) (lf 7315234853) (lf 7315234853)) (lf 9445602264933327044768) (lf 1826911)) (node (node (lf 1237015) (lf 3195163) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 13422960712) (lf 1482805) (lf 1482805)) (lf 119311039013063) (lf 7181475939)) (node (node (lf 2214846487) (lf 3547567) (lf 2214846487) (lf 2214846487)) (node (lf 12953526441) (lf 109963645616186) (lf 12953526441) (lf 12953526441)) (lf 53331750395977) (lf 13355938164155175485482)) (node (node (lf 125906229502117) (lf 3260777) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823350956087) (lf 136354743648356) (lf 69823350956087) (lf 69823350956087)) (lf 66526426882133) (lf 13577312605488510795824)))) (node (node (node (node (lf 548899) (lf 141303956054201) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 3408249) (lf 1384489) (lf 1384489)) (lf 140200686117039) (lf 136904298930389)) (node (node (lf 1695903) (lf 9482770506747171569856) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 1187975) (lf 4228243495) (lf 4228243495)) (lf 55530236715075) (lf 123710025195727)) (node (node (lf 12416458901) (lf 3457321) (lf 12416458901) (lf 12416458901)) (node (lf 31339772698647) (lf 17046839422) (lf 31339772698647) (lf 31339772698647)) (lf 981897982156300482) (lf 15369535652)) (node (node (lf 1318945) (lf 3178833) (lf 1318945) (lf 1318945)) (node (lf 35738222026805) (lf 138551351017536) (lf 35738222026805) (lf 35738222026805)) (lf 5839151171) (lf 110016824881924623227781164))) (node (node (node (lf 565253) (lf 1794235) (lf 565253) (lf 565253)) (node (lf 828759099802157192) (lf 3383707) (lf 828759099802157192) (lf 828759099802157192)) (lf 35738356260897) (lf 1558297154224275482)) (node (node (lf 5570207763) (lf 3383707) (lf 5570207763) (lf 5570207763)) (node (lf 35737416622121) (lf 14362402902) (lf 35737416622121) (lf 35737416622121)) (lf 125908377215173) (lf 9371954918371161129118)) (node (node (lf 10404224882845128286226) (lf 3391797) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35737953558581) (lf 100067638165556) (lf 35737953558581) (lf 35737953558581)) (lf 14832738501) (lf 991345)) (node (node (lf 2885984291) (lf 3490135) (lf 2885984291) (lf 2885984291)) (node (lf 95507501207548606221221916) (lf 128657088397396) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 120960776315076) (lf 1957999))) (node (node (node (lf 7379454313395251101828) (lf 210015244632126) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129205167022243) (lf 12080685108) (lf 129205167022243) (lf 129205167022243)) (lf 141300197744801) (lf 139103322218709)) (node (node (lf 10182981046450943836164) (lf 3178773) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8855234388183685070992) (lf 17046757502) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 118211393167559) (lf 123710025113761)) (node (node (lf 10537361557) (lf 3522875) (lf 10537361557) (lf 10537361557)) (node (lf 106115288719529) (lf 109963377180726) (lf 106115288719529) (lf 106115288719529)) (lf 14027448519) (lf 13282196226605524254760)) (node (node (lf 55528357437477) (lf 3490145) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808194401697964) (lf 131956025983066) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 12617969311018801217558) (lf 132507192090799))) (node (node (node (lf 1679533) (lf 141304358969537) (lf 1679533) (lf 1679533)) (node (lf 12684992683) (lf 15033475168) (lf 12684992683) (lf 12684992683)) (lf 5033730115) (lf 53332690034719)) (node (node (lf 10256777031044682629126) (lf 3211553) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 33538661834773) (lf 14362484822) (lf 33538661834773) (lf 33538661834773)) (lf 7969930299079227113608) (lf 811075)) (node (node (lf 4228112411) (lf 3195205) (lf 4228112411) (lf 4228112411)) (node (lf 1531963) (lf 123157785346106) (lf 1531963) (lf 1531963)) (lf 114912858317001) (lf 68727060930667)) (node (node (lf 1368103) (lf 3457387) (lf 1368103) (lf 1368103)) (node (lf 34638576148511) (lf 136355146301546) (lf 34638576148511) (lf 34638576148511)) (lf 53332287332425) (lf 132507191877809)))) (node (node (node (node (lf 1597573) (lf 16711876792) (lf 1597573) (lf 1597573)) (node (lf 3288670245) (lf 3506553) (lf 3288670245) (lf 3288670245)) (lf 140200551866551) (lf 16711885013)) (node (node (lf 139273) (lf 3187075) (lf 139273) (lf 139273)) (node (lf 11879702699) (lf 12080701492) (lf 11879702699) (lf 11879702699)) (lf 55531042054213) (lf 140202833862871)) (node (node (lf 12416458889) (lf 3260715) (lf 12416458889) (lf 12416458889)) (node (lf 11437260579666835947558) (lf 105564391079976) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5167996997) (lf 811079)) (node (node (lf 10625756950164884652048) (lf 3277139) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 33539064504365) (lf 119860189937736) (lf 33539064504365) (lf 33539064504365)) (lf 102157552558725185994768402) (lf 139104127639781))) (node (node (node (lf 1613957) (lf 25502392380) (lf 1613957) (lf 1613957)) (node (lf 32438613270563) (lf 3506559) (lf 32438613270563) (lf 32438613270563)) (lf 35738221944865) (lf 14967087323)) (node (node (lf 3422773267) (lf 3195149) (lf 3422773267) (lf 3422773267)) (node (lf 91882494582086001678942224) (lf 15033491552) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8412670172895966150788) (lf 53332690018385)) (node (node (lf 120407060603027) (lf 3359031) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524816023607) (lf 116560312827956) (lf 66524816023607) (lf 66524816023607)) (lf 5436465227) (lf 991273)) (node (node (lf 6644097059) (lf 3359067) (lf 6644097059) (lf 6644097059)) (node (lf 139101174472891) (lf 139652204838996) (lf 139101174472891) (lf 139101174472891)) (lf 990910679573102740) (lf 8523751535))) (node (node (node (lf 368669) (lf 17249067247) (lf 368669) (lf 368669)) (node (lf 1417261) (lf 12483338298) (lf 1417261) (lf 1417261)) (lf 141300197728433) (lf 139103053717709)) (node (node (lf 99516339626131) (lf 3293461) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187619) (lf 12080783412) (lf 3557187619) (lf 3557187619)) (lf 963883583311200390) (lf 123709890896033)) (node (node (lf 12684894365) (lf 3277119) (lf 12684894365) (lf 12684894365)) (node (lf 136901614297257) (lf 123157516910646) (lf 136901614297257) (lf 136901614297257)) (lf 14966972615) (lf 59930565173323)) (node (node (lf 99517145063587) (lf 3391845) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298023808193998979228) (lf 125359358771296) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 122060287959238) (lf 1144046262788374702))) (node (node (node (lf 647185) (lf 141304224751857) (lf 647185) (lf 647185)) (node (lf 12684992677) (lf 15704563818) (lf 12684992677) (lf 12684992677)) (lf 5570617411) (lf 69825498701903)) (node (node (lf 14429708439) (lf 3359011) (lf 14429708439) (lf 14429708439)) (node (lf 11363446580124630417428) (lf 15033573472) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 972891882211803272) (lf 1876069)) (node (node (lf 6375858207) (lf 3211591) (lf 6375858207) (lf 6375858207)) (node (lf 34638576115755) (lf 136351925076026) (lf 34638576115755) (lf 34638576115755)) (lf 123709085556937) (lf 59930565189709)) (node (node (lf 30239724216359) (lf 3375473) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216672815) (lf 138554572243056) (lf 69823216672815) (lf 69823216672815)) (lf 12691792317210438565960) (lf 1153054011731837104)))) (node (node (node (node (lf 1335443) (lf 2072811) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 3375485) (lf 92919941079177) (lf 92919941079177)) (lf 7084410014100092207262) (lf 16711885001)) (node (node (lf 1187977) (lf 3260675) (lf 1187977) (lf 1187977)) (node (lf 11745452199) (lf 12483354682) (lf 11745452199) (lf 11745452199)) (lf 112713432342723) (lf 122610245099727)) (node (node (lf 972878684649324680) (lf 3440943) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11437260579116744491030) (lf 119858042454056) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7315497029) (lf 7449894983)) (node (node (lf 123708011454623) (lf 3424597) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570860061) (lf 131954818023496) (lf 68723570860061) (lf 68723570860061)) (lf 1531272257522516036) (lf 132507057823949))) (node (node (node (lf 319495) (lf 16980484317) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 1089543) (lf 58827831894059) (lf 58827831894059)) (lf 11806208975238511067168) (lf 139103322218715)) (node (node (lf 10403094675) (lf 3326221) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783081) (lf 15704580202) (lf 106114751783081) (lf 106114751783081)) (lf 47834058006599) (lf 1585320401457315872)) (node (node (lf 1286173) (lf 3522871) (lf 1286173) (lf 1286173)) (node (lf 66524279119913) (lf 125356405981236) (lf 66524279119913) (lf 66524279119913)) (lf 5302214727) (lf 7584129065)) (node (node (lf 11208532131) (lf 3539291) (lf 11208532131) (lf 11208532131)) (node (lf 106115557138605) (lf 128657222615126) (lf 106115557138605) (lf 106115557138605)) (lf 52232775720983) (lf 7449960527))) (node (node (node (lf 1286289) (lf 17114718431) (lf 1286289) (lf 1286289)) (node (lf 7315234859) (lf 13422862408) (lf 7315234859) (lf 7315234859)) (lf 7121298999747529801888) (lf 9298167940976811344028)) (node (node (lf 14295474325) (lf 3227927) (lf 14295474325) (lf 14295474325)) (node (lf 3691405331) (lf 12483436602) (lf 3691405331) (lf 3691405331)) (lf 4899528773) (lf 9445746397716005126304)) (node (node (lf 14832607389) (lf 3408193) (lf 14832607389) (lf 14832607389)) (node (lf 136902151184565) (lf 136351656640566) (lf 136902151184565) (lf 136902151184565)) (lf 1712209) (lf 61030076801067)) (node (node (lf 125906229436579) (lf 3424615) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738356244511) (lf 138553498501216) (lf 35738356244511) (lf 35738356244511)) (lf 122060220711062) (lf 7584211053))) (node (node (node (lf 9961593105864873607174) (lf 141304224686273) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1433647) (lf 16644087928) (lf 1433647) (lf 1433647)) (lf 97322144410151951708749891) (lf 52232909938719)) (node (node (lf 118209782210711) (lf 3178789) (lf 118209782210711) (lf 118209782210711)) (node (lf 103915996881045) (lf 15704662122) (lf 103915996881045) (lf 103915996881045)) (lf 58829979623499) (lf 7315693637)) (node (node (lf 14966595743) (lf 3162443) (lf 14966595743) (lf 14966595743)) (node (lf 11584834534455804051498) (lf 116561118134336) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 8265082710607389065360) (lf 68727060930661)) (node (node (lf 3691372583) (lf 3359091) (lf 3691372583) (lf 3691372583)) (node (lf 96114251527134608588390430) (lf 139654889193596) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 14564384981) (lf 1153054011597390000))))) (node (node (node (node (node (lf 548871) (lf 2039929) (lf 548871) (lf 548871)) (node (lf 783718705347707014) (lf 3539315) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115691372719) (lf 14564384969)) (node (node (lf 1433735) (lf 141303419248833) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 139271) (lf 3154468903) (lf 3154468903)) (lf 1613893) (lf 105784551419033653416149022)) (node (node (lf 10805764233) (lf 3227943) (lf 10805764233) (lf 10805764233)) (node (lf 846777897163456660) (lf 16912449553) (lf 846777897163456660) (lf 846777897163456660)) (lf 12175328519692063703115) (lf 130307497435301)) (node (node (lf 14966579351) (lf 3391821) (lf 14966579351) (lf 14966579351)) (node (lf 12819341499) (lf 128655746220096) (lf 12819341499) (lf 12819341499)) (lf 5704933443) (lf 68726792429645))) (node (node (node (lf 73733) (lf 2089147) (lf 73733) (lf 73733)) (node (lf 792726454291169416) (lf 3506557) (lf 792726454291169416) (lf 792726454291169416)) (lf 9371806279240076607646) (lf 52232909840411)) (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 14227767303) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125908377182403) (lf 9371954918371161194702)) (node (node (lf 50031738724379) (lf 3309873) (lf 50031738724379) (lf 50031738724379)) (node (lf 855785096552431766) (lf 136350717116456) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027432133) (lf 991333)) (node (node (lf 8265006124671624773776) (lf 3408215) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723839311901) (lf 119860995244116) (lf 68723839311901) (lf 68723839311901)) (lf 121510599237781) (lf 139104127590573))) (node (node (node (lf 1630343) (lf 2089087) (lf 1630343) (lf 1630343)) (node (lf 102815948431523) (lf 11274616837) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744829) (lf 139103053766861)) (node (node (lf 46732801122323) (lf 3293455) (lf 46732801122323) (lf 46732801122323)) (node (lf 132504104607917) (lf 16912449543) (lf 132504104607917) (lf 132504104607917)) (lf 98530627489893313900199942) (lf 123710025212113)) (node (node (lf 4093911069) (lf 3391803) (lf 4093911069) (lf 4093911069)) (node (lf 101717107974313) (lf 139650057355316) (lf 101717107974313) (lf 101717107974313)) (lf 7449862223) (lf 8121098281)) (node (node (lf 29139809902627) (lf 3375457) (lf 29139809902627) (lf 29139809902627)) (node (lf 139100905971885) (lf 123159932829786) (lf 139100905971885) (lf 139100905971885)) (lf 12617996333166656897094) (lf 8523735087))) (node (node (node (lf 1679493) (lf 141304359002353) (lf 1679493) (lf 1679493)) (node (lf 7315365933) (lf 14630469637) (lf 7315365933) (lf 7315365933)) (lf 9445602263833815416992) (lf 53332690034775)) (node (node (lf 47832446984211) (lf 3244315) (lf 47832446984211) (lf 47832446984211)) (node (lf 33538930286643) (lf 14227767313) (lf 33538930286643) (lf 33538930286643)) (lf 119311039013061) (lf 6778806339)) (node (node (lf 4228128799) (lf 3391811) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184553) (lf 116560715481146) (lf 136902151184553) (lf 136902151184553)) (lf 62128917192781) (lf 1071986469458493610)) (node (node (lf 6641602578041397330052) (lf 3359083) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823350956079) (lf 138553766936676) (lf 69823350956079) (lf 69823350956079)) (lf 53332287348809) (lf 141303419363565)))) (node (node (node (node (lf 9518817198302440767492) (lf 17181909208) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26940786663461) (lf 3424633) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117023) (lf 15101272277)) (node (node (lf 1695919) (lf 9482770506746634698944) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 11274616839) (lf 7449468967) (lf 7449468967)) (lf 46734412128323) (lf 140202833862875)) (node (node (lf 14563942549) (lf 3162411) (lf 14563942549) (lf 14563942549)) (node (lf 34638307680295) (lf 98967321215016) (lf 34638307680295) (lf 34638307680295)) (lf 1053955576194228418) (lf 129757741613220)) (node (node (lf 53330676293663) (lf 3211601) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222026797) (lf 139650862661696) (lf 35738222026797) (lf 35738222026797)) (lf 5839151123) (lf 132507057873125))) (node (node (node (lf 1122437) (lf 2072701) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 3408255) (lf 1400875) (lf 1400875)) (lf 35738356228129) (lf 1558297154224209946)) (node (node (lf 1812127763) (lf 3178761) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605737) (lf 14630469639) (lf 35737416605737) (lf 35737416605737)) (lf 125908377247941) (lf 9371954918370892693662)) (node (node (lf 10404368998033204142098) (lf 3424565) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339772813353) (lf 102266661453876) (lf 31339772813353) (lf 31339772813353)) (lf 15906480325) (lf 925769)) (node (node (lf 6644080675) (lf 3539287) (lf 6644080675) (lf 6644080675)) (node (lf 106115557187765) (lf 131955623329876) (lf 106115557187765) (lf 106115557187765)) (lf 120960776315028) (lf 7584211051))) (node (node (node (lf 237585) (lf 210015244501054) (lf 237585) (lf 237585)) (node (lf 837765199746654370) (lf 12214255621) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557171377) (lf 123709890928797)) (node (node (lf 10537312403) (lf 3195157) (lf 10537312403) (lf 10537312403)) (node (lf 8855301943827497320592) (lf 11274616849) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 118211393151171) (lf 141302345490593)) (node (node (lf 12684861595) (lf 3277117) (lf 12684861595) (lf 12684861595)) (node (lf 12953526455) (lf 116560447045686) (lf 12953526455) (lf 12953526455)) (lf 14966989007) (lf 1925227)) (node (node (lf 55528894308389) (lf 3514795) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808194401697948) (lf 136354072559706) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 12617996333166656798742) (lf 140203907735759))) (node (node (node (lf 918828892453732484) (lf 141304358904033) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879686309) (lf 15301640197) (lf 11879686309) (lf 11879686309)) (lf 5570601027) (lf 53332690001999)) (node (node (lf 12282159251) (lf 3244321) (lf 12282159251) (lf 12282159251)) (node (lf 33538930286613) (lf 14630469649) (lf 33538930286613) (lf 33538930286613)) (lf 936859236700815496) (lf 811043)) (node (node (lf 6375596059) (lf 3227973) (lf 6375596059) (lf 6375596059)) (node (lf 34638710399019) (lf 125356808634426) (lf 34638710399019) (lf 34638710399019)) (lf 123709085573321) (lf 62129722712141)) (node (node (lf 25841275035683) (lf 3178861) (lf 25841275035683) (lf 25841275035683)) (node (lf 69823216705591) (lf 138554169589866) (lf 69823216705591) (lf 69823216705591)) (lf 66526963769429) (lf 141303419347153)))) (node (node (node (node (lf 1204359) (lf 140754200232120) (lf 1204359) (lf 1204359)) (node (lf 3825541157) (lf 3539321) (lf 3825541157) (lf 3825541157)) (lf 140200551866543) (lf 136904298930377)) (node (node (lf 270353) (lf 3195139) (lf 270353) (lf 270353)) (node (lf 11879702695) (lf 12214255623) (lf 11879702695) (lf 11879702695)) (lf 55531042086981) (lf 123710025162911)) (node (node (lf 828750302433935496) (lf 3309867) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11437260579666835947542) (lf 109962437656616) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7315497035) (lf 811047)) (node (node (lf 10805829789) (lf 3342675) (lf 10805829789) (lf 10805829789)) (node (lf 33539064504349) (lf 123158724870216) (lf 33539064504349) (lf 33539064504349)) (lf 1744981) (lf 130307900350669))) (node (node (node (lf 1105927) (lf 208915598770236) (lf 1105927) (lf 1105927)) (node (lf 58827831877675) (lf 3539327) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238779568176) (lf 999920078253801626)) (node (node (lf 5570256915) (lf 3244301) (lf 5570256915) (lf 5570256915)) (node (lf 91882494649641645491191824) (lf 15301640199) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1630279) (lf 53332690018337)) (node (node (lf 837756402579759250) (lf 3408183) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279136297) (lf 117659824472116) (lf 66524279136297) (lf 66524279136297)) (lf 5436465223) (lf 598057)) (node (node (lf 3422904355) (lf 3391835) (lf 3422904355) (lf 3422904355)) (node (lf 103916399665325) (lf 119861129461846) (lf 103916399665325) (lf 103916399665325)) (lf 1761367) (lf 69826572574799))) (node (node (node (lf 630813) (lf 17249067231) (lf 630813) (lf 630813)) (node (lf 3288703019) (lf 12885426181) (lf 3288703019) (lf 3288703019)) (lf 141300197728417) (lf 139103053717661)) (node (node (lf 117108525670547) (lf 3326229) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187603) (lf 12214255633) (lf 3557187603) (lf 3557187603)) (lf 1646665) (lf 9445746397716005191888)) (node (node (lf 14832378013) (lf 3309887) (lf 14832378013) (lf 14832378013)) (node (lf 16711622839) (lf 125356540198966) (lf 16711622839) (lf 16711622839)) (lf 16040714439) (lf 59930565173291)) (node (node (lf 125905424130211) (lf 3424613) (lf 125905424130211) (lf 125905424130211)) (node (lf 1564735) (lf 128657893703776) (lf 1564735) (lf 1564735)) (lf 122060287959190) (lf 1080995317913600174))) (node (node (node (lf 647175) (lf 141304224751841) (lf 647175) (lf 647175)) (node (lf 15906218149) (lf 16107044869) (lf 15906218149) (lf 15906218149)) (lf 6644359235) (lf 69825498701855)) (node (node (lf 14429905047) (lf 3391779) (lf 14429905047) (lf 14429905047)) (node (lf 11363464594523139899412) (lf 15301640209) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 43435877294147) (lf 6778806341)) (node (node (lf 10805829787) (lf 3227975) (lf 10805829787) (lf 10805829787)) (node (lf 34638576115739) (lf 138550948364346) (lf 34638576115739) (lf 34638576115739)) (lf 132505178579145) (lf 59930565189677)) (node (node (lf 3154452519) (lf 3408241) (lf 3154452519) (lf 3154452519)) (node (lf 69823216672799) (lf 139654083887216) (lf 69823216672799) (lf 69823216672799)) (lf 123709622509781) (lf 1085498367919390896)))) (node (node (node (node (lf 1597587) (lf 2072795) (lf 1597587) (lf 1597587)) (node (lf 101716705222821) (lf 3391869) (lf 101716705222821) (lf 101716705222821)) (lf 9371810785588751548590) (lf 9150593986187843240136)) (node (node (lf 1319057) (lf 3326211) (lf 1319057) (lf 1319057)) (node (lf 16040452267) (lf 12885426183) (lf 16040452267) (lf 16040452267)) (lf 117111478853827) (lf 140202699612375)) (node (node (lf 972878685320429704) (lf 3178801) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105015642742935) (lf 123156577386536) (lf 105015642742935) (lf 105015642742935)) (lf 12249124497688531386436) (lf 7449894951)) (node (node (lf 12953329821) (lf 3473749) (lf 12953329821) (lf 12953329821)) (node (lf 35738221977645) (lf 136352864600136) (lf 35738221977645) (lf 35738221977645)) (lf 1531272257522515988) (lf 132507057823917))) (node (node (node (lf 581639) (lf 16980353213) (lf 581639) (lf 581639)) (node (lf 58827831861283) (lf 1106053) (lf 58827831861283) (lf 58827831861283)) (lf 11806208974138999439392) (lf 123709890977949)) (node (node (lf 10403111059) (lf 3162383) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849705) (lf 16107044871) (lf 132503030849705) (lf 132503030849705)) (lf 5839069255) (lf 1585320401457250336)) (node (node (lf 2214830107) (lf 3178809) (lf 2214830107) (lf 2214830107)) (node (lf 66524816023593) (lf 128654940913716) (lf 66524816023593) (lf 66524816023593)) (lf 6375989323) (lf 8121000009)) (node (node (lf 11476967587) (lf 3162463) (lf 11476967587) (lf 11476967587)) (node (lf 106115557138589) (lf 131955757547606) (lf 106115557138589) (lf 106115557138589)) (lf 48934106488855) (lf 7449960495))) (node (node (node (lf 1417361) (lf 17114587327) (lf 1417361) (lf 1417361)) (node (lf 3288703013) (lf 14227767301) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545776) (lf 9298167940976811278492)) (node (node (lf 14295670933) (lf 3277079) (lf 14295670933) (lf 14295670933)) (node (lf 3959840803) (lf 12885426193) (lf 3959840803) (lf 3959840803)) (lf 5436416069) (lf 9445746397715736690848)) (node (node (lf 8117414157133615939732) (lf 3440961) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12416622761) (lf 138550679928886) (lf 12416622761) (lf 12416622761)) (lf 53331750412365) (lf 13355938164705535475786)) (node (node (lf 99517413531813) (lf 3457383) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823350956091) (lf 139653010145376) (lf 69823350956091) (lf 69823350956091)) (lf 1777753) (lf 62129856946225))) (node (node (node (lf 1302673) (lf 141304224555201) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 16912449541) (lf 3288719403) (lf 3288719403)) (lf 13356277955) (lf 69825364451407)) (node (node (lf 7896026205551422750854) (lf 3195173) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103366442524836) (lf 16107044881) (lf 103366442524836) (lf 103366442524836)) (lf 58829979639883) (lf 7315693605)) (node (node (lf 10671579287) (lf 3195211) (lf 10671579287) (lf 10671579287)) (node (lf 11584834534455804051482) (lf 117660629778496) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 8855378520966094717072) (lf 62129722662989)) (node (node (lf 88858040197222780681601030) (lf 3391859) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691405495) (lf 123709622509769) (lf 811091))))))
set_option maxRecDepth 524288 in
private def p2459416 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x24c453f887510ca29dc5418569188619c421786c092630e8c69348a9991e2872270ca4b06220cac2708a7a8b8b1ed465744e1902a177c30d860914d6298c2708a5710da220c5418a770ce225ea188ca7b0622171452587df14c62044015802906ae293c16882f5126222a44d0880f1213177c30a8d228fbf1824407431194f6171452580e51ae60c444848a6b110a21dc440886b14ae29fc53b8a830fbe0f5c1f28323149d2426188890914ae21b44418a8314ee24b633888150bbe25ea484c5c5149600ac014892d1212185430e8a5f14b633646a28d371342228c53f88a9139221d4432893114ee2a0c17c8569188619c421686c0997b22b45158d1e925b177c484c81506231714525802b00520d5c1b4836b149e295c52382d105ea24b4451890912ba0c4454183e503f232f2188c02b004e21a453b82b304320c444328d59086d35d63388d6e9a8b00b401580291a8934de1d18d369ae729ec5318d731abd34de01580291a6d35ce30485c514960394015802906ae0da45278a5705a20bd4495892f115a22945158a230bae19946b78a8310ca29fc6b8c3a3106935be1f2884e9adb19c468f8d699906171a6b2ca11135117161b185c51021358e62485c69a2f28b44d245c58b8a295c6b18363110a21b44418a6b150629dc3388d69102a25ee30a861d14be296c66c8569133a345c35c45c586c620446b48d6309c30d8c01680271aca2a0c634886914d629dc40a86150c3a297c52d8cd90ad2266c451897b139213842e286b89acb0d8c0728d65102a310e30a861b14be29ac66c8c431a3d35ae1b188189ad3177c6b3c363102935961eb83e519ae293a6b1ca631ac30d8c6afc609102935760c6811e92ab01f41fc88c513e625526adc57b190d35661d18a7e994f00ac01482d1194d355e0f18d558f1e1c2a6a9c8d9143223aa688c5391a2132c61ac8cb0937f28644df4d51805a00a42d24d4f875e0bfa4e2c35905921172464c9c5114301f445088c89a9b0cac4084d4b86a220426a4c3511025351e4cd8a2113913516496899b05ea200c2d04d4388fe13426a0c79d00dd34fe3c787f69a7b1f14425490b9422242a69dc355102934e62ef88149a6f0be469acd29106934ce3cd8d31895a1c22697c7a10ff934b63ce87fc9a0f1e846834d2b881632d2694cc27125d349e68a8cd89a4b309c4ce4d2399b2297a690c3ff0645347e338884e9a3b212c68dcc8f138d346615080909a2f22944e54d15934220d44548a269887310c5154d138696204a688c53b1095343e1ae88129a1b28844964d0b8bfe175a684c68b0bad275651089d49a0f1e8c0374d0586ce2052681c4ad0e1934063dd872299ff12a42d64935926a28b44ad4cfd8e4e29ba67dc8a5141d33e638d884c99ef247c471ca1911c533d65078a1112bd33ce2ef880e99e3213c2a3884c99df01f409788c111cb286c4724ced8c222052671cce3125533ae338880b19d332444274ce78b8e15144254ce58f6e212a671c8ad1456213a670c2c908c91f7e015802907460be4495892d0fbe24ba66cc02d005233623efc8ad11462294515895d1446213421b87df1065337e1a5881099bb078c3854cdb895e01ba66cc5830b41335e1a58322921b0e4c41a48a7914e243266ac7a700dd334e1b3881099a32834667ca21143d33364518a1f1069332e3008cc9910a203a663c5fb102933162fd881299870d2c40a4c79805a00a463c4cc190da204265fc605101d32f6015802905a20bd418a8cbb986e24aa65cc66b109d32de33285d6996b0d141914cb38bee1a542eb4cb18592119a657c8ad14562132499c8ab126532b61b38cab859208aa651cca3133532a63cd87fc994f0bd4652c92d1947228c506880a99430f0c0374c9f9922202a64ec3470649326e45489a0993321e44094c979342273c4984c959442266a649c361102932465058c8f945a28aa646ca09120d2516456894499170b4c644c02b00520bd2643c4ad09e93216308880e990726a4640ca11146131fe1ae8c7d910620424bbca0912ed31ee37588048cf3162c33c84c50b8d31e62c285a098ef17e42ec4c5398a624b263ac58514bd31ce1e0846698e30d2c1924c6f9102203a636c8e9122b27cc48a4c6b85a60e6417849d9945a2762634c86b18cf186c4094c65877a01ba631c5fb0bad31864be8a1912d5317e386870b0a5e1e7c0374c5d8e1a1c2c29784b098b71b943b98c330ebe316650e8c57945a279a62ac72517b1314e5108a0c98a303a40738c2e93bf27ec4ef4c4f8186167a626c4870e11311e6238bd8989707e418a4c4998862692623c72517a9311625f8b96988722b44cc4c39801e074461c46478c8e01ba620c6070bb130fe460889980b6226445a4c3d9126003a61dc00f1873016c4498a19116530de5168934986b0fbc4264c33874620ca618c72717a930be0fd81fd185b003c03e889714362302615c8c100f930a64188c27914a288a612c353023d308e07b85d898431cb45ec4c1f8e5a2e2260ec3351015306e0f1870c98331cb45a04c1786762d2a60acb4b18270cfc5884c118e5a2eba607cc0d177217cc5c94c0d8bd217ac5cb4c0b98122d2c19d8b2c98130cc419a8b30980f300c602cbe50e4a2fca601c7270e5a2f8a600cbbb0bd22f525ffcbff18022e942f48ba8980317bc2f28bb897ff2ec45e085e117b5) (ReplayFast.packedGroup 6 0x271a430c0a30142395c43087fa9caf397c56c8b090142027c2328463071620d472b83691609395e1958a1d143e22b44518e57141a2bc4405868f0bd22bd272fc0a1013e102c72ec34f08c9395e2c58e5713fa201416c8e5b904e2b7272bce4b0f921bac57e4e4b814602843fd4e438d3e1b14041807f0c8619343544c038d3e1b14041807f0d5e18e4358469f9c861a7c6018b09161a1b143328ca9160a392c5808e570bf239663a28ae49caf392c58087391cae2be2725c0a30142392a72bc0a30142395c4568a2b10961eb43fd8e129caf028c050809d143a20c43b487fd16021d1472acc8715c9394e514893305e1390e34f808300fe390a4faca2b145a27d2717ce2f1439394604f809d06560cc456a85fd1c9f037c0904e4d915220d2725c7fd0ff61da43d68e499062391e454884a9c871b247214e458e8e2b42721c6350d59390635e8e3f906a38f666789c89c73027c04e80f71beb0d5c08f4c038d8a020c03f86430c9a1ab234fc6c50d2a37d4580805d00c21a7c32f8e39160a1d1457286951bea1b1402e80610d3e197c71c8b05014602742fc84f5095a300a71dc46315c138e64328ca89c6f0b441784e09824618b26fac05d00c21a5434f865f014602844338df50ff937f607b8d7e9bf710b435e4df580ba018434a869f0cbe1e6c57c8db700ba018434a869f0cbe219c3628ca98bf6203a362c06100ba37ec36286950d3e196a362ce0915d2199458686c515ea37f45808ca90f22028c050809d1bfe1eb43fe887510fa2c1457085ef109628ac4568a0b1be938d60f1822c9bff028c05087fb10821fda654c0a3014238d458288751bfe32a271acdab0146028404180810f361f643fb4dfd8d8a37ec57a8b0d1c122ba43328dfd15b238c45728e270c0a20541aa8e338e622b42718ce25138e38be4568a2b1c5b1ed44254dfd961a2ba43328dfc9c571c9457c4dfd8f6a212c51588ad138e38945728dfd0e5a2c14714c605102937f63da884b145622b44e38e2515ca37f456a83631c4f1cb45824dfd86560b443968b050c0a203c43c8ae11c4207e46fe4e258bda38362b486b88d8b1b143648e0d1c47203c5824e2187ca35bc70fc3151c3b28c470dca111271385e50889dc9c2328d464d859c9c1b2c346fd868b15e22ba42c286c51c12383456a8e1115c2385c56c82d11c36282c45689fd100a1bac40e8afc9c372ba45868dfb1c1a2b543628e1115c2385c56c8331101617c457280a3013a13cc2e98d851c331cd45684ca999522be2651cca30b3d385e04f809d1c2b03dc1a7811e9c2337ec3458af115d216143628e090cca0cec70888ad1456213c1ef882115b9384e3da8b009c1b37ec3458af115d21b243628e09161a16147068ad91c261994050809f1c2222b45158d6f109e2b841eb83c108c5384e050809f06560cd46398ae09c23282c4cc80a3013e027440585f115ca13cc27a85d3090e0464707c0c30b45383604f809d0692382e07b811e9c1337ec030805d0cc61a2c3304e0790ca2042702c7491601380e4d38a2113fd31262c184bf092a171c624859c9c0321946ffc72b102237f61b58ad09beb35e44058ad506560cfc6fa4dfb810601fc030805d0c6a198440d86b09bf3027c04e832b023d37de3fe879b1b5537d6568822d03c636aa6f9c38b1069358e6b18dde9be321944074def934a22b44e386bc9bdb345c5054deb892a16726f4c7ad0fed379e2c1859c9bcb199c35c4de38f62212a6f0c3611021377e2c1859e9bbb208440f8add15e2376e1ef8cb89bb321d43fe4963946e10e4455c8ab12c5375e338884a9bab0b6418b4c27984e275a6e9c34b05fd3746050809d06aa08b26e7c34508cd37361ec83169b97161c2c48c3a9b931dcc4194dc783f20c6244bca1b112d30fe61f807c9b8b098c12f843e9b871c945804dc185a20c5a6dfc7650ec2145c281492d8f7624b26dec361045936ee1c684389b730cec169838d05e122ce459805a9b6f1c9c5824db58142027c195833108ba0ffc56c4db387460cec6d8c8351b5f33444054c299852283a6d6c733160936ae3938af89b53186461ec73315c9225644a8c3c9b4f0f5c1c584629b4b12fc2e34da38ee620c24bec237047e18b431581270256140427e8c3a879f28644be43cd879e01a41e64da1906a28744568a2b186934b62bc8d2c99430f146504d9f8a56149c3844d9d869a0c826cdc1a30ca61b6a3d5c53100de194c3d54d999b322e5c3008b929b33181430b8bb89b2f14b425a4d958e4a2eea6c9cd93164a1cbc58b4d938e6e1cc45ce4d9180be018405187ab0ff9363e39b8a5c9b1b0b441698b49104e2d826c5c7290e562c5a6c4c81b103e2fec324c66b179d191e324864693cf20dc50e88ad13ce27f43af86231009361e3e785710ff536161b281a5023d360e30c86de9b030f041804d7f8bfa17626bec6930dad35ee164845e9af30cec4054d778bca33626b9c7fd05361fca6acc1d51a8b08041144d3784060c92693c6931a4713342ed4c438ed21c224d0c3ef1a3d266e539877314dd25ee64a8a0c925b0f9442644e186c62042188ca7b062213846a64909915a26942e344e1862229ec270832b1212295c442886d110629ac5418a7712f624b4531497b8656357a498c8a9106124261958d5f14c620542ef86150c3a186c4848a5f14b629ac4cd88a31392)) (q (ReplayFast.packedGroup 6 0x1a7c5768a2b160a39442eb8ad91d262b841f28e2310ea20545808b0d15b203941958e97062e24f44b28a371d213a5e56c82d106c62b52711ca2b1c453a4e43c880e9ca339445158b0515da017403085fb0c02198a728ce5115b22c242e28e931d2e2b5274dc3e51ce93a5e414882d15fa2b7474b882516193a5e1cc87bb1b413a4e7498a2b134a2c12749c69f14562c147288ad91612028c04f805d00c2198c36f888110d622145808b0d15c20f94709884d145e288450f8e929ceb0b446b8832d1d3939465768a2b160a39443008e389ce7330c56a4e5195da28ac582805d00c2198c2fd8e3894572bb402e80611d3628ac73a869f0146027c74b869f0da633e271dcaf50c722ba267cc0f70bad28ae7398b0d16121cb4580869f0146027c02e806115b228ac67c8e3b101639642ef86df0cc538ee05180a1013e28345078a211422287c5188831106a1da41c587f90f5a21341eb83e51c7533e65158ad90d3e028c04f805d00c2394433186030dbd28ae56c8e9f1ce62c343968b0100ba018451583e519f22b8274fc72d160201740308e51066a198c4438ae0945728ac0728e9e9a7f34fc57c4e9f9ce62c342e2869f0bae177c4058a0f142228c442687bb10522bf2515cad91ce62c34584872d16023a7c570833514562b6419a80a3014220c46b8876915aa3a8418d893d12ca28dc6f4884c9d43028404e81ed03f22b441af822a9d3f1cb4580805d00c233e64438e749457288c50e8a11145a24e45158cf906353a765118e1b062d3a6e40f85c49d33259449e4e95941e2844518884c9ce71cb45808e731d2a1cb4580869f0146027c4378e978dbe17fc61e4e9580ba018473ac6631cb31c9c3998af915ca17e472c4e6581ee2b62713c1e3044538361a684669bff0d9422e47d783f22b422e2c5c50fad370e051809d151a020c27984f5093e13526d5cc911095171673285c5101d32063dd8afc93bb320450049078bce38322e2c90710ea2c042e28e2a920f1a7c0518e65013e0174030865f0dbe171448387d78fae2c12483caf91102370a3ebcdab0b8b399434f80a3013e017403087d70cbe198436f8dff1cca1f5c02e80610cbe19845788b091cea1a7c2e28e5916091716051809f0dbe22044428ae10baa12dc2e248c38f5a21322e2cb010b8a2b744618e611c4d230e5808e95143a28b45158b011512024c3da884d109605d41f3867f00fa230c50489071c4e1ed451289fb13da288c50889dd0eda1bac680876103621cc40ff4e95943a28b451583e51d2117161ef890d0b8a2872748c7b5109939d634f80a31cca027c02e80610fae197c36f86611cea37fe586886b10de37fa73acaf115da1a7c0518e65013e017403087d70cbe1b7c33d8e75160a22044428b0115c23a5450e8a2d1456213c6f183df1d213a5634f80a31cca027c02e80610fae197c36f8e75160a2214570888116022c24749c90d1cc23a467138adc9ceb017403087d71cca198472ccc871879389e4158afc9bff2c0472c8b048faf1f5c6ff8e751c4d3a3e3a28b049cb33964643c0a3013a321a746c4b70b8d27e64fd89f89ceb37645808e6500ba0184407884110ee196c38484ad1ce93a2624087088faf3a2440e87d692f725ec2ce4e899cca1a7c051809f00ba01843cd8dd9160a3a2c744865a9d1721ec36f4dd98f36028c0508dd89d131ccc38484ad15c93a1e568835f15a93a161ef884c9bff37fc5804e7f8f6a12fc6b4884a9ccb39fc582861b1cc931ce050809f06ba31ca73fce650da601740308e7f0cc237de6fb88609d070c5c62883149d03230c03e4e7f9cca182c61e4e7d897e173273dc0e5022d399602e80610cb6184c30a8e649cf3272c50889a91b4939de3088e758e5e2b92739c8671bef028c0508df69ce31eb43fc4e6f8e8a2c02736cd1b0d7939966d68ae4939b273c4e64e618eda20c272dc80b1609390e0e2870c98b331643b04c03894e1c223ebc08301021f5a451c86b10de215e4308b048d8b1da43fb469f9806396c7218b091cca2b8434f8ad91cc22c143628857160219944868a1f114627247368af50c1a1b244074e6d915a1ae42b48ae51cd7184445248ad8bbe22961ab88148d3f399457086c51cc22c1442b8b011c862c2434f8aed0cca027c04e8e6b0d922bd445685df0bce2b944d28ad507460b4419688351446229449782f105e6030c2d88121095a0dac57c81cf15a122b645689a5813e02741b186151c9d22b65708b090146027c04e8ad507460b441968835143a287c51188ad114622944d289c9125e1ae4179856901862b9430884f3023212dc07285ce9cd739845828e5f0d8939966018e61160a21b442b8b011c862c2436286651cd6101456e8e6d1cc620d456a838b06ba3992736ca1f114627241b488130bbe18443068ae51c1a2bd2735cc031cc22c1443680a1013e0da42324e698ed21c2a733c86d0142027c205835108c93996050809f08ba216c2334e63873220d2730c85710c31cb458048579806215c4304e4b9146287c6b848619c86300c362886115b2392c582880f102218441aa8ae51cab1cdc5684e4b8142392c3e48d91187a028c04e84ad0c2613d2430c6c50d3e2bb46018e4310c22b8405180a11cbe2c143fd87c916120cd405180a1013a1ff46c887691062287c4518a0d1016177c2f58e549cbf18544074e579a2e) (ReplayFast.packedGroup 6 0x81a25ac035096912ce01a84b283d700cc0f541e9806607a20f3c03303cd3b460188f248a1f148c2874ecf9da23b3a449c6e30dda1bbc00781d31126286447e4c7b8cf6277663d89dd10a5283e025811e93ff069437049f5834a1b72285c9f5109913a651089ff18f5112e1b2850b0592112c2748aa915d21004201809114c2283c7b78bab125e35041d98f09833e119a507c44b102124e62ac854f0ff524be3fa85510ff9142e7aa8cd3089713a422583ff169e10145da8aa915d21004201809107ae3d9c5d88f7317563c2479e8b3518223c044438ba905a22ec42b8850b146228444978939141e0c5c40580e51e2e2ffa7b9cf671edd3dc602584f28a17213468f884f0f5a1eec5d286650cd62eb42668ba70a16156a7b7c72717613d9e274844b11063d865d788150c3a3d72274c4e917221cbc3998baf17623d5e1b38c7c93db27ec4f64a1f943e202a77bca110bbe283c4054ee199f6202a4d4c04b024113a65748a6109d226a41d983b100de3d5c5d88c110e4e0b242bb8ef7175526a627489a91762304416488c093530d9c7b3845e89d326a45a784e915d229847b08bb118221c9c43e87e717562ecc79e8ee107160ebc1d983b1166a01bc16884ab0e223d8e0e28f379a6a0bc2770cf6117621c9c5d584e918221f9c5548ae914c21c2438584a1095607840eb802300de04cc77044e989d23cdc5c88ae914c21cbc3998729175e2ec45d582c90fea0d9c6a083b308bd3cde79b82c91ec53cde79b83b115d229841d9806f09d23cfc7b14f6d8f2e1c427b5cc9f1bad3d8e2748f629e6f13a479b8f6785923d8e6088bb11eaf0d9c7934f3789d2117c1b38bb108c6304439387f51ec62eaa274c4e905922ebc7ab8bb518223cdc5d844e99ec22ec42748f009e7b0cac1988f3c89d33d845d88ae914c213a41d983b11ece01ba7b4ca11125d3d9e5748a6118221c9c2bb8bab1a821fda7b2c67b174d13a67b08bb106ca1c9c5d5845d18222ba45308f630fee15dc2744f6395d229840cf8d4093d328844f444e988ba1fdc27481e1033e01ba274c22d09d21c427b0c86d176a220c5d78f3790f22ecc4428f3717513d7e0a584609ebb1cbc5c848c186ca117a45acf4f0f8201f44608a1b116a20c43bd877900b53d6e5da882b0f762eb27acc4ab0e21287e50f8a0c9eaf1f6c4368f5598222ec27a9c58b17493d462bc86dc917f22fc03e4f4f875620d27a6c291051e0c527a5c3f71e9319dc42748bb80b6270c45d4f478cf63d162c585c69e87056c36c4f418eda20ca79fc7f50a561fea79ecf0916693cee41a8f39999e269a79bc82d10562e9c5d6866b1e6b378c4548e609e67039418c4f318f6a2eba797c1a308c5225e44b800e92df28244b74f2d87163cae06182f29e53263c4b6ca1b12d93c9e30e88169e4b02f40a680e29e4706fc0f54f218096045a78fc04b0c3a047a78ec61d10293c6e02584f484a320ac1284a1f9442287c4194f198a4a1ea278bc6070096047408f80c308b60bd40e2822c9e2b19ac789c7bb10953c460e282f09e1f12843844f0983c6353a77cc18d0d813bc6025822a93530d3477c8bb110223c3c5d2834d1a423be45d88827176a3c2407288851de22ea45188671142226a42e5882d1dfd3c3e1a68ef9176238a45c8872f18fa2eba786c725175d3c2e44288169e13177c1a688149e0f2ebc782c72517553c0e07b8d209e031ccc5c84eff8b162e9a77ec8871df715ec3fd4ef9869a0c8410182051a422aa45748a6118221c9c3998bab172203bc0258ed30046024426484a10ae213ba77bcd410ff93bd626484a109e13bce25587089a831e7c6a04973943225ca778c883110a21b45d78ba9176a1ed46eb4eef85b20fbc1bf4eed986a2134775c3df169510860c2818918c5107e210808b083d3ba651189cb106a051c35e4ee787ee3b96342884e9dc72c7c5ec8bdf16da0acc1ef84369dc30e24415829f04a13b7e32b865500dd3b76328865300dd3b6e33786c10a6e171a76cc06b00da0f2a76bc18908453b562f08de69da7102407983229da320944168b789d9f2f4c766c82716d53b2e5b88393170d317662e8ec9806a1c32763c3331d8b0b641ec83149d8727fc40244db89b6136435c4ec183ae1c2a75fcd8b1d7b2e6439b8b209a33011468c4ebb857e1f443fd4eb9806200d42d84eb796ce2d945b68b6b1bd717b42c28dea9d6b0dac4084eb384e20f2a758c8690fbd3abe16982d116913ab62fd85ae917f286445f450f8902143a701c8051c06171a755c031006a16ca74fc4b71d3d3aa603e80eb118a27cc46f4ea785a60bc274fc0e50b993a5e20a83289cef171440f8e970c2a39dc5808e9f161a3a96434880e9d3f39dc58085c5127a3a5c31c8af51d3e16dc6e18ae5097e179c58480a30142027c04e86711d4a1fdc3d68dd714621c2450885ab1352173c07281189d4b1da43c78afd0f7624c46eb4e9f8b6e3a7c57c4ea38ed220c274fc7291d3d39de74b893d0b6e39dc750c72f1d3f370c5724e779cee3a5e34f80a3013e017403086631d2e186c36f4e97927a16dc051809d151a020c36988811602388c5728e2b09ea13cc25084d49d2718446434a2b8efa12544188d250b392676508899c93af28444eb493d95da28ac5828609127939463948af89c471cbc580493d9ca228ac5828df115da28ac5828e39161a))) (q (q (ReplayFast.packedGroup 6 0x246c4b489cd0b3e1b9c374862d0d7a02a40a0889502523e4e47581929f23338c1698585109e212c1f983f11f1e272c4e4899d1aca246c4b4859f0b8e1b9c374862d015215146164f8f8b0a1ae435e8d11117223c40c9813f028a18b42cf899d1371338e1ef8ce314311bde37b8f8d96261d045b74f8591ca30aa37bcf7b1f0a3e2c58f8b2916422c645878b1b163a0b4c2c58f8d0dee28c27c6ca4915a2212c3d68739164a3e344e586f7933a246c37b859c9f1b1ae435e855d031a1fcc23083c51a0d3e2e19e8f878e822cf27c2c80b141a282c50a8c951a1a25a468b8c8f139a213c42583f307e23e1c1698c8b1f0a2c8458c8acf151e2c6c58e858b0b8e18ac2e589870a8a16742cf846d014e3e263748c2c9f0f2cd459d8a9315a62ce459b85850b8e167c35e862d0a8a05140548c2b119e032a7c2c80b1416323c42783f107e6212c50a89cd1a2e28344b482d30e822adc57b8bd517762f242c585c7130e18ac2a286b908f61d6c2898c2b12fe14127c1c58b0b953dee7bd8f819f020cfc19d8b0e9f032c5419e8b309ef7202c5068a0b1a1a25a4647884f07be2df458a8b31170a2dfc5c0858305a6073c7bd4f7d9efa28c467d8f251eff3dfc19b833d16593dfe587833116213df6550884f169e2d445888b2d16ae2d4c2c1833d05a6073c4058a0d1a1a25a47bdc2f106e218b250cc38d14313dd67ba8f77178e3de633d8bb89eef19ac3388bb69eeb2f7c5e2866717a536266c48bda9ee70b6418a4f6f8b6211fc2ec4f678d461a9400d4f558a9e15542794f3d87b20e4c21b4f25901630043a08b1f0bd22c6a791c5670ac630fa775c0e1077e0c02764cb590ee62d5a761cb1f0be62c5a755cbe90e822caa624c29f0546070a566cb5d16ea2a845fd4ac980ce018c32f8eaa958b011c02185d89583155426a4aa995722aa255ec3df07de2d2a55cc84f15423baa55acbf10ee62fa2558caa116b6378c5ac4aad8f5e1d7a554cb631ade2d22540ca8117d61dcc5f14aa580663b22550c3ef109d2a7604586ae8d5700cc01883028d4f1aac04686a69533022404286ae952b061c07f4a918f5e2f5a546c73d0e8e2f92545c09d00712a063b6877d17c129a653e8b0500dd29162d8815b0b5928fe07d832294772cec59b85e9168528b61ab8b2c9443073c6354a1b86ae2d5a50cc2d30672073c1784a1187b20ccc21b4a0985b20f6419981f9062a24d421b4a078bc63122011ca79004528165328a06940729845024a0194b2280a4feca51140127ee54089fc93e729b44fd49e594fa27ca4f1ca8513c9273e53a89e2938729744e749bb949a270a4dbca71137526d652489b6936729544da49ad94d226ca048ca450121265e52289ac92b3290c4cb4041805e010201bca3d006d09ae0128958809b00cc1354039805e0132013c0950072009a048ca3f0121006e00d8090803300640484017802e0242011cac10045281e5568022940b2aa40114a039542008a500ca99004527f6564802293f72ad401149f3958a008a4f2cacd0045278e55e8022939f2a9401149c3952a008a4ddcab9004526de5488022936b2a7401149b39562008a4d6ca8d0045265e5458022810f021c0114085810a008a023c047004501160228022808301040114037806e008a4acca3b0045022604480228087010c011405b92b2016a007c959001d235e4ac88d680fb270c03e48f3938623ca470c9c311c123564e188d4917327cc45c489f93e6227a44ec9f3113926564f989e4932327cc4c8498393e6260a492c9f31249226e504889a931728244f14989941226ca480ca091201237650488dc91a3282446848b1941222c24bfca1b12fd244650d891091ff286c47f48cf9436233a171ca1905c5254e50c8952921f286448749059432241246cca1911b1246e508891a91eb284447a498794423b0a47bca2111ed11f6510847c918f28844634969944226da4a3ca21128d24665168918917b28b445e4965945a26d2134c96504d123164b288c4929b25944a640b9939e02e24b3c9cf137524a64e789ac8a9327ec2a4451f93f6147a465c9fb119506ee4fd81ba900b281c402491d940a201248dca01100924664fe880491f7280c4024595932a165247cc9970b2915264c585488a3f262428f48f7930e147a23ec96708f923d64b4847c85c724a41714293923a0a4a134c91b04d1232e48c8268837723e40dd48c791ee06ea462c8fb037522f647a81ba8173232c05c407d918e01f245cc8c500f9016e45e805a916f22dc02d489f9172016a007c89f001d227644e800e9137226c0074c5180763142617c03d185d224e01588929b2302846c84d018dd6340278fc36b1e4d3b4e1b58f1e9b370d3c7694d7990fe366a653c331194d131e2f48d7881db00ec07642b781320ada15ac0990569064e04b8192832b025c0ca40cd805203320e9c02b03a503ae01d80ea83ff00f40ff449b807e131a24cc02d093501260168498804f009c024456b813615aa065c029019509ae1358f229e2f0d746a74c7390f231ca71cc6091c71350e0238d429b2f00d46cb44d5808e1352269c04709a5134602384d0809b0104026457d814615f22c0c0a30b0115fe051857e81c700c407142cd81420b32165c0a105950826022820881ff010c07f44b1806a12c2167c0a1059d069e04f81a6841701141054207808a) (ReplayFast.packedGroup 6 0x160c7cd8b270dc6246448e89c7141624a44b386bd098e3c942e5862d0662354a7cdc7411f55267e58f8bdb16760cf47cd41bb99e606ea0fac2b3141106ee4cf8bab14de2c8455b8bd5167a2eec5e482d30b0606ec64a8969130e167c2ce862b08f6031c28a81f50b8e345c4e386b90a6a3f4a7eac499001e25c20fac59d0a2a167c063847b156e29bc29e8fd28377160c1698af7156e29bc4d389c90b8e172c35c86bd0a6e05947ea8919123a23ec4cc89670b3e167431580c708d6136428c849912d623641e788bf112a03ac28281f5038e08ec0dd4fd58d7214dc55b8a6f08ee3f444cc89650c5a18ac09585131fa71bbc3758fa49fa311dc2cf859d018e136428c8fc8933f0f5c4cf8b19174e2e9459a858b05a61b8c48c8987125624dc50c8b7d08162d3c1978c4a933f0f5c4cf8b1b176e2cdc2c282d31f473e8c49b8fd113321b8c48c4fd18b3a12545c9861d10260cac1ab8c4b16a1267e4cf8f7b90362f424cfc58307ae3adc7bd8b0f14962a4c371899f192a25a44c3859f0b3a18b416f82e10922049c7e7c8951f9b2334065499f95a62a4c5258583134e27242e385cb0d721af429b81651f9a26644cf8c9b12ca18b43158127025611cc289891d05be0dcc1bd8897113630ac4c088b70a0a0aac0e68fa69f9b167424a8fbb96663e2e30e880e9ef7160c40382d31f561b8c4c3891d1c0624dc4e48c9b0d7214dc5478a47159e160c2ce849509222c5c30e881306560d5c7418b109d6f206c5ee4eab9eea3adc7bd8eab109e28c45178cfb1f763f3c7c5858b1f993e2e5e08f8b16353f3e5f28f8b16413f3639586e3161e3f0e16989869f772c745e78f8b9f163c9275bcf7516da2d9c5bc8a5315362dbc5978b6b16d217844278eb70b0a28c464a89691aca3b546ef862d092203240638fc29ef73dd47dd8bb517562e9c5d28b35109e162c7bd4fb39f6628c27ddcf751f762eec5e28bb7166e213c2c28f7a9f77160c7dd8bd317922ce45e8884f05a628c448d86e51f9720745e54fbb8b063eec5378ab717aa2cf45f485e105a6213c5188a2f146a26746b2891b12d227342ce8ddf0b8e11dc31586b90a2a13640638fc89f773f2c2f08b1f1f762cea7e5cfcb0e562c3a7e5c8071f96213c5ef8fab16553f2e2c18f7b9f4628ba37bc6f7100e3dec40d8bb316ee2f445ee8b4517862ca45f386670bc23eaa7e3c96518ae25f43b04f7b9eea3dec5b68b6716f2294c54d8adb16de2cbc5b58b690b0a178475b8c9512d216746ef862d0c56124406480c71f8624a468b8a35138e213c42586bd02ce15041488f8502593f0e2e586e302d6261c09682d51136239a75bcb6716da17845b5858515b62a6c4d389c9145e171c2e586b90d7a213c425853702ca0a4445088b9132623a47e1862d1372267475b859d09ae125c3da856a9f870594057813f025917260938129134e272435c86bd031a144c29a81931aa623ac47685c908c211941e788bf113211cc1c582a90a0a08f47d3c77711953e861ab88109ef73dec587872b16793dee1698f751f422ed45d58b19174a338c5be8f7b0bbe3ee27bdcba70b163dec5d3858b134e28bc2e58aa101ca3ec45a74fa185a63dd47d08a6f156e2bdc5ea8be917762f242c585e11f4e32544b489870b3a377c316862b08e2031c09485151f8e3f0c7e4c49912d61bbc44a4fc79252345c51a89c7109e3f161f883df1f1d3f0e2e385cb0a7a136435c89c7191e213c5508fc187e23aa27dfc8dd1d013e9e517884f15420f7c5ab8d4b17093e861698f751f4216147d38b2b1ef62c7c58d85e10b0a269c7deca2f0b96213c55080e507be2c447d88b149f4f3dd47d385df1f762f146718fb916fd3eee2ef85e117be338c5c18fb986d2204a7dbcaa11f6b261c5174fa78b0a3dd44038fa71f562f7c6718b831f46269c51785cb154203945aa8fb186a20c8a7d5c58505a63eac4d389c90b961ae435e831102ca3ec419783391aa618b44dc8fb38dc6246a6a9c165024e04ac0c98d5301d53ec6371809b039e1614169891b100a26e4499862d0c56286475381270a260e547d7c1931f5b227c4784fab8b0a3e8a7d4c1930a0a260c4784fa78b0a2f145758aab1772338c7d189c9145e213c1f983f11f1d3e8e1698f7a9f433dd45e98bc7163a2edc6a68ce31702160c0e785e115de2abc5338f8d145e2a846a58b529f1b0b4c64a8d0d130e0bd475386e70dd203240638395112a22cc7c3c4970b391bde37b8b271efb1cac5f246f78dee2ffc7be8f8d1f0e2eac58c8ba7174a2cd47cfc33d0b163e6e1698fa09f0f3e6c7c38b0e9f370b4c7cd85851f3e3e8c58f8bd5067a3e827d1c58505a63e8c5378b21156e0cf44058a0d1416285464a8969130e345c4e686ef0dd61bb46ef859d0c5619e435c80c70a323e96282889b13013e8e3a08f949f43202c7bd8a0c9f3f2eec7cec74116353df637b8f911efa2db45b5866716d13df67be8f989f372f243a08b1c9f332cec7cbcb390cce2cda7bec2d31efa2834792833d1f2b206c5944f9197522e9c3338ba49efb3df42c289870dc62f543338bba9efb2f245db85831ef71b8c4c346f797fe3dd47558f911f1a3aac7ba8bff1ef63df41a786f69f131b9c7c44eab9d562fea37bcbff0dee3e465d88a7b17b62c9c5618b0317ca2f3c5ba8bc1168616141698ce31f2228c45178a35133a)) (q (ReplayFast.packedGroup 6 0x33ec4b489cd0b96202c31686bd066e0cfc6a950219eea136440e902105a6162c7f88b230e6a2fb2815c33d101524264848a0aa007273435c44d99eea13645ef8bc5176a2d1c2f0858305a620745f886eb1c06261c48c84b7097e27244cc8ba30d7216742ae84870c3a13aa46bc949137225f41be44d99eea13645d28bb7166e1614169881d1fe22ef226cc6f51eea20748018b3f166a2cec59c85830bc240a45188a2f146a26746b28969139a167c2ce85c70b9618ac31686b9014e11ac27e812709b2126406588d712e140a64278aa1203b0f7c5968d4b1661400e40e8f7505a6407481485830bc2400a814cba7175a409e2c58ff0a03b20747ba901d204140964278aa107be408e5aa8d4b170540861698ba71796407e2c18ff0a03b0b4c40e8f750b163fc480e8f8b173540762c582d3097e171c7018929146a1c4c425501b9cae241a80cd0191752178c5cb50198bc2179c5c850179906212a80ace7f172d260672f8980a0273f9c808d00d16bd403e4558a36a01b2a841f7832f03f2401a805ce1b1ee5402673f8ba0a00f38747b9500585b23fc27e9c1c51fa5400e7f88bd6a0030fbc6254fff85660ce421b4ffd85e60dfc21c813f0152058c7fdc12f019a23444734ff987de0c5a7fbc32d05e53fd640e8ff396463fc637587bb130e3fbe517884a9fdb1eb43f94fe1903a2faa7e9c79b0e1526060dd8f7513022f445ee8b4517f22f0c5948bfd0b160b4c19e85e9101628345058987191e3f824c0c981161e2d0c7e9874716813f4e3cd8709095a1d2c599498193022fec5e28fd317a53f5e2568ba29fa7162c1698b2b067a2f7c2f4880b141a261c3758fd2930326045e08f998e6a2c6a606c7bb177926067ba8fd7130220743758b2293033dd47eb8981146233ec7cc8bdb067a202c3a38c0d1a662f627ccca3119f63e6419e85e910153e6637581f093033e644b48d0d13023fb440e86eb17953fb619e8c8b109e0fc41f9884b0ffe3f845598af3103a2f5c37886f30eb61f043198e810256226a7f0c33d10961ffc2f4880b1416345c7ecc71d0b8d3f5e1698fd7163e2c9c58e85e90b16380c4c38a2f0e32212a7ebc2d31f32261c2c58bc7179e17a419e880b1416323c4258f9d903a1eec5e54f99945e1cd44c0cfd7109506ee7ba81bb17ce2cf45f48bbb17920b4c2c589811462246c40e8f258dd62f824c0c84b103a07be3dd8be083770db40dd8f7503de3e645e88bdd168a2fe45e18b2917fa162c2f48f2519c626027cccf991f3a2f027cccfd91eea1b8c7f08f989fd70fcc1f88c3e9fc30b4c2c5891914163f845fd8f2516553f867f08fe38e4e2c9a7f0c2d30b16261c517884b1232282c7928fd78f7607c2792c33d1e4932f665e8a0a930328345058a1512d2345c64789cd0b8e172c7eb884e83e320745f641ef8b2e3dd40f78bc517862c6c5318aab176e2cdc67181cf05a620745de86e51e2628c47b48e1b1236164c2c8898103e22d424c0cd4b16fd07be2cb81ef17a6299c5578b1d16722f4467181cf05a620745e586e51e2628c47b48e1b123616342c7898116a607c61f7832f062a3a9c17a81f1072e3e9e066889d11a526066a58b8083df33cc0f746f785b23ed20f7c58b0dee07bc1eb8981168a2ff41698fe093030f5c2c58feb168e2c3c5258a9315a6347c7f18a31145e28cc51a8d65123625a44e685c705be0b641708b2d0986226c4c0862b0d7218b429e8513024e3adc45b8505166207341c782af046e3e9a7f5c3d70b160b4c3718987145e213c7f4c72b16553f9e30a8357102507be2c581ef168e2d147f18fe71a3e28c46b2891b0b960b640728b2d145a0c8a7f3c3ef07be2cb45988351103a2cfc7898a311aca172c7f2c0e506453f8e3728fbd903a2cfa2e4c12b187507be2c582d303de2cac371891d130e24a47de41ef85a6162c2e481ef17fa3f867d98d1e83df0b4c2c588070dc6246448e89871236380c4e3892b1252259c49b8a2f129200fc62286b90d7a28642e5862d0c56213c29b8513031a05945c78311024e04ac2398fd312fa0df41c5839508c2118c459832b06a20aa445f889516c23d340f782929fbf225c46d80ea9fbb18547dc45c985a6162c40386e3123224744c388fb1c06271c495892912ce28bc01f8a190b960c447eb8b8f143231140e7858b0c5a18ac1b88ea706560cbc2e44fdb91a222da7ebc171188a00fc1f8884b0a8a22e4478862d0d7a049c0c94fd3903a2fc275bc3511d5718544094c458136025c36046f797be2f7458f8b3b19c60b4c5c1881d17ae1b944c38e03145e1bdc5508b548def0d444098611188906ee37b83d71d5606ec40d8b76933f0cac40941bb83763e447d18eb717fe267a7cccf9b1639267e7cc899f176e160c7eb499f8b0a267c3338bc11636298c5758aab1fa53e8e5ea8bbb0cce2f2275bcf9905a60f5c6798eb716362edc2c28fa29d6f3adc3338f7a9f371d045e74af195e2006c00b8019135906ee0dd8bff1f362eac5f28a6f16422adc5ea8b3d17763eae19e82d30b06202c5068a0b142a32544c38d171f3f27342e38fd10d713e6e5ff8f9b16322e9c5d28b351f3e2ec27cdcf9b17822c6c5318aeb15562edc59b833d039e16147d54f9b8b06267c7cd8fd9961e1d045a14f9b8b063e6c7ebca67155e2bbc58e8bcf1fa7073c19e8fab90163e345064f9b85a6) (ReplayFast.packedGroup 6 0x2d7c33a834f01ee42a419381ed117942fe40f81baa17b1cac5f450bb8f2a1c2a85cc583178942de5c783d916c142d647388e91136123c44f48b1964219943388b1b01ee175c303873f162d15962cb902117fd0ade2f7909e851f0b4c2f7880b141a343417a80c71f8a0e5c6448a15139a282c6478a13114e251c426884f0cee19d414790a9117e30ac45788eb123e22cc4728193025e1b0c1c285650ace06c401382b704310a3e142828b051e08641c2812f0e96239c4588026951b2a342b550b38f6a2fca854c5ef1016283464a90a8a15b17bc4058a0b191e213c33a8677109a28346868397128e32540e3802b05a6429c85685870b3a42c62388986a15b227444d88e91d0204bc85650af8e4e2c82856c28b070942ae2f7880b141a34341cb8a0b191e3254425884d0cee19d41f890a9917e3a04459848f1136429e2c480c71945123e2c3848f0b393efe18b8f4d1f7e03b2852ccf916b9428e3dd8242a1431674243870ea13f1af40c988eb117e427668886b8a13328c467d90991716426e2f7880aa13328c47b48a37115641161ef838d2089425e47388e91136245484ad08b0485424e56c8e399c722bb2848c7b5171131b60978c6d0485423e3728bbca11b41a453242af9ed20e5c1698c891c360f7c1c684371d4e0bcc1bf837d055a0abc10781c7018e04bc7b988e711d22454121908b11363e8454b508b8b0e4226378891a89ef0f7c27b884ea10f160c2e548f7871a063c21c477f96421c9459244f794623da41cb8a37115628bc4a382d307be0e347c2843706fe0df475382f300f602a40d6812f11ce23a4480889b124a227c0e98491056a13dc3bf856711ed42162c1891a872f0b4c1cb908381920bca7c2ca37115628bc4a38a311ed20b4c1ef838d06fe0df41798437015204bc13f8f849f4b06ec7d29081903e412a83dc17d08c541ae00d801700894106179814106fd404e472891104860e0c808c0a9025d3ff63cc870e9f7b1cd458c42ab85a60f7c1c682aa9f4b06ec40f8bb317fa3e943388ca917853e96594901317653df66a59010919728dc4558a2f128e28c47b482d307be0e347fe4781851633ba155c2f306fe10dc21c80a9027e0ab406688d11d0107360548ffa837706ec7be82ab168e2c3c5a2904116762ce433581cd0bbe267c3c041cd966a2cec59c85850cd6073459e88cb16762ce43358f131f79232e5188a35133a27342ce8487101e1c24302879b166638945a047818bbe204c516836905b22cc40fc8e20839b16143358ad31526292c7d282d9165a073442783df06ee2cc431683511372204c4ce86050b3a125459941cd85c20b7c2c28a31145e28cc51a899d12d227342ce862d0c561ae42488497092a0dec09383730a6a22544c688b30ad607343c082b111953e963358a9314963e944278aa107be2cb48358b309f4b16145188a2f146a267448d8969139a167437386e90dca18b431586b9092e04ac29a8fa485570aac83d904ca0ff1cd458f507d8f86213283dc7df03753fd63d88c349f1b253451b4acd8f6a2f62155c2d31efa06ec1558a8315962c2c5958bfd176a2f4c2c287df17f60cf42f7880b141a285464a8d0d12d2261c4e6859f0b3a41e406480c708e22b343368f8d17d2390c6dc881d17e21bcc44e889511e222cc0c985190d85390e2438e429f1b073c7c64acd88e218ac35c85150a6a22cc1e788950de61412155cf7d03763fd456682aaa0f30cf47e2c2d31f892b3639a8ff485570aac3ef8bf885570aac566866b0fbe2f3a83bc7b5186941d60e381cb1b9532ee65d8a18a0d70d448354acd909e0f7c1eb836d0fbe2b345c5907381ee0d3c191507196fa0e566a58b4e855728bc4b48a3105a61f7c5d88a7b15862c0c5e785850cd6246c316862b024e04ac09481f104d311ec5178969146e25f437984fd09fe1d5444b8895116630ac1ca81cb055609a2837c5870b122252836d00d169541ae30488129feb0b4c5948b19163a16143358ff4a0d318247dc4fe38b26226a7c7c20f1ee53df67c781bb1efa2c846548fe29efb3e3c0dd873519523df2833c741179141963a58b98a0c728441ab8b60a0c317f467c505f8e6a2f3a82ec6f120b716444c3505983261b0a82bc1f703e630b282acbfb20a71cd459550518bfa16b2827c1c51b71413658f903d8e6a2f6a7c7cf8f037640f4825cb2920931cd45fc5047961e410639a8b42a07b40f48208b26a08b10dc10a8ea6a0832c1453e904120871cdc5cf5041895a17e42d68edf0f4e1c2281fc7351d8540f639a872d0e662c946998b16a077159435c5039903a2e1a81bc1c50e1540d610a8436a0671c34384827703cd40c63cd87f2a05f367c2be502d856610da810c0f706453f161ca81cb05e13e3e65481ba9303164c2c88129185913665f58569173506ee7ba81bb0dea260426c8bb317a22f745a28ac7160e29fc5e18b2917fa17841698f9f109e2a841f983f107be2d7c5c68d4b17f20cf44058a15139a3e3a7cfc5e10b0628c451a899d1aca3e7c48d4fab9a962e3226cc6f51eea13645ff8fc517f62f7c5418acb16562f145da8fab168d3f1626c8bff1eea40845d28bc116362bac5558bb7166e2ee42c2833d101628345058a1512d2323c4e6862d109e04a47e2502189b22ffc7ba881d20422cd45878b3b16862ce459f85831e2628c45178a351aca)))) (q (q (q (ReplayFast.packedGroup 6 0xfc41f9848f07323da475381c705a60bcc7e288b91856234c80980cd015a4406375891aa1ff2a7c5538eb7152d43f65a790d3174943ee5118e62a1df43bc87cc735160543be1cc82d31cc6288c7b482f30186288451389cd143a323c4a28cfb07be0fbc877873521e943de2568710a1eb177c5d88b5d17162f942d884ad15162e7c2f3834f178243ce07b811ca1e322e461588d32026033405680a912361d741c150ef87320b4c17983ef10162d74877814521561af2877c80b17620e6475381c705a60bcc7e2862107de2d7456183f107e60b4c1cc848f1856404c78990ed8cca19c48308bc0a1d7226469e8c2aa1d312b42d650e7838e30ea872c58f015e172a86ec4a70b5941e64148bec8b2b0024006859491e7329483c42af8c420b4c0138399055e2f7c5418acb16162cac7318a23143a289c4ce8d65128a2734861832f067a0ce45fd8b8f20d22f142f085831daa377c811891b08e20324479837f06fa06e444d88e7025e19cc0b186bc91e7178447981751db7059c35e48f38bc2377c0648ed508e2408c2c182d311e60a241c1812f11ce238c46e889b11d603ac37481930b9a3f4436148f387fa255c479807d03263b6a861ce63144633ec7b4899d0732426c7538a2117f607145f487df178a24564538ed4855f009c1578915209a430c86e90e3a1b6213a86ec6850fbe2ee2861d0dd218543864148bd6a1bb1f1c86d884ca187413458f862115662bcc86e833917060cbc86150df85a6288c50e8f69123625141bf837d03721d741218055039604bc06382f6a1bb435c67890db945e43666678e62a1af0e6445c88e91cc643561698a23143a3da44a290d106fd245616983991cc628744a28c8f06fe0df4426884f051622c46798914a18b434c5bf50c18eba090a48ace63143a323c42786750cee21341cc82d3128a0df4145837f144e27345118f69133a333c3108d51204624545678a8f117230ac474812f01920bdc2cf81ad115d24564ce884f0cea19dc332884d0516347c7b482d3122a0cbc19c90c521822d2a866c0c905ed43168118621218a434c57588b9185623a486650d38c1233e2862ca9f20d22aaa48ac99d2046213c33b8665109a0a2c68f8f690c420b4c75383971f8a43440e388e711d2431448a860904860a3c2eb908b01ee2a5c44d48b18cea19dc3328e63144633ec7b4899d0c420b4c1cc90a5159e2a3c59388bf185617bc84d88fd11ca408c7bf812f1162015406486f505ee433e0d681d2a14b398c5118f690b2e18841cc90cf0bbe2ffc2f78ac3160630ac47290d1065e4292868c2d3072e0bcc063812ea19f398c5118f69133a0b4c1cc8d510aca0cf45618b031856239481190cd825e0324865c2f70b3e43260e388aea0471624063859e8acb398c511899d1aa2289c4e68a1d191e33ec7b482d30732426c75383971f8a0bcc5618b03038e031c80e42af804e0fbc1ef8565055e408a861cd4b16a9205e2ef881699cf1a0c67345458a8a171a6b4c6831ad234f2157c3df07e20fbc1f983991cc6288c50e8a27133a3da46b28c8f139a0abc8618cf3151e2b3c403848f218f22fc49f8342a1870f7c58a83ef151e291c56783f107e60b4c753839705e6031c6798c8f218607240e8901c855f0abc7d08abc855f33cc7318a23133a0e646a88a1d191e289c4e6848f144635947b4899d07de0b4c86181cf0e860bdc06390c70ce2160c2e58c4500760aba863d069101e18745c950c3a18619c42c185cb0d72171c48c803b1fa143165558aeb2039430e6a590c1a0d22d422b2c3df07e20fbc1f983d7105e0db42b28b1f159e2a3c5938b11162a17bc7318a23143a289c67d8c8f139a202c195853b217f19943388b1b01ee175c30390ad8e662c5a2b2d03d07be0fc41f783f307ae20bc1b68e63143a289c64789cd21520cac19e8ac316062e2c5ae8565215614ee35e884b0d72063429d846108ca22fc13888eb07a604f40c950ab8cca19c45e080f70bae181c82150a99cc6289c4e68a1d191e288c67d8f69133a0f7c1f883ef07e60f5c16983991d4e0e5c7e28c8905e6071c063909b15862c0c5ae901d213b2e2c1a78564a03b06ec247c675213906ee45f848f1855009e0dd8027103e2d12803c6e5167d3f063da8b409f570fbc80e448f9166123c44b4fa58ce2421a013c1bb004e207c5ee4f7d8f762f5a65bc13f117e23ac0ca402783763e9485f802717f922be2c38589112d229e243870c856f1ed40fc900710990abe1f98fc0804f2ca4013833d17f20cbc5af83391f55009e5948621004e2fe415b8b8d07be1f7c5e18d1f146228bc51b8947115623dc157436f925634346478d1f109e2f0c33286090bae0a3c07b8b5e856f1884594802717f241a45e186711ef90a3e49b8a2f062e213c0728cb6804f2c1c56385ef101628346868027171a0f7c8568db8804f17bc4058a0d1a1a29fc5838ac7085242ac7538a7f160e17bc4058a0d1a1a3f142148ac721560a3c1f883f31416323c50a89cd072e0adc33a88bf116622bc85483ef16be0d3c1eb8a13114e3254169838b06de261c22f81b5055208642ce8493004d42ae2f7880b141a34347e28397142a27345058c8f038e42b485583f307e2212415b436f8b062f0c3ff84290bde202c5068d0d1f8a0e5c50a89cd1416323c53f8b07158e0b4c14783d707e60fbc1f8836f056e) (ReplayFast.packedGroup 6 0xfbc1f883df143a289c5888b1512ca323c4e68eab163214ec7f38b268a772c5458f8b1d0cd62a3c567832b220a14ea755c66b10960cac2c2862b0a7615042f790c6950f0e541578027067a2a1c755913517b53aae8389135179d2a1e1ca833d055e009c5438bdb2266398c50e8c8f20492a1e1ca832b10220e541958339065e0cf401382af150e3aac1f883f307ae0b4c5e78a7b15862c0c5ae8e63144628744b28c8f109640845e0858b123618ac316854108f604ac6158cc58dde225a543c3f107e60f5c1b6882f0a26398c5118a1d144e259464789cd198a19ac425903d15ce2a9c5438b7ca07b19ac4ce83f305a6161448d862b0c5a15043ad847b024e205c7d4c59d0d7a1ae428c8fa8998b2abc5778b8122662a1e679853a8a270fc41f982d317622f3c5618b030b0a19ac7318a23143a289c48d8965191e2734315862d109615043ad847b024e228445c898511e214140c985130d7d0e5615782d3004e0e645438b1f159e291c5478b1d0cd641c473183d707e60fbc1f883df144628745888f6912ca323c75382f31096331459383951fce2c621cac585018e246c31581af072933168848b1e950f0abc0138a87198a40f489ace63143a323c42791338fbe3dd2543c2af004e2a1c8388735179e41c47318a1d191e347c3ef8bb6950f2a1c87fc9331452398a543ca8722660f7c1f883ef07e60b4c1cc82f3226a19ac7318a27139a2874647859721fe33cc7c9cc45091e1af445f81451f2544d61f78fe716a544ce1ef83f107de0fcc1eb8a8705a60e64417836d20be398c5118a1d144e3da464789cd05e62884061873517ca2e2c5ae8b03158619ac1a7853b220f177c2d785b10a5a12b432f8a8b21af055c0904a8785a60e645439071155e2bbc5d38e63143a2514647837d109a213c678828b0cee435a838c66b21c53f5e454884e8c93398c5118a1d19f6323c84d8649109d2a1e1f783df0aca41c41ef83f107de0fcc16983991cc6288c50e8a27133a3da44b28c8f139a322475383971f8a0bcc0e380c71fae19ac2c2884b0c56246c2a0875b08f6441c007c505130a016c543800ea20f014c28985150d721afc76a85ed032623ac45f8a9715562a8c80ec3571c513f5e0638e63144e273450e8c8f144626741f883f3155e2bbc679901c8acb441c1f883f305a60e642b28e630bde288c50e8bcf14f62b0c5818f6912ca323c33585851d4e0bcc425862b1236071c06383958a8211ec61642af855e0e545958bb51fae44c6197833d16c23f9c5fd512f82d602bc0974fd7855e0e545ef8fd7004d371e0728dc69faf2cac6778bfb1cbe2ed275bc737174533be5da82d307321d045f48e6314463da467d82f31016030c2ef85f31fae16c21cac2af0c42009c1ca8b1f17523314677832f067a0ce45aa8bdb1d6e2e0a677caf315660b4c1cc8e63144628747b48945191e0bcc1bf884d109e33c40a080a90f8e05bc677512591ca04ba88dcf69129133161ef8b8307de2d5439a8d4b17b50e561578621004e0e5488d8b19224a3314871512d803226d2662c32b0ce22c6c8958cc5164d44ae8898f7ea24b438c8208a8f159e0b4c1cc86770cea398c5118a1d1ed2251464782f306fe0df442680a90f01446e88d912506560cbc19e8eab21c544a605480cca24f00644f24eab9d5643b68768b5ca24b41047fd5123a0c22baa820c2d307324102653cca7149d3fee31082d30732398c5118a1d1ed2251464782f306fe213c05486771ff5448646880cca237441c88d832f067241c288dd11b223e2d3a820cf4f144628747b489452081447e87182d30ce2398c5d28ccf223b1824147511ba236436c68f511b8612188487e8ba50cca41a442788cb16f9441e39a8bb0872b0abc01383ef07be0e545888b15220e352c5935119944e273435e510787de2c441eb91110656441458c83ef1622444c1ef8b15151e2b3c1f883f307ae20bc1b69106a22f20a459151158b9e171c05980eaa22719943389061163544461f78b1107be0f5c884cb15069e43d4882c5e921f7408458d50f590162a3686c8a0c872b0abc01390fb151a0e541958eaa984f309c419458f814e163c2e550eb9132123c615439587be2df41f78394951b009c15790fb067a0cac1ef83f107de0fcc1eb82d307322ec453e8b0515862c0c5ae90ed2212398c5118a1d144e3da44a28c8f139a212c88786410c8a18d4875806f1782015c2f38b9f1a7a22844c98ffd0dea073c17b8145151a1afa7fecbb117ca43d425680c305ee07147fe910aa1d70cf41f78b5d17620fc41f9910521d5443e2ef8b5d20422f042f38b9f21d22f940e782f7221b030c2d750eba1da2c0c5618b0514fa29ec320864500de0954875510580b20cf45d883ef16ba43b44258f6907be2c0c56183f107e618841698d3d21e20bdc0e79104a1e322e487888d300120332882c33d220a43d231ac63520c1442e3dd8beca213009c1b682af21f60cf45d883ef16ba43b41ef8b8b16062b0c19583f107e60f5c41791079cc628745138c8f139a14ea882c0c32207085c17b50fba1de33cc1ef83ef21f62b7c6a58ad6a1f7440c87d44fb87e20fcc16983990cea21247408c2b1136226480984fb0ef21bc43af51039ed20e6416982f307be0fbc3108e63144e273487f9103028a1af433286711cbe43f2881ce63144e273450e8c8f128a)) (q (ReplayFast.packedGroup 6 0x28dc7b488ab1e463fec7ffc3df1ffb0e347ff4ffb90f22e04335875b20d93c8e4a382d3179a2afc53b8b8907be0e3419c8439086e0bcc753837f06fa3f140c882ad0152071c761c0cd119a243c44a905d04853536013851310ea21e41698a691a9a0f7c1c683390566213c21b86650cd63dd44af8c631c364184072831716a53536013851310f221d45348565170129a65e68ddb171128861ef884e924f1d245bd46498a9a16022b2c66b1c590aae2898597004e18842b2881f0556453432442ab960e2b1c2cb82d3109e347c67886650cee2f0c2fd8c6301ca41845af832f062e0a3c1b78c37128e256c1558649971a220c1b489268c6b199433886348acb009c28983df07de19245c688830aca249e5fa874919da2e82324c3df10f221d43248b888eb7185445246498c861d2439e8b7b170a18448744635a1a62f0a2b2c35110f22d7a289c027124e20bc44684291d862c9c5ed8565065e2d7431a8bb10c922f3c28990708c932f6c7318a27139a2874647894514463da44ce839905a61924427884d06fe0df467886650cee0a2c852464996062b0c53d8bdb05a60f5c1f983f121563c8c7c9848f05ee167c86490c28c6b3b0c5938927004e20bc4468565065e2d741958b03158629ec5ed842911120e6416990ed0c6a2f3c8388e6307ae0fcc1f88a23143a289c8108f69128a259464789cd1782212c324858b0bce24643158d4d173e1d6c5f28bed095a22c63c787088c6b249c86d86211d862c9c4938027105e22342b2832f17b643b42cb8b5d06562c0c56188890fb610a41cc82d3109e212c1eb83f307e2398c5118a1d144e3da44a289cd0c92443c32086450c6a29a45e082550bce2e7c7fe81cf05ee34f445f90f1131a015c0a2856b0d7d192642783f107e6212c5818ac305a63e4c24786bd05ee430c45f81c7039624444758193027e428c1c1456597b62c9c1cc82d3144215945d886491cc628744a28c8f06fe0df442688b1109d28865618bdb164e10a41cc882f05a63fec5e7866b20e2398c1f983ef07e2288c50e8a2716ba3da464789cd05e628840618be51f260d3c883500b912e430a761d04d004e249c41788890fb62234214839905a63b0c19e8acf151e411458c85ef1cc6288c50e8a271ed2251464789cd201619ac58e90bf109a0dfc1be88b1851622c2822cec3004e249c4178889111a10a486d833d22562a3c5678f7f06561f6c1cc884f07ae398c5118a1d144e3da44a289cd220a402e42783f107e60b4c24786b90d7a3e4c86188bf05ee23fc475898d0326015402b813f0ad60e0c39f90ce9d87249c1cc9029201628c45178f6919f6333c635880b1066071437f87690e6a2c6476190f71641402e49387352222347c426884f16361994546880b0bbe33e47318b1114461c6c8055029951a426a2b2c565215243ba7fdc59721de41042cb90ef1ff5249e8269059004e249c8148b2717f2426419c9045171542660139059124e40a45fc8b2717624264822c87d229540f62b386b8a05328c467d902916522ecc2f7902aa05328c467d8735163217bc40590c71f01249e82c8027124e2c9c5fc9029067240f2814cbf9146e22ac5188f69205221f48228b8aa1032fb43728be49f5b1af435c81650326159c7d64927a28e41648408597004e1cd458e872d124d453e2aa86ac924f28dc4558a2f128e28c47b482d3164a21f458a8f8107be0e346dc837f06fa10dc179825f024e04ac13f82b5019a2354493514d8672232a8a5cbf3228b1cc45935059a0b2413284ec1270c5941660139145109e212c1ef9059228e4514425884f07be009c39a909ca293064c45c88f0a26f44dc4055145a28a2fe4335881f179d45168a291478e6a2ca28a2c66b0e6a450e40f8b1ca2831c6c18a513f96fe418455e513d87de442289dcb4b20c22dfa3c0c2d305e60dfc1be80c702de1e0289cce2d175d44de50a89cd188944d63da8abea17f0fbc85f8b10a267207c5d951319222090a884c1f91ee5431e43e90b38e5a2c9284ecb1510fa1ed4592505997f22e2c43e90b2a07b2e2c43e90298e622fca812c81f17f13c8e2f7909c98a70cf44058c53072d23ce19e88f2872b3c8c82c42af87ae4082013c2af004e2d1c1ca8b35204a40a481e8a2ea1870fcc1f88c2aa07b333c4868fdd166140a61578027168e0e5459a9025167640a43388ca9166d3fe616c8ff8a04b0abc8234fab909e0fc41f9883510621ae4247839b0a3630fa7d4c37d07020b840974f898c2643a2755c733166535365118a1d12ca18b4315812b06ee15047c4891a872b397c5a18d4d0729397e39a8b0e99e714842be439596762c3c39a8b431f560e5450e8ccf191e347c4278b370cca33be8698609165a0b64147439596762c3c39a83951685205e56a8017003600644dd453b90522cfa1cac90d16620da440b8835073a0e6c48688311f562b4c5258395166e19c42c18d1f146228d44ce8d65139a3b542e586bd0a3a227c478816503250e56486906916610abe01382af072a2cac29d8bb522622cac29d8bb517be33bc72f8bfa950f17a45e2453b9cc6289c4e68a1d12ca288c4ce8bd315962a0c5ef82d32186161419e833912362fec899862b0c5a049c095812919e611ec35e86b9032614d44758fa90de622521cac2af06da009c4178395150e2c7c5678a8f163a41c473183d707e6) (ReplayFast.packedGroup 6 0x8d45ee826911062e0c19c83df0732398c5118a291ed222ac81a8c6a8c6b0f7c87142698372009c289823517ba2f6413484fba1b63a421cacf6905e509a60138513037208d44478bd907de2d541a881b90a262c7c78e8749172d08d658f8af315660b4c1b6887910ea2e0c5ec83df071a0ce4771895f12ba256c7b48947191e3f14753837f06fa213c0e6ccf1109a071c0b7828b18561ec489841b98a260b4c0138269073206e45678a8f039a2c647318a23143a3da44a28c8f046a41c41bf837d109e347c678884d02de0a2c3328b1b1856239486887b5164a220c58a832d21a62c4211ac3ef07be2c4458a8883164a38b4332867121a62c6a0e6c1b904d2144c013823520e207345928883162a0e544278d1f0cca2c6c63180e5222639d4588439591062c542cb88cb06560dba0e6d071039a3a42158cccf126d073658e8399039908d60dc8513004e0f7c58a888307de2c441a88269046a19c46638b1a846b2c947178e62839b28bc66788330eda445a0dcc2690a26009c0e681b920e20e6416990e30cca19dc33a86710562398c5118a1d199e386c647884d09f60e5457582350c120cbc14744fb807600f4555831d21a62a5a1cac2d3143a25141be828b06fe288c7b48e6b00fa22e4615891711d2437c2c488af025e071c86642b1a1c619c433290fd065e447a0dcc39905a60fcc1f883df03722df455e8a5715be2a7c7318a23143a289c4ce8f69191e2734456848f2186432c7c986650ce243120dcc3ef110618d4332867121fa08d40dc8a9721a62aaa11acad721a62baa0dcc3ef0cca19ac338904105a60e647318a231ed239ac50e8945144a27b44fc899d109219d41f883f321863a04472901d2206031c064812f070606e43c282b1046a1f94457889b0d6a246c238859c83730b4c7318a1d128a0e641f980c90cea430c472866b018e04bc1c183f1117223c45118f691cd6289c4e68a2513da0f7c27d83950372166448d504196b6434c5df501d85a60e64735866b18d60bcc7e28397038e031c27d4ce39a520bca31ac3690c6a398c50e8c8f109644d47318a27139a338c50e8c8f05a60e645118f69227240740649102a03b0f7c1f883f31a72427a31ace63144e273450e8c8f1096288c89a839905a63da417983df07e20fcc40a85df1f25073613483990a260b4c2cb8635203a199433586770ce241b484b90411cc6288c50e8f69128a0bcc0e6837ea12f0ce4197913aa0db0f7c89f501da03a438a826c32b102940763ad8abca02712b42d84ffb8b1a171a7c2c36910293b0e667828e9cd700a401582f69a9b35942e84ce38136025c35f4c6d9cc638f435c46358a2611de1b4836f8c2a2052155c72b17c509a628982d3004e09a45948acf151e21e458a83df071a0aac58c836f0cca19ac33a86711636182486985d716220394196828f062e34344a38e99072e1e0451b884c86df21e458a838d07be2a3c5238acf05a6213c517894712d20df41b78b1d0b0a25f440e8b2286df2c541ef884f05a60e34517894706fa0dfc5188a8f148e2b3c310836f163611dc304832b065a2c4486980f7203a1a8454584f7823a047c0a981a688ef0b4c1c683df109e28bc4a3837d146e22ac5188f691d4e23dc12c84f688431c94590436f9aca3da41c682d30bc2160c2e390e5210e246c23b816b0372225c44d88db11ce03ac19690d0855709a459482ab0cd6450a155c59704d2009c2898b2910f22c541ef8875164a2a3c523884f146228bc51a8f691aca273430a881f163a0aac58883571cd62a2c58b8569209a2c6c830902101ee1764210914e85570b4c1c683df128e0dfc095812706fa0cb47108ea705e60a1c0d882591d8509a628982d3004e0aac1348ac7160e2ecc7fd8b8d07be0e3419c8c6d0cd619dc33a867117860dbc31a8609072e2d7c7c28c35051e251c3c04c6d86720f7c1c68a7f158e0b4c671884f146228dc7b48e1b11563a9c21b820f1ee63e7c5af8bc314d30d5c6af492781ca421a2b2c5830b8d09a6169887910ea249c534826907be0e3419c82b3086e257c4ae895b1ed2251c64782f31d4e3f141bf884f109a33c40a081c702de19ac3dc87b1155e2bbc8098c2a84d30b4c5be8b8114ae2b7c54f866b0b0a15945188a2f123625a484e862b0c5a04ac0948269207129a61698baf179a2afc53b8aff171229a4335858507be0e34517894712d20df44be8fe0924f18846368a31145e28dc4a388ab1a9a3ffc5188e1b05a6249c332867116fe434c30485d7157a2d2c072832f062d416607b8609023d249e493904520d937d607b86091be941161ab8f1c9a9b3da41698baf157e29dc5c483df071a0ce447b843705e63a9c1bf837d1f8a0ab405481c7212e4342636c62105a6353471686650cee19c482283df071a0ce4159884d086e1ee43d8895f12ba3da44a38fc505e63a9c1bf837d015205040e38c6ca08b2dfc86987b51dd9353631082d3175e2afc57f8b8907be0e3419c884f1a3e21346788665177e434c3048b5b051e34344a383970f010aae1698597055635345638a7f17a219ac8228b8d07be0e3419c884f146228bc51b8f69128e22ac75382f31f8a0df41bf8437038e049c09582ad1d8541362c585e70b961b040728d5ca08b144c1558d4d004e3fee441873117e93c8e3a48ba09a9b165c289802710f221d46a68a31145e))) (q (q (ReplayFast.packedGroup 6 0x398c5118a1d1ed225146478c6b05e63f141be837f109a33c40e380c3015205bc1458e8100fa226c8558917179a090c3129088a233186c88c511f8c36447a898c7491721447e398911ea2571bb448d511fa232438a88bc339065e445a88cc3ef07be445e5ad8b891e170d447855113943a2594315500d929a28a24cfc12b024e03320e6c02721e20734594900d133d42a62d08c9b99362472806c877103e2c7433d900ca04f1b9448d4f23834a1b6a4cfc61b10ee267c791900d8fbe2c6a791cf23162a0e341ef82d3109e28bc4a3837f06fa28c47b48a8f05e63a9c06180a904b2433c58c85831126246a791c2d3204e332c58d42b78b062c620e6d0f105a6009c80682b722222b1c5838bf5171a0f7c1c6833903990ade44290a917ea3c8c15b50ab8c7216ba791c6171e450ade6a48b5f07de0cbc15b50a9a152186c85548c991921a1a855c885133e42ac5188e1b227a440c4428d49220942ae40e9103110a352485587b1186a4412855d07716b142a66648601177e19ec855500da1e2009c806911117ea42a45c651118c36441a887c6db0dc2153c2bf50a9867242a2883c877101d403687880270e624032882c7491699440e44290b58c2e203a806c88517ea42d45df860110260d448068b5aa16b20745f582d3216a3fc287ec60d102543c682090ef964a1cb4593502d8d2e1a4c8355027903e207458e9027164507360e6902ca1bf0fc43dc884c99ab1e9466a50d5834a43261a784608d3f1a7c86450d1806200d4530864d0b691a7e04f80a30d3e1b82867c64d0b5d43360d286031c29432e2c282d3018e04ac05c50c9813e028c36f50c7807e00ec2e650c580b6264a85fc55d0dc142f61c58460a16b162c855c81f179942a61ef902d2147403c4275075867a0ce45c550418e6233ba0e6c95f12ba256c7b48947191e3f14753837f039a0df2816c38d205933be39a8bf28d6b182c31c90e8804f009c1568b47161e2cec82086b520ea220c59883df214619943388b37121a333c8698cef06662cb2851c88316620f7c851884ea14b1cdc59950a391062cc4517909f999e243284cc7831061425e1ce8834a0eb0ab480e506d93963ba481d88b2a0c70e6c82cc7851065411e1328832a0830ab40138b450d6a21d480ecee316813e3e170837e9dc71cc458748418bde0b6418b8fbf0b12029c651473d8c0e33e235ad047055b009c11a86b516561cd45fd82ad06722e3c4418bf706562102218ce3d0d7d0ab659590bd21fe0ab21edc1db0e150ab6595873517f60e645ef82d318d60bcc061873d176a398c5118a291c3622ac15685df0bc217b45e28ba31c520da41ab8ee3171d0ab67318a27139a288c70d82d316560e5c63581c516162b2c54182ad0cca0f6c84b8b8f2082220c5fb43db933a229a156ca83165631ac0e38e63144626741cb8b0b1f8a2b2c1cc82d305e6031c85a8a291156289c4e68d651c36030c63689d11f1e063c156843721520f6c30e81bb0ac22e8a156ca1d12ca288c4ce82ad086206ec86a85350b0a18aa7c7cb0b15062e3c4418bf7203a3eb48438bc48e7b2cac39a8bfb0e7a2e3c30a8c6b07320b4c17980c31656398c51488ab042a42a2771cb6121520f647c749d1a232398a39ec73517f6220c5fb8c6b038a340c83646b5846a2cac0138bfd1dc621d45fb873d165621e45c7887517ee0acc1c686b51a1a257483188419e3a41b235acbdf165621e45c7887517ee0acc19c838d05a60bcc06186b50bbe21044e88bb49083210459546b5965621e45c78339071a0b4c17980c317be1ad4332887517ee41645da907512be386c84b899d1d4e0714453c8a70b39425e2c18bc50c12434c2eb8b6101ca373283acb2b056642a430e906ca0b32cac84c86431eea17ec420d0970b611ad6595887517ee1ad439ec73d17d11ad65958879171e21d45fb82b306720e344208bb50d6a24ac6868d1712ba284421f906316c2063478e8a8b174617b482c8bc51413160c6d246b590822ed45958879171e21d45fb82b3071a1ad44e8c5e10bda2f145d18e2906ae28245b046b5965621e45c78339071a3a9c0e28841176a21d45fb86b521762fc235acb2b06720e5c1c682d305e63a9c4e880c305661ad44e3895b1c4a42a430e8ba293a3030c59582b306720e345858acb1506160c83a8bc50ace182435c89d1215121065958879171e21d45fb82b306720e3484f85df108234344ae8a11087e418c5b0818d1e3a2a2c5d1811f0bce03dc5e24841a13e2cac43c8b8f06720e3416982f30186429442090a2a1532cac586843f20c606340908f1d007142962ef8ead0b6a2f1425685e71745427e5958879171e21d45fb82b306720e3484f892b1a1a345c4ae8a11087e418c5b0818d0c2a3c745458ba3023e039407b8bc5097e173a84fcb2b10f22e3c84f90a293a322ac4e850a386720e3481b8ea6a13f21e45c7838d05a62cac19c82f3018621d45fb8841213316cc84bc4ad20db1d245d1505585a61ad2820c1c720ea41bc2b388eb0d8605a40c950358b0a167280ec42916162b2c5418e251f5a1af435c8ba3031a159c303889f11e2064c0b3831716c20d3c07b811b01860bd483a859e9dc708d482a4e6b89763fea717c1910d7927e646c889509764452465c4ad115b17e42d646b58dd62462289c0a701d909a62fe85ae846b009c28981b9163e) (ReplayFast.packedGroup 6 0x5422089bb05a23bdc53e8823104a29d44d68ac914c2235c846c5e12119235e2c28399148628f4012908d06d2199c40988d70c3a35946d28a5c9def00540098011239e398c5018a231dee3ae276dc013002200544368871129f04ec4f248558ce63b6a220c03100660c0c18288550882218a42ec89f129e0eb242ac03100660c0c22883048fdb21c409dc72d0045042e8de9181081e294403180150026004440d882710aa209442e89fb14aa04ec4d687ed14da2b24530810b0b6e473c8468a7ca38300c401991c0a39f00c401991c3213640a45068a4d199e37cc182410b8022004c00a8a6114da00c40178a650bc2199c0858199031603942e5812112520cac1b48a15239b426c4f2410b83320194031818b02161aac1e984608fdb20940318011104e04ec42e885510364604207808d00ce06740c587ed239719848e4c60f1d711fb636e86db0c32042c2bf87ed08c946f600a80130022206c41289ad0b1616148de8a04a30346043e8829b054600540088013004600bc01982270e6226d28e3c919141546f650191bd1d71460604887cf0aae154400a80130022008c01a802f002a004c008872f23014716018803307820c128e1c32b06621aac52651c186ba0c0a8dfc72514e146f62fb8ac891ef0f7447b51bb87e63d228dcc031005e069430c8118a36f17946ef51b5887a051c21b51b38a32379a8d8d1af087205146ef51af8292377a8d6c6070bad46ae3338906a3530e6450f51a7840a101c19351a587ea3d3442651a3831a0394018802f0bbe04628d0c3e50629467e3938a708df7333c4188c95130e1bec2ce5197805e00cc8cb519d8af613d28cdd0f314094666072818d022d465e164822ca32b1804687c8851a1d1ba60318031005e048408e80f5034d1b9e37386e91129464e1b58812a1e700c401790f2a3231cac5384a11856628428c7c72f0045463630d8814a3171cac4da51898c36203a8c3c121023a05e40d351858b06369472b8e24a30700d401780670c9313c432484f4a30313bc4e1517f8e5229c28bec9c922f7333c41851798e4a008a64bcc970b3945de24b8491187545d615989b4a2e7246450e4fb38ce2160c51e80251aea3ecc7cf51719b1e26d28b7c17d034d45b61e3884504ee0bfa8b5c789074a20e28b4c5f70b5d459e3cc879700dd459606f8300a2c7130c2628c2ca2c30f1c1e4806ea2bf0c5c8aece991009456e3988b2aa2b3246c8abca23106545562bd84f2a2a711fc26a51518b16246a8a7c7ad0fe945361c981f483630a1c0d882409d3b0f941688e9d1865452e40082f080931454024514795ea006400b89f2a2871ba416a891a9873072461c513f87521e24419511f8dd20b544c3511986960c8273ec03f113239f286ac2f3192e167a6a7c35b1a9d402e43690689cfb150c0ba8c2a99b70c5c14683189913220c6a54c658b5e16c40ae8cda951b3bac63248ad809613c20f8c4a9115900e60f881cd004e322401c85df06da20bc1e6888707de0f5c5468b5d0c32180c30781a5069e2a2c232827107a6056408b80e51cfa28747314fed8032006c0214e7d97622f042c18b9f1a2e39f2546c5df151a40aa01cc1cd004e0db40f8882f19120f3444383ef07ae1a7c01c8741201500e67f681cd004e0db40f8882f19120f34443869f07de0f5c01c8b569fdb0734013836d03e220bc64483cd110e1a7c1f783d71fda402e01c8b5c9fdb0734013836d03e220bc64483cd110e0fbc1eb8fed15161d2c8058b4c9fdb0734013836d105e0f34443857b1cc6287464781a50dc21b7c0ae866507a6212c3cf8feca0930694090500b869e0694232812104e205641e94fd38cfe34f26bec6931a8532261ef83ef07ae073401387351716221c86a8b5c98a715cc6be49f98bb215546a141f1839a009c0f888f38c3631ba0f8c3df07de07341698027223e177c824838b03e22b1c5838a7f16be2e345fc833d205628345058d0d1a2e0bc417981c7018644645d980c70c32180c0d2834f15162e845e181170b06039484385cd0d0612ec80541f185a623cc0f88bb1103e20745e78bed0b0a180c4fc8bc083e30b4c2fb81f1103e2f045e7858b13f319ec7f848f390f60e2c2ef83df07de0fcc169833d205623cc3a08a0d1416343468b8c8905e20bcc0e3913f18a6031c7e98b85156e29c457b8af90786328430c8603034a3b74288857917322eec36e88b30cca27e289fc7411fa6183c5d54fd387160cf416985df205628346868fd305e144ee33f884aa09344ec82451198c16446289dc3df07de0f5c39a913b171544f633d8bbaa23f0f7c1f783d7039a009c39a8a7d160a2fe45c5887b22763284328911ea2772d7443d90d4807306941a7846504e20f4c0ae81590dc204842bd8038a27315e437051358b0a18b288fc57913fd44663a58ba0a1df0b1c3fc44fb8c9a18e45e841cd804e07347e28b2521de13ea88bc5e5210d090e0d68259048543be1f783df16222c54877861b1e1542562f285830b9637b44055041a06e0bc27e2c1cd004e3f148205089838a39a27e2c7311f893f9e4428fdc9f8b447c88c861b15fe29dc55f8fe7222e0e641698e63144628747b48945191e31ac1798fc506fa0dfc4268cf1038e031c0b7828b1d0201f444d891721293f9e5d7908906720cbc5c48b5b110a3f9a844cbaf15fe29dc55f839905a6)) (q (ReplayFast.packedGroup 6 0x177c30489e51016285c4558ef6a2eb29b452c80150026004470d8e9912be285c21b917513ca202c2ef85ef062545d652c8015002600443048eb10dd2008c1b591749def019452c8a51065a10e421b82d1006200bc00a8013002203948d181190c1227944058a0b186e460c18a43139d72280a107c0650122018c0d38a6d14a20b4452c832d006200bc00a80130022206c41389fb14aa0e8c8eb8ef71ae229f45118a290c123da470d88ab0dd20464178843706d603944da820f062502468e88a850122475e0328a5914a20054009801107b2217e41389b2812329440328a59065a00440098015012227ec42f8a0523ae039473a51d78746180c018802f0232063421c91d59c9625728e8c06514b200440098015012227ec1d1885f140a180c52882d1065a290c51e8031005e0f94634831701ca04640c6843912be256c7b48c8f05e621346789059014e3efa634ce4b126d024640d8a8500220054009885f140a0244332806514b229441f2860305a20cb4018802f1ade28c451b8e1b11560c5c18a80e5023206348c1843c8123004400a8013012221dc43d894e8123019452c8a5110362a141f28c6900220054009885f140a180c168832d23a2039418b8e99142e203c4f291d30e5a02444e151d38be2202a8e8c011002a004c42f8a05197b180c2eb485f997a186c42f91cb1509473e30d91cb90d6203a8e4c3a30066257c4ae8f69199e0bc461981cf0ed21c2c53851c587460f94168832d146228dc8e1cf691c3622ac1788315041e465a7ebc67b1fae35c242fccbd00ca296452883e5002a004c00885b70c3605e41b589b505a20cb4625885f126e343417881cf154a29c28cbc3a3086d32f600a80130022279465e8619232d47061f081fd06294676168832d07c603a418b50e78396439a841c3a12105465e3998a5ca3070aa40f6802f006608441138a4899eb202c67a8438a2e31a0c25e85c69f27063408c4cbd802a004c00889e5239229842f28a5100ca29641968031005e202c5058a17186e22ac65e8f931b1f363c08c4f9380ca29645288015002600440c682ad1b770cb41ec8dba9f0b1ec44264cbd80ca2964528832d239229842f2880b142e22ac5058c37006200bc00a8013002227ec1d18d8f0232063465e84389b1f2944168806514b20cb400a80130022039418b8cbd87b20f944d98827150900d601a802f233905e6018802f00220474090817901fd29e64278cf11191217e00a801300220e8c1c689fb055b20844d940919b1e29e2032c0130022005465e8a7d00ca280c033c6151d71019665e8a7d00ca177c0338a650bc20242033c0150022004c15689c30bbe019c8de8a7080cf00d401780330e22332c03342ad8bbe17b4048c09114d9019e27a880f0fde460a032d1710026004400a803300ce32f453e8f17137601945428a5105a210a451e8025055a29b47c2861d0c12297453285830ce23e7c7a58d1f07ea217c4cc89c71f26167a7c2ccbd1f0a29f28bcd19722f146f61b480150026004430e91792373220c40c5171997a45c453e518199c620ca8b8c72514f21cac5248367232d43c63a089b4997b00540098011197a1cd44da50d18f8222fa82cc3f7062e05cc4275049815204b276dc3a920b137b64058ded0b99363e01a802f0af617fc27a4d7b8546082a65ed049002a004c008813a959321f46bd406794a2019452a806715922a1400a8013002227944fd91c513760cc465e884114da0694018802f1db63a6450b908d140a180c0908365136a43c401a802f233a363a846c5e5101541261b291969db706940098011002a47144dd833107de0b64018802f062e039408b91b906ca45c2420c3ef148628f42f7880b1416323c61b8d1f237621346788840997b004c0088015238a26ec1988a8507de0b64018802f140631a453681b906ca3b6c18b80e5023a177c2fe880b197a299276dce99142e202c664c5df1d7131a600880150026280c30790d095930044009801500ce27ec43c8a9586d2204253ac6e31c05217e68b8da4855b186c048c36910bd019e52a809114a20194156806714990ab654282d9002a004c0088399055a235c4f290f514ea43fc1794a7587320fbc16c8a43147a398c6d08a23143a386c6478945062e2a84678837f014e05ac2de8fbe91af186c664485f806200bc82442ad806200bc195833114fa186c824409180ca2a1452a8a5107de0054009801114da019c4dd82ad1cc628746478d1f140a024453e87ed86ce357a048d1c31ded019e018803301210196033885f00c9140e1989028821711b428140658022004c00a881b00ce042c4f287ed006200cc0328a4d01230d6c1814065904e2954528801500260044033881b021627948e189fb00ca3bdc5364065904e0194031881b05ca0f4c0088013002a019c08589e50d321a5434d8091152a06948dc846314ba0b0453a410b8cca0194031886d2382209c52a83d3104a235c0088015002647044dd89fb14da2b24530908d06d211840c689d080cf042c5288015002600440338441903627ea033c44114da20bc76d8863081a103c0488013002200540318067104a235c4f281a52396005400980110db61b7430c857314ba29d63a2802291af0da463444419db6004c0088015088226ec46b832b0662204453e48d78d6620bc76d8863080a29541eb80130022) (ReplayFast.packedGroup 6 0x3fb600891609dbf00448164edd80223fb266ac01119a93ae6008916698cb00446324e27802241aa043c011010d2a660088a98810b004404240438022010a044c011011101160088044958b004456240478022011a6a0c0111dbd341e0088d4099eb004476e47ab80221eaa664c0111a0d32860088ca08c8f00443234c5f8022317a037c01100dd30e633d884a954b12a453ec6130b5929c6309811894c3179c6d249f384e20b3a4a7c9f314c221e44a74a6193e6008c53e8a7113e60f0453080110046011c0438041132e0bfc180826f02b60b3476f806f03c6365c29484ef1022270c3a289e494c3004453889f30782021c8b682cd05fe334c0f18a6113c929c6008804500862a941928011187202140438a70954b27cc53e802288930f042248aa4987327cc01183c108be29f61ae835914fa2792538c81b1042109a4f9c35b0022265c40f89ad10fa0f0404280450086021c61c82c9058e332440d88451042278c76e8edf103a26cc53889f314060ca44e7866b0b0a40144fe4cc98f3607a417f4c3990fa0f044108a7108bd2a960a9830094e3206c192842694db0d647134a6180461ce44db4a498ce21ae201ac497092230e2017c011008a010c16882d313fa3a5c4d94025869a0c9a00aca4d0645004e30b91b880232a9453880150026004401a89e5005e332401285df0bca2814879835321e100d6664802f0bbe009400a801300223ae45368a6114920d5487f89c3006a33d275cc025002a004c00885e1140a0d5c75c50ff8bbe009400a80130022178c8cd4cc98022004c00a802f1992280a7c9d0ff18d539ee33d8de2950b1fa436e439f873e074417c4a5d897e217e2c586670b8d00be5528a71002a004c0088025005e29741aa885e94bb2a945388015002600448c541b98d0634f2017c02f150a00540098011136a2a945388a5d005e00540098011237a06e2542caa514e20054009801122f11aae2c586aa94bb2974552917e94cb1eec4264a61954a464252cc2a90fed26ee154843690bf1c9c4f246ab8cf6172a017c011002600540178e7a80cf081c1904031831a3c82017c02f14da004c00880150062220467a40638c2e2062018c02f18ce29b2017c0130022005435589bb154a29c40338a610d6600c45428eb9005e18745328a5d092a381c4fd8ed5133a288c731885e80632964408402f80c600c4017918694b30044009801514b227ec43a80150022004c67a4a598026004400a86ab1376019c5308a591ae2288c5138d65139a3e4c75c8a049f2700c401786711f4a466435e406780ce3e4a8cfc0e507ae0c8a8c1c3e9187d3ece33d884e9f27005400880131cf53bde2c586670b9539ee73d89e49d73009430490f299eb33d40114e7b954a467a6c7c5830b9933d655291be82d3059c0b4884e94fb1d1c4da4a55869e3c0a528c0f70c063422526c2a1040d290e21b8a3d90662106667895c8a7339ec2e64441868e0c0a140c28d05010c4e0d981ab05e10a06140843683731cd44f2409185ba16244c340338d8614e42b54025804a29340188033012229f41b18302812300c40198025149a0c0c39a835f149101962c2859e804b019452c8a51006200bc00a801300220cb416881b914ca009454283e50882024418b80e5023206344208a37115636ec18989b2812306e4532809114da0094542806514b2294470d8a311ae9110652882d1037229940488a6d00ca296422084c714fa185453080251f662a12420c065012229440dc8a6514b200945428d7514d911060328a5914a20094542809114da06e45328a0b191e35d2189c01500260044410882d13f63f5c4d6402580220054009802510bd083e1cf82f1036b097c21b4179819a0bca012ca5100ca29641968015002600441ec838d004a280c0bc85df0c2a27944058a0b142e30dc4558f73230610da0bcc011002a004c189802594a2019452c83d9037229940488a6d05a20cb4018802f002a004c00885e1004a05e40da8a7d06d626d410789fb1cea47240728f931b75083e0dc8025012229b453285e1036a37c453e41b580ca29641c68a5107b20cb4018802f101633d4505818d186e363a012c01500260044012820f126d00960dc8a6500ca29640488a6d1082131c53e861d14ba29441ec82d1065a005400980111ee60c5c07384410bc2160c1c68a43147a00947318a23143a28a44ce8f691236251445591b11bce3a9c0da837d0926122c12c8c3a908300540098011141a083e667881b1cc627ea0dcc09114da019452c8a51065a005400980111d7229840dc85df0c1227944058a171156083c52a83d9071a21046dd8a85031a3bda107c1b91d722984413820f150906e60328091037203d40318031005e45be08c916f0bad1ba62fe85b083730054009801103723ae4501420f80ca296452883e5012229b419691a28373019452c8a51041e2a141f2809114da0cb48d18011002600540328a5914a2083c54283e5012229b403181a705a20cb4018802f0232039418b8e1b1d3228c450b884d239a019404886e914da2a141728015002600441b581b913661eec41589cea34716dc1688a43147a005400980110bbe18244f2880b214e282c6478c371e9621346788fbea2bf0f648af4eb98bfa3ae28bac90103a53bde0488a5105a2019452c832d006200bc00a8013002245d418b80e50232))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c2443c869f102137e66fc85c515c21c9458088831c561a7e1b3869e9c57028404f846508ce0f5c1c58e139c9a21326fcc5c515c2028c05087ad0f6a2c0444187fa9bef19c42c185c71ba33ce44184afd8a361b0a2e2cdb70b8a1bd402f872b0e522b4457283551ba22bf40f5861d192536a62f08fa483d306f40f447dd9462359484345c58b8a1a7e3958ad08b8b2b6405180a1013a02043928b010fba1eb43938b050ff61fdc43a876916121a7c1f285c5144630ca57ec0a1013a08b40de822a934b08b411581bd03d5215e3358d6e8fbb36dc56c83e5109a2b641f280a1013a020451885c50d3f2b541b0822d0456075410545c59c36028404e910903da0dac115425184a22ba490785c515ca37e458288811d2638aa2e2c9a5160a094457485c510ae2bb22e2c25115d21a7c56e87dd05a62b542e280df22d11f764d28b050fba1a7c56e920f0b8a094457480a3013e183c36c866515fa28c45108b0d10de39ba57ec25115d2183c6d48ad90fba26945828afd1bee2c2434f8add0726027c04e8f691c2604843a5835315a136a634f8add0fba26945828afd1bee2c246d48aed0bd6202c71cd09f1419384e06182f301be2b526d4c69f15ba0b643ee83d9134a2c1457e8df71612094457485b70bee4844586909f051d26966fb8b090fba1a7c56e8393241e17141288ae90146027c306886b0db22c3433289a515da3ab47098ad9154228c47b48da915b2020403f808301be0cb440b4e139c72269634f8add0fba483c4358b0d07be027c2e280a304a22ba430686d90cca2204580884f146e22ac7098e4515a23ff44d28ad49c8b0944574860d1a75384e34f8add0fba483c4358b0d07be027c2e280a304a22ba430686d90cca37dc584884f14623da4041807f0b6e1ac485580c30726020456c82d9134a3fdc40b4df984a22ba46fc8e5915d937e61288ae910af183c8f5469fa41e215c586886f10d61a7a57ec25115d2027c04e832b06762b543078e4e90af09445748733160a1834826825115d21ccc582860d241e22045808ea1013e1714051825115d21ccc582860d0db219946fb8b0910ae1f74040807f01063ab4061884b146228bc7b48ccf15fa2b646fc8d3f102d37e62e2825115d2037c7564afd84a22ba49078881160218346fb8b0910562bf43b68c331ce536a6041808100fe094457489a5102e171457690931d5a0b447954d3f8746320616882f290af215c57e920f19022c3443787af1601320664088578f5a215c9078881160a028c050873f1a7d228e2c5867b1b49215e9078b011c262c344358e8e8fbb483c5708885110e1a7e7378b048b8b094457486390b89094612880a3013e020403f80830b061614576893d15e2180c34586d889db213c0b885ca84a336a4276825115c2228c5868df71612028c04f809d0d3e22144438b05160247ac49e86d90cca1f742cf80c302420d9472247dd933226746478a2310961f7441844ed84a22b842ef869f110a221c42b4493874e20d2128c2510c322b9473b8dac87ab124c2ce425191462c3473b8b051bee10a42cb80a3013e0274040807f00be017404191eb15da24f473286d915e219942c284ed1bf235bc4278ad907ae0f7c07b834915ba04641ea8ed101c60e2400e82509bf337dc58488a3161a39dc582809f014647ac49e86d900fe02040418e6515e216142768a2f199e35c439a8e8689db19948f58aed1bf2028c04f809d0242047c06180f70ba6328c56c85f11ade2b9451884ed133a121c2d14e77813e186c6fb8b090b2e228c5868e7701461b643328d67010201fc041881724260d5c1b58ad915a247146b75213813e027402e8121023e02ec07148a39146483a908c0a3013e2bb449e86950db1483e34f8da98c3636a458246fb8df61262906c7b924170fd442645458a8e1512673cd17191e339a904c1dd0609481e3e3884ca40b28c44255203946228bc4ce8ccf240316748ffc831090e310a8f4cd2500c930a6614880a9ca30e4c4194df79bee21dc8f48b049bef39446fb8b049ca31a7c30b8ae51ca22b946ec8e22a3d321ec4304e658146027c36c868b23d137e619a8e651bf147f607b8116a3f7034408b51f984c210da71dc5c5127a17a42f28e3aa3ef38d456850c5a18a15aa8fac98f0ad547ce42084389c5738ac5804e019bb2380457c51f188ca10141e951ef8b163ed47d951ed8242047c05d80fea3d716dc8f4c0a3013a020c39991e315c9479e0b88e80a3cb037c2d751e389e6454c27a51e1868a0c028efc2c90fe947761aa8810802b005419251d986060bfc0ac91d887730bfc1dbc3b7077201ba8edc30305fe1c2c38681590a5e476613c806ea3af20c441a8783073a22ca8e8c96714694736298815d00dd3f8e2c88fe2a393052c09c51bf8c6e20b40bb814b026d46f642291b18b661c1c18251a3847a1d928cdc57b0c161b5a81dc39907520fe44a988b28ac340ec35c86bd0ac2051c61f519995b2006400b801b13f9464643e918b85921ff28bfc835144628a467d88ab10161adc21c5179909a33c40b48285185545b62bd88870dc1459e04882db1135458602d89f10f15260e282898311d129d61688a74a2130b441968314a1ff159c52450f396661cbc5a050f18f5e2cfa835cb0f165a2d0459881f5165d40b68848b689ff711ac7fd4a8d871610fa008c0111519) (ReplayFast.packedGroup 6 0x2b5457285c515f2265c25085c515f201843844093a1262c146398dbd15a20cdc56c832b013e027407791fa80c3017c8498b050b8a395457c405f98e60cac2e28af900be018417f870b07820e1c04987a89b7b31cc19585c515f2028404e8e3498e7171457c8ad515ca38646de8ae106ba38a46398b0900ba1da438480a3013a020c8a9861d09e53a1e1a2840b0641386658285c515f23a1c66e8e189d0f0e1c430493d8b6e24f456a8ae50b8a232c57c4e5b85b213a271dc3ef1ee538de07d80149b7b38ec7438a3119f6396c71d8e3715b236f45688e871462386c4ce85c515f21cc47708b01090e0e1c3844ee18b8a2be456a8ae51d262ba439881f916020e1c7708869161a167440191a09d0f3a1c5848ddd84a22bd440d8ddd16193a1e8498b051c76171457c8ad515ca01744058769141a1c2424384ad1d0e2ba2849cad515ca3ff61b18f1c9c772b5457285c515f2094457a8e3b160a3a4c57485e115da0d8c7144e87810201fc0418c95199e167448685851d0d39560f1838715a21d1e3a38b009c6f2b545728e2386963c72702c3a31b5b0cb471b4ad59b5a2b545174dad8e662c1471183871dc221a458680a101461fdc3d6825115ea3814570808100fe020c742884b15ba19ac73b4ad58e662c147028ae11b5a2c246678d7115aa36f472a4dad8b8a2be47118dd91b5938167028dad0146028471188830ff93dde68d8a489dc3028c05087fc9d3f19ac35c4e8f90fa1ff2733c2f105f20b5c0664e05870e388a049c5c515f21da43ca80929c03105419048a79906347a41cc0f706920c921c3c5c515f21da43cd809380ba2c22033c5ef1dc101761c38aed00ba2c141288af51d1e2ba42f085830146027c04e8831144626746b28cfb1daa167c0338733090e030c19588a715c9017602e8093107231fc5804dc7a406375a41cc0931b7a2b4441c874915c920e602e809306ba3c721c3c05d01260e1c5828dbd06ba2b447148ae518fe38121c3c0931d1e2ba41288af5014602742f788311446267467d8067070e030c2d284870e662b9429cc60709e90e1e19585c515f2027c04e830303c62b4419b91fd15b1019e128909b15e901767478ae904a22bd40338831144633ec02e909b160901764188a231aca26741288af501263a3c574882f00be017429c8ad9069620e457685830bc2167c061830107a2094457a8387104e335c7338b0c907316dc84945398126094457a8ae100ce20c450e8c8f145222ac6de8ad1199e020403f80830a722bb441c8b0d10ae0f94578882d15ba0b6488e4839904e2b747fe8eb1160114e6049882f1d1e094457a8ae915c220c4511899d143a323c2c185e10b3e030c6ba8b0d0a720d8c180453980be017441383d080cf024c7478ae9105e20c41958ae10b8a2be4050809d00ce2c1419f91f680cf288c6b2899d06562b842e28af904a22bd404f809d0102017c02e8dbd15a20ccc8498ad90bc2377c061811706060c0407281dd07a236a4586841500cd024e7478ae904a22bd404f809d010201fc041881701260cac41c8dc715c20cb46198a23212626746b292130c3a160c2f08ddf15ca030c25f85389b8f20c451389cd1446267441c832b0106020403f88171d1e2ba41288af5105e371c56c832f15a2484c30e86091c02177c5728aed161a3b5433884db1bed399e0728da89b8f399c5868c8916020c2450e8c8f04a22bd43da8dd7212520e61958083010201fc40b8e8f15d2094457a80a3013e027458285ef242620e4511899d1aca1ccc572860715da160c6ef8ed50186121c453c1171d3e13ba41cc33b15c2398c41c8add071636d2049d0ab160a371c041808100fe205c7478ae904a22bd404985df0bc22bb490988a706d2288c6198ae09b8f26743eb409381261f5e511883081271f5c56e8083010201fc40b8d65114e3a3c574825115ea2bb476a85830b8a2a245208827105a2c347bb88311bee3fec50e8a27012624644e68fd11491229e2db8e1b1ed242ac5828083010201fc40b8e8f013e0274849860905a2484c1b5836915a22b841d182f30186371c08c47d7a1562c14041808100fe205c7478ae904a2027c04e839905a620dc511899d1ed2386c17980c30fae229c2c1858515da2bc43048121104a0dac11a8b0c8faf094457a809f013a177c2f081190242424c072836b0fae0c62453cc6b038a17144538af8a1573a3c574825115ea427e2f78c289ffb0e4c5084e019b7a21b41b38e009d1f3a3c61e8f2b160936f62e28af9014202746de4ff78cea34f272cc0df1b870d7c1814c3d9cb230f43098dc29ca70e8c7294dbd83c636f27dcc39910653e960f1835905fd3cae30a8e649d1f3a3c5684ea187ca4422747c5c515f21cd439b8b051d262b92743cadd1cef20b45784e7391063ee2737c86d1fb939961b588149c9f03dc6954e3b84a22bd42ef85ef1c7647945744e4581be0c12700c0a1013e017c02e91f108cd375610183209b6f00740714d9187b237523e4c35f0c26037c4d44283887210fc14182b48b8b1c9458087c91b6e17147008b0c8f931c9458085c5161a36dc43485c5161a1bd405180a10ff61f246c84e2b85a20c626fcc40b1b3917162e28db68d3f028404f834d07fe1172049c25115ea19c468b8c8f1512024c520880305ae0b5468f884b19ce172c44d829123cd17162e28ae11bf2)) (q (ReplayFast.packedGroup 6 0x347c21786bc877b0efc1de806ea4c30374037471f87ca1c7c9305269944635c2933ce1b12361bb474152658bf61752931c6111d4949864268e4b145d497e0cd841b01e6062a92ec1d505fd40b65a8902d1635496e0ee870a8493092400c5259831a1f2292bc72d177d0ec61d983b100dd495627e8c3ea4a71cfc5c952518dca37243b98c58a49f2c6c19f8b7ea3f3099c8fc41b584c606d2926cc911d09473639387351641017602e91cca3b301748ec43b980ba0ee28edc05d23b53fb602e8fec9dbf017476f4cd580ba335275cc05d1d71319602e8c648033017400c401780ba005a00dc05d00353d9e02e8f669a8301746a04d0780ba341a67ac05d19e91eae02e87aa999301746644ca180ba3282323c05d0c8d317e02e8c5e80df0174037485d84ce2172925c583238e4232924c5870b1230ba705c3531c15491e02e86450c8201ba922c15522c9490e02e861906be1f2406f85b103420c0c2d7852d03be01ba008c34901be0042920c27503d548fe1a99020a24f017400d912693cb01744f286a50d46005a4f2c05d0d4a1a8c00c8f6713c948f602e8d410f5148ee02e81e319ba1c3429791d8a4732fdc1f28b88a46f07e45aa5235910232fa1dbc05d076d004602e916506060044919c27502ba0f42420c8411ca148c635c8e2f21892a1630385d48fcf1f9c542512d80ba006c896522f80ba3fb43cd8ef2a45b0174325864f00dd48ae1f28850a4531cd4589522780ba006400b801b1365489646788daa447017425690e90e121c34522853104ee01ba910c6711cfd46e61b391b89893075c62447ef8db61fbc36c521f8e7e2cca90ec76d167d486e26685d4a433012c8f652179602047a77ec2c91df9485644391dea4271c9c59e5211834a1b7a907c6310c5605bc82451fd85761fe28fdc40f081a205a8fbc2c708cd47c60c486dca3d701743fa87f3058e15e467a8ca11089479e0cd86dea34f19c450385e10b0628c45178a35133a359466789cd1bce377c2e38831106a292424b8149098a1e24862517d8ff61fd42ae876922fa1ae28b3c2570569458e1b589a8a2a70b644c3828e99e7152c679514987de0b6418e511d804e2cba878c831115235ba855c2a50641424e1028d9ca0d702d409650579d0a22a4728503b87de3f464c38fc5945e214a7d6ce471b453cce2aa807e9dc33a4c5a34edd8196168a74ec685109e05c42e84e938f762cfa747ce511cef22a45104daf9b5e2cf272acb2f05b22cb26f2c5e11bc938d63928b3c9b9b0cb46e64e338b06389e8b988309c332dcc3928b6e9bbb2dbc0e78b129bb30cb419c8b109b7b2cc4597839320d536d65b9877d16dd36be3928b409a6b017400b8edc9a3343c45a04c8781e2038c0904c73961a2f8c61ec72f17312c3639287291739198e2948662961303d42eb4b05831a3b4a580c1a702a6012c08e4af98b0617847018805098a130c74c8e8295eb2b945f34aed8c2e13aa574c72917412b963928bf495c3017400c801b002e27ea56ec72b16512b6626a8ad589e213cc29384b495a30a641154a89890e13c2520c04b0459265e15180608fab03f42eb406180ba01823e9c7ff1fa11d1e1d1874680730b9401c469f841a1a7a0e6c847039908d617282348cbb1f4c04787d48cb31964035865c927b31147d648619002459a3a3c3ab207500e610680388d3f211c7e24035805600d22e2c03f22c5073617281cc846b211c11a4387807a415a128c32d1d39028e04b914881430d348d3409f8bee433a024c46d0091024e24384ea810713c42a684f48103017400c80170036280203fc05d1a31018600c8e2680bf2ecc5fe8da9178501760308083010201fc02f8817013e017419d809280bb027c049805d16120184041808100fe017c40b825115ea028c574893d15da0284263409381262c12051c25115ea018402e83871611027e02e8b0900c2020c040807f00be205c56c832d013e2c142e285df0145171604f85c515f22b545728c8715b2018402e8b090106020403f805f102e0cb4582825115ea2ba41c3c5ef0147202c050ca0b191e377204fc05d1612017c56a8ae50b8a2be47498dd916021874909836b1c6501760308083010201fc02f88170b8a2be402e83a30ed21c2c0e2809f15b234d46d6409f80ba1da41c38ae904a22bd4041808100fe017c40b806101262c1404ec33b0bde36bc6b8409395aa4114572406180c22c14570836900c22c1456a8f1d15c901860308c3d15d10186570809315a20274584806110c1027656a8ae50106020403f805f102e028404f809d014628345058ccf1a1a30dc3a3869f15b20b441b2822d045607140f682f501863ccc790469f8106020403f805f102e398c56e8df30d3d1d1e041808100fe017c40b80a3141a333c7318add1be636d2051c05d0ed2094457a85ef0b2e171456a8ae50106020403f805f102e2a2405180a11482202c19592130c0e1cb45768b010b061ff43fb88710f5a2c346eb867114623e7c4ce82eb0b3d024e0498b0904a22bd402e8769070e2ba42f78083010201fc02f8817067a171457c870b0e1207142438f9315ba1d1c5068c950b3a161473b47478106020403f805f2056205a1c3cad515ca17146988af881272b843a38061814602841c38e8e80bf31cc8498b051b7a2b4402f833f15c1017e2e28af900c2077402f40618126) (ReplayFast.packedGroup 6 0x2de45fb8b2b171e45345b042b1856224329f4cb21170a45345ab50198e5e2e5a60bd0191726305c5d253e7992a379a73bce77121916fe2c185bf0b394f9648688a91d094f8e3da8e849d8f07e476353e1906a4d3c5978d7116c53d7e9a78f5f165d3b2e41a88311d961db49efcb73121a2e229eed00f1d094f6e510909110954f665b6937d1705040e190810306514f5e5b283df16f54f5630791e4a7a7213c3dd937aa7a3018469a8326a79f175c9c5c55509a12ac6558938b16e14f365b981cd16814f2e5b881cd167d02fe05f8042a43b48745a050b7a16e2de29e4c3e516c54ade95b8bfaa78f2de45fe8b8f2656394285cd0b917694e2e6f18b72a6cf4e2c742936716d94f161f2917ea78703742d753c181ba49d2012c043008a00929dfcb6d0ce22da29decb4706762e3a9ddc081244e28844f153b9868e0bfa9dbcf8d18694ed638e884aa7672df46f38b7ea763398c5b44f5f87462d8a0a7c14f1ebd4ebe5b48b5116fe40b61ec902ca75b12fc37593ab85b2380a9d4cba5175229845c853a3a7462d3a9d3c2d916b94e9607385c4817702ec02153a387b22df29d0c7b516b62a845b9539f8402070a9cecb57167a0cc4179539b96e6398c5a053998e4e2f9a9cbc1df05fd4e565ab872516b54e4e3928b8883b307640e1826d06094e465b183e516914e3e2ec80bb15894e360778042a7172e3c5bf8dd717054e265e18da5174139567578e54a70f2ef45eb937b1a3d4e165b285f316d94e0e5bb83ef16bd4e065b783df17094dfe5bb83df17194df63dd8e84a6f72dc41ef8b86a6f30b043fc53778c72365a9bac3d917094dce9a688351b463b2a9b8c7b50f762faa9b7c35d06014db65ab83311679423e8478bbaa6d7061469a536996b21db45ad53679bae2da26decdbd16894d965ba8e6316854d8e31f806ea6c32e4c3978bbea6bf2ecc2c18bc2a6bb2eb45328bb4a6b7398c5a08e61167d4d661a482fea6af2cb47498c34a6ab056c0ae8304a69702349a5535396ce2ed40e68b34a6a30d24181534f87320e4c598534d96de24345c25281854a4a029a5c08f084d4d265bb8b5f171a2fd40fa8b28a68f2f742f48bc2a68b0b1c981534385b2492a9a0c3b706094b169628bf6a5e72dd45f68bf917e64bcc5a1533f8e662e8a996d2db0b064cb28add15b17ed4cf680e81cd26772c4c997c73116e54a3e169928ea5d32dd45fd92e9164d148e2f585e5172112c69978bb48903148c24084b0a6732fe43968bf4a66f2dd45f68bf316860b4c3b6928ea66b1ed45b9533396ee2ff40e68b44a6632da40e68b36a57f2efc95f85d0a65f2e8c2f18bc4a65b1db45de532b97e21db45fb532996ca4c9e39b8b12a64b2e443978baea6472dec3978b88a6430b4c1c6837ea63f1bac7da8a64a63b1bac925531b96ca1cbc5b95319804e2de2645cc8b14a54c5e5328b86a62b023c20e53138f76214a287c50f09020222986c5f726194c3e9878636a6232d841988b46a61f04dc2d7530d8bae175469a80fb099e011a985c7bb17dd4c261af8300a60f005c0114c178bda2ee2604cc0916ba0cb45c54c099812305a982c4bf24d94c0e43e87f8826f02f409b5301950220ca97fcbe925fb1ca45d152fb973617c45d652f9970a0e8c59e4fe99fd22fa297bcbf325eb1cbc5cf52f38eda3ee2978ca8117ce2fbc3b58bf4a5df2eac976c72b16314bae427884d0f6a4b0a974c69f16854b9e44387f8a5cb106c20c8018a5c71c945b94137829a04da970c02716ed4b7e6078b9f1782179c5ed52dd823a047c0a980e28a07160c5dc8bc116a2140c59b52db975e160c5df52d98dd62eb291bd237163d4b069608bc4a5af0ef496ac34505fd4b4e5b4858316cd4b461ad9164a4bb0d8492e52cf97424b363978bf4a5970d8417f52c995ba2f9a963cbfd178619c45ee52b5a56a2eea962c72517d14b0e5fb8bbf0ce22f62960cbdf174646145da52bf897e2e7295ecba30e5e2fda792c6e31e494aee5ef8bb50bc22f1295ccbc517be3b545da52b7978219c45ed4c0198022f92543cbdf150e2fea95ac67117a94ace1af82fea5632d343978b5aa55f139c29384b0a55b30bc18a521180d601b41e943ed910e48421f5c3eb07da30aa955c1e306b20c1a4f1c01913c544e64439138a553149c29686e0a54f0af4952c40708c932962d985ad0186177c65282f2a547379c2ce8585176d148624e84ef0a421212950c06f077a37ea94fc52d0779360e2bd8d82a53b162c33385e90b8d4a6e1708918a533075c62e52978bfa479294ac5fd2522037c2d7852d1a823fb4949c1df060d0ff603e895707f94a4606f86e88b93049c2e4528f87323ee4946d00d06fd32f607b8cbca51722cc944c8e30259486e2fc921aa50f081419452858832106c00d4223857a088a7b3c01b099e3d9a941c0f3064d4a0614c87f893c7005c00d89e2a4ff102403f8345080e34d4192527d9a0e1fda502c01b002e0064502527b845608a413782cea4f301bc25785aca4ef01ac0a9857f0db10b3613782cca4eb183c91685aea4e72a2c08f4f679ece1772938c7cd057e1fda937c365034a046a68ecd1d0d7d49b62c18e02a1a31f0c868526b869e34826fdc0db060110ae2f4867124d620d4215908d1416285464789cd1bf6347a215c671085610cc7368d1ea4d719c45118a1d144e33ec64789cd211a))) (q (q (ReplayFast.packedGroup 6 0x357c1184c7195d22f9a118d5370c424bfc5bb8a7f158e2c1c5d98be717fa2f0c9638b8d26fe1b8c2f08583144228c45178a35133a359448d8947139a3e1c02f85c705b20b7c1708e2f01ca130c2628b5f19ae31c444e889b054223a445b8423225e0e3c0b0838104623a0297fd537102a187497f950529f954de1b48c7caa6b1824732514396563fe45884c4f9006313c18045c5aa66294c56d8b6916f22ddc9698b6f16c6178433891a727c2212c68f8a230f8e0fa44ce8d652286408c2e285c6aa632cdc5a2953116613776195953516ee2d8c9f083a314463da4869836b1caa3774178553586d6009aa99d53316cd541ea908b6eaa0b54143949506aa672ecc5da8ba516fa54c63388e76a9fb53f45b7552f8a6214a43fe552d9032187475f552b97461d0c59554af96ca2e4ca4894ae9937326c2ce552990f21382710c3331c41549e69a801725b954963389420aa47170c93355218e522d92a8fca1d106d4fbea8e8e1927de3fa2a8ed3cd17ed4fbe39293eeaa370a84105551997ea1ed45fe551797c61ed45f45515964a1cdc5ce53e9a7d22dbaa89d3710f5e2fc2a88d50d16cd4c1e00c9306aa1f1cbc5d154d38e4a534aa63c017298d534e5928b5b29a62e2449b8ec6aa1b2ebc58c8b4f229a2df2786cc171e1a2e645f18bab17aa4ad48c28bba9e1b211ca528f0d0e4a2e749618a06aa07211ca528f0d0e4a29dc57f8bd92586540c5ad550b8e862c6aa84c9291239541e5c292b51ced54165bd94911ced35b625f8d6ca9fb2da45b38b6529fa2db2a81d1a71541540639b8b1e856f0adc58d54ffa70e1eec9b354fd8ce2281aa7dc737164530366068bc4a9f32e6c3dd8ba2a9ef07bc5f454f5975a1eec5da54f3974253c639b8b28a9df2e4439b8b18a9db09bc13a8462a9d717945d7432f865e2d0a01ac0c9006953a6206840f224d4a3616c83931ca20f649465085a10a2f02a73cb8916b63b1c59254e5970e2d647638b228883078c22054e3970e0cd45ac5315811a4c52a70c817010236e491354df81020f648cc54dd83be4ee2a6dc73316c953660d086d8a9af4ec459b4aad8dd62ab2a6ac17b030a047a6dad34d106220d46da877d07262e22a69d2db29962d6aa68c2c308b9533e3e8840d10c550ae5b3942b1ee62d3aa66cec716b9532e16c8986a9932ecc2f28bc2a98f006400d89b6a98b2e645d58a091775530e5b48b6525a63692a60c08d011e1f3c20e8862a97f068c36e54bd86ca1192a5dd34f106533de0978cf7056952de00b801b296d52e65048bb2a96f28044fd5483a9062e82a5acbc316fe24345b44a019366243450054b381e2010a49ec93d210d00d60638034a96305940ca496392c62992a57c5831fdf3f0c7f754ad8c320d7c06d81a1135152ae0ef806ea53f4a44a4e929f25a1088e1008222a9530cc46e053e397ea2e349f18b76a94f054c0aa8300a94b1c945df48c1876a100446054a3815a0332a50c5890195527e43e884508ce067c664549d8c26479294dd06f2536225283dc18920f5526e1698918a93324dc18a548d8f460f0c42251478036451a6eac3b10802118a51fc3d707be0fbc5c5948d16b900961a68dd5147e0092a4bc38d067610daa4acb6905a62cdaa49cb6d05a62ceaa48cb930ce22e5aa47c09b012e1b0aa46cca1069a2b22a45cb2f14422cc2a44d02125bd521e3c388309b9716942ce80c91b9552161b281a508cd520e5b29481921a2deaa3fc1550db951f60ad806ea8f3263ca3c518387ce460aa3dc4130822449aa3ccc2b0ad6063c35f5477812e026421e5475804e2dba896c017225951ce4c6856aa35f28346678492a307124c8c145c1a35e20d223ac5430b8211d424d5471910e06946c1546f90f62112a36c57b0bfe1b5aa35c1b10ec951a62658046a8cf2d942f88b66a8cb1eec5b8546396ce3a145be546193da28caa2fc0db060d517659983311699516e59a8331169d51661cc82d306f9515e3428852a8ab0e646d05453909e212c3da9238a8a33244a27d3711099504ea098bfa9e733ce46b8544d85a22ccc39b8b0ea897386c8845449974212fc5e154478f9e1fe2a22c7cf10c5510e209841100315106498884ca87f0d6c9505127802e449a9b1c63b26c550f630183eca8771004a0d5439875220d2a0ac0df0b6522f60e382d503e622f2a07d4150bde503aa1bcb8b07462d0aa1acabd216d50ce6cd93d0a8632fec5ba93e5171550be3988b1ea85b1b54231542b963207e45a75429967e35c45c35427973617cc5eb54258ee62e12a11c0470086176aa10cb6516da46145b3541f96ca2c5c5a68ec716f547f63e891fca83b18548f2541b8582118aa03c84b0f76501aa0cc2c9069a1172a0bcbb10b062f02a0acb910be62ea29bad37516dd4f4e9e9884aa8272d741f28b8aa8232e146b78b56a81f17c45cb4c15982a503619a83371629502e2f58b7ea813153c2ac87f8a80f2e1c6b78b5895332b1454c42a784020a9aa02c7bb1645500e9b8884aa6f31f444389378a8032d641f28b86a7ff010c022832b06620c9c4fe53fd848e070a75bceb7165548865cd8beb24422f5a62cc76d18b23d0291cd23916b54fee1d18f40a7f30ebc96853f7970a1dcc5c353f596de4fce3958b12953b023c54e53f1a7d62ff29f7c1cd16794fb670e9108863b387418e41f5961e2cc40fa8b2ca7d7) (ReplayFast.packedGroup 6 0x2de416992b8aab355645b3555b97b229dc55f92c31f3e375a95cd2b9265555661cc8ba9176a2ebc33887b52aaf3934425533d9cea235c99e554b87de4c7a031c36700c54cf672a8e75267a2ecc5e185831d962fd4aa58bfd258e3fc4aa9c82917dd552e4368cd327431cc4594533d9d96554c414933ca6b71ed4a2a52bb8bc2160c33892032742375a95cc027176a4aec5a38bf71cc6288c4ce92b91bbe121c06187091d72067ca8791638c3a458a99ece552a964cf49ad8ba9176a2cd45d78bad29ea375c1cc88a91e814d6e99593712aaa28bc667935aaaab375c61a8b54a6574cac5f886eb1c65554e73a8a9590da2a52aa8c7311635553e30e8e72aa972db45b492d316f22dc43388ff0a67b2d4459b8bc5181a5152765d5371ceb39d47658b77171a4cf44128bfd2a8e54647428a311c36553c5af834b2a962052aa7cec71652553630d8c92aa97185c967532d8c36464a765ce752a8a39d499e88252a8e4cb45bc8b4910522d8c1f28b730f6a21345178ccf1d9554562618d00a65b39d499e88252a8e4cb45be8b7f16962e3c848858305b230d451784e910522e1aa86c73116294cb608a8e75267a2094aa38829265953963988b10a65b545499693c7a78e4dc4742905714621da49b482d919ba53929e3cb6117e24f1c16c950caa8f2204aa3554983c60d848ed514f87be0e4c4af8a23146210dc728884d05521da48a755478c3635aa99ece75267a551630d88a4a65b4b6c85c932d2a26415a9f5c70b038a36b29f4d3e92a7e07329f4d53f27d54cf69f48825267a39d4a9fc61b1cc953fe5a08b471a3253fc59f5515976a2ebc5d694f529ff1db482b533da67a4fc29f4c8f31ce94dde5bd873716293a0e44090b49ceb39d45bb8bb317ba2f0c5c685e10b0620945fe92c726fe28846b68a311742386c6b285c7098613149bb8e8316bd4dde73a8bdd104a2f0c5fe8bb30bc2160c9bf8d6d269341145d04e83960e2b1c53f82d91d060cac78e4fdf97ea4d249bb88149c8717844ce8fdf1c863b529bbc61d0e5e2e82881c671230939d608a9103104a39d49bb888f19be54cc60b88292a294dde4129103182e20a49bb8b6d16d22de433894ff1906530a9bbc115220639d4414882526ee0d2ca9993e916fe2f1460693e4a7d3160c60b923b240653fc75b53779052305ca99905517722d542c182d92a7d41569f49055121a2d4451193771c361e3c763954399ba2c6a82ad3e9121a288c9bb899d0f1e31346f34e75904a440caa0802720aa223c8ee882520aa440caa09533105239d282ad103104a550482a8114aa83305c5b68b6916f24f843388a231aca530a82acc1720aa54caa9fcbdf29fe2f5ca9dc4e9145d41569f08a1d191e41545e2882929fd41569f08a1d191e288c4ce85831bce121c384878f29fe2fc482a8b46aa6754cc5d44fdf897e160c7b48d6512360bdc50485cd0dda1bbc06381731fbd548e4348fa0aa2b4d8476595151446078c4ce870d090e379aa8acecb2a2a288c70d872f283d54363759172a5632e5c3978bd89ceb395460b936121e63b2c2c18a23133a359448d8cd9218e4c8c37592b117ae2bec26c83d91ce9539670d891b0dd6539273ac32d05a64f846368e75144619bca91550b90d23ad2a69cb690ce2178496992031551440e7fe9102a7df17849f4cb7f16962e3c2c1920313414dde50e8d8b191e0b64a7f8b60a207209488192ed96da2da45bc93e10ce2287464790451551440e4128add004d362e5118a1d191e53fc85c910117e130f65b98f1d06d62ba63988b1295cb543456ec36b1e3908c630e8ea4822b2b745f3823115ca2f9c57488810c2e045440c4add846230f4665882515ba38646c58b8517d2545c82b88291501362e61e82310c02175c0728add1b1621ac9bb872517122d6c8818d671681440e16c953a9e1b1cac5924d8b987a362c1184c3d95ba08c478692ed17c6440c61e52ed95ba2c3411891031e1b2b7411892ed17c63c3430b8c3c9e1b2dbc5c28add04623c344358be92a2e4f92786cadd17c63c3440c52ed95ba38649768add16194bb61188617114a08c430b8add1cca4bb29bbc81506aa0d2c9f74ebd9b2a2efa633c4b70aba13aa56ecc6706d208c44408add1b1718044074add98ce2b741848a1b046222044078c6715ba0d5411886171b152b761188c6715ba186c1b581151d792b761188c6727d22b741b581152a162e4a56ec6e315ba160c1b1836b1caa261c49b81150e52507a08ac8810af6360c36b811509ea13cc23f9376a7d3186c1184c67846222046335349971a2ddc1c6836b06ae4d22976c6e329a53c361b5835727d12b765d5836b25d908c641282308b8b0b648ae8ec6846308c42e2836306d64fba2e2c5c5046220543028c728b8b08c49628f1d1e1908c611885c517ce2b746eec36b25c12b761b08adc8b8b1714118953706c637741b593189bbb4f845118e1b065618242eb80e51bba2cbc7fc8a2caa7b2e1497fc72b1629171611895370fb617145ee8bd517522e0c5dc86e30b060d8c59d94931b33246c93445c586c60dac01385c5223908c61188d9925fd54ee93495399c3637321cac39524d136662db8bd5102a1ca46cc52ff84622f7c5ee9537105253fc45493728463357c118953725fe2ddc5d98be717fa2f0c9638b8d168a1b8ca7ec583144244be7e18a2e8463)) (q (ReplayFast.packedGroup 6 0x20940138c3d859224e435781892ae52c16ac28665187a4bb45828b6925a62dcc5b38b6d16c617847ef8b79233a0d5c78e8e7f16c946763da8adb14a63abc5a483e5065a48ac5188e1b1aca467418a83170b8e07f40fd93a49fbf2ddc4328f8b1d6a4ca2582d58525da2c1433282e51fbe009cac993610b0644bc95e55938c3a012c7aa86af030e05f4769512fa25e4f6a7efd58525da30f47ef88651f163ad46c949c3802e006c00c89c2ab232d5cac7c72b16213c367868be2960b19941728b7d175e563c5da83df27b628c451b872f11562e448228b04ab1f30f45d988651f163d727d3c32d1b5a0bcc0e48fa6aa831ebc5d652edab0a30f4976881f16ed4bb6ac292ed187a1994aa0881f29f956365a6872916ad53f65c68bc329fa2ff2aa0d585187a21a440f8ea5102218741b594f2a5db30f4899502d90ea3ad261ed2ed205a2da45b38b6d0bc219945b98c3d284140b697686652a82562c5df93b117722dfc5118a271c3627347128b93208a3c745a8832b06d640b2aa0d2ed15c952d6295858095cb2ebc7ae904515c94bb617294b5104a4bb4aa054b5905252d2ac4cbc51cee2dfaa5ac2d3105e56246c594b52b1620bca99558990d2204419595892b164ec45118e1b1f420dac9d7558b8b0655a2ac4c8111f160daca77458d8b1a130c7015585822a55dc40f81152b0a2fe2ac3c2c303c22902ac2c829022a2ec45ba82d31782160c48d8a31123228745618b0314f62fb44128bfb073220cc7a78a6503721dec3bc8feaab0727b447d558188a61ff2abfc57b2afb186436b557b895601ba7b8c6190af63dc2abcc8b3116e225448080c705e60bdc19c81d287bb0f7499055778dd641e2697c5771a5d55d6064859eaae7066423252c19782160cab49024a46300a491848b58f8622d28ebc4b12581418e83191d6a5d7211c9754e37803a38daab8c6b304694a561af9294aadf161431855138fb6544a956c31701d2039c9564fab988a3eaa3c0c5470f0124f62f0893ca46331149184561988a15829b3c84726cd45e604c91788fa700fc3e948c1857a23026b6c5e71ad900e64238038a30b17b48c24d69898a35a293bc15b24ed43fe2f090fe8d3f0b9434f51eb910e47aa504c5e3141122f637788bca68b1e8c9a2525f8d36497a953c34d254d55b634a8cbca47b14c491e4a5d8bce2972576c57b15d950d61b69434a91b21f4a4654cf90e2533a849c407212530261728c08aad70d146c0410b8a2a042a8e4c1772391017613c805caad30b4c8b98e6294830d945205567812e026421f46738ce655960c786bcaac31cb45b9555f90961c7492555398e4e2e12a95c72717d153fe3388f12a85729949c3533ba2e64f8208ac81f02292c365868b989f1b0f7c7428f8d264137367928986960b386c72a8b7d166a2d3c99d872f1b9a36ec5c880e516094f2e08280148e771cec5bd533b96fa2cd46ec942aa1a754ac5f44ddd8ffa24bc2be4ccb85e6526c495425191c604ba08ac1151bba18044128ccb101e20542eb888106560394128834b06c220a49f8937126763bb45188e1b1ff2450c765c73116b5094608a90d3022a377430085d701ca203c4408815199620944148e5506560dac9f893332a3a4f2c765876d16c62cbc1288b489d974dc4aaf8eed29fe415c518953926d137767658ddd06ba0d9c4129561101e220ca8e802715d155867658ddd022a20941b3835d0c0a5582ab1c737174155860139328aabf2af45a593171c3a3fe26eecddd06c63b2a6eecddd2abe55826eececb2ac220346ee55618fbe0452aafc825111d37764348ddd1d9604542eb80e521a60dac98c911d004e2d8c74d8b489e331c2478c8484aabb1cc458b555ba3b6078c1168229057a082aaa8cb5f1d8e2ca2881cb551d8e2c7a765cd5f022939d611f8dbe86a31cbc5b241159cea235c1a88e7506ba3304765811517662f745e18bf517fa4b1c2f085831cfe3c745d04115822a39d41a8835d19823b2c8818bbf178a54945a8904526c154963da8b69186a28bc66788310ed23374aa85103822a39d41a88ecb1ec20d748819525208a5564aaa92b0aab320a49b85555902a177c2c18dc6aa4b440c08a8e7506a23b2c7b0952525762db2a92c1151cea0d447658f6122064cac2c184290f6a55545188a2f146a26746b28ccf139a4cf45aa82d909d24382881ce7506a23b2c1ae8cc12206411495e4f6186ba3d82223c447295f078c9dc51db83ba476a99ed0630bc219c46a8909712794cae95d8bd8a4431cc458c51039cea0d441ae8cc11d962de45da8b6105b220a49954093896e024a6a5c52d0e110d4673a933d19120d446a5881510da22142ef910317662f0c5fa8bfd258e160c73f9348a20739d499e8d4b10da0d4440a85df110a32241848429100e440c5d28b69177e2bac5558bb9166e4ec45e28a23143a289c34f8f69191e27348dd90df091e22fc49f904506862e4c1cb856901461b0a881ce75267a352c4368351102a177c4428c89208a488459a8b3b168e2d048818b32a44339d408a933d1a9622144368c89208a0d4440a85df2ab255749108b6d2a4a2dca910d5590dea20a49104cc585a6160c731920314464bac6eb81b9133a246c5358ab315e6430c81186ed1989390e1cc82d317b229dc55f8b9d1cc6390c511522185a6160c9b892212ab61bac39794aeaabb) (ReplayFast.packedGroup 6 0x20a49804a9d822a1a3c9624447888e04543478b47166e199459a858329163cec5188b2d1aca2824283d0451665017e02f8bb117822f6c5ff8583104a2fec95b85070dc62f9440f8bf91c46480c4d38fd91095141e02f882517f62f045ba8bff0a0e2d0c54e92b717b6207c5d8858317f23cec5ae83451c8e28bca7f90789e770b647db4e23992a333c8ff8ed49b8f24dc18c4a9d80be2f6c2838b7517822ec45c58825256e2a745729024953b2f045c592b717622f6c6c590249437078c4d0d1db114f08b4114829704151bde8218b2680bf229c283805f103e1bacaa98507114e017c54e8c3d0dee268461e86eb1b8e4af47b090e12576286a6e3c8291e491bde28388a718fe2a7229dd42f17b1111e375853a80bf2a74a948c3d18fe017c5b48dc716cd017ea948c3d18fe045433286f713422f745fe8bf52a32212c5188d6500be039466b872517ce1cc466f84471651268608a866513422f145df87b5109628bc6678e61257926867b081150cca160c4d08f3b1c46305c804835d2ab2555279dcffd1e752686a9481150cca4b14414940325e224c237bd529187a31fc08a86f717862ecc5ee8bfd17ea4e0c2c18d6d1742564c9d046f7987a31fc37b8bc5177e2d44a52952517751bde61e811518fe19944d08f610b063ff460b8f3b26561ed473f884b0dee2d3279dd1d717ed268662392c52a063c1c5ab858305b23ed44d04ed789ce1c22721d54f1c431cdc5c84c3d86ba330254ec429022a19945978b3716763f7c5a08825168e1ed44258a31145e28d466789cd103e35944ce8b35267a2d12453c8a70dd64bb44538507153a209461e881f022a1b8c332888f2a663cec7108cdf1c862e0c5c792bb1719390e44786eb21c250d440087ff0bc22b9453f8b07158e2ff45af93e31c8635a4518926706563c9a572c5e10dde1bb437187ff072620d45118a27133a35944e68ed519b2377c50490c7210e1ae405391b31fa92a7637181150cca209454e8ed7187a207ca998e211e762b941a5911923b648ec1034ae58dc638845728b8327de2e32572c6e31c421bac40087ff1f9e337482a8ae517bd4156a1a85e120aa29fc5838ac717fa2d7c5948a211ad20ccc9338a309f9f1da43c78bef1d1e2fc2710cbe717d239dc5c24c3d903e30f2453c1150a0e229c5978e2106962da45b38b6d0bc24b4c40f8b77104a2a745bc8ed719ae03947e78da89c4338845b98b69022a19945b68b670bc23ff4a104e2196d22d9c5b68adb14a6045433287db103e2ddc4128b791552469ca698b6e95cb2d5458f923705b23882453c507114e2b9280ad50d17113f3e4d38e47992a333c4c38df3189d362e2f08583121a288c513899d1aca246c4e68cd91daa377c8638ffb05c20b7c7178fce914f0454412881f153a3b5c3328c3d1b16335c0728e4717862f745fe937f114e017a723ccd701ca44641a595890b063c7460b85cb134e333ca418729102a46748ed81050882081a6c5c6651ffa50d46c58bc317ba2ff45d085831ad9362eac48d8b05b22d2c73b8b60987b2d1ca988b3a95cb141c59a8ae5103e54ca572d13315ca21a46f0823129dd2c1644382c10f1e1f343fa450788fa55dc23e8b7525822ec223ed585160a11f428386eb25d9141e46b881f0cca1a3c61e86eb0a0e286c414937b177a2e6c4278d739906282250dc82917e1141e332868f0d1a1a4430b85071436073478f86cf208a0dac90c4a1b97fa41149f445078c2e1bac37182e5110220642838a1b1ae61da43c78bef1d1e2e1a6b9c617110220642bd8d730ffa1c2c00c826f043e079a50dc32b0dc620045f38b85229e286c70d871f8e3e4682283c9e317d22fc43c78d7288fb5614582868f0d1a1a443328e4716d24b4c91388d716f22d9c310881f16c609f456d8a53153640545b284bf0bc628249368d69134e359416a82d7192a28c41ea884f1e260fa44508c2b130a225c283848b08f94056172901516e61ed44258a311236551472a50158c2e2d8c5bb82e5110235cc3b488191866288c50e891b191e39549e983550f1e4fd2723c81f1c8d362e2c1891d130e24a45178a091b15391eac28b050d221a34347866511ae30f47238f3b978a2dfc73b8bc29c8f160c16982e529fa0e6448e8919130e24a450e892b145e2824a5d93bb0ed2362c6b9912f17ee2e3c3be8be9208a4fac5b04d73910215ec6b94d8b96f628845d14cc5857e1fd261ecb7d176a39dc5d94b05ab0a2c14375881f25da20946c58c3d0cca33145e28bbf17861ed472393b0998b1ffc4128d8b0dc630f41728027260a20043329593182e3cec72192b9198a402680a8bd89c871ffc5fe900917e9331660b82e525724aec66283090f6a390a982c665176a2ebc3da884b14623594ac993a8987b0b9461e80269e77305c5f394c507323cea61ec88306ce30f26c5c6eb1b164bb64148b70a57b20a45de4d8b904a1bac400881f1052362c7318beea33b2f9ca828be8960b561433282e5160a4af454a919d178a2efc3da884b145e333ca6b881f1785467654a92bd25da467440f8dc796e62db45bc87b50bc2160c5bb8dc71c3146769768a95103e199417280272b26305c8ce52ed952a4af41728baf0e5e2e44ac99352a57b199495e8b6925a62d9c5b685e12a9e530c4d38c891d5e261a95ec2e51fbd4676169958b260a2e827efc3691106)))) (q (q (q (ReplayFast.packedGroup 6 0x589e0f2870aa60f006c98351179a6a018488b562599ba2b4ab11ca0d211952662749498996f058c65b56218e662deab0fc7790ef622da4e7c01b002e00644e7561d832a10f2b0dcbad0bca2ef2b0cc393143d52f60cc94bcac2f08fc1be5615925217329b0d361169d46b607a91acac27350c384561196e61d145b25559802e556201acc951a1a00d42ce560f866a57f2b06cef11482582e0de820aac13112c7de560796a20cc459b560596b60cc45a056038dca57de19895f6ac030344220528588364a14965c017259557fead48b18abfb1c9c5ab55fb8e460c5426188608cdf131433755f983c64acaafbc2d1249556de07995b69b1f00fc01d8d8f155519be3378564a6eb4dd45ab55f5973e12545f255f38e22078c8a255f196ce17bc5b655ef8e6a2c92af6c4cb150957ae0258a1aabd31c9c4058b572bcf0cd45c255e398be07840374c13866a304a88bc817193a44b2754c03b1d5114de2c18a0b142a33ec68b89cd1dd2159488b90c70d721af429b95e2abcb117c23283b1077a09e40aa83d295cb2b946c555e382ca028aaf0c7271775577e3938baaabbb1ccc5cb55db8e662e4aaeccb6d0bc22da24d0c1e306be012c4d055d797522e5c5048bb8abab2ea46ef8bb8aba71c9c5b755d1858e1fd2ae7c2a9087d0436231810d08bd57363939126ab97012c53848ad8c2622b2113c04b044d57267c0880aa7930d4c02593c8ab8f55549ce55c58096478aae1d223180d57066048c0b168556fe0f08224941f0d945074c6183ba1c3a085c613244501260248c61021556f628c86b888a3114422b91ec8b1b1bb42c655bb90060dfaadcd5b10e661cd43c78cdd162d56de1a483229e47183c79155b58e6e2c9aad9c2c503be08b26f4c55d1bd152ee3948be0a11352ec8448c6aab631c9cad7c733173156b65cf872917c956ae162822d04ee1fdaad4c35f2475569639695a4ab4f106494355a58e662e72508cb7b169a284458b4dff833237faad1cbed17ca1dcc5fc539d97ce4be49ce55a18e7e1d0458b54df832210e298ac3a30fd9489e0d3815302ae16ba568d4df244d107698a841d00fe2b42acfc6151acd56763088c92ab371cdc5b255998c2a464aacbc6151d4956563b49280ab270d9c6604fb188163ec2ac5cd6317795626a5381a6ab0b386c6e05577971a0f945af5573a38a2132a30c75f28c22132aacc01b00324faaaaacb3d05a22d5aaa9cbab17762fa495a8564aaa30dac7784a75897e29d2aa6c3b108c1111e3d68e12822b012c1b592dc80bf017c223868b105a0452aa3c60118dd550e3988b22aa671bac3b055318e62008a7dac2d11f6954967978d06aa2328c4a035505909e22a441954259d9250041f29424aa0709c43fe54fd858a24baa7dc881265911f639b912c888f017c403882d08fa111a15cc2b91ba9539e7328d92a9af520c384852500dd534e0b48438a9071c3413b87088fdb0b441968ce280bf209402f92b925c1017e02f92e10fda364c4419068987f29cc55d8afb187d50865378ab715ee30fa9f7c5310f514fae02380430bb91fb697087ed00bd4fa6105822aa5db03dc1ab92ed20414f2615f933d840a08aa970c05f1ac24b82995ce1d1551440e5b6910317054c665bb955117194b8602f882d022a1994995881f2a6a4b8498c8027223a4cf45898b49238a2aa29e3c38b19994eee3fe87f305360b2a9d8c773167d4e9616883a307ca0cb4666828e83d707ac45353a19a0e1c222c0c4f309e2149c2c05393a9ce2dca9bdc3171ff24f229b4c36114354d865be8dc116694d26030927aa67b009c5b1532b94d2017a992c3d714c94c161968333161d1cee5c4873b170937061968dc09a371b0468d8f12a60333540f0870a9a6f03dc69b52ed80fe0c92965c043008a0c92252c4a50e11387e70f884c99c7338c41a52c588ea3402960cbe92a2e375a95ed3a117e91f763ee8f12a5772fbc7f882d120494ae61b48f1ca4cf078c9654f4190d23782786cf0d0e4a3d0291bc2dd1135358e2c18d62a4331e7477951ff80d2475e0f28c5ea3671cdc5a643b987721e747ac519d876e0ee418081e501b601ba02fc807105a017a8b9cadd229f1cbc5c95133a08a305a897d0451725438616a8fd4a0f31bac82ad17310693a5e0308d351d2e4662622c6710bc2160c6b88a23143a289c4ce8d65191e273481190c71b5235bc3398c451d513f7e9d08fdea087137c35c5025a6922d7a804cb17208a2c427efcbf516521cdc1188ba09fb353ec5cd471f85a20cb438f8dc89c7b159c35c8e3d18653f3e2ef8e649ec341145c84f418e622c826e4c2d11b3100d601a82f095eb2d848228ba2953b22a46e4468f85a2389a223c8d7088e2cbc347954716e60d8c91d8ae88d1f2dbc70c8d6b2a41111e2238a9d103e551457a9547022a1a3c37587ff10522e1c9e38bee95eb2bd408a86652a8e4f6c5188a2f1aca333c7e7834b1ec24c947ec8a0916fe2f0c5df83931e824af27eccb9d17422dec1c98f4110522e6a7e7d547022a199457a93db1462386c7e78fd916fe2f0c5a88e8f1d8e1da4aa14fd99052160c9ed8a2f199e3cec5a58b5f26d239427e7cbb32a9a54426b5c8810c2e35aa57ac1150d1e551c5fb8af50696543c7b0c61710292bd6aa493f0953b111c88881150cca551c54e8af527b628bc6678f611f6f4e4c5c24f618726) (ReplayFast.packedGroup 6 0x197a8e4c23d06f92a6664788568a1f143c54c8085105a4c3a8dfcbb90b062ea28b1c6711a3e320c2b2511f8cf6159285cd0b9104a36166c28105174942de85b943527213b267648b5e956b2ad45fe4eff97922f443b98bca9bff15e49dd4df996a60f945c04d85820a3bfa6bdd4351ee5356604782ca9a4703cc0cb80db022d346e34a86d6983708146fc417782aa05dc0d34a899ade0f94ac28a3094db2d543358b5293f32e3c5a38b611a7e2ff24a7ceed27222132378d39700dd1b9e2fd89f918c51abe04681870cc7350c9324521976a161402f8bd289cb079403744e38dce1bc43c54483a23e0b543c584538de6261a1cac3a30729114625b8a88889b12a42da4223830e1aa210dd5872af5043625084ee820301bc66a8ef281ff011407f8663021a187410d82c300de088c0688101129e127460d8c0684470d946c0421b808a03fc086861d2c52290207fc3c10cc60434309861906ca0b2440f8cc9293e4644294865a808b0d9402280c3009635ec086861d01fe458a087c49d00361324b2640ff86ca01140618301008a030c087821b01fe0d9479086631ab2012c6bd810d0c3a111422b8cb508b60a8cb20410f81fe0d94790830708a62902022c10d0c0e184c30c861d0bbe03fc1b2804b008a12dc272810f1af6301c16482231a5621c475d845a8447088caf08bc08447088c5d892b71ac5088eaef85830446269c64a859e84471c9caa9410f821a0114271861d06ca012c068810f08a2306c11181d505fa011c264801b22c6086c241820a84471874b258a40808b56a4086844d021e034433185210446023c30c861d01fe0d94025964b0456116c52081bd1a560bf402288891b9d113633185210446023c086861d01fe0d940258d7b1ab23c84b25856d08b613bc65a844d2c7d198e07f836501b6067c790452186ca48ec07f804b06ca066408b808b021a1874b258a4108b60bf4241c4091bfd116e1b2960c8447043430e83650096088c06880171af6356415e822b132e301c2bb87f70a5e13ba228c0ff00960d9408b82bd2c7a0bf4520422380960d94111810d0c3a03fc0228c0703c6556c52080a126b2110c9e8404586ca012cad9806f06ca012c16485771de213bc24e8044821b03fc1b2804b023a36149558a0f01a2066429084510446116c08691e309e2160429395b300dd043607f8a0f00960d9408e80d11b0a4aac06f810d0a4211440cc822308b6011c24186632392006c05082bd096e063406191e3114e08acaad855d03be0bf403f8997053a01bc1c4852b0aee1d9c6038f2519823dd475e8c47272a3c1c2c185e12b16346c9d58b788cc746fc33191e288b7176c265942288a3148407f8d23011e03fc507819906ca012c3578d3b1e3e114422d925d27d11abe07f804b06ca0474068964706ca012c16485710456290427981bd09920112290c04b1eaa03fc507819900960d9408e80d11b0a1aa4111946900960d9407f8a0f0332088c6c286a925561484357422383aa088c00c46af80960d9407f811d01a2037c02288392ab62b52290c02100360284453852129551aa635488250d5d0436025836501fe04740688101129e0f0450781992566132400d82bd021a3bc41508ac8821b03fc0258365023a0344080894f141e0664264801b057a043403f8a6d2aa2301a086c0ff141e012c1b2811d01a204044a781990992006c15e83c1021a21e4b14804b06ca03fc08e80d10202253c50781990992006c15e8a40a567012c1b280ff023a03449558101129e4acc03781df05862902959c49d09e14aae1b280db15b3067c4d449c58b3e04162c28583176d04060ea83c1256503fe0828365009603fc04680f501e60664aad87c90202008456c410181fe04141b281991352012c07988a7030a0bf44e2955b1926301a07fc10506ca012c07f92ab1af6324c0808d35099a1324b22801d01de082c8b1d64b0455040608292ab06ca012c15e8a4104560754102916301e2132c2e993ea81ff04141b2804b01be034406d81012c9e02ecb2484f10992132c69a80ff057a4cf2b27c02103aa476c6a280192c8a133456a5649817612741de806f05865922b26c56d09dd1156511899d254504160258365020a35ec30e8455180d35ee220955a88ab04241b2804b05923bc452081bd2c920ef40ea81e3020a18746bd8043093a301c025857708aa13ba6bdc1e3020a18741b2804b01de301c2bb845503aa078c277852f180e0b243fb8d7b0455592e1648c06ac9358f4115845d063e082ab1ec08f01160af4115807f08b94aae1b2804b135213cc278819f0a4e35661de929300dd11561b2804b08aa03c426684cb01ea010c6ac8d3488ab0d940258455045629040de91631b3603bc1028d35099259128b1c20b011e022cb1e44558592592422a845b2556458c60356499bc20b24b23d5a9180d591602180ff2c8707541018228ac833cfc603563f8a5e1ff4603563d89aa007c07f45518aa2156436f563b8156052461d563986ba3baa273d6370e12023c14d84e70fe558de384892f0ffa139e273902eac6b1acc5e28f75230922a655488a927c158ce2cb805eac630e8c15991d5086d470e1d183e51ae249a48e18a28ac5f21ec8cd416782ce059418b51b5856646d4b0e562d96fe17945be562b946233ec846406794620cd403355f5abea2ec2b14c1e3180d)) (q (ReplayFast.packedGroup 6 0x1dec1d4883280471de4418401bab7a167200cccb5004d005e00b912d00461cd489340178082273c0d7813b01020ab44f1801b0032005c0178023224e04544058a1711562834686820f128e0b944128af1041a00dc01a858b04d63a5c4d994e1071a4c844c382f30152224a01ac0190036005c01a8a03008e34d46bf8a0484d7282c61b80410046449c4e7813b01024424a548d17141a333c15689e30036006400b802f104a2bc408a895904d619e46288d7120ba325c4fd40418a1e531c40b81e30032006c00b804100c20d7c11441af827602041068023224e006c00c8017066a0cec88b89fc806b0ab44f1882515e216140119127139e04ec040820d022a006c00c801712b209ac01b8d3500c221844d689fd1d2e26cc88b8c9d067600bc1c68ca3101603245068a17192a34344b48987006a22ac2ce94e1041e18ac23881af0a2a55e24d6c019135a0ab44f1813b0102008c8938335022a202c5068ccf103652da430c0190036005c4308a7113f5218615689e3104a2bc42c28023224e04ec04081150036006400b895904d600dc6558a0d192a333c4b480650b3a124c500890d106220d474b82670a3a22cc45b88e3079e483c236853f10c214143aa898694e30ab440d89e2939f0f5c09d8d3500c226b45628ad0935b0ab441389e2855b04ec040801b0032005c69a8061189a04ec0408ad519f60ab45709269108e08344d69117084926b60119127027602041568ae1135a1f1c56a8a0b191e33c450b88ab141a251c538801b0032005c4ac8037195a466419a89cf13660b641c98439196e0dfa4e7cc5d1056273a656c2ad15c22b5467d813b010234d40308327068e49a440b4c5d95aa282c6478a650276020400d8019002e34d40308c4d87ae0f9456289fc855b04ec040801b0032005c62683df0559313656a8a0b191e299464b4ad58046449c08a8caa94e3008c893811514e232aa562c353064d29c609d8a711416323c040801b0032005c69a80611ade213c4fe83d7065129c633286712ab228124d6c023224e045474a8caa8a1f008cae6447d8dd6471a09dc023224e006c00c801708fa0b2409d447d8036006400b804100c20d9411540238032005c00d847d0046143c398912c8a1f143c40b8a7108fa006c00c801700820d849a4450f94e2020428791470036006400b80411a6a2b1443b8ae1135a2b548cc931501860dac30d811c935b26b44f1850f228e2b1443b8ae114e2020400c8017003611f40118d3500c244b41598339189a0f948e28e90989b27f419487b507ae21348079196958b3134562912c989b143c996914695ab0d5456a49ad8a1e451c62686171359313628791cb228d2b1600c8017003611f4a984a718a1e235c8a349c38d5619ec80b49b78b1619ec73f450f8d66005c00c801b08fa143c4e18047008218742c049ad9386143e00c801b002e463c23ec01b0032005c23e8ac5136d11f600c801b002e011c020847d13864da46568c4d0c22498c2788c5d135a489c53888290a1d29c600d8019002e010469a85ab14e1317600d8019002e313423e89c30082011c3089369228e32b4040926313c613cc2ae93072332045442b8a35139a3a7a626ca0508fa270c30e80190036005c023804108fa270c9b49147195a02049839199022a13cc2ae805f1d4a2bc44f18f7710ad26de23e89c30032006c00b804700824da469a860500be176c75286ac88fb006c00c801708fa1cdca1a447d8036006400b847d0e5226da23ec4d7189a205caa4847c989b006400d80171406017c5788585260e466408a8c5d13f61e6ca1182d1189a326aa11c6eb192f20744e74c5d8032006c00b8a0300be2bc42c29307233232b404081150746508c3758c5d139e07144588dad090e325aa11ccad01024c1c6e49198995b553c4e180610036006400b8041195a11f29f5c6111ce52b162fd8ac4a6d3185c8aa530786ae2b52965c86910212b5600d80192595166e2cd82f4936b03740d08118822b177c00c801b002e011c0208115224e1c9c399872d260d04562ef80190036005c02380411a6a2b5401187250e5e1cc4a6389c3136a13c469d84ad26d2045256ad3eb1386177c00c801b002e011c020942315aa26dc39594359e5626d2a11d3eb1386177c00c801b002e011c02084f30af6451c2788d35095a3a9402f8a030d5a17842ed8a04a7d7006c00c80170e6e3f3c4da5307a60e531c4e184f109e612b42bd8a030bde451a655c01b0032005c020806110160cac6558081067e0cec4da88170e4e08a40f194c699570cac00d8019002e0104030872d0e6a4c1c65589b4a7d3182c32690e8a7a3582c11653978a4e14b436e40f18c0e012c1af80f501e2593c02353918e4e1ccc5c295eb16f54d6619a909aa67b0d8c6fa902102f65622420c73116391ef64208f3c8df7181c02587090e1612840eb81e1158a01bc07880cf0182052c08c44e389fe1ef43af4063910a018a245caef104a2c2a241cccf192a161441a88310b3a099c0a4851d1166227c02d88d312e227c424586fb01960bb424184e3130d1bee00580ab0df5122e64a85850b3a14744b4849509161e2c24180cb015602a44c387552add120e64a859d0a3a408c2418894a61f002c054956f226a14fc28252b38ce2199c5b0882516a5400e8018a34a557162c73f5265956a209477f525d80d2) (ReplayFast.packedGroup 6 0xc9c7008b2301ca2cac3dd89c28a132c7c58e9021163617a410383271c0203940798b2b0d4e1ccc00b8b170ae213244e187ad0f76156c2848b22856f007407782b7064d1d1e1388825004e20b4589444796461dcc5904271961e3e041958f7f066209c444390b2856f0a741034271a166069495282b704e2183c91682c708ce119402e8409002e15cca0486de84e3069415b844316524a9458c8d9b002e15cc13880e501ee2c6c3a3806d00d20b1c330846708ca20941c5805d07ae2cac22390ee8e8f17942218b2926c62c743a384610716057441a83d314463594355882716551d1e1eb840b140a2caa221d1f719e909c60d292a51b36005c2b982b7161e2ca4138846108ce0f5c20583ff058e2cac58993631cc62c7450e8c8f1f66213c58d8665287909c659481a5254a366c00b8573056e0e2c02e827107ae102c2218b2b088e4b9a138c15d034a1194138926b07a50ade0d292a5161e3fcc15b8017081203cc23083270e8e18643078a8b022e0564071801d040d1d1e0d2916d24e50ade59481a5148e2b3c2b994e10dc21b7458b85df0c06183c332868d0d322c6c15b8b19163a2cac81389b9144628c4316862b106a20c47d989ad0a2e05b43a35027933a35942ce84dd223d3fce0d292a51b36005c2b986e10dba180c30786650d320adc595902708c20ed4589881d05a63fca813c66507ae0ffca88884f16261e6c3c88a3105a62c848138b22a3ef0f0c8fb5511908a110ca0452a585824a92a70c1a50c321b82a37c64d28dd517e1af945e92970e144a58630a98f0f04a5fc87f1089400e8018a209f2f2cdc7cb8671104a2d1aa5bc8651f1552ae3339184a1af036c86b51d1a3a218b2a34c66b1c61139e273826f0595515e628879b18fe21d440791ff286a58dc27382caa863036ca18543590f633d49dd88450af23fb2a18c3490601035606a80848f4f1e9cb13540d8d325032a11c4e505fd503634d80169297259c4a553cb8aaa061c00b5391ac2a2472941c35325054dee3068c6ea6d3184491147cb8f961f3400b4041811a0102878cb3916622d1c5968b370cf643c28aec2d922ba3dca657ccaf14394d265178ccf18654cae3938bfa9f6b3ed46b753078312005a93cc0dd02ba16ba921c08d011e108a80dc05f2c692c0680d8a5c8b03017c7ba44d58c3a012c96e8ed3003e2c0404684d50b0142d643b90b4a3e32e746f58be2a38f2dfc5c18b89230a2dea8e2c7b51871260e33986b9025a14d44c151ab972a46663978bcc9cf32e445d38ba9174a361460b8e792355463e43c8cd2a28f2ccc5048b36a25b19ac724512782a201ba06bc0d70109445e6b2899d1b0a305c4e293a8a22747a44185089869600540458185040e446282dd1db27960c0a80bcd390b3d3dde3e383f110993cb688988309d2f221ca5f4e958dda416a73fc40f081a005a72dd43117f1382e91692789b8f1c2c38481e5095e01ba684c83117f933863358ba8996b2e5c3358ba2995b061c8f64cab8806005a64ec06f0cb60b0ca42408990fe06748f88460810f1ec45f94085810a02240438016992f0ec4201846298bb069430c8a0e95ab430ca2b8c2a957b21fc650846094072fe4aab8bfa93fb327c55046fb96d20b645a845bb869240822dccc1f169616e45c6882116c60b6440d8b8f216e20745c385bb2a764c5a2dcd6212a721bec5c3878f0b711bee2dd8a0316961bec5118cfb101627f45be85f116f61bac39a872712362c545c282d113422cc24fec5df0e66327237dcda310622e143b4873316f616e690c85b916fe1bec60545bb8b762d8c41689fc8b7716ec5c7882513fb2e042c28b7d0e662dec4fe8c968b8721bc34a88628b7716e45bf8a0316962af42dd8a0b191e30dc5508ff90cca03942eb962113fa2e0441493168b772af41b688030b722dfc5018b4b1016177c14785bb16f6170c64b8b7c8b87177c40185b916fe280c5a585850bde2e045c188291a124c5c0728a311c364dea2ddcd0d199e200c2dc8b7f14061cfc3a585f30b762e1458a8b83171a2b5443d8c5d166116ee501873f0e962e1458a8ad521122cc22dcca03169632ac5c08825105a2e3c5b182d9195a170c505880b0b7616e4995937a8b87323c61b8aa10b863fe2656cb4b19562e044168b6305b2209485b8829170e4c7c5c74cab99562d2c2c58cad171e209c4118b631cb62e1a656c58b195619ec656882b170e54445018b4b19f642344058b7d0bbe17ac2f48b7b1706488c5c287410dca2c544c3924305a22cc2656c67b108e162c5018b4b16c62aa479d8a311c361c5c6bd4cab940628348468b7d1016177c2f58c9d96f6325e911953898bb1e6c40f8b81103a2e1c68684e90b0a2df4326809f1e5a2112628c79b19b931360728dc698171cd458a4af1a982350a570c73f16f52b5639f95a917092b4606f8ac58c1e433a538c5851c4d28167d98c830d55280e5a5940d18160cac9c840f1899603c2500cb8f104a2e024fec58b0b0a2dfc2fc8b7c93f7259450e49e3809633e407b8e0b02fa2c024e7c7550c551a9635286a3002d26ce01d803d1c562a5a4d6c84b0522213a4acc36519c121862f486bc8cf32d8461c8b508a5f0d8c676450f959e2c0c78f8ae288e30b143fe44258836005a135d1ef166d06beaa08bae808f14bc2d64041811e109201bc34b060100d63be8830805f))) (q (q (ReplayFast.packedGroup 6 0x4d404240d5a3b60354180508383ae4e7a484c5830bca242484650438e5a2fda6a6c15708c5349e2c185e519cd25ee2f2858312f64232690c1a50c321b62677c5ff1a4d31365f9904316820f0417f8c0703c657ba4e2c8030bde167a435c069260109ce298846108be055c139806e849b16dc35986671a9a4b0a077c2ab17e617a44358613175e03bc5058d17191e283412685b725b61acc4e280ff1682206c5fb92c30aca3f849da8fc2938b2c941558cee81df21ac1558bf301de03fcaf740ef968221ac1558bf30bd240ac59285b70d66184c126881b25862fdc4058c4d16b60cac96d89c501de3484821c2d31fc320845b94d21980e3fc45f590bb0f2a075c38484a1010927165fb8d2116e60b4c7f88fe0849b21ac3098baf05562fcc2f485b708522fd48218825179a271433389a7141a421c40580e5065631345ad8d2b1a4209345a050438d6621ac3098bf50b6e4b6c5d782ab17e617a42148bf72586222429b880b065631345ad9043133228744e3859f106a218406182ef071606345a08dcf060e118407f82cd85320b32821cc8f1a2e375c38c8564989b0aac5f9833706622c9407f8b408a6f17a45058537191e26b20a3c14710c121ae5ce82ab0e662fca155c2ab173a420c5d7805f179a21ac2ef86090c362efc5ec84bf10be199c4d38d65192a272c8218ed490d721ac4528b5a90d731345fb886b2106017c5e68baf05562e7418491cb10f221dc5c4923917b235cc42b8bbf1462386ca9a88212725472e6268bf710d6420c5d7805f179a161440c832b06d60d8c1b48b25171207e49f64c4d9be221ae8e5908300be2f341558b9d189a269c4358bbf097e228c42f945317ed21ae6b08b411abe54d41ab836916b64afc168886aa397420c5d782ab173a17b42f18bd9177e235c6b08b4123964afa626cc952106017c5e68baf17ea161457f8abf14ee4d42435ca77157e2bfc1558b9d21062ebc02f8bcd17ea2d6c4358bd917122c9496e8b4106c60ccc0fc8a8b0bda31340328999186e209c9c94c4da106017c5e68baf15fe2afc53b80c30906313408e52dd866617b42c283a305a235c48f48f3714460324063899d12360f5437690e690d70aac5ce886b23261cdc5924e3781ee0d5c5458e37267a4b729a8c4830b3d35ce33d8d731f654afe5c48bf72106017c5e68baf17ea16141558d711446386c6b2871f16b60d5c9a883d7064640840728bbf0cf64afa9a8cbf517122fdc8418baf00be2f342c28d711446386c38f8b5b143a323c7eb884f177e199467c510781ba19142d7508385563cac6c94d4d904a2f3253ac0df26a1248e6a68a308fdb162c53a424d849a2dca155d2b9055513e6491828285572b7459282ab171241145ad954107c20f8c8839551104a2f34592833327be0db457f8abf14ee1bd47fe8b4107460b443f68d711e6e288c50e81c50396071c6818f6912ca2ebc2c29083018e246c37695791136239c74084f9241d55068838b25208a2d6c0fc954117115546592904516b607e45c49107247255066348ffd168131a66349108987718b4315814108da30ea9efd04527bd514e8e58bd8a7bf4e4c49b8ccf27be441e8838bbf28a635845a05453a20e2efca2982d114d22d6aa29cbf52a8221dc5ec886517ee207c5e6866b220e2efca9a8b2517120ce45348bf716b648e4a298e1d189555068838cbf177d441e8838bf4a7db2d0416891a127da24da883cffd220e2d029f6c4e91fc1441e2db8b890c3a399482294b7220e2c945ad923917ee4b0c0fc93ed109d54c62de884e938b2ebc5e68bf515fe2afc53b8c9509062712729ce531ae1544606f91869efb3df45ef547586d6017c40a861118e5515e59883e5168d4ace5aa92b316a14ffe647894e85fb056413a82fd079508261508208a6270da46af52e5843e364a970c2d123870ce48e151e9a3d235c2957c3ef20e14a161d18b349fff25747ff5273ab26364a935c0c3088149563978b94a3ef19a4315513d89fe495288fc2d3123943ee3288ca0a1a74b94942502d87b24572670cce1174d409e5e485851755401e58e8585163121d603680690cb6523210fc875101e185410f4ff3858e377210fc875101e204440e8821103e206c10f861b06c60da4304861d06ae40b4a3a8d85200e009c5978b491fe62d8a803c81b21a53fce5b68b6b16e219ac3728fb48e871d0c5884fe5811a022c3ec4f9597020f7c5b54e019f662cda060c0c10109366e8038b3c9aa7103c2314a478e522e5207ccb7905a62d1a021c0f900851d1e168958e8d4f0fbc989455ba27a2f22273c82525c1087e43a880f0d4e156c3cd870b10ea204410f836909cd1a9e2ad879b0e1609bc38488750c1a33d442294571022087c22781e727760084957455b8f3621d4407861b2c6d142615182970fe9139eb1b84e70e150ade0d2888708cd09c6160840d08c907061388b0f06620cec7c08f7f06561d1c58e81c11626009c20590fb163e17a47ca824d8b16199c4e88e63144628746b289651dee354c31641c18e8e2c741388b1f1f023dfc19583ff20422c6c2f486670b1607044108b290496269c7f28ef68497333c4b488350c5a0e2c091838883830cac7bf8f8107fe0adc1388b1f20422c6c2f48747163a092c284824d0382156a284cf811efe0ffc3a390b304e22c3c195850927fd092e14e824b0ab7) (ReplayFast.packedGroup 6 0x2d928cac4290b0a0b945298adb106a20c46d1878716e221740a481430b3e26644b2913510462de433d866b16d246545b64e9788160d3422f413b859215ec77e87fd0f221e6c3d18cc90f563a5c0d1855920f6118c152813aa3db317c1df945ea39742345068ccf12f6147441851c98926008c459918321a2213285dc7c721753b961f48ee4a1770f9c426500d910220627a0c67702d21af2776cc9509060192556c3530cfb181c4f142fb9e824c9a156c0dd19aa1c2425784a705f601ba062c67d055a03120bacfb901fb4034a2c40fb8bf2488a062cbf301f62fec40d8bf910462fb43b68825179e03f453d8ac316062ec42c28831144a28744f68965018a25f43d79532818b2fcc07d8bfb10362fe44118bed0eda20944188a2513da288c70d899d17622f3c07e836d14f62b0c5818c070f5e1cbc392873109c62ab4a998b270c4e08dc11f823d018a05d40b9933721763bb41958347171636445ae40c589fa14042c28c2b227a25b444b80c5228b12642d1467d97e603ec5fd881b17f2208c5f6876d104a2f3c07e8a7b15862c0c5e0858b1062288c5128a1d13da1ebc37584e3155a54cc48d8fc70a0208fc11e82e10cfa30b26bcc2d91136225c74083eb239103ee6038bf3228a03ec5d8884701fa0db453d8ac317e62c0c3da872f173e35e440e882917f22f3c2c28e5b1dda2d0c8e582d30732288c5138da12aae384c48d8b5d0cfe0f5c37686ef069a430c191889701ca432a776c359247535e65f987b501fa2fb43758d79247633741ac83470ed22e2c5ae8eed20ae0b645188bf91236207c2c28bce9af32fb43758bf30f6a03f41b68a7b15862c0c5a182d31af22fe4979876d0732288c5128a1d18b2246c4f68c8f047e22bc5569403289e14fc8614d7985a6207c5e7858512363fbc51886651b1219ec7428bc1171617fc4358d790201472e40e936517f103ee5f980fb25e91c36867864d01ba437466a8e0b05f70f6c06940fb81f6472c5e040fb85f62fb44148bcf103a2fe407e836d17e6301c256870d238a1cc45178b27199e078c9b24043808603ec06042fb908e472c5e082fb256e182cae151cb8bf2570a17dcbf30e9e378c5178c07095a34c4a41870d247a16cc8e582fb2175472e667874f01fa0db45a192f305a6207c5e7858b09d1420e30785af21ba034a07ecbf301fa2dd44158bed105a2f3c4138bfb178239ec517882117f2333c73040fd81fa0ab65f992f50bf2488c60240fd96ea20b45e7882b17da209c5fd882117f22fcc5d88e610b0a288c5128a1d1c2e27b46478e7b178230146f18f850cca19ac5ed80fd16ba4bd44158bed104e2fec2ff85d50dd612dc48c830f1a0103f64108bf910562fb43b6882717f61ec43978b9f0bfe175c2ea95330e6203f426684cb045e2c9c156908301c530ee0148c3a8f030e5c3c051a78e4a469a8b1c5e122c5471e014963aa1771cb485d514f8e5a57ca899c3392c6135ee1848d7a947f087c51f50f180424a62271c6eb09c519be2f0866e9bef56e4ad241338bc237da06cc64d2c5d021606c8084826304cc04240fb82620212071c0fb0109033e067808481a7034c04240d181a2021205ec0bd010902960528084803f007c0714139803e04e200ec01d02713d9e2dd80f71072106c20c8f6723b6081cb0080849f93133430385da9da713a45f54c25831a1b624c1c72d2bdd12c606e864f095a16d222ac04b18490b3e4148eb9027a1e643ca878f0ed21d3c96191cb25564c644c18e3d059e2d145e88bb317862ff4a8c867b187228c46b28a091742185c0318d3b171a2d7c54480e503423b4a167c2ab0c360dac46b9545034243c4167804b1f9207143868487226612c45da8455171d44ce3da914f18662874647884d07ca19e46fc4fc99f921ed4899914f97022dfc33d8e48a26730cc5118a1d1ed2323c702867916a53f265b08b8f05a20cb472942cfa3da022c16793d124f538f63b4878f0f2a3ae409e88292586472c955874f2632473c4c1c2ab13062e9c5d48ba50cce2b7473c49838556260c56e914f2032199c92a4dd197a22f743338bc293070aac4c188311ba1260e15589831ba32b749a84983944635946e882ab1c7a3f246c28a23133a44cc2cf80290b3a289c4e68a1d12ca359437a86b92b7a389482292dd17262ccc5ca85c70b1e3fec3e993010c5a55a44c14e3d944635947e48e3d05553f2656e95d69c7b289c4e68a230dea389456e8d65133a4b745a68c171726471c5998a5b154638f41688e3320463fec7e44dd186ce330440a85df055637445d98f1d26a1374678e8dd0a66b323c8e25319aa6a472a955cf2b239537469558bf7179a2e745df8dd111454aae7ba92ab106228745138c8f139a1ae42b48e2d17454aae7ba8bc7172e2ee49558bdea5b7212c9ed9334a3974c648e592b925b5443e0d1910ea73f55dc5fe5393a8ae2cb28e5c78f0f2a4b0c4118769105654749f891cb1ebe20cc50e87b527fd4b7696e8b7e88ab115461951c7982e39e49a892a3238e26644ce8d17144630cc8a3535197a22f745e194ab17414cf60c6843ea5bb2e0496e8b7ca633411496d4d4990da3522980cf2d14c22e5296ecb830cce471a8a6cb5117862da458d914d16fd4b6e3c78d92a58755243c78ffd1b254afe7d993ae859b119c1668460a3974c6470e93e2a1771cc491d8b26826b)) (q (ReplayFast.packedGroup 6 0x365c36b4ebf90e2511a61dd2ab2329156e3fa892f0fb112568c591cc8367201c57b8a6f156e2a043ed882f1e4a06cc2ad8ec9092a46e4a7d836b23262e1493d836f10d2480402f9027156a3bfc6e488571c6e28bc6b08eed0bc248c22adc1b306ae0dbc02f8c3b1d7e156c97c8c931e513afe0d98a81237241b261dc35703662a0443491932601156e4178ab529ee555c3328cf90ab51256223882f2b463c945408ec91dbe07e41b48363092a2e1471b955518762ad44129263204e366261dcb85105e3b24a128c68892b20bcad18c3b105e568c1b7805f204e12545dd95351d7d30ee1b58ebe892b46540d98be1150220bc25f849513b6340455a8ebf10d2464a24acf25092a48041b7835706c64bd224ad19515ee29bc55b8a810fb620bc2cb85e300be3bb477f41b39e4a2f843bc877b15ee2adc41785df0c36182430a861d24f648c4900805f232a4bc42c184bf1dfe431424a8d63134e26ac0558c9512d2277c76a862b18761d440d98722a6034c04540530f8ea218aa76fc82f2b462a0476f8ab5260321a4a964edf905e568c540906d1dbd4bd6aaa89869dbf07bc223882f1d9207e4ad1836f24023c9476f8af714de2adc5f08b85284a29947098a31145e0e9c6af8e1b1c2e587cafd9230a5e319c47d1882515694b8e163922c88a70b6c22952dd8a5215f2961c4d725571cfcad7527ba4f62f5294cd28b17c21e2461f528b8ef61dcca10527f8b6e19c493d92b49dbf3b7c8e695a2a4f71dcc5eb523d8c3245b2276c68509d948c65de877317753b7e76f906d25e1125660b8d851936247424a8929218948065d68773175546565cd8773173143167d194c4a0db553c75f500d880e102400b4fd9a4fe16ea76fc32b1dbe2ca47ec8b8c9dbf0cac2238edf170a3f6619f95a31e533c7475f4edf888e0cac3b98b87067e568c78e8fd89c6f4ec459e4db5910e0ef4230845f03460b1c0374d6ba81a218a6a9c66b13f905fe6a9817f0039354e05f817f027133960ce8d5299bf0fb49bc940c997f180c6114c9186620b4482c4ae999223eca4dbc68107d2213a4acc1a5110e256224bcf37038a340a0f3c1bd03cd05263418ce480f301e40a487db1b6a2ba20a4c1491dbe017c5b58b6714a62b6c54d8b73043e32fc5bb90450462553c5bc8aa9115228bc6b08eed1ad657620a4c14926350d463048e3685f7178c4db414982920becaa28b6c85f73b7c02f8b6b16ce087c5bb814900f22d8c5b285ed05f6337c4348b790cd6125c4cc8c95133a323c4e48a23109e403435e42fb96ca3b7c02f8b6b043e2ddc0a4807927c2288c6b28a5d06ae357c5b4414980f22d8c76f8b6700be2dac2c2814916920bec5978e55065a0d445b9821f16ee3d7c99d8f291e6d4036216883485f74c6c8068b7905f62d92806c07916c640345b68b651dbe2d9c2f68b4900be2dac335946910ae2dcc518899d092d4036a9f932880f3235c03c8b6c9e531bac0e28d5516e13b7e7958b132b36411476f4f27a96a34c276fcf2b16264cbc7958b131dbe498cacd4edf9dbe2cbc2978f2b26513b7e10f8b771e562c4c5a481f91dbe220c39b8c8516c93b9630a8e729dbf2d245b190b718d1386637385b09bdf199c6f78a5c82932dbc0a48f2b27e5368e3388a3120da3b9445f414980be3c9c5bc8b6716d616145b786e31dbe2d8c6d18e191e522db43358fb502913ca6a9f93f29c33368c3048edf16920d5c70c880f1e3a54d44408e369b472dbc5b4872916ca18746d188a51691368e5b78b6700be2dac7938b790e522d9430e867b1dbe2d8c2c286e31ade3ed459783631e522ddc6d193f49e532de45b78a5315b638648d3900d16d93c9ea838b6f04624b8a76fcb6f2a422dbcaa792e280f30da463e8b7308ee2d9c02f8b6b00f22de480592b916d252ac5b2407996d60da435987b50cd638c44258b65146228bc7148f27133a333c4b495d910f201e45bb4db586d636d47038da29b6b2ddc76f8a231b693b7e7468b6b2a7e3b7c5b64db5a7c220c46da81e31cd1368e5bc953f16da3a345b5821f1b4628c476fcd652a6a2da452e8add16c93a361b5836f00bd3976acf805e9b4719ac96d4991834a397229ac547050a22fa241c839197a081476f41499ac22cba03cca530b0a167c41a81490b3a20c428e8adb04ce22cc1e788e3153618b431580a908da04b403c81631cc21af424189c8892f165c2c2859f14a62b6c10f8b77092e2d941ea85351ac2530a29ac585134e3594667896913963ba441a88310c5a1af413380a902c64a2a24bc6b30b0a087c5bb84d716da1f6c5298adb092e266464a899d12ca27245118ee90c561ae441a88310a2e14d413390c4892f087c2c28b6d0b3a135c3ed8497132228745138965139a18ac35c95bd08da14d4576c4991e5215aa4c8cb6f16ee16149004497843e2ddc2c28b6d0b3a01942cb84d70fb6294c56d91951f0e12445b184971b46124c8b588b311c60f3c03c8969139228bc91882311fa62de203cc5850c5a18ac987812d00f2141224bcb670b0a1f6c5118a1d144e26746b28965139a01942ce8487092a125c5b28cbf0c5a18ac054814115da2db4ab286b9025a14d42b5899111d12bb691a8aed1d1a2da265fccbf16da48d430b8b691d4a19ec5bc4cbf8cd6199c5bc8b6910d232fa8cacb6700be2dac2c29195144626742ce84952a9e) (q (ReplayFast.packedGroup 6 0x3d2c45a4045905e02b4ad1804503663cac0264045808a4fdc4178115156a02b4ad181b30ee62bec15391950c3a2a04792899b2402017c77f8585028e0f946e48e3706c6358440c923111023ecc8d3927a828f20bc05695a3054e465430e88a51d91045641780ad2b460a9c8ca8231150102b68e68283105e045455a82a7232a01149fb8f251336409c54087c924f6051c2ef85ef0bd2480491888ad083a24841af8e37015a4f2476440ad9ae2288c1d1833505a24c5448d8f37015a1c9c13280cd15ee3f6a490c2bf0116012c77882012966485a20ec6a5243646b20a3c921028e01149fb882f022a2ad44128eff0f9249ec6d98e3706be0a9c8ca804b150210749e4841521a64dcc2b88a2309e6359425b84cd253a48c220ec04527ee20bc08a8ab5104a3bfc3e4927b1b6638dc1af8147054e465402594d515023c944cd90271d92107460e841706e6005c91885711a8b13342794921828e01149fb882f022a2ad46d98e37054e465454089211d9230745068ccf218924861af804b2792590cadb8017064615c49c684c909e5051e02293f7105e045455a87c924f636cc15391951e4a184c30392012462051c6c5882720d91f2615391950c3220bc08a8ab515020a9c8ca886f0af63aeca0687690fe61f3c33ed1e7002d0a0e4178115156a01149fb82a7232a2a043b483a7106a288c5148cfb1156473433e880b0bbe0a0c2bd886f1d764bd4a0682a9267a1b7a141c04527ee20bc1d38835144633ec33e880b0bbe1c9c54082a7232a47341068a2911563da409e8055100e1f6c93d8c01213606440259201050622b449088ff0d9e38dc3e483531d92381498a81d3018606a4a59916e8f93012c8c389e30186571a367c35f2a2119f63938a81054e4654417804527ee045455a8825074e20d48e68a27139a0cac19a88091d924f248dc927b03221af43328fa3247e03dc7e490d2896b0fa47a44115808a4fdc08a8a0b191e42ec50989df141a27a4792899b204e1c9c5f08af703de1dec5328f131d0a0fa425a88b3253239f4487853f28d6340225ac04527ee46bc08ad1cd0f92480433e804527ee3c94417811506a60d7c7648e371b9207ae2cc9314822b1f2415391951502480433e85ef24f615ec2ef804b09ea17949188f71099612d4036806b0ed2211c85e80f11c6e045408e811f1b6e1b3c65e81ea822b1f24900867d0bca48c42ef804527ee20bc07b93a51d9103c626584cd0096177c078811d023e03440cd81d51a8a04528dcc2a7232a01149fb8a81105e0cac19a833b1d9230ec71b467d808a4fdc3e49201054e4654540882f101630748e6832b06763b2471b8c3b24f610ac33e92309877012cb21857b0c323dc427a847f01a24e3408e47c9808a4fdc15391951502473461d880b06560cec71b86130f9130ee40485df0e4e07bc57b8be10e6a47344238807054e4654022882f1876223460091b923e70d4c4f151b98ef6211c02293f7054e46544cd902715021da44178ec9284a24b48c58a37113222ac49091b90ab60aa48cb843d24b238da8dcc2a7232a01149fb8a810fb61da413e82bf0a120ad4778919706be38da85ec5df0fe61ff42798fe50aae0a6c08a4c3b9012177c3938c3b23993936349921a8fab1a5c3ea4c3b854e4654540857b17c2011402584f5093e12a461d92f9217a0d4c72680dd01a601bc10182c51de142f602292f903de50947094e4d95020a9c8ca8f71009615ec423804527ee26a40c681a112c601bca1295ab2792155c3ec4c3b81be0d7cad992748f931f2402580df248a56cc8c3922d27a90a9e41784d7054e4aacad1498f87d2534a24ac34922c9111e8f98834854f1ca40d941478ce2199c9324045905e0114ad181b31502553c3949194809b1cac2234045ab6230ec93d882f092a2ad43938be1009a282c6478f130cee3fdc61b8a0d199e47340a39231204e2a0402288611c6e4db4aaa8ec91e9e4694945404d892a1c9ca7b8a81239a0b240a39231105e2ad461d927b131e3b2485e845b0c0e2904022804b06ca426c047808b009a5554115920100fe265c15381ed2482387c1f7906d071222b405f8e1581a60472456c4cb093e22b24c7d1cd028e48c454088618c0e012c9e48e15033233e47aa8016861f0c3c4c34147987620bc24a8ab524fe49ec2f484d71336409c54087db239a1c9c1648be115ee53dc3bd8f131ed628d419589cd217a39341c581471492218444c818d131e11742b58533201939364178c3b0e4e125455a927f17c2393478950bd808a4db224acc3b24f63c944cd902715021da4417882510e23bfc85e92310bd2199c1b9880b239a125419582c90aba15c435c8e7f13924f1c22f43738cce0dca85eca8110e21da424a8a81217a533c2b891ada35a005a85ecc3b24f62a044388769251215742a78e7f217a48c48dc86a4a17b19942db85e90d521ae40be89cb139233ec667880b106a0cac85e5289950221c49784373941a282c50a8ccf1a2e273441a826712d217a42c585cb028e2184a4789870c5a059405888b306e64a22980c88705924bd28cdd22d23354bd62bd87fca5e31da424a4c3b9502221c3b48495150215ec61d51b9858246e2931d22d1e4546e63e887f4a32715cc75f518b874e384a862c82726e541b65b8877316dd409e3c3877917c13dae2f48f6a9e53162c79c85c69dbf) (ReplayFast.packedGroup 6 0x2b3c1648097013621c490b8e970cca0e2c2188834a44f025456790b181fe4652738c32b012a2b3c9138ad706620cd45698adf034a42c4164888712b24c641eb838b077a0f041d78579160e3afc5858e710dba19940c495052b2a109a738c5311ce2384a75fc579110e09c4207940d002e1b742988ebea1632bfc04a8acf01fe42c294cc7a5298d306e439840b183635aa913d1190656448c569833b15be025456791b18592221c94c5123812a2b3c89191b123ab48ec57b5123812a2b3c61d91198e5a2bfa87cc0df1cb2077c93a5089888645b282dc3c125a937d68918ae69afb33e46be8cbe812b025487c4cd7942a2734a47490b868a485ca0681a52549025604a8b07043e242a0bec61520c237d40be922692c319948304095812a242e3988afe84330e8cab34095812a2b7caa79326812b02541958f1d264d02568ea8ad3041a0254ab3947707160e4c1eb8adb01762b5c1f28139904e2c2a05dcdd3006e446466b81bd040e422405d829d071220b40a68138812b47545698099012a257c4ad89611216323c4e687370e562b8c57b8e8326363a94585905b1986071456b81f90431416e038807300a201d40278053041a355461f905b125a2b5a82dc34b20b6330a8eac3a306724754ab353278e6e2b8a51eca3d2acd4a7e2f785f30bd22b9c94f8ae2a637177ca478af2a53f4a7c575403380661af298cc35b056d4bc65ef85ef176940b624b902ca0372fa424b932a9e4f0b0c0374cff80de48b467f4497a036125c4408f26892f125c996901b892e399430a861d0c12406c5d152bb9a0e1e7c9e05299a48a4964806528b8e7e2e8a944c4870b6949fe3078603282d49ee34b8016a4cb045c08d8619151549660d282b70fcf15cc49787fb127201743f352458592221c4c852318dc62eea584c603161130b65618a7b1859486e3e787f2a42f0d3c20594cf10c61f3ca1952018fb656928f3c72d179946f62578ddca3733cac56751b18e7e2b8a8d6c727284146563998ae2a1631d14571446f88de42c28b7c2c1110e069415b846500ba4a028adc06d00d2198287fc839149a4082870c2ed1389158e2b186690d71434e4b78498a18b333c7a750bd901a505285ac845237a038466a50798cda5592836c2df123140b68218bfaa04f180c3ea4fe9975e3cd45d64f65a57207d275bc575095613d246bcf65174907d67fe852111ae0aac822882b03e91486410852098cf1cc41554af59daa178424386b918ce1592490ca35139a28c46b2899d1daa178466c90ff1ff6408c8708f9e8a433ff403c90b5004d125e7938497168e3ff475b44979d6e125caa78b8e892f087c5fe8fe91d6e135c24b8af505a214844904497843e2ff48228b6105a2125a80dcbdf204e2e8c5ef8bf720362ed2813c21f17fa1f6c5da8bc50bce2c2c5418acb00be2f4c52e8eed134d409606f8c6483970ccc98a8d7107460b4479b80c91446071c0e5899d1ed2246c1ea86ed2af13d8e06985ae9e9323bc0ca4caf8cf6555a642c06d0a624eea490d54f0c3a3a945c789211ffa2d1a490cea5065a0e8c4908f631aa924861d1907917e1125e1d1832d092d235e15588d70b2e248456e805f1081235e46b8bb319da0dac95e48d7990a3d2446b8f27035e4114812852f19da0dac6578b59170e500459f9573164532be676836b0556235c82294e51e4e06bc813950d07ca32bc9fd50278a5e4072812c2ab035e41145a78bad16fa1db4804c3e528813d263748ba8990b3c9c15581af0d661ba402f8bb3174e2eb43b6912c92433c9c26b85851e9219ac64289212575401e1688ff09e933c9c7a48921a08a0aac30e8e65257224827a4cffd1e4e3d242c281af208a135c8128bdd168a235c168939f2a7621327a4c1af208a2f5c5f788d7170e500470983a31ffa2cfa642c1af1ffa2d1490e912c8a77083429d46e9990a11dc4474111895a331c08886e89e4f2fdca878add22b52a464138078945725b424c468f8aca4f9c4d3451f97262f0c5d28a2b17751226244851e835f0aaca89868f1e4e219440791cf1522209430486150c3a06bc7a4468f85561ebc347836f06d6550a347c2ab2a2620948038d190f5e1a3c1b590091e3a2e6a804c2ab2a2620948038d190d1e473c5489535035d401e15595130f5e473c548882506c635841b78815035e18745cd4fdb8b0a13a27a4cf49173906be3d781af179652ac5de4d0f8c1a343a7a4c7af17353c9e5fa87af17dd3c2e58e8bcd1dff1d245ca4ec98752411c8a54ec387820b3417f4e37936e22fc868913a98cb0c0c0f28c65060128063338671140113c6256861109ea13c42a68f26950312fc5bd43c9879220366a083c715010f264068cd501c20f248d8480d8e12203407084af0f4e01ba406c5af0b6612bc2568fed16f60c044228305101a078c5c5874b16292a066a081e515020c1255ac4a70e1d2a066a081e50cae33542d5870e8abf19a42af86b893374414588468faa861cb43b686eb0e62401c593872f0d1e4022490d4e512420f94a864921a6e251043b69542890734dc24148a585a20f947618c3290331804a7341f580f24fc499981cd269e07d2293c06f245a1b5c29385ac8f930a949b54773833a005a20ecd9f0afd0a9e39b8b1a85071cbc15541b3a3ba364a0a3c1f9205904563008f0a81fb073459840ad81fa398a026ca231462))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1941778834800700fc01e8139155e162c01d867b0ba226ac4ef8d011aca28c44d38969199e01dc0038005000628e47168abf043e2b1c315862d07f220c441a87890f0e050c00743f982722abc2c5803b007e19ec2e88d65146226ac4ef8e2d157e087c563803d1a02269c4b48ccf14720c760278831106a18ac31682670a2e050c8b042198cf6199c24b91cf156504e609c8ac304322acc2f48825159600fc01d86710b9e00f418e43718e662a8a10cc1391586209456585b7007a00fc10c8aa70bca363c18ec9ab13be34044148aba843304e4561873315461ad43938ab684171cb4561413980be04e4306863904162afc392872f156e43a4551420ba6f6017a09cc05f104a2b2c5598671027235945188e2d157e18543ad8a971ce635d454f4139904a2b2c559867100be00ec01f85d10b9e200c2f38aa30eb62a5c09c836919d904e6565803d00762a7c6b783e50639026e16d9236813318b41b8884e812f2d3c2f28b50812b148c5c985f1174901d67cb8b3a80e71c246034071979a087c5e74053930a1412028c0351731013e0278b03012a2b3c1b58051231a2bca028c05115d6013c581807100be2bbc0298b0b0cf62b9c04a8acf012e026c2f08de51bde272c571899d1aca18740258ed508a21592029c07115ce013c581805f15de0254567836b00a22bac04b809b239e2bcc88a85e11bca37bc4e58ae30a1e359430e8c9310da21a40294071809e2c0c04a91b880a7249c26a4051809e2c0c04a9535159d013e03a807300e2014c0278051235a446410c8ad707f20254567809902722b9c2848adf04161da43cd879d1a0e2c1c51e87bd07462b6c56981e301c24d02105ccd715f60864813820b1615409e2848adf012a2b3c8139624841721bc105450999ae2bec10c8887244e082e28491370415489e09c8ae72576335a6d3ca0d1416333c64788331b4e213257bc79b194251ba09cccd7012a2b3c57d821907f204e440585f115c647cc57b502795f607b410c8ad7204e0f94a25895ea3e70b2477e91d58546116a09cccd7012a2b3c57d81ed04322b5c1fc8a0b186e04e456f82c9110e34b48ea8e3b15b60ec4a4251d599ae0254567813915be221c1648a0d199e2c2c40d8b07106a0e2ca424139942e22ac5058c3715f607b410c8ad707f23b14813813899cb078c72c4cd795e6335c6728ae715d61ccc07d8ae2a32b17e42568a4499af0fe42f78cd7213544de0de870aa24715cc49c86d6a16356fc9314afb95f64652851c64b2271409e10c8ad707f2026404b83e508791c36307870c99cb17a489b4aff8af63aeca068efd26020b243e78017033a339402e86dc95f72bfc57bd11915be086456b83f915ee2c1c8138b0b07ca51dc4ad8c8f125a207457d502795be446457b881b160d2bde813895f12ba256c70d8ccf191e2bdc5858827121a2b6a57bc72715ee086456b8095159e0f94496884d15f61c6c3c791092c49409e10c8ad707f2026404b843d1e7a0f9409cc13915b53bc60f182fe9ab71c5c48d4aff8e5a2bfc04a8acf09170b24245413ba60204ec470c7a11941122e1b28ef08433238456f848b15a60fe46ad880b142e22acab3838d15b608644108b069ab70254567902715d617ac571804b0bca2b9c2ef90b10e4e1cb457b8d5b15fd409e85888e115be0fe404a8acf01ee409c65e86650d2a1a4c5858017250e0f5c8519476a163238404a8acf15e642c42ef85f30bd22b8c8f98aeaa163238456f83f9012a2b3c04c80971016448c50b911511562bac21e8c7787ae48fa470c8e115d631dc8588af3226f4454891c3f9226d42c604a8acf216246541a6872d23aa2bfc58382c9110e34b498092272bc93c0e0d2834d0c32317402589a92b0e03cc75b806f02b2056cb1e80170ade3d546904c7791c22bac8588095159e177c63b85e50bd62bcc5738ae30962561c70548e1a2462bcc63b8095159e0d342458ad311c22c1c94f8f0315b523868918af307f2202c50a88e122314a7e1fc90f4a24747545839123244f42c42458ad3012a2b3c1eb83ff0816403456d8b0b21b21cb45178aff14ca0b24443892f0f1e2bea8ead0b1012a2b3c396873315fe2b8c3cd9300a247025491f8acea1630144029807100e601d402791ac98ef025456785e90be617bc5758ae315ce03dc91f8c7720c237d62aa900c91c3273404b809b11c24c64360448b812a2b3c24590b115bd122e04a8acf068e37d48918af307f2475404c80970136285450b89cd11561b04ab3843d07160f5c24a85bb15ce2bac6f2848aa3ab37d41fc880aa22b199c245c671091539c61a3923a9beb02545678df515d617a42f28af321f22b9a6fac5df012a2b3c1a3848315e64a7c2f989e315c50fe61fc8adf06762b4c1958095159e1c9c8ea495783c6416a1fcd119244e2b4c1988ad707f22c1c43e8095159e0b243998ae327921c9c57b881d0f361ff42ad857719423a5a470c81b161619ac40f8aee87f3489c569833115ae39c4579832b25aa2c2c1fc867115d63c0c56d83991be90fe67388af3244e2b4c1988ad725aa2c2c98c809701361b047388af306622b5c214832b00e601c44e589c9138e359486c8c8f15b6213c4258f0307f22bac4ab85e911c21c6488a5319812a2b3c2f485f315d621845714df5812e026c41a8a27139a1b0c35f85e90bde19946fa52d5812a) (ReplayFast.packedGroup 6 0xc0278c2a9547000c0278e80917f013c00188be9143000c02788a09173000c02788b880fb000c027807c913f013c44f48bb809e22ea02dc04f00b522de02788b69133013c44c48b3809e22ca54fc0031f3d0e1e02783869127000c44948b5809e000c45a497d8006013c4be4a9b809e30ba54bc0d3018128065c18a0116fd2a4e0138078951f193c9e1485589da395c42a4a3d897e178c6b14a398ab21ac24f1cb3716362dfc5e192e116a126ce5998ba1162e2dec9708b4c935f2cf45ab9555170a2c848e18be6935756848328b2092772f945d886e30b0a24ea4b0d22d22d124ee5ba8b8b164e17145ae4927a74e2dd2445cbfb16ea2f945ae86e31e7508660d28607043245b2138c87104e1219e0cc80f502351ef66fd806e8a1f52cc08d425b809e000c4a382d9186a2a841f78ff9234a41642a38fbf00fa02cc0578917130e3bbc1c2825b21811356068830088a353ac5df43ed8ab21fca01ec61900790dc62c285ef19450cde39a8b1080771cd401d42198af60fb48b780778d2649ea01ec1a501fe0d6c43f90891d8500ee07f90af01fe00ec1ad82ff03ca00f4a1f403f89d6044c277403da43242ca01dc03b077a03fc1df8ef31a0e42ca01dc0ff2399003e0d2923c800f0b1c67a400380062aac00780070fbd003e561800700062aac01e803f00ee2b2c228800f10462aec375821906361cd45478365059200ec49d89df0e461eb4399872723be1fec79f8aa3156e1e6c2b88e7f2bc900ee54b803d00760c6416c84d486370d3c20590208433000c5558219151e0cdc19e8a971c9e2a4a10cc0031556001c10c8a9706621424549421981ee143c90b400f958601dc565800315562a7c0078335067e2a5c547956d06e1003e561831b15661c9c55b82190f7a2a5c007800315560dc655683708f7b282c61b803d00760c2439987351c562a8c54789a115250c6e54f8ac300062aac03b8acb2ada209c54b8a9b07b20c6c40d8ac6863700ec01e831b126e333c4868a9e8a471a8ca22450f81421a9203bc4510a1e2a5c2918ab300ee0cc419a833715262a7c547850981fe04e4ad84077801e00f43938ab70a1e2a5c01d8077063638ac1f28509152501de01f803d0e4e2adc49d8e9913be285c680880b15761ccc2f7878f00ee2a8a291c50f152e001c01e803b007e148c39987350e4e2a8c5478ab700961ef4433831b1276386c4ef8a311a022aec3c788c30fe5219e1eb83e512b22a7a3deca9706560cc450d8a928a4715ec1b8450f86e2000c55580f70c0e148c6778735151e11540cd850f002d1ad61a98d368a47000c55586071846133439a8a8f06a648fc80689e28a1f1cb439a8abf27922a3a284ca9f0273078c8f64007800e2b0c3938139156d0fe61a384828273001c561813915261cd4ad48a8e841717e48094139800e2b0c09c8acb0e5a2afc437887110ce2acc54f8ac7067635c45118cfb07f104e60038ac300062aac09c8a9f04160cc419e8a97151e1cb455f873310c22a8a228c72d157d082e09c8a9f007a00fc1058abf110e21f45598ac707f2283450990d913be142454d43f9800e2b0c10cc727156e202c84d85df0be62a9c9118aa28273211c0038ac300062aac01e803f02722acc10c820b157e21ec1fc8abb1a021eec4ef8a33109a1cd41eb923f151d082e003820a87f3001c561833b08522b1c44583f9141a43644158a9a87f3001c5618727156e1e3c0018aab1016177c399873511621c2c5518a8f03ae15ec250927101c61f546778016843304e4559803f007a001c561833b0e4e2adc54b89b3126e24ec68689df1a021cb455d8abf0f1e21ec3858ac7038a381209cc03f007a001c561833b0852211c359888d027226cc10c893a827310a442380070d6622341fc8aa70272000c555803d007e34044ef8a3312c23c4a1fcc429108e001c359803f007a2b0c19d888d2136284c10cc9df1a0204e640e8aba801f1cd45474007800e2a3c10c800f000e2a3c1fc8451110604e2228c847151e000c555803d007e1cc455f9547004e01e422885099a0220ac55d445195262a7c5638e4b13b50fe60038a8f043e04e210ccacb10d204e63988abe801f000c6b08aaa800f000ca9a8aaa800700ec01f8139155e162c0018acb000e08648e785d1156635944e5800f10d22afc483873115462b74547400f82722abc2c5803b007e001c10c85d1135e3a640018acb001e2a3c3988737157e08c4551400f90220cac8ee8de113662a4a003c003159604e4557858b007600fc561872d0e661cd43938abf15462a3c55b8007158e0fe4007879f08a2431c2e8929d0bca1994559919b154d11465618727156e1cb455f8139155e000c5658735151e001c56383f9001e1e744d384511526436426ac827153511460f1835f23b10fe62c5803b007e21bc4388ab3153e4a742f486671e52269c6f68a93199e0cac41a838b1de1003e0038ac70e4e2adc39a8a8f0e662a8c3968abf00062b2c00780779a622a9a007c5b70bca363c4d38c95199e379c243871103c62a4c6b890d9153e2a6c8ef82c9080a122c3e794bd132d001e001881b1595001687b81e11a81000e09c8aaf0b1600f401d803f0cf617444d389ab192a333c4ef8d011576000c561872d0e661cd43938abf15462a3c55b878f19ba34c45498aa7000a207456340058bca162c01d803f1bda)) (q (ReplayFast.packedGroup 6 0x1922521c2c5045927ce60785df00de245629484f4914f03740ab89a88d9f21dc2f4880717fe303c2ef88a7163e012c1af80ff0d9e5272453c80717fe037c2ef85b110ee17a44038c0f17fe12b43a08bd490ef201c5ff8c0f0bbe21da43cc04b06be1b3e86b86ce90ef488caf0422b80960d4c1378017040a08ac03784a909ea14a42d6456d81e61152137c04b06a615b40378083093e08ac101938d1c2908ae114826f045515b6254856d09e9041e2f28db2807b2e9c7418bcf01ca03dc5db8d850bca00f44438b81020e2c741a98f71187612dc59c833b1bd9041e7418bcf174e2edc2f28d8501ca15ec30c833f101637b450684b7192a13ac243859c807b3a0c5e78ba701ee2edc072857b0c3221dc5e48879163a00f4a7086d71702199419f9094807b2e9c7418bcf01ee2edc43b8bc910f22c742bd8107067e0cf45c08b39007a456c90c943e820f039430c909512f6199424386df020e13d243cc0f7176e3a0c5e7857b0c320d4c781804b18762e0427a8b390676121c4bd48778dea21dc58e857b0c32012c7b893c909ea4f2c23f8ede90ef3a0c7cd477d8efa0acc5214841933a3594776407190822c74038872b179121060388bc915ba291a038c07117024ae48b780711702220c8d5461ba2de01c45c08879110621b444286e9235501c60388b3910823ff45ca4113a1e2078c64988770226370a038d16f00e2125c4348bcd114e2edc3048e65163a186c5a9886517a244cc1ec8ece914f45bc038849710ca2f441d1861b16a6229c5118f691b5a07144ce91cf178e27cc48a8ba693e745bc038849710ca2f441d1861b16a6229c5118f691b5a07144348f2b1a063c2a453d16f00e2125c4328d7117a105f682286091a762a2c0be8350908345bc038849710d2466230dd16f00e2125c4349177179901c630d8b1d00e22f444f988411ac2357c59c8357114d27ce30d8b1d00e22f44868875b114e2ce2420d16f0852211c0388bd110822f344408bc713e62edc68f8a2f199e28c46b28f75174e36142f08d711d023ff459c49f387ae37e41ab875b1abe2e9c1918bb701ca36a471189a69083186c42048a788522d4c6fc81f918d121de0f18361045208b414b89f31ba6229a30dc8771672324c2ef81e31e562e9c56e8b9500e22f44423842922de299ca9a861b176e36145e3888f1eea12fc6d28d6d1ad235540998d6507ce2f2c3bd8d8e90ef3cac5d3807117a2211c73295350bbe186c5db8d85178e3dd46b88a1d191e339c4d68c4480e3201c0388847085221dca9a8b1d1dfe54d410f81f490ef201c038884110ee2d4c403807122ef411492a4877900e01c43da884722de21dc7ba8bb7245628c47328add1e5635942ef8d851d0145be7c58b950e6e3ad458e51618e5a2f3a89ec08f01161aa2646caa3191a07fa88cc969134d445665094bea1d708f411b8da2a1cf25dc5514f3380b625c2373c1891e651abe35786e6a1a318541b1902492ff25fc28250c7972a199c5cb46638d5a198a861c99b16b5001632b8004a183232c8ca800599aa0012421c0df1a82210c85750b380da4972857c35f252509361268bbea1130e6c6f74d598b6612bc1de44f1847e1722088c11109e125fe4bf8aa68afb4eec6ee8d590af93f1e2578fc6a0df1cdc5c94e1d90ae38748d05065961e2ccc3a48b40a0c752cc08c4c6581be0d242fe8c64a04f2e845ee85f30c4237449c444e589ca4b5a212c419084917662ec80e51ff13fae17e870e9fc71cd458b4fd5a9162d1a2dac6130b69021e0d780868773078c1a383b89f8f1e743884a7395061eec5394fbf97da2cfc1988b589f5f01144184087810e2fb24f2c0f72b4e27927d5c8710816218a7d3c92712313e7e3bd877911653dfe5ed8bc1256e199c4128bce9de742746d14ef18fb60312197cf7f164e0cbc5ae4d4f83ba353a128c191031e09444594eed939a2bd2754c7b50555014e4b48ccf1cc220c441a862d0c561e143c1814308e614f402d80529d0336945ca4e7d913a23a21d0c3a129bd0a9e59b858b1671018e1538b9280270d7403180131ec9395e9348e1b0e3d393e44a88b29c6f291c5e44e2d917e22ca6b9c18d087930b65e1939f17a22e846b98bb281371b8c8f740038006026a027c04f185937ee02791609bdf013c7d749218006248253cc003009e29e26e5c003009e38da0e5c003009e072a026c003009e01326bcc003009e35e26d1c04f000644f229ac04f000614d26c7c04f0006368a4aac003009e255269bc003009e3bb266bc003009e472256ac04f00062b5265bc04f0006439a651c003009e471a617c003009e45da615c003009e32da585c04f20c52c1e027961e9607013c9564afb809e3aa257cc0031f4d2bce0018fd495df000c94d4aeb8006013ca3c48c9809e000c4644ae78006013c8c143fd809e000c1fe4ae3809e000c6e543eb809e000c1f545c98006013c2e44adf8006013c8684adb809e000c57c4ad7809e469a42ec04f10b92b4e0279248959f000c0278fc69597000c7f1456180061582563c00322f12b0e0278e7c915f000c4574abf800641ba3c0c04f00061e0255dc003009e430a55bc04f00063faa559c003009e43aa051c003014506ee001804f03752abe0018faa9557000c0278fbe913b000c44e48978006225a4c0c003009e260244dc003113522560018894954f) (ReplayFast.packedGroup 6 0x212c41589afa9f237ac0f74051946228bc51a899d199e27348f88e2500a119660af853b0b2e19646b64841825e239455346598cb2125c2c2866b28221d1c2f68deb133232544ce89651392288c31686bd106220d40b18267109e26b42168a570ac11d1e5a6885716f51966b1980710b4f125c5178ccf1f5e1d3c41a883104ce28d44e68969146226742c2866b0c5618b428b8143063a37ac5bd8e771ba201e218ecb9914de38946fd415f8a76125c2cb805f00e219ac18e815f0b4e196455c8e7716fe295c56b8b848cb3169c0af853b15ba3d943ed84970b2e017c038866b0b0a135c03c8659144628745138c8f12ca2734425884f135a5044315862d0a8205b43718aa71236239405a812d00ae04fc60786be8cb3057c66945a795ba553c7b2415f8a762b747b287db092e165c02f8071105e19643a385a7110631f42ef815f08b328c4517899d18f234da0afc5df0cd6161442587ad22fa0b1c22c844f243201bc42087691062444c50e80c312ca38240af48419dae1fca3a3c31d0a762b7424b859700be01c4335882f0c3a3ff445489e3108226ba18ec53b15ba3d943ed84970b2e017c038866b0c0a1d1c37a85a71c520cac6b088a9063a26be4159406863b19ac2c28a31145e386c6678969106220d4315862d04ce145c0a18dd3135e295c5989007063926be33583a307ca292c5878c4b063a26bc45b4dd3965a35c45a549af8a02000a3a3c53b15ba3d9424b859700be01c4417954f1ac226bc371866b115216146e8884f2726374c41a8a230e8e246a6e9c3a325fd37465178d11999e334e4158fae8a77334c56e8b1f0a7634445ef823119a53446669954f208a3c7456e8b8316aa0d8c58f92e11675334e68892b111062e5c66995009adb017c0384d5fa3d201c2688d01917b22e5c68888691d6a5402688c597092e357c3048d1116aa34ec1a84d119a222cec9d28b829abf344480c8b3b1706165c60b8bb9010a46fc02f83a314d601c48f48fd71a6e555c06383e907ca0f9c4d3854515f61aaa688d0190b2e017c0388a6b1ac2305c6888d4b9a6e269a688c0852bad33061ce8ab698e319ac7368aa089cf44441aec35d15ba139a420ca31108228d262aca2f12d228c44ce859f028218b2622c9b7135a2a9a478c8f103290d761ae8c70985b17ec7394c0f9a2222fca3948f1917223c249ac555064a179e0c4807e89cf4b241aec35d181e31145fe893509ce179c02f8c2c8bcf139c5d085e726f64b32622c5e709ce2e84622888123ba53c2622c4e7259d241e09880c08bcf241c5af875b06ba24d49af8bb31786139c5d08bdd0bce303c9638b8d17fa017ca5c8d6d1ad201c44d38d6507be0fa41f38a3d12d2272c553862d11ca38bc824490786ba303c49a8bdd171a2ff45e184e717420f944838b291e564d7c6b64c0f89ce4b3c7ab94f2926b54d4594890789ce558a383cadd1ec9139e822835d17fa2d7c30e8add1ffa4ae478e8b29257a2d145c6832b03f23a0c1688bdd1c3a2f4427391070b53341c69845a79ce634147b2435d86ba2b747ef458188820052269cdbb126a3642103c1bd040d0d76a799535104a01c47958bb30b0a2e848e78bdd0bda37445e193891aca272c483950b17e9051e3ce8d4a826f01bc1de815b060102160428581028e0da46604085828e315463f8c55188a051c41786651abe3dd424b8c0f0dd220b41ae881523b658e46e38707010a169c2d4948329ae3c6431b8137011a134a383c35d26de0c0c02e87070b65357e62a8c3d028d31560a38c551cde3dd2660ccc1028d31560a38825092e31541b38f57049a33b4397949098ab20940138d02981f4ad4392824c960724445534147828e357c7ba8869160609361268bd896070d843988c0e86c3357c03881471eea21a462a8fa31c2a199c5ec8e3700ea0d840f18c931ba6177c58187d7133a1cbc863830319da030caea47d78eda1f5a71bca0105ca357c7ba80711c2a199c2c58823160635c43758a1d1232209ca494e159abe3dd40a3886922e62efa6e9ce3d0e152a461c98a9098ab357c03881471eea21a46e9866718a9374e6af81471eea21a4a524d8f818e03247274d5f9d1a20b403c88251cba009a679ccf30ecd340e4168078828f051c5818c45904620a47ba414794023ad47d092b3188a3dd4681882700f24acc16c8a01072601c460783330dd63b1c49b894706fe18940a34d0387b22a42622ceb5181e209424b880f00be184439b9490981f2c7c56c8b1a96072f5c5de8ad98ce2199c24b882500e12a1e20794bc948f28345058e95186e2c0a521ce37267e212c5188d6511461c9c5cc49f397120cd45ad491583920bc2453c0d310ef52cc08e46f981ba1922002c73500091b3e2bb84f48c930d9456c45e986a64e34192400590ee17a458f85df181e201c5ff800521d230c22d5c3df23dd001643b85e9100e2ffc2d5836506a62d5432486cf181e001461846cf90ee17a45c188070d9e28ec9a390b3104a35c45438a1d07ca3a6c64795308c93201c3678a3b10ee17a42d5835316aa0b441b28b8306562ffc60785df248e35045e393470b160e8c6b88f371446246c37c922317a916ae4038c0f00962ffc2ef88a70b5601bc25489148b5721dc2f485ab181e561c61845ab8bbe303c4038bff114e012c43b85e9230e16ac4f9864914860784618464980da))) (q (q (ReplayFast.packedGroup 6 0x14ec2f0808500a2209403885851ae20e8c6af8f29144628745138e41133a35944b289cd031e3b54315862d1bca136cade853d059e15acab4898d11c60eb204ccb51166e48c46e44053806e014441280710b0a165c37a805316a2298c59b8099055621a41188eb5182e2e4c54a8b1b03962dfa04cc053166e00dc5a882d100a22094038858501322dfc6b88a2312361bac4118bbc81331f6c02892b924e5014e11c853b010a0144412807100a628f401481b280a714ec2f086f5006e014441280710b0a014c1558231169a296c54a82d116f635c469b8a23134e27244ce809880a71bd4028882500e214ec02980bb14ae4ae452d40bb8bc2161405d8c95199e25a4862859d1db64264315846d0a0f3ccc24c40bb8bc216144d389c90176167c4ce8a231dd23b6c49e40bb8bc2272435e89a71dee05942b284c30192031c49e8193075223ac05d86ef1129014e2f0858523d23ca46b883a30052014c51180bb134e27244ce84588473014441280710a76292c0d98b3304620aac56e8ee28367178452e94ab1a95026622c891a806f026402883570c3a00dc0d9838b15222dec205886d08c204247d841b394d2026430e80371726177c042830900a2209403885850a76165c0d988351c82288c50e899d1aca445c4b2859d210e163c315851508da059407588db12da1c9424c41b38472014201bca69010a014429d8037047238fc712403781321874534808500a2209429d8597071606cc434886d055638944e59117018600dc216c8271ebd06ce04c861d00a2548c0d9423986ae4b2c15540bb8b0a20d47208a23143a289c4ce8965139a35442cf859d0c5618b42b195bd1c4a02a4236816309322bcc4b588e3079e22fc1d685050f6608e462c4099813201446a4882719863d7a04cc09900a229a4042882500e2161429d883514462874513899d1aca25944e6862d0556389405d8507123202d42d38cc30859169e37a80850a760b5489785e119b23b547fd95bd15e5141e05d86f501320144534882500e220d451389cd0a7602141558e25144635944ce8cc3085a44bc22cc5e10aca33643e98de4885b2cdc57a8b328177026415580bb198638d205dc051104a01c453480850b0a14ec04c8835144e27345118d65133a0aac167956900f210541ab80ba859f48c40afc5e10aca33646f286e30fa502ee19180e5017617846ca40bb906a288c6b28ef71b290266752805180a2026464480510fb6026424b853b02be58cc038866b1cee01e4167834b017634e4172866b08b2213c4d689b71a22272435e848f085a2a8c41a88d10a0d02ee2c28cc30bbe480c172866b1cee01e442789ad136e0f5c05d838b106a289c28389cd119a123c45f40bba4ce02ea283c58514462874513899d12ca27342cf862d1c5e02a406542cf8a76125c0af963300e219ac73b858500a2026416786f50a0e35c41d18a23143a555c4ce8c8f12ca26b44db862b0c5a150455188b912de23a41d691e90cb2168a283c66b1cee01e43ed83091496141c5178a2d1a7234da283c84b08f720ac74942cf8a76057cb1980710132169c5258b3d0a0e124ca43916b1132125c335847b059e1f146224507944626746f585068b4f026429d849702be58cc038866b1cee01e46b883a31446555c415899d208a26ba23dc4970cd6212c167d0450b4d057e2cb8d6d14ae14ec24b85850cd6057c1b682cf191e2594427884b135a46ec315862d0a8204ac1bb8aa7123211ec3778896859f02644cc8a1d106a4f841c587de82bf14ec24b866b0b0a0264184815f1332287441a838b059e2cc43efc34b0602030c80b42cf8a76125c50e8831106a099c4e389990cd6161452b80510fb602647a783571e3a2dec2f683d51a6e1af451781691bdd057e6478965109e057c425416d8cd6323c4b2884f135a3fdc316816d12a9057e4d6862b0c5a05b42a0895480a3026429d849702be021416780510dea1f7c15590450a2d1f7e0af8085092e3aa442540518b2e017c03884971b5e3af402884d70fbe471415547df892e0aac3a3c7251241145e51a89cd1c4a2e4c4908b32859f0b3c18ecf651b250b3e04c834b2476165c02f807102be021429d8ebd15ba01465868051140e4b020afc09902be1824661415faa6a026441787df111e295454940998b2e35b429d8497013228bc66788310cd616144b4862b0a2e20d4133862d028628d44e6831d0dea057c016846d00b625c424c85ed09be3a7a0afc2cf013228c44ce858502be16742ef94e6859f0264518899d145e161418e815f092e14ec2cb882f059e16742ef85ed182e39949898d6113650b3e3ed8497199e20c4335858512d218ac28b883504ce18b40a186f5005a11b402d8971093217b469b40998a76125c3358585063a057c04c884b0e8e167424382cf116254dca0342cf892e500c16787088e8f165c2f68c170e8e41a43da88831739196623685150bda12621d6c0a9028204b204cc4970cd616144cc899d12ca288c418883504ce18b40a1862b0a2e213c42589ad013205b43a8854100f220ac61f431d82be1964b1980712b1a14ec24b866b0b0a10a44f18a31145e28d44ce8ccf12d227344188faf106a18ac31685170e9e050c133831d1bd6296c45d86e312a2246c79d82d10759278e29d84970cd62a8403c89e3133a288c66949e3892e14ec3358aa100f2) (ReplayFast.packedGroup 6 0x36cc5be499b806a0d72447ca15139a1d042478954902318443998b5c86e728344b48ccf1062273c1b9480f8c221c9c5ae474399c6030c80946118e86185430888148e871d0c5a7803516be3c745a6880f10ca2d845a7803516be087c5ad84e716aa017c5368e30901f20443a1cb4f006a2d7c10f8b5b06d62c443a188651f1644123a1cb4f006a2d7c1b58a9b0a422d32308c36b16220da45a58363165a1854407899b16be2a544128aaf111e2ae45ab86110e852ae630a910706d62c446838d3123652abe4128b6111022d6c2d38d02952b0dac5888a951d95266e40f86151be22a541b58f65152a2d6c1b5899a855b0ab42d74a9b89ae087c861461b9ae234a430d4a95843e2d7c01a8b4f1e562c4430a8b53149e39cc1b7880f1d4a2d2c195836311022d845968a6d1ba6288c50e8f69191e259430d8a95039e2d5a54ac1c51aaa501a30dc3a31e6e3e4c17c880305aa18b431595570282150430d4743969a087c5af8035169e3cac3a14611806a2d3c3088e652b2121764e58a2314623ba435c8831106a2abc28d885c952312bc85e4a8d94f62d0c1cc88371446287448d89450b22164c1bf9459025208fc6bc4a6999765332283cfdb1761000600580010a0d296e63a8aca945b285c4558a0b186e0f8c0b38438940f45d445b49e387fe491249cc939002d26ce3cd89af8e7e2f22476ca171156282c6478a0d199e2b9c4598899109a14d4476961c931b2cd42dd8ba492df0cd41688a0d1a1a0bcc50b88ab141630dc10794a9116e029c890428f851e139a4b6c86f243525461688cda927b09bc9e48016919f036c62f486d89fa18aa3efc3651e111d0650a89cd1416323c7a046d1868a15e42b9900d1b69191e9b887ad0fbe47ac3ef937110fa1eb48ef93710da21d043d687df0c8e21b44678e93046a2084a3248cf86b604dc968887490db4dc436887ad0fbe21f429487f28e831f7c9b887ad108e0f0465083b51d2614a4328946526063df416495708da34dc410f910b10fa211c43694050e824dc443e88470f4221141e083b51d265194ab88f7d034a1b4489c486da6e221f43d682c906ca527c79f8ca08e833284422879b0e8253da368d3710f5a21b467a86d1268921b69b887ad10da1e848f5486d908e1864a7c9371043e442c88a879b255521a6164948490330694326860f2146523493085ae8fe311743f884608fbf211c9b8821f22161e6c3ebc72729ed191e43e95d10c8d1f4e2bd887b0c321b840c681a119921fe442282a915191ece44382c92a4a477a383cf13164505e662288cf1ae2288c7b483a30c36002416a81788c3735c450e8965109e0fa44d683a3188a2a8c4728acb0c5a0eb467182d7025914f60f090f685f70bec56e803516fa0bec30892232a790bee9bb80351e562df20e6c28f0a7a0bec30681cd1a76405229ed37b05f5073617d937b051e2d2c38382d1239e125c17d860d1f6e073403c882d0c3620ac29e47079e560bea29ecb8721222e2452b87070cf614f45bf47078eda392229ec6eb0cca1a0433f87d70baa385c48d84b70e4616442c98a9a851f0bec3068c6f0e0e473c32c82fb0c1a0a3caa2853d27291cee6418f46851f473c24b860d1032393414787d525d90a3e9ca8dd905a20f94725828e8e0f2b7417d860d18de19643838d3b27291c1e40c91cf0c1a14f638386390a791c1e24b8ebd00e2162c72b465985f63cac17d937b239e125c30681cd00f220ac32c90e91b2519668e7849726f64dc40e68079105a186c1d1860d245a35c4709955704aa288c51283e907ce199433d867f1c2e27b4553891105561cc458d8b230baa1db43759533096e06c439145a7a1b23ffa29ed10d262914ee1f28c688a3f00d458c851f175e3a0c710451f806a488228ac9b71fa622fa17dc03516fa473c24b8d71143a323c01a85151722185c6378baf1eca1ed469d82fb1099145601a91cf092e35c450e8c8f1446359402f8ba709ae136c6378baf238a20645d244dba39e125c2ef860111462e9217dc3e5169d0b3e0538316847301b46ff4231833603cc08f41cb802e15cc349943c82bf007ca594035806a23cc0af8d932a7e00d20b2cb7b05f62dfa0afc0350c2e473c63787068177185c8e78c93246a3d92028d535162d00de01680290b4500d601b8d61006900de0af81cb105e14ec028882500e200dc01a80bb010a0594155807905ca165c60b8231022645348c28ae516f508c62c28597105e1cec572851e839700d461e805082cb209c028415f9ffa00d205dc05110d2138401ac051006a3ac405d8035168218247328ee28177014405d900b006902ee01a80511d6200d405d860929cd02ee01b8051104a01c42c2809985562b7441194e505a254346b88a2312361bacaa14053904e3aba01ac051104a01c429d808500a602643ed8ebd1c6a17842c2803514462874513899d1aca25944e68d510b3e3b548118ef70c5a1af47fd815f02ca246cab483ad05aa39f201acd71006a29bca5580ba8133014c01b8051104a01c42c2853b055602640e58b5117762cdc9188b7f05a22464aa789991bd62e4a0e5c0990556014c01b808500a2209403885850a76072c52e8a07134e555427488232975072e43481cb1e3e553ca9e41cb97322dec3958f57162d02661558053006e014441280710b0a14ec04c81cb149608c40d98b328397)) (q (ReplayFast.packedGroup 6 0x1ece1648d2c8adb0b448d243c387862a6c5e6856d10e61ecc4e048e18af61fca439c8e1179115b654d8bcd0ada15ec669456d90e62f4466c8a9b179a221c0388bcf1a922ce42b6876900ba23845e48d0703460ecc3708b6b0bbe46a2470ca9b179a0f0c3958959163915b654d8bcd110e1fca206c87f19422af422f81a31e4d0f0e0388bcf1a922ce4206856d06620cf45e88b53163a21fc80688e1179a0f0c4d9856f24010f0e43f864d0ca633d432883c3193926ce0388bcf29c24802470c87f059215cc97388e110d110361eb8d4916721acc0388bcf081a2f4c4398bd113662a6c5e685730af640342078b9516a62dac75790d9126e28345178c91234a202c2f58a789367281c0388bcf1366479a503c071140e2f3a4d9cd5f0ff521ce6af887f1b762a6c5e68071179e15ec5ca89b323d5103e2008caa881b357c207840d002e21cc6da8dbb8ff635b26dac071179e15cc2b795a49b2b1e0c7164d6d95362f326afc071179e479c16489c09a9701c43998bce9a9301c45e78ab915362f340388bcf027230f269fcd0718790d66164835908bd1e1e3c388989a7b01bc67a92988aeb15d4a704d29834a183c85183bd25a1340e0388bcf067e43e458e4b0ba1be22fc5854cf78e7e2e5266cc9c10ada31a655795a9179100ce4c9803290f303fc37cc61310f252722b6c071179e2ce419d833d06622c746348b531702334c115c6130df215b4115493d8c2624f22b6c1990ad9334e0388b0d179d32ee1468c8c98d301c45e7833116a60cf458e833b170231a40388bcf0e5a1ccc5e68861172931a6634832b00e22f3c19d8b81067a2c741988b532362479a63ec2c9056d31a66c28bb7174e01c45e7833116a60cf458e833b17022f1c6348bcb0dd630745118a311cc220d4a7f8bcd07162f4c16488711d2d31a60388bc7179e2edc634899d1daa1c9c3968487179222c45e64c699446398c4158b6a983b267448d82eb236d270660e8b1c8d0f01c45e78ab900e22f3c5db89c11016423434385eb174e1e7c63449c180e22f3c19d833516722d4c420c1e3119e1102343c071179e2edc405908d0bbe00142f58ba7172a48b4874467d86da3b3a269c3e3154d10fe5e38071179e17cc5ca8071179e2ab4002419595360e34169836d00e22f3c19d8429087e2f4c7ca81631d0a28846788215087210dc0b48535050a233445c89c1032a283465d8d0d128e1a1c179878126420644894419580e22f3c21f8bd306da10a47ca81631d0a0e3419d8a2119e2085421c880b0e6a065210ac38d05a6257c4ae8f69128e0bcc1be9321051605bc0548141108106560388bcf087e2f4c1b684291f2a058c6788a211d0a0e3419d816909a608544ae84370a6a0a14475891f056a01540ca4215871a0b4c4a3837d26420a2c6154163871a0b4c19d8a31145e28dc7b48947115636e4179837d264210e41078437042a051413f8163015233da21fcbcd06da01c45e7843f0cca31f45e38695281a2edc33e82bf157110fe5e6843f031a0db40388bcf0676206c5e890d9141a202c2ef84d3178e21bc36f857b1619134e35b8c7c887f0e341b68071179e0cec66c8cd310362f4486c895d087e0aa433e8bb709a62e9c84d956d178d334e5a98dbb19a62572269cbb706da01c45e7833b1a062f1c63e866519b2202c2ef85d720c203942698b529a0701c45e7833b1966039426980f716a519f60388bcf067632ec263880b178e177c2f5886f172a15ec6c387fb0fa2503433e4cbb9976340c6944d39923e0ad2694c071179e0cec5b582d3071a283468682f3142e22ac5058c8f128e10a45e98f950d0a10dc21c9321028a2b1c05491249a072dac66cca0d19a743647bd4c7d96d601c45e78cd3176e31f42634cd380e22f3c19d8cbb1016426c2f98ba7172a1c9c07d8bc899772dac63eca0d141643646478bd1144231e640d8bd298d334c45ca4a07910e479a082c3a31702283486c8b6b00e22f3c8538a5500e22f3c5068ccf1e9e32545058a67176e041495191cb1bbe22dc176891908de237e377889a8a8728346868ccf05a2281c2a183a9208e0bc22a1cb810a8607b40388bcf0e6a2c745c0872d0e662f342458b948a87299c0388bcf17a61cd458e8a0b191e30dc16891a5192228346678f4f1426277c71588df1a7a3fdc2a187270e5a1ccc5e38d0117922f345ca888717960b243c792f491bf22fc45c88b311be472c85380ec940f01c45e78b811572282c6478071179e2f4c61b8c9105a246942f285ef14f20f5c5e381a50be22e542ef8a0d199e3d3c6868a67041a0d9462e8959135203945e680c31c5642643928edb05ea07ec5034c598c0620bc0388bcf0b2e202c2f88b9500961cb43938bcd179215ec7b88eb7099a31645e98c69002e4f245a98c75170247cc2454c75a4d23da470d8d3f0b321c7a634c6030d2e03d40cd86d90232056c3304c598af621bc34a8ebb1b0630fe0cd8016943701c45e78483183a2c74025835f143630f63938bc8983b01c482f448380e22f3c1a4848315712b960388bcf08522b945118cfb10163074195833f06762d4c58e8b3909062ab4586c73317292b960388bcf15ca36cc59c4af5955e2f22572c071179e2abc4188bc90ed2337455cc73516392abe0388727179d2a6e0389160952b202c5058ce7239638b2536c365019e045a4e7cbb31762) (ReplayFast.packedGroup 6 0x37c9844687820a2e040ca8ece898f0b5c44d409d813a04145c08071179e00f45e38aaf17921a1c2638419176e17cc07d8b948d0f04145c08aaf179202740388bcf141a333c61987690d0d02760388bcf007a2f1c0828b81013a2e9a3f4ca0d1416333c64788b5109504160828bd1104201c45e78c3d0fd204147bd47e98fd204145e88d4916d601c45e7803d004e352c5ca881d0e5a2f3443e879b059221d48ef855b1a5e0a94650806f1a9a211242dd0e708e91fa6669810517a201c45e7872d1a662f32082cd49167200f45e38071179e33640828b6b05a643641cc9029141a2e9c20c85df0be61c9c5ca87431791105e1468954820b04145d387e9082d1faeaf694b28fd304145d38071179e283466788310ed21c9c5e486879a622c322a1c9ad111d04160388bcf007a2f1c6a48b3919b2426c5068ccf0bde10a441a83a9104e150c0828b528cfb0fd4903465d8ef60e6c50f448395be30d2190c345064110660388bcf19b2202a20bccd9007a2f1c0388bcf1016177c2f987270cba2e521e1ccd9007a2f1c0388bcf176e0014675403d80e22f3c39683c317022f3401e8aaf179210645e9882716d6105c71c868688332abc5e48bcd007a0f0c038867d16a610645c08bcf0e661cd45ca8b1d0906105c5db81070fd20ee459c44178cfa2d4c20b8cbc8907120c5e583c3179a19f45a98b811446287467d8c8f135e31dc5324483807a33641e18071179a19f45a98bcf08322e0442d8a2319f626bc39a84830fd62c7242dc3c3179a2abc5e4878f007a2e044e08cdd1ae22ce23f4c03d07862e044868b6a807b2f4401e83c300e22f3433e8b53179e2e04195833f06762c7459c8c51187633dc5e4403d90362f4c1e1803d1416323c3f488211f2900f633e8b53179a21ec0388bcf0832165c20b908d23a6202c5db8b950bbe27042bd93c90dbe00f424183530096066c67795268fd3206c5e98a651f9519f60388bcf07862e0419a867d16721fa44058a0b191e216c4768bd1103a24b45e548ed87862e0433e8b3910b60f940388bcf066a10643f4880b1416323c5068ccf0d66299c2498d6f19e220d41d288ff1dce472c47648ff87862e0433e8b390fd22b945db485b97a6206c5e88071179e0f0c5c083350fd2202c5068ccf121a3b323f4c41900e22f3c2f88b950bca286c5db467d8cfa2f441e187e9170119f61e18b81032a2dac0388bcf066a106442d8c750cf9216e1e18b8100e236cc5e747d391fe074a27dc60f0692409220cc071179e2c3403887d3179d105e0388bcf0cca35b41e1841917a6105c42d873509f526be0388bcf0d0e30f242dcb8100e22f3c5a98d6f14621c9c67d8687179113ee27d8b3919a635b458e8859868e30ea27dccd309f60f0c5c08071179e105c5db81070fa72e9c30587270cbb488c5e445d3991e3c4a27dc3c3170201c45e7841917a635b420b8bb70cca2f4442c8b5309f6174c195833f06762c7459c8c3b18a23e7452145d389f62f4432e8a0b191e0f0c5c0841917a6199451087cc89f72f441e18b8100e22f3c20c8bd31ada105c5db85d30cca17942f58ba7172a208427d8b6b1442065451b8b391156340c3e9485997a20f0c5c08071179e10645e98d6d082e2edc2e9866506120cd442c85e50bd62e9c5ca882109f62aa480787d290b310645e983c3170201c45e783350cca19745058c8f1add1976038880b179d10660388bcf161a01c45e78d6d10de1064a0644179ada19745e88cd90d2a2f4c1e18b810ba6199420b8b531bf235bc5178a37199e22ac42c83a31672352c50d8b9490b320cc21b876905521b2e3fa86cb0fed105e03b841701ee01c45e79287157119761e18b810cba2ce43f4c1950f9b20845b5465d9ada2abc4e08c511791105e6b6865d00e22f3c3e6885b082e2e5420cc57b1d762ae220bc071179e174c32e87cd10b61a545db89af00e22f3c1e18b8108322d4c19a841716d60a6477d8b950bd61fd43b4879b2c322f423e6c65d0542023c0c483c317021ac43e68b6b083e065441c8b388f9b01c45e78b0d07ae2f4c1e18b810cca19740c4808f0d6220844278a2f199e2f4414c85d30af61fdc3b48c3314362ce232ec3d70cca503403b8bd315362f3457a83c3170233a434345d38ab21fa40388bcf0ba62f4ca0687d123cd174e4e083c317021eb433285d316d6212c5178ccf0cba24345e8465d87862e042e98b6b032a2ce44238af5103a314432e45d38786174c6fc88590cca1eb44288a3119f61f3242cc8590ba60f0c6fc8559108e19743ec829b00e22f3c3d68733172a208497a8bd10ed251022e9c071179e211c2ac87ad0cca20845e88cd9109628c467d880b0bbe1f3432e8fe50fb21c9c3998a3917922e549438c490af6174c07184a109d51f360388bcf07862e043968727179a2f243e680770d0d216642c8bd30f5a19940388bcf109628c467d8d6d187a01c45e7887b17a2336436483c317021a1c3998735172a2c744658ba714361fae62c8b388fd30a949834551895e1c221e1cd6d078626cc231855117a1118e3f487eb110e1e846648ca10ca6068c23186dd054a06242ac80168aa333641e189b30fd21fac3b4888700e22f3c4188a2319f6202c2ef8a070dc2154436f805d20f6118c1528016940f26cc0388bcf034634fa4d9c071179e352c5ca9301157121ce4438f512229)))) (q (q (q (ReplayFast.packedGroup 6 0xd7410f8add2645004e00985310895004e30a81bf06ba0dac415881f007a045400e81db16fe162c5c380bd1402044c308801305a2204c4328ff1092d076e1b38c98837f045468282fa817b004c27381cd006a221405e844b06ce43f205ec4e7002607347f3851f09cd004e0df80bd09ce00d408a801316fa18346498b30837f045400980bd09ce00d45be8b31162a1cdc2978b7a802702f4273803500263f9c59a401389ce00d48e78d0f0896004ca7740bd817a087c1ae8035037e3d5c63f8b35161e4fac85241bf817a087c1ae8035022a2cc4acf8b7c817b045405e8b89166220841ae803516fa4c8cace950c817b208441381bf1e2e076c0f180bd28ea00f2023c0351056011c5d641db904e0c720dfc35d006a2cd437490f282ff20b401e414d9606090208ac807083210fc089861107ca10a408a8a31145e386c6b28ccf029a05fc0df8d71105601143b481130c220f947958d31161e4c14a268c4a837f10a4089861107ca04545188e1b1aca05340bf882b21a201120bfc82b006a044c308801d00be2e9c5d68d8511ae1c7c3b68b35175e3ff45c893a909b631ba0a6c429022618441f28931022b00d44238113003a20aca27935d280e4dec042401d9056044c308801d2a6a045410f882706ba125c022817f0bf605340df8b8516420ccc4528cc706c62cf20dfd5351056209c24b81bf0e5650120dfc14d2a6a4bfc08a821f06ba20ac00e80450226209c24b90090c2105360a6817f803a045410f835d006a54d4977414d985a0456a9a801d1e1902f641581af06ba01140a68496808f39845d7404192d20654315401d80824ae400e4041808202f41ae401d803a182473281130c22201c7fe804706ba00d458c8b3516fa0b448e18418817b182473292e5008f52dc29040418c12399401a94ef003b007401084a721a23cac819401dab3e02f402081db27fa091c00e81131e5608241c482790e15010602085fb00de12bc0238708817f487405f4041817a20b401e882106ba044c4139369003a17ec0348a450d5e3cac93c80dd151616bc4b081570cc60484195836900820e240df8e690226125c2fd882b0c2202fc45282fa817f3b848968b3a817b52cc54b801d8bf6007405e80bf0416386200ec115105a05fc00e818318c514c601a843f90420d721a8cb7d166a0cb49b083a100e2033419cd22501d907d646d8512838f12dc21a40478a62011a0bcc58b2a12172a0a6d12d188d04560a681511d59044e3ad882b104e044c410835d006a2c6402f8179022a10a419c860106a207d40e34351806a220468981cd1669071e01a81c686971d245d74339892e0d7401a8ce1092e00d419c860529ea330c9429556867310a41a8411590420d740bc8497006a2eb402f8b7d022a338479a8c89175d071e8988bae82f30db402f811310420d7401a817911e62ebc7b28f5c82f30d7401a849711ae36145d68b1914be00f45d48fe902f2049459a834b1e2a28c46b28f1d275105e601a8c8916f904966b883a306722874aab8c8f12ca1f040bc862d0c56186c62281250a02071c44b44358e763eca089c82102250d5671887b513862e4a089c35d006a112c21a843f1752017c0898bab14be2df401e835506da209c24b8ce1102a177c27e8659290e20d48b583a711321a1c5188d652a6a3c74378cd8527511a1e7e98c448cb3288c50e8d65191e213c1eb832301ca1aac4c644fd874635c4aab8e41143a1f140c88c8f02f210bc427443f96fa22046f0843d851e2cd221ac35d006a3c1c089c80702261066413825a82270d7401a844b0226017c6708418822734ec8ee835d006a2df430b88810cb2044c59a4419908e0d7401a844b16fa10647ad9556883300d41c583a324ce2cd21e1c4c315e50bfe06682f6859f01e45ba425b892e2fea0cac50109fa393a082c2c504f5027644c91f4807b00f459c8105013a2f42082c1950f9900f60ca8b6b104200f2038c0ab059d00f60388bcf020a2e0412d86871bf200f45e38bd107860bfc5d385ef15c90bfe082868704b637e45e883c3032a2dac94b92910a5a0edc43a89c084b7270412d81e315e9096e01e8105087e0d240ca8b6b04b6288c67d841917a20eec9dc425b85fe06545b5838b077620d45e8419580e22f3c0828b81032a2ce412d833f18d22c721c7cfed28621bc212dca0717a204145c08071179e00f45e381951672096c2f785f3174e2e5443c949d163a2034833425b820a2e040388bcf007a2f1c0ca8b39140e2f4434383df14ce286c5d3880b141a282c50a8a170e8232544a38c8f186e27344558e851442347c57a825b16a60d2421e81910b4a144412b8437071e22cc56f8fca84af0f7c563843511ca226412b8fa88b4b0d247f69431284510f621c843d0d860e2c1c783910a6a0c0445980c30a32169212dccf105b2096c0048aaa9437281c5e88105170201c45e7803d0d0e211c4058a0b191e28847ba8af5020a2e040ca8b39101a4a5a503c10517021a1c1ef8071179e00f45e38cd9072645fc73b468794362abc5e48687140e2ce250dcc7917a233640388bcf007a2f1c0828b81174e426c5068ccf121a3b3a503cce5138127563099012936752cc6bf49af8b76109407b86a31f9123fe5158aa691db133400b4263992a27542ce85a50ffe162406588d3113e098c1338704911f1674a5085a490eb) (ReplayFast.packedGroup 6 0x1e40428203010613dc08f808d032e478c2bb95e2810703cc0414085809608a4193928303ae020e0408ef5271901e69e4804b29aa020427b857101060c7c279847f0452075c9c6405f8676206c5c680131812209401e833b17063e043998b7b155a012c5bf8a01085a004c2c5833b0e662dec417832b106a3904511818d1aca4a7477b871501ca307408f8613139d01463938733167a2754599404796c62cbc5bb8db3059d00d616c915e803b203485a401380260a0ca9b801c802700740098079008e01445c8803506ba139c02f8085231e009a042c01d008e01445c880352a520d7202fc01d00a2011c5c8803506ba087c5ce95932ab9014695c801c808f11dc00ec01d0226021200ec085017a201c028825b008e0dac088835d006a2e94676801c808f004c03c805f0c220f6404c832d02fa386c7b9880700a2096c412803d0b16011c72a80fd0e42246a07ec0fd15b235940428fcf0b8d05f6403805104b6004c04c8079071a288c41a835d022302144328eb480a3017c308801300f2014455081111461014605e8847010a01441b08f75103e0d72088c05f0c22026419680470026395470d91a103da3da403c838d07b202145508a37022222ac4dd4111802601e41b58225038a3a9a04cc047017a014403a8013010a02647ea8a311e562b746b291471669026602380851e563ad459a8865133502160d7817d008e02f4009807900be014441282ab007a03f440d835d1b7a45347af808521b2162c580895d0132284205ed535017a05f46c940bd841632a40238add00be184405e820b037e004c03c83d902fa0144432835d1b7a0aac08891330efd06fe56e81be841702f4302820b16fa00d4123420b95ba02f4302820b048f37c41ae420b80be1844009807907b205f40238035175e2cd48998b18817b004c028804700f254d4013405f817a05f43ad82ab00be1cbc7b0405f806a0d743ad805f01fa05f41558051041644bc12391dd10ca125c7ba8e30848f004c03c803506ba011c028881b004d082e01a835d0eb6017c01e80fd02fa0aac1ab801300f2082c4038ad9048e381c12d4247a9561d1c9ed420b808e1d6c59a803506ba082c43280fd104a00f459b817d168252ac7dd420b80a2011c03a875b166a2cc40098079092e28840138a311aca2b748a34209897e162c70141db8b9218ba0d7c04700a2076a0bec17d1e5601440d7804703b7004c54941afab2e05f610f835d006a2df407e8051008e2cd402f801300f2201c01e816504b6004c03c821f06ba43644d3805f006a3a94304861d1b0a3e449d441658cd639da023c0fd002601e41b18165043e3c741ae959f006a017c5c88b7d121a00f45118d6514ba2e94a9a804682cb0d8c78e959f00be00f40be81af055603f4028801300f2201c6b084e10412305c6c2803506ba219424b81db1eea212c0b283df20060d5437a8e31146228bc26c856706222e4c4ce84e922c616fc16f82e107850736412803c82fb0d8c1b783631e3a05f40e6886509c108267c88e78839b004c03c8825007a03f41ae803516fa2e444868a231aca29746b08ba482fb03f40098079092e05f4868805f007a19ac40e81cc82fb004c24b80fd02fa397456e803d0cd608245548a311aca082c10f82471ac2076a123d599108650720edc1db0079082e07e84971cba00f43358add06c601441ae8815006a182430a86f0841303f424b8e5d007a19ac56e801300f235843ad81db043e07360e6835c83b7014460b80fd092e19ac00982ab25b628c46b28725298905f624b80511ac205f44148f75103a004c03c835d0eb6073601a8e7716f905f66b0801300f2125c028817d06ba00d40428aa9145e333cacf890d16f905f600990b70c22358403c849700a20d8c07e821f2b3e0aac975805f146228d401e8d851eea267470d89cd1e763c1491885e11c4a28146ef86bd283e0394061818d0c3a046a08ac76121d61d7a07ec05101fa045456e8b97043e0a0a08ac05101fa087ca1782aa81fb03f4028835d006a3cac5d440fd80a20d7401a8ba9002603f449b875b220503f6028803517521854009807921b2359c59d40bd80a205f2023c21f06ba02f42fd8ea500a2011a05ec03529dd02ee094838080a3139c01a91cf092e004c03c805116fa0f7c05d80bd166a139c01a91cf092e017c01e8c930bbe180430b8ba5172212fc21a40bd839a139a05dc4e7006a01445be843d00a2139c01a8b19017a02ec5c8834b2a8e02f602884e7006a2c645be80bd0666551430840bd80a2139c01a8b7d1632139c01a8ba5239e004c03c8393092e0f7c8c48881175e0acc21b805f12b64cd401e40518c1a31bc79580bd01fa004c8e78497279a01441478b0e80a3004c03c84e701fa473c24b80510b4e419205ed0d1017903f605e91cf092e004c03c90d101f902f67db82ab022a004c03c84e7239e02f424b41158c1a413205ec39307be10843be82b3086e545c9ee405189ce14bc0e6901c808f004c03c959f004d007600e804700a20a0c2fd8ea4808f00747958b1a803b41bc2fd8ea518cd004e08a801d110620841ae80350026011c7ee8b18809b28c40268dd6808f0074410835d006a045472181151dca007605e882106ba20ac00e8115104e125c0429403145e333c23b8046822b004c08a81bf85f60d7410f901480270454009811385f6)) (q (ReplayFast.packedGroup 6 0x16dc5008b830b060a9c5188d6514c22dec0418230854f2e0ca7f9038846308c403c953884634f2402582310af63dc443d8455002d02fe4168f812792012c19580bf054e10cc118857b1ee221ec40b84558aae15543f990312b561b5c3c887aa886720b47c080bf054e206c9de8821155a2cdc59d8f970b4e2cc40258b2f1faa0f7c5188a351aca27343938b3d124e2cd48b19087096e039427984550aba3be2153c2a710362d1a153c607166e184c59a85831662186459d80750bbe292c4168309103a2cfc78987dd1fe228c451a80b11aca27342b284c310422cbc16f889711b619cc07540bf854e02fc41193bd166220b42a98b2f08663f541ef803d0cca3ecc6ed8b37197a2cea2a9c82b017d10ce41480be854f28bc66780bf11e620ac9f040bf9f0220b405f8553029732f403b820511ad02fe0a5803d11e63e0441680bf0e662ccc55689bb166d02fe0a5803d16762cfc59888f31f0220b415393bd017e3c54335899b146a555c55689cd08662ccc2f986bc854f2cfc413831d134e24ec9f08a1d12ca2cbc59d803d0dd6292c59b82a700ea4a7499d8acf0c5a130c16f87790ef617224ddcb3b1dc2209c18e89a70e324a722a9c14b1f0220b42a98ee11a3202f4755414b829630622a9cb371f0220b42a9803c931b2cd4412cd311665154e2a98b470e662ccc60c80bda79221bc05e4553987228c43998d651666012c30c8553096e455460c45538cf620247a2414b967e2cc44798f81105a0cac41293bd131a266c755804b1ee215ec30c91e309ea1a342a985572b564d8c31b86d9029601bc255921293372cdc2d38b3b29fe10ac5188b3519f61ccc1b1892716652636528893b955a3aaa493cd31095a184c5228d0691e72d1423b833b1719235e07b8353064922f6397843e914b136c448c7310a6122363fb87f30582125a445d4b3188122264188b5e819f52cc067429985320ca2442d0db1541004e009910a9107004c534488180262a32283c0130a0d219600989ce9087004c7df482d80265702197c013065d20560098f7e9027004c778480780263e9a37bc0130ded1fb600989e48f9b004c493404f8026013a3e2c01324fd1dfe009888a80e7004c039477d80264202062c01301891d6e0098c4c8e93004c8a747478026396a39dc01314051c8600995f48de3004cad146e9802651ea35bc01329991abe00990848cc7004ca444659802653a230fc0132825187600994368c37004c60046178026301230ac01325e51846009904a8c1b004c97b460980264d92302c01325d1180600992de8a07004c28145fb802641d201cc0130071170e00990ec8b4f004c51d458f802636222b3c0130c3d14c60098b268a5f004c5ed4521802629ea28fc013171513e6009889089cf004c5f644e180262d7226dc01317e513660098888892f004c446447780262fe221fc013173d10f60098bc0886b004c5ff442d80262ec2211c013168510860098be4880f004c60340198142101c00c436b866a27f203ec0130852208c3ed8bdb17f2096c1b5807d0bbe20ac5ba8e5b1cee0f7c1c9890d0a8e1f1c33286b70cee288c50e8a29117e33e470d89451156247c49394cd0876459c1be407d80260dac5ed8bf91046096c03e82638cd6105203ec0131762208c12d84290e9e1f6c73b82631ade12d442789ad16ba0f5c7fb807d07862a9c48b842100b2091421185bb286d108e0098a7b106a288c50e8a27133a2734ade923f0b7616745938b43117a22ba210c0131ade2d7442783d7135a12d41b08a7b11660e9441a8a27139a1ae491f95b5181d098e0098bb106c229ec3a787db145e28d466789cd1ae220c441a86b9074a146c6fd86fd04c50dae0098bf91efe0daa20ac82900790f0e25a89ad117d0ede2c188351c82288c50e818f133a35946478ce70b3e172c2c78d6f06df26b457d436b9046096c73b836990560b3a1b3c62b0c6205bc835436390161c9c19d8b3c86c30e9c0c8c1911c810d767c1858b0162439448e89670c590d5e00984292b823d7c72a87272b622dbc9ba8b57273a364422380c301ca0634ae54355955a503a1a5caad2b610ace0098429286e20d45118f6916861b8c53d8b5d2b820b446d6891b039207441598acb032213e2196c4cd15090ac60098b75164e0ac4a66431f802624ea18ecccf27c10c460098bf916ea06fc4fd890c85f7162c71342b380262d742c885930b0a200c53d8429286e2be45a142ab809618648f1428f824e22ca141d5b10449091e50682d1148e48c44c34225802656b210fc01317822e7c5a187ed17c9082e0618118837f004c412803d1782162c7bf862a835f209c1674197999e3eba0bec01317f22fb49288be48227004c99c40cf819e0302088c5c30a4603f63e88016817b012c1a988250af61864a0682310dbe1b5c27a81570a5a24f43304099802629ec5ba8bed0256049c0ca4085a52214b443a8e59252a0edc919408180262e2c39a8b152792012c1eb86190c0e184c2ef8081010a2d8c20a8b8f0ae22e0c5008b7f16fa026425b871909de21442438a31133a4eca04cd163171d0216009835324762cc49e486191706184c5be85df17160db4211805f103640a45c640838c0e2dfc3098b7d0b0618645c18a0106a648ec598808d01060f5c2128413171e2d8c8b187190e2a3fba041c353064501e60258aad2792) (ReplayFast.packedGroup 6 0x1ddc3ba86e50a421da40098abd07160f04650842305a613c41f883f303e2447c48d896713d642746d1876506f218ca0f8c58b03e210f2278c8531fa228bc2c8894706fe13c41be4abd90fa21146a082c7157a022c2ad4abd90fa21146a082c7125e21f44228d410caa2b0455e4ac78f9a40ea560ca9323be265c2454abd858e21f46ee41f183e2214255cc42309c220b464048518e5210fa0edc1db085920fe41082ce86f7004c12d41db8a3e139c54d825b0dea1bc43bb87750dca1484410858f103e0b3c1ef837b1582251c4b489e90972076c3ac883f1e7618b42708a8d06fa0e3424a8422907f200c314838483b71d94315823f0b22076a25cc7c10f861d443178129024e38b21bdc25b0a3e2084167881f0b1e14bc1c5883f157a2ae41ef87770eea14844a3848d116602ec1bd885081771d4c05d8ade86f728c429083df091a0deca4e843e891b25a44a3909d024e56ea1bdc9e912d2251c3bb86e5091a200c17082df032a1d941bd8632891b1dd43bb88b711321b941be837f0eb208f411f81290b922b2c553848d097223d255ec25b0a3e0b3c3bb87750a5e148455e84229583096c28f82cf157214ba55ec3df155e2ae65178dda955f0b4c4a3896906fa4c844be823f0b22172254dc6f510361bc254bc6fd19352a4e3958530951b0b3c16f8098950b25a454285010c552a164b48987226a0b7c2e4476b89ce136c3b58420939f139c3b684da931b2f0c23b8909176516a6211921308460704413898d1036273c59a825389623aaa082c2c507b61fd412981e10209094e14f8252896312c42d449cf84462d147af842310462cfc37581cd14ce395439a8733161e02f4599498d9036108c1118b3b00be2d1418e8a0d0e66426c59989271669148e4b4845309d20b740ca8366844707042119213139e263411185230846169c405832f150a0b243e8845a8b4f2cec21185a70bde03ec59a4a8590e2088c195832f0592477c6c38f3f0f3647ecaf249cf9d56108a4c6c223084628346678823104e206c72a8b4510623ebc3b48eab10462cfc0e68d311fb62cd249ccb3b084617bc2f9898c8447148c49c8b410846273c18d80051016088c49c89d51681273e0e6852310462cfc40d8b4506362cec2118a4b166e01d41b94773869a0b24849877308c9148e21181c10a462c3c4e78eaa94f7256419749398fb60702291c7350845088e211805f227a0cac4388223065e0b2454389388447102c29182230645148e205887110462cfc2118a4b039a023c3e78a7b0a4635ac332854f166e206c0028b3b168a0dcc40587fb05922a0639a80be86e7162c50683730ef245ea53dc7cf1f55299e2c290548667304c27083330a6127761b2846702b2046a49ac4e70c8e2772347c0f7184624d467c449d85a6332a01fc49d0aee00fa150c839054216ea118c05f105a3e0460f823116fe29449e496208463017c4168f81183e299c19585b70e662dec0258f710c3215ec27a91e30aae132456082312b56121c05e8b8f14f61a3c137922d29b11a3e2db88170d1e2df253dc57b0c32012c27a867b14d201bc255953894d3068431f86d894cf12dc65f8f7115022dfa528c07719791166333845880430084502436790060d9a29bc6710a6d27e611489f88d6343e443c46ad8692348a310c6210d61197e310865e8cc31884356465b8c421982286c6210cb504d6310850c807b04d401e46418c8200f2322c6450079190e321803c8d431a8401e46918d2200f2346c68d00791a2e345803c8c7f18fc01e463d8c7a00f231dc63b007918e631c803c8d3b1a7401e481f903e00f2078c35f01e115b6198856c948f186caa94a438b0a31521cdc39b198109be309826e9477221c92c4a3980d6443a515d5df0859286e67e852086ab0d5421a4a118c1633fa28cc51915d921b62c2886c940f00a46c74a05869243fa501c61909d514a62948c8493f700ac65b444390fe110a016c02d185d27ceab082ce93cb00b457946a380ee4c32196c6a306590e3e1a4838e93ab21c490b49cf90e22bfa485c86f1215270e1a3964284e7017413944b18c2612c209dc87f027526d630789b4857301b415c49c1994e14824ddc9f309b507c632a81f0812f025c27047998f32589a4cdc697161124eeaee852e91af30842974829ac0e10f240bd62d0a3d1eaeaf882ce8ce7532423b4637a9c6139a2f3d45d087d16e69b684208aa7516c21644f7a84e139a22ad467059d10ce988825a88274bec2734327a70a0b3a114d3bd04b50816608842c83833064211410d8b72147a05fc1c10a61020e6bb852080bf02fc19d805f2c41020691f85e711ad01e640e93d280c318dc01e405f9f0220b405f833b00be0814101806101e634d49c684c90096307c2b884ef094254e2030c0bf0676307c03080bf1f0220b419d832b011a012c27b8727170a0204191406180be3e04416820500c202fc19d8c1f1f0220b405f833b06561c9c5c2808300f1017e05f833b1f0220b45568a0116fe0cac60f93c9021a0c9c1eb8229084a005c9de805f082623cc8718b6284530cac4168f81017e0cec0868327183e012c04684f7010202fc19d9538821b307c9e4804b045203cc69a85712a72012c0eb938d09920432153cc8f197102fe75580bf1831017e2db800500be20b419d8f8106564ef43998b7b0462184c5be953901e6))) (q (q (ReplayFast.packedGroup 6 0x13843e682d105b60b742118ce501be208423b89cf0ef61de4698843f104e096c24b8377252218040204377895e4d040f2857c808314bc290843d102a35d41b08a31116e3594735889a8007076c210800300820ddc239c8270f990dde2cb8435068205ac211434186820a4a181c06f04c304c4067404184b61da40ed84210006177c2cb84350a5e17b421f80130022139c02081f10cca212c5188e1704c23c3ca59888b096e1334680830309c20b440fc8329884656a42984303955a20e419480270dd20b3a130c43503da340425b888b09423a2424241f18fd6175a020c76903b6108489b81db08421da40018597086a14bc2f6843f03e2139c0d4825b100614841ed87090e1612ac0eb81dd00de108c013813d05a20b5c16784e101ee0ca41eb944314ca3f2434e8a2f0cca01020f8c25b0a5e000c2f6843f0b2e10d42ef801103b61084273877b08ee12ec28f8a65146e22ac8fc832b03ce1a3c81041e7905a2684199400383b60ddc23b826104b6000c008851f084214bc2738769098207c412a825d03ce2b04401859d090e167c061876914ca28dc45591f906560bac2118c61189e0c0c1dd81e3140a1f320f3c25b0a3e200c40084e707ae187c1f383e9247e03dc2dd8329084607b40f382d505ae004c2398999214111ce64789d918ae3fdc680876508e6013a260c8030a5e146c28e859d192a27242c786b883e311dc12d8801104207c416744bb84b6147c252c3df107d0dde130825b0006004428f880303b614bc27385210ef61de41bb82d505ae35c45118a1d144e267464789cd2aea12d4532848f07ce06ea1bbc25b0842139c2118013094a187c1bb8e130a620e2cafc44a5869216ec57c932486ef096c270861f05b607e457a8a6486df004c3a342618006076c21082930682108c413826086cf1cdc21f435d832a238c1b3434190062004ab481ae8527206c23b42618f9a05ae1a48f668007004428f88031002076c210852f0ed210f440a800306de108c0b5825b039a09844ce8d650b3e16742e385cb06ba030c243851d1ff60394630829309c20b6c26e89e485270d242c04261839a200c273852112be26e44e5862d0c5641e405a87510eb2140427f8827059e2a3416c82df06ee09848fc804f112e0a4c4a081f7068105ae001836f0846076c40a801109ce12ec23b8815087a200c6b285cb104202c4072852f087a129423b88150b2e147c4008421059e1f3416c83df14420d242d2816b146e38bc45584c10ee207c2260c4770a3e108429084db0042314490c826104ce159c5458d5d087512ee5188013109505ae21e88031396271c6b28c8f19ce13b40b544a58a3614745248d471da910663b8876f11650f0e40d825a86df0b4c16780cb904211da010c05b13e21e32001c815087a004428f852f09ce14843b6877b0ef20d847cf805b113e22dc4c988d300420b3c00183a3076e1062001c3610a42108c1b784e105ba000c0658ddf1ac6325425d84c1139215ac35c436f80420b3c27388270692096c57c8dd70f820f0a010c80105a6362a008c8031002076c210852f09ce14843b48011085a129416787cd05c20b641698423004211dc3bd877919ba0dbc26a8a4d087a205454289a7139228bc77b80e51a56198c12d4a4d8a5e11dc1698423069e0c6c2dd825b07ae19ac57c884e89ab0d3c21a84698b7620e48ed8a4c86df11dc1698423085a14bc1b785ed086a10fc15080f71fb20c847e4436f839a096c29782d308460d3c16c82e1100620047238af9134e27248dd848f02d64c942dd416b900610f440a836f0b9500863e682cf05a6108c1a782df05b20b842168521078255ac82d95f90186077426a8469112e008446d843d102a10d440f88031bbe266468b8965210e18b40b580ea894b2bb427082d10846076c210835b075e1da46a784d5094a4672576caed02fd2be64018801146228bc4ce8ccf1c8e167c41a82ed08452bb6410852f002210b452a8435102a10f418488031002139c2908477104e1db412d8d37134e2724517835d210e198e4d6848f09da2bea008c80303b6108427385210ed2004457c866315d92be600881db084205fc576c2cf0f9a0b4c1a7842322ca037c6ac401195da190c320817f059e1f3400882d308452bb60ed84210ed22bb416787cd05a60d3c2118eeb1b8d2bb640181db0842139c29087690cc74fe421182d105aa0b5c2708a55069e0ffc21e8815104211dc413877b1a622bb421f86631f3e065444a862b223239aa57ac803146228bc4ce8e17199e167c2ce8d01106a11ac6514af38026555a09bc147026d2bb623b88031e9e0eac50e873b15cb25949874add900619ac8e8884a83b71bd437881db107d2b665568a92958326646478a64957b2ab442848c190fa0b24460855a953714bc350c66b0c6716147f841db8dea2a6c37881db0a5e096c286c66b103d0c86350869d002d076e3b484e70eea1ddc37a86f10ed62a6c0ed832104b61b94290801306f2207a278c23f03f623121bcc58512363f444dc83f107e63bcc315432186da1bd42cb84e704b61b9429088030f9a0b4c211801306f221f41e091e1068a416c422858f103e056c2868a8500da28bc42983d706422b240f4437984b6139c37281f18a3e200c290858f103e28845428a2e83b71bd4378876b085a076c41082cf103e163c2738a9b04b6) (ReplayFast.packedGroup 6 0x15ec2d685af02b20b3c2548a11222a3fb4238851f0846220c2984011800612c44e793e908ed000e3b481db084200440018141087e12b403941418022003206ac7ed20c1000e00884db000622f2006c72f09b5000e26b80d504b6076c00181cd09ce1bac00884db0ee21dbc25d852f085a16144e78477084214843b485071232247448d89db1332259c4f5800d0bbe06ec2d180c302821994336866903e206a41b084190192108c630920909563fb21b0c5850f5e1bac47188bf06c218c42808a07084611aead4889086c3189c8d183ac8283030c0e685850a4218ac89a8123015205040ca81a91e1e52cc06041bb890e01ca006c6eb0b0a246c4f5891d12ce24644cc87af0a42326c2cf83610cda19a424c800b001a140423586310eca1c8c0a082870375126624384210a4212644b8805b01921d2421143618b0a18ac89a850106c112ee21685850a4210f440a86af086a085c2c689b91232082489a899909ae167c1b0c49902823cca008c0d504b6206c06a825b06c2004443884e703b6000c3b484f10976108423b81cd085a16143ed86eb0ed216041288423104e0c6c167832f100e1c2c1cc892b1e211606210835b0afb48648ff92a089e3035412d80110ed210fc09284d590e212ee164843ba3be24bc3e88e7f297a005a104c815087e10f4300820886c3035412d801103b6108443887691a6210fc09283119a620b248de87088023139c37580d504b60734001851f103611dc008843d0b16246450e890d035d004606a825b03b606cc001876900210ac694884a70bfa4a448f2852d0cbe4d540a881dd019d0046210881b08ee147c0088d310bfa209c1588c031d8252cc9e789b28023108440d88270022300c76080e32b4e1a94830401188ee147c16783930a62004421185fb1e6e071487b8ab5052737f49c590608367035412d81b305250946297842d0b0a10f440a86af086a085c2c689cb1c06379425f84c50a3106ce29780d504b6073421685850a3e139c375800303b614843bc8251087a205421a82170b1a0d840d990d3160d094600180d504b6094421184e701aa096c0e6800303b61084188843b08d30d24234443b884656a421043118ef614bc21685850a3e1bac290891d130e299c4b3893707160e9c7cf95f906210de62438c9a8623138421685850a4214c419981f9293247041f188bf1b4647da128c1cd085a147c27386eb0746299a10bc4351935063e2508101025f067c53640d580060c4410b817f03b61084001831101aa004c21684e7059e04bc270818f186a28bc66784bb08ee273c09c8608831f211c25d8746825f0b3c0ed842100060c4406a8217041a139c3758013108e10b4297852106f2147c74283df146228bc51b908b1236251c45585890e8e20bc0c7837d06fe04bc12e876f04a21f8c21d418f87160e34a578422825f16241be837f047a097411f8abf1136247c4f788e7056a1e3421d8057031e04ba1bcc2cf03b61084001831101aa085c27386eb002610b4297837908ee273c09c84230c1255a41cc8a250b12161caab8e1313da19dc33a83af87e209921bcc4bb08590996450804f130a39d210bc4e7153610b206ac311085a139c001852f01aa0b3c350817e81a310f440a901e807f14c427081f90026139c5328e1f14620cac1978e17075e22946808d4f233a0c0439b84b701a200fc21f40d58a62139c3758013062210b4001852f0a42099406a84e107de07e440f8477263e384c61a8e1f073a28dc10b8f9f09e22afa06ac4e700060c4421684bb01a9099637585210b0a19ac48d88051fa20de44dc83f307e2099412e91350c5604ac28084ff070e231402744bb8b1e18cc40f40d586da14c4009884703b610843b480270e8e0d143848737087e12ac25083bd01aa1392188c1db0842139c3b48311097611dc4e7877b0ef2135416784770a5e34c4384843f095e049429081392bc6108c09e90d9113228bc5328ff7157515aea7f8a2f0e6e436429881390845135625d8477139e0c440ed800309ce13540bf414d8512053226ac477084214bc3b48f15145e13a474a858b0b2610f426a85678a621376698836689ab3c545178ccf084214843b4813908463d3c7cf88950352135460194b30e1217f406984af0b5e449c06044d580da01a4af144bb8976207a260caa5117912ee25d81db0842000c273852f0cd63fc42c584c089770c440ed84211076350432a87691026136c6988ff28623076c21084e70a5e148428f831108ee12ec5188a2f1aca163c40f8821059e0f7c26a880d1a82195432b842304aa08d41c68aaf2bc61dbc26d44d589aa3e2421f44d594ba130621e85fd05590c46273851f03b6108429787690622108c6b88a1d191e12ee5328f1307ca170a188cd31032310fc67281258e6e14c2020cae714c900462988367095a4a42001c0110a3e076c210852f09ce14843b48003085a010409281cd0976205440d8477104e1dec16783111a620b8416f8393032a18040c844bb98ca0d04211412580820c240ed8421000610b4008851f100614bc273852104b6170c26084bb1bfa31948308555084602041698531059e05fc410812508ed1306001842d03b610843b48d30897710f429780410612000c216825b0b86200c2738377087d121654885a486ef53fc6418a608083000c21680110a3e076c21084e70ed2)) (q (ReplayFast.packedGroup 6 0x53c00880030ed218e4326922d0de24184258843f08ee10f41de84fb0c3a32bc12d886f104e0f34241c10502490ef63d6801304b610941bdc86f10c5053e1bd8003110e00440a783bd09061b742b9900d2191120e0d28002877b053c00180110ed20ef421f8499090512ce31d863f00dd12662b986d5201a50640924483910e1ff41648124877b0deca388002863f13cc2ab91e2829f0dec0018769029e15cc25987690006053c0ae8573110e24bc3f982c9058e155c298806f0a5a0c7a0a7c01100060ef4413890b029e0b3a1dec01100061da4241842307821b441de84990de112ce44395810db912664438d2d0fe60b043ec448386f6000c24182cf07620ed437881430a62221c0d28d8306cd120e172814f802240341bd8003110e0db424181a5069e264495282c7002e0f4c079814f0315120e4438ca10af219444fa4007910e15ec90c87fd000e4452221c5df13fd0dee00887690006221c1f6837b002e0b043fe857b0d9a10fc953812487db15cc1f6437b910e1a6c7f291df11c21bda0a1c8870f6500460a1801102fd0c16207846083eb0b046968dd4835715cc34686dc8323221c19782c9125e103c4ac40118286032c008842d0b0a050c1b684e10006139c2908769008a273c3bd819104b607d429881ab110e0c147cf88e306f6068c0fc852313b6340439b84b7087e15ec3fe8a03058e55ea1bdc143139e06440fa81ab00061da41bd441987ea22fa1bdc531110e0dec1d8943b0e6e10fc47087d9070b1564a384305832206ac4e7800303ea050c3b4813d060a01bc0d2837b8af2221c29887fd0fe60b047f280170ab2155c9cb831f94060d9a182c06d058e06944438dd50ab506ae0c8825b002210b4273814306da004c2c281aa83eb064412d801303e9097644382c9033a34b464b41f5939e01140c88011085a16140a1836d0006139c0d581df910e0b2469683b1083106ae12d877b09c2148428f861f1c2621341d38a2f1f3e238c2914191904e050a0a2d1ff0af64eea0a1c0030ed205140ef814303220b248c9865912b10646298873704b9050e273814308ee1de43bd87cd059e004421684e10a42096c1f781f5035628c40c8839d186a2a846788f9f0f861a0445f41f583ea0b3c270825b07de139c3e6931e83eb050c37881450006077c008842d0ed2160c21e81f518861a2c38581a5110e4e5c03782c729da1fd4152855a83eb000c008842d0b0610f4345814503be221c0d1863f0c061b6a0a1c1450006077c3e682cf002210b427084e703ea10843be881f060a16140a1430587de0f0a0a1c91b146220144a687770eea1484182838506fa050c09488b31036120c12d43058ed20c1412d872904bb10fc2bd861919bd07d641781450006077c3ed87cd059e004421684e109ce14843b486f51036207c12d858507de0c7c0d2825d0042144428e911508860cac0fa8757060b246c518830483eb0fbc2c28521276e0e140958129186a28c4517899d1c36422c4b484530b46167418b889710da16f40fa425d8ed20954133825d19ea0df443989470cca3f1218fc81b06f50c163a98c34804316140108127035625244dc83850eb218c20efc2cf09c2273c23b881b04b6004440f84db0f9a139c2838a2f1fe906ae2c2908b12361bcc3ab87550b92252a0c8c949146206aa0a2c191105a108c27082cf0a3e0f64008842d09ce077c378847721b228bc0a281cd0b0a436449b877b0dea0e3427083d90a42442435b86eb03f6526c24e892b0192126470241df903e0b3c28f819108460e342708011085a139c3b485850dd6201c4958dad038a1bfc385842083771bac2e2419189c20b3c28f83d90f9a0044216800309ce14843b481910de210843be876b10f6206c40f87750eee096c2c2891b12322524518899903560e2c4228cf5063e10b416281df25ea0c143908e0e83570dfc1be8129024e1d4c11e88b310a619fc45f4191859e004421684e70ed2064466e853083533e145178507103d0646270851f07b21adc37585c51c36161451881cd028b299412d4011828a06a40088190828b139c3b4800309c206a40dd80c505fa11dc3bc877b0a3e1bd429084230c3a20b4168814504b607344378827059e0f341ec90d9126e06ac70281c50d6e3b1429881fb020a074c7e3806f120604f445d41ab859e1484495894506fe0df40938757047e2c1c5658806828b1384168877b0dea14841f2853b262a394c93481ab1c36258c62581450933074c4808b0685fb51bc410860f219e0bf40ac8c5e837706a400187690376273c23b864d0aa244520ddc769035206ec38444718dd612fc9c841bb8006183c0018011037610fc0928419910e21a20ddc0030352004427081bb095e2bdc23b83bd08460ec416790d9145e221c27381cd0c72096c1b0c6a70cca3c8a0ddc887087e1da40dd825b06c250343e881db8e6e076a1b0c88724c609d438541bb895e2bdc23b83bd08460ec416790d9145e24dc443843f09c21da455086650cf610f40dd80e50bb6350c39b855703b7477c29841bb910e13848a48ff903da0cac19782c9216106a600880030ed21bc43be876b1032207c40d825b28de193430785ad0283208432685af0186037c167838b09c2108c4168ed915721274259892b0b1611fc61b85d90879004600187690c16004437884210ed621ec326946f1042) (q (ReplayFast.packedGroup 6 0x333c2498f9f11b228c46b28a090b063fc42e8800101620fa4075400989ce1da40018011029e00840a382390a3e0c241a3886f04b6004c1de853100160024216400b89620d9a004c53106ce11dc12d853105c210f43bc877b0dea1bac290876909ae15ec00584b7098613145018041090e12844ce86af015629945178ccf09262c1c468800911360b5c052925b084500262c1800905aa3b72055c25b08ee14841f383e9117e02ac7cf400b8a4211dc3bd8779087a096c17185830dd634040fb81f304220104357800107d2002c109421184b6148423b877b0ef20b8c68081f30b061a0c1088ff10162084c00042e393be385c51981b90081084e12d83e907ce11dc29080ab1f3e0b8c45f83a30d06555a055c25b059e11dc1d384248017160c3bc877b001602c40558211008222fc4ce896b228908460dc8683124500063bc877b14ca28c45178a37133a385c66788ab1a02124c108821303e63e7c8cb82e3015600042d142e1887a1bac290839307be3a145188a2f146e385c66788ab0e6e10fc258842d0d5e124c17082df1f3e22542618d010422084c21b43bd84b61da423b851f06de0b3c23b8cdd0c3a109421e436f9d0a28bc86c8cdd08450d1e21e84e70ed2000c008814f0042051c11c84770dd6147c1b783bd059e0e4c24c825b039a162c1a3810519ba1c243858423090e0714169949b133224ac17b80c3017a49d421f842d0bc6379a1a3c00300221da40a78021028e08e423b84e706de0ef4167849904b610f40e6858b0a3e0e4c3758531068e108c16985fb293624ac82044998a3e004c7428a2f21b2108ca578346877b10f4413825b002655fc21f84bf02fe19ec61c8a311aca28241de842c86df08e41b782cf104e096c00982cf071610f423b8425995e05fa1dec43d0962300c21f87370a623b040bf867b187228d41dc89291e890ee62ef8f6286df08e41b683cd19ba0d1e2988367028b33740a2423989ce1bac28f881b10f62114410825b059e004c40f83df0e1a10b42c28239087a19ec4298fd114620b4c6b28423070248bc21f423989ce206c12d8013197a206c12d851f10420b3c1ef881f0cca214c5188a2f1aca08e4258843f068e10f445185df05590d1e3498102847321ec40f8821059e211428382d308463fb46288238828f008400187690de2108443d814707da15cc43d86d70c322142084c87b108a206c4108fed248608e41a383230ae60fb436e81090dad051e210876900061bc443d814710361f644708850828f000c37884210ed221ec0a3429d952610820a3c72b0e5214c421f82bf25e9040e43d88450bee027c2d68159197e350c508857b2a050086001814719ea21ec01085730ed2540c3b48003002200840a384e70206096c31e814f0a3e33d4326842d00260a7433d843d10f60aec410843f10a2120c210429d8dd60954290883f051f16141ef8853145e25a44368a84828f000c0108769028e1b241f641478206053c23b86f104b60084047808d0a3e0044001876900260a3c31c922d028e0f6c351428f8006139c008814f0042040c378825b00260a3c369836f087e11dc3bc877b0a66023c28f8521085a01046b2829d0702294421e43818cf6282214ec14f02060a7412d436f89ce1bac081825b002611dc3bc877b029e1bc400180210ae614cc28f80110a421da42588747008205fc3a3842d0a66023c034858512360dbc1dc82cb0fee155c27584ab06f70d248ce436f88ee096c28f93e5084618746b882d705aa1cec7098a250d020f9c4f6814d009e14043b2428f88ee1de43bd825b0ae614cc28f85210ed20a3c21687470082359465e843d06de10fc0bf8069195e4eec1dc861c86df178c39b88a30a6253f425942bb81ee33ba020ca2314620102147c51f0c7241840a3c43d187228bc6678d7109f6108a081c003004215cc3b4896c8043000c3b480210d921b1c0a38639245a0a3c08191fd28190a3e15d8076828f000c01086c70d9219943b4842d028e1a2c34a80770b0a0a3c67a82bb85761ff2147c7692502096c0a784e708ee004c7898747145e092c14f87f2828f000c01086c70d9219940a7851f028e073431e828f04b5051e21e87690176040e24c86208177139c375842d0b06199400185210ed2206c413940d08ee0b3c3e8877b0ef22384542843f134e178c6d240218176051c1de84f101760084001810304b600440e68069084a0dec3e8801700de054492f406da0da2bba034c06d00d2196a081c3bd09e202ec010843d085a00440a7851f09ce11dc0818847053b05fc1b7428f88ee39dc096c17f059d040e2c185210cf639dc16786e90702108c147838b074e3e7c47184a5145e25a4125862d0c561d544c380b5025a058400b829d0692040c18044a5935a372a147c67b195e0a3c41a43818cf60e8c6b88caf051f2b9450e40218dea10b421e8583029e147c3ed800309ce1484417881b0c7a33d4329882104b60954167867b07be475c211838d05a60084252886d0eae26f44a6837c81770ef421684f1087a160c0a7851f0006139c29086f108421df440d863d0eea1ddc12d867b094a208416783df150a0b4c17082df145e214c3a984b9137226f44ce894d0a460e0405d828e8a47160c1c888b7005a234476e44a5923626e43158751094a3f42278c003197a004225dc2070e1d12667f287f2877b) (ReplayFast.packedGroup 6 0x22405d83310b522d1c195882d07ae0fbc59780b90243341c0cf83b30fe102e63a29604814b02ec0448331065e16a45a383ef165e20b419580a500960b24683845b033e0eccb1e408b81760224198808b014902de303804b084a12240908017025e0564b1e408b8b522d1c3b4879b28822d12044c1f70dea02ec197882d0656108c168840508660224164879b1a0e1e743c78477033e0844421813d0a421da4106808b081e0b3c86c83991f724a3c0ba8a2f2a0a288c0b78237047e08f44268cf11ed222fc553875d119a23f448d81d3115e02dc17f408b833e0b243b4845d071620cc50e8c8f00262132044c405086602ec0fb8769065e20b419584db011211dc045852f09b202e40cc819f002e3ae415e8843010e44b40918a1d191e3fd4096412388ee20cc30a838b081e117a05cc089080a022c26c8477084607dc3b4882d065602e45178ccf21b220cc167838b060902e6044840501161364297847709b610cc05d842305a207dc3b4882d06563d2c091846101720fbc16783b31d72021c896836e817302e429741238ed20f5c2078f85109e213467882cf09ce19ac3dc88b9154e0e647dc928f02ea3ae447489111446090c09e8f6920220bda05ccf85109e098c273408b811211dc20284db0866108c0fb8769065e20b419581a50116005c15e8185145e02e422e83d71d2102e6195882d0ed2108c044840508ee02ec0d281f70116005c19782bd030a28bc26d843304f2101404484330ed211dc1c58833144e2874511805d065620b421180bb034a07dc0458017065e0af40c28a2f04fa136c16883b307623ae4295852510863e146f1830b07ee199436c85df0c1e180c3e28553087a339c48d908b05c21bcc030804f0246031c05c4185999e436441982cf0716100422e408b817620b40448477080a136c219876901160e2c4198a1d191e06143cb83b104f341dc1674185880a0224219876908ee022c1c58833143a323c13c805d0176108c41681a509b60b4442187a91f0a378c295830b0cca348436c843f0bbe180c3e284710879022e416832f017607dc21184050866136c0448477030a06943b4832b29a2022c75c806f10864fbc29589311fea378c167866502fe1b6473d86030879022e416832b0176069419781f7080a10cc26d808908ee022c3b4917b145e0a7c3018077091249dc433429f887a1ed461a8c3902590616207935b059d02260fb832f105a0cac66a87a5078a0a7c206887f0ca6521415e80170112061462e857e881b1e5420281f7053e10cc4168cd5033e0f1426d88bd07ae02ec21182d1065e20b4195804b021658f42a98017091210f440a858312690a7e20284330f2a210c41680bb084633540cf8087078a1e9426d82d103ee0cbc195840d08ba14bc15482bd002e0a7c2b4843f0216154c068848981ea109214fc7690fca0a7c28544258c0e283a202c81b105a07dc32c832f06560314164879d10e257921dec04b0a710e9e025808f099a181c22d89a909e63d541548ed10aba152c3f280610a0e27da1b7c3ef02590a7e1f7883e83ef07dc052829e868f012c2b7861913523d547a1433d89b60b8e08588bc85c319ec79a429f83ee0312125c3c50fbd07de3b480bb065e20b4164879b1a0e1e743c7813d108607dc219832f105a0b2404780bb0496116c14ac7330bcd092e1958477033e0844109c013288108461eb83ef08ba0ec416741f78a661da419581cd0b5221c43e783312bca361c3fd852108ee0f5c202843f0aba0b3c4188175251e289411f8237047a02640958129154e013c244889881fb21c416491df125e03f205dc0bb1022179a0f9ce0b01ba25820dec88719420f141da8cc921f615e49a59281260e21ca0afc11f195a1b6a097cdb702bd02ee27080a501760cbc0258b2d105a0cac164848b045a06f40f981f71a0e067c097951b0fe104be05d832f03e6249c596832b105a07dc3cd87691112288c6b28d07033e2d7c2a9848b00960b2411681bd025e05641d989a91e422d2430380e50a0620a495985ca83ef561c0a3848b00960b2411681bd025e2d548ef87f710fa15742bb8b5f00de546c0cf845d02b20ecc4d48b490c0e4acc63641f3901e16e20a3c48b05924752097cb55009613842ef80050bde2d3c45688a681d70b24047845a8177138405280ab865e20b453d94711ee21b9c24540a58e5a5812020c04b094204bc10d40218e621cb4298401185ca0cf405f4009904e2dda001d3e9117900060628769000600440a78021028e000465e823908ee139c332869500ee1a2c12d80131e2628bc004842d0b0a1d1c208824b052a0a7c3654009896217dc86e829280031da40018011029e00840a38009000210b4258843f0082096c437940d0fa233140924041887a12c421f8665047211dc273851f00263c4c5188d650e6e14c4760836f18060ee416788a302fd0006020800104b501062cb8009087a000c0e6886f0175000621e8769000600440a78021028e08e423b80090cca139c37a851f0a42004c7898a31145e35946678a0909262c1c000898b0fb61d32000c43d1e2628c46b28a09087e15ec37a851f061214841708041096e0002020c2cf1e2628c46b28a09087e147c5178ccf09263da42c18ff10ef21dec37a83090a42280c255800109860dec211861d0bf60b5450382d713f60be2000cf13145e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44540a18124817702ec3cd842102762a4a05dc13b0a62001c395842080a3136c028887f0ca215d445e40518a5e14343a7864700a210b40008521109628bc4b489e92a66207c2c2897d107d014605d852f00a2136c32a84c080a3207c028865503020d3c0918821059e21f40358cc9108a0f0421182d3154a02ec40e84e70dd608220c0c81d00a2139c0a78821059e206c12d85210caa21f40358cc9108a0e2c40f84e100260c12028c655154a206c99f8655154a207c410881d0cd606045b88b6500a20d3c0918b690b160dda028c65510fa01ac6648845078220845978aa5071639540288ca5095e56c20c0c65510fa01ac664884507822a9440d80bb004e0c44ad8413fa126156a091d061204237d46fe40bb8caa21fc0d281f6813352541bf8b68811332e440f4061859e139c0008761047a1d7c290811509fe02641c88f8f009d0136a538d06803f20b419780bb011204fc2118211003e01340e6843300c220540918601025e21f423b88850259048e09f801f00c22054297804d039a10cc197882d04220b24211808901760cac091804b028e116c09787f710fa15742bb84770302105400941819096515451a82cf139a0ec4360818d2c79048e09f843f0246007c0308815009a0734219843d0176060400984bf240a359470b821f0b9d0606030804d039a04fc0cc4123827e007c0308815009a073421980bb08460b443ff8ff1082a139a030c04d039a007c09f843d04220224197882d065606949808c7d12b210fc1c581bd08ee0184259863904ea154c2f181231bce26745118837082a0002091c4870e221c82030c82d04220cbc0449215027e20b4108832b065e31f40d2804d039a25640de84770846048c1d882cf21b228bc9a583d7110e022498084330f5a0a9442980170cca060436d8f2300c2177c3e28481045a1b8c125422d8f5a04fc416821106560cbc63e81a5009a07344ac81bd08ee108c09183b1059e43644ed8089260210fc00f843d01760b4425f9391043f0c343914123910e18ec90881ab081d0136197882d04220b2409f80890656013423b887d025e048c0d28c7d12b2328475f81bc824704fc00f804d08ee207442186eb0176108c1688208809b04fc09182cf009a1bac0c8c82b09cd013609f8123059e20b404480bb08460b44108801f0fb6013437a819104a2249c104404d827e108c05d82d1003e10f42c5891b1462288c09182cf105a0cbc044821109aa10cc1648521065616e410f804b2602116c11689a50a5e09f40e28255009a3d3ca438ff70489087e21e858b08460b444c389a70cf610fc104821f0702069463e85df085a428c1d84123827e007c21e882d065e022405d842304221354219867b1109007e197882d04220b24044801f019721c421d401f85860cbc4168211027e022419580cb0616048c3018959110e069416491df02ea2c1451d87cb0f9201dc43385db13ba007c268430b827e032c0ccc433033202ea122c8bb116e226448b8aa7048a3d2c5188a2f12362b2c0fd88c6833314bc40e8477057a108a065c433027e0b0c05d84230026032c1679455042204fc044832f105a11dc0cc81a502b206f44ac4199842220b409f847710fa0b3c19782c901120cac185846708be066417f430b827e14bc108882d08ee210c2198013029e02ec290838b103e0c161f786eb0cd61a9c517894713d21234777812902290bfe43e84452696109c42292dd2501032e09f80cb086604fc0098211105a053c04482fb032214ba17dd12d02fd0b0e197882d042204fc211808901760cac10c814723be14bc438887d086611dc15e814f002644b4a2a812c857b20ac16792af08290adeac3892700de067c05b429f8332122214ac6eb1cc219dc33a8a232882389c5698e1707ea216c6804279874e02da13bc4610766181c0258c870849092e3848420842304fc06241f78c1e4aa42d64193959644ac44d4185830a1afc68e89c9138e1ee43db8ccf191e3b6c4188f4b1b2906162188f4e82eb300c76080d30a1d056643f9485108a0b0c67a413f81760cc40e0805107160224197882d06560b2439987270bce16e402581472b0e116cb1e87f7033e15dc037407581462bf2028c075065e02ec1988089027e300c76080d300a104fe39385b8825f051c8ef40eb834a022e30c89a918ba04bc1a380b680eb02ec19881c10aa60cbc05d83310b522d1c044882d08520cac1648075056e2cec2f7808b168a20d450e8a27191e2734247813f165e03ac22e818d0d8615743fb8147052903ae197882d081e03ac14a413f906a28746478f4b144e27344a283ef05b23684777837d0f5a0a2c3fb88bf0aba23ac361813f0325022e16482b7167616a45a3887d08ce0634410881f18e22cba03ac0bb066220b403a8b45194220b443e832f059234bc14a40758aa602ec198808b167617bc19785a9168e20b41648089065620d450e8a27191e273405580750e66179c0a3845b23be023c22b80b68157212c6f486b8811702ac14a4089865e20b419580890b72022c16480a502b21cfc2f3416f85f610f20acc32b105a0cbc044808b05920294091c43f0e5216e205cc2c9199221f412540a58096269413b822c8117022430b80bb066236bc044c0bb01120cc42d48b47011602943c78fc0814b022c05d8089066216a4770408b811602e405285e68173) (ReplayFast.packedGroup 6 0x2243cd8d3110420334044881f267e026c3cd80030132017c03c892b1416202c19390371b7101e604c893b0cd6323c03c410385aa131a066c09b0112000c3cd87331049022604d810b011102a639693cc8113000c04c805f01361bd42cb902d104258441ef810305a60e3434f8141011228c45178a371ed2251c4558db905e6083c990837d074206b40e980a912062354066414197b21d145cb41038006026402f8b33167617cc64f80888137206c04d40e182520f72053c38d05a634344a38e95130e36e4179932106fa164c09381ad113a234ca51409f871a202c5068a0b142a28b410f8d0d128e114c82e8c37139a157c1798dc1014e35e204dd01b10420a0c04c80030b2e038428f842308420b3c29783df013616dc40f866b109e28c47b48a190a622ab400f809e8137000c07084230a3e208416783df05a6108421e809b103d0386a9c80030132208440f921300be165c0708a31145e28dc7b489471156322cae982d307be0e346dc9321292e0bcc1be81ad025609fc4cf88cd121e225482e824281c30264410881f01c219ac61840e1909e1c9c9c0409f8cd6147c16783df08460e3455484e1013e28c45178a371512386c24688ab014e092c47b833881b30f845c1409f8a3e2ae42708a991255026640d814101c2026406c809f0c9a393408180dd199103662fb864d1afa16b204cc0e10c9a183c06c82ad0131036640f860f10f6193406c857b0dc206840cd8cc90c421564470409980062074410881f02ee0dbc00181d5034e02649298bba8133038440f858b0006208440e81d5158a0374664946f0716030c04c85eb17362e645b286e50939070e4058a0b191e4f4c33d8b7f16d2303474241778a3e096c211843d059e1df416985aa8133000c4058a0b191e28344a38821103a05dc04c8377109d026633d8b7f16d2423c1c683df2936189404c4177966e19ec7ea40e182ee03820d3c33b0461050640d864d0006183c0a081a710f6208406c857b0dc206840cd8cc928de29f41e58eb304da09d424f8ac528121fe406989970385069e0a08177a7d2101a0a0c60f0006007c32680e1103a21ec410881f1caa42dc0bb85210a3e138421f825b0846139c16781a7087a09a482880dd199251bc17e877d0281069e1c686b31f6619ec5188a2f146628dc5448e1b128e22ac07391a126420df421c8281024e30ac11f8237031a06543e084bd217e15220bbc17717461cfc3868be882ef038432681770c1e0ab4001864d04d2069c0ead21f167905de0708821216e000c72a801f02ee2d1c5c78ba3178a2de42f5838d1016283468682f301862b120bbc60f0c9a0ab400188211caa207c40e860f0c9a05dc2d781a79042000c72a887b003e030c06e8cc928de0e2c75982f312561fd464787ad129d05de6cd826a822f4e4c70040e18c1e19341568c728007206c001401d86460c9420d81e9034e087408b4003803a3fb432a800302ee0754186881d01c2000c00e8fed0caa07540bb929715a218044058a0b1a2e323c1dd881f07920f841bf92fd070d0f865ef83df16d90f265058c8f060a0dba1e2cbf707be2dca151cbf71f662efa00ec81b0546037c1e2801d10ea473400143c79872212c3358bb8878b193430585ae87670dfc9ec8bd6803b007469984f881130224816432f87221ae2151c2a31a8220341978002874f03942eb432f81be0cbc4d543918cce19ac5e24387973229745dd42a3903a206c24a82a286ff19ac9e941098212282a1bbd3810e7e4f5a151d3d505450c1665c8fb317710a8e94b86010006038440f933f060a3de4151436fa5162fa2198d0b719723df44a743058cd60a8e64f940682ef037c1514003800605dc6a083c7101a1084a6e8a9283ab3fb41dd87a5095e3fac2d941778006037c24a84851fda0a8c1124109991e4f4a001c81d07862b44270851f07ca000c3be81090c8605dc21e91ef10421f320bbc52f0212190c270851f10ae28c44eb8d41078e000c3be800108424a442438705038a3912084c003293a0892001c81b04b6042426d8003108e13e400e8a911fd90426270851f01c2206c3cd825b05fa208429787cd103e314470e81f90a610386084865501c20c141958a7501be125419881d50b66128c9c680c102ee045c10e85e88663042432a80df05460cc454889aa86672e3c19f8b2a854712a42da40e1860a038427d90f91e1904261828fed09290386326832b10f604247f68301108a038466441098c9a2074182832b0af21e8443d881b02121fcc3ec82a321550cc61828485060a089453a80df092a184c13a8fed1a821132197c3c7215d0c1618586b1060a0a0a186cae117090c2e1998c150a3d0c161e48ce506650b0e0d2860f21450a3e00792e31321092e03880cc848b19b4553422d87c2134a10fc33b142e22ac1d0896e84231484551838712ee1c8c39b849a83ef10b42c2874f0002148447d891b13da26e44be8760837b138456382ce8333018443d82250d4e1994a36418187be214c1478a2f046e27a4a9940618176147c3dd86eb0c7a1934216858519ea09543a780010a42060448d894913d61d7ca99850110420b3c1ef828f047e1a04030418190421eec375863d0c9a10b467a82550a420b3c3e6828f0cca19ec65e843c817721ec3a780bb087e060467a90fb0f461ca421088210905060621f82250f36)) (q (ReplayFast.packedGroup 6 0x8742cc95a903ce0bd4211421d9c5e40f445941c78cd619d433b8821059e1f3411e908b04c906a6742883e8333139c375852f087a53fc2c18821145e087416741818c3e2132035c06b080e1cb4001803511ae2ebc84d873500be0406ad48b2480d7307c5058c8f205a4dc4742872d1fc101865be85ef170500d640e810104b6139c0358061000610b428f803510f620841678013103e045c332867b087a51b421f872908421e6c11c411789ce1bac00085210301040640e800302022ed4035887b03521e6c40f858510422de45f88b8f006a09ac11480f9168e0e34375873512321274595892b01863b046dc8733038a0d4c5d187110af623842508619009621dc18f4101820201ac0d4882110f61e6c0e387350e662c545bd92f5058a0afc2bd88e119ea1f64422855928fe3aca080c06b10f606a43cd881f006a2084001824304d6161408b85e50be2092c0cc821f1d0a28bc080857b11c21ff47f2829b0576005a080cb330202104a10fc455197a1cd403b93c9162506660cc94952a762ef208bc11704da202cae481a7043e3aaa136ca0b191e4f4c3328cbc822f06645188cfb101657240d381171d5509ae03581c70351090e03581a910421e6c43d800316ce53d41ef9463146e22ac39a8b1918a22cd4a4b82a90e664bd45c841a9aa72208440f803500d6000c0d495df239a484cad882430bca1c9c5dd8247a7922942121c5851e4a0d8c5068fc32ba506a601a81a900d5070e1fc91cc8353473442c95b083334f4c33d8bbd26fa2da2095cbbb29ee30e2086c5e52bc1039e5b38b3529ea0f7c0b19462806b207401a84e1000610b412d851f0a4201ac00084e701ce1e6c41081c3059e1f3440f858500261bac0dd81bd100e246c2988681125627ac66e8115072e108a073c03509ce1384001842d04b601ac3be801310420b3c3e680e7087a207c2838a2f0331039e030887b0b0606f411286652afd00d640e803481c3323c61b9141129d00d607385b700d6000c41090b7103e04345c78bb516c22fc45bc83350b0a0b640dd86eb12322014595915d006a24ac4a681fb2a561bd46288b47071a36e4070849d06fa144c11b87d311b50436035881f104242dc00181a9021a2d3c5ac85850dd62994518891b1caa1cd46288b10821b043403581a903861e6c40f8821216e21ec359800304863954123812b0b0a474c1258e1f129e356c518424b8f5a2384a7c412b94be2eb45b38b3529ea4d741c68f8d1c3e28c44b18127025204ac0fd81931e91091e5068a0b1a1a323c4a7870b28ca413c770424380d606a40e3c79b18a21e9ca1a41a9abfa06a419a810c83533c9441090b701ce000c40f81a91456202c2c285df22a6574a0d4d0b7141a282c647935d129e1614a65946481cf207407341178af623840258619063d039e03580e70386208400181a9176a2f145b08bf10dd6045a0e1c01f18a20c2a0d4c06b01ce208485b879b10f6000c0d4857b11c21ff43d68fe505520a6c4a78017146228dc2ac8cfb1156202c2ef88171ae63a2a0d4c06b01ce208485b8003012a202c5068a0b1a1a251c647935d109e253c98b9465038e070c0d48ee0838f30dc647882118a24afc40f40e781ce54aa08bd34316f1039e03595b10af621ec00181c7003e039c1218a0b022e323c31e882127a61994abe4117803e282c6479407022e19ec33f8a63174a2d442c283e5048d090e1258a2a838f473403595b1104242dc792810d103e000c121884d146233ec51585850496246c19a86fb1ee2025c0e3424ba11a5782121c57b10f61eb43f994ad1991057e67a815e83530e343c040e796fa2e1c5c28b7f1696580c598406b8006101c03580e70a3e096c26d8243103a092c21181a9059e01cc01041a987be0b4c0d4424bab520082121c0e709b6096c001861f09c2090c21182d1103a06a60d484e68487039c26d846b080d039e4c18821080e000cad4881d01cd08c63458cbc843f03dc65e8cef0101039e3968bf717122ebc1e280e7168106b6025906281cf4dc44268a2f17122fac5b986eb02c616147e14079ab52101a039d23f08222942035c079080e039c41081ad103a000c039851f04b610b421e84e7010e0b3c2c18e85145e01ac21181018dd63f0a039c21f0b4a1e94255807280d71e9c2d2806b0201087e0d381c0835b101c0d68821103a096c28f82cf07be000c216843d0b06136c2738f85145e1bac10ec7311f860ca20d6c1ad208507a60b18a0d109e3a1468689470f0106b640e8c1f1042000c608872d177e0f14a28908c81cf101c073801f2b520c2a073c4070d66000c0d6851f04b6136c216843d0c3e138441082cf0f9a039c40e84e681cf160c2908f8503d228c45178a370846386c84584531156364407480e7112a56a447591b50a6107a67c2858303ab28c41689100835b207c0018c110e5a2efc91c962b054505de2fd814b0a6105060a58f808213160c42684ed2bee105a066cae92119027eb158e8481370cd47624099962e052c5a64079ab4a1832001c81b103a01e412d80030846147c00084e710420b3c16983df00263a143758f8d28c228c448d8629103d01e640d807881130f641c6880b013e283450a8a2d043e164c2c88947139a157cb0b8d7880f3000c04c805f013601e45988b8f10422d8c11a873316f643040028a011016207408440798136) (ReplayFast.packedGroup 6 0x9fe077812e84f3000c164887d08c6156c8c882a50af23284a1691148177000c05d84e6848b0674204846480a32f545ab8d5316dd0036001800d07823e94203400d903602a426d8003001a03bc45e400d880e02a412d881d010e139c000842309b6000c27082d10486003421f836500a2181cac3806f033e19240ad8278801b02a40064243815208e619e84068153206c82180030152063e01d95a4815302a440f40b1891e1ae435e8c0f00ae028a054c0a9000608e43968bd9175e19ac2c2818f17d602c41a7875b1fe102c62c285ef0cd62d0453b801f16b6202c4fe82d1141a1d04229905d0161063e054872d17b208e45d785ef1682101c3a7879500d640ac4058b25003e5694001958700963b04384818f09424e3205bc5fd016d08e62038207821656920afc2a1040e20e2077c0f701de0a7c05088ec81df181c61140b781de2efa054d0430472177c0018407048602a405b827f069e1a3c83940b7815208e42ef84070486000c8498f0314a20252054c00310fe208405b81a5015209140014159975e17c45ce40b78472177c2038243000621fc14d81a506ca057c0ac86e10db60a8c2a780b682b3000c87d883d02b10a8e00181a510fe1b8436d854f0839057e0018365034a177c43f809510d6012c0af4243800621fc32693e90b5a28e4257824284ff08e4001887f034a0d3c761882126a61794998424586b63b0a11cd043080e2084122823904fe02a440e881f0e5a000c849834d26e22ebc5f5875b0b0a1bac48e8987125228bc1518a51177d0a8e33d86ab233e214a13fc29b04fd08e6203881d103e208412282050b0a08e44c1829b003e3954ab0872d26e22d6c5f58ed307de1bac49b83171fa203943328d0b2b490a6e00183c11f4908e640f8245103a2084102858526e208e45ad8bbf17d62dcc16c83ef18f509fe001887f0782416c1a281e5059a068c69e42398006101c40f8821103a08e45188cfb10160cac00f87a71b02036c69e4239956219ec5de823916d109b659a8583166d09ae2c28f5284731ec411c42658cf62e4a122c40727d25692121ccd5222908e67fa86788467578c2984229955a22420f3d5830ec102c664a80b1204639f20e9c66d02ce1af20e3c8db154e03b44a841179d2a237c4c340a78cd2091204ec72716de2e145ea8bab16ae161416c93591b9a2832001c81b000501ae3358585141a282c50a8741192a25a464789cd0036167431589ad1fa611b44bf4035969e17bc5aa4003903a01ac01a80030a3e207c216852f04b619ac0098117107d01ae01a8003014e01ac1aa8fbd0bde41fa035c0a7103e027401a8003104201ac5da8bf1038e202c02f95a90665071e2c28a0d192a167c06184e901f21104829406b9042029c40f806b013a1f6c01a800303a61614114866b03ce202c02f81c7170e0dfc5188ff10e6a26744e2926b1629071e37a833f038e56a459141c78cd6071a114c035013a2e0c114880b00be0cfcad48b1e845300d4410881f03cf282c64783b283a72ea45be8b671bb628c467d880b00be0cfcaff41998cd632e434389b711ca02c44e48a0d0d7a10bc40540b18b0a32540cc40a7903e01ac04e879b006a000c058940f25e2087c1198a5f16fa4b645a7822903a6079c39a83e5145e2c6405395a9166908ce2f7858517062d547be83e5109a1bac39a8a31163e246cad482d11271074e978940f043e297c5d48b7d29ea4b645a782290cd6079c39a83e5146228bc51b8b191ed2386c4f488ab2b5224e475082d11f6a0e8410781fb0b26296c0ca891328d502c640f806b013a00d4001882101622e3c5da8bf117be2d845bc858526b20b6423e40b1a16e1bd43ed8233066228c45178a3519f625a44e6880b0c6e1614058866b03a616147088cb884672ea45be8b4f16ce19ac1b5422997522df442b8b4e843f2eb42f78bd6836f009c91441b3970653fc5bf40b5ab52302a058cb8316aa0cd464f892c813b00d400180b10a5e10b43be8421103e027421a85ed087e00d456c80350a5e000c216858504b619ac2708f3b107d027601a80b10a5e000c216881f04b6108403581b30a3e1f6c2c2866b09ce14840098f151fe21ca456e8a31145e28d452180b5133a27a44e68f870b3a138ca9990790d72124404e81b70466013a058c0b12a55071e2c281c7146228bc51a899d12d227342ce81d38c561ae423684ff09be14620e3c5851096213c4db8a210f8210bc62286bd11ca272c4e4899d033325a42cf83ad226902c6a9c8f25033200d400195df03a6087c61885ef21360d8c19d91cd25861c9c5378be1038e3c4c5dd838f146228d42c187dd0a2226746b2891b139a20842b280b11c5e2dbc26182df13ca22547e685a0843f06645058c8f0e4e3c4c5f0421d9e262f5a0e9d5df03a630c4393935916ad074e5058c8f280d019ea08806716ad06660cc953883532b4c18741998352066401a80032bbe1f5c0e381d307ca57f20e9c72716ae019c42641c7869647320d4c1990ce257820ccc035186101ae40e806a8123270452540838106298a035c035205a000c03584db085a101c0cc87310a6202443978aad087d0246035800109b600d428f902d010e139c20381a90e6214c451789e92a6628d44e68a311ed2000c21686f50dd614bc29084e101221cbc21f81c710420b3c3e681bd047e08dc55f88fd03a6))) (q (q (ReplayFast.packedGroup 6 0x32c5f442f797762f542f78a6f256a0ba654f884b0e321c4c93642bb90c210d213cc2eb05ce34544e2413babbe000c02b92130e4e2f9c5ea902921362dbc6888a0c80af04ec210805710a1079644381a5254a294202bc00303ca007c09d84210dc610b4211847700ae0aec28f85fb0a62091c357926880af15ec0f280570bbe04ec21086e308460ba417382bb0bf614c402584f5090e09e40018477184e1c120f2c13b0842079442842cd85a60b441678a5509c1079602b813b08421b8c21681e50576000c21184770a3e187467182bf8b32366215dc13b08420ab639585310547029498041e5800604ec21080570e5614c421182d109c20b4c167857b0bbe11dc13c807300963dc41a995c509ea0c7c7aa84c91dfa56ac6cb851f0c3a20cc4d286d903ca28a214dc88707fe4c0477e82c9069a367413982452246265a13cc2d3023b0a8c167405782761084428813b084210b42118057068207342c2857b0dc61cac30c853100960de427a4057827610b4211842100ae007c13c811d0b06161414d843c823b007c195842d0846000c37189191256287423b872b0a62047485486fd0e0230cc17b851f07160e6444382c908be0ffc167411d818618640258f71048e047425b843d01ca4e4213cc42d10060b4c17582e7059e000c23b8279054720ac0004279a2ae26742cf4057800604ec210842308ee015c13c8789075207441788f6922ad09e602b813b04f21082052c2c906ca029213cc72b0a621b8c216842304f20a8c2c282ad0006147c2c285b704b611dc3598d71048e288c50e84e10c3e386c6479059238229e2156c68b28e10a8e001842308ee246450e892b053a187441986ff05e10a7698087691c4d09e600184770542096c3718521087a1abc2c18d691462261c48c89a7133213b47c3889924d22a9c28f89ad0cca51c202bc0030276108439585310af61b8c211847700ae1e240e8913f1446275c38284870c323c6a02bc13b08460b4427084210e5614c412380030a4211dc210842d05460b5440180571e9e032413c829c8547000c16b82d5100614c4210842d08ee00b4151851f055a16844ce9268855b000c21e82d109c2200c23b80c30c32012c7b88353023a12dc0728f390b990a8e16884e105a60b3c4f1853085430eac0648ce284f30eac13c859e853b3494571429b8d161cf213fc3ab0192435213cc9a3133a24cc51182f90e0620da09dd5df000604ec0e688231e4a1c9c5f3804514e2090e2d482d3104e2dba09dd5b100061c9c5f38be9242615ec8e682790bfe04ec0258f7109ea132c6cb800f170a090c49b824716ae07ac38f42438006090c5f3413b8006484c3938be714de1f6c09d880b141a436469b817f16dd09e600192130e4e47342bd8be71776179430c813b0096202c18f8a0d1dfa090e66790d9000e07de4158b6e83cb063445595ce8277069c00894711ee2122c3738958817724644e9892b0b361c12049c58324da024c64d40b99016282c68b8c8f09da2a52043c80b0122014669b8a0c801b49a45b1400780062e145f380451865000e0288087103a02ec001808701721e6c003800d026f1cd485640a9869e0862043c087000609fc09d4087903a206c40f813704b604dc04388210f9a0b3c054852e826f206c410881d103e021c0068735163e2cac5918b1116322c4c3358585200902a6335813e810f000c028887d02760f0482d8345015204dc04340a980a204ec001834520b60f0443e80a9026f1e6c0f28137108904ee02880b90276003429881f71a660d9a0fbc13b0a5e207c40d825b0cd6108c41082cf05a6207409fc4e700261bac0fb413b9042003440d911d027e04ea0bdc5910b26225c4c08195014e18ba09fc81b104200348299571245104ee006907e8173021c054c00d2399021e006829c80a302a4452800d810e0034028881b04f1014605c8003010e00343cd91910592014415040b98006021c006879b232221f4164892f069a403422f8d9f19410146001887d017204ba006c00d1036406a006c087001a000c09d95b1048500360438847027e0034001887d078232c41ac8449104205ec664829b05fd003640f8243001a04fc4108005003e1c9c028429b800621f4097413f903e0a8c04382ad00060d341218847059221f4006829b0782373ca538cc9027d0ab6001834d076a0ffc56442a38486021c3c88003069a0b2443e892f2322403422f8ca10aee56c214dd5e11e4a211c3eb867b0b161c9c59e8fef16dd090e40e877d04860a6c006843d085a160c0438003103a139c42387bb017620540de80b911810a6e121842d103a1df42108003069a003421e8583010e207427382c910fa1eec39480bb087e20546978ca11592119c1eb83ff201a3f44167892f05a63324224842284872084167881d0efa0a6c21182d304850a6e001827f87824b42121c0870006207400980bb001a10f440f867b0b16208416782c910fa3f441048d2f147d021e05483c3001a02a421e8243085a160c40e84e7010e09fc00680a9087a1bac410881f0cf606f213fc0a90006101c4ab8423103a021c2738243001a10f4375881f0cf6208416782d303ed0036001800d10fa0b2440d829b0f36464413c827f0543000c43e879b125e40ba13cc00310fa20743cd827923bd0a6e001800d10fa02e413f95b10006003443e80b9044a) (ReplayFast.packedGroup 6 0xc340248421005a208c3be8faf145222ac0e6852f061a208c00084230682389c2c5843d0fb61cac2988729087e047428f80d5056504760e6858b037e10f2024c3c5000e096c210802d061a187421185210b2e01245188a2f1ed2333c89f94871e9e20cc44f86ff11a6399a024c51f00922054510884b059e20ac00940498a3e14bc25a8ff70e521b8c186861d0846165c2db8071023a30cc51189d707a6139c0098f1514ca316c92883e700922a9c382891103a2072412043d3884614bc28f85b700e20da21e6c8c30fe904762db811d00e312d418682d321b23a141ef8a21126e151c1ca85c300e22aaa1e2c007078a108c016881504b6108418683cd07a3139c0098fac879b0da439585310e5210fc12d830d00d208ac27043c5800e185c0038421078a00b21e5cadf241622fa1e4cf4b116a212c426867508310f16394872b087e06fc2984069a1b224dca2a871b1c75009618690d9145e213c44283d7004a1382001c00300d10ac600182b0817b000c05e43c38006196a1e0c00313190eee00188f28227000c08943b78006223203ec00300f90ed6001939882fb000c0be40478006011a1d6c00310c90e860019026873f000ca244397800648ca1c7c003273d0e1e001874686ff000c684437980061cea1bbc00313f10dbe001935e86d7000caf24363800619ca1acc003258d0d5e001930a8677000c308433980064e0a19ac00326fd0cc600192108653000c53f432580062fba18fc00309b10c5e0018496861f000c5af430d800611da185c00317190bfe0018b4485fb000c5d942f980062fd217bc00317b90bd60018bfc857b000c5d042a380062f0a148c00307a5095e00183cc8487000c1e8421580062f9a107c003165107de0018b7682571e243c34007880e000c3938b3d17ce00b400381cd1046090c792804502562e146198a231c36246c2c595b1177607dc65988272ada03945b78d9116ad07de00181cd1046090c7928b3d17ce01145c28c331446246c2c58bbb005a473470d8f69155a209c1ab412b80061c9c5f38007104601147928243039a083c5dd858b1236288c001883117cd001e0018727167a2f9c5f48257170a0a440fb94f7008a001c82b8a1d16de323c095817e83ef1c9c1488bbb04ae08545f4802d03ee269c5068a2f239a202cad885df0af63dc402595c5096e023420a867b0b1650442e8893d01ca26d2148c0030e4e2f9c12b92f9170a08543598be9167a29bc2db829129ee3c945f08045000e289450e8a2913da323c455875f21763c4c4c7853f15462324280862302062462148c02d0b6e1c9c12b8b85042a1acc5f4859703ee2834517880b21764b0c20a8515136217d20fbc0030e4e2cf40fb8be684af08548e682a32b6106064438180842b000c3938be717d22cf4537802d0b2e2f5410a8b8525f20a44335816509fa35c40028ccf239a095cad8429180061c9c5f3821525f22e1459e8291000a36ca148cbe9239a56c412b8ccf082a001a12bc003170a2f545f38a2f155a2d5c9e29410842b000c3938bd517ce2fa459e820f000a2eec4058f6b141a07bc0fbd0d903ed083e01691cd037e56c2094c66b025106fe2fc82c900960d94245822b115a116c10088a68013000c1698008832f3aeca06919b0dbe0b146c38c3e830318e43458f228177221c3e587f30fea15cc05d416da8e2003c147922d201a1e4c163940882c7000c505949b001100364058a0d19f643640064059a8162dea02ac003171a29fc5bb937f05a60e340b18e85144233c410a9497131e10e41428535123e0ad402a8059041e446c12b4129942a27345058c8f141a333c41887690155045e12a81d1073e48b48a580c325121c12065c3d71e5d02ee1608016814b10d405d40578b0a045a016c4070006015c0658477084610b40c08003005a007c18480cb08ee10b402b84230a4210a40528847039a208c41385850002139c3be82cf073220dc50e894512ca0c6c40a81bf12fa2b3c316854128b204a414883fc814b032c21088510196015c12d8429005a007c184842d084610840b6819701de02920cbc0030dc611dc2978521102a10f42c18ad71ad255a442789ad10aa2552016c003019611dc2168057084600b40c0c51f00fa00043be8181039a0d0453841818006032c28f80570a5e11dc2118d71143a323c03e84e70842096c00987290e5653fc0c0843f0a622ab421e40bb8006096c2978477102a0edc21e402d8196089400180cb08ee10b402b8423005a10d405d81cd1046209c18d858500021df416788070732547a05dc0030196108c02b842d005a10d416684770a5e108412d86e302da13843958531059229040e282bd00023ebc05d8a230b323da417a416d886a0aec052ca55046a0b3a016c42308421b8c016887102da1cac29880a5025d05b600188230682000423b8827059e0e6441b8a2306361aba016c00308ee14bc21184210e5614c4164802d028e0294025848b06ca116c52087f7134a0804a8d81c524821574a688f93031a0b3c361882b032e2722016c00308ee1084297825b0e5614c4371802d01de10f42c18a971c6500b61a682c90846108440182d305aa0b5c167816d0b3a55d4016804b04aa26920b6c309085226640b6817e827729545b640cbab62577c001813b003e015c02f872717ce2f5459e827900220b2443080a505ee)) (q (ReplayFast.packedGroup 6 0x19f42748ac304c72afc0fd8d00811f0db4164940f02760d9422d81470242023c1db8577056d06a62db85ef101628345098a0b13be323c61b826306520bfc7fb882b064a1bac7898a650cee295418782d1234a06a44c388a11a02161c4bc87330935098e2f782c9025205fa0d8ca0d199e20c441a82670bde282c6478a15139a123c3a08c951aa227a486290e100e21bac3dd8a65026313a40ba813112aa161c1e782891b7d01c62f78d511bf62d6457e867d01450096214800d00e2009421a880b04c206c459a82ff0a6e2cda0d8c4351016282c68b8c8f05a606c4151835905fa557c2b2426196ce07dc29b8b6880e32cec17b8b6d21b22834405893b00d20aec5aa402588520034012807114962cd417f8b2f167e426c2f7909f141a282c67d885d0cba1de46678c8f0cea425c55b8a6480e301c40d8832505fa17bc4058a0b191e299419c873310c20af2038cb6703ee1eac5298b7121361d043758a0d1426282c3f48c95199e277c6478675026220d45328973117e4384399828d258a261a012c2c9022e00343c78025166a0bfc49c909b02521052012c74f00e206c417e85ef004906c681490d9141a202c034940f05762d3a038c74f16ce1eac012d09b00d61052006c117001a0c34211825b0a5e009401382cf00e21874186817f105619ac5794071801a045c2118025004e0b3c297825b061a01c4059c14f016501c6298878f09b90096297825b004a147c03881b1059d096641584e700024d24a7f41b18a5e096c186882b029b0004059c01305f501c618690d907be28bc68f8070804b0834297825b0a420c3437a87db004a0db4059843d1056139c0a7801329fe1bac5188a2f1c2e333c4f48f4f004600bc09887611132243c4f081b11a0212fc3a640b3804a0db42978521061a165c2db8a5509c2098416884e7029e004c375912d029a28c45178e1b1236333c4f48f4f004600bc09887610ebe016c4878479036223e40598318829b44b437582d11fee3d2c53283cb07ea22e40988a23144a3da448d89ed0b2a1d840a6825907520bc2098cf4f004604c20baca0d1416333c6478f4f04d10096164852f061a0b3c86c89c9145e009421e94ff1bae139c3d6878f0fee34c42ae86011d3e1052012c2cf061a4364517802509ce004c78994550b8500963c78c0304c60092006c00d20a60034013922902ea00144058a0b20fe323c41582b282eb003483f800d004e0a9c9148117058603740ba42c39416323c41580dd05860c9478a817e858705fc5058c8f141a333c335884b28523a4c53988b529f217cc3a042a7801a414c0068027054e41fc914882b000a202c5058c8f05671cd459194ff16350a9e0068e5f001a414c0068027054e0ab639a820e854f045c06e893b022e03740ba81172452037452a86f50fb628345058a15199e323c4e6903f1fee0cdc7a5867d117e27bc0bf883128723a7c78a851b0f1509a60178023079222ca110ca0b191e19ac2a18cb882eb40fc40540dd895a0a6a006c0dd001a00144058a0d199e05d45a38b3b166e035c23d8f6a82eb0034002880b141a333c06e817505ea35c45c74175801a00144058a0b1a2e323c06e820d0fb60a140ba82f7073e0a8c0d9885f105601520bac00d000a202c5058a0d199e03749f08c8f105635c40ba41b386b23c4c192417583662e1a006c0dd062e045c0ba800d1d55035e9f082fe801b045c06e831702ea047408b80dd062e05d499f811701ba0c5c0ba80d703a2003414d893b105608843b4817f0cd645ec5179406844305d425784a71d8237741628302801b0c9c00641979b662e3a06bc11701ba0c5c0ba824110162834667819704420a6c25784a71d463b046ee80e3058a01bc06b89068483177c611829308fe0a6a110cb63064e36ca0bac4ad0bf2232c8ca8d070a7a43dc03786cf044254ba06ec0dd050a3aaa06ec11701ba0bd40ba8359000a202c5058c8f1e260c943c78d31023905d606e8117053612b408ec7330579037608b811d04820a1406e8005101605d499f40dd850a045c08e8241056612bc1d880dc82eb0b24156817e81bb578c99f85fd06ca03740cf826902ea1fc4322876907ae20c450e82a712750ace14d8116855b04a449d429b8bfa29149d042618f1e22c47608c03095e0984af14285924e045a120c92729b6074686c8a0d101624ec2f98ba3039301a45a64131805e22ca08ec117023a03061ff834d02423b04601938d01a603043848131095e578a08ec11d032f0b4c1cc90d9141a202c2ef80050e8603dc1498f6f0186338a08ec73304562d9208bc007022e04744378421005a1cac2988729087e15ec305819682fb21bc20587730f9e306a08bc00704b6108c210830d022e1384168817d0a3e187c29d8e530e361bfc9a4884c82fb001c08e84210e520ab421f4117823a00b400384210e5210fc305872b0a62096c211830d03920b3c0e8851f0c3a090400084e7002605f46198c5b1446287451489d71ed2323c4558117131e212c532853f029a0b5448a42418846096c298860b03920da20e8c60b053507262bd87db061a43641cc8a2f0392147c4438efd26020d343d6884b109a19941eb82730dad073e2bd804b2b8a09bc7aa94d883930b4c86c83df12ba28bc4279197109a394c4c78535050a073c0e88d38837f0ffc0d282c3069e553208ec407000e) (ReplayFast.packedGroup 6 0x3254667812914962cd45978b3704da42342f285c11416323c68b84ed1eee2a5412a865d09662cfc035819d0d221b72094d0d9025104ee443857b145e51c400786650c7e12cc4258d070f5a43ba094c88725a6294c5b48b67211a17940948a0b1692323c09d946501ae21340a182c926020d341eb836a8277221c2bd878f00d61c2c0ce8691081253b4052c4b30db901563ed80a500aa04ec75587db001a029402a813b1ebe1a2c2db86b329b632f40a6405585fe0154106833a8277054c006813b1cbd054e006868b02a6003409dc13b022d053685b814c82a748a40348735197a2c4209dc5ff0d1604ea0a6d0d9145e25740348f771696263c53c413b8af6486453495e2814b003408b80b31d56045c00680b3023a045c00680b3082a221c3458071014a2a2c06b880b0bbe115467c81a505a643641cc86db126e28bc31f84b319c60b1c061811901ca450c01c8d070799035e50690d9245102960068887022e0b2406b87691a0e18fc0d187ef0bbe029440540d78592003444391df0ab60a944ac40b3910e1a2ca3680b30c7e341a059c8870d1651b497a82c7096501c60068117096201c406b830d0846096c21f851f0c3a04ec059882b087a139c0008013097e20cc5118a1d14523da470b8c8f1156340439b898f109a06e4140831307ca323209dc30d0a3e045c21182cf05a643647298a2f038a3a146aa801281af05fc06b40b38c7202ca084c6390261035e038800d022e12c4084813b00c602ee5068ccf01ae02ec08e413b8c72045c098d2bb1d82420a084c00d0c72045c059c5f722d21a2c05981090bee0f6c0f941099a0e054c3f740b38c72420a038c00d022e12c40bf80b3059e0c34211825b087e43645178125110e18e4038841509c20d8427340b3822e0034258811d001a060408b84b1016605fc75584b101cf02ec031c80b00c617ac7f140d98176202a059c00d0c72045c2588071082a02cc4058a0d02fe03645bc90d9168d03665058c8f01764d5c59740b38bbe02cc86e8e0b25760f6c1dc40bb941a4364a6d40b3910e177c93c8868814b46a4a328da680e30b2431c834d034a221c0d5900d08c901ae3c780ba80af0294216403f8ada324456f913b117d0096028880a801b045c0068025004e015c186842304b614bc167803f0a3e01f40a6403f885a14bc18682cf0a6210a401f836909ce053c00986eb106251045118a25143a267470b89ed191e408ca998ff729fe3c4c144867712aa0844168908a807f10b4297830d086a17841668a55007e28bc667882b029e20c201fc4e1061a14c47fb8f4b1056139c0a78013007e1bac41883f51c4e288c2c385891c2e084202bc00d00ae01ac17a8b4725e2065a035c02520fe003401280571f7a009c15685ef01b2011a02bc02520a6009483f8025055a003401280271f7a17bc4058117213e06dc72f8a0d199e20d413385ef192a354437a87db1e9e01ac5068c95199e20d48708f4f04ce17bc5058c8f142a2734247874108521bd402b81b11fb601c202bc5ef08520c24110817e804b0034012830d04b6015c28f861d00fa000400994412aae0f5c30f923f1029015e216852f061a015c41580b280af14bc1868423022e0b3c30482d3073243647c98a23144a338c51781c513da031c8dd8ff71aaa139c00986eb1e2a299484583ae804b003408b86f5004a2ed417a8bdf15062d1c97890292136429c6d98b79141a282c5c78c95199e27a48628c3706fe20d413390e100d62fc43758f9f160e13a44a983cf157e015c2c390b914aa2d840fd83151c5605c41fd807b0f7e08ec6df406b8fb61d3c6fd851d0b3a16140bf4025801a00940358b3b01ce0bdc59d8db31705039e5c182f717520d545aa808f83d6395a035c7db022e0034012806b00c2023c06c880b1416323c185836d033205fa06cc80b142a27345058c8f141a333c64a81170dea1f6c84f8d510e8220d4247826701b22cc424990bb19ae22fc6fd88cd0a3a223a06cca0d199e20d45058c8f142a27342478741192a35444f4836d1ae243844159429262e1bac3dd8f150261023e1d68b3480c317bc0308355166a0bf41d18b4f07ca14ec38d8e1280d708340358b3b17520bdc06c8b6d29262e0c1ca90d91ca6031c4ae8a0d036a224c15f880a80d7083403580e7101628345058ccf191e035c1d9808e81cf17bc03087ab05fa0594073406b841a1d3c03585ef00c2503c1aa87ab0b4e0bf49d183a322fe22a2035c80b141a333c06b803300d6023e9f0805480670bf486c8b66804b0034214802506da112c0478435101628345098a0b192a333c4ef8c8f1a2e020c0198b3b05ee2ee48df8f4f2396349c4158f7d17ae1bac01784e9021222dca8a81028253202c5058d17191e13b45068ccf1e9e343433e95f71d922a52019c00d011e10d44058a0b191e0094225836d059210a408b86f50fb600cc09d81b30a6e04a40d88b36827710d4405874f00d605fa019c00d004a112c04784351016283464a8083142a27345058c8f199e10a43ed83ff105606cc84f8537106a099c59b8bbd07160eac011941900b61ccc0c68032811f0034012844b06da0b2408b81a9043a28c467d880b1276023c09d840108b50876012800d089606a44158bd71efa29ac17b8b3b022e087442683d7011e202c5068a13199e277c7a78023005e22cc52a8b5505a2)))) (q (q (q (ReplayFast.packedGroup 6 0xe64169825b026a05320c0c5311516400486684e0826b045c00680550846068c21f830d21b2269c49b82d304b604d421e867b0b1612fc45185d10bbe06e4072864f034a341c08f8ec124de300c069411f8a622a2c08f834f2002138209ac00d110e045c02a8423034606642fb830d07320b4c8b485ad21ba314c06184af09a204d417981811ed200048ab41a3861a0e64169825b0d6612c42168129029b01ac2738001002604fc37589e6805700ac0a6811c833317dc91682c70c9e341c0cc414d80563aac015814d267d0666916829b07b6300c3fe892f29661b1c6a185da829b00ac0a6800d022e0664a6d90f51f260254054c1c501510666015819882771ccc0e440a98c9e317a015c055001a045c2bd84b1005602a417a82ff05460bf4049806b066a0332049c1f705a60bd4151867b06c60bf419286190dd6024a054c055001a045c258802b04d6135c37a80a9168e2cbc59b8b350cf6472c06685e512f624241f883f301af35a426188fe815300ac0068117096205c4015800d022e12c42bd80550d6604ec258888700d6035ca38880b0cca1884b0d83ed0ed220c42e98a1c8057003408b84b100aa00ac17a8b4716f203e45da83991f26299c0e286eb1aaa2fc2015c00d0bfe045c258814d00aa00ac17f81f705fa0b4c2c280a906160cd41c681b7087210dc0c682a90e6a083c7b8804b099a132c75b80170786056c0d6820103ae089a054c4b105fa1614169806b06ae0c942748a2f186a1cd4054402b801a045c258814d00aa00ac5978b350b0a068c59893e127ca288c39a871312362c3c1238e548347045c2588b350b0a221c0358b3f0dd61cd4587814305924c0414e83c300ba39540d18e0c805716dc08b84d70d6606c416990f521b20e647318f9319c628bc5118a27038a00ac0ed8d5527a61a0433f81e9a1b228bc7bb8aa3131223741cc82d30a2617d48658a670dde064a0edc73500d202a6054821906ca2c420d8c1ab0e6a2c4c1b2821881af283406b8ccf1d464c020a6c055001a05340d88eab267e0474a6d90f521b2025451781b900b30164510873304c906e644384430ae6188479141b1829a3aac0a6933f029a04740a68199801a536c04cc7330e6a01a404c41818f1e1f2c3b38249271d053600681170dea1f6c2588199036205345a382ff165e2cc47af8180829b06c40cc800d022e12c402a814d02e30bd45bc8bb5178a4364b11414d8c32045c258857b0d6604ec0dc81f68277045c0a6813b008e3d7c40b895d02e20f7c8cb878f0f9629620d8c00f0019066600681170af617fc0d481b1168e0bfc5978b311ebe0f7c73b8199088d06c608b800d035212c402a81b105ea2de407c8bb51ebe436453389370e2e1cd46bd8b2b048e2d820d8c117001a06a42ff8055035606c40dcc2d3096215ec185833505fa0e342c281b7292e10e4154818d0db219947f883250f1e1f2c36541b792be256c48d8c8f0e263a120d8c00d00aa045c0d481ab05a612c47af90d9145e06c43328a2110962df43898a66836317fc2bd86d90342341c0f883db243201ba0d5c117096207dc5b38b630b0a395c39a8b49048e2c4a0d4c5ff0af6221c8b686d7034601dc68382c125e906663328c24832f1de441b418187be2cdc17f8a4b166a472c2f2908d143e28345058a17235e325466788ab030247e46fd41819a2e323c17f865d166e292c59a826d2396349c2e084ed152a2adc83e417182e243644ae8a0d145e202c40b961b07be525c21c8e850f8633c41548c2b0f5a1b14947417196ce2da40b88b6280ab05fc02a40b381660d9a0b8d08d02a733ec934408f811e2d62011ca0b191e501c5068ccf1e9e30dc50989df14ae2d2c5c3931705a215b4011802f09d22b0c13188b2829f42347cc40d98af60aaa038c88728e20694007868d0d2212cc15c801680ab01c4006811700aa2ed417a825b168e2de407c90d9126e28343998ba30af603645c7908d0e6a18645e28b2b0d161cf40258a6916c23adc0378ec503c20b140f6822681b3096c17a8733174602cc05290b917e21bac48c873512562cac63582c9038a290202ac071001a1acc08b8055061a1484211842d059e0b4c86c89a713b628bc09480d9087e054c21e85830bc612fc8b8827f02e2139c0a780130dd634040f38919050e08dc4cc8ad507aa22620b8c1170f1e108c21680d9087e221c18690d9145e05c442687ad03b505c644383ef0072138429882c9069a091403541538d1616dc21182cf061a1acc0a98cbd09c1054e86c8a2f126e0b4c1f7945520b23d3453c4129861a4364517895d07320b4c28f82a107be3a144c7843919e21f1c47840d9861a0e6416980b3014a139c0a786eb0d5e455a02ac07100aa04a406c414d9016285c4558a0b191e28346678c951ebe287c09d8a4b166a2cc45978b3704da170485d83df029904ee86c804681b30474755809501b104a602a8071001a1f6c2bd812902760bfc18582fd054607dc19a908d071a07a209dcf5f0276292c59a8b31165e2cdc13683df0bca42348d78a1f1416285c64788ab1eee05368fc80b882773d7c08b804721b225745068a2f1016177c40b83df14423a1421b86650f5a0aa4534927c808f2da45b385e5008d04a608b81290e6a083c9808d070c7e003a052c8870af61e3c03592f5033a1a4416380a48253221c08b857b0276) (ReplayFast.packedGroup 6 0x43646458b6d16e22da43338372804700cc59a400d80aa00ac011830d0846096c006851f0c3a20ac012c521061a139c00080130dd630cc5128a1d13da323ca9984e30ebe26dc7898a6505121404551810313cd0036011802b00aa003408b80510052009401cc57b087a162c443825b0846003ca3880390806060c41584e70002004c7f286eb0fe601740234039a8e2003c30c857b087a162c12d867b110e01ac31084e70002004c1f685550dd6341c02e84eb02a2121c01c8a2f10a60f5c023c27307120d3c11784e105a2079a01cc30d085a325466785070b460bb441b4029804600ac00681170962009621f81df0249008e02a800d022e1f6c01c8023008e04747558029012a36cc0124029ac4200a40a98062808f008c01c8055001a045c37a84d7096209ac0238b4705fe2cc459a8b370cf6472c06685e512f624241f383e901ad011e258804705ea2e3c5e281071769011e258826b00d20ca418582a306c60bf433d80cd1ad20f0402383e707d2130c38e8aa30206492a034c7db096200940348fbd1ae233440a74069896209ac0348d711b66288c2f28e1b007e1c7c5a84069896209ac72b8b4f007f15ec30c80d91ee2012c1a985571d6e56ac03781a1068d009652b8817004a2df2011c00d133600e40158023267e0bd45a38b8f001a045c2588bb51ae236cc51187351ed22cac415824717e22d841bb86eb05a20afa011c0231d5600fc0118136807f008c01c802b00aa003408e81170fb601cc0148f010b0a021c2f88b7b1cae2d32014c1310c96193caf140238046397c0118039005620ac7708b3f0dd60154006811709622cd42c282ff1662292c2bd82471ee20ef45969393096e121c496931f1c26462ca208a3105ba0b6c1d28b071136065447a4023822e003402a803900460cec08b800d00aa00e401185ff096200ac7de85850e6a2c546b88e57143a2c446478cf90cca20ac3834023896215ec26b85b70d6608341238f71096e133400b827d00ee008c17e838f061e0c942c281d514c9008e011880b00d200fc0148a4f262a295a01fc585007e35c40478e57144628743758e171236323c68082d51fa626dc646403f8b0a2e1c5a586eb05a20a8448d880514e228c474c803f1f3d01a65be8a5f169e17d472b853b1362164c2c881fb1129008e5068cfb199e01a46b8802280ef1e3c9384069a4d22df201cc02b001a045c01c81df20a500e601c802b001a045c0ef813680b3021c7de40518056015400680510806016434b819d110e180c07a943d0db6062c2bc81510785016634b819d110e17dc85186db25c6325a028c02b001a045c44381a503ea072a01cc00d005600e408b81df0559011e6d5908c8073003408b802b00aa00e40068097022e09744438047029e283466788310ed223844158fe4808f12c47de4039807201ac25884d7110e5824023814f141a282c6678c8f10621da41258c391f31011e443814326020b2477e83b10ed2341c3d680cb288100e644381a9043200e41d8844f2a5d00e64439471034a50ec03b402b80aa003435987db005600e4186842304b60b3c16990d9073224dc4ae8a2f008e147c0948e8507be394c21687c7086e3ecc0da8515087a247c2fb82b50faa1ada023c039059e0c3421190d9134e24dc169825b005601540068117110e0674023843f00a210f433d858b097e0e0445185d1085a177c07290a3023e0b244ee95e280a30674443830d21b224dc169825b0d2e0144301943d01ea060436d8579059227741e140518d2e0674443825b0bee1f5485186db09c2193c8008232808f067444382cf061a108c86c893705a6023408b84b1012e003ca3880d90006061c0c48531200213841a7926508c2056c14840398056003408b805100720bd45a38b7901f23d7c86c8a0d10161cd439985df16562e8c2588171033603d4025820b19c500e602c811d00b20bfc02380510056023402a800d022e12c417e80390d2e17fc0cd80f50e6a083c65e804b083e0464768818a80b3011c028800d1ebe01645988eab07be045c2bd883527ca28a43d68e9311561e3c52c843680b3011c028802b02c2015400690f521b2177c517806902761f5402c4069a1b228bc87a8f5f0d66045c26b84b100d216dc33d8a21102d01a686c8a2f21ea0b4c7e9883519c6288c513802903d1011e0288055001a536c5978117096206ac023405180560034028933f011a15ec04b87350c325714595405180560154006805114960bfc5978069166a024c59b8eab012f0674443857b0269024e2c285e5239642340668d69141a0e6c666406984a6045a028c02b001a015408b805100d2025c08e8069012e0674443857b026a024c3c79301055900e6151857b019a00e430c95c5041d025e87a809701320252054c73308262e443758a66812f177c1cc82d3033a221c2bd81350dbe19940c38ce3110a030c04b834f023501a6258811d0962023487a90d90bbe2834054806312b21ccc034900d169902a60ce88870d2e1b6c0548f9280a3067444387db03ee294c05694db16ce15ec09a8b690bca014484641358d2e17fc36f40ad822e12c4a6d402b80aa0034359811700560c34211825b059e0b4c86c839912ba28bc09a82570a3e04a41ef8e85085a3ecc1ca8e53086e004c21e80c3038a0aa43c7896104f608bc0564135822e003402a8423061a)) (q (ReplayFast.packedGroup 6 0x1e3c00882c9000a017416990d9139228bc20a83c700d20c14389871917722ea4424926c80d30e44055405d8f1e1bd40028a5316d22db49df8b6704f22a7c71189c90155016650690d904c22db2021c0c1124e00a499f803d823a24eca6d90d9005728bc3998b9329fe2e6a014c92701820b243c788b118061c2c76084af271a034c0f095e30142093c02187cb19e600a200cc0090022017c00f802d045656c2006c009003e003400c842302ee002400f832b03c900660068009003e0cac0f28141003d003602c800d0a5e096c211830d0012007c00c802b0a3e18740b28369004900ae297830d061210a452a82cf046a41c486c820d07e20fcc51783431fee22fc49f401984b60c34195802b0032147c03e800100260abca20401984b6295400c82cf007a08d202cc00d0846002400f802d065603dc8308dfd0aaa00ac3308189064500ae8308dfd0aaa0c8400c85fb010214c200cc0f714aa006416740298f1e1f2c3fb400d8012017c00f8a55001a44744308eaa801b002400f805f14aa03dc006802900560cac0088861007a24ec02ac11d281e002402f84290fb6536c86c8a2f0e662e8c7bb8cb500a3436451789c913a205a4058403d8d6a0b2407b83210bba40848068557099e15343fb8d07007a033a015c02d0053002402f801f0656048a006c05f003e028400c8011165d0026004830d0052187400688230002139c2d48341039a1bac0158047887a162c8ac402b801a208c00484e70dd60c34014861d000216a41a081cd022e299c8c0842d018603742fe85b1094e0a4c413805480130024006802b0b52208c08b804700a21ccc15e84b106c6202a023c00d039a002402387db00ba016404a80871e0101660068827005618642bd805d008e0024006886f005216a441181cd00b2571434c94c080bb011c004802b005200342d48823039a045c4138f5f00b200fc04a8db080b33d7c6668a0d24520b4c40580532c35011e015811709620024006886f005216a4411882704ae039c95d8131020a48b2004c00d0b5200a4023830b005621bc41381f7071a002441183250d2a073408b86eb00b20bf42c2949b0e6624ac15e82f128da360c0e28003034201ca02cc0470056045c258811c808f0034015886f104e00a47af86950b52208c0e681172ada3954023805929b6436450680a910150166a368d830006068479b81c500e5011e006869510de209cab694c10c06045c25892bb2c261752015c00d0b52208c0238005101600ac028c1cd05460c942c586eb02c5011e02382ad008e0142029c6eb14ce3ef2023c047005200342d48823039a045c029830b061e0c9417b86eb00b20bf42c28163213501661688823064a0ca40e68597124e0af42f98089104e07da029c0470b6e00a400685a9104607343ed805300b21bac034805c80e7341c7ac806e80d3209c006405d80ba0b440e68f5f063a01dc533893712ba4e8c5be8ba911ee0d44671405d969600d46d94059843e021c5d64053822e0834023800d005216a441187db0b2e249c14d84af2bc604f402c86eb00a6209c7af831d2676338c79b893712ba536c39994a316f62d344698f3d2382249412f82b480b313dc6d98b86808f00a402382ad008e014600688270b52045c91481370e6a2c7c06e808c808f00344138117155a011c05d880a808f09041aa4029801a16a4023802900a100ce02c843f0e6e00cc2984051839a0c34411800109ce0d04375816e805300a40068051026e01660d288710af61864007947119be017434c940d1cfe506a028c029001a00ce164895906ca28ec73f4029808e00cc00688710b52208c0e6800500a209ac01482fd061e0c9417b82d10546199c18783290dd61cd47018adb041e0e7c1eb82c906ca04bc0a38f3f06d500a63ed800d039a011c02880330052001402c40298fb600340e688230b5200140148087089501460238005001a073402882a305ee199c00685a900660c3c16881cd008e0a8c2c58823064a045c3758e03124e0e7a028c117001a011c142813700a21da40028c2880a321c41884047806600342d48823039a211c4138d8d00d2003402880470066003442385a91b1a21c441181cd022e01cc17e832505ee16142f786eb0e6a326c10784870e660b241b28709057a361c3ce82b680e700342d48827008e00cc0e681170fb601cc03b907f011b40a47de40778f56021c5b3407390e20b241b28a8701fa1da4683819f04e2116ca078c28808f00cc00688470b5236344138823039a011c034c30d09ce0004167839900ab0c3441b8a1d128a28944f682cf09c2148437584e3100e22042c9859107d6225c11f83830c521d8a023c047001a014634a94cf1336072a023c117001a21c407d85fd026e0b241888d0724f21f7a019c00d0b52208c0e68827008e01541358033061a0d04273800100a20b3a019c00d00aa102c41388710b52045c0198735041e0b241a6845f08ca0cc40aa95e2806700cc031c9d5069e0694138940c80ab0c6c0064047801a208c41385a9039a0c6c023830d087a0d042738001059e162c028c6eb07324562023c117001a16a418d8827008e07dc169805102fa12c4107874b057901460e682a30b16208c19286eb130e269c08583a0808f045c006804702fa12c409b4047801a16a418d8033904600ae41381cd005300144058a0d1a1a) (ReplayFast.packedGroup 6 0x282c50a8ccf191e27347a7802d0072112c29b883100562d443c187411db648345594039801200d6001801f0063081c003402d8006569400f8029101628346678f4f142a27345058c8f012210a40258607053e36c43a083a9005642645598def04fa1b0c00b855d1a8900ae00f8db10752202c5058c8f142a27342478741141a333c4188f4f0122001c37a800316b605d433e80751bf500a600380030bde009e103844a8047000c0128023001900960018c188047000c8168023159a2db4a2a8b548047000c00f802321ea5582011c003205a007c00385ef0be6008c08581d116c9008e01a87ab1e625152004c009108e07341118023104e006e001800d0006101c00d8c210dea000c08590b9040a27cc86c8e632ad2269c4e48a23133a116492b402388160d9481040098006306400188d7004a008c52a80190012000c81695a50dea042c2258279000a000c3968a77049a0ba45df40258006044a011c019000640b418480230036042c46b8005040a27cc86c8e63134e27245178a23091e46ec975899d07e2408c57d8da924ad008e077801b8006569200cc003080d0026001902d00225694001800914aa001440584290456112c00c853724ad006600188d68023000c006c72d05f1002600195a5085208ac077843500b2202a001c009003e000c0e688230b52209c00680110776069c28f84e700020b3c375956d087a162ca4d8a1d1865004600680030012018c00f400d8012007c0018823104e16a40e687db001a004402f83bb0bf618741a0852f09ce0b3c29886eb21b2269c00c843f14ba10f406a8a670859006637a8aad02160942008c009003e000c41188270b52073400c8011061a0d042738001059e1bac1cc831b008d0066004801f065621c420588270031003600185a910460734004801f005a3c94006805f077617ec7d783410a62288c06a915108790036004801f0006209c195887108160034210872b0a6200661648e9706620dac00c400d801a56c200cc2c910e20c6c4ea8a8728121aa2006c009003e000c2d48011045600b2001c00d004610f412d8423061a0064004801f0612000c2fd851f0c3a14c400d803f087e12fc012842d0bc6160c6b4802709ce00043758c33144628746b28e170d5e323c74e8d0105aa32ec5324027885a10fc2f18027134e0e0420a40278a420c343ed90d91a6e04b2012c027004a0422013c78f18063b0438580d303c249d200dc0230846002400185fb0a62003400c801f005a108401588508007008c00480190036000c1b380be8007002400f832b0032009c0068023087a108c18684b1085a160c01482cf0732000c2738001005f1bac007d49b2a3d000e30c800f0962069403580a501e6000c08d921928f900a600c80270962008c006803900e1009e00c88870046096c211830d0012007c0168421037e0b3c86c8a2f10a2221c1479471004e0f5c332801310a5008e011800d0032002400f80291f0200bc01f8eaa805f008c909402b8c1e0364137864f039d00a600c800900362a02013c88702d9008e00c80090022069c00dc8870592002400f895910d206943f3900c8033003400c8815087a14bc12d8423061a006c28f863504b20b3a00dc01b001a006440a843d04b6108c004801f004610fc30080270e6e02fa013c4bf0a5e0c3401384e7000204cc2b5842d01820b3a013c4bf085214bc1868029085a160c51e882b22c635a417780c9059e0fcc1f880a31c81008e00d800d0032205412d8423061a002400f832b0046009c16783ff024234c4216882b09ce004c06882e72aad008e26b84290dea0c243ed820d0686250c4ca874c8037003400c842110a2108440a843d0a5e096c211830d0036147c30e8635059e20ac2738a9d29fd006e210802d0012007c115872b017d006600680191d562d1c3938b3d1676002402f8429000a249c26b8b371f2e0bfc525800906561f6c1368b351ad2217439a899d1aca2c3c76a91b70b96171c7fd85190186039438c80311a39006600c80090022003402f801f0086006c011933f002200f4225893b023a00ac64a8ccf106a0bbc8db95da804720ac00c801b0012007c006805f0022010c49d80550829006e004801f001a017c008801900860014020801b05ea2f7c5da90b917e209e4375891b1232288c4cc883505de167a00dc009003e003402f80190082004424581ed09ae010c37a800500460d6415182f705fa06cc1ab832506de28c451a86eb1fe2267470b89cd0e460b5417582d70036130c4f285a080470024008801f00be122c00c800d008207b426b80430592001419587db00460ffc225812102fe01cc4e48a2f00d23df41e34023801a002402f8429000a1f6c01189db145e01445358bb916da2f5c8df8d6907321bac532949b143a3d3c0178197156d01460028ff700ba3ddc8dd8aa312ee01dc338805080ef2ef43758d011e2611d4ab4405d96d253fc5b84023804643645b693bf16e24b4c13c8ff08083004424582030096010c00287db00ba0bd45ef8bb5178a42e403b817f00e60e444d389c9210e159419780e5096e157402084ee80ef2f1417a8b79082a4364ab48391134e1c542b2405d8f1e004402186f5000a01741ac82a305ee0dbc41582fd06520b240fb841505a62a7c61c80ab0e263f0c4e4405d8022010c415805c80e732540418d3680bb))) (q (q (ReplayFast.packedGroup 6 0x1ccc5bd8b651bee0e4ca7c8e128063000c0068e71005200c401ac0051016282c64793670f7610549c34031801a03ec09b402f8006341c6e3402d80060d142be402b80060d1477584e5095e1904a0a40298006063c001800d004f04e4012c03b026d0086001834503c90046001835b0bfa4092006c3b500060044006872717764734010880b211a186c87c8baa80432834667934c80230ed4006872717d22dbc5dd8a6f00222eac84680930bca160c5068a0b199e323c84b8f770172197420a8be08023000c006872717d210a400880211a52101a010c007177619ec5378bd5000a202c67d885c8023000c39380110e5a34a45f14011801a2eec5f48bd51ed610540f7400d802200341da801b216e1c9c5f48b8516de2eac396839317c64734ad8802117aa00946668a0c804b000c00f880a80432e148bf8066803f03c47b8401b800600ecad840118006070c1da91cd001a00441aa880b141a333c00cc7272699004600180ff2b6100368e6800321f20032007c63927a900368e695b1001321e4001400785ca000e0018007001207342d4800d105a003c18685210a3e187426d84e105a200442168d7114ce0a845118a29262a3cdc37686ef1c36359445580c70326225c47788db0e621c5c44983151c5637141f1822d01da19bca584011805a003e008872d0036006400f85b7001216a41d1800d000e20b40e6800314ee2ebc5ad8d7105a2288c98a8a671c36031c37686ef0e2e225c18a8e2b11b60f8c076400d8012208c00481cd001a003c21e858b0071003e004956d0006001c00684db04521832006c003001a006400d800f003f000c00485a90e5a0082007c009000e000cad289832ada2ab2004c00900060312004c00320861cb400f8009000e20b4008802500062e245d78b5b001e395c98a8cfb0b32202a00fc0350013000c0068019003e00243968003000e2e24010c4511b65007e00181c080130024001814b1305006600180190381006e0018007183d006600381a7004d00260018007205a0024186861d09b61ed400c861f1c250066001902d0012136c3da830d000e187428f801900ae0de4332873d0c190066184800309b61ed4297830d000e18742e195568013000c46b8003205a001c02f80250022002400d8061101633ec396800f800e000c9348b888013000c003805f0061001e001800709b622f400780070006136c00c8009003e3c0c0104019800e000c30b400f800e003c0e68019087a162c41180388033002400f800f08160cac810400f800e14bc00184db04b6185c3da8725001e10b400c843d102a00a46eb4019800e000c26d88bd000e000c004801f003203bc30240198012295400f400f8006001c19e40098012209c00481cd000e0064007843d0b16000c211830d059e0e6401589cf005e139a015c8230011003e0e68003000e136c211830d104e208c16789cf09ce0e64375802b085a1614007403988460c3400189cf09ce0d043758e2680571cbc011c0fb087d0026001800704b6136c211830d007210b4004843d00460b3c01582e1032100ae00384230006136c12d8039085a00240968023887a148418682d321b20e64517802321be05245858a231ed21abc17986ed0dde031c0274009800e000c26d8021000e00e400184db001200ac45e4039800e00b60018238805310f4001825b09b6108c49084d70a2d0026003800309b60084003825b0006136c3da80490dea14bc2118009087a20543978dd7087e2484085842c8013001c00184db117a0d94003830d0052096c00184db0f6a0c7c024842301de561c2709455059e0024288878300de51040cf83d704ed0026003830d0a42108c00184db04b614bc0248029085a0b3407784e10f6a5154167958709ae0a841b2831f0852002450e8c8f1096213401683d7113209dc3c283a9033e0a5479b806f0436139c0e28f6c80130a843da8edb001220c445987e1005a28c470d80391bde347433a88bf03fa0fd418a40398cee059c0c2402d9e9648347fb8aa68053001c00184db05c60122003c003000e0032004cedb21323d3c44c40078e5a000c4c180030012001c00f80290031001e0018b41000e202c50690d916e629dc013844b1a6e05fa015c36501d500a678195a4804f000c01840078006260c404800680471a141f9884e800f000c0038023177e11442f5810b1739008e0018009000e081c0018365034a022c0ac40098012006e39680032bdd0026001800d0006235c00d836d0046088c0e68009003e001c001802b005202444058a0d142a333c4e68f4f106250e441a8e610ac61e0c02d889f130a23a4013880b141a25a464a858506e243842ce920f08de1412014c01f005100ae01181cd0036088c004801f000e000c2148a7716b60b44015880b010e28345058a150896333c61b8d17139a02dc7a78831287220d40e9810b173a29745df802d04fa336c35283a6805b158433480a701462bf444c402b800a17bc2f9802a8037008c11181cd108e0024001801b184216dc72a8223039a007c001802d0122202c6148a0d14162854667896921b230dc4e68f4f28724e6c7308b4903a6158c3c18e9500b622644c28aa7038e141466d8593015e18c2016c007000617bc2f9872d00572e7407d8bae8047000c00680030382000c46b84290012008c001902d003e00a4048880b141a) (ReplayFast.packedGroup 6 0x56a48298003001a0054ad48025000a006460a810b18163ef42c2801d066e01045188a2f146e267466788ab006e20c424991f910561cd44b4800506da2c8c27484531f3e0b741ae404180060054ad480050032009400e884d10561cd4a02401d98160f9419b4019800648641bd4015a39a0ed4ad88015001a000c2bd8619009613d4243885921f20094aef8019206a325450695e8802b56c4006801d2036009400a8727170a2f543358066803b000c00680250df21f6c1aa8aad2bbe286c69b89a7145e54ac02883c68033000c87c95df003e043200ac003004a1be4aef400d82fe00160028039003a04dc001800d004a00740028c1500a60064195921923b647fc3de838b106a288c6b2804d001a009400e8041065600640028c15008a015492781cd002a1cd40728ef7163d01167b3800280830034012801d008e305200ec00500ae0032002d1cd2b6200340128005009e000c00280191046006c43c8025003202740e64005ab62001400c80bd080d0016ad88407076a000c025800d065656cc4e18019004e208c9e4800510f200940e6937314462674aef8065018600740208c30803b000c121806f060e0074079810f271901060018019004e00140e6887904d6208c012937314462674aef859d090e359402593c90d5a005c2b884ef096e4a74af0403580063a1c77584e51a0e12bc25d40258006009401a80410005006600c8044809f26ec9ca87392bcd006600c8038808b0064203404181fe569200cc00d0656010400c8c15008a013a00fc01f0005015e1958044809f0034b079538803301040068019009e0ccc0298003001a0cac8e681370e6a476c8ff857b0c32486458a8b1300de1ef406d81a102ba499436c938d0cca3c3c3b48e8e80ab493c2f28817067e2c62027c003003200341958859008a56c200cc041001a0064027805386160cfc107404f801a010400c8333009e493c0238735162a2c7c2158b18808f011c8e6404f800611a48e640198006006439395a904290066020800d0656014c027801880a70104006832b008a0d2a00cc0450032288c50e8d65191e54ac9b380518e4e1c64523404f8006010473880030df256c2020c035008100be00180df00060c041df802e8083009400140358a12000a006c003006a56a40068982806b4734001800d00f1006e001835f10de15ec30c8f7100963aec27a847f2b6650348cd8ede801b003400d82ac804f26bc001401b8006006c0f188cf1b85006e1da800d8006006c0278003001a006c0138035009a208cad484b100821cd458c8b1316462c4458d82d926390136437803f009300c409b4035804e006c0068823039a0134002880b141a333c399803510621da4024948129b5012600195a91a62012201ac003006a013ead48136809b000c00681cd0562010cad480498e6a2c4c58a8b2316220e4c16c8052808f000c1a48a75092a037c0ee8397002a16cc253938c808b48ec001404382d6000a020c6190af621bc0e686951a36360c2948157078500fe00186190af60d240a2921923fe01348ec87bd072e1b8201ac003069248648ff8df30f79009e001802700370034411801b006a21bc8e695b10af63aeca068727000615ec4378823008a2dbc5c28e51072628a450f88ab0bbe1b7c0c6843910b24dd201dc0030076183c437869525222bc42ea403b8006037c53a849504ea49d201ac045239a56c4393800316de2f545c28393143e17bc37c8baa80530e7441b400f800615ec45887990e161fdc25081dd05960a5c0718298801b000c007800d2b520cea007c003006a000c0078029001a00ec5bc8b8f072600fc5b082d90e6a2cac6ab8bf10dd6299c6728bb4807f1cd40278b2a807700a402190b7001e00340208047007e00ec00180470726355c39a8b1105b220d40708a1c807f00340219229041a00fca6d404780062d8c5a58b7d05b2161439a931f162a355c5c340418052010c85b800d008e0124020803b8076287448640418082000a024c003001a33949144047800600a4006873519ca2c52021c029001a010c02380490e6a013ca0293e4809f21040014049800600344209228808f02d40014043800600a4006878f1aae010c60592291c721cd458c870b02be053a021c003001a01063c78d311bed003e001800f006b00d40064039800600d639a872d0201003e0018029001a003c01a803916f2010439a8b2b0e6626845d14041971e0e4c5da8a830d660c2420a8bf10dd608c485c8bc5211a17949258a0d1426282c50f82df199e277c68b90971f3e24144df806d098624246f681730d1201ec2a287230e6a07fa01cc029007242dc00784150e661cd401d8a1d1416202c020845529f24f945bd40418052003401f890d0006268458a403f80062684589403b991e30dc4a78a65262e1c6ca32809b16b100e6001800f005200ec399803f012a536c6fb8038807f1cd401d8035001e00a420a803d16362c6458a8b13280a027a01ec859000500ee1188034807353e45bd924d101500d60078029006a2de45c78bdf007e2ed201ac029001e00d401d90b70e6a00e401e8b19162a2c4c58f803f872617bc6d8403d80062684006403b801a00c42348002806356a4001400f8006003c001800d00621cd46728b2a806300a40068031216e00e407d84ad000a22c44058a0b191e50aa01cc0030052)) (q (ReplayFast.packedGroup 5 0x440058009087a19ec415800e8013001401c800904b6005c000801328820f5c022861e802f20ac005400f8002004c7244009800a0024025853106ce0024007879d0f3e0072007c039000a096c00880230002004c896852f110e238497a8fe505820e1400b400b800a00e4008800904b60b3c00580210a3e0e1c02c890d1cee1eb43c7805100fa288c33d85311c3610f435b800f06cd0086002800b059e0044004825b009614c4010843d0cf6008c09f802d0f9900860028039009e0044005842d0b0a0b3c12d802309ce000400986eb225a14bc01087cd100e06f448d8a1d0d0227ac014811480470014004804b0a620d9c90c80470039002e00282cf0012002c024851e801700e4002803d0022002412d804b004614c4000912d001614ba011c02b001100460bf8005059e0044011851e80930164015c005005500f6002825b0012004c015c78f00a2159a008c005002210f4015842d0b061054273825b059e00f427087cd2a9500f60028009005f012c298802d805a0d9a015c00504b610540098009009614c4167802b09c21f341f781f91c3e0cac017401182fe004200fc01f0a61004600280110a3e0b3c011c41500b100460bf800500220024025853104b60b3c20a84e70002004c01180b30a5d008e002804f00721bac21688312882289450e89ed191e1d847fb823f06ea2aec4578e2680230044004401f8e6e008a004c0050842007c21e825b007a19ec02b882b001100f60bf8008803f00142108a930072013c002803d0012010412d87db0092052c216861f02fe0a0c00f882b1a6e139c5178a64807b00142108a93000a00e4020851f0842096c01e861f000601f400082128007014c001403d800a2af2004c00508422a4c0028039009e016c216800904b6010428f82cf07be0e4c21086e300ba10f42c1803d0f9a201c3bf86af143a1a14341894914623944249837d129e04ac1458aa6807b0014210803d10a10176002803900b610b400480410a3e0b3c02c839308421b8c0a587cd14ce105202dc04900130014020851f059e0164210807d00122a4a02cc0050072096c000801320ad002600284210012214202bc00500720f4412d4041800a1084549800508420104428404f800a148201cc30d000b001401c8406806f013c01b4003a52e000a02ac2b10005014e042800280a3355c001404f919e000a026c6f90005012e09c8002809343e400140478f32000a022c5bb0005010607f8002800f001c6c54037a682000a012c1d900050076a1f800280330d14001401581be000a006c1dd00050016006882700090036006801500620ab2006c00d00920052006c003002a) (q (ReplayFast.packedGroup 4 0x16fa003c005002e14c439b80050012073441184e70002002c28f852f0022004c00784e1085a16dc00187db087e001c303866503e2003490c8036802f00c400140138012010c00140118012000c02a81cc800700140048823000214bc00581cd09ce147c0018827001d001e01c804f0dd629c416e82db0b0a20c451289ed09c6289c4e68a1d12ca288c70b8f2d10da140444b897515d6126c3df81fd0e45000e00280390012208c210852f0016000c2168729087e147c27386eb104e0b3c013843d102a001a001c039000a00244118001039a14bc0058831144635942108003087a297421f804d1525000e00284211526002c001400f800a00e402784e1106228944f684e3143a25944a286eb059e1f34403839307b24a341be8127046e08fc11e817a8017001400580330011002e00280410dea10a400488230002139c0e687db0016003c0088827000a00e402784e1086a10b421e858b102a14bc37582cf0f9a201c9d693ab042e246c0bc858d143a271c2628519137203a401488370d7621b48444011800a00bc020400f800a0024005800f0082012c41184e7002211cc0e680050dd6042c1044011803200d2007d13d299d002e00280390012073441184e70dd60004413831b0f9a002c00280410096007a005ca7108590026002803904b6) (ReplayFast.packedGroup 3 0x280c5000a00240e68001087a162c005851f1046139c00184e1000e14c40dd81ae800f00c40034003800a001c004800310de002c4138031007e1bda003c0050012000c210822500360014549400180720014005851f0012000c41382cf0726208c27386eb00020734003842d1066161450e956d100d001e004800310de1a542fb8a8f0a4e209c0058015133600ec19681f1004a01fc0884003800a00e400488230002139c0e687db0a5e000c37a8007087a20542c5917b134e272452e843f021610b441884351e5a37943378a2310be3bdc280899d0a32))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459416 : (runProg 6 (evenMask 217) (s2459416,get4 s2459416 0) p2459416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h46 h51 h52 h58 h59 h61 h64 h76 h115 h122 h125
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459416 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2927 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z925,Z3837,Z925,Z925⟩,Z1562,Z2255⟩,⟨⟨(R u71 Z302 71),Z3307,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1116 7),Z3936,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1673 65),Z2398⟩,⟨⟨(R u76 Z554 76),Z3491,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4008,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1869,(R u52 Z2557 52)⟩,⟨⟨(R u71 Z726 71),Z3665,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1452 u61 61),Z4093,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2061,Z2766⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u125 (R u121 Z3138 121) 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,Z3875,Z989,Z989⟩,Z1583,Z2276⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3328,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1153 71),Z3954,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1722,Z2421⟩,⟨⟨(R u76 Z579 76),Z3546,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4041,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1935 70),(R u51 Z2610 51)⟩,⟨⟨(R u76 Z778 76),Z3713,(R u76 Z778 76),(R u76 Z778 76)⟩,⟨Z1493,Z4111,Z1493,Z1493⟩,(R Z2141 u58 58),Z2793⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3198,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1025 u5 5),Z3900,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1614,Z2360⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3384,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1198,Z3972,Z1198,Z1198⟩,Z1757,(R Z2460 u64 64)⟩,⟨⟨(R u6 Z638 6),Z3582,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1399 u12 12),Z4059,(R Z1399 u12 12),(R Z1399 u12 12)⟩,(R u7 Z1974 7),(R u52 Z2662 52)⟩,⟨⟨(R u65 Z830 65),Z3754,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1520,Z4129,Z1520,Z1520⟩,Z2181,Z2820⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3257,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1073 6),Z3918,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1636,Z2380⟩,⟨⟨Z466,Z3428,Z466,Z466⟩,⟨(R u57 Z1235 57),Z3990,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1821,Z2487⟩,⟨⟨Z686,Z3618,Z686,Z686⟩,⟨Z1416,Z4076,Z1416,Z1416⟩,Z2016,(R Z2722 u61 61)⟩,⟨⟨Z884,Z3794,Z884,Z884⟩,⟨Z1539,Z4148,Z1539,Z1539⟩,Z2224,(R u52 Z2871 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u52 Z3072 52),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z949 u115 115),Z3854,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1566,(R u76 Z2259 76)⟩,⟨⟨(R u71 Z310 71),Z3311,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1124 7),Z3940,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1694,Z2406⟩,⟨⟨(R u76 Z560 76),Z3509,(R u76 Z560 76),(R u76 Z560 76)⟩,⟨Z1322,Z4012,Z1322,Z1322⟩,Z1890,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u71 Z732 71),Z3675,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1475 u89 89),Z4098,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R u57 Z2074 57),Z2771⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u125 (R u121 Z3148 121) 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1001 u116 116),Z3879,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1587,Z2294⟩,⟨⟨(R u1 Z373 1),Z3337,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1163,Z3958,Z1163,Z1163⟩,Z1730,Z2430⟩,⟨⟨Z596,Z3553,Z596,Z596⟩,⟨(R (R Z1374 u89 89) u123 123),Z4046,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1946 70),(R u52 (R u51 Z2650 51) 52)⟩,⟨⟨Z792,Z3719,Z792,Z792⟩,⟨Z1499,Z4115,Z1499,Z1499⟩,Z2158,Z2803⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3231,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1043,Z3906,Z1043,Z1043⟩,Z1619,Z2365⟩,⟨⟨Z440,Z3390,Z440,Z440⟩,⟨Z1207,Z3976,Z1207,Z1207⟩,Z1773,Z2464⟩,⟨⟨(R u6 Z650 6),Z3593,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u76 Z1404 76),Z4063,(R u76 Z1404 76),(R u76 Z1404 76)⟩,Z1979,(R u52 Z2666 52)⟩,⟨⟨Z854,Z3759,Z854,Z854⟩,⟨Z1526,Z4133,Z1526,Z1526⟩,Z2192,Z2834⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3295,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1079,Z3922,Z1079,Z1079⟩,Z1640,Z2384⟩,⟨⟨Z493,Z3446,Z493,Z493⟩,⟨Z1271,Z3994,Z1271,Z1271⟩,Z1838,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z695 7),Z3625,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u76 Z1420 76),Z4080,(R u76 Z1420 76),(R u76 Z1420 76)⟩,Z2028,Z2753⟩,⟨⟨Z894,Z3803,Z894,Z894⟩,⟨Z1544,Z4152,Z1544,Z1544⟩,Z2229,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 Z958 52),Z3861,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1571,Z2263⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3315,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1130 7),Z3946,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1701,Z2412⟩,⟨⟨(R u76 Z567 76),Z3519,(R u76 Z567 76),(R u76 Z567 76)⟩,⟨Z1339,Z4033,Z1339,Z1339⟩,Z1905,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z755,Z3692,Z755,Z755⟩,⟨Z1484,Z4102,Z1484,Z1484⟩,(R u57 Z2081 57),Z2781⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1006,Z3883,Z1006,Z1006⟩,Z1595,(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R u1 Z382 1),Z3353,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1176,Z3962,Z1176,Z1176⟩,Z1741,Z2434⟩,⟨⟨Z607,Z3569,Z607,Z607⟩,⟨Z1379,Z4050,Z1379,Z1379⟩,(R u70 Z1951 70),(R u52 (R u51 Z2654 51) 52)⟩,⟨⟨(R u1 Z804 1),Z3725,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1509,Z4120,Z1509,Z1509⟩,(R (R Z2167 u105 105) u122 122),Z2808⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3236 u59 59) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1053 u69 69),Z3910,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1626,Z2369⟩,⟨⟨(R u76 Z450 76),Z3415,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u57 Z1220 57),Z3982,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1795 u115 115),Z2472⟩,⟨⟨(R u70 Z668 70),Z3603,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1408,Z4067,Z1408,Z1408⟩,(R u71 Z1994 71),Z2703⟩,⟨⟨Z863,Z3764,Z863,Z863⟩,⟨Z1531,Z4138,Z1531,Z1531⟩,(R Z2196 u59 59),Z2841⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3299,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1097 70),Z3926,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1650 1),Z2388⟩,⟨⟨(R u76 Z504 76),Z3472,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨(R Z1291 u58 58),Z3998,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1849 u116 116),(R u57 Z2505 57)⟩,⟨⟨(R u7 Z703 7),Z3641,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1431,Z4085,Z1431,Z1431⟩,Z2043,Z2757⟩,⟨⟨Z900,Z3817,Z900,Z900⟩,⟨Z1549,Z4161,Z1549,Z1549⟩,Z2237,Z2900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3104 u116 116) u122 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z972,Z3866,Z972,Z972⟩,Z1578,(R u76 Z2267 76)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3320,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1144 71),Z3950,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1715,Z2416⟩,⟨⟨(R u76 Z575 76),Z3531,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1346 u59 59),Z4037,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1918 6),(R u52 (R u51 Z2600 51) 52)⟩,⟨⟨(R u76 Z771 76),Z3707,(R u76 Z771 76),(R u76 Z771 76)⟩,⟨Z1488,Z4106,Z1488,Z1488⟩,Z2121,Z2786⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1015,Z3895,Z1015,Z1015⟩,(R Z1610 u64 64),Z2356⟩,⟨⟨Z391,Z3376,Z391,Z391⟩,⟨Z1191,Z3966,Z1191,Z1191⟩,Z1747,(R (R Z2456 u46 46) u64 64)⟩,⟨⟨(R Z628 u69 69),Z3575,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1386,Z4054,Z1386,Z1386⟩,(R u7 Z1967 7),(R u52 Z2658 52)⟩,⟨⟨(R u1 Z811 1),Z3737,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1513,Z4124,Z1513,Z1513⟩,Z2171,Z2815⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3245,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1063 6),Z3914,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1630,Z2376⟩,⟨⟨Z457,Z3422,Z457,Z457⟩,⟨(R u57 Z1229 57),Z3986,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1800,Z2483⟩,⟨⟨(R u70 Z676 70),Z3613,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1412,Z4072,Z1412,Z1412⟩,(R u71 Z2004 71),Z2710⟩,⟨⟨Z876,Z3784,Z876,Z876⟩,⟨Z1535,Z4143,Z1535,Z1535⟩,(R (R Z2220 u105 105) u123 123),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3303,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1103 70),Z3932,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1658 1),Z2393⟩,⟨⟨Z512,Z3483,Z512,Z512⟩,⟨(R Z1295 u58 58),Z4002,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1854,(R u52 Z2545 52)⟩,⟨⟨(R u71 Z717 71),Z3651,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1442,Z4089,Z1442,Z1442⟩,Z2051,Z2761⟩,⟨⟨(R u51 Z907 51),Z3829,(R u51 Z907 51),(R u51 Z907 51)⟩,⟨Z1555,Z4165,Z1555,Z1555⟩,Z2251,Z2909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2928 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z926,Z3839,Z926,Z926⟩,Z1563,(R u76 Z2256 76)⟩,⟨⟨(R u71 Z303 71),Z3308,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1118 7),Z3937,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1679 65),Z2399⟩,⟨⟨(R u76 Z556 76),Z3495,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4009,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z1874 u5 5),Z2560⟩,⟨⟨(R u71 Z727 71),Z3666,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1453 u61 61),Z4094,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u57 Z2067 57),Z2767⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 (R u121 Z3142 121) 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z998,Z3876,Z998,Z998⟩,Z1584,Z2287⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3331,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1155 71),Z3955,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1724,Z2425⟩,⟨⟨Z580,Z3547,Z580,Z580⟩,⟨(R (R Z1371 u89 89) u123 123),Z4043,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1938 70),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z781,Z3715,Z781,Z781⟩,⟨Z1494,Z4112,Z1494,Z1494⟩,(R (R Z2142 u46 46) u58 58),Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3200,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1027 u5 5),Z3901,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1615,Z2361⟩,⟨⟨Z421,Z3385,Z421,Z421⟩,⟨Z1200,Z3973,Z1200,Z1200⟩,(R u51 Z1760 51),(R (R Z2461 u46 46) u64 64)⟩,⟨⟨(R u6 Z641 6),Z3585,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1400 u12 12),Z4060,(R Z1400 u12 12),(R Z1400 u12 12)⟩,(R u7 Z1976 7),(R u52 Z2663 52)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3756,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1522,Z4130,Z1522,Z1522⟩,Z2183,Z2821⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3262 u123 123),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1074 6),Z3919,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1637,Z2381⟩,⟨⟨Z472,Z3441,Z472,Z472⟩,⟨Z1237,Z3991,Z1237,Z1237⟩,Z1827,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u7 Z688 7),Z3619,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u76 Z1417 76),Z4077,(R u76 Z1417 76),(R u76 Z1417 76)⟩,Z2019,(R Z2725 u61 61)⟩,⟨⟨Z886,Z3795,Z886,Z886⟩,⟨Z1540,Z4149,Z1540,Z1540⟩,Z2225,(R u52 Z2872 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z950 u115 115),Z3858,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1567,Z2260⟩,⟨⟨(R u71 Z311 71),Z3312,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1126 7),Z3941,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1695,Z2409⟩,⟨⟨(R u76 Z563 76),Z3510,(R u76 Z563 76),(R u76 Z563 76)⟩,⟨Z1328,Z4013,Z1328,Z1328⟩,Z1892,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z735,Z3684,Z735,Z735⟩,⟨Z1481,Z4099,Z1481,Z1481⟩,(R u57 Z2076 57),Z2776⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u125 (R u121 Z3149 121) 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1002 u116 116),Z3880,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1588,(R (R Z2297 u46 46) u61 61)⟩,⟨⟨(R u1 Z376 1),Z3339,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1164,Z3959,Z1164,Z1164⟩,Z1731,Z2431⟩,⟨⟨Z599,Z3563,Z599,Z599⟩,⟨Z1375,Z4047,Z1375,Z1375⟩,(R u70 Z1947 70),(R u52 (R u51 Z2651 51) 52)⟩,⟨⟨(R u1 Z795 1),Z3721,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1500,Z4116,Z1500,Z1500⟩,Z2161,Z2804⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1045,Z3907,Z1045,Z1045⟩,Z1620,Z2366⟩,⟨⟨(R Z442 u12 12),Z3408,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨Z1210,Z3977,Z1210,Z1210⟩,Z1774,Z2469⟩,⟨⟨(R u70 Z661 70),Z3595,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1405,Z4064,Z1405,Z1405⟩,(R u71 Z1988 71),(R u52 Z2667 52)⟩,⟨⟨Z856,Z3760,Z856,Z856⟩,⟨Z1528,Z4135,Z1528,Z1528⟩,(R Z2193 u59 59),Z2835⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3296,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1089 70),Z3923,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1644 1),Z2385⟩,⟨⟨(R Z495 u12 12),Z3469,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨Z1272,Z3995,Z1272,Z1272⟩,(R Z1846 u116 116),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u7 Z697 7),Z3632,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u76 Z1421 76),Z4081,(R u76 Z1421 76),(R u76 Z1421 76)⟩,Z2034,Z2754⟩,⟨⟨Z896,Z3805,Z896,Z896⟩,⟨Z1545,Z4158,Z1545,Z1545⟩,Z2231,Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3101 u122 122) u123 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 Z960 52),Z3862,(R u52 Z960 52),(R u52 Z960 52)⟩,Z1572,(R u76 Z2264 76)⟩,⟨⟨Z315,Z3317,Z315,Z315⟩,⟨Z1132,Z3947,Z1132,Z1132⟩,Z1704,Z2413⟩,⟨⟨(R u76 Z568 76),Z3521,(R u76 Z568 76),(R u76 Z568 76)⟩,⟨Z1343,Z4034,Z1343,Z1343⟩,(R u6 Z1909 6),(R u52 (R u51 Z2595 51) 52)⟩,⟨⟨(R Z760 u12 12),Z3696,(R Z760 u12 12),(R Z760 u12 12)⟩,⟨Z1485,Z4103,Z1485,Z1485⟩,(R u57 Z2083 57),Z2783⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1008,Z3884,Z1008,Z1008⟩,Z1599,(R Z2302 u61 61)⟩,⟨⟨(R u1 Z383 1),Z3372,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1181,Z3963,Z1181,Z1181⟩,Z1742,Z2435⟩,⟨⟨Z612,Z3570,Z612,Z612⟩,⟨Z1380,Z4051,Z1380,Z1380⟩,Z1958,(R u52 (R u51 Z2655 51) 52)⟩,⟨⟨(R u1 Z806 1),Z3727,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1510,Z4121,Z1510,Z1510⟩,(R (R Z2168 u105 105) u122 122),Z2810⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3237 u59 59) u61 61),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1056 u69 69),Z3911,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1627,Z2371⟩,⟨⟨(R u76 Z451 76),Z3417,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u57 Z1223 57),Z3983,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1797 u115 115),Z2473⟩,⟨⟨(R u70 Z670 70),Z3606,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u76 Z1409 76),Z4068,(R u76 Z1409 76),(R u76 Z1409 76)⟩,(R u71 Z1997 71),Z2704⟩,⟨⟨Z868,Z3775,Z868,Z868⟩,⟨Z1532,Z4139,Z1532,Z1532⟩,Z2214,(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3300,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1099 70),Z3929,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1653 1),Z2389⟩,⟨⟨(R u76 Z506 76),Z3473,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨(R Z1292 u58 58),Z3999,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1850 u116 116),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z704 7),Z3642,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1434,Z4086,Z1434,Z1434⟩,Z2045,Z2758⟩,⟨⟨(R u51 Z902 51),Z3823,(R u51 Z902 51),(R u51 Z902 51)⟩,⟨Z1550,Z4162,Z1550,Z1550⟩,Z2240,(R Z2906 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u125 (R u121 Z3132 121) 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z978,Z3868,Z978,Z978⟩,Z1579,(R u76 Z2268 76)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3321,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1146 71),Z3951,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1716,Z2418⟩,⟨⟨(R u76 Z576 76),Z3534,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1347 u59 59),Z4038,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1921 6),(R u52 (R u51 Z2601 51) 52)⟩,⟨⟨(R u76 Z772 76),Z3708,(R u76 Z772 76),(R u76 Z772 76)⟩,⟨Z1490,Z4108,Z1490,Z1490⟩,Z2132,Z2790⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u125 Z3187 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1017,Z3896,Z1017,Z1017⟩,(R Z1611 u64 64),Z2357⟩,⟨⟨(R u65 Z396 65),Z3378,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1193,Z3969,Z1193,Z1193⟩,Z1748,(R Z2457 u46 46)⟩,⟨⟨(R Z631 u69 69),Z3577,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1388,Z4055,Z1388,Z1388⟩,(R u7 Z1968 7),(R u52 Z2659 52)⟩,⟨⟨Z814,Z3739,Z814,Z814⟩,⟨Z1514,Z4125,Z1514,Z1514⟩,Z2174,(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3247,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1065 6),Z3915,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1633,Z2377⟩,⟨⟨(R u76 Z459 76),Z3424,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u57 Z1231 57),Z3987,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1801,Z2484⟩,⟨⟨(R u70 Z677 70),Z3614,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u76 Z1413 76),Z4073,(R u76 Z1413 76),(R u76 Z1413 76)⟩,Z2005,Z2712⟩,⟨⟨Z878,Z3786,Z878,Z878⟩,⟨Z1536,Z4144,Z1536,Z1536⟩,(R Z2221 u123 123),Z2859⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3304,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1105,Z3933,Z1105,Z1105⟩,(R u1 Z1659 1),Z2394⟩,⟨⟨Z516,Z3486,Z516,Z516⟩,⟨Z1309,Z4005,Z1309,Z1309⟩,Z1858,Z2547⟩,⟨⟨(R u71 Z720 71),Z3653,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1445,Z4090,Z1445,Z1445⟩,Z2054,Z2762⟩,⟨⟨(R u51 Z913 51),Z3830,(R u51 Z913 51),(R u51 Z913 51)⟩,⟨Z1558,Z4166,Z1558,Z1558⟩,Z2252,(R Z2910 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z929,Z3840,Z929,Z929⟩,Z1564,Z2257⟩,⟨⟨(R u71 Z308 71),Z3309,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1120 7),Z3938,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1687 u105 105) u113 113),Z2401⟩,⟨⟨(R u76 Z557 76),Z3498,(R u76 Z557 76),(R u76 Z557 76)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4010,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z1875 u5 5),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z729 71),Z3670,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1454 u61 61),Z4095,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u57 Z2070 57),Z2768⟩⟩,⟨⟨⟨Z35,(R u125 (R u121 Z3143 121) 125),Z35,Z35⟩,⟨(R Z999 u116 116),Z3877,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1585,Z2289⟩,⟨⟨Z368,Z3333,Z368,Z368⟩,⟨(R u71 Z1156 71),Z3956,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1725,Z2427⟩,⟨⟨Z587,Z3548,Z587,Z587⟩,⟨(R (R Z1372 u89 89) u123 123),Z4044,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1941 70),(R u52 (R u51 Z2648 51) 52)⟩,⟨⟨(R u76 Z784 76),Z3716,(R u76 Z784 76),(R u76 Z784 76)⟩,⟨Z1496,Z4113,Z1496,Z1496⟩,(R (R Z2143 u46 46) u58 58),Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3210 u122 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1028 u5 5),Z3902,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1616,Z2362⟩,⟨⟨Z428,Z3386,Z428,Z428⟩,⟨Z1202,Z3974,Z1202,Z1202⟩,(R u51 Z1763 51),Z2462⟩,⟨⟨(R u6 Z644 6),Z3589,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1402,Z4061,Z1402,Z1402⟩,(R u7 Z1977 7),(R u52 Z2664 52)⟩,⟨⟨Z845,Z3757,Z845,Z845⟩,⟨Z1523,Z4131,Z1523,Z1523⟩,Z2188,(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3291,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1076 6),Z3920,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1638,Z2382⟩,⟨⟨Z474,Z3443,Z474,Z474⟩,⟨Z1269,Z3992,Z1269,Z1269⟩,Z1830,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z691 7),Z3620,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u76 Z1418 76),Z4078,(R u76 Z1418 76),(R u76 Z1418 76)⟩,Z2022,(R Z2726 u61 61)⟩,⟨⟨Z889,Z3797,Z889,Z889⟩,⟨Z1541,Z4150,Z1541,Z1541⟩,Z2226,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3097,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z951,Z3859,Z951,Z951⟩,Z1569,Z2261⟩,⟨⟨(R u71 Z312 71),Z3313,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1127 7),Z3942,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1696,Z2410⟩,⟨⟨(R u76 Z565 76),Z3512,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨Z1330,Z4014,Z1330,Z1330⟩,(R Z1900 u69 69),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z739,Z3689,Z739,Z739⟩,⟨Z1482,Z4100,Z1482,Z1482⟩,(R u57 Z2078 57),Z2779⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u125 (R u121 Z3150 121) 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1003 u116 116),Z3881,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1590,(R (R Z2299 u46 46) u61 61)⟩,⟨⟨(R u1 Z377 1),Z3341,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1168,Z3960,Z1168,Z1168⟩,Z1733,Z2432⟩,⟨⟨(R Z601 u5 5),Z3564,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1376,Z4048,Z1376,Z1376⟩,(R u70 Z1949 70),(R u52 (R u51 Z2652 51) 52)⟩,⟨⟨(R u1 Z798 1),Z3722,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1502,Z4118,Z1502,Z1502⟩,(R (R Z2164 u105 105) u122 122),Z2806⟩⟩,⟨⟨⟨Z190,(R (R (R Z3233 u59 59) u61 61) u64 64),Z190,Z190⟩,⟨Z1048,Z3908,Z1048,Z1048⟩,Z1623,Z2367⟩,⟨⟨(R Z443 u12 12),Z3412,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨Z1212,Z3978,Z1212,Z1212⟩,Z1777,Z2470⟩,⟨⟨(R u70 Z664 70),Z3596,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1406,Z4065,Z1406,Z1406⟩,(R u71 Z1991 71),(R u52 Z2673 52)⟩,⟨⟨Z858,Z3762,Z858,Z858⟩,⟨Z1529,Z4136,Z1529,Z1529⟩,(R Z2194 u59 59),Z2836⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3297,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1091 70),Z3924,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1647 1),Z2386⟩,⟨⟨(R Z496 u12 12),Z3470,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨Z1275,Z3996,Z1275,Z1275⟩,Z1847,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u7 Z700 7),Z3633,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1428,Z4082,Z1428,Z1428⟩,Z2038,Z2755⟩,⟨⟨Z898,Z3806,Z898,Z898⟩,⟨Z1546,Z4159,Z1546,Z1546⟩,Z2234,Z2895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 Z964 52),Z3863,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1573,(R u76 Z2265 76)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3318,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1139 71),Z3948,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1707,Z2414⟩,⟨⟨(R u76 Z570 76),Z3522,(R u76 Z570 76),(R u76 Z570 76)⟩,⟨(R Z1344 u59 59),Z4035,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1912 6),(R u52 (R u51 Z2597 51) 52)⟩,⟨⟨(R Z761 u12 12),Z3703,(R Z761 u12 12),(R Z761 u12 12)⟩,⟨Z1486,Z4104,Z1486,Z1486⟩,Z2086,Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1009,Z3885,Z1009,Z1009⟩,Z1601,(R u125 Z2305 125)⟩,⟨⟨(R u1 Z385 1),Z3373,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1186,Z3964,Z1186,Z1186⟩,Z1744,Z2440⟩,⟨⟨Z613,Z3572,Z613,Z613⟩,⟨Z1382,Z4052,Z1382,Z1382⟩,(R u7 Z1962 7),(R u52 (R u51 Z2656 51) 52)⟩,⟨⟨(R u1 Z808 1),Z3733,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1511,Z4122,Z1511,Z1511⟩,(R Z2169 u122 122),(R u51 Z2811 51)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u125 Z3239 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1057,Z3912,Z1057,Z1057⟩,Z1628,Z2372⟩,⟨⟨Z453,Z3418,Z453,Z453⟩,⟨(R u57 Z1225 57),Z3984,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1798 u115 115),Z2476⟩,⟨⟨(R u70 Z673 70),Z3610,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1410,Z4069,Z1410,Z1410⟩,(R u71 Z2002 71),Z2706⟩,⟨⟨Z873,Z3776,Z873,Z873⟩,⟨Z1533,Z4140,Z1533,Z1533⟩,(R (R Z2217 u105 105) u123 123),(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3301,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1100 70),Z3930,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1655 1),Z2390⟩,⟨⟨(R u76 Z507 76),Z3477,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨(R Z1293 u58 58),Z4000,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1851 u116 116),Z2541⟩,⟨⟨(R u7 Z706 7),Z3644,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1439,Z4087,Z1439,Z1439⟩,Z2048,Z2759⟩,⟨⟨Z903,Z3826,Z903,Z903⟩,⟨Z1552,Z4163,Z1552,Z1552⟩,(R Z2245 u12 12),(R Z2907 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u125 (R u121 Z3136 121) 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,Z3873,Z980,Z980⟩,Z1581,(R u76 Z2269 76)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3323,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1148 71),Z3952,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1720,Z2419⟩,⟨⟨(R u76 Z577 76),Z3539,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1348 u59 59),Z4039,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1924 6),(R u51 Z2606 51)⟩,⟨⟨Z775,Z3710,Z775,Z775⟩,⟨Z1491,Z4109,Z1491,Z1491⟩,(R (R Z2138 u46 46) u58 58),Z2791⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u125 Z3192 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1019,Z3897,Z1019,Z1019⟩,(R Z1612 u64 64),Z2358⟩,⟨⟨(R u65 Z399 65),Z3380,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1194,Z3970,Z1194,Z1194⟩,Z1751,(R (R Z2458 u46 46) u64 64)⟩,⟨⟨Z633,Z3579,Z633,Z633⟩,⟨Z1390,Z4056,Z1390,Z1390⟩,(R u7 Z1971 7),(R u52 Z2660 52)⟩,⟨⟨(R u65 Z821 65),Z3741,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1518,Z4127,Z1518,Z1518⟩,Z2177,(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u125 Z3251 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1067 6),Z3916,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1634,Z2378⟩,⟨⟨(R u76 Z460 76),Z3425,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R u57 Z1232 57),Z3988,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u52 Z1802 52),Z2485⟩,⟨⟨(R u70 Z679 70),Z3615,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1414,Z4074,Z1414,Z1414⟩,Z2011,Z2713⟩,⟨⟨Z880,Z3787,Z880,Z880⟩,⟨Z1537,Z4145,Z1537,Z1537⟩,(R (R Z2222 u105 105) u123 123),(R u52 Z2860 52)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3305,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1110,Z3934,Z1110,Z1110⟩,Z1661,Z2395⟩,⟨⟨Z519,Z3488,Z519,Z519⟩,⟨Z1312,Z4006,Z1312,Z1312⟩,Z1860,(R u52 Z2553 52)⟩,⟨⟨(R u71 Z721 71),Z3661,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1450 u61 61),Z4091,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2059,Z2764⟩,⟨⟨(R u51 Z916 51),Z3833,(R u51 Z916 51),(R u51 Z916 51)⟩,⟨Z1559,Z4167,Z1559,Z1559⟩,(R u76 Z2253 76),(R Z2911 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3052,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z947 u115 115),Z3841,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1565,(R u76 Z2258 76)⟩,⟨⟨(R u71 Z309 71),Z3310,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1122 7),Z3939,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1693,Z2404⟩,⟨⟨(R u76 Z558 76),Z3501,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨(R Z1321 u122 122),Z4011,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1876 u5 5),Z2586⟩,⟨⟨(R u71 Z730 71),Z3672,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u125 Z1458 125),Z4097,(R u125 Z1458 125),(R u125 Z1458 125)⟩,(R u57 Z2072 57),Z2770⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 (R u121 Z3144 121) 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1000 u116 116),Z3878,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1586,Z2291⟩,⟨⟨(R u1 Z370 1),Z3335,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1158,Z3957,Z1158,Z1158⟩,Z1727,Z2429⟩,⟨⟨Z590,Z3550,Z590,Z590⟩,⟨(R Z1373 u123 123),Z4045,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1944 70),(R u52 (R u51 Z2649 51) 52)⟩,⟨⟨Z789,Z3718,Z789,Z789⟩,⟨Z1497,Z4114,Z1497,Z1497⟩,Z2156,Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3211,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1035,Z3905,Z1035,Z1035⟩,Z1617,Z2363⟩,⟨⟨Z431,Z3388,Z431,Z431⟩,⟨Z1204,Z3975,Z1204,Z1204⟩,Z1768,Z2463⟩,⟨⟨(R u6 Z647 6),Z3591,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1403,Z4062,Z1403,Z1403⟩,(R u7 Z1978 7),(R u52 Z2665 52)⟩,⟨⟨Z847,Z3758,Z847,Z847⟩,⟨Z1525,Z4132,Z1525,Z1525⟩,(R Z2191 u59 59),(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3292,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1077 6),Z3921,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1639,Z2383⟩,⟨⟨Z490,Z3445,Z490,Z490⟩,⟨Z1270,Z3993,Z1270,Z1270⟩,Z1836,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z694 7),Z3623,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1419,Z4079,Z1419,Z1419⟩,Z2025,(R Z2749 u113 113)⟩,⟨⟨Z892,Z3801,Z892,Z892⟩,⟨Z1543,Z4151,Z1543,Z1543⟩,Z2228,Z2887⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3099 u116 116) u122 122) u123 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z952,Z3860,Z952,Z952⟩,Z1570,(R u76 Z2262 76)⟩,⟨⟨(R u71 Z313 71),Z3314,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1129 7),Z3945,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1698,Z2411⟩,⟨⟨(R u76 Z566 76),Z3517,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨Z1333,Z4032,Z1333,Z1333⟩,(R Z1901 u69 69),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z749,Z3690,Z749,Z749⟩,⟨Z1483,Z4101,Z1483,Z1483⟩,(R u57 Z2080 57),Z2780⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3158,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1004,Z3882,Z1004,Z1004⟩,Z1593,(R (R Z2300 u46 46) u61 61)⟩,⟨⟨(R u1 Z379 1),Z3351,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1174,Z3961,Z1174,Z1174⟩,Z1736,Z2433⟩,⟨⟨(R Z602 u5 5),Z3566,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1377,Z4049,Z1377,Z1377⟩,(R u70 Z1950 70),(R u52 (R u51 Z2653 51) 52)⟩,⟨⟨(R u1 Z802 1),Z3724,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1508,Z4119,Z1508,Z1508⟩,(R (R Z2166 u105 105) u122 122),(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1051 u69 69),Z3909,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1624,Z2368⟩,⟨⟨(R u76 Z448 76),Z3413,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨Z1213,Z3981,Z1213,Z1213⟩,Z1783,Z2471⟩,⟨⟨(R u70 Z667 70),Z3602,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u76 Z1407 76),Z4066,(R u76 Z1407 76),(R u76 Z1407 76)⟩,(R u71 Z1993 71),Z2700⟩,⟨⟨Z860,Z3763,Z860,Z860⟩,⟨Z1530,Z4137,Z1530,Z1530⟩,(R Z2195 u59 59),Z2840⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3298,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1095 70),Z3925,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1649 1),Z2387⟩,⟨⟨(R u76 Z503 76),Z3471,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨Z1281,Z3997,Z1281,Z1281⟩,(R Z1848 u116 116),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u7 Z701 7),Z3635,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1430,Z4083,Z1430,Z1430⟩,Z2042,Z2756⟩,⟨⟨Z899,Z3810,Z899,Z899⟩,⟨Z1547,Z4160,Z1547,Z1547⟩,Z2235,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3103 u116 116) u123 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 Z966 52),Z3864,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1575,Z2266⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3319,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1142 71),Z3949,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1710,Z2415⟩,⟨⟨(R u76 Z574 76),Z3524,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1345 u59 59),Z4036,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1915 6),(R u52 (R u51 Z2598 51) 52)⟩,⟨⟨(R u76 Z766 76),Z3706,(R u76 Z766 76),(R u76 Z766 76)⟩,⟨Z1487,Z4105,Z1487,Z1487⟩,Z2117,Z2785⟩⟩,⟨⟨⟨Z88,(R (R (R Z3183 u46 46) u58 58) u61 61),Z88,Z88⟩,⟨Z1013,Z3886,Z1013,Z1013⟩,(R Z1609 u64 64),(R Z2324 u105 105)⟩,⟨⟨(R u1 Z386 1),Z3375,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1187,Z3965,Z1187,Z1187⟩,Z1746,Z2442⟩,⟨⟨(R Z627 u69 69),Z3574,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1384,Z4053,Z1384,Z1384⟩,(R u7 Z1965 7),(R u52 (R u51 Z2657 51) 52)⟩,⟨⟨(R u1 Z809 1),Z3735,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1512,Z4123,Z1512,Z1512⟩,Z2170,Z2814⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u125 Z3240 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1060 6),Z3913,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1629,Z2374⟩,⟨⟨Z454,Z3420,Z454,Z454⟩,⟨(R u57 Z1226 57),Z3985,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1799,Z2482⟩,⟨⟨(R u70 Z674 70),Z3611,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u76 Z1411 76),Z4070,(R u76 Z1411 76),(R u76 Z1411 76)⟩,(R u71 Z2003 71),Z2707⟩,⟨⟨Z875,Z3778,Z875,Z875⟩,⟨Z1534,Z4142,Z1534,Z1534⟩,(R (R Z2219 u105 105) u123 123),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3302,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1102 70),Z3931,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1656 1),Z2392⟩,⟨⟨(R u76 Z510 76),Z3479,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R Z1294 u58 58),Z4001,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1853,(R u52 Z2544 52)⟩,⟨⟨(R u71 Z714 71),Z3645,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1440,Z4088,Z1440,Z1440⟩,Z2049,Z2760⟩,⟨⟨(R u51 Z905 51),Z3827,(R u51 Z905 51),(R u51 Z905 51)⟩,⟨Z1553,Z4164,Z1553,Z1553⟩,Z2250,(R Z2908 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u125 (R u121 Z3137 121) 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z988,Z3874,Z988,Z988⟩,Z1582,Z2270⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3327,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1152 71),Z3953,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1721,Z2420⟩,⟨⟨(R u76 Z578 76),Z3545,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1365,Z4040,Z1365,Z1365⟩,(R Z1926 u46 46),(R u51 Z2607 51)⟩,⟨⟨(R u76 Z777 76),Z3712,(R u76 Z777 76),(R u76 Z777 76)⟩,⟨Z1492,Z4110,Z1492,Z1492⟩,(R (R Z2140 u46 46) u58 58),Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u125 Z3194 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1022,Z3898,Z1022,Z1022⟩,(R Z1613 u64 64),Z2359⟩,⟨⟨(R u65 Z405 65),Z3382,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1196,Z3971,Z1196,Z1196⟩,(R u51 Z1754 51),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u6 Z635 6),Z3581,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1393,Z4058,Z1393,Z1393⟩,(R u7 Z1973 7),(R u52 Z2661 52)⟩,⟨⟨(R u65 Z824 65),Z3750,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1519,Z4128,Z1519,Z1519⟩,Z2179,(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u125 Z3253 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1069 6),Z3917,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1635,Z2379⟩,⟨⟨(R u76 Z463 76),Z3427,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R u57 Z1234 57),Z3989,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u52 Z1811 52),Z2486⟩,⟨⟨Z682,Z3616,Z682,Z682⟩,⟨(R u76 Z1415 76),Z4075,(R u76 Z1415 76),(R u76 Z1415 76)⟩,Z2013,(R Z2721 u61 61)⟩,⟨⟨Z882,Z3789,Z882,Z882⟩,⟨Z1538,Z4146,Z1538,Z1538⟩,Z2223,Z2863⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3306,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1113 7),Z3935,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1670 65),Z2396⟩,⟨⟨Z526,Z3489,Z526,Z526⟩,⟨(R (R Z1317 u89 89) u122 122),Z4007,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1866,(R u52 Z2554 52)⟩,⟨⟨(R u71 Z723 71),Z3663,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1451 u61 61),Z4092,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2060,Z2765⟩,⟨⟨Z919,Z3835,Z919,Z919⟩,Z1561,Z2254,(R u57 Z2926 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459416 ok2459416)
