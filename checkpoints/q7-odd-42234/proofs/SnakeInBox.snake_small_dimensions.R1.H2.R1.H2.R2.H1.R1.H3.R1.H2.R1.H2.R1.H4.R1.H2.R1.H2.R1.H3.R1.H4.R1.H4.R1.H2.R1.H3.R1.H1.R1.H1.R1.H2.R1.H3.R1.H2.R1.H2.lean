import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2312359 : Store4 := (node (node (node (node (node (lf 286739) (lf 252231819058266134) (lf 53332488618016) (lf 286739)) (node (lf 101715094462613) (lf 140200686117047) (lf 130307900137643) (lf 101715094462613)) (node (lf 11476983971) (lf 8560262142083443769540) (lf 9445818463007429755056) (lf 11476983971)) (node (lf 4094009387) (lf 1080987069898670280) (lf 3178833) (lf 4094009387))) (node (node (lf 147339658756124) (lf 101717107875993) (lf 59380608024612) (lf 147339658756124)) (node (lf 12550643867) (lf 9445602264933595480224) (lf 132507057873101) (lf 12550643867)) (node (lf 10847144912193109418018) (lf 15772278987) (lf 141304358904033) (lf 10847144912193109418018)) (node (lf 8707709976289488486564) (lf 118761685827734) (lf 1376296) (lf 8707709976289488486564))) (node (node (lf 84672462880915) (lf 1548349) (lf 1908841) (lf 84672462880915)) (node (lf 14832607389) (lf 13490495683) (lf 69826438291503) (lf 14832607389)) (node (lf 3837174991453258285064) (lf 15906611405) (lf 3260685) (lf 3837174991453258285064)) (node (lf 16040583343) (lf 14564270233) (lf 105565330604086) (lf 16040583343))) (node (node (lf 118207768879251) (lf 69823350956087) (lf 7584161833) (lf 118207768879251)) (node (lf 10625756967207516225564) (lf 1035945575865450695) (lf 1974385) (lf 10625756967207516225564)) (node (lf 1400875) (lf 1712209) (lf 3211559) (lf 1400875)) (node (lf 132503030833321) (lf 15101304989) (lf 117661166649416) (lf 132503030833321)))) (node (node (node (lf 1597587) (lf 855785096552431766) (lf 17248821409) (lf 1597587)) (node (lf 7969714099905612644488) (lf 105015911309471) (lf 129758144315562) (lf 7969714099905612644488)) (node (lf 1315075283132653602) (lf 8560262142083443769480) (lf 6577340466) (lf 1315075283132653602)) (node (lf 7315234853) (lf 1777861) (lf 3195229) (lf 7315234853))) (node (node (lf 13691617436) (lf 101717040758936) (lf 1892455) (lf 13691617436)) (node (lf 12550627475) (lf 5033730115) (lf 130307833036972) (lf 12550627475)) (node (lf 127005338443943) (lf 5167996997) (lf 141304291655872) (lf 127005338443943)) (node (lf 4228243495) (lf 53332287348761) (lf 126455112319016) (lf 4228243495))) (node (node (lf 10268876947) (lf 4362575917) (lf 7584161895) (lf 10268876947)) (node (lf 4228112407) (lf 1630279) (lf 132507192090831) (lf 4228112407)) (node (lf 128104447402149) (lf 5302214727) (lf 3244303) (lf 128104447402149)) (node (lf 62125695672361) (lf 1810587) (lf 126456051843126) (lf 62125695672361))) (node (node (lf 100615985488019) (lf 69823216705591) (lf 132506789404841) (lf 100615985488019)) (node (lf 123708011454623) (lf 3837319128084159971396) (lf 508966138500743216) (lf 123708011454623)) (node (lf 129204361732267) (lf 62128917192781) (lf 3178801) (lf 129204361732267)) (node (lf 1080961229026328744) (lf 1843359) (lf 131954818023496) (lf 1080961229026328744)))) (node (node (node (lf 40134926082057) (lf 4362543159) (lf 811075) (lf 40134926082057)) (node (lf 7969822190145161560200) (lf 140200551833759) (lf 893035) (lf 7969822190145161560200)) (node (lf 11544101029) (lf 1486246156383649867) (lf 753724) (lf 11544101029)) (node (lf 12684992683) (lf 1613973) (lf 3309935) (lf 12684992683))) (node (node (lf 1695919) (lf 279256166205636634) (lf 468430992672604198) (lf 1695919)) (node (lf 4093911069) (lf 13356277955) (lf 69826572574827) (lf 4093911069)) (node (lf 127005875298467) (lf 7315529805) (lf 3195139) (lf 127005875298467)) (node (lf 11879702695) (lf 6510288921) (lf 1572928) (lf 11879702695))) (node (node (lf 1237015) (lf 106115557187741) (lf 57731273269289) (lf 1237015)) (node (lf 1302683) (lf 56630687948871) (lf 132507192058031) (lf 1302683)) (node (lf 128104447402121) (lf 14027448519) (lf 3227925) (lf 128104447402121)) (node (lf 11216124835161333678124) (lf 6510321741) (lf 126456320278586) (lf 11216124835161333678124))) (node (node (lf 963870386419851410) (lf 69823216672799) (lf 131957033582760) (lf 963870386419851410)) (node (lf 1008894837821505688) (lf 128106595147973) (lf 141303419347121) (lf 1008894837821505688)) (node (lf 102816082649251) (lf 12396716473473078771788) (lf 3277117) (lf 102816082649251)) (node (lf 3959840787) (lf 2089175) (lf 126458870415456) (lf 3959840787)))) (node (node (node (lf 13423018121) (lf 4362543129) (lf 6913024035) (lf 13423018121)) (node (lf 102815008792731) (lf 292766964886405152) (lf 7584194637) (lf 102815008792731)) (node (lf 56628540153895) (lf 129206375243971) (lf 17249067247) (lf 56628540153895)) (node (lf 15906250925) (lf 48384350765078) (lf 3219847) (lf 15906250925))) (node (node (lf 5570224147) (lf 104466222637210) (lf 130857454854310) (lf 5570224147)) (node (lf 10537361557) (lf 1613893) (lf 69826438324327) (lf 10537361557)) (node (lf 1384489) (lf 13758980293) (lf 3178761) (lf 1384489)) (node (lf 12819226795) (lf 123709622509721) (lf 1884262) (lf 12819226795))) (node (node (lf 47832446984211) (lf 105565801250972) (lf 860233) (lf 47832446984211)) (node (lf 1318945) (lf 127008023060679) (lf 131407411994799) (lf 1318945)) (node (lf 8560081976655523119240) (lf 16040714443) (lf 3211553) (lf 8560081976655523119240)) (node (lf 106114751783081) (lf 15101305037) (lf 117660629778496) (lf 106114751783081))) (node (node (lf 3246879176145877778452) (lf 106115691405471) (lf 495455339820105802) (lf 3246879176145877778452)) (node (lf 2885984291) (lf 128107132035269) (lf 9445818464107210014896) (lf 2885984291)) (node (lf 837765199746654370) (lf 132506252353741) (lf 3195205) (lf 837765199746654370)) (node (lf 30239992635415) (lf 1144037465017401502) (lf 139653412798566) (lf 30239992635415))))) (node (node (node (node (lf 548899) (lf 104465954168998) (lf 53332220182560) (lf 548899)) (node (lf 101715631349911) (lf 140200686117039) (lf 130857723322570) (lf 101715631349911)) (node (lf 93469629776035) (lf 7969930299079227113608) (lf 811091) (lf 93469629776035)) (node (lf 3288703013) (lf 5839151171) (lf 3211601) (lf 3288703013))) (node (node (lf 1417373) (lf 106115288604825) (lf 57181181870116) (lf 1417373)) (node (lf 102815008776339) (lf 9445602264933327044768) (lf 132507057873069) (lf 102815008776339)) (node (lf 96218610196643) (lf 15772246211) (lf 141304358904001) (lf 96218610196643)) (node (lf 1433647) (lf 1777753) (lf 109962437656616) (lf 1433647))) (node (node (lf 1220629) (lf 4362575931) (lf 860263) (lf 1220629)) (node (lf 8117414157133615939732) (lf 13758931139) (lf 110620845065368920025317422) (lf 8117414157133615939732)) (node (lf 3837174995301750325256) (lf 8707854109071898132676) (lf 3326221) (lf 3837174995301750325256)) (node (lf 8781505959783715651750) (lf 123709622395033) (lf 109963377180726) (lf 8781505959783715651750))) (node (node (lf 100615985504407) (lf 69823350956079) (lf 62129453998121) (lf 100615985504407)) (node (lf 106113677910173) (lf 1035945575865442498) (lf 508967238281003088) (lf 106113677910173)) (node (lf 10994520702001000833058) (lf 53331750412361) (lf 3227943) (lf 10994520702001000833058)) (node (lf 132504104607917) (lf 1843415) (lf 123158724870216) (lf 132504104607917)))) (node (node (node (lf 1597603) (lf 104465886920854) (lf 9445746396616225063072) (lf 1597603)) (node (lf 7969822190145161576596) (lf 140200551866543) (lf 130857655943338) (lf 7969822190145161576596)) (node (lf 95119098552483) (lf 8560262142083443753096) (lf 7315628093) (lf 95119098552483)) (node (lf 7315365933) (lf 1777813) (lf 3277149) (lf 7315365933))) (node (node (lf 148439304618014) (lf 105565532782744) (lf 61029808136231) (lf 148439304618014)) (node (lf 837756402579759250) (lf 5570601027) (lf 131957301805228) (lf 837756402579759250)) (node (lf 127005875314855) (lf 6241755211) (lf 141303352131776) (lf 127005875314855)) (node (lf 7449468967) (lf 5973401673) (lf 131952670539816) (lf 7449468967))) (node (node (lf 10537312403) (lf 4362575901) (lf 62129454243913) (lf 10537312403)) (node (lf 12819112095) (lf 47833655337027) (lf 132507192090799) (lf 12819112095)) (node (lf 97318121824393) (lf 7449731147) (lf 3260687) (lf 97318121824393)) (node (lf 62126769446953) (lf 1663131) (lf 128655075131446) (lf 62126769446953))) (node (node (lf 118209782145171) (lf 69823216705583) (lf 128108608430249) (lf 118209782145171)) (node (lf 106113677893785) (lf 3837319124235667931144) (lf 141303419363561) (lf 106113677893785)) (node (lf 102815948431523) (lf 62128917192777) (lf 3211569) (lf 102815948431523)) (node (lf 1080969475564880044) (lf 15101255887) (lf 123159664394326) (lf 1080969475564880044)))) (node (node (node (lf 145140366901257) (lf 3825655849) (lf 811043) (lf 145140366901257)) (node (lf 1269787) (lf 1581121) (lf 7315742765) (lf 1269787)) (node (lf 1368103) (lf 13893214411) (lf 1040494) (lf 1368103)) (node (lf 15906218155) (lf 120960776175764) (lf 3342703) (lf 15906218155))) (node (node (lf 13825851550) (lf 279255615845777434) (lf 495453140528185382) (lf 13825851550)) (node (lf 6241394717) (lf 13624713411) (lf 69826572574823) (lf 6241394717)) (node (lf 127005875364007) (lf 6241755205) (lf 3219847) (lf 127005875364007)) (node (lf 12819243183) (lf 5973286937) (lf 1638472) (lf 12819243183))) (node (node (lf 47830433718291) (lf 105565801365676) (lf 925801) (lf 47830433718291)) (node (lf 12819095703) (lf 118210990497987) (lf 140203907735727) (lf 12819095703)) (node (lf 128104447385737) (lf 1712335) (lf 3227927) (lf 128104447385737)) (node (lf 11216124835161333661736) (lf 6510321693) (lf 128655343566906) (lf 11216124835161333661736))) (node (node (lf 1253401) (lf 96111964126363120197550110) (lf 128108541313192) (lf 1253401)) (node (lf 1008911880453079196) (lf 119311039013063) (lf 141303419314385) (lf 1008911880453079196)) (node (lf 129204361715875) (lf 132505178595529) (lf 3277119) (lf 129204361715875)) (node (lf 1499191) (lf 1761439) (lf 128657893703776) (lf 1499191)))) (node (node (node (lf 13423149193) (lf 3825541145) (lf 6644342821) (lf 13423149193)) (node (lf 10671595675) (lf 7121298999747529801888) (lf 7584194605) (lf 10671595675)) (node (lf 56628540137507) (lf 15772262603) (lf 17249067199) (lf 56628540137507)) (node (lf 12684992677) (lf 396364601467912214) (lf 1245208) (lf 12684992677))) (node (node (lf 10134659219) (lf 855787295844155546) (lf 1071984270166769830) (lf 10134659219)) (node (lf 12684861595) (lf 4899512387) (lf 69826438324303) (lf 12684861595)) (node (lf 22542605918217) (lf 15906480331) (lf 3178765) (lf 22542605918217)) (node (lf 16040452267) (lf 119311441666201) (lf 1917034) (lf 16040452267))) (node (node (lf 47832447049751) (lf 1564735) (lf 860201) (lf 47832447049751)) (node (lf 53330676293661) (lf 127007486173379) (lf 140203773485231) (lf 53330676293661)) (node (lf 8560118005452542083208) (lf 1695943) (lf 3277089) (lf 8560118005452542083208)) (node (lf 132503030849705) (lf 1810637) (lf 126456722931776) (lf 132503030849705))) (node (node (lf 3246879176145877778440) (lf 140200686117051) (lf 495455339820105770) (lf 3246879176145877778440)) (node (lf 2886000675) (lf 114912455598217) (lf 8892402629997261095088) (lf 2886000675)) (node (lf 1053937981860438178) (lf 132506252353737) (lf 3227973) (lf 1053937981860438178)) (node (lf 34638307581975) (lf 1843297) (lf 131957099724906) (lf 34638307581975))))) (node (node (node (node (lf 141841429446674) (lf 104465954168982) (lf 436899747296051232) (lf 141841429446674)) (node (lf 119307817394327) (lf 140200686117023) (lf 130857723322538) (lf 119307817394327)) (node (lf 2751766563) (lf 8560226109437932765320) (lf 811059) (lf 2751766563)) (node (lf 4094042157) (lf 5839151123) (lf 3342673) (lf 4094042157))) (node (node (lf 1679517) (lf 105565532897448) (lf 59380205125668) (lf 1679517)) (node (lf 10671579283) (lf 9445602263833815416992) (lf 131957302051020) (lf 10671579283)) (node (lf 127004935774371) (lf 1053955576194228418) (lf 141303419248833) (lf 127004935774371)) (node (lf 4228259887) (lf 53332287348809) (lf 117659019165736) (lf 4228259887))) (node (node (lf 151734483853330) (lf 4094124077) (lf 7047274569) (lf 151734483853330)) (node (lf 4228128799) (lf 13758963909) (lf 132507192090855) (lf 4228128799)) (node (lf 3837174995301750308872) (lf 1695823) (lf 3162383) (lf 3837174995301750308872)) (node (lf 1450033) (lf 1008925627905540248) (lf 117659958689846) (lf 1450033))) (node (node (lf 118208171548823) (lf 69823350956063) (lf 7047028777) (lf 118208171548823)) (node (lf 106113677910169) (lf 1646665) (lf 508967238281003056) (lf 106113677910169)) (node (lf 10994736874783114616866) (lf 62128917192783) (lf 3162411) (lf 10994736874783114616866)) (node (lf 132504104607913) (lf 1843407) (lf 126457259802696) (lf 132504104607913)))) (node (node (node (lf 13020446866) (lf 1515577) (lf 843875) (lf 13020446866)) (node (lf 7969822186296669536392) (lf 140200551866527) (lf 1941613) (lf 7969822186296669536392)) (node (lf 11275640994) (lf 1663051) (lf 884828) (lf 11275640994)) (node (lf 11879686315) (lf 1810629) (lf 3318163) (lf 11879686315))) (node (node (lf 1433759) (lf 1531963) (lf 495453140528414790) (lf 1433759)) (node (lf 1286173) (lf 5570617411) (lf 1957999) (lf 1286173)) (node (lf 100617059360931) (lf 5436448837) (lf 3162371) (lf 100617059360931)) (node (lf 7449600047) (lf 5973401625) (lf 1490998) (lf 7449600047))) (node (node (lf 10537345173) (lf 11658630518499585654812) (lf 7047274569) (lf 10537345173)) (node (lf 1319071) (lf 56630687899719) (lf 140203907735783) (lf 1319071)) (node (lf 128104984289447) (lf 7449731143) (lf 3293455) (lf 128104984289447)) (node (lf 11215908654132681343016) (lf 14765605018) (lf 131953610063926) (lf 11215908654132681343016))) (node (node (lf 963857191877664914) (lf 69823216705567) (lf 132506789159081) (lf 963857191877664914)) (node (lf 123708011454621) (lf 3837319128084159971336) (lf 141303419347177) (lf 123708011454621)) (node (lf 129204227498147) (lf 12396644407632502292552) (lf 3309873) (lf 129204227498147)) (node (lf 3959873587) (lf 15101255839) (lf 126458199326806) (lf 3959873587)))) (node (node (node (lf 110512261243017) (lf 3825655833) (lf 7181492323) (lf 110512261243017)) (node (lf 1270031589472165906) (lf 292768064666533920) (lf 7315742765) (lf 1270031589472165906)) (node (lf 56627600613411) (lf 129206509478091) (lf 8523726910) (lf 56627600613411)) (node (lf 11879686309) (lf 1761367) (lf 3252619) (lf 11879686309))) (node (node (lf 1543675923) (lf 103916399583387) (lf 128108608413863) (lf 1543675923)) (node (lf 6241624093) (lf 13624729795) (lf 69826572574799) (lf 6241624093)) (node (lf 1035923583082487970) (lf 7315628109) (lf 3227907) (lf 1035923583082487970)) (node (lf 16040468655) (lf 15101272279) (lf 1753174) (lf 16040468655))) (node (node (lf 47830836387863) (lf 105565801365660) (lf 7584161865) (lf 47830836387863)) (node (lf 1302679) (lf 127007083520195) (lf 140203773485287) (lf 1302679)) (node (lf 128104984289417) (lf 13893198023) (lf 3195163) (lf 128104984289417)) (node (lf 97318524526761) (lf 1567305453124812828) (lf 131953878499386) (lf 97318524526761))) (node (node (lf 18143619768329) (lf 106115691405495) (lf 131957033337000) (lf 18143619768329)) (node (lf 1008911880453079192) (lf 128107668906183) (lf 141303419314353) (lf 1008911880453079192)) (node (lf 129205167055019) (lf 132506252353743) (lf 3350935) (lf 129205167055019)) (node (lf 34638441930791) (lf 2089167) (lf 128658296356966) (lf 34638441930791)))) (node (node (node (lf 368669) (lf 106115288719529) (lf 7315431461) (lf 368669)) (node (lf 102814874558611) (lf 9445602264933595545776) (lf 893005) (lf 102814874558611)) (node (lf 56628540203047) (lf 13893198019) (lf 17114718399) (lf 56628540203047)) (node (lf 15906218149) (lf 48384350666774) (lf 117657945423896) (lf 15906218149))) (node (node (lf 10403094675) (lf 103366643761306) (lf 127558852591782) (lf 10403094675)) (node (lf 10805813397) (lf 5167980613) (lf 69826438324271) (lf 10805813397)) (node (lf 26940786663433) (lf 15906513101) (lf 3195149) (lf 26940786663433)) (node (lf 12819226791) (lf 15101272265) (lf 1966192) (lf 12819226791))) (node (node (lf 10256632915856673923090) (lf 35738356244535) (lf 7047028777) (lf 10256632915856673923090)) (node (lf 53330676293657) (lf 127008023109831) (lf 140203773452463) (lf 53330676293657)) (node (lf 8560118009301034123400) (lf 16040714439) (lf 3195173) (lf 8560118009301034123400)) (node (lf 132504104607919) (lf 1810589) (lf 128655746220096) (lf 132504104607919))) (node (node (lf 3246879176145877762056) (lf 106115691372719) (lf 495455339819909162) (lf 3246879176145877762056)) (node (lf 11208532131) (lf 128107668906181) (lf 9445818464107209818288) (lf 11208532131)) (node (lf 1053944578930204834) (lf 1008921229322191048) (lf 3162443) (lf 1053944578930204834)) (node (lf 279253966913945638) (lf 53332488683600) (lf 139653681234026) (lf 279253966913945638))))) (node (node (node (node (lf 1335443) (lf 101167352037526) (lf 15101206689) (lf 1335443)) (node (lf 6789122479188201341064) (lf 105015911309487) (lf 1071986469458493610) (lf 6789122479188201341064)) (node (lf 3020234789) (lf 8560262138234951729288) (lf 679987) (lf 3020234789)) (node (lf 4094009381) (lf 1522263958621798418) (lf 3277139) (lf 4094009381))) (node (node (lf 1679533) (lf 105565532897432) (lf 59380607778852) (lf 1679533)) (node (lf 12550660251) (lf 4765294659) (lf 131957302050988) (lf 12550660251)) (node (lf 100617059377319) (lf 1679437) (lf 141304291786976) (lf 100617059377319)) (node (lf 3154468903) (lf 6510288983) (lf 123156577386536) (lf 3154468903))) (node (node (lf 86321931657363) (lf 4094124061) (lf 7047274537) (lf 86321931657363)) (node (lf 2080595991) (lf 112163609419970) (lf 140203907735787) (lf 2080595991)) (node (lf 101716168335525) (lf 7449747535) (lf 3211535) (lf 101716168335525)) (node (lf 62125695688745) (lf 1810635) (lf 123157516910646) (lf 62125695688745))) (node (node (lf 118209782161559) (lf 34638576148511) (lf 132506789404873) (lf 118209782161559)) (node (lf 123705863954585) (lf 44535120437257) (lf 508967238012370992) (lf 123705863954585)) (node (lf 102816082665643) (lf 53331750395977) (lf 3195179) (lf 102816082665643)) (node (lf 864788446912544936) (lf 2089185) (lf 128656283091016) (lf 864788446912544936)))) (node (node (node (lf 1122313) (lf 35737953558553) (lf 876643) (lf 1122313)) (node (lf 7969822190145161576584) (lf 140200551833775) (lf 7584194667) (lf 7969822190145161576584)) (node (lf 11544076450) (lf 1486230763086635074) (lf 884796) (lf 11544076450)) (node (lf 11611234469) (lf 14832672917) (lf 3285391) (lf 11611234469))) (node (node (lf 1695903) (lf 279256166205636650) (lf 495453140528414758) (lf 1695903)) (node (lf 4093878299) (lf 3615931174303144902723) (lf 62129856929895) (lf 4093878299)) (node (lf 127005338427555) (lf 6241787981) (lf 3187075) (lf 127005338427555)) (node (lf 11879702699) (lf 6510288969) (lf 1523770) (lf 11879702699))) (node (node (lf 85772108734610) (lf 106115557187757) (lf 7047274537) (lf 85772108734610)) (node (lf 10671579287) (lf 56630687883331) (lf 132507192058063) (lf 10671579287)) (node (lf 128105521160359) (lf 14027448523) (lf 3326223) (lf 128105521160359)) (node (lf 11216124826914795126824) (lf 1810525) (lf 117660227125306) (lf 11216124826914795126824))) (node (node (lf 963870386419859607) (lf 69823216672815) (lf 131957033582792) (lf 963870386419859607)) (node (lf 123708011454617) (lf 3837319128084159954952) (lf 132507057856721) (lf 123708011454617)) (node (lf 129205167038635) (lf 12396716465226540220488) (lf 3195197) (lf 129205167038635)) (node (lf 3691405347) (lf 1761487) (lf 128657222615126) (lf 3691405347)))) (node (node (node (lf 11275534473) (lf 4362543145) (lf 6913024067) (lf 11275534473)) (node (lf 87421711769747) (lf 292768064398032928) (lf 925805) (lf 87421711769747)) (node (lf 56628003282983) (lf 13758980291) (lf 1040446) (lf 56628003282983)) (node (lf 12685025453) (lf 48384350765126) (lf 3187075) (lf 12685025453))) (node (node (lf 1812127763) (lf 104466222637226) (lf 130857454854342) (lf 1812127763)) (node (lf 10805813403) (lf 111063963566275) (lf 69826572574767) (lf 10805813403)) (node (lf 1035927981531652258) (lf 14027432139) (lf 3350935) (lf 1035927981531652258)) (node (lf 11745452199) (lf 123709622509769) (lf 1835104) (lf 11745452199))) (node (node (lf 47832447000599) (lf 103916332482716) (lf 7584161833) (lf 47832447000599)) (node (lf 1564831) (lf 127007486189767) (lf 131407411994831) (lf 1564831)) (node (lf 6789194545579406164104) (lf 1695947) (lf 3178785) (lf 6789194545579406164104)) (node (lf 132503030849709) (lf 1843421) (lf 139650460008506) (lf 132503030849709))) (node (node (lf 31337759301641) (lf 106115691405487) (lf 1925227) (lf 31337759301641)) (node (lf 2617548835) (lf 119310502125705) (lf 9445818464107210014928) (lf 2617548835)) (node (lf 129205167022243) (lf 132505178579145) (lf 3178821) (lf 129205167022243)) (node (lf 34638441930775) (lf 2089119) (lf 131956831289446) (lf 34638441930775)))) (node (node (node (lf 630829) (lf 106115288719513) (lf 59380608024644) (lf 630829)) (node (lf 10537361555) (lf 9445602264933595545760) (lf 892973) (lf 10537361555)) (node (lf 10847144907794660253730) (lf 129206509461699) (lf 140754603065534) (lf 10847144907794660253730)) (node (lf 15906349229) (lf 14430036119) (lf 123155503644696) (lf 15906349229))) (node (node (lf 10403111059) (lf 104466155389082) (lf 130857387475110) (lf 10403111059)) (node (lf 12684861589) (lf 1459208065542299714) (lf 69826438291535) (lf 12684861589)) (node (lf 26940786647049) (lf 15906480325) (lf 3244301) (lf 26940786647049)) (node (lf 16040452263) (lf 15101272217) (lf 2080894) (lf 16040452263))) (node (node (lf 100615582834835) (lf 69823350956091) (lf 7584161865) (lf 100615582834835)) (node (lf 10625612834976808796184) (lf 963883583378350274) (lf 9372026984762097385646) (lf 10625612834976808796184)) (node (lf 8560118009301034107016) (lf 1958095) (lf 3227941) (lf 8560118009301034107016)) (node (lf 106114751766697) (lf 15101305037) (lf 131954281152576) (lf 106114751766697))) (node (node (lf 84122774184073) (lf 106115691372703) (lf 486447590205374506) (lf 84122774184073)) (node (lf 11476967587) (lf 128106595131529) (lf 9445818464106941382832) (lf 11476967587)) (node (lf 1417261) (lf 1080987069898670284) (lf 3342667) (lf 1417261)) (node (lf 279253966913945622) (lf 53332488683552) (lf 139654083887216) (lf 279253966913945622))))))
set_option maxRecDepth 524288 in
private def p2312359 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1c1e099867900651c1606883cc81bf037c2adc5410ab5159623280110ac91c0e099843e8df702e401e804e8d0b046431441c7896e071a30bc26d04d6178a2b2c62b069a0bb2273c49f0ac90e7e0f684e6812b08b42df85b7012a0ec42b985170cfe16b4136826b04be16c437f83cf07a21bec2df8513095a145c12d85b7068a18b431e834d097612d406c85b90b7616f430b82410a1e12342428191073e0fe401680d50d0a05e21cfc3f3006604cc1cf4617854207740f1803307e616d41ce80510d0a05e424286170d420c8c04d800d0e03012c06146ff8a2e09ac13685110a1a0ff437382450662151a37ec26b0df71bec2f140958b3616dc04a83d107a615cc28b85ad04b609b4135825f0b62087c36e858d0de31bc437dc53d0c43091424f850e812b166c2db85110a1a188412282470b6215cc28b85ad04b609b4135821f012a155e36e858c880b0cdc1be40c78486037414a40958dce151437a85570662101201bc0c7006e025237cc40d088e108a2c5c3d50a6a162a1b3c3d106cd01761ce83970072017237ac53d0dea178a37bc1e30a011bd6373862b07a21bce36a84028003000400183868de315642f1862b01be100a377c34d072d1bb620785ba8dd716ec25885bc8dd3119c3184101820205e231dc3bb0c751b9e31583fc8dcb103c2f7416d82da1212371c0cd05410e7e105839f087d0bbe00882ee8dc30d5c336440581be101236fc117022a18021b3c36707f91b760338204824305140a180f70241139e13481fe838f071c27346db84da09ac2a346d984be145a36bc53303a11b5606f85350ab5085e2d882170b411b4e2d082130b59121e0b484868da30d4c1ad830886d305dc253436586d20d942a342318ba6177412e82308d9f12442e546cd843600440a246cb819a03c2364c12f087d1b1e35084828d8b119c21b46c386b60d5c15b406f81aa01ba1c0c35307011b061ad82e28d7b1af424885fc8d7f034405546bd8d6e17f235dc66f0d73124420f46b7881e107a2fdc497092217ea35ac35f09be00b41fc46b389d613b424145eb81aa01b22cfc0d500e116760db80328b2f165c2f583ad0b3d161e1ed85868b3306342424597874e0ec42ce459585660b0c2c4458f887210fc17a84748b1b16dc1d385b48b13120c2b384aa8b0f0f1c1ee8567005115d619182b68acf120c0c9848a8acb041c30a40218aea0082015c58d005515062c785408a6b163c29a40058b2a00122afc5950abd154e2ca85528aa316542a8455d8b3216222a6c5990acd152e2cc855c8a87165c2b243878b0e0e1a015c54d005515062a5802a8043150c010453f8a7e008229ac5410041001629a80048d070eac341467b881a19ea33cc21f0cf103fe0c780fe873f03541cf466d867219b2358c02704b11abe00a808e85bb0b7421f46ad8642120a355c32109ae120a354c01506111a9e00a809086a30d4421b46a582ce070a351c0d104711a8625084a3005115162a2802a8d170b34345463f875e18fa0d5c1ad035607f234fc42d0a060e5a34ec49709c51a6e07682a08a6314c40024699839a14ce01085330ad515ee2ca857a8d2f090411b45798b3215e207fc0ff021d1a5608082368d2712e4289469182ee08da345c68b08591a3e120850e8d1b125c287468b8a060e6a305c52506f613fa253c23f046e02ec30544a5894a009c25346898842109c20882be8d0f04ac10144e58256117222bc45709c91a16098820a8d070b341ce468180ae0e7233fc3d30a2202c41ff467d84e2145a33dc443086119e613f8063040919de2e982430bb919d619e837c8ce7134c338c28b0a3d19be206840f0be915162cb85448cdb0acc19241cb839613a2335c223053519a612f8514891f123c207842083f707ec21945498a9200aa333c497083d199624b850c8cc712bc20a842c8cc30dac1d783fc8cb70b2432d465f80ce087c047465d80ce023a272c1cb09c9196e256842c8cb312c4289465786d613a232ac2bd083d194e248850e8ca3103c2478453083d14c62cc85308a8f151c015464f80ae0802326c36b09c514ee29d80208a5f1244286452d8a5e14b2325c25b04820a822c8c2cd072d15f601584c30a9a16342c842558b2e15f2129c2550046094a324c12b02b916ae097843888bb0874101445588ba115422b85a288bb17a422e85aa8c8f0b5c21b464588ce10e2321c4ad0a2515ce13485168adf12cc2894273805609cc2a5858f0ae5153e2cc856e84c3098428b4537805614dc2a7464184b6145a31fc36b080518f625f85128c770b641d04639881a10b231bc40d086118d613a82048c6704ac21c463185b210da0a6c14d053918be0de80328c5b100c315c3470a2518a60f681fc8aab16642aa4627896a144a312c1e50545188e20a842e8c43090c288461f899a147a30ec12b040d158e2ca85628c2b1034210435d86ba185230dc4dd06ba00ca30cc1770915185e262848a8c2b0704019461386760f3208ec2b9056d046e08d811d0c031804002461180ae07fa307c11903f91836145823e8c171214245819f067600a22a3c5470a7b0084299c5330a791826257842e8a5b14b4002460788a61082302c193046d180e1348514873f0d6c1cf83f88c0300ac29885990a8d178e2a3802a8bc3178c2f583af0bc1178e1d383ab0bc508462d682110b6117de22184530bed) (ReplayFast.packedGroup 6 0x149427e475d88d61d7205cc0b90155112e2dc85b50b76112c2d945a78ece169a3e6c6bb0b75079e0f3852909f91f2e2de86510b75033e014831b0d8d01c6067803f00e11f26012802704ad14e629285388f8f09f415147c583ca11a40ae40f1853a0a8410f80f08de31bc433683cc8f4f00cc09987a68f87049c10542918522018c10447c184ea08e23dfc12b043a11a410384e48e3f133c26880328abf157c29f4647887204cc32344bd897a1c7a31ac21f0c691ef627a84ed03410f861f086a082e705cc019425189ba147a127c251049e00a23ddc27504051ee628f81bb06be00ca264c4c9099600ca2d4c44308b616a20c5c18b0e311ede11b823902de1ed605080288f67119c26782d708751ec62068443083d1976110865c8f5f0f741ed80288107080c041820a8e9f103c3a746dd84421b723d6c31f0a0a08023b3c5c7023217c2103c207087a1d9c21c47ab81ae1a8a3d4c3df07c200a21d2c3a50b2111461ed83cc82f3122424181bb02f10c7e08c8451086105ee005831f02f51e9e035820a8eef033c3bb47a5890616ea3d1c16d00191e8612285ae8f3f028411e4285850a1e7632085be8f37110c2dc4799897216ea366c46d0d99147610a85ac850b0fd428e80d7050a00cc2d881b9051616bc3cc85bb090a12343a9479981ae00cc14585af050a16c412186528f2f012c020450188da1402142c285050600ca3cac6b70b751e4e2d787918ae616b23c7c7530b610d3e1a784048f1b00742d7478b8ade16f23c4c5730b5d1e1e2d882610b59101e20380ed0d4213f23c2c3e30b691e0e06b8439086e0d6c317471781fa1c5c0884781825e040a35cc5130b7d18e620786b8888b0b3422286388eff14bc2dd477d8b5e07b42d6477b8a1a1de624b85bc8eef00fc05540c78b6216b42cd85af041e097406344af8b7a12bc2dc4775869e0cdc1bf477381e603d405e801501191dc60ba84a68edf05bc3b6c0bf04b11dae147876989b6147a3b3c0d306b91d9600a815e8d9b00540ae41bf837e00ca35dc4770d75139e05c802888cb11943664447888e139a3a1c4d10e8515a626a843e85530aa42b44101836e0402323c64700651c8601f87208cc70124020462984d218a2225c44b0cc50ea60bb848485331a3c15241cf8a8a0b441d441a5852a0a640d281ce8ec7152c08440f7882603da140c28108b9123e229848e8c8b133432241a9898214540d4875e8ec306140e7475f881a10ba3aec1310222040a3adc15f02ba03f408740f781ee10823acc0b305291d5e28b80c907311d5613285168ea7090c2874751887e10dc0a784748e9f1244210474d81520f320c1c26f03051d2e048808f007601c23a4c36f080518b6184862d06151d1e17182b509051d160f284f88dbf06940c1439d8d3e0e5c1ce84bf0a060e0c1c286de81830d0406080288e8711a432ac12908710d8e24e865481630d9c1fe83ff06c602c42a3474189ba1cfe141851e8e130dec292840a8d0b02fc02744af895e16ea2f6c5ed0d0a173a188c2a70e1102261e08088817702ec05542af86220aba39ec05507311cee10e82750d0d1ce610e820880f3015c03c470789b21c1a39bc4d50a3d1cd624f82490a1d1cce26284828e43033c036463388d218ca09ac72102691cc60bc84848e4306fc390472f86421324241472d86be120a395c0c50a2d07ae0d981ea8e53087c03386348e4f087c077829a8e4b044c10547238a460a0428f4721836e1212306c1750c191c7e25d85448e3b0ccc286434b86961c6e154830e8e3314d42b8824c84db09b428b471783b2070a38ac48104751c3e13781ab0a291c1e0ba84848dfb13143744663859a198a36fc43100aa1b7a378c35707991b5e06680f2800b046420b820100b2001232fc025004612a2167c2cf05a21802318c0a1079918b615882e287530ea43404583847e064412c41a78472064411f40fb834e03ec0b1436d86da1c3c2c14609865e162a2b4c329057d15960ff81a90401158e00a8306882b10543044557898a10e229cc379081512c6077821f012112560f184fc88570bc415882c687730fb41f5803284d709ac0c1434581de0ee432f41d189621452009c539002501761d5805c830712dc28a4143812a050429d83d1093214320a0c3d3048e1442090c67f06ce14ea04ac2450936143a00ec5bf012a14a4293851704d609b414985b70b4200741d7867f06ce1bc41d7867f06ce144c13685650df900762d087150a2609a42d6826b04da096c14985b7003a083410d859b0aae19fc37f83d10de100762d982690b5a09ac136825b09c20a4c2db862d0b36087c00e84bf0a8a152429c85690aa6004c09081430282060c0e841218b3616b4089842b0412019c2c6805d0b6900762cd85b304d216b4135826d09c20a4c2dc83450a8a152429c85690ac6004c09081d1003a007c24a434588ce12b41a28707087118b61d8867f0dfe0f4431684bf0c421b6a316c3b10cfe1bfc1e884ad04d613842dc8467092a18b41a687170c6210e42da8113073a01d40a081830dad1256135826d0a6e1b6c2c98245098612542874717876212b4316834d0c6210e42da8113073a01d40a1471588b61682389c6d90b61045620c8115085d1c461598339058d1c3e2bc853d020e1a22386c2cd05d10b2e16587088bf310342fc470b834a050a384c383072d)) (q (ReplayFast.packedGroup 6 0x173e1e481a70f5d05ae0b5823e89130fbc1f98032854307741504451804a1afc1e6422b845608121d2c1dd0065053e0ec829b029e070a159c52908e900fe01f82b302220ae422086390b750d5e0b3814903410d4e0b38236858f0d4c1af84fc82231c14228816d006502fe2188503074900fe088803f050a0b1c2448339017d0b1e088803f050a1a44088803f050a0b1c19c87b6817f12241e585a5047e05bc0ba8029017e00342e7835689130f3411a84888b9f035402045c98b7e171e3cc85128223044437545c389a6148c3f442c78e9a0032088c03f050a04443558707058e05dc01980a7047d0b1e088803f0e0e0034054835701aa0e440204111807e170423387110e0a11a43a68285001a0b1c01381110abe170c34a85c58482194c2dd45c386b60d7c21f45c185721f2a2afc55f025e00ca0a4c149038516960bb823e8abf1f4c01940cf898e033a28cc133040500f60c486f10cda00bc01e44df8a22090e12185ae8967018c019446f8cd216c2040c2030102082a0bcc1ed042605e2081c17302051146190872c85ff00cc04f809a83cf170c2e385c506d6079a17ec225010d09762e785c50bb209742d241e78b861c342e44191825a082a080c55f0211020e01986c9001901ae01d800c807f01ac1f48083007e01ac1f3828508820f94080847100660ae417e81b7096611740f3416d890606ec2444101807e01ac1f183e50fbe00cc26c8485017306dc21f409b81a200a2035c03f01060a1415c8441013602e417f806b005e00b406a80cd09be04040b68527090a06440c682a103cd05b6016873082030ae40b684850202082c25941e788a2079c36c85ae80d7020c01f809b01720bfc03586b50d5a0fe217ec5c1090901ae041803f013602e423782f105fa0bfc1d082b90882175c03584b38a3211442e884b30b9a15cc2ea45d18ba215cc2e445d7810600fc04d80b905fe0fbc15c8441001a02942e0c4ad0a33144c228c5f90bfd0bfe041803f013602e423782ff050a0fd41f883f7072200cc06883f709b6029424184850a3e003408783cb020206bc295804102ae1174111806e829b136c24340f3814a0032046c089011a088c07940d189b605a424240b988d61aac38882c70906114426c80d10065026e01f808308ea11c417882850f1a1aac39b83f70a3215a42ce8484807f020c14282b908820e3401f85fd01720fa41f283e30cda0f3404d80c78bae00ca05cc2b90bfa0e3422086f1017211ac2ef40b981a2149c15c85fb08820b1c23786bd004a1f2435f860f0fae0fe405c835b06be097c134843f0ea2031c0a685c08c1f11041f787a70d9d17f615c844107ea0fc43f387df0a52177e33785db8bf6107a2ebc1270406082c11087da8a531374094843e807f020c23a82f108e20a1415c84410a521bc4068865107ca026c01981330ba610fc3bb803f0376008c3ae800c8a530b1437887e709ba10fc36481b703620034086809f00520e260d082f984821f620f3c5db0ade177a063c4e50f1d026e36785fc81070e3404d8083018e079c382831b0e221f8c17e878d03ff03a438441e7818e132404d8083018e120c18d87110fc60e2417c85af003a149438484950fa905e6134860e814b05cc242409b871a031c04d87e3004a009c19c83cd0d7e001c0bc409b8106031c0ff82f90a520e4404d84ad07d2175a04dc705063600b404d80d507d201043d181e68137026c05287a3005114a62648483090a0c8418d81730722094c019800d035e05a427e80290a52027c20480c28baf007428985d68e4700a4025800c831306241e641ff8e221ccc2394083871a031c26382850106148c28f40838106031c3e782fd07e20f9c23682ff098e120c1fb83cb0722094c11281ff0e96030c03780cf00821e8a0ffc22501ea0234028877d0da616bc2d681ff04ba16c2041c285018e0f9c1fa84c70e46147c1fb86b3090a0f2c1c882530106033c0b480328107008c0618101010603d23e7c0c7098e1c44241418981a200f2063c0c7088206243f682fd05f2119c15c83d70d7a0b143e785250e1203b4014864309291f3e15c87cf0d761faa3f6c0c703120f5c14282b9058e00943f784410fd9134626881dd0ecd1b3e36787ce8fdf0f9433683e90fde11cc1e687770f8600ca3f7c3cd0eee00cc2e9c133041506260638285031211b43c641898572110438882c70d7a009419384510eee03443c6846903120fbc01987c30ba51fb635e85d38d9e145a0c4c5e10cde145c211841f03121aec2e985f50be618f433f86da8d9f1adc13486390ba51ade2e586cf0d6d1fae2e9825f0bb91fa60ee84fc8fcf0fd41fb80328fcb134c01940c7850a031c375c44105721f32063c46708d2133438882c70036147c1f88025004e114427a85210a460fdc36b83f50156001c019817d038604cc11283890e96031a33bc5110a5e19da063c0c70b6d06ce0dc81b303410a36145828d0dd5199e331800c8bff199c2ff47e388da0b1a225c44b0b79090e12185b08fc317ec28646eb87ea00ca1abc03306ae1d322f6c6eb0b7d16962e285ed0b491e663cc85b88fbf0bc43eec2b105bd1f6e01f806c8ca3007405cc5d30ca2175201ec03d01711f662fd850e8faf11043e747d581da00a23e9c17102051f46145828d00651f3e28b86bc8bfb17f432885fe838307040dc84848ecf) (q (ReplayFast.packedGroup 6 0xe322ecc35b06be10da0dac1b5036210e20ddc1b7037610e22e8c3cf0fc1172e0b784a3090915be00683230b1110f601286b086bb0b6c15b4359837e18bc1ae8438837f10f40df843686ab0d641aa8436832f17e411b823f032e17fa1a9c353005114d6395829486970d2c2dc452f804a008c255452183b6049c0ae41a5834a08f227ec2870bbd11e6087847889d7067c12c433589560cd430944cb8bea12e601984878516136c3b8447982be056c0d8813688bb13fc33a84f886ff0a0c3b4433d867a0dfa22bc3c306f61aa20fdc44d03f5023600a808c81ff03fc087408d8782023207fc0ff0e2d102608c87ac871f110c0d441218812048201ec38f007903ee01180fa82f700c40bd432986521c6a060c19f0181101e111876487b3027c02043b18b42115c2d8434b8b7a0d062b785be866b0d04255430d8f3216fa17fc3330669034e20685b88197029417f800c80ff032c069808e8033006403f83f507ee00cc00c852309a61cfa03fc01900fe0ec41fb83f5017b19cc01940858a5e1aec32984910e9e0ccc12080b5030e08dc29d816104aa11ec1a5847e80ff006428d83f107ee0fd427684f509d613cc29083b1010a110403f82e50b7614bc3e68653066602d42c686530e9e061c3e6853f0b6a15ec05e407f8cde16ec220803f045a14bc03f83cf061a0d0c1e683d90f690fce08d843087b311cc329824106ae00ca0fcc43103f2142203fc52f0b7216cc2d885b70b6a0d8c329849107a60b34124847f0a7601fc21843b5850a147a1d8c08506d30524168c4910b7506ce1e78676810b0064263808509da06cc00c83f707ea1cfc01941b3803202140d986a1014218343f341b3810a053624681498f1e16ba042c019098e02141fb83f500660446291873e810b0b4400c808502920fdc1f383f506d2131c01f814d08da00cc277810d04a6044400681b3076a033a0d9c253098e06cc28f414d88e60df427e81db006505262638586810b00fc00c84c70a4213cc168825307b211cc1fa83f707e2146c277814d02220dbc019800d029200a404f804b0726030c1e280850081052627a83b102d205220a6c3f707ea1ebc1e3814d00650f6600c82d104a6148401f84c708da0fd41fb84ef021a161c08880330cd200341d88029076b027c025839301860f0407a43b182d21ef21b4c025004e033a088c32302210b4600c83f707ea131c168848480c301840064019803216fa189c5b70762166a00cc5b90ade00620abc19b032e055a00cc0190b790b8e189831705c5006600c85be81af035c37143118f3e02840d2c1b9047104860ee84cb080d03ee35084cb090d01fe2a180fa8033110403f846d0032048433781a50bca17d41b180750a5e14d432941a586220da41d582cd0f321a7a059c0b303490da634985ee86231a4c2f34121803201fc236844107c619bc09085e50bea17c41d7867f06c601d423c8652824311041f1866f0a26145c31e84b90982096c2f385f30ba201d4090854504e209942e585dd08ba049c2444075893e10840c3850e8033006403a85b90c7a145c20085b70baa16ba00cc07500fe145c12d8513095a02c400c879281631c4c2d7407580ea183c03f846d0882144c28b84ad04b60ed43218651062216e428984ad0a2e096c3218369035a103412d80b10b6a02a43a68683034e0c6c028879700510c4628984ad0a2e096c1b48310816316dc00680b1064618c41f943b586d21784188c311001a0c8c24583a382ea122203ac60f00fe11b41eb865107b2144c28b84ad04b617641d183b5077e16e42898517035a0f641fd84e1088218f412d81390b6a166c16686830c6e1a0402880c9022616b401582eb0e7215b403b80750b621edc39a82410349194601f87110c621a82307c07f08da16ca2ecc3930f6e129c127876e803308740f2846d07b21494151829d01da03a407780290bb200640cd837502ae049c01945d58c4219421ecc37907b1171e1e885d489df1cbc01984cb01490fce19182b70cb61b1a188c0a907de08fc1f982d182ea00ca06dc4bf05a210b205ec311057d01fe23985c70cd2138403f84a309da13bc35087af017a16e4239801d0f5e16bc06d80a10c1d02f624683bd081602f41c982b90ccf1ec42dc407f8b7211cc2e3807f0ccd19b639485ae8ccf007427080db0a2e096c2d78669049e1eda06dc5a105ca144c25f84c10b62145c13285e30a8a1604200844701b616da321c3cf0f5e14440b7869680ff00fc239837b077a0f5c1f2839307c60fa43218747014a120c18183230796005c03f86668cd3128418d8377058a0f6c1a1465182821b6a2ecc6a10bb10f66250803f07b1107e1e9824b0a210cd619a841e87b3128418d83d9068515c612587590a21100624e871d0f610dbe18d834281b714f41b783d301b6100229ac0b508f314d42b8853b0a26145c25d84bd0db60994126446f88de16ba20cc4790b750cb602f800c83f70eac16681fb0d150bae29b858505d5001620c80048437086c2cd4117822e1c2a175c2eb05da0cb41b84639849e1f02307c24f079a120411e45ff814209622fec3cb056e00322fcc23f0386029c01945df89961dc2058c3cf0f5e14441ff817f01610a8613b82a08bb3125401445d7833609622eac49d0a190bf600d82fc8ba3179c1d785f2871b093c11d40b1818a02c201fc38d007d) (ReplayFast.packedGroup 6 0x17ec20c4081810a132a013c5d107ee0fd4013803280d70ad436040278b8202040048007004e0fc403882e5027a165c035866f0bee1b0407f877d051e16e428f852b021a044c257842e821b01c410582810e4202e43ba83cc80d70b94086828f0ba604cc381806b08720bd41c9410d821a110421c81130252077a086c77d01fe140c372839705920782040c02707ee01c404082b9058206f400685ab0cde17dc2ed408187e202042f5810d051e082c2e981130bee16f42dc84150b7504361f880810b2e009c03882e50efa04340f3866f0bee03fe3f085b707a203fa0f3c3f707ea0fc403881cf064a0ad40f0c43f0a52044c0efc6d30efa16d42cd864f0b59073e0c4839302fa06c60068083025e068e17a843882fb0b5415b410d8efa0b9401283270d7e0f3418b800d02fa19bc2fb80fe8103009c1fa83f100e20f041c98189009a1dd4086828f010204cc093812d001a11c415a8300821b1dd41e084a503460c94014800b056a0c041818015021a11c421f81b1036e0e220d1c77507820c9c18b800d034216340bec6c9059205f428183970b690686360830106060054238417d8efa0b940978439088203fa0a4c4530b7903fe2ed850905560afc2bd87e10fb216dc1e987a10a7d02e623880170609009e3f380b90516009c12780bd86220d4a013c02707e201c416280bd079a0b8c07f413d80920f041c940bd80e2009c25283cb017903fe17c817c817b0b141a183610bee17ec2de84af09c502e6145852b0a3d009e14583f707ea01c428f852b027a009c192824f0179009e29585fb004e03fc2af800d015202e209ec2c105aa10fc15b81b70bb902f63a681de8177015c10a8565039d01c60a483e700e20fdc1fa80bb0032068205dc28d017a0fdc1fa80330b660fc41f385e102920a340388283027a02ec1e7877a827b0ae42da82cd0d0616440f380510a0608ec0f040bb87e216d405d807107e20fd4170857507ce178414681490be20a4c0d185af09b60e041fb82cd0d0616440288503086204f424680a506de003406880cb0e46010209ec5b70a1e0d9c0a085bd048a0dac32b82ed027a1a62146c0710b7109460d7848484771c94218414981760fd41f3823b098e01c41fb84b900320524246803302da121420281af09f508ee1f380bb07ea0fdc29583b509b600ca0f3c44d059a1a0c165859105d21a7c01c805b0a060d1c1f941e183ce173205ec449089a17a205dc0bb00e200641f383f507ee068405d8071003202f41e787e70cee0f9c1fa84d3051608ea05ec0bb00e200641f383f707ea02f40d0c1a1006502f605e83688343134c29181dd08b902f605d83f707ea068429180bc8343068437086f10e9a028415c80bb00e200641f383f707ea1f940f0837d00521f9c0eb84fb047f123433341e1858610f40efc147001906861f383f1017601c400c83f505c20fdc3f281df06fa078401181a103ae00ca0f0c0290952028427d84f70a3608fc0d787e683bf0fdc1fa843d006605f61fa83f7028e0a2c0d280a902f9068622e84fb0a3613ac302417d8bfa08e20a7c1e102be067427d4147806605c43e88236817701c41f8844a81731a3c0d24087849e08e2038c3f107ce021c26a80b907ea0fdc3f38587017606d43a1807109aa051c19182df0ad218bc0db873709da12120a3c5e70d6606e439b40bb87ea0fdc2f2808709aa161c3f380b901760b7c004832308a215ba05dc2b3037d02ae0ef829b028e0682043c0bb07ee0fd405c8033010e0f3c128408781760fdc1fa84cd02fa00cc0da83e7029e02e4038c5ef003600241aa8437087206241e682b102660e4c0558071044a0f1405b808682fb02ec1fa83f7017205f41e7803304a319dc0dac5230e8105f61fa83f700660fd41fb81b505be02ec05c84cd087e18bc0be851e836b0fdc05c8009036a06f601f86f10cbe02aa0dac3e70176002423484cd07ee02e40be87410be6147c2cf81bd087e0ad40c483cd072602ac1e280b705f905f62918368829f137432a40bb81760f9c2f083f707ea06fc3f382c90c3610e409485bd08aa17ec2db85b30b76168432b836b091e04fc17640bb8ba20fd41fb8033017213741f383f507ee179423a852905be0ad400483cd015602ec01180b702fa0a1428f814f0a5502e62f883f507ee02e401981678516173a05cc3f707ea17940b380b9006619cc006852301521d340d2843d064902e60b381b5099a0a343f3861f09ea13b4279825107960ad405c823e84a300fc15b83cd068610d405086a50051059e1fa81b508ea059c3ef85290fcd059e1fb83f5006606d423a83f509ba04a40b382df087d059e1f3828b04a2059c0da847509ba0e0429482b5079a0284252852b0686093c0ec83570051059e3d783db0792059c1c6852a836b06d41fa83f70fba06fa13dc0e50cd506d61fa83f707ce09ec26685ff0066148c28d81bb036a08fc11b80a109d610f41be84fa8b47116422d85a284771ebc1ed83c902ce075c1be85df047509ee306860f04f60f9c1c083f7094a17bc3f3835503760d0c12782368c1f09ec2e7460d87ea0fdc1f3852b0bfe137401945ef87ea0fdc2f745ff8ce200ca2fcc28f0ba517ce14782508be3121c3f341d582d207540e145ef85be06fa1aac355056a06fa2f3c4d909151796005803305be137436445df818213ea2eec3cb062e)))) (q (q (ReplayFast.packedGroup 6 0x11c006404980920032009c0a900190016109801308120c7c02d85030a0a001437781ab0a910106020800c80d301a4006407d81de1494152404583ba1f1a01ac07b00fa00d402240bd89ae0b7205dc25b0d0d02e60bb823c816f17640df40ab81aa1d2a052c4d709b200ca04fc2790065026e26284a109f60cdc241409389420de427b408b81de0f0c06e4089825611a42ab40858b5a168408c867a8103116c2f185370a7a164c24e84010986143403fc32f039501e60c681e880cf0054033865d019a1dca038c513035a145a02cc2230c49015e00882ea80270464109844f085e141410081fd0192105c219811503f6015c02c82cf0a5a004c08b406f83ca11b4305406d86f60c0a035c63b0dd2019438f405f88b61d3a021c7b3006500fe0d3876d047100f606a803a80470054111802303ca1f14203803301ca00f40ce818f033602ac1e0807e807b00540f282230f8a101c092810e8013088c00a800902b900ee00383f8804f03ac3534023825207640ae400b8946166427c4009880e03f409b400787ce00241fa83f7000e002a00cc1e309f1001e01980070a460dfa005c009000e1f9c00587af078e03ea005c00700e2002c15c80190012131c011851f03821e0c11f4023800e009c129807100160b041fb83f5001219a42638391007a008c07a803f018600341e581730915008e003800900e219a401e8023098e00ec0058391004e094c16083f707ea0fc400c804309de13ec065848500d60034087836105f6030c331859d01b2014402f8159042201bc2d3825d074e100a021c0270299002e1fb83f5000e002400587af078e03ec019400b87ee0fd4019800700e20024334800b007b1a8404d400b87ee002401e80f5004e094c1f8803f00da002c2cb825300f2010c06183cb029a05b201fc09f0e0100f6003807107820e4c02686a101a2033a01dc4f104a1009e1fb83f509720022012c3c10ac5006623380188013001c1fa83f70066134c088800907ea0fdc01981670365002600383f507ee00cc26981110011002e147802480130fd400583f700660da4004800700e202a43a6828b04720c941bb833b0b8610f2005c3f707ea00cc038800b0582001c269800d004e0f3c3d783c903ae00ec33b81b50a46006427c848d0a1900ee145816a804f001c269811100161bc404980710582003400384d305720fdc1f880270bd600ec0de85ab007a0a3c0c8403d8efa16e433b84430f621aec35b850b046100ee378800709a60fdc1fa828b028e02840b885d7032e157c01d402780161bc403882c1001a001c26982b907ee0fc4013803d037a1afc2d580b7007e012c2d487cc807f0f042cf808b01120054112402780e20f0400384d307ee0fd41f8828b028e02840b884eb04b21b5c0cb803f03ae04b409184fb044a0bec3a5400b87ee0fd4019800709a6044400580270365012e11080150a41009e0b3800b800e134c088800b06d10096052822a8017002c2e281a480170fc4038802707260f042f5828b07ee0fd400580c70455002e038800707ea0fdc0138393004a0a2c269800b001a05c40cb803b824600ea005c0710782089c1e5800700320a2c269800b056e0bcc17b803b029e11e2012c4d303621b1415a8024804f009c37d86850349009e145804d004e160c0d2402787160a2c1f8800700e20f2c0128019004e1b0418380150075009e1e582b705920a2c013803b8b5219bc04285ba804f19bc003801907e201341c5828b07ee0fd403881db002a18b41bb80bd0482175c0ac8113004e143c22184910be9009e2188080804b05f4322812f0019001e1f3802500e2001c162802707ea0fdc019848709b60e442c483cb0082014402582b9007616e2041c0150c59012e025806b095606640c981c3022604a409986d300df1df410085ac80d700fc0dd8484809718bc1ac842b087d00ee3bc87b0804b009c00382b900e20b0401283f707ea0034019817309b608fc242402587ee0fd426a80830fce003417885aa800f001c01387e709b6161a003c3f707ea00cc038802707e203fc01d813d07ee0fd426d804b004a001c00486c100d60a3c3b580bb0a5602e4086833d026901ae1f8806f07b201aa05dc1270ed60a04295406b8d96009c26d83f107ee01bc02083cb0ace122c12b81b9035e1ee4295829b041a16e43be85bd0b6e166c2d785b50b5a050c30882670175009601286bf02060f3423880170eea01ac1824025804a008c2c484ab064603ca081c6bf079a0c8c18d800d0052042c09181028097009c26d83f100e203fc01d813d07ee0fd41c5818906460c6c3ba806b06060c0405c815302a2040c006804b00520a140ea413d87820e4c0c483230eea0682052c28f0f85013e28e859a807701c401384d50fce073c07f83f707ea0fc409e81b707960c6c0d183930086013c025803b0d9600a40688169033e06642fc859700f20a0c14d81c3025208a2027c04f001a008c19a80a483470e2c0d8804100de1c0c09981a2836f06242458393036e06ec235858e839f0c8c0be413d878204f41c981cf009a0c8c18d800d005205cc052819d0f0103fe2f8802680f316dc2cd85ad0b6a01e42d8402787ce009a06ec2230d5d01e606e820f00f1009e1fb83f50066009c26e8071095a0b942fb866f0fc2176c19985b9085a0a9c15f857704aa03fc1a4832881ff) (ReplayFast.packedGroup 6 0x2602780730b5a084414980070b7e009c2d980090b6e00c42de86610c7e145c1e9826f04e2189c06f4009805a09043698007009e084410680ef0f3a0a6c0ec8009077216d2004c20d04221b4c027802d048203bc0038009017216bc3ce829b03b21a8c0198395077e00bc1af874b02aa052c1ad843a804f1b4c004804f0422083400a8065004e022c2db402784221b4c02780950012008c2358015017216bc00385bf07f6009c1e0808d0a2500c60048211009e1b4c016824103ca0254234803101aa0a1413d4031899e0d4427d4023804600bc0184009800e0d2c2dc84430b5a001c2df85b9001216ec18680670c45002636985ad000e16fc0168241041a013c10881e500fa16dc04a807305260024200838f0c7a19f42a2806100b212b43af806783ea1452030c50d00ce0f4c0c386f480b3127c29d80ad048e16bc024c4830b960c6c014402d8b5a001c2df813300b216dc01685b9098212fc200850f0a2219f424f812e805b0164035804902661b4c2d680070b7e02540278139042200b42d9809900c216f204cc5ad00b21b4c108804f012a04cc035802d095a031c32987a4805b001c2df8015004e0f042b985af005a023625685ed090a120c0b7877500520ce4185406b826616b436980070b7e01ac23485b9097e023402c85b6811b143c288867d093e0f4c04b405980b201ae34685bc80c30a4c2db84970249012609984ad0882025402786d30422052422c844303ca13ec2d985b906e6008a016c0510045009605384c901310026369821103ca013c2db858d075e16cc236810f004e01ac0128407001203f401680610092023202cc211050a016204ac04f0da60844106848d012a079406185b70d1e01f2061c6d30b5a001c2df8211009e025410681e5015616cc22c848d0526143428785c707a6090406186a10b761d3c0c38136818703ac142811a81570054236875b033a057a04ac073091a16b410882930da608342de80070b7e02541a580650b6a02ac2db858d0cca145c1e983d103ee09bc138814f0732143c0c385030c0d02ae0328015011703bc1e180ab011502e600387910b7d011e05080b90186011c19183cc812b001c2df85130b6616f436980070b7e12dc0a4848d02720844149850d0a1e02d406684e9091a1b4c2d680070b7e16f428782410a1a0f3c2568211052604e40a481250b6e1294297815902fe025401485af06760cfc2458619077e05d41c980490f5604d20acc32f016a16fc14981378ae61c62066c1850d3203341b182bd0ad6104c3b18426824b0dac09284e9096e19941e983d10d3206142874133800e1ae2068c36b08be0fec29384e9038a0a62018c46d03ca00c41b980d10011048e019871f0e050436074871e81ff0f9401940f58976144a078c0cb01e1016602780590da502a60548682819b04340e94005859a001204cc3a9013100161d58004817f171c2ea40bb848a04da051c4670245019e2218614804711ac011405d819603fa013c3c1004d014623380cc808711ac051400d82ee003201ec71f0c6500ee10b8211041a16c410c859b017616d4033805d00a216cc00a80070b7e00f42dc803b0f1500f6235803d0a42010a028c0bb0b6a019c02840bb842e08442d882190b360a1436e40518422083402885b90163085c108820d000e16fc05d851680a31a0c02882850411019e2db82170422044c09585b900ce16cc22682cd017d019e10b8211025616e42d882190b3600ec2de80070681017610882190b36018c10682910412084414480b080971134166869f00ba12fc260813280770f0410b801508da0844106804b00ce00ea025c211042e11b40258015041a023c22b835b006500f609580f5007a07ac343413d8eaa04f2041c46d010502be1d582cd015d026604c848482a7150c12a8163065211f20a2c4610289054612d84e4829f0d9437940bd825602f406584e4829b0b443a940ff843e03fa04cc483001b05d40b7809900660c540bd800c813f09dc04f41478c7a025a07bc0f703de07f2034c0690dce09ca03bc07705d5050e33f83fd0a1a144437f8331031501fe24c807e827b01c42a2411b853613c414f40e7870a046a047c0e700c6023a09bc2470db5016e02d823881c3156c0704027809a009a09ac6c30065009e11180268267154c2a440cd85ae0dcc184403d82b606540ae403b8da200f401d80cd011d04be1e98546825b12d42f140b1816216fa094c187024f02d42c540af83f20e6a03cc1af00f100de1178233015e00da067c0ef019d049622f864c824719e438f864680cb11ac16c83bb00c9045e1b082ec813305dc0b7805b01320c6401441158a1e192c28a411187be14e2087c1e504461b32006c00d0051040e10181030415043636f81cc82170ef4384410384421c8207fc5190966081202ac23705120a1c019405380aa014c30040fb88c6072424d865681eb11ac32440f384ca14d2012c2d305820092072c52503ca0dec28040dd892a1ea205bc1e30f5101961d08065016d03563a1803281a31c7c27d40cf87861c22065c27d04fe00ca064c72b01c1031e23481e50e8a13ec292834e80b303bc29280588153032428b40a38256139410e8206813b03bc10f82a2812f10041c7854680d31cac1ff406784420eec033404180d2025c020400d813a003204bc0970019016e051800c808f)) (q (ReplayFast.packedGroup 6 0x362df80030b7218f41c785a1088e10041a5802708ee08b40bc85ad002e00342d8824308de097c0798571010100361f684c90b420fec00182930a4a008c239801b0b66024c1a2859b001a02b435080190051008e2928022802f08b400185b90b4216a42df84470802034c1a5802708ee0fec2da80170b62137c121825f0eb2162a00bc5a102f216b431e838f09c20fec01686f90572005c00d85b3059a0eac054805701fa166a00bc5a102f216b41de80350b36005c1d6806d05920e72016c1790b5a18f41c7844709c20fec082802d0b660b341d5867b015204ec175402d871e10040188509006a166c1d6873d005a025c20e82470a1d00d6292864100b500c61c183850a62185c28b402d8a0e07c43ab82cf0a6e178c2bf82af0a61009e00185c88047031c1f0837b01ba031a00fc0cf00b61ea406584a303c60b1a005c46706f6014400587a9033e066427f80d70e3d000e00380028023038c25086a1049e0f74075804680171494233805106f61bdc3d44003885216fc00185ad006204e400582610cca125c28780b50306114c00f812507a219f401a8027030e15e4344400b8062000c2df87870b7a11a409c85ad03ca002c22c80110a1a16f42d980230b360a4c21483cf006e16dc18983d107a6143c33e802d08ee1bf42da86810a2601c41a6857c805b16ec376802d097a15dc29d81870302019c212402d8c0611ec0c0871880170a4c2de85ad08520044286850f079e02d400585b707a200d40bf81870c421d3c2d785bb098a026c01680290a2e0284318825b09020e32005c50f048214342de83fb0a4a032437684c50136145c005802904b61a6a01bc10b021a01ba01ac53d0e3215840f682690c521c3c07b811e8063000c2d685bf0062098433285a1092e143c05a85bf0306116c00f83fb07a2189c33e801d0a921c642bd818701f61a2200fc0b5092e0324282840f082619f401385550a9a153c2ae83d5003e05941268269006e0e7a018c0030b5a16fc01882610b6100c62de85a108b6000c2d685bf05260044286850f079e090405a8031003a16dc2d783d10e3202742dd8517098a096c01686a101421c5431840318a1e090422d850d0b7a0fec29280c90dda131428b825b04d216bc01686a30d420f9401980ed054100462de85ad091a0b44262802d0f1100361d980110069000e2df8003092e19942878241001a04ac01882430cb216ec1428239046e0e8c0814031892e143c229873b0b5e00c431380bf0a2d00c639d85af04d609141498139016a125c30484e9008603342d9400d8006199424b850f016a114c2df85a1001a16c41d8873500fe12d409e853a801b16fc0018665092e143c05a824109c20a4c0188527003a16dc3c683d104ea1f0411b87190cb2029c050807902fe16ec052802901e200b4348800d067e013a018c5a108a6125c287866507f6032420884130a0602d41f185b50c4e0a1401f801f006100fe31383fb0526199405a8241092e114c09386090666071c2748427038a04fc393859b075a014c3ab80e100f500c622981870392109c274814505ce0db2001c5bf0b7a022c2d8800308b611642d085b3011204ac3d985bb0dda0b4401885b70e6a05343bf86530b8e16bc05a82410a7600fc0b08054807f11ec3aa84bc8063022416886ed0b7604ac3d985b107f6143c120824904861dfc02a812702c20cac23f4003811616c42de85bf0e6a00c409c80890b761bb4168877f0e9e194c17f80b50a76040412a800301f20162018c08b0b6216f42df80d5003a16dc3c680310a1e090401f828501be08e201fc5a10b7600fc082805e807f1cd42e3850d07a614ec3aa85bb0f2a03d428b84bd04c6054a018c48d05a21c1c3558025098a0a1401985a5007e0124018804081ab022c2de83fb01aa143428782410486032437684c5050a1dc435180fe81ab0fec2df808b0b621cd42de848d05a21274262828501aa162c28884df0482009411c40d5815a15c4024825f0b5d022e2de87bf0b42116c14985bd0b42022c00e85b70f1a171c13a80ab0a1a143c1e982410e3208e404e80a101aa16ea055c48d01c60b42045c5a10b7a0fec055850d0a1e0f3c05a80510b66006c06480fd0b36022c074842708ca0af40c2858a81fb149410f80ef077e01141f2808f006503a605a81870836182417740c9816a108417f81870b15014623383bd019e07fc00b871f00a20e9430540ab8b7a14942d0848d05a21314055801b01920e5401886ab05be0fa409140c98b6616d41f5834507da048c2cd808b00660b24008811709a100d629e853f0ab21544064803481570dec23384f6804f178c013862b0d39008e02180ab0045038e262802c8157079411180aa81bf028406ac6a10049031e1db837b081604841dc40c38a4a03940f2806f091a1a8425684c901c6045201ec52503ca0874061803c813f0fbc04f40c381d209fc15140b982a2145a05bc21b0b4102762078493020e108204cc1a50911018e106806b042e1874031803c812b0a5c3b08294811b0c6c01283cc811716cc1d9859a80d716c410c859a80cf0aa423f406581de0efc088406184ea03bc04e83bf096204440f184e70c71016e06780b70139016623f847b09760c3a027c35d002500c61918482805f0c6c1e6402d8e0e0ea4241832106460c6c04f8033049e016a013c4b70259) (q (ReplayFast.packedGroup 5 0x1e34253800f046a0032005c00b003a0004004866d016d002e00185bf000a0004004873b017a16bc2dd85fb0a1a1f642db85bd07a2189c05d81d0800b001c1a580038002001400480630005001600280030002002401e85a1043600040048003000a00f4292820d01de011400583bf00ca006c048808f009a1c7c019802906ea078c24a840b018201f2002c0010076001c000800300121efc05b820d003a16bc02e87bb0c6a04c419682db0146168c008831d015604743ca4003800e000400b801300d602dc00285b50b3616fc2dc80d30f360e3c06d83ad07f6000427086930b76000c2d982cd015201dc34140138002006410b80730b7e00142da85b9002e00240f98013002a16ca009c3bf002500662dc8001002e01cc2df80050b6a00240f980150b66033c00c83cf0efd00561d580148033149400f4017800a16e427080210b7d0056054804a800b0f8c000803b0b7e034c3cd85b70b7201d400a85af0d2600142dd4015828209b40a3401386f611b400a86d10105003613a87c10d2208dc053801302ea029401985950d85001604f8016800703941f0800c8003001c001834b000616e400080050b7e110c20685b70b6201d43aa841f028d005e06f808707b612840464001802e110c206800500ea000c14984e10b7e16dc200863d071e00640108395004605041e985af0efe144412080df0f8216b433e85e30a8200942a58579000204e4084842305560afc1d78142804b16b428385a1010a046410082ad00720e1a010c443081a18f420085b700ea16342da867f028e008439580a90b0a1d2200cc0050b6e16fc00b80030032008c0a083d30b5e1dfc288824101be0262011c5bf0886103403a814704da144c2d7830d028e19f42d684fd091100662db8443081a01d42c685b50cfe1d5c0a3400f852607cc03483cf005e18e2002c00700060d2c002800f002e16fc27081390b62110c0d48401081a01d400c872b04ca15c429980948033110c31e81a9028e00ac125856d01661442007c5bf002e006400283e30886103403a863d0352100406181e50a4a13841fd85b30b6a0b341d584450cf602a425681130a8a051c1758581015a003c1b886a105d21d9c15d837906ea00a401185ad01ce02ba011c21d0196055c14e401985a2000c33783fb002e110c286861505fe04a42874017800616e2006c3bd00de07fc2644005804e000c2d4834b0b7200343c285af0b7e18f41c785a1088e00142d88755012e02b412585710d42144412d83cf004a02340d38028800b16bc31e84e10b420fec2928017003616cc00282cd075616b4054806100ae166a00bc3d707d2042c1f281210065) (ReplayFast.packedGroup 2 0x2800301620002001c0070b7e0004004800b016e000c00283e500b9000e00385bf0002002400180b7001702e40024003800616f42db8001041a16fc1498073001616cc330863f0a2e0f441e980d9018a1b5424d80d08017002c2db80010012163400185bf000a144c28b8071095a17b412d8043003a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312359 : (runProg 5 (evenMask 217) (s2312359,get4 s2312359 0) p2312359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h45 h58 h59 h61 h64 h106 h111 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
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
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have u109 := (R (R (R Z4054 u26 26) u45 45) u90 90)
  have u50 := (R (R (R Z4056 u26 26) u90 90) u114 114)
  have u60 := (R (R (R Z4060 u26 26) u90 90) u124 124)
  have u62 := (R (R (R Z4061 u26 26) u90 90) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2312359 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1346 u59 59) u155 155),(R (R (R Z2459 u47 47) u64 64) u176 176),(R u1 Z15 1)⟩,⟨Z556,Z1567,Z2736,Z556⟩,⟨(R u65 Z830 65),Z1846,Z2911,(R u65 Z830 65)⟩,⟨(R u6 Z1065 6),(R Z2062 u72 72),Z3689,(R u6 Z1065 6)⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1409,(R (R (R u50 Z2563 50) u58 58) u178 178),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u109 Z616 109),Z1637,Z2782,(R u109 Z616 109)⟩,⟨(R Z924 u3 3),(R u109 Z1892 109),Z3298,(R Z924 u3 3)⟩,⟨Z1105,(R (R Z2220 u105 105) u123 123),(R (R Z4032 u26 26) u90 90),Z1105⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1481,Z2647,(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z679 70),(R u106 Z1721 106),Z2824,(R u70 Z679 70)⟩,⟨(R Z975 u148 148),(R u70 Z1951 70),Z3376,(R Z975 u148 148)⟩,⟨(R u71 Z1156 71),(R u106 Z2264 106),Z4064,(R u71 Z1156 71)⟩⟩,⟨⟨Z504,Z1541,(R u60 Z2665 60),Z504⟩,⟨(R Z763 u8 8),(R Z1797 u67 67),Z2859,(R Z763 u8 8)⟩,⟨Z1004,Z2011,Z3500,Z1004⟩,⟨Z1202,(R u106 Z2368 106),Z4103,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1373 u123 123),(R u111 Z2471 111),(R u65 Z32 65)⟩,⟨Z575,Z1572,(R (R Z2751 u113 113) u125 125),Z575⟩,⟨(R (R Z866 u2 2) u26 26),Z1850,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R (R Z866 u2 2) u26 26)⟩,⟨(R u6 Z1076 6),(R u122 (R u106 Z2157 106) 122),Z3743,(R u6 Z1076 6)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z1425 u90 90) u124 124),Z2594,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u109 Z625 109),(R u1 Z1647 1),(R (R Z2804 u114 114) u126 126),(R u109 Z625 109)⟩,⟨Z931,(R u6 Z1912 6),(R (R Z3313 u124 124) u126 126),Z931⟩,⟨(R u7 Z1127 7),Z2230,Z4042,(R u7 Z1127 7)⟩⟩,⟨⟨(R u106 Z451 106),(R u62 Z1496 62),(R u60 Z2652 60),(R u106 Z451 106)⟩,⟨(R u7 Z703 7),Z1746,Z2835,(R u7 Z703 7)⟩,⟨Z981,(R u7 Z1971 7),Z3385,Z981⟩,⟨Z1176,(R u111 (R u109 Z2306 109) 111),Z4071,Z1176⟩⟩,⟨⟨Z512,Z1547,Z2680,Z512⟩,⟨Z775,(R Z1820 u164 164),(R (R Z2885 u64 64) u184 184),Z775⟩,⟨Z1034,Z2025,Z3545,Z1034⟩,⟨(R Z1212 u72 72),(R u111 (R u109 Z2412 109) 111),Z4109,(R Z1212 u72 72)⟩⟩⟩,⟨⟨⟨Z161,(R u60 Z1382 60),(R u57 (R u50 Z2496 50) 57),Z161⟩,⟨Z579,Z1579,(R u62 (R u50 Z2758 50) 62),Z579⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R (R Z1876 u5 5) u45 45),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190),(R (R (R Z897 u66 66) u90 90) u114 114)⟩,⟨(R u70 Z1091 70),(R u122 (R u106 Z2163 106) 122),Z3824,(R u70 Z1091 70)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1451 u61 61) u157 157),(R (R Z2618 u59 59) u179 179),(R u71 Z313 71)⟩,⟨(R u6 Z647 6),(R u65 Z1670 65),Z2808,(R u6 Z647 6)⟩,⟨Z939,(R u6 Z1921 6),Z3319,Z939⟩,⟨(R u71 Z1142 71),(R u60 Z2242 60),(R (R Z4050 u26 26) u90 90),(R u71 Z1142 71)⟩⟩,⟨⟨Z474,Z1510,Z2657,Z474⟩,⟨(R u111 (R u71 Z727 71) 111),Z1763,Z2839,(R u111 (R u71 Z727 71) 111)⟩,⟨Z987,(R u71 Z1991 71),Z3415,Z987⟩,⟨(R Z1187 u8 8),(R u62 Z2343 62),Z4084,(R Z1187 u8 8)⟩⟩,⟨⟨(R Z526 u67 67),Z1553,(R (R Z2695 u114 114) u124 124),(R Z526 u67 67)⟩,⟨(R Z787 u72 72),Z1828,Z2900,(R Z787 u72 72)⟩,⟨Z1041,(R Z2035 u8 8),Z3602,Z1041⟩,⟨(R u57 Z1235 57),(R u111 (R u109 Z2420 109) 111),Z4141,(R u57 Z1235 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u60 Z1394 60),(R u57 Z2503 57),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z609,(R (R Z1613 u64 64) u160 160),(R u62 Z2767 62),Z609⟩,⟨Z907,Z1884,(R u111 Z3245 111),Z907⟩,⟨(R u70 Z1099 70),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3868,(R u70 Z1099 70)⟩⟩,⟨⟨(R u1 Z383 1),(R (R Z1477 u89 89) u125 125),(R (R Z2642 u113 113) u123 123),(R u1 Z383 1)⟩,⟨(R u70 Z664 70),Z1693,Z2817,(R u70 Z664 70)⟩,⟨Z951,(R u70 Z1938 70),Z3351,Z951⟩,⟨(R u71 Z1150 71),Z2256,(R (R Z4057 u26 26) u90 90),(R u71 Z1150 71)⟩⟩,⟨⟨Z490,(R (R Z1533 u90 90) u126 126),(R u60 (R u50 Z2661 50) 60),Z490⟩,⟨Z739,Z1780,Z2845,Z739⟩,⟨Z1000,(R u71 Z2000 71),Z3470,Z1000⟩,⟨Z1194,(R u109 Z2357 109),Z4092,Z1194⟩⟩,⟨⟨(R Z550 u140 140),Z1563,(R (R Z2721 u61 61) u181 181),(R Z550 u140 140)⟩,⟨(R u1 Z798 1),Z1837,Z2907,(R u1 Z798 1)⟩,⟨(R Z1051 u69 69),Z2051,Z3633,(R Z1051 u69 69)⟩,⟨Z1336,(R u111 Z2433 111),Z4157,Z1336⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z1370 u89 89) u123 123),(R (R (R Z2460 u47 47) u64 64) u176 176),(R u1 Z17 1)⟩,⟨Z559,Z1569,(R (R Z2747 u113 113) u125 125),Z559⟩,⟨(R (R Z840 u89 89) u113 113),Z1847,(R u57 Z2926 57),(R (R Z840 u89 89) u113 113)⟩,⟨(R u6 Z1069 6),(R u57 Z2078 57),Z3690,(R u6 Z1069 6)⟩⟩,⟨⟨(R u70 Z277 70),Z1418,(R (R (R u50 Z2565 50) u58 58) u178 178),(R u70 Z277 70)⟩,⟨Z618,Z1638,Z2783,Z618⟩,⟨Z925,(R u109 Z1895 109),Z3299,Z925⟩,⟨Z1110,Z2223,Z4036,Z1110⟩⟩,⟨⟨Z421,(R u62 Z1485 62),(R u60 (R u50 Z2649 50) 60),Z421⟩,⟨Z682,(R u106 Z1724 106),Z2829,Z682⟩,⟨(R Z976 u148 148),Z1952,Z3380,(R Z976 u148 148)⟩,⟨Z1158,Z2267,Z4065,Z1158⟩⟩,⟨⟨Z506,Z1543,Z2666,Z506⟩,⟨Z768,(R Z1798 u67 67),(R (R Z2880 u64 64) u184 184),Z768⟩,⟨(R Z1025 u5 5),Z2016,Z3501,(R Z1025 u5 5)⟩,⟨Z1204,(R u111 (R u109 Z2409 109) 111),Z4105,Z1204⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1374 u89 89) u123 123),Z2487,(R u65 Z33 65)⟩,⟨Z576,Z1575,(R (R Z2752 u113 113) u125 125),Z576⟩,⟨Z872,Z1851,(R u62 Z3178 62),Z872⟩,⟨(R u6 Z1077 6),(R u122 (R u106 Z2159 106) 122),Z3746,(R u6 Z1077 6)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z1427 u90 90) u124 124),Z2613,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z627 u69 69),(R u1 Z1649 1),(R (R Z2805 u114 114) u126 126),(R Z627 u69 69)⟩,⟨Z933,(R u6 Z1914 6),(R (R Z3316 u124 124) u126 126),Z933⟩,⟨(R u7 Z1129 7),(R u60 Z2231 60),Z4044,(R u7 Z1129 7)⟩⟩,⟨⟨(R u106 Z454 106),(R u62 Z1497 62),Z2653,(R u106 Z454 106)⟩,⟨(R u71 Z720 71),Z1748,Z2836,(R u71 Z720 71)⟩,⟨Z983,(R u7 Z1974 7),Z3386,Z983⟩,⟨Z1181,(R u111 (R u109 Z2317 109) 111),Z4072,Z1181⟩⟩,⟨⟨Z516,Z1549,Z2683,Z516⟩,⟨Z777,(R Z1823 u164 164),Z2890,Z777⟩,⟨Z1035,Z2028,Z3546,Z1035⟩,⟨(R Z1213 u72 72),(R u111 Z2413 111),Z4124,(R Z1213 u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u60 Z1384 60),(R u57 (R u50 Z2497 50) 57),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z580,Z1587,(R u50 Z2760 50),Z580⟩,⟨Z898,(R u109 Z1880 109),(R (R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64) u191 191),Z898⟩,⟨(R u70 Z1093 70),(R u106 (R Z2165 u105 105) 106),Z3825,(R u70 Z1093 70)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1454 u61 61) u157 157),(R (R Z2619 u59 59) u179 179),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z648 6),(R u65 Z1673 65),Z2811,(R u6 Z648 6)⟩,⟨Z942,(R u6 Z1923 6),Z3320,Z942⟩,⟨(R u71 Z1144 71),(R u60 Z2243 60),(R (R Z4051 u26 26) u90 90),(R u71 Z1144 71)⟩⟩,⟨⟨Z478,(R (R Z1529 u90 90) u126 126),(R u60 (R u50 Z2658 50) 60),Z478⟩,⟨(R u71 Z729 71),Z1774,Z2841,(R u71 Z729 71)⟩,⟨Z993,(R u111 (R u71 Z1993 71) 111),Z3425,Z993⟩,⟨(R Z1189 u8 8),(R u62 Z2345 62),Z4085,(R Z1189 u8 8)⟩⟩,⟨⟨Z527,Z1555,(R (R Z2697 u114 114) u124 124),Z527⟩,⟨(R Z789 u72 72),Z1830,Z2902,(R Z789 u72 72)⟩,⟨Z1043,Z2043,Z3610,Z1043⟩,⟨Z1322,(R u111 (R u109 Z2421 109) 111),Z4142,Z1322⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u60 Z1395 60),(R u50 Z2551 50),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u109 Z610 109),Z1634,(R u62 Z2768 62),(R u109 Z610 109)⟩,⟨Z913,(R u109 Z1886 109),(R u111 Z3247 111),Z913⟩,⟨(R u70 Z1100 70),(R (R Z2194 u59 59) u171 171),(R (R Z4016 u26 26) u90 90),(R u70 Z1100 70)⟩⟩,⟨⟨(R u65 Z396 65),(R Z1478 u125 125),(R Z2643 u113 113),(R u65 Z396 65)⟩,⟨(R u70 Z667 70),(R u50 Z1696 50),Z2820,(R u70 Z667 70)⟩,⟨Z954,(R u70 Z1941 70),Z3372,Z954⟩,⟨(R u71 Z1152 71),Z2258,(R (R Z4058 u26 26) u90 90),(R u71 Z1152 71)⟩⟩,⟨⟨Z493,Z1534,(R u60 (R u50 Z2662 50) 60),Z493⟩,⟨Z755,Z1784,Z2847,Z755⟩,⟨Z1001,(R u111 (R u71 Z2002 71) 111),Z3472,Z1001⟩,⟨Z1196,(R u109 (R u106 Z2360 106) 109),Z4096,Z1196⟩⟩,⟨⟨(R Z552 u140 140),Z1564,(R (R Z2722 u61 61) u181 181),(R Z552 u140 140)⟩,⟨(R u1 Z804 1),Z1838,Z2908,(R u1 Z804 1)⟩,⟨(R Z1053 u69 69),Z2054,Z3635,(R Z1053 u69 69)⟩,⟨Z1339,Z2435,Z4158,Z1339⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z1371 u89 89) u123 123),(R (R Z2461 u64 64) u176 176),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z560,Z1570,(R (R Z2748 u113 113) u125 125),Z560⟩,⟨(R u50 Z849 50),Z1848,(R u57 Z2927 57),(R u50 Z849 50)⟩,⟨(R u6 Z1071 6),(R u57 Z2080 57),Z3696,(R u6 Z1071 6)⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1423 u90 90) u124 124),(R (R (R u50 Z2566 50) u58 58) u178 178),(R u70 Z278 70)⟩,⟨(R u109 Z619 109),Z1639,(R (R Z2800 u114 114) u126 126),(R u109 Z619 109)⟩,⟨Z928,(R Z1901 u69 69),Z3310,Z928⟩,⟨(R u7 Z1118 7),Z2228,Z4038,(R u7 Z1118 7)⟩⟩,⟨⟨(R (R (R Z446 u2 2) u26 26) u42 42),(R u62 Z1490 62),(R u50 Z2650 50),(R (R (R Z446 u2 2) u26 26) u42 42)⟩,⟨(R u7 Z694 7),(R u106 Z1730 106),Z2833,(R u7 Z694 7)⟩,⟨(R Z977 u148 148),Z1958,Z3382,(R Z977 u148 148)⟩,⟨Z1163,(R Z2274 u124 124),Z4067,Z1163⟩⟩,⟨⟨Z507,Z1544,(R u60 Z2667 60),Z507⟩,⟨Z771,Z1799,(R (R Z2881 u64 64) u184 184),Z771⟩,⟨(R Z1027 u5 5),Z2019,Z3517,(R Z1027 u5 5)⟩,⟨Z1207,(R u111 (R u109 Z2410 109) 111),Z4107,Z1207⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1375,(R u57 (R u50 Z2490 50) 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z577,Z1576,Z2753,Z577⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),Z1852,(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190),(R (R (R Z895 u66 66) u90 90) u114 114)⟩,⟨(R u70 Z1086 70),(R u122 (R u106 Z2160 106) 122),Z3756,(R u70 Z1086 70)⟩⟩,⟨⟨(R u71 Z311 71),Z1428,(R (R Z2615 u59 59) u179 179),(R u71 Z311 71)⟩,⟨Z633,(R u1 Z1655 1),Z2806,Z633⟩,⟨Z935,(R u6 Z1918 6),Z3317,Z935⟩,⟨(R u7 Z1130 7),(R u60 Z2233 60),(R (R Z4048 u26 26) u90 90),(R u7 Z1130 7)⟩⟩,⟨⟨(R u106 Z460 106),(R Z1502 u26 26),(R u60 Z2655 60),(R u106 Z460 106)⟩,⟨(R u111 (R u71 Z721 71) 111),Z1754,Z2837,(R u111 (R u71 Z721 71) 111)⟩,⟨Z984,(R u7 Z1977 7),Z3388,Z984⟩,⟨(R Z1184 u8 8),(R (R u109 (R Z2327 u105 105) 109) u125 125),Z4073,(R Z1184 u8 8)⟩⟩,⟨⟨(R Z522 u67 67),Z1550,Z2692,(R Z522 u67 67)⟩,⟨Z781,(R Z1824 u164 164),Z2896,Z781⟩,⟨Z1037,(R Z2033 u8 8),Z3550,Z1037⟩,⟨(R u57 Z1229 57),(R u111 Z2415 111),Z4126,(R u57 Z1229 57)⟩⟩⟩,⟨⟨⟨Z187,(R u60 Z1385 60),(R u57 Z2499 57),Z187⟩,⟨(R (R Z602 u5 5) u45 45),(R (R Z1610 u64 64) u160 160),(R u62 Z2762 62),(R (R Z602 u5 5) u45 45)⟩,⟨Z902,Z1881,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z902⟩,⟨(R u70 Z1095 70),Z2170,Z3854,(R u70 Z1095 70)⟩⟩,⟨⟨(R u1 Z370 1),Z1462,Z2630,(R u1 Z370 1)⟩,⟨(R u6 Z653 6),(R u65 Z1679 65),Z2814,(R u6 Z653 6)⟩,⟨(R Z947 u67 67),(R u6 Z1925 6),Z3321,(R Z947 u67 67)⟩,⟨(R u71 Z1146 71),(R u106 Z2250 106),(R (R Z4053 u26 26) u90 90),(R u71 Z1146 71)⟩⟩,⟨⟨Z481,(R (R Z1530 u90 90) u126 126),(R u50 Z2659 50),Z481⟩,⟨(R u111 (R u71 Z730 71) 111),Z1775,Z2843,(R u111 (R u71 Z730 71) 111)⟩,⟨Z996,(R u71 Z1997 71),Z3443,Z996⟩,⟨Z1190,(R (R Z2351 u42 42) u45 45),Z4086,Z1190⟩⟩,⟨⟨Z532,Z1561,(R (R Z2699 u114 114) u124 124),Z532⟩,⟨(R Z790 u72 72),Z1833,Z2903,(R Z790 u72 72)⟩,⟨Z1045,Z2045,Z3613,Z1045⟩,⟨Z1327,(R u111 (R u109 Z2422 109) 111),Z4153,Z1327⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z1406,(R u50 Z2560 50),(R u6 Z261 6)⟩,⟨Z612,Z1635,(R u62 (R u50 Z2770 50) 62),Z612⟩,⟨Z916,(R u109 Z1889 109),(R u111 Z3257 111),Z916⟩,⟨(R u70 Z1102 70),(R (R (R Z2195 u47 47) u59 59) u171 171),Z4022,(R u70 Z1102 70)⟩⟩,⟨⟨(R u65 Z399 65),(R (R Z1479 u89 89) u125 125),(R (R Z2644 u113 113) u123 123),(R u65 Z399 65)⟩,⟨(R u70 Z670 70),(R u50 Z1705 50),Z2821,(R u70 Z670 70)⟩,⟨Z957,(R u70 Z1947 70),Z3373,Z957⟩,⟨(R u71 Z1153 71),(R u106 Z2260 106),(R (R Z4059 u26 26) u90 90),(R u71 Z1153 71)⟩⟩,⟨⟨(R Z495 u3 3),Z1535,(R u50 Z2663 50),(R Z495 u3 3)⟩,⟨Z758,Z1789,Z2850,Z758⟩,⟨Z1002,(R u71 Z2003 71),Z3489,Z1002⟩,⟨Z1198,(R u109 (R u106 Z2362 106) 109),Z4097,Z1198⟩⟩,⟨⟨(R Z553 u140 140),Z1565,(R (R Z2724 u61 61) u181 181),(R Z553 u140 140)⟩,⟨(R u65 Z821 65),Z1839,Z2909,(R u65 Z821 65)⟩,⟨(R Z1055 u69 69),(R Z2059 u72 72),Z3661,(R Z1055 u69 69)⟩,⟨(R (R Z1344 u59 59) u155 155),(R (R (R Z2456 u47 47) u64 64) u176 176),Z4161,(R (R Z1344 u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1372 u89 89) u123 123),(R u111 Z2470 111),(R u65 Z31 65)⟩,⟨Z574,Z1571,(R Z2750 u125 125),Z574⟩,⟨(R u50 Z858 50),Z1849,(R u57 Z2928 57),(R u50 Z858 50)⟩,⟨(R u6 Z1074 6),(R (R Z2086 u42 42) u45 45),Z3703,(R u6 Z1074 6)⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1424 u90 90) u124 124),(R (R (R u50 Z2567 50) u58 58) u178 178),(R u70 Z279 70)⟩,⟨(R u109 Z622 109),(R u1 Z1644 1),(R (R Z2801 u114 114) u126 126),(R u109 Z622 109)⟩,⟨Z929,Z1905,(R (R Z3311 u124 124) u126 126),Z929⟩,⟨(R u7 Z1122 7),(R u60 Z2229 60),Z4040,(R u7 Z1122 7)⟩⟩,⟨⟨Z448,(R u62 Z1491 62),(R u50 Z2651 50),Z448⟩,⟨(R u7 Z697 7),(R (R Z1742 u66 66) u114 114),Z2834,(R u7 Z697 7)⟩,⟨Z979,(R u7 Z1968 7),Z3384,Z979⟩,⟨Z1170,(R u111 (R u109 Z2304 109) 111),Z4069,Z1170⟩⟩,⟨⟨Z510,Z1546,Z2679,Z510⟩,⟨Z772,Z1812,(R (R Z2884 u64 64) u184 184),Z772⟩,⟨Z1032,Z2022,Z3519,Z1032⟩,⟨(R Z1210 u72 72),(R u111 (R u109 Z2411 109) 111),Z4108,(R Z1210 u72 72)⟩⟩⟩,⟨⟨⟨Z141,Z1381,(R u57 (R u50 Z2493 50) 57),Z141⟩,⟨Z578,Z1578,(R u50 Z2754 50),Z578⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R (R Z1874 u5 5) u45 45),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190),(R (R (R Z896 u66 66) u90 90) u114 114)⟩,⟨(R u70 Z1089 70),(R u106 Z2161 106),Z3823,(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1450 u61 61) u157 157),(R (R Z2616 u59 59) u179 179),(R u71 Z312 71)⟩,⟨(R u6 Z641 6),(R Z1661 u161 161),Z2807,(R u6 Z641 6)⟩,⟨Z937,(R u6 Z1920 6),Z3318,Z937⟩,⟨(R u71 Z1139 71),(R u60 Z2240 60),(R (R Z4049 u26 26) u90 90),(R u71 Z1139 71)⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),Z1509,(R u60 Z2656 60),(R (R Z468 u66 66) u90 90)⟩,⟨(R u71 Z723 71),Z1760,Z2838,(R u71 Z723 71)⟩,⟨Z986,(R u71 Z1988 71),Z3390,Z986⟩,⟨(R Z1186 u8 8),Z2329,Z4080,(R Z1186 u8 8)⟩⟩,⟨⟨(R Z525 u67 67),Z1552,(R (R Z2694 u114 114) u124 124),(R Z525 u67 67)⟩,⟨Z784,(R Z1825 u164 164),Z2897,Z784⟩,⟨Z1039,(R Z2034 u8 8),Z3599,Z1039⟩,⟨(R u57 Z1231 57),(R u111 (R u109 Z2419 109) 111),Z4127,(R u57 Z1231 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u60 Z1393 60),(R u57 Z2502 57),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z607,(R (R Z1612 u64 64) u160 160),(R u62 (R u50 Z2764 50) 62),Z607⟩,⟨Z905,(R u109 Z1883 109),(R (R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64) u191 191),Z905⟩,⟨(R u70 Z1097 70),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3866,(R u70 Z1097 70)⟩⟩,⟨⟨(R u1 Z379 1),(R (R Z1476 u89 89) u125 125),(R (R Z2641 u113 113) u123 123),(R u1 Z379 1)⟩,⟨(R u70 Z661 70),(R (R Z1687 u105 105) u113 113),Z2815,(R u70 Z661 70)⟩,⟨(R Z950 u67 67),(R u70 Z1935 70),Z3328,(R Z950 u67 67)⟩,⟨(R u71 Z1148 71),Z2254,(R (R Z4055 u26 26) u90 90),(R u71 Z1148 71)⟩⟩,⟨⟨Z484,(R (R Z1532 u90 90) u126 126),(R u50 Z2660 50),Z484⟩,⟨(R u111 (R u71 Z732 71) 111),Z1778,Z2844,(R u111 (R u71 Z732 71) 111)⟩,⟨Z998,(R u111 (R u71 Z1999 71) 111),Z3469,Z998⟩,⟨Z1193,(R u109 (R u106 Z2356 106) 109),Z4089,Z1193⟩⟩,⟨⟨Z535,Z1562,Z2700,Z535⟩,⟨(R u1 Z795 1),Z1834,Z2906,(R u1 Z795 1)⟩,⟨Z1048,Z2049,Z3632,Z1048⟩,⟨Z1328,(R u111 (R u109 Z2424 109) 111),Z4154,Z1328⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z1407,(R (R (R u50 Z2562 50) u58 58) u178 178),(R u6 Z263 6)⟩,⟨(R u109 Z613 109),Z1636,(R u62 (R u50 Z2771 50) 62),(R u109 Z613 109)⟩,⟨(R Z921 u3 3),Z1890,(R (R Z3259 u123 123) u125 125),(R Z921 u3 3)⟩,⟨(R u70 Z1103 70),(R u111 Z2214 111),Z4024,(R u70 Z1103 70)⟩⟩,⟨⟨(R u65 Z405 65),(R (R Z1480 u89 89) u125 125),(R (R Z2646 u113 113) u123 123),(R u65 Z405 65)⟩,⟨(R u70 Z676 70),(R (R Z1715 u2 2) u42 42),Z2823,(R u70 Z676 70)⟩,⟨Z963,(R u70 Z1950 70),Z3375,Z963⟩,⟨(R u71 Z1155 71),(R u106 Z2262 106),(R (R Z4062 u26 26) u90 90),(R u71 Z1155 71)⟩⟩,⟨⟨Z503,Z1538,(R u60 Z2664 60),Z503⟩,⟨(R Z760 u8 8),(R Z1794 u67 67),Z2857,(R Z760 u8 8)⟩,⟨Z1003,(R u111 (R u71 Z2004 71) 111),Z3491,Z1003⟩,⟨Z1200,(R u106 Z2366 106),Z4098,Z1200⟩⟩,⟨⟨Z555,Z1566,(R (R Z2725 u61 61) u181 181),Z555⟩,⟨(R u65 Z824 65),Z1841,Z2910,(R u65 Z824 65)⟩,⟨Z1057,(R Z2061 u72 72),Z3670,Z1057⟩,⟨(R (R Z1345 u59 59) u155 155),(R (R (R Z2458 u47 47) u64 64) u176 176),Z4164,(R (R Z1345 u59 59) u155 155)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2312359 ok2312359)
