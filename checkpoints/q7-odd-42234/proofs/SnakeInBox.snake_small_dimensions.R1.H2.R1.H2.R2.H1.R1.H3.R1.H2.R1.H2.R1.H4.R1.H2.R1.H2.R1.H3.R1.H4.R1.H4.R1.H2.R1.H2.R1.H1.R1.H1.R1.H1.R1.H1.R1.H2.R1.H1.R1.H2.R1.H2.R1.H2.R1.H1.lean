import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3211591) (lf 155655) (lf 155655)) (node (lf 1035923583082487942) (lf 15705260122) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 15235326147) (lf 136905372803303)) (node (node (lf 1695919) (lf 3375485) (lf 1695919) (lf 1695919)) (lf 15906349229) (lf 15906480331) (lf 69826438291535)) (node (node (lf 31338296188951) (lf 14228185172) (lf 31338296188951) (lf 31338296188951)) (lf 11363464594523139899412) (lf 12617996332616565440534) (lf 17181941996)) (node (node (lf 14966841503) (lf 102265856147496) (lf 14966841503) (lf 14966841503)) (lf 12685107381) (lf 778321) (lf 3277077))) (node (node (node (lf 172037) (lf 3408215) (lf 172037) (lf 172037)) (node (lf 97318121824421) (lf 16108044400) (lf 97318121824421) (lf 97318121824421)) (lf 954875284410613892) (lf 130307900137643)) (node (node (lf 5570256915) (lf 1106053) (lf 5570256915) (lf 5570256915)) (lf 12819243183) (lf 13893198023) (lf 140203773485231)) (node (node (lf 1269787) (lf 16912539772) (lf 1269787) (lf 1269787)) (lf 1396146674166186006) (lf 1794139) (lf 140754603065534)) (node (node (lf 11208532131) (lf 119858847760436) (lf 11208532131) (lf 11208532131)) (lf 9298010295745849426076) (lf 15504007331) (lf 3309861))) (node (node (node (lf 1122313) (lf 3375461) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 127007486173379) (lf 68726792429645)) (node (node (lf 83418980732527781374738436) (lf 14362001413) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 97318524526761) (lf 131955422773392) (lf 1657386792527724592)) (node (node (lf 1946378261) (lf 14362484822) (lf 1946378261) (lf 1946378261)) (lf 16711622825) (lf 696397) (lf 3187075)) (node (node (lf 55528894341157) (lf 16644522042) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866527) (lf 130307766132933) (lf 3211569))) (node (node (node (lf 1679533) (lf 3375473) (lf 1679533) (lf 1679533)) (lf 4094009387) (lf 129206375243971) (lf 139104396091597)) (node (node (lf 1677910035) (lf 17046683653) (lf 1677910035) (lf 1677910035)) (lf 417827) (lf 1531270608053633044) (lf 679987)) (node (node (lf 2214846487) (lf 17046839422) (lf 2214846487) (lf 2214846487)) (lf 102816351084699) (lf 69825364451415) (lf 3211529)) (node (node (lf 8412526040113757855876) (lf 126458065109076) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 17248526497) (lf 13208364209366475784230) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3408201) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 139652607492186) (lf 31338833174565) (lf 31338833174565)) (lf 1613893) (lf 132506789388457)) (node (node (lf 270353) (lf 3473789) (lf 270353) (lf 270353)) (lf 3288719399) (lf 1062963875027697860) (lf 140203907735787)) (node (node (lf 10330428896601853558792) (lf 14630838362) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 99517816152213) (lf 122609976533143) (lf 2089087)) (node (node (lf 2214830105) (lf 119858042454056) (lf 2214830105) (lf 2214830105)) (lf 103916399665325) (lf 1859683) (lf 3408153))) (node (node (node (lf 1220741) (lf 3539287) (lf 1220741) (lf 1220741)) (node (lf 128105521160359) (lf 16644964464) (lf 128105521160359) (lf 128105521160359)) (lf 1026937276964839556) (lf 129207851638955)) (node (node (lf 10403111059) (lf 10200743941) (lf 10403111059) (lf 10403111059)) (lf 16040452267) (lf 16040714439) (lf 9372026984762366017710)) (node (node (lf 102815008792731) (lf 10201735192) (lf 102815008792731) (lf 102815008792731)) (lf 3825639465) (lf 122610245001371) (lf 141304359002361)) (node (node (lf 11476983971) (lf 131953475846196) (lf 11476983971) (lf 11476983971)) (lf 8523341883) (lf 1876069) (lf 3375401))) (node (node (node (lf 756683911430455428) (lf 3506533) (lf 756683911430455428) (lf 756683911430455428)) (lf 129204361732267) (lf 1035941177349128326) (lf 132507057873125)) (node (node (lf 99516339626131) (lf 15301640197) (lf 99516339626131) (lf 99516339626131)) (lf 16174686383) (lf 5704933395) (lf 141303419363537)) (node (node (lf 4093878293) (lf 15302008932) (lf 4093878293) (lf 4093878293)) (lf 11584834534455804051498) (lf 1024029) (lf 3260675)) (node (node (lf 99517145063587) (lf 14362001480) (lf 99517145063587) (lf 99517145063587)) (lf 12819341473) (lf 1062977070778040516) (lf 3391797))) (node (node (node (lf 647185) (lf 3482023) (lf 647185) (lf 647185)) (lf 7315267629) (lf 129207314800843) (lf 9298240007368016167116)) (node (node (lf 5838675991) (lf 1187975) (lf 5838675991) (lf 5838675991)) (lf 12148170915) (lf 118761551593620) (lf 141303956185305)) (node (node (lf 4228112407) (lf 10201137176) (lf 4228112407) (lf 4228112407)) (lf 846779546229620890) (lf 122610245099727) (lf 3244301)) (node (node (lf 3154452519) (lf 138552693194836) (lf 3154452519) (lf 3154452519)) (lf 1153025970829459632) (lf 131407277777063) (lf 3178813)))) (node (node (node (node (lf 1335431) (lf 3539273) (lf 1335431) (lf 1335431)) (node (lf 31338833174537) (lf 16644866148) (lf 31338833174537) (lf 31338833174537)) (lf 55530505183301) (lf 1080992019110461608)) (node (node (lf 1319057) (lf 3383707) (lf 1319057) (lf 1319057)) (lf 4228243499) (lf 7449747535) (lf 132507192058063)) (node (node (lf 101715094462613) (lf 15436144742) (lf 101715094462613) (lf 101715094462613)) (lf 828761849185206420) (lf 122060220711062) (lf 210015244501054)) (node (node (lf 10805813401) (lf 131952670539816) (lf 10805813401) (lf 10805813401)) (lf 139100906021021) (lf 6913024067) (lf 3522841))) (node (node (node (lf 73735) (lf 3342685) (lf 73735) (lf 73735)) (node (lf 128105521225897) (lf 17047683198) (lf 128105521225897) (lf 128105521225897)) (lf 56630151028807) (lf 1062978719843958954)) (node (node (lf 1220629) (lf 12080021509) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 62127843434569) (lf 9372022478413690945710)) (node (node (lf 120409073885339) (lf 12080783412) (lf 120409073885339) (lf 120409073885339)) (lf 1405154423310975000) (lf 14698496154) (lf 17249067257)) (node (node (lf 15235113123) (lf 12482838586) (lf 15235113123) (lf 15235113123)) (lf 8523341855) (lf 1603340847750594596) (lf 3506473))) (node (node (node (lf 368669) (lf 3424615) (lf 368669) (lf 368669)) (lf 102816082649251) (lf 12101424440460528091144) (lf 139104127639781)) (node (node (lf 117108525703317) (lf 1916933) (lf 117108525703317) (lf 117108525703317)) (lf 16174686377) (lf 6107586627) (lf 9445818464107210014928)) (node (node (lf 10537361557) (lf 1917073) (lf 10537361557) (lf 10537361557)) (lf 11584834533905444192282) (lf 1826911) (lf 3350935)) (node (node (lf 99517413531813) (lf 1917000) (lf 99517413531813) (lf 99517413531813)) (lf 12819243169) (lf 1062977070777794724) (lf 3522869))) (node (node (node (lf 1302673) (lf 3424627) (lf 1302673) (lf 1302673)) (lf 11611234469) (lf 1679437) (lf 9298226494919463764140)) (node (node (lf 118207768879251) (lf 11275395112) (lf 118207768879251) (lf 118207768879251)) (lf 837768498751226002) (lf 52232641470535) (lf 140754200363224)) (node (node (lf 10805829783) (lf 125354526933016) (lf 10805829783) (lf 10805829783)) (lf 33539064504349) (lf 140202699612319) (lf 3162383)) (node (node (lf 6912532515) (lf 126458199326806) (lf 6912532515) (lf 6912532515)) (lf 1153024871049330848) (lf 1071984270166999238) (lf 3350935)))) (node (node (node (node (lf 1597603) (lf 3424597) (lf 1597603) (lf 1597603)) (node (lf 10920688686960707141640) (lf 131956831289446) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 117111747289283) (lf 131407546245347)) (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 14027448523) (lf 140203773485287)) (node (node (lf 7969714099905612644488) (lf 16107233392) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228276263) (lf 136903762026649) (lf 141304358887615)) (node (node (lf 2885984291) (lf 102266661453876) (lf 2885984291) (lf 2885984291)) (lf 16980091053) (lf 15369789635) (lf 3211553))) (node (node (node (lf 1122439) (lf 3440993) (lf 1122439) (lf 1122439)) (lf 8560081976655523119240) (lf 98530627489893313900199942) (lf 62129722662989)) (node (node (lf 29139004497941) (lf 589829) (lf 29139004497941) (lf 29139004497941)) (lf 62125695672361) (lf 7583965261) (lf 1657386792662171696)) (node (node (lf 120409073868947) (lf 1187912) (lf 120409073868947) (lf 120409073868947)) (lf 101716973658265) (lf 1024091) (lf 17249050865)) (node (node (lf 55528894275619) (lf 125356808634426) (lf 55528894275619) (lf 55528894275619)) (lf 17114325179) (lf 130307766132963) (lf 3260715))) (node (node (node (lf 1417361) (lf 3309933) (lf 1417361) (lf 1417361)) (lf 837765199746654370) (lf 1477224663142137864) (lf 139104127639725)) (node (node (lf 7822122132367603810436) (lf 2031621) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959857203) (lf 5704933445) (lf 9445818464106941382832)) (node (node (lf 12684861589) (lf 2031761) (lf 12684861589) (lf 12684861589)) (lf 103916399583387) (lf 8523604055) (lf 3514795)) (node (node (lf 6641602578041397330052) (lf 17046683720) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12685090977) (lf 1612349146651181094) (lf 3473719))) (node (node (node (lf 1433735) (lf 3252619) (lf 1433735) (lf 1433735)) (lf 12685025453) (lf 7315497029) (lf 62129856897103)) (node (node (lf 963857191810515078) (lf 12483354682) (lf 963857191810515078) (lf 963857191810515078)) (lf 33538661720085) (lf 12617996332616565440534) (lf 1153058409375531192)) (node (node (lf 12819095707) (lf 16644243480) (lf 12819095707) (lf 12819095707)) (lf 68723570810925) (lf 1004422578034032798) (lf 3293455)) (node (node (lf 127004935774371) (lf 138552827412566) (lf 127004935774371) (lf 127004935774371)) (lf 5570617411) (lf 1071983720075411622) (lf 3227973))))) (node (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 131956025983066) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 13624729795) (lf 132506789404841)) (node (node (lf 927837191354318982) (lf 3391869) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709976289488486564) (lf 14027432133) (lf 69826438291503)) (node (node (lf 18143619751945) (lf 14362001415) (lf 18143619751945) (lf 18143619751945)) (lf 11363464596172608667668) (lf 122610110881991) (lf 140754468831420)) (node (node (lf 8191210140627843104918) (lf 11274879016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12685107373) (lf 778273) (lf 3211543))) (node (node (node (lf 303109) (lf 3424599) (lf 303109) (lf 303109)) (node (lf 101716168335525) (lf 2031850) (lf 101716168335525) (lf 101716168335525)) (lf 1026932878448541828) (lf 131407411962059)) (node (node (lf 10134659219) (lf 1187845) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 14966972619) (lf 140203773452495)) (node (node (lf 50031738724379) (lf 17046683655) (lf 50031738724379) (lf 50031738724379)) (lf 1396149973103722518) (lf 6107586635) (lf 140754602934462)) (node (node (lf 11476967587) (lf 125356405981236) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 15772442819) (lf 3162407))) (node (node (node (lf 40134926082057) (lf 3391845) (lf 40134926082057) (lf 40134926082057)) (lf 32438747504683) (lf 127008023044291) (lf 68726792429613)) (node (node (lf 86321931657363) (lf 14362386518) (lf 86321931657363) (lf 86321931657363)) (lf 11879702701) (lf 5839167571) (lf 132507192107241)) (node (node (lf 4093878299) (lf 14630469649) (lf 4093878299) (lf 4093878299)) (lf 16711622809) (lf 1024085) (lf 3195139)) (node (node (lf 88253503491431971867082756) (lf 138550948364346) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1144019321196232862) (lf 130307766132901) (lf 3244337))) (node (node (node (lf 918828892453732484) (lf 3408241) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315234859) (lf 129207314784459) (lf 139104396091565)) (node (node (lf 47830433718291) (lf 17046741118) (lf 47830433718291) (lf 47830433718291)) (lf 3959840803) (lf 119311307415701) (lf 203416228479026)) (node (node (lf 4228128799) (lf 92369177608216) (lf 4228128799) (lf 4228128799)) (lf 855787295844221098) (lf 69825364451407) (lf 3227913)) (node (node (lf 1368103) (lf 15705210964) (lf 1368103) (lf 1368103)) (lf 17248493729) (lf 131407277777123) (lf 3391803)))) (node (node (node (node (lf 1335429) (lf 3424585) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 126459138850916) (lf 22542605918217) (lf 22542605918217)) (lf 46734143692867) (lf 136904835899561)) (node (node (lf 401425) (lf 3506557) (lf 401425) (lf 401425)) (lf 4228259887) (lf 1695823) (lf 132507192090831)) (node (node (lf 10330428900450345598984) (lf 15301640199) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103915996881045) (lf 122060287959238) (lf 69826438225983)) (node (node (lf 10625473221738958618640) (lf 125355600674856) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399665309) (lf 6913040483) (lf 3424537))) (node (node (node (lf 1351813) (lf 3391835) (lf 1351813) (lf 1351813)) (node (lf 101716705222821) (lf 138554572243056) (lf 101716705222821) (lf 101716705222821)) (lf 1630279) (lf 1071986469458690250)) (node (node (lf 12013723795) (lf 10201636888) (lf 12013723795) (lf 12013723795)) (lf 12819226791) (lf 16040845519) (lf 8855513644349823500462)) (node (node (lf 120407194837147) (lf 11274616849) (lf 120407194837147) (lf 120407194837147)) (lf 3825639449) (lf 14899962058) (lf 141304359002353)) (node (node (lf 12013854883) (lf 16644472884) (lf 12013854883) (lf 12013854883)) (lf 69823216705583) (lf 59930162520101) (lf 3408169))) (node (node (node (lf 237585) (lf 3539301) (lf 237585) (lf 237585)) (lf 102815948431523) (lf 1035945575865442438) (lf 139104396091627)) (node (node (lf 117108525670547) (lf 15301910628) (lf 117108525670547) (lf 117108525670547)) (lf 11879686313) (lf 6107619411) (lf 141303419363505)) (node (node (lf 237589) (lf 15435874321) (lf 237589) (lf 237589)) (lf 11584834534455804051482) (lf 8389304397) (lf 3285391)) (node (node (lf 125905424130211) (lf 14630469704) (lf 125905424130211) (lf 125905424130211)) (lf 17248542909) (lf 1062977070778040484) (lf 3424565))) (node (node (node (lf 385055) (lf 3506545) (lf 385055) (lf 385055)) (lf 4094009381) (lf 129207314768067) (lf 9298240007368016167084)) (node (node (lf 5838659603) (lf 10200743943) (lf 5838659603) (lf 5838659603)) (lf 12148170899) (lf 14295793812) (lf 141303956185273)) (node (node (lf 6375596055) (lf 116558433779736) (lf 6375596055) (lf 6375596055)) (lf 855786745484361882) (lf 140202699612375) (lf 3260685)) (node (node (lf 56628003282983) (lf 139652204838996) (lf 56628003282983) (lf 56628003282983)) (lf 1153025970829459616) (lf 128108608413863) (lf 3195197)))) (node (node (node (node (lf 1597575) (lf 3277139) (lf 1597575) (lf 1597575)) (node (lf 31339370061861) (lf 138553766936676) (lf 31339370061861) (lf 31339370061861)) (lf 55531042054213) (lf 1117020816129425576)) (node (node (lf 1450129) (lf 3408255) (lf 1450129) (lf 1450129)) (lf 7449468971) (lf 6375989319) (lf 132507192058031)) (node (node (lf 119307817394325) (lf 1916935) (lf 119307817394325) (lf 119307817394325)) (lf 846776247694688404) (lf 136903762043093) (lf 1720444884026638398)) (node (node (lf 725166411895472272) (lf 16644374568) (lf 725166411895472272) (lf 725166411895472272)) (lf 12685058221) (lf 6913024035) (lf 3162395))) (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (node (lf 128104984289417) (lf 139654889193596) (lf 128104984289417) (lf 128104984289417)) (lf 56630687899719) (lf 1071985919098699946)) (node (node (lf 29138736029715) (lf 12080685108) (lf 29138736029715) (lf 29138736029715)) (lf 1450033) (lf 7583965263) (lf 1974385)) (node (node (lf 102815008776339) (lf 12482723857) (lf 102815008776339) (lf 102815008776339)) (lf 12416622761) (lf 122060489179290) (lf 17249067249)) (node (node (lf 8338730055520019054755) (lf 116560715481146) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11732696719070832476190) (lf 1603336999258325028) (lf 3522857))) (node (node (node (lf 630829) (lf 3457383) (lf 630829) (lf 630829)) (lf 129204361715875) (lf 12101424440460528091144) (lf 130307900350669)) (node (node (lf 117110136316053) (lf 1917061) (lf 117110136316053) (lf 117110136316053)) (lf 8855234388183685070992) (lf 6107586579) (lf 9445818464107210014896)) (node (node (lf 12684861595) (lf 16107044881) (lf 12684861595) (lf 12684861595)) (lf 105016045559963) (lf 6376087639) (lf 3416479)) (node (node (lf 125905692598437) (lf 16107044936) (lf 125905692598437) (lf 125905692598437)) (lf 17248542897) (lf 1892455) (lf 3359031))) (node (node (node (lf 1433745) (lf 3473779) (lf 1433745) (lf 1433745)) (lf 12684992683) (lf 5436448837) (lf 9298240007367613317292)) (node (node (lf 118208171548823) (lf 12080021511) (lf 118208171548823) (lf 118208171548823)) (lf 1482805) (lf 47834326425623) (lf 140754200363192)) (node (node (lf 12819112095) (lf 126454038577176) (lf 12819112095) (lf 12819112095)) (lf 68723570860085) (lf 140202699579599) (lf 3211535)) (node (node (lf 6912598055) (lf 15705227350) (lf 6912598055) (lf 6912598055)) (lf 4765294659) (lf 1071984270166999206) (lf 3547567)))) (node (node (node (node (lf 873787397950718084) (lf 3473749) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920724715757726105608) (lf 16644882534) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 125907840311491) (lf 131407546245323)) (node (node (lf 1812111379) (lf 3539327) (lf 1812111379) (lf 1812111379)) (lf 91277957943850287122169894) (lf 14027448519) (lf 131407411994831)) (node (node (lf 7969822186296669536392) (lf 2031623) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228177943) (lf 119311374647448) (lf 141304358756543)) (node (node (lf 6644080675) (lf 12080185396) (lf 6644080675) (lf 6644080675)) (lf 16980091037) (lf 15369789603) (lf 3277089))) (node (node (node (lf 1237127) (lf 3473761) (lf 1237127) (lf 1237127)) (lf 8560118005452542083208) (lf 98531217785703672605851654) (lf 62129722662957)) (node (node (lf 46732801155093) (lf 1089608) (lf 46732801155093) (lf 46732801155093)) (lf 11215841098488869093392) (lf 7583965257) (lf 13577312605488510795824)) (node (node (lf 837756402579759250) (lf 14227767313) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280873) (lf 745501) (lf 17249018097)) (node (node (lf 29140078370853) (lf 126456320278586) (lf 29140078370853) (lf 29140078370853)) (lf 17114325167) (lf 128108474425541) (lf 3309867))) (node (node (node (lf 1679505) (lf 3342701) (lf 1679505) (lf 1679505)) (lf 1053937981860438178) (lf 120410416455883) (lf 139104396091621)) (node (node (lf 7822230220957683957892) (lf 2031749) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187619) (lf 5704933397) (lf 9445818463007429755056)) (node (node (lf 846764701413228692) (lf 16912449553) (lf 846764701413228692) (lf 846764701413228692)) (lf 105015911276715) (lf 6376054815) (lf 3547567)) (node (node (lf 8412490009117514285188) (lf 117661971955796) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 17248526521) (lf 13208364209366475784230) (lf 3506487))) (node (node (node (lf 1695879) (lf 3449251) (lf 1695879) (lf 1695879)) (lf 15906250925) (lf 893005) (lf 62129856897071)) (node (node (lf 1253401) (lf 589831) (lf 1253401) (lf 1253401)) (lf 11363464596172608782372) (lf 1540282755446358038) (lf 2072701)) (node (node (lf 14966579355) (lf 138548666662936) (lf 14966579355) (lf 14966579355)) (lf 68723570810909) (lf 1144036915530088606) (lf 3326223)) (node (node (lf 127005338443943) (lf 139652339056726) (lf 127005338443943) (lf 127005338443943)) (lf 6644359235) (lf 132506789404901) (lf 3293509))))) (node (node (node (node (node (lf 548899) (lf 3342663) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 16644784218) (lf 1384489) (lf 1384489)) (lf 15235342531) (lf 136904835915945)) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 15906513101) (lf 13503521126143398363182)) (node (node (lf 31337759285257) (lf 14362402902) (lf 31337759285257) (lf 31337759285257)) (lf 103915996995749) (lf 122610110881943) (lf 17181941948)) (node (node (lf 1318945) (lf 116559507521576) (lf 1318945) (lf 1318945)) (lf 12685107357) (lf 663585) (lf 3227927))) (node (node (node (lf 565253) (lf 3473751) (lf 565253) (lf 565253)) (node (lf 128104447402149) (lf 16913350780) (lf 128104447402149) (lf 128104447402149)) (lf 1026937276495052932) (lf 131407411962027)) (node (node (lf 10403094675) (lf 1089553) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 16040714443) (lf 140203773452463)) (node (node (lf 50031738707987) (lf 17046757502) (lf 50031738707987) (lf 50031738707987)) (lf 1396149972701069334) (lf 6107586587) (lf 1153061708313116862)) (node (node (lf 12013838499) (lf 126455917625396) (lf 12013838499) (lf 12013838499)) (lf 4228341807) (lf 15772442787) (lf 3211559))) (node (node (node (lf 79790579942186610048679940) (lf 3424613) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1342097980676988962) (lf 127008023109831) (lf 13429734148748914294828)) (node (node (lf 99516071190675) (lf 14630469637) (lf 99516071190675) (lf 99516071190675)) (lf 11879702697) (lf 6107603027) (lf 141303419363561)) (node (node (lf 237595) (lf 14630920282) (lf 237595) (lf 237595)) (lf 136901614182553) (lf 696349) (lf 3219847)) (node (node (lf 88255274378863047984037892) (lf 139650460008506) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819341497) (lf 128108474179749) (lf 3309873))) (node (node (node (lf 253969) (lf 3441009) (lf 253969) (lf 253969)) (lf 3288703013) (lf 120410416439491) (lf 139104127590605)) (node (node (lf 2080579607) (lf 1187847) (lf 2080579607) (lf 2080579607)) (lf 3959840787) (lf 14497259716) (lf 1859763)) (node (node (lf 2080595991) (lf 98966247473176) (lf 2080595991) (lf 2080595991)) (lf 855787295844221082) (lf 69825364418639) (lf 3178765)) (node (node (lf 2751782947) (lf 131955623329876) (lf 2751782947) (lf 2751782947)) (lf 17248428193) (lf 128108608643271) (lf 3440955)))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 1597573) (lf 1597573)) (node (lf 31339370061863) (lf 15705342052) (lf 31339370061863) (lf 31339370061863)) (lf 55530236715075) (lf 136905372803241)) (node (node (lf 663569) (lf 3539325) (lf 663569) (lf 663569)) (lf 7449485359) (lf 5436465223) (lf 132507192090799)) (node (node (lf 10330428900450345582600) (lf 15301927012) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 846777897163571364) (lf 122060287959190) (lf 210015244632158)) (node (node (lf 10805829789) (lf 126455112319016) (lf 10805829789) (lf 10805829789)) (lf 139100906021045) (lf 6778806339) (lf 3473689))) (node (node (node (lf 1613957) (lf 3195229) (lf 1613957) (lf 1613957)) (node (lf 97318121808009) (lf 139654083887216) (lf 97318121808009) (lf 97318121808009)) (lf 47833655337027) (lf 1071986469458690218)) (node (node (lf 12013756563) (lf 11274616837) (lf 12013756563) (lf 12013756563)) (lf 16040452263) (lf 1712209) (lf 9372026984762365821102)) (node (node (lf 102814874558611) (lf 11275477032) (lf 102814874558611) (lf 102814874558611)) (lf 3825541145) (lf 14899962010) (lf 17249067261)) (node (node (lf 15235080355) (lf 138550545711156) (lf 15235080355) (lf 15235080355)) (lf 69823216705567) (lf 59930162274341) (lf 3424553))) (node (node (node (lf 368657) (lf 3359079) (lf 368657) (lf 368657)) (lf 129204227498147) (lf 44535120453701) (lf 132507057873101)) (node (node (lf 117110136283283) (lf 15435874309) (lf 117110136283283) (lf 117110136283283)) (lf 132503030833321) (lf 5839151171) (lf 141303419347177)) (node (node (lf 499741) (lf 15436226662) (lf 499741) (lf 499741)) (lf 11584834534455803985946) (lf 8389304349) (lf 3293443)) (node (node (lf 125905692565667) (lf 15301640264) (lf 125905692565667) (lf 125905692565667)) (lf 12819308721) (lf 1044961022799544484) (lf 3473717))) (node (node (node (lf 647199) (lf 3359091) (lf 647199) (lf 647199)) (lf 7315234853) (lf 981897982156300482) (lf 8855504637150434525356)) (node (node (lf 5838725143) (lf 10201653272) (lf 5838725143) (lf 5838725143)) (lf 12550824099) (lf 118761551593620) (lf 141303956054201)) (node (node (lf 6375858207) (lf 117657945423896) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 122610245099679) (lf 3293453)) (node (node (lf 6912548903) (lf 119861129461846) (lf 6912548903) (lf 6912548903)) (lf 1153025970829394080) (lf 131407143526567) (lf 3309885)))) (node (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 139653278580836) (lf 26940786647049) (lf 26940786647049)) (lf 97926090784102505085681668) (lf 1117024664621465768)) (node (node (lf 1712273) (lf 3441023) (lf 1712273) (lf 1712273)) (lf 4228243495) (lf 7449731143) (lf 140203907735759)) (node (node (lf 119309428007061) (lf 1917063) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163456660) (lf 119311441764505) (lf 1720444884026638398)) (node (node (lf 1335331) (lf 138549740404776) (lf 1335331) (lf 1335331)) (lf 12685058205) (lf 15504023779) (lf 3195163))) (node (node (node (lf 319495) (lf 3375457) (lf 319495) (lf 319495)) (lf 6789194545579406164104) (lf 56630687883331) (lf 1941613)) (node (node (lf 29139004465171) (lf 12482723845) (lf 29139004465171) (lf 29139004465171)) (lf 62125695688749) (lf 5436448841) (lf 62129722499121)) (node (node (lf 120407194820755) (lf 12483436602) (lf 120407194820755) (lf 120407194820755)) (lf 12416622745) (lf 745557) (lf 141304224751857)) (node (node (lf 1351717) (lf 117660227125306) (lf 1351717) (lf 1351717)) (lf 12819325103) (lf 13134568224772871192612) (lf 3162411))) (node (node (node (lf 9887797121271134814212) (lf 3506535) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129205167055019) (lf 1477220814650114056) (lf 130307900350637)) (node (node (lf 117110136348821) (lf 16107044869) (lf 117110136348821) (lf 117110136348821)) (lf 1466419) (lf 102157552558725185994768402) (lf 8892402629997261095088)) (node (node (lf 10805813397) (lf 16107315312) (lf 10805813397) (lf 10805813397)) (lf 103916399648939) (lf 8523604059) (lf 3449251)) (node (node (lf 125906229469349) (lf 2031688) (lf 125906229469349) (lf 125906229469349)) (lf 17248542881) (lf 61029808365607) (lf 3408183))) (node (node (node (lf 1695889) (lf 3506547) (lf 1695889) (lf 1695889)) (lf 15906218155) (lf 663629) (lf 1957999)) (node (node (lf 711652314142883974) (lf 12080701492) (lf 711652314142883974) (lf 711652314142883974)) (lf 33538930286629) (lf 52232641372183) (lf 140754200232120)) (node (node (lf 14966595743) (lf 15704719384) (lf 14966595743) (lf 14966595743)) (lf 68723570860077) (lf 140202699579551) (lf 3244303)) (node (node (lf 88859811084653856798556166) (lf 131955757547606) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5570601027) (lf 1044962122311188646) (lf 3178821)))) (node (node (node (node (lf 1089541) (lf 3490133) (lf 1089541) (lf 1089541)) (node (lf 10920724719606218145800) (lf 138553901154406) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 125908377182403) (lf 131407546245291)) (node (node (lf 5570207763) (lf 1105925) (lf 5570207763) (lf 5570207763)) (lf 11879702699) (lf 14966989007) (lf 131407411994799)) (node (node (lf 7969822190145161576584) (lf 2031751) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1396149973103820838) (lf 136354006220952) (lf 140203773386943)) (node (node (lf 2886000675) (lf 116560312827956) (lf 2886000675) (lf 2886000675)) (lf 139100905971885) (lf 15772475619) (lf 3178789))) (node (node (node (lf 1368199) (lf 3490145) (lf 1368199) (lf 1368199)) (lf 8560118009301034123400) (lf 98531217821735768159698950) (lf 68727060930637)) (node (node (lf 46732801187861) (lf 14227767301) (lf 46732801187861) (lf 46732801187861)) (lf 11216124826914795126800) (lf 132505178595533) (lf 13577312605488510795824)) (node (node (lf 981886983952621714) (lf 14228267092) (lf 981886983952621714) (lf 981886983952621714)) (lf 136901614280857) (lf 8389353557) (lf 1157564759124410608)) (node (node (lf 55528357437477) (lf 15704997946) (lf 55528357437477) (lf 55528357437477)) (lf 17114325151) (lf 128108474425509) (lf 3457327))) (node (node (node (lf 1417373) (lf 3211631) (lf 1417373) (lf 1417373)) (lf 1417261) (lf 129206509478091) (lf 132507057823949)) (node (node (lf 7822230220957885309060) (lf 16912449541) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3557187603) (lf 46734814781461) (lf 811091)) (node (node (lf 1302559) (lf 16912621692) (lf 1302559) (lf 1302559)) (lf 105015911276699) (lf 8523604047) (lf 3383707)) (node (node (lf 8412526037914533249156) (lf 119860995244116) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12685025441) (lf 1612345298024710182) (lf 3522871))) (node (node (node (lf 1433759) (lf 3187075) (lf 1433759) (lf 1433759)) (lf 12684992677) (lf 14027432139) (lf 69826572574799)) (node (node (lf 18143619768341) (lf 1105992) (lf 18143619768341) (lf 18143619768341)) (lf 11363464596172608782356) (lf 1540278906820018198) (lf 8389500989)) (node (node (lf 12819095703) (lf 139648178307096) (lf 12819095703) (lf 12819095703)) (lf 11658617006051033448476) (lf 1144036915530023070) (lf 3178773)) (node (node (lf 127005338427555) (lf 125358956118106) (lf 127005338427555) (lf 127005338427555)) (lf 13356277955) (lf 136904835916005) (lf 3342661))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375433) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26940786663461) (lf 138553095848026) (lf 26940786663461) (lf 26940786663461)) (lf 1017924579749298371) (lf 136905372803301)) (node (node (lf 139273) (lf 3441021) (lf 139273) (lf 139273)) (lf 3288719403) (lf 15906480325) (lf 132507192090855)) (node (node (lf 10330428900450345598996) (lf 14630469639) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103915996995733) (lf 119311441649815) (lf 16980476092)) (node (node (lf 2214846489) (lf 117659019165736) (lf 2214846489) (lf 2214846489)) (lf 16980091067) (lf 193520355377184) (lf 3375385))) (node (node (node (lf 1122437) (lf 3490135) (lf 1122437) (lf 1122437)) (node (lf 128104984289447) (lf 17047568510) (lf 128104984289447) (lf 128104984289447)) (lf 8412670172895966150788) (lf 131407411765419)) (node (node (lf 12013707411) (lf 1187973) (lf 12013707411) (lf 12013707411)) (lf 12819226795) (lf 14966972615) (lf 9372026984762366017742)) (node (node (lf 10404368998033204142098) (lf 10200743953) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1515577) (lf 12765570287405265141786) (lf 140203706269886)) (node (node (lf 15235063971) (lf 15704948788) (lf 15235063971) (lf 15235063971)) (lf 4228341791) (lf 8634112179769926238370) (lf 3227943))) (node (node (node (lf 684626317392527492) (lf 3457381) (lf 684626317392527492) (lf 684626317392527492)) (lf 102816082665643) (lf 963883583311200390) (lf 13429788191944442740780)) (node (node (lf 117108257235091) (lf 14630821978) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849705) (lf 5704933443) (lf 132507192074417)) (node (node (lf 270365) (lf 15301640209) (lf 270365) (lf 270365)) (lf 1531963) (lf 1024077) (lf 3227907)) (node (node (lf 95119098552483) (lf 14227767368) (lf 95119098552483) (lf 95119098552483)) (lf 12819341489) (lf 130307497435301) (lf 3375413))) (node (node (node (lf 385041) (lf 3457393) (lf 385041) (lf 385041)) (lf 4094042157) (lf 129206509461699) (lf 139104127590573)) (node (node (lf 47830836387863) (lf 1105937) (lf 47830836387863) (lf 47830836387863)) (lf 12550840499) (lf 14497259668) (lf 1851570)) (node (node (lf 4228112411) (lf 102264782405656) (lf 4228112411) (lf 4228112411)) (lf 855787295844155546) (lf 69825364418591) (lf 3195149)) (node (node (lf 56627600613411) (lf 16644735060) (lf 56627600613411) (lf 56627600613411)) (lf 855787295642878112) (lf 131407277777095) (lf 3522875)))) (node (node (node (node (lf 1204359) (lf 3490121) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 131956697071716) (lf 26940786663433) (lf 26940786663433)) (lf 55530505150531) (lf 1117024664621465828)) (node (node (lf 1187977) (lf 3359103) (lf 1187977) (lf 1187977)) (lf 3154468903) (lf 6376005711) (lf 140203907735783)) (node (node (lf 88520954929301) (lf 15435874311) (lf 88520954929301) (lf 88520954929301)) (lf 846777897163571348) (lf 118761685827734) (lf 210015244632126)) (node (node (lf 10805829785) (lf 15704850472) (lf 10805829785) (lf 10805829785)) (lf 139100906021037) (lf 6778806307) (lf 3490073))) (node (node (node (lf 1105927) (lf 3277149) (lf 1105927) (lf 1105927)) (node (lf 128104984289445) (lf 16913465468) (lf 128104984289445) (lf 128104984289445)) (lf 47834058006599) (lf 1071986469458493610)) (node (node (lf 801725406134829203) (lf 11275378728) (lf 801725406134829203) (lf 801725406134829203)) (lf 16040583343) (lf 5436465225) (lf 9372026984762097385646)) (node (node (lf 120407060603027) (lf 12080021521) (lf 120407060603027) (lf 120407060603027)) (lf 31339638497305) (lf 122060489179290) (lf 141304358969585)) (node (node (lf 12013887651) (lf 139650057355316) (lf 12013887651) (lf 12013887651)) (lf 8523341871) (lf 1603340847750594628) (lf 3457321))) (node (node (node (lf 630801) (lf 3408231) (lf 630801) (lf 630801)) (lf 129205167038635) (lf 1477224663142154308) (lf 132507057873069)) (node (node (lf 99516339658901) (lf 15436128358) (lf 99516339658901) (lf 99516339658901)) (lf 16174686381) (lf 5839151123) (lf 141303419314353)) (node (node (lf 10805813403) (lf 1916945) (lf 10805813403) (lf 10805813403)) (lf 11584825526706189451290) (lf 12839492371139302883356) (lf 3326211)) (node (node (lf 125906229436579) (lf 15435874376) (lf 125906229436579) (lf 125906229436579)) (lf 17248542905) (lf 1062975421309026468) (lf 3506485))) (node (node (node (lf 9961593105864873607174) (lf 3391859) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686315) (lf 1053955576194228418) (lf 9298240007368015970476)) (node (node (lf 84023517438318590189256710) (lf 11274616839) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550824083) (lf 1761367) (lf 136904835801273)) (node (node (lf 10805829787) (lf 119856968712216) (lf 10805829787) (lf 10805829787)) (lf 33539064504365) (lf 140202699612367) (lf 3326221)) (node (node (lf 3154436131) (lf 125358687682646) (lf 3154436131) (lf 3154436131)) (lf 1153025970560958624) (lf 131407143297191) (lf 3277119)))) (node (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218145828) (lf 15705358438) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 97926681115943859833552900) (lf 1117024664621449384)) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 7449862223) (lf 140203907735727)) (node (node (lf 6789122479188201341064) (lf 16107044871) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825524759) (lf 136903762043033) (lf 141304358887647)) (node (node (lf 2617548835) (lf 139649252048936) (lf 2617548835) (lf 2617548835)) (lf 16980091061) (lf 15772459235) (lf 3277083))) (node (node (node (lf 581639) (lf 3408225) (lf 581639) (lf 581639)) (lf 8560118009301034123428) (lf 56630687948871) (lf 68727060930661)) (node (node (lf 46732801122323) (lf 12483338298) (lf 46732801122323) (lf 46732801122323)) (lf 62125695688745) (lf 62127843418185) (lf 1657386792662171728)) (node (node (lf 120409073901723) (lf 589841) (lf 120409073901723) (lf 120409073901723)) (lf 16711622837) (lf 745549) (lf 17249050873)) (node (node (lf 29139809902627) (lf 119859250413626) (lf 29139809902627) (lf 29139809902627)) (lf 12819325087) (lf 1603340847750348836) (lf 3195179))) (node (node (node (lf 1286289) (lf 3539303) (lf 1286289) (lf 1286289)) (lf 129205167022243) (lf 1477224663142154248) (lf 139104127639757)) (node (node (lf 6641530511650192507012) (lf 16107217008) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 434227) (lf 1744981) (lf 9445818464107209818288)) (node (node (lf 12684894365) (lf 2031633) (lf 12684894365) (lf 12684894365)) (lf 103916399648923) (lf 6376054863) (lf 3482023)) (node (node (lf 125906229502117) (lf 16912449608) (lf 125906229502117) (lf 125906229502117)) (lf 12685090993) (lf 1612349146651181126) (lf 3424567))) (node (node (node (lf 1302663) (lf 3539315) (lf 1302663) (lf 1302663)) (lf 11879686309) (lf 630853) (lf 69826572574823)) (node (node (lf 963853893275631750) (lf 12482723847) (lf 963853893275631750) (lf 963853893275631750)) (lf 31339638464533) (lf 1540282755446358086) (lf 136904768684216)) (node (node (lf 10671579287) (lf 131951596797976) (lf 10671579287) (lf 10671579287)) (lf 68723570860061) (lf 1144036915530088654) (lf 3260687)) (node (node (lf 96218610196643) (lf 16644751446) (lf 96218610196643) (lf 96218610196643)) (lf 6644342851) (lf 1071984270166769830) (lf 3195205)))) (node (node (node (node (lf 73733) (lf 3359063) (lf 73733) (lf 73733)) (node (lf 10920724719606218129416) (lf 139653412798566) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 125908377247941) (lf 130307900334283)) (node (node (lf 1812127763) (lf 1089543) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 16040730831) (lf 140203773485263)) (node (node (lf 7969822190145161560200) (lf 16912449543) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1396149973103820822) (lf 136354006204568) (lf 140754603065566)) (node (node (lf 6644129827) (lf 117659824472116) (lf 6644129827) (lf 6644129827)) (lf 139100905971869) (lf 15504007363) (lf 3227941))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (lf 8560118009301034107016) (lf 118211393151171) (lf 68727060930605)) (node (node (lf 83417800140907063963435012) (lf 14228168788) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11216124826914660876304) (lf 114912791199888) (lf 1657386792661942320)) (node (node (lf 1286173) (lf 14362001425) (lf 1286173) (lf 1286173)) (lf 12416524441) (lf 8389353501) (lf 3162371)) (node (node (lf 55528894308389) (lf 131953878499386) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866543) (lf 130307497681093) (lf 3178801))) (node (node (node (lf 1679517) (lf 3285391) (lf 1679517) (lf 1679517)) (lf 3020251173) (lf 120410282221763) (lf 132507057823917)) (node (node (lf 1237015) (lf 16912523388) (lf 1237015) (lf 1237015)) (lf 483379) (lf 5704818709) (lf 811059)) (node (node (lf 2214846491) (lf 17046683665) (lf 2214846491) (lf 2214846491)) (lf 105015911211163) (lf 8523603999) (lf 3178761)) (node (node (lf 8412526040113556504708) (lf 125358553464916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17248526513) (lf 1612349146650951718) (lf 3309881))) (node (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (lf 15906218149) (lf 13758980293) (lf 69826572574767)) (node (node (lf 18143619768329) (lf 14227767303) (lf 18143619768329) (lf 18143619768329)) (lf 11363446580124630417428) (lf 1540282755446259734) (lf 208915598770236)) (node (node (lf 14966579351) (lf 98967321215016) (lf 14966579351) (lf 14966579351)) (lf 11658900734477227884572) (lf 1144036915261587614) (lf 3227925)) (node (node (lf 783718705347707014) (lf 126458467762266) (lf 783718705347707014) (lf 783718705347707014)) (lf 13624713411) (lf 128108608659625) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40445480df1146227400e8af515b1207608088a90dee1cdc59588dc8eb3236440e8758902f1d7442685dc8eb304044548ae511820d0c012801f0de61bd459988b90ea7205c40d87530eae2024423875908b12cce28c8b4e96531a245444ae5820222a428b8b770de9207646c8b77103a22c408088a90e6e237459586f71172008c01082d715ca2ca23acc75916652dde080834311512dd62ac8b4b16e32ac427b4b6d90f6208a40ecb6d166e0404454833d0de6146445e88b916e220725b9c891103d2db608088a9067a037c451889d003a1cdc46e8b2b0dee2db456cc0490236034c56c4b2b8a322caa5b8c8170ea62ca25b6c60b0c0a232446688b916b2210c5944af58c1618145b688c9119a0c6c2c5867715ea2d625b7caa310811d6630086070eb12db63058605119223345ac8677108e1c3c3ab88968fdf1ddc42f87ee8fd721fc3f54b698866175a59fc5970dcd12462cb86490b95123e24784908203040446c4b3985ce299a598c2e707020c323bdc33305a20f9a3a8c06f0ea21dea080c0e902012b6e1b9834a8f931b943164759919a2d6446441019182037c3ac81010f9222e41938025003e1bcc59888b1065e22b4586860d0c162b6c4664b3195aa144c45e85430f66237256dc8d5119212ec5ac8b3108b12b5619386f48f932b6c3e44abb804a007c56a47c98e6e1cec46e88d51656009400f8a9b0a1e154421588b9097611542c38b3f10151d664608b690f92144c45e88b90eb2207645180250046008400e854311ba1c14380836d072e0e6c1cc86351162018c181866509c21f3446486dd0eae211c2da4759902e20743a987590f9e2ca43798abb066e2db2594c8090f560094011801f1652086c59c4b6d85ae22c23aac7cb06961d543f247c996d200940118021003e2cdc45882d705fe1f243a987891012043445c85858b0a11625b5c3fd08912da64608adb16d2230406f873711ba2cac39888e1113a2a6c28784a709ca0ff4224889d003a0ea445a8a6114ce23425b4c8c101be1cdc398873b11ba238446a8b690a262caa5b4c8b9165612ec012801f1536143c2a8842b08a22c744034b67871a1c1a5b2c13906d52d8e32e80628f670e5c382475b8eb61eca5b0c6490da92d7e340870c8f5b21ec3d64b5d959a21025adcadf15412d66012802315912cbe3308b2e96af28ec3e54b558cee2d4e2c585d696a3162c2ee4b4f963222f25a6c58b0cee17625a5c5590e212d2642187aa968f15cc5a2c6a30e3d2d0e566883495d31c84574872296830aac0414b3f8eaa20e259ec28704892cee30086f0892312443864b39915a11643068b328fd31fa41bf4b37866e1bd259ac8850f912aee011802115752ca6012801f16521164599c4bb11a92cc64048843910a210a597c66300c52cb61a086f68f1f20fc3c74b2b8a8622f23c9c87d0f252ca6300860d119a07b445644978e22125c3874b2786da1c12592c2e706c91e5603781270ee621fc3ca4b238c6e2a7a590cb1d0f8d2c7e33e870c963b1d74447871096370c2c2e74b19804a008426184e08f5f1d5c3d74b178ad22c562348532962710642724b118cce018a587c731161b1814585c3410de52c263e487530f56086a3c1c79510fe1e0a583c68f0e412c1644288829607144c37b4b018a261bd257fc51315fb17f437b4aef8fa61d745774afb866e1bca57cca530f8d2bde1dc8a4895eb210c2ec8af38ea6213a578c5510a192bbe3d4821a95db15b428847d18eb61f42575c34105a208f2574c5750d2e020a573c39900c52b9644287c905fd2b8e3ac881c95c31cdc37a4adf89c2211c434881a95bb207441f87ce95b7144c56cc737117a150c46e4ad7910a205a56ac4bb0cee11643878acd100d2b4e19d86f695a30bfc2d98acf94e21f32566c891111d2b2e2b585108e971d2c0934ac98b1616ca563c7bf158b1d043da82448f4f21e43d34abb95761bca561c3490fc31d743f04ac18e5a1c0255fc02300420bfa55ecab50f612aee19b82ff11612ae62fe86f0956f19f43874ab58eb2203a559c43709ee125c2eb4ab190462abe43d8894955b0cdc555c73b0de5200e43c88028f730e5c1f8474b8f2e1d2c3dc82449553217c3dc4aa785b20dcc17d4aa585ae0ca40f682ff0bba1f1c551c89110992a8620985b2953f162c2d84a9d8c7a18fc02a4a9b8a26143254cc0fd063d2a5e2e685cb090e197c0314a958b9a172c2438420951712a45454a938d4a12a40414a9184ae18ca547c1f90c0a17d2546c6870c652a2e157808295131cbc38f4a87890214c2542c4810e012a0e1ab852c95031a54395871e94ff03b40758a4294fb1f6453dc86910a529e605586e694ef0f042ba872694eb0d940c0852c94e704e42964a718eae211a537c0e9063d29b60f6831c94d7187438b870294d31d4c3e482fc94cf16743734a658b9e172430581d894c70e445274a6185da0bbc00d4a5f8c5a18cc140848100c52976350869f0105296e3b98a5980aa1d163a287668e7f1cfc0034a578b4611ac3184a55800e015439f887d0ec9294e44887d294a321342eb4a4f8cb2195c0314a4d88d2292e2b7852a94930b9c1c08364948f0ea43874a4588ca101a521c1f103e62906003806f0e8621fc3b94a3f8e8a28f63b9806e94771d544434a3988020ffc3154a3781a613a251ac029014a054409d807100c5) (ReplayFast.packedGroup 6 0x1743364cf58e0a33ce296852b0502054c542806299e305f40c08a9a99df0ec42b3871099db307c5234ce18aae161c24684f697cf0c44186815901b12a5654a802d0b992eee24284be95d32f9c57488f5072e2eec3258914978b18345de4ae999c22f143978ae9077633b2437c86f0dc533b65e28ce1077a020a675c1cb0b952d0601e8b4099d31a5c1df872099c315cc5404be78e5e2f9c5dd864b178a3382671c03d055607fa670cce719c21c8c54083bd19c5339e34b8ce587761c82670c5750ae6338a66dc029005a13a25f3cce119b61a5c34a8689178a2f9c2ba8ce3922a020a5f3c72f178a1a5434b82d70d1e0db439183c5077a1bd437980830a26181c48888fd11e22404486858b06522f9a670c72f19bf18345854cdb978a1cbc38f87210ae615d466d4cdd8a26139a66dc3bb0736020c4508b2f0e012f163978bc4999f06fc6678c0699b324740414cd782fa144266ac58b142d334e0a9853096932d2410d4af388661b8c57985d699a321f43b84ccf959e0bea666c3ff08dd332e2eb8b6f0b5d2f4e3718bd309ed3326014802d09d5331e1dc8726998b1a3c6474cc385b20bea660cc6f09ed29f653e831c997f1ca438f4cbd8e5e1bc265dc73b0db532e62198938996f07b42ef4cb58dde0fc2659c64912a132c63788bdf97be1bca5cfc8a711d22e7a5b0c09501261a1c5b04caf8d32326a40cc87b103132b61b086e6995728ec2d84ca990f62112653c3970625329643d878a9923324444b4bd9863e203e5ec880e994706fc5524ca18e621c8a64fc7310de9327639d8b3a99371cc438f4c998e762cda64bc887192b21ec4054c93819a0c3a3eec7f30fb9324653d85d6991f1ccc38f46298c520daa646c67719172534644c59d12a1321e3968722990b075411a4c8380e2015c640c0ad027531fe00b844301ea144263ec6990e3d28fe2c58637147d31ee33a862c98f3229c4748b9f0dcd31de07a8b8901520d9263ac1bf05fd31ce2198c7189ee175c637ca7b104931b637886f518d70d043084c45812a024c6224baf812602445d74aaf8b1619dc371870d155e21c2621c095012618d462186d498d30b9c59f4c678bfa17ca632c8970d7e318e434886698c310cc62fc4bb089d317617386e698b701cc03a85970b2a1aaa62cc2eb0dcd315e30386da98ab16540ea85ff0b99314e2198b5298a319444a84c4f8cee10cc626cb710e191ee60498091066e1ee2625c5ff0b91312618f8a7f06391dd63ba806e988f17ec2e44c458cea2f8436b4c438d0e254240fc891103e31062658553179130fe037877710be1e6c0c54c3d8cea1b5a61dc3a905be1c445f7831e98731a644a8483d907e20f261bc07111d2034c06680f4986b1a243934c3388d6295c1b08532982f0244047833d0a32305a618c337012602441f3871b07e130be5b98834985b07b41904c298c6a30a436b4c2b8c662542614c68912a1309e03a80710afd309633b870c9847162c5d24c2180e223a408880a301e9307e35b8c1d911e306e448886098331abc3154c1781a6047a60ac60512592a462d28a90982718d43814c1187461c825e0c42b1781302e0588c0a981f19d43904c0d819a0c4a395c72b1789302e20484e898132f543734c07837e2a7a602c62506d5300e28b881c9803180436c4bff8cea1c325fec2070d712fee2fe86ae97f318d42d74bf781760bfa5fac1ed0bb12fce0f686e30bb22bce579886e97e30c745f7c89517db21ec3eb4beb912a2fa643d885097cf06fc17d8acf15412f961d4871497c716743154be18c9625425efc3430a352f7602c88a7034a07625edc82717b320fc3ed4bd78b2e25425eac015002e169a5e9c821110a21ba5e8c1ed12592f165e28950979f0e041e14bcd866e24c25e5c63112a12f2607484fa977f2efc17e4bc7878a1bd25e2c09501261a2432586d69787069c3734bc18cea175a57ccaf9063d2efe5b987c6977b0cec3794bbb8e561c0a5dcc5590e192ede16f831e947728ec4224bb589761ada5d9c4bb0d812ec621985dc975f0e8c1d483ed070e24d25d6c4110b5d2eae266873e975310242754ba78c6a1c1a5d2c1ed0bb92e8e2a28ba1898e132452a4b9f85d20bac00d47d38fa622443c34b9d8a2624e4209893c8e8721fc3a14a5b94b601ba5cdc0e909f92e662198a5189761adc430889114a12e5e2618940972b02e417e475790a60b5c07487570fb20c825c9c5510a591d963b2805497230ee41f64a3f882616ba3a0ca3f0ecd1cfe3a0873e971f10cc27b4b8d87fe11fc21346618e7219825c5c58b14361a1c511475d91021d744478a46971302ac07a4ae787362b9a5c3c69303fa17ca5c2c71f0e460ef45454b2b888a2caa5c1c6930db12e0602c805b012a19c436d46678e0219943338b808cc716542e646618e02198c3308b8180c62dfe1cd870496fb0cbc021810c96f727ec28989ea96f30e5c1874b778a2a143a5a7c2cb047d2036434880c966714544234b2b8d2217c258cc6350b912bd60f185f895ab0ea45a5484781a6139a40ec33d0de91d662ce85f08ea723643ac881d020222a44238ad5004a007c28c8517117a22e446087531631211e19386f2903b1d6446c8847103a1cc439d88e111aa0ca457a88ac903b0c9c40e4ae5959a220256cc5170ded211e46c8759064e22c440e873b11aa1cc447086e9064e)) (q (ReplayFast.packedGroup 6 0x14aa082c9e7020a11cc5864105820a0d044f34105820a279a411c19107e1041608284731a25202e255849d0db1127e369849f0db504164f089e513ce271c23983411a22277c6a0858b020a0ee44f5867707461c3c44a889710f621a4422885110ce16bc5aa844d889a1ada239c47313cd1d66234859d0d3618aa239c473020a240449e83b5076e020c45f87590b2a202c2208d36901718146a985f08eb304141dc89eb0e76279439b89e908e61814480893d076a0edc04183a313be18dc4e384bb101621ec4118759183e1c3a3acc6750eb2278c21584a1088a129c2ce89db0c6615641af84f7099614bc4ee480b90ca225435b8b4b0eb211144ed447393ce278408283cf07a60ee44f583b507460814480893b117a1cec39b89e513d219dc38788951126225c43d888510d2211440588511106219c23989df0c16271c25d89e30b2e1adc31a85c90b9610240e584590406010411e4d55865629ba239c677169a162c31b8a9f16aa07cc35b85af0dfe09ac25d847296872d0c2c34d538d36278a6a8c3af0e1d35360e9823e9a97188429847cb90f61f2a693c14f07d534962ac87d69a07194c315847f0b912976326864f00c51d0633e867f14ba2a743a08d0299a333440374a5d953a152452e4d1f84ea096a082c10513cd345622b845907e6105a681c6ff06f6354263bc299052e0c7254ec3b114c3157c3884a5d8e822a72528c0b906f60bf2447c14b05f91db602a88330ed92136428887b05f322545dc41058682041417c86f28ff712ec60f8bb88ee3219c434883a8ecf05d41f742f9868204143c589e905f2276c4e3860b0c0a18344ef89e113ca10cc3b389eb16aa213c42688851122220c4308c768ecf10cc2c5878b13d218dc390867514a112164308bb4820b0be44ed8341138e081449d88bd11fe1cc439d873713d627944f484bb090a2ee444a889710f621a43e5880b10ce1adc31a86370a921bf44f189df153a165c690860b0b9617243b3899d036a102443f82d7060211643b082fb020a0112242c73113d60be44ed8559138e1cec4f28341040a19d433f86770cfa27844f186050b3a17c42f9842b03c607ec62e899d0fae25ac3b884848faf0b5c074832b06422f6c27f4771927a22fc1c28a5f06aa1b9a242c59d0e76279425d8901127622f447f893d117e34dc07d842b0b3a110420180830c5605740c7863500de0f9c3b882b310fa1b043af8865008a0f8643d880b08ad0be61a083e11a2a0d041f086f3138e12141f087d713d60d043c589e91a22277c3fd896b0c0a29744f0899d09760be23c5c3870e090be6195858b0c6e1adc432886310c221ec4428891108a1e2c4288883111e16c45a686ff0e1e1c3417c85830636041a52ec34107022cc411783e88ff70d0428b86f48faf0f84480893d14b91dce68186b687c312141a089c70e621cec39b89eb13ca27a425d8d4d133a1f5c28b86e912d60cac3b983e113c11f5e3fd86f70c0a27821f0c901127a22fc023899d05ae271c25d83e106da0e141c183df00c608f411f81f9036a077c17d85950f9a1b9c4348a6110ce106c58c86b687c3240449e88bf008e271c25d83e105660b1416586bf10ca218443d88910fae223c38685511a3e1b9453084430bea14440f180df0641347e68f86e687c308f469283e703f61b9453083e1088617c428881751a4d1dce4ce89c70976240449e88bf0ba61fec28b86e912d6011c3b986bf0d6e0acc31a863713c608f411f89df0b2e068459f81d314ca080c53082ad14711dce16b893b117a23fc432886110f622443e587d710a2223c387870d075e0ec42ae806f0ee621fc6a5876703c608ec0da82ff05f602e46a8c3790a8e01523fdc7fb13be353e30586f68ff718dc35b886510c221ec4488851111e1fea6a6c73713d21cec4f2834105ce348459889df036a18dc35b886510f621142d885890dcd12161a0893d117e19d46a68d4f13ca183416886d307d21b641c28383090a018a6a7c6750e4227ac33b8b0d13c1353633a8901117e1cc439d89eb13ca19dc4f089e30c0a16742f884431a6f29843734d1f8b3a168469b47fb96aa10ac68f870c88e70fcc23947438e86001a239c6b90d6e0aec23987c5082a20cc3fd4d4b8642177c06f842b0e1a35262a885108e8b0aec02a87450f811f263e483628ff321e43fc4d4785160a2418e4d458cee2ee26a1c0b105f91fde43f87f69a8318d431b89e91a7f0e1c3814d3d814a054406d4d3b8346077a69cc1ab03520d8a69bc25b06c534d633a8d33885617c2698cc1d0d7134be5588bc895cb2b9437f4d2d8d321c9a3acc6750eb2278a3f7c1f10b2617621d9c6790cf601bc3f783b29a5712043374d2984ae0d8a693c4ab010534961b28d1907cd348e17383629a4307545984c778cee18dc35c86ff05660db41f443e182e20f8463b4d1f8aa2142a52ec7210e4615d452e4d1d8ad61c9a68dc53913b934660b7814f0325345e0c285869a2b2794689c60d0de5344630586f29a1f0db437f4d0d8c6e1bfa685c6b71837306c4264d0988ce101a429c8690cea214c2ef4a5d94ba278a683c4cb13b9341635c8d038dfe3406582886296c70dac1b1815314bd19ae31a862c8cbf197c5b146698cd2018433547ff90fa1ffa67fc9e10d32278a67ec5b10b6e163420a4cfb90f621442ec4cf985be0ea41a54cf780be) (q (ReplayFast.packedGroup 6 0xb64265853b0a6e0ca45e480eb19860bfc060836f0efe1da26e6cdcd075228ca6e6c3a91b69370e25d84569b6b238c4b08dbf144d36ae04680890b0d137e6da83a31b86137c6d54dbd85ae209a67fc9450026003c008883e89bf36b426f8dbd13bd137e26f898513ba276c4ce89e9037e132c16c8cbf19fe1ddc3e38dcb865237265938cc299ff162c67f44df9b92130c29a89891342281c0df82d9197e372c3bb88410f8e137a6e5c58b13fe1a6450045b585be209a26fc7010e0a18d41b685b509be0c026e1cdc31b55371616c88269b87370c6ce8dc51b9314d44f64dc786861bd26e2c4c30a6a28244fe88c5120e250c4c489a10e2206fc44983291b6136d63918dab1b4236d46e1c9e91b8322fc49e89e31b7f1c04382839b149d36d66da8dbd8a6a27f26ddcacd1aed1e163c287749b6b14d46da4db98c6a1c026dbc18b0e9e1e6a003c007100936d66ce8a09131227b419484c3037e250c48388c51b6236ce4498d769b630b6459a882705fe330c2c6858f017a02dc1b7873f0a821d925f9c58b17e536be4d08553133d36b64f38535140936ae4d98da98a6a26da6d3c9eb1b4b14d45044da386de29526d0c99d0a6a26826cfc4cb09f536766ce85550ab227b26cec9fb0aa628226cdc2df06393666124862e9b2f14e45024b6384ae2d8a259c4b90966296a6cac0d5072a0c3a6c9c0e909fd364629c8a089b1f05d40c94d8d8cbe018c20f85ce9b1707f42fc4d8984ae29743164d8794ba18aa6c2c0810946360e319827504b1360601f803b0a1d35fe6bb89bc9afb12742254d7b8a7228026bcc17b0275355e6ab8a209aef0ea43884d7592fa265c4ec8d738976010c22b4c23942a265c6118a1e9ae315dc255857d00fa05fc35785e70a1d35be25586af1adb01f42bf4d6b805600a41884d698b4a15ee17486e68aef15ec03f85769acf01ec03b857e9acb168c3734d6397b60c826b0c17f01f1357e2cf85f09abb0ba437381a70619356e187831505d2076a024c08f00913566024811e9aaf18dc5064d538b2e107423584eb0c5609d429886531469350629c89fc9a7f0054152825900b2003a69ec0e912dd34ee29c89ec9a6f168c2d2801a9a43228437f83731a3314e44d04ccd85a609ec5abc26f0c59249629c883e92430ffc20c890891fb005417588fc923b0dcc31b890112332d5c37f491580be04ea488c03f007a17e2486c4f30641242631582750ce524162e788df8346237a480c1bf154d23f606688f986220c3c13e81da91eb058466848f188d6118c476c42309c923a62cb841d11cf11ac20342758c5609d431948df84e20762450c539136d22760de8a9e8037235c00d48859186221243fc8bf10fd21f646f887c90f7236c43d487991c621e243bc8d310ed21d645d887490e722cc4394871915621c2437c8cf10dd21b6465886c90d322bc434485f916e217a41fc8c7107d020e45380829067229c419482d914a20b201cc027007100be44f802e8fe300743f8489180563332024c0270091011e0138046808b021c01880448107228404140138026020a008c0110105003e00780828037246400d4885920a006a43fc901003521f6490801a90f7247400d4879924a006a43bc915003521d647e801a90e723d400d487191da006a437c911003521b6486801a90d323c400d485f91f2006a41fc909003520ce474801a905b239c00d407980f2006a03bc077003500fe01f801a807b00f400d40398072006a017c02f00351fc644e801a80f701ec00d403b8076006a02ac7f100a9001e3f8800680df20cc037474d90661d323b5c85f0ed51d3e42f874e8e93217c3a4474790f21d1a3cfc8790f3d1e1643c87848eff21e43bf476390f21d8a415c87f10591ede43f87b68f6b21f43da47a390fa1e8a3bcc87b0ef1209e442886e8fe7221441547e3910a1f8a3bbc8910eed1f9e3f987e68f231fcc3c84813907e209a14dc86905351b8e43b86e28f7b21d4371477990e21b8a3bbc86d0dc51dbe43986e289ab204c26a429b8f7a0a6a037c77900dd1dae3bb806e80ab1dbc02a47698ed201523a7c76b00a9001e3a780068e9b1d3400347498e92001a3a3c747000d0ece33b83b29997162c6654a7f806629fa521c035148530260568c0898ff004c63f4b85807e2e12681c5971a052e060498b809a271ca43804b0b8c162c2a5c3c5a1170d2a4e01f8a9281df00cc07742bd81160af2546c59d15190afe04582be831702240c540c18042030215dc08b0575070e01181c2838b008c0e241f5806a07d221cc037087110f601b843c887700dc21d4415804a105220bc025082d2a3e2d08a8e808b007c02240bf804202fa666c2711a752eee39b8d3e96630cdc5984b8d866634823dcc7370f712e2604a8bba96c317ec5b04b6b807e2daa260c03b1711112e04a84c0888f00fc2234449807e112a212c03f089100b60168424809300e402444bf812a12fa06bc02901ad036601480d881b700a406d42d381260b4a023c039008d064e0488192951700fc54540f5807603d207bc03b01ed080601e820083ff00f40ff40f9807603e2210c02d0841037601480dc83c300ac0f04203807a080a213c02d084d108e0168422885300b421441df8056077a0edc02b03b5077601581dc83b300ac0ec488381223462433c0291a79214623f8ccc908b00b45c6447388d2) (ReplayFast.packedGroup 6 0x16c436e8dab1b62227c52789129c5b1c0c1b68cc31b761f1a6e4c59d0c592b1620985b691af06fc38088a59c6222946288948914b2dfc3338e328cb7196c52388950f96372232dca470f7a06ec0df8023158a157c2a882d9112a224c44b87cb0fc6318c05e87010cb62dfc716870506da14b40908baf0695196e31a889f114a232c32d8e2b11ad38be4618dc711552b163de870d112a1f2c7058e2f1b920eb4386806b00ca22543e58e0b017a0b6455f88930fc606dc382836d0692150456287649c67293c5064e2f875238ba718c8cb0ca2234a717c5210f7a1c3444a88930fc61f2c05e82d90e0a0db466182fd069606fc05b81270f2e0e6c717894918a21c02717c1bf112a1f2c05e82d9157e225c6318e2f112a1f2c05e82d9157e22942a0874e9c5f1c04716c635165e199c4858947141e38ae35c86b7056e12ca713c5a5049a18b26ebc4c309f502f616c8371017a0bf223ac4751bad3836009800f007937fe2e685c9034238326d0c09b024d2c862ca8649164135662cb86550b9d33d625a8cf380861162590c5fb0b952a6631c84b90d6d11e60df858b180e1a0c23c44df837e16da23ac0e30a42137c4f4899514660ca423a85510abe15742ac89f90a26387454d80df15322c8450986070bfa28ac5d08a1c96430ca446e895b123e0b640df8dd112f60ea4523831f0faa2cd460582ff0b1a163c2c580b30e86287451e86010cfe28aa54cc2d9112a2fb46f64475932a0ca423a8a131aee27a416c889517da2a644fc83a9063e3744074897a953338742fe8dfe88eb26541948d77132a27a40df82d9112a22643e58bed107a330c17f837106de11d41d480b112ba061454c897b0a320d0c6ac447591ba256c2c3847510630154418854e95330b6454c44df868e137c4b08a8513d5137e26f8dc08f2b0a4c3ca4a358e0a33cc38044df85b20d1c382870105022a1402d8b2119ba137c51a8b92950b1c143808281199233d454286510cca018c0a981590a6213ac669c4a310a12c86382836d1282309c2968baf02422d2c44d834a950b1c143808281199233d4590815900c62a1429880a51af12c861408cc909d6121c211806307fe334a26fc28106da33242898cdd09ca1bd40588159090e0c9c03182fd175e2c82071c4df01c63682712c5931481380e34385f091371f9c44d40e389be038c6d347898ca2289a071c4df01c61e247014e178a8a150452c4e0b85b2382a26ec2ff0dba13742d94c138dba16c23c4ce09182635dc2aa89dd140a1e247124ba18cee291a568c1b703762e823c6c80d0f191e2656885550b06385c0df8943120e231419780bb1b621e245be89ca95a3155416c86dd037e136c26c8e2712de145c37a832715a138a656782fe9c4f06fc1978ad0982736b46098555118d304e60988c69c4b38144fe46638bfa198a710c4c709921cfa70bc96f1b8f145c6e34c13982614d44ef8df513c5304e6098327065e1bd428b853512d5304e0df88950f96330c1b68c13112a1f2c16c82ff157e226441e88930dba388428b8dab1b8202ec70b4e218dba22543e582d905fe2afc44986f51b8202ec1a189271c2f23ac6d84c13912a32a460985b09c07262429a89849bab154406f8a9a89bf137c6e54da389a61d1a26fce171c06038c26f8da288f316cc51e847914b1137e26f8e210aaa3752710c1bf05b238947108a2e9c4b37640df82d91c43144c37a8e211b65200e021877508ae11644018e2387e610f2710c327166a0bfc70fc0b119b9387628986f09c37252c4878a5a9c3306fc6054e179b6a28ca605c843166a16cc60582fe9c2b13444134e1383d6079c5204e118a2a1392701ce031bad383e2e685c91c1b09fc0ec4e0b86de06ec17d4e0381c6144c37885fd1c06281c4d68995146628742aa8dfa9c07144c37884e50b821c026f2ca2109762742071c0e31bca380c704c9e91c0f14d45034e039c0638166fa8a009c0737d4700c53513c537f6558870c9bcb038c6ce8dd71bca281c4fc8a33099637f26ffcdfb143937f66fc8d77112a2db45e486f10a3225ea6fdcd7707520ca40f68df29bf3181c2fe8a2b143a37de62789d69bcb37945138df58ca21c026f9cbef1b3537c630385ca9bdf0d0c37c4de59b3a374c6f288c69bdb0ea418f4de59bca1ef26f5c8930e1937a625484469bcb37946f3865b0e0137962658d77112a225c44c8b6d18c620f427b84fb1b5600dc21587531bd212ec21784330b0e379429d853702c2378c33a86bf056e0ae452d4de993a222ec49c8dbe9bcf28844aa88d71b7d3796467894d1b7e285a6f1c5950bfa17c26f0c41d080d377e2ca85c89bbb126c25f40e381c6137e26f8a129bb70adc35f44df919625246df8a0c81c715dc1a384df01c6375e6ec8a2e9ba7230c6eb4945875a0eac52d48c7918e25146e94dd991b625646df8a2281c7367407188c313f2375e4a08dbf13e5038e0718dd5918e25145038dd39b7e28026e7c6010de5038e0718dcb9b9626b26e6c89505be1de26e5c931116636fc4d34125824a2952071c0e31b4726543dec8af125a36fc4c740e39b9a0b6426584d701c61ddc3de88350f8e204c6d58dcf09f5038e29b853b037e132c2c6858f1b96247c4ad88dd14662d2c44a8dd10f962db44bd84fb065e038c6d18cc29b9736d40df8b4b112a1f2c6e54dd18a32371a6e7c753037e)))) (q (q (ReplayFast.packedGroup 6 0x10244b2899b020e1e34227489d8c8622726f6c2df1bd938f612f89aa99eb15546bb4cb788fa12fa534c51705be2bc2331c931001e004c00888728b0b05840c5425f81c6097c6c8825f01c6198c194825f01c61614331c5391311161612f80e30752152429c88c5120e250c50285850f8e1f44566888d1cb61c422c2c5391286241c4628549096a0b641b983471986382c0db8dd112de1e543888893160a1f8c690834b069211ec53444b58a72150c4ee425f84be265c1948e3d04be265c4af88e10a420b640718373096a15242c287c70fa2294c3f0888d06960d2437f82630a8e1d3c3cb831f013f059404f81268b0b27ac518845186e60b6417e80b10a92257c49188e10a8e337427384eb13f61464204897d13b202cc0218e47099a10b42288e0b0eda1eec66181b705b20d2c1a48e611c8112d671e825f13d6265c29082d901c60dcc5188585110e22043e58c950fc2330c17e8901142a37444be84b50a920b643e58997198606dc705895f11c2397c3b6834f0f760a4a25ac0b1036a27ac65b8b7b13b2010c25a866308121162331c4570866198c50f4cb789d2102467a89d88b0b27ac4cb8a310a420dcc2a486ff0a8e18d473187cd0f9e203453d878f0b0a18fc3218a27145a28542cb86070b96387446f89fb0c5a276433a8687143e10cc65b458593d6257c49188e114b239944be858516f627640218e67074a28f4734c4af085e115a733c16902c6042a2c2c4e709ca02c420489d900861612732c95f12461464272840913b20e9c6e389fb074a28f421784af089d398e4af892311c20b646618e0b05fa06dc3b680b10f76337427384eb13f61464204897d13b202cc0218e47099a10b41498e5f069e11463f28c9516da11442c084f69cbf059c72042938522091212fce3d0a42038c1d48293130a097c19389931cbe0cac4b14e5f8a321bd272ec01110d1097e456892b05b20dcc2a48e5d0e22225444987cb0fc6330c17e834b0692097c0cc809b0a8e1db43a787bb0f2e39840934e5d8ab2261c2a882d906e616044c9851319ba139428580b1081210ac17e89830f9a2034227429386520a4a57cc01110f50a4e72e852105b20dcc2a4874b05262b0e2a482d906e61bfc2a38ac300021c4444a889311321f2c3f1883d157e330c1a58349036e36ac534c76d1cbd000616c83730ab22be4000893f0a26337457880b114d12be63a98af9157d00062af83730dfe2b0c2a3854905b2396c3a7800100661e5c18f81270faa1f8c1a5474b8a420b641b982930a420b641b986ff0a8e2b0c4ab874b1cc5397e72087bb1cc11d2e46c8e5e8527221c44087cb0fc22b346618e0b05fa0d2c1a4870f0e2206dc04d82930abe1d2a731c711112a224c3e587e3157e330c1a583490eca06dc72087b51cc301ac1224e5f9236396a72ec9e71bf30ca42a4893b117a148416c83731bf21c4444a88930f962fb43f1831f069605942a38e409bf323fc49d88bd0a420b642ac8e5b0f2a276c5828df912d51e562ae855f05b20dcc72d888711021f2c3f08acd05fa0d2c1a4870f01661e5272dc55d0abe0b641b986ff0a8e2b0c52c876d147a216472d870f112a224c3e587e31c820d2a72dc2d906e60a4c33f83490c8a1f943e5890095870b645614e598332097c1224e5781620c0251dca3b0dfd026604c84cf09f5123e52c848f147939562cb85ce9ca702c42734e518f3228f40c58e4f895e161a726c5130a3225b2247c55d091e151c6db85868203008400f81010211392e22c89369c931f3c3c781089c8f330c7058e45836e2952721c41d09c9390616c8e0b05fa1d3c04d8e3f8f2e049a670c18b19c138f62a180e29587382c1318ac30f8d38ee28d86f49b9715945b88b5e81c7038c6e54b7d8826115232dc58b154112462c7858d0e8511d62ac8dd681c711d407189951466196c4bd80bb05b20cbc517849105fa1f3c3c787c7159a0ea4388858316fa275a71ac7cf0f1e1f3440680bb0086104c2c2c58516f9124605d832f06e238d41d4849113f215642618d2f169512460df8a131be606d446e895b123e135c16c8ad109221c3c44a88190ef213842c484090b99124633a8e37143a19dc5158491144938e62cb85ca9c6f16546f1844315292b462a08ad09be7181c2fe8a2b143a19dc0f68df30e1d38d619780bb05b20bfc3e38acd14a60dbc46e895b123e0ea4388870f0abe157463b88a49c6706a412c465b932a0ca432d4e318f8e2cd45668b4b13f237e628b8af08cb7265451783430cb606fc5098dc713f215642618df90de5196e718865b198538c651787c7159a371c6dacad513f1196e4ca865b145d2bc63ea8893063e1c4406f8af08cb70dbc1b888dd12b6247c16c8dc713f2156426183a90e2222545f68b6d0ef213ec27b83fb0a821d9418e81e501d61cfa071c47501c6196c6da4e2d898627ea6d8c777108216c246bc0870116087a14bc28d052e085a1fbc3f7104d229670b8a3c8f0b0b6448d8957114a1f1c52987e1063e1e1404f834a914b0b6405e82fd016e246c4ab8785114a1f523c2c31f18ee1e1407748a58fc60d2c3ca83488f7b10242e7465b8f7a0ca43de865b11ae22942a8870b05b21c141b68cc30f8e1f841a581210a59229671688a51b622ebc382871106da22543e58cc29b6338b46bb863516fe0b6444a8893113232a43e5883d157e) (q (ReplayFast.packedGroup 6 0x2c405985470a72337448389431a76391c2668e410ef11ef6105836f1aee224c582852107520ca456144b3811a12ca3c6c76d037e191642c864489b313fc205cb73100d0dc66d58c3f0b0d0dbe10580e306de1cdc4ca436f8416038c1b8873713d2381c39d8a2b11ba256c48f840b112a0dbc19487bc86df226441e889718c6224c3f1889516da2fb446e895b123e0b6426c897b06860dbc4eb84bb0a821afc2c38545056e0ae452c8e51075a058467a436f92f623744ad891f05b219d433e867f0cee289450e859d075201244eb84bb0a82161c2a28185187e05840af8dd706960d444fc836f0482145c3b68633023a1eec23580f1048a065443e4585898613da26cc89718c622543e5881911ba256c48f82d9065e02ec3c682ff036a06fc2c28a13081213643bc85890b9e173431a85fd13ae28745bbc4bb0cee1ada205c73b145623744ad891f05b235dc2af855d081625ec1d48329148e38c433f8e0b1149102e2ac855d0abe1cec51588dd12b6247c1d4870f0cfe19dc51e8751100a275c25d840b10122cd45bb440b8086102a67ac329063d2f6625d86be881733cc22b840b08792dde1978e0b1c2d0dc61b88b77140e155410580e30e7628ac68b897b0a320d0c67a889511321f2c41e804913ae12ec37b83a9065237cc6e1897b05b20bfc0588bd899eb0dc45bb8cf5140d345e39d8a2b11ba256c16c832f19ea22543e5878d1c1639cc4eb4ce18b161de25eccd17023d2bc62c3853708e3061c52d437184160b6407183a916ee2bc444a88970f962fb4631873b06e225ec28c834306520c7c06f86f7009237cc08d8e6114250dc6515895b123e148426b82d9065e1e347058471063e03941b84471945623744ad891f0cea19fc33e8677144a28742ce831f063a03a407281e313f228f42f9851314b237cc23888f112112bc646e895b123e0b643888b4b0e1e125c2af89f90a262f644bd832915e238c43f18e0b0e760d0c51586f70cfe37cc51e8a130f6e06fc60582ff0b1e1244122809b06a12f665a589f90a261c442a8850b15360b641978bd90e7628aa5ecc42b01be275c02184bb17b2115a5bbc20b0e6e038a418cd790a610dc670582d9157e0dc441843fb9cca14aa105c20b13260ca41fd4ad18c9217223a5c54313cd0fee4c98d970a920ea43a5420b93260ca4105425f91be18c2105c0e304be082c4c98a2f13ce22541fd8957123623643dec55d0abe1f2c7058bed05b20ea418e81e911490fee4c983fb1326279c39c8a29112a1f2c05e82d90f7a279c4c988950f9602f4705895711b2226441e8bed05b2275425d8e170b0e1e640c583ad111f058418f47bd92ae246c46c88950f96206405d82ff036a06fc50885950b0a102473785ce8b0b2b44270420b84be225464a82d901c60d1c10585510aaa264c5178a050752223c296873901f638f451484eb08122754229c4bb19e5082e12f8b77132628bc10583fb9bf6286a105c0e30e7239dc4bc8993112e318c44a8c9517da1f2c16c8a2907f627dc28a85850092275425d83a9063a0c7c06f850d0a1e10ac25384430afa05d408c80b1018e0bfc43d81b5037e081c10585a114221b0422986350f791616194899287f7281444982d90996209c2e9895711b222545b684f707f60ca444a8b6d099613dc27d8899107a1f2c7058e750a6e29643cc880119c210ec25d85850b0d338644c883d112a2db40368ce09cef038c39c8a29132622543e5832f1c161e34502895711b20b644ea8e73865e135c44a8c950f96010c25d853719e61da420487f909d63454730c0b118e92dde517852109ae097c44a8c9517da1f2c16c80e31326236448d89571ce625e439c8a2907520ca418f831d01be07a44ea84bb1cc227dc28a8b7709ce139421580b10812114c10582fe9cc322543e583291c16226441e889718c603b473a88310eaa19f473041478976051c2c348319c5611ec4184e75912a1f2c1b84e7381c6097c4ab891b11b2264c29084d7112a32545f687cb05b20cbc3c68e0b0e7228a41d4831f063a03940f484b313aa33cc23b88309ce30ea45374e6f8ca2288a736c5a50dcd097e12f8d769cd7010c22a4e6582f614c2730c76b0f35397e2048cf29c830fec27b4e3d82a2029406b425f84be15442aa8a2f140a236c4ac852b0a5a288c231846b15ce1c1c3c28a4f0846388e0a884ea911f1554502855913ee15444bc83290a2a223c59a8af09b8706fc5094d198086115c7118458972b00dc0188dc311f5223e66484e509ce14b429580b102a2029409d83ff08fe0bf403f807106da11bc527870686e30b641b8425f9b5a038c12f8d768f0b1944383437186e2223a3aac18b0966161a12fc9930f0a279c4ab832f0aba157c2a882d9145e236448d852d0242097c3878739145219fc51e8e1706de1d54705478593ce14844ab85590aba157c51788d912360ea41948a470f0a0dbc70b8739147a19fc514478d85b20dc45ca420f841e177a12fc70b148d038e071825f1a32097c07189af0a86267449788b112fe148471e878d112a224c5f68b050fc6151c2a482df0752396c3b287930f6a3904196831f1b36027c0f281e9048a0d4272dc3750dfe098c1a44ddb8cfe376a720cdd112c91e3612f80e3135e150c4ce8e3d1aee15442ac85830b02267c2898a9b19ba142c37a84e501be02c421583270222) (ReplayFast.packedGroup 6 0x2ff43878c1b0632175c665884f17d2009423b8843160a219454f86ff1a321ae40a6826b0eda1f143f682bb180e0ea41be43198cee2ff4387870d0b1618dc01b844d092616044328ca917d22a7c2d78b59169a0fcc3fb8801087213c418c47f788ee065c3fb8743082a132418cc3190ef1160633b8bfd0e1a18dc2c086b697fb19dc2c58637112a224c44b8ca917d22c146318a9f0b5e2d645a68bfd0dfe346435c826b08ee0a240a68744889b19dc2c586371d061c3444a88971952318c22685ae9d0710cc21586770aa23a0c68c893f10ca32a451f893b12ae3a2e289850a9d0719dc31b8bb5006e19dc2c5863710ca218c4308ca9160a2b3454f85af16b21bfc387826b0822053460d8a591d05306e33b8637052a0a2c5a68c1b0d713a263988dc69d0f05dc07a4e858b3e168443b4e83892605b451e4e81863e0a541904e7f899a10b427e4e7d81660b7417e4d838dca360a73dc011002600ea73cc6870be539de28784a716d539d62548b6a9ce710242724c47883e311a725c08d010e392a737c56113dd394e72982fe989b19f42178c4c9153066c0e247538042007c3a98abf1c9222a2732c6370d81398e13c82d2911b18dc35b46458eda19123f3c7e71119398626189849caf0ff42114e51880612842234e4197d22db43354add95ba1382718c70d0cee285a703ca710edd370e0188035121606fc10d4d19811a022c35f4cf587562c4633f870e8ccb19945884c7591ae06fc4a34c6590c61ada534c037006613f2458c21f04360a2415e4805817631d2055c0e319ea1cec055466b886611462eb86dd09ed083630086f6815733d46e18451135e24bc47988b112fe26a405585510abe15742ac899f133612ec1d48c6519a21d441088805110e22244408b0517da32546318acd0e1e19d433b89a7134a167468c896514d2145c285850d05be110c22280df01e603c4192866310e60834129866b0d81319633f82b718c908466fd8e068157370c22889a919ea26bc4bf899b097601247208711112a224c44b8899192a2c143f18c63107a37ec05586bf0d6e22c4497863d0c6e38c415b84bb11e6051c2c38a590dfa39440af8cf8815726a43888893160a37ec44c883d112a32545f6899b097624bc47988b10cfe19dc33e89a7134a02ac72389650a2e24bc47985870a92150c61f899d02c2139416f831f064a102410884589c8f12ec2a385870a9211c2055c59d097624bc47988b1028e151c2c387650a860614668899d02ba061c4b286e70686146408e80ab01f1390622883a9135d38c625d804319e6115c1f985490a86105c3fc87689c170ae43604e078a92151c3b24dfb86ea37e631f86fe97fb2d3431b8bfd153d37ce1ba86fe9b87114407189ad0e6e33d2632cc650e1d35d60f68d9a83cf164c0f385d899eb11444d54aa989ca1e6e1ff84f588fe108a229c52d1c7a13aa228c0e30002265c5548329132e28c42288a15123a33d2228ca3106e611443e687c70f9e1f4440687e10f1e20f444685490dfe150c4f589d90c6a0dcc4cb896111c60b6427a897d0a32139c27280c701a2102420e841f10f2018c2cd81cd0b96181c2fe8a2d143e12ec229844f0aa210ac219850b13f513d62a18373132e0b643cd8b7b13b2265c02180fb08a61cec2c18a2d021613d46ba479b8a8627ac6e18cf488a7150c4f586350a8e257c470873b145a18fc3a7876d144e1e6c3dd859708a625f428c84e709ca031c20e89d910f212ec0ca8587031601ac0b182450691114e6e186e908a617226e1c45309c911462288d178a8627aa67ac73b1459114667a899714620dcc16c82fd0162135c273851916f625f42a982d914a20dcc2a38e6308a133d64cb8a310e7628b4518837305b20bf405889d909ae257c49188e10a8e1524273851916f613ac4be84530166201c7238b7301dd2aa600080e314661cdc5544c918816113a554c001146103be21680ee903302c427544538812114c4ec47418a2a139a1b7c47709bd067e0cf8244841718f435b400186de000410585431309082e000836f0416038c1d487410e7626423a0c53911de22b449582d910321c445a584970e1e15442af89870cfe19dc289850b15361dd44c7898d0886037c3d3859d0dce02ac434819503ea0c943a08b050fa920664c488ad12560dcc16c889511261f2c58287e30a921bfc1a583491cb6151c31a8637024209043b4874f0eda263c4c5879f0f2e1eec2cb862d0a5a14c42528819024e000c04d81c5060120660ae806b0afe091466e81991cad00061b7820b00020ea42a185391bf227723cac4210b9d1e0e2a1893a8eab1a042188c9116bd03be26684f68003082c1b780e30eaa15642af855506e60b643ca83a9065200042a4888711021f2c5f687e105fa0c7c1a5809b01de1e0c04f47bd857218fc35c47958abe155439d837305b20cbc2a487950752000444388810f961f8417e8aa71c160d2c1a480b3036e049c3cb8aa9159a1c3c33f82448f2b0cbc2a48555122e23544a983a90f291d561b7837304160b641a387bd1032345c6bb8895112622645f68b050fc620f42a48d210a8e14e431f88c512861d943c987550696027c67a47558a8e14e44a188c514b21e6448383ad07561d52280cb6d0a01345e071820b06de1ef439d8ac38a72280a40cc37305b20cbc2a48d77112a1f2c5b682fd157e))) (q (ReplayFast.packedGroup 6 0x298a76dc58b0eed30ae20183fd002e01c403a86e5088615e42988c8306ae0d841ae8edb12ba1c1438b8c2a9db70b9c049809100ae150c49e84eb09ca035c76bc11507cd0ece19483b29d3b1b9477147498e92002474e8edb1de613ac41981591dad3bce24384229db73b6c74e4ef18ac21c32777c0091ddd3a7674e87069d9711fc236427384e63b2a777c5131b013bb60a9813a9dd709c412c4ee180123b82773c3971dce1c1a774c15507d932161998c849dcf21dc76ec00910663b745274ee58b3a3b8e34c85f89dc319d433b891110dd3b7e33b84bb19d93b761cf87498e9221ea76dc65110ed3b5e5278876852f07ac14b85d89d7f06e416d82fe820f03a40834add81762b72755c60d0df12b7e2ce869d1d8d2b762098adf15b93a7e2198e9b8996154c27b4e998ada1432181c6890e4102e61bd80b9060539162b28b5e9c6b053400d4e2f87d60f9c367873c99c3132c6704add837e2b7436f8aa09bf310342c685b29ac3078c11d4ce18ac213ea66dc5610e213326265855309f5329e39886f2987b130c27e4b278a56238e255862a91b71a7c2b78726919f1c9c362872291971e9c3e148c3871a0c4a45fc51509d1124e24985d691771e9c0fa48b784aa18ca457c255077e0daa0ddc1bb1c8922ae2b2842f09ed00762a8871e801b181437b400b9b7216ba004c01d0012002c0068c3d10fa0e1c3a488da914f02ec71a47d382121f4c190489f83da1d3621987d686df07fc2fc416b87620c7c0b58710810719041b7402986f237e2013c3b101ca0c7a00ece990012002c0068c3d10fa020c4718737194e21cc00e8027065600a4442853510fe144c66d40278012002c0068c3d10fa007439b88ab004e146429a88be803b020c47180090016003461e887d194e21cc39b88b705be229c41f8a85117e007419583291c5e22bc2ac84c3161a21bc45d843317a62c2c2c588ca803b0024005800d187a21f439b808311c6229c41f8a85117e329c43988b707520b7c00e80bb115638bc1a184c30de602ac5a5860b161a22544658ce110dd0f762c58bd2805322dc1d482df0ab23a6a013c029004e00241a18dc701c7047c015c11b031e03e200ec737001600240068ca710e60b7c471801d115600ac3ea8b351d7d00ae47183430e6e329c1d482df004e00ac18f831d01be078c76b874907ba08d407147498e6e1c1200ec737001600240068ca710e60b7c75f873707520b7c74f87c714a61f8418f831d01c21b9c2c48777164e131c44f801d06960d240ce828f0e921d343cb87bb013e014412240838012002c0068083199122ce3ee832087931cc43904083919e1cb43908eab0012233c0418d610792236c005800d194e21cc19588ab1dae1cb445988af161a0c9c013802b0776080c1e882348793233c755808300123584006800b10f6002c004800d194e21cc16b808311861cb42a8872107460ee474d88ab1dae0f2438240838e5a020a755c8cf1d561c7a769c0ed09f5234e2128510919f234c76988ce9db315c43914ed58ae214aa467c8cf1d330034005800910f5233e1de800d0016002439887230aa215d40bf817511863b5c4388bc9104a20a453d87dd01d21cc433a800d0016002476a887305ae0cac1908e99115e2c34585886f1196233c2eb843311753a660f68e989daf00a40138343022d3b5674f802900563b52769c8d31da60ef475587229da7003400580090ae215d47694eab801a002c004873110f5234e4698eaa9ad70e1c1b14ca79d3e00a40158ca691673a7c19383291ad622ca76ac33706213b4e41f84cb11853b461c083629d9f0a8c1694a61875a2982766cd470d7d233e006800b0012162c43b8699119d3b2e1aa8258989b15946264ec983f60b141584ec784aa18b274fc00d0016002474f887a8a97152c3b24ec5830205ec1b34ec382fa045a75bc2d1047d332643e8c3d99923ada3cec4130976291c67688950c7632a45f487790b661fbc0e1ce210f3a070a256c58b03da366c3ea87d910861ebc4068a7b0b5e087422c85d90c6a0acc2568c3c9d8316342c7873e9c6b06fc71a82fe95bb06fc2098aa105fe1b7456e4ebf964e0bf275ec3450de9020e39085750ae60eec0414ebb8a2e3ae61a186f69d6f150c45f491992320bf275ac8870dfd392672482fe9d6714b40908cf8977f130c05d8bbf17913ac639b86f29d5f209c4108bc89d5b1a6439048d38d42234a755c0830d3e234a64dc6b70cea326a650c3b919413aa61a0823a9d4f21544098d929c2717740738e129d4b18dc00d4e9f999222fc004800b001a3a7c2a1887c9d3f1cdc74f87049d471a6c6c14ea1894614c274fc00b00123a761cb838705e13a6e453800d00160024074831f0fb6204c5e48dd7099621fc542883e9d33233c34c88d29d2f195432980629d2b07b42c8832101d61d1a749c0d3061d19c602f805d0ce13a4627e8c6f98de1772747c43300862e6c20584569d1b10d421b8a40873b0e741cf80629d0704c42984e078aae364a701c8270fa9347e1b2827306d50ece16b858b180e07b44208aa314a61764190831d02d20eca60dcb2506d20a9c68f4bfd83aa172a5acc5891ce616ba400c84310c51fde65487cb0b621b7c17d47ed9c0e16ba2c0c1d50caa194c186831102b2018a226c59d1c050df61bc86430dfd0c662c782db104d053631b858b0cee) (q (ReplayFast.packedGroup 6 0x2445d783f1070e02ac49a4baf864e0d0c49482d7114e24e253eca7d12aa150c4ae8737188a162c49c8db9100129f603a807300e2150c4ae87b90cc61cdc5d78c450e12024c0488a7d07de0fc41c383c294fb0c9c79982d714fa3d4a622cc4517993d561e286e6841b14641064e4f8aba393a7a9c58b0bb1310e31b89550c02310a7a8c63b0ec9311633b89550e6a311267dc1ed19f53d3e1e28057002e11ac29586330a6232b46bc4f4d847e08f40d081de986f100c2124c218126023c039805900b63c442898cdd084600641fe850f184230dc37b81df1e97181451f4f49814e1b9a7a3c55914de2f6c6c94f45899615845c74921883a24827a1c6af0c593d0600a813a9e7f02440478057023e047405180da996732cc4a44c01812a024c3478c009e7b17f43794f3b8866384c4034d518cfe354279cc1cf06252c662048b1899070f1429686e705ce320a74dc1b50435328e0568c83191b0bb44194c8b88d614aa644c2590c650e76719839c878b0f144ac4bd78a6a33fa5cbc3db04691016202842487971c041e5870695c704e41b44a3f840608d2325c0c70a39187e2a1893c8b7314e467f43c58b720f142c4807300e201d402d85a9147e2554644894d0c96144c5cb8941127202c44a884330b4a168c41980cd0cc6187c571860d194624b230fc07500e601c4325805b078a16a45cb89510b4a168c41980cd0cc60294644894d1272144c4a084330c3e2f5c298884119fe2dcc74d4ae3812a024c36a86750d12175c42689608c9724f44a88a3f12aa2b8c1e286e9012a024c645864b0dad322e51f895515c60f1437486c30e022f32614c4c318e52b8e51f8955012a024c4a88ae30daa192e3258bcc95c728fc4aa80950126186465d4a3f8b52016c51f89311e762b8c49e84eb12a203342d285a310652b8e5e68a3f0f7224c251fc5a9078a1624049808f00b20bcc57189510b3a1694614894d03be144c5ce8939127a16bc2d98a3f0c6a06fc4ae892d0e021bb4374823e985325044a68ae30b12239404288a30b4a168c4198097127210cc5eb8c2912ba18dc7858b230b5e07040dc840d0e8e15243b44c298e021ca44b08c8d109a2d525ebc94d0b4a016417985a903be0f140398635180e2f5c4964ae39272016c1e285a915c62e5c49e8849156a104c61489290a2e250425d844f0866322a614c05b0b522b8c5cb893d0826212455a82f3097633cc4968c8912a216a41e2807300b216940ef8bd784063bd25cbcf3b09d52b8e4248ab515c6210455182f30b520f142c4805912a216742d2894d03be24e45cb85130a32250449484330976177422b81e300863bd44964b9780ae0bcc49c80b1127a03742098517172e13821e2cc8917ae252479c8955078a25343988961029a30a279cc73b078930a639b895c97c304e429843c597ae016402d8be118522574380866d0b460f14476893c878b25245f08955185225743808635078a258464685891272200625d84130d6e20042d74c29878a25845f08955129205346454be180b63cec272893d17c22f362a1895c878b1bc42c4805b078a255459d8607129a252449c8f3b09ca24f4209854312ba1c0457486350d8625042d7871f098621042a88b73171d2f1e04a809318510f165eb86f5179a25245e383c512ba1bd41938f39068224b279dc40108453ce648e8c5b926a2e46049809117212f1e1e2895d0d661bd437888e5010a01cc038805900ae01d45e387210bc6316c4a689490c6e0cdc33183a106820d1c1d9892c8b7325442cb8948878b1c1437a870100b21acc02d86f10b7219b430c83c50e413cde2008ef297c32f843804f3587de0ee41d04f338126023c0f181ed125a0d04306823c9e6334e40ff4f298122023c0388f289e5f0ebc33f87129e5b2b3458f4f2b83c617d2628cc5112b92d864aa8b6112a13ca608e811f014603e2793c1f904713c964ae814d12a93c8e16886d29dff17fc77f4f218736293a691c38d1a452436370890c89eb28e427a4f1f84ae18c278cc311061a056478c4f1d85ce0c341c5c3890716018a78dc2e90b360c4418685cb0b9a05642438f198502018a588c28b16213c5e3028ad29c272a8c5b9845109ee13fc34086dd099a133c709445195462dcc2284f158ada3c4e09a852c9e23144c2724da389a2368a787ca4f073e1c12786c1fb0be53c2e3208bac9e1315d4783c3bd0e453c163968ce58d4a3392781c2e905d63bba780c2eb0b3a0ba448882e71b0612041ff84030be217e40ff8c551dff180c3394025804a008c2db4af58752291c18e867515e93a86750852c9dfb24a40088013001e21c21eec2d707b93bee77c831d063e07b407489729df327c46ba89b49def183402c805b0c1619b43028073040606ac7364ef58126023c11c86ef04693b8e0f1823512590e763168950801300241ce4e7b801239ea332c0090cc93a5e0048e968b0300242c04a35801228d2706c0091c1936360048d8c9b7f00246df4d89801236225b1c00916c501e600480789acf00246b34d878012361a03bc00900ed00ee004803a80f7002403d403d801200f26c0c0091b0100fe004803e92230024488465f8012197a52ec00914b92f9e0048be6965f002459746678012199a573c00915cd19860048660952f002454b4a6580122992031c00900c5297e0048a5e949f00245274a638012) (ReplayFast.packedGroup 6 0x2ebc109896112b20e74494881b0e62207240dcbaf05d201cc60a8309173a07fc058839d1252256460b893d173e0b9c10989610a2e25444a089390986104c270881b14e216bc2c5894d0d323a742018d82982b0e744948959175e0cf41758091011e01c408b811f178f145c07c4baf842625844ac839d125216a4039807100b201d43318bc70e521c04382863506da37441a18387127a24d449c8413159e24b45d78c42959f0ca40df84df159e330a5e3c959042625843988959073a24a4109896106861caa5cec959073a24a4049808f00e60d147a5823e9703068c0ed4a7d84ae18b2395c0930122016402b8f3507e10e765ce839d12ba2564109896100e601c403a872b06da14e467f8a7d0cc60dcc62d4a7d9862320a395cb9d073a25744768a3b0e5523b610989610c6e2f1c4aa43b38c6e0eca1cec959173a1c043828c1506da18d4395884b0fa20e744a6807300e201d41cb83870cc624d416b8cc3199e06d4496834118851cae1ce894d0b16084c4b088ed12aa1cac399821312c22f1c2d8472b9a2623b44aa821312c201cc03880750e662e043958663037e24b430689588e570e744a6858b11da255410989610e662f1c2d7840912a21cac77189590d120f14038805700ea3c445448c590af235e453e85309dc70e045c84e07886e381a714c6890e6636ee1dc87208e5723b44aa821312c21cac30f895c9703084c4b085a9012a024c36c8689170123b64768b9d84262584398895891db25641ce894d0b16344c4ae86370b5e2c8c0da80fb00e601c403a8b9d0cc6301c476892c973b0e744a6858b1a26257431b85af164606d40498091011e0cdc5988b3707de0fc449a8b9d07460b7c1b689410dfe03a44438bed063e0c941048ee29a27084c4b089590e521c046008635073a25342c580fb00e601c403a8663180e2a7c2d7892d036a23b668985a900ae016c77a8939082624f427388ed01ad344e1ce83c500e6080c63cc1ab0dcd310e049808f0de63bdc11a4c1580e601c403a83970656198a600c39718410e761ce893897a300640ff493185ae0c821cec9590426258449883b9073a24d46218d1312b924c610989610e623ab44a8439d92b23004496821312c22f443988c15012602441d183b9126a344c4ae8dbb18f224c419b83f106da1bfc4438c9518720e72600c213161e25821cec9351a2616a402c8c0100b619cc4aa84bb078a01cc021845708560e742fc4dbb8f8e294c6cd4d13842625844ac8bd1182a01cc03880750f722c3c331892d008606fc5848c789803084c4b089590e5e300260ac1e3078a36ec2f98c150c022562072c8e5010a228c07280e11481305660a89589857163c0cb85b0982b255460a8865127212ec0f183c51b7617e421585f30c0a24b402184571012210c4a88c2b0426258431a8c431a262572615c21312c2078c1e285f30c0a24b449c84bb0bf216a403a86c1040e2b14398893d1e4a1c7c2238c2b1ac9305649c84bb03c60f146dd85f9085617cc64a8457008630544ac4dbb842630e44b04c79837e084c4b08901198625741b68c218e5a1c125e8c32d125a2c3c4ac4bcf870e1c1a14ac6830e1e0a547a94baf834a077a53ec3c508d631e2109c21312b1102e1e183e6842729f449e85a900ae016c5d7840b11da139c79987370426257406b8c43179e13bc1a18f28979f01d403980710cc616a44a08cdd1e2202c42048c2105ae24b40df84df065238a2109c9390e76255425d8baf0e6e2574621805b0b5229f449e840b066e305c37b89290c0a24b40218bcf1282337478880b10812108c67984431012204464a850f10861e4443280df0b6e2ecc1098108979f24a419b873712ba1cec4aa88e50126024404288a30ab21fec33e867f179e0f9c1d18b4b1126225c44c8b0518c620f437f8bb304ce391a5e7c73712ba0db41c086ff126a16e66dd888088172ebc53e893d0a26250420587b9066e257462185b9012602441f783f107460db45728b4a8b7329f449e8513128225445d7840b0f722574621893900e601c403a873b179e255422387fb0cea3d3c2dc440b94fa24f428989410ab214644948baf12720f14049809100e601c403a8663081610ac5e78b0d125a06fc197804301d20b5c57781e30bea1bbc1f783f107460db458e87c705f52bbe5778320979f29f449e8513128224e41e287370e761ba44ae89550be2310c33a87fa881729f449e851312822ebc49c83c500e601c403a840b0e6e1cec374895d12aa310c3fd853912a219d467f85f11e9e111a205ca7d127a144c4a085590a3224a45d78939161a24b40218951179e255425d84570816364a5e7c0950126180434386d8975f29f449e85a9078a016c4a68baf1eae2f3c00b84231e9213aa5e7cbd10e12024c048807300e20cdc1f78bcf07e12f4628c8f2500e225344a08559127210cc494807500e6016402b805b0cc6035c27584230032077c4a6807304061f5c77a8bd09aab0b5c6aa4f57927216a453e893d175e3c944a084330ab21c2403a80710afe162c049809100e6015c02d88ed1eae108c1ff852b19fe132c1ee8bd312620b7c19b893507020fc27abc4ed1e67374459b80d691db005c4764f2580ae016c66e85131e22371c59b8423188b005c06b4baf8e6e1cec7924a7d979a29f44a68737161a24b403a807300e21ee433187090126))))) (q (q (q (ReplayFast.packedGroup 6 0x44009800f10f925661568075803a01d24aac6a1142d254616f8af4929b08144a048a7865e229a000c2f3000124b616b892c929317f471b46a9803a054403146a78d4e020435449418e1202aa49ec0371d1924e617980aa80031c24000492d86562efa494c089187d24862008920919b233470d465d8cba311a48cc4ab1b0920ce2d08d8a8e57169478f419f84c6067a30fc5991bc116fe1528e328817128461b43c58b7e3cda0d1c1a31dd509ce0548e86842716747424095803a0044007801310dd024e00e800f002600444884091818e02ba047c01d168101d60088e0c80e727a4519847513f1016e2a88d76803b007449c40598752366a02bc2ed0dcd007653289590426252404a8093003a181c65d401d92a2007402d83c500e6016403a80570d5e3d5431681af10660bbc12c4057803a016c109894912b20f142fe85cb0dce015c038c7370e01015e049809100e601c402c8057173e06940ec883306820bbc1d0840a803b016c109894912b200741e28093012201cc02c807500320ffc532808f1eaa1cec4a88a390c621abc12c82730bfa0b9c1ad85cb03b20d041f3408f8032016c109894912b200741e2807300b201d4047895114721abc2fe86f30b960cdc58681d8811f084c4a480950126315a02dc959003a0f14395801700320ffc373873100b2016c494892d011e24643378c010c3e0bc2496c3c5179524a6039805904b209cc5c8472b92b2084c4a487311616007402b805b084224a47aa8bdd125a1704560872b0dde139c0538f32925b084c4a483c514ca172a494c7310426252419b8b37173e1bcc27185c50621083e428852a803b00741098949078a29942e4401d842625241e2801d12822564303860b0bfa2554496894d086624a453285cf039e2ea410784f7098624f427583090dcd083e109894900e601644128b7314f6083c5848950975301cc03880750aa2154c6418cfe925325641098949078a24a410989490c162f747aa420f886612ec403845710c20f144a8862d0cea083c35f4b0998d20962532c91912a124a64a885cf1233084c4a486350ca224623dcc4ff15622d2a047c21319650076109894900e601c403a89590c1617f4788892d0f72198c194894d03da01d403980710cc60b5c1098949011e18d400e8c50811f01d403980710cc624f41098949078a016453285cf002a06d44ae808f125125760218b0917ed1ee678887b91279229633d88a48f731ee45e64919803a257230fc72d070e2e4200ec01d0c3d228e3038aac857b0dcc48c40db8f8a0af2047c34300ae036c048808f00e2228a5cec32b17ed228e79f8bc7022d08e620e84ea803b084c4a48959003a228c039860b078a024c04786e70472080c1a0823c8473084c4a48093011e072c0d582389727182c40d4b618aba2d7a4b0cba9089d24d6069851c914700741098949126a005c20e89591e22228a49ac935003a084c4a485ff078a01d44b08447187217c24b0c01d12c220cc1e289591e9233724b0c213129217fc049808f03963c9a49ac961003a01cc03880751eaa2d843318935002e00641788213129225847aa807500e601c400e8b610cc624d420e801717260d5c1ae801d0126024402b83e709d60cfc06b4b93842625244b08f5500ea01cc038801d16c2198c49a841d002e015c29c84e509d633fc06b852d0a2a309a49acca3172624d41778c8c972701cc038807511ca0ea44408539159a33fc5c9871096c3084c4a48b9f083a3152472c3730dfd228e109894900ea228c275841d1066111c54748a38426252402b88a30a32138c62a80d69147084c4a485ff00ae2bf4569834501ad206e28c86b1868a1bda1f0c2ef0dcd007600e8958810b06ac0ff401d925a084c4a483c500e6021400e894d0bfa0f8421585f518f207fa1f9c90d17910f864968085003a2534109894916c224b4042801d129a084c4a485fd0a2624e440d892900860f1403980750976115c64a88650d6e19d46f185f317a2111a00ec513128224e440d8929008610cc1f9895509760f8400e43f38426252449c8513128210cc40d8929012a024c039807100ea181c39d86f30db20c9c19b867503da03a433185df05ae03964598856810b084c4a4892d01ca2bf44a6808512aa181c37b41b79562364a042c939103624a402184bb003a32546798457081232e47888940803b12ec41c886517661adc15b82b90cea239404288a30cee19e44b08e470e620072072c92d103624a4109894912722394042807300e2228c03a83270d62181c2fe86eb12aa253425d83370cc6039441c886517661adc15b82b90cea19dc33c8e47003a2582072c1ed05ae12ec02187ad17da325410e821b064233cc22b82b7036e0fcc21880e48d631ac439886f08d6301cc19b892d0d6225541e28961015624d45ce83db079e2ebc33a8677129a3cc42f94baf927212ec40d89290d6e1fec4328941192a397c7884b9d8426252449c8ab91c3a25344a086770ff51ac61098949012a024c0398075197a1cec55c86db0db21924358481b8426252428c881b12aa181c476c73b1bdd206e03a807300e2305c33185190426252449c8091011e12ec1ce834312c2047406f86f70bfa253433b86b710ca2fb416b832918590e763988dd084273d544ac821312c22ebc60a8307073a18d4383895d0c6e23b43978954873b) (ReplayFast.packedGroup 6 0x1f400c80151ef604ec02f84229f4b080400c8fd31f4a166c2e28fe1002204dc0c0852f10a2118c2104fe185da0aac7efc25103653f761df83c100213f6e6ab8a249fb302ac4e04fd78e221c3c7d686771f613f5615782a70c592b6e3f18ada9fa70064210805f08fe3f3e7e78fd1830205e42974fcf802a04ec2984fcd800226f222dc1510275080603f82010102116c1e14fcb8c163f127ddc0ab13852ec64fd8a1f1762276222dc45b040201fc00a856f149a14ac75084a5027605447dd4fc985b22b6a567c373159d3eee2738a230dd21c7a63ccc790bf1116e00c8fbb08b610827e3c9e5098627d27ddc201010201fc7dd83c29f8b02ac4de4fc395ce1c1a7e0c9b5098626ca7ddc20100fe006400a8bc30276017c2104f9d8b5e3e5e2a189de978715bc297420181020bb47ce8ea106be2f0c2cd85c50c1217ec1004bc39f3a00641d1840917861804211847f0e56292c29585511f2e06d45138fbf19aa32a47dd4f978a5618042a8872b0c1a0e8c5988f969f7f22543884f97944e1c4444a8ca9141a33542d989a7037e263a5e1cbc309463e5a7dec3351d252f0e7ce8ea106a604c41af852b08b6018c17682cf17860a0a7ddc5b314193e7e68b8a329f3b0bb40408f9f1d420d7c7c98f9d0b3617147dcc60b04013e761768f931d420d4c38383b908123e742a884a30e563e8e7188a249e4b0cec7924e3199aa355c5108a271f4638c27cec0191f3a14aa0a4ca13123e256c50e8995135a0b5c0a44fb7946615644fc4fb59f6205347d9c55913dd3ec62ac89f09f5f257c4918997142a287c1d989ae9f5b28b42ac89f49f5710cc4f94fa9886627427d3ca190866274a7d2c0190059335666a8a0c9f4722547c5cca91f15080610081b29f3f3e7c7d0c59b00ad3e7e7cb80191f3b116c2114f9b8ab227ca7ccc55913ed3e5e3958a229f2b2b347188a269f2716843734f918b6e28327c7ca251f1b150c4f14f8b8b5e2832770cee10cee084c4374f8985ce38f271ace3510d93e1e173862d0c9a297461fc38b187d3e160bb80a901f13e0e02f806107413e063a183a5074e28f27bfc1d506660c52202c5950a1e143425384049ebb00447ae4f7d85a2180c11e48c385ce230a1f9c8210faa0fca7bdcea110a214c2794c06307263ca260ac1c918293de609b852c9eef1b9c17482eb007d3dd62ca85ff03962a5258ccc63101a1adc58c844e9ee7074418a41258b2a17fc2f94123824604927b8c0f1015d216e02a885b0c8d3dbe4bd8d7314553db61b988e50fce0d2a7b5c19307dd3da602382349ecf11ac3154f65888600fa7afc01310ed3d6e7ad8f5e9ec720f42c34f61888617e27afc18109560abc7aec00f002621e27adc4ab03020abc0084f598d3a1a6c5d4479f8f3e1da27abc46b1a253d562218445001e00fa7a7c013001e00444424f4b9cba024c2f2851097cf2f9c06c805d03b509de13b82d29e93126c2234f3f85d60ba443c4f3789862f4a79ac3bd0e413ca6067830e87270e541c980629e4f33747888159090e018a52ac52d0a5604c41bbc46300c50d365f687790b223122172c2750b7d0b8e1a8834d05c60b941bb837514a93c960e4830c9bd317cc6f485f49ba71cdc6e94f218c6a2ed278fc6a113e53c7612980109e3715e43934f19888e17e2787c6a50e413bde1c2838300c53bd61c8838f00c53bae2198bd29dc71f8c67c4eab84960d8a74ec7210e460aa4255800e9d2f0d7c65c4e8d8d161a340074e879d0e168c2d288689d0f18ac31882a90d162d2200ec01d1e413a1600e8f1c9cf7007478d4009803a0022332c01d0cc9397e00e8e968b0300742c04a35803a28d2542c01d1509363600e8d8c9b7f00746df4d89803a36225b1c01d16c5361e00e8d8680230074008400f803a003a009c01d0025197e00e865e94bb007452e4b2f803a2cba333c01d0ccd2e1600e8b8495cf00745734661803a1982549c01d15252a5e00e8a96808f00740234a8b803a2a2a031c01d00c5297e00e8a5e949f00745274a63803a298a72ec01d00ea003c0098011007e17da57cc01d00262be266cc01d0ade15c466c4e37890e13aa719c01d03aa2ff42e684871e310e2e00e838a9c370a0413f83149c1b033c19a8d5a9bdf0074527862c969300740098e5c8fd3129429544af814603d214bcb49159105a621884af08ad052619481ed0b1606fc2d9884110962a8c529875b0fa23d4c2ee831d06420a5c10b82fb05fe12540b48267029233443f44de18dca17d46af8d8b855a07fa6c2c7131a8b2fac7a94d138c6218ac1548258999f03dc0c14cbd803a0044007801310bd32ee315862f0b4a32e615382589967007478787009947007439b8dbe992329ec44b8d44991b1b742ac8c4e99070d0439d8eaa98bf1284201846c98b70064233825a98af18142f94c5185de0bb44394c478d4a1c9a621c5fb0be530fe0988368987312dc208844e8d2b1a5438f4c3783c63d4a618c3bd0776198a24cc499196d30b64498a46984f0ea416f8324982f05344d44c1583f208ea5fbc2670d792f7635089a6979b11ac2234bcb85be26625e3c9bf137226044dd893311ee0eca5dfc9b9037e26025d7c41318bd2ea600e800f1cf51b8e2618bd30dc610dc21a87dd18912e7e2b98b918d3e1c7a5a0c6a10e412c262618433082612ec6488b8e95eb0abc3554a65803a)) (q (ReplayFast.packedGroup 6 0x6ca838c07d0d5e4142837c07d0d5d092635082490c592e5e16581af038e06ac5cb8282a0db18dc472506b8eb216743cd8423196a18ac298805f0d3a05ec81f50699a5a16743ac8ead0ae21c5c772862d054a024a833c6a503f617e2832c7271d1a14aa831c1d10619418616283e88fdb130c3f6505585d23e4a829d04b19693a36252885096bb32d47bd84e70ae2116a44dc66111361e6c1fd489ba0a6288c204905520660b4402f806108fe00b465a853120ae15446bc84e7002a3a34689862f0b1209042df8259010215fc28a804716ba06d411a8333179627045178a3113560ea46bb837311360d2282fc373069d2d7651889c1142216cc5ae8d76a0ab4154511505d8a1e028c6c0505b8b4a3c7431650598b4a09343185051825604d48288062a0af14ac8248530a0ab1e6c309868717c5233e10088cea0a7288c821c6890402410a828ce2700ed413e22d8312a09b27e450e8b8f13ad2f2e16b8bcaa0973dec273904982f6116a08fc3a9138500ae08f88fd0055411e1d489bca08b1a5c821c7330e4141060df89aca07f003c09d46cf8b4e06c400881ad0d2e1c8436782b0a07b404c387889718c61afc510503b866e0c3a818ce8b2062143a816c2e7205940e63038422a06f27446798974a06b093c31850338c12108a818c569175140be37382ef05da3602816c2ed03b940ae4fc89ad1aaa25ea814c6890c59409e2b5850a97870b9c5e15025849621da3a6c0ab130227144cc89b1137626d44b381ed0ab21d32800d00113f5408e25586aea04300e411a501f815632f280ec731166d406e3738d6905d601da333c7370ccd40664f484c313f13f964408acd0e1e28c2147c07f051d3f464da80e912cd3d6e1c98f7e9aeb0abc38f4bfb836601e2422c9b313d600044ce471d8e5a199a239cbed1382264c6ba8a1a884f0e4c18743cb80260d6e0088fe8851f02041e142618e6e371a100c2010796098421385bb1faa0a3c20e8fe506b611cc7fc807b0e36181c2fe86af17f618b21adc4730e3a18b41ad86e688e714b41ae8b3e851f3d6c0c082610796109c2dd8fd5108a080480384730956004c147871a9eb7401c2954bfb86b62cfa5e1c38b0625109e422842704c232d45e183cb04023f947fc855107461e6c23985310cea12ac7ad835f002618c443a871b0b12167404a8715112a2fa45b48eef1e9d2f0e13083cb055e1e6c2394a399f5e28b2422c3b904c1109e13083cb040221147e88be10a56109c23984ab002600b2239c62f06be14c2213c2af147201e2130c4271786107c7e18427178610741008fe5079616ec7ea840904c22464007887d08e60f0a38dc00f10f511ce5e18fe50796109c2dd8fd50402102420e8261123232f40078875007e00bc41687f1011e15441d1871b0e3a15ac772862d110a1b9c7f880950482096421982d504ba09bc36b801b0976113c4048807101a1f8c5b9845110760d4427f86790cf6151c0a3816514b509867ea852d08e6048409d885f027e01740a98cb90e0e18b443e826107850a3e3038bfa84c319d42398875007600f401f802f105a1fc4295846907462b2c7728689110a025400d86e708660b5425d844f1012201c64a87e31546114443283510696177c2ab855b0d6e0a3c1308cd10c7a1d925e1c3cb084e16ec7ea82011786060448c801309e93f4e0078cbb80263ffa5e1c3cb084e16ec1008c8b09e911ce239800e89eb401c5e18420884f109c7f283c307963f942138a4d002632d438e84f51976108a213c3cb055e13d42134d99942228c45178fd3143532ee0308cba978701846894427855e366465d43cb8402109c1e58bc3202f107480acf7b027221da5e1c427079616ec8038bc29fe729cc7f9852a9ff3003c2518be0922b2f8443b43cb87963fe421385c5040224547c7841d083e288c1e1807920223f2a809ca170cee2882808c393181b0bac6064e6b93a2263c50b89f31cd625d2807c2d91ed94036288850b0a2e09ca805c31508b614c2804c6ad0125400e80189c2a00f11fc1ff8420922b109c10083bb0b76245277ccef9130d3fb61c98312922b3fe448a856f1fd940164e089ab05b20d2a801c001135940064da8001133d39ae2198e6a9fff150c43f4ff980fe21447e84fcd9f9a269a7fbc0ab13892456373852d0a5602b47f9442784023f942138f7b02720d747f9852b076a0ee47fb89151acd3fde2b48f5e9fe721441ff807a884f109c7f28ff307863fdc7f283c3010215fc7fc8a229ffb211c27384af019a3fee7b2850e977f2efc4cc4ff999ba116c7bd4ff78102083a7fac3fd088d3fce1008f7b02f232d42b783bb1fd93fc624184be996b1e6c295436f8c0a0dba213c427108a00b42008bc38a620d74373491588021b9a213c201196a21147e883c3108a292c2138bc31fd9109e009800f122a109a7f7c4331e6d3fb60098fe9801e21da65ac07d108a32d4298445b814a116a7ceccd5144e1c4444a8ca9144a355c7ce4fe19aae1bfa7e9c14d145132d60168429002e2452100ccb504023f947e7c3b500213e9636b8483084532d61008fa51fca004415082a7055e3f4c2cd862d1fc221447bd8fcf02a6053c7f486e919693fae50c899113a625dc44f89f49fd30044153859b055e18b45114fe78a06111a7f2c1811fc705e42964fe1802a139c22d8f7a9fa73f4c2d28fd49fa7) (q (ReplayFast.packedGroup 6 0x104038874d0082080485285e30c0218143cd842300be01847c88f83215e1ba428c86ef07d20fac169807d03253e463cd842300be423c30290af09c61bbc7c988f89a1f22544498ca9160a3e440da8d0f0619178e02090a50e9a178c83c90390f36017c03090af0a2614ac29883fb1af215fc00a8c0901021a2c8584d6d810235b281fc2df207d41e602090a50e9a178c3cd842300be018483c4fb5821e0f9a718ca27144a28847da8e30a0f342bc289852b0a620fec6b78d790afe005483c8c08a163096431750afa0ae139a856c07900f601dc71a50ab829a26e2567cfcd159d40063cd9056959f28544e28a33145a265c56789ae9f2b28945108fe11f2a22025cbcc95172d3c0e5e589c3143a28ac4ca89ad023e07b433b8a4706522fc24bfc001135226944bf896503da19dc1968e3f87522fc45234c859fee400405589b1130226ec4df8795886632440f686770bbd1d363ca841f0082182c2fe86070b76178c1008f031f96321428c85130e9932162738b27190a14b42a880b1084a42ac71f850f20ba40c4257810f20b60a8c1a1867507ce0db45e58ff70e1a22543e580ab1302266419482fca1572c9c642852d009215fc0ba817f0e9a04761a1811ca153415c7bd8851202301fc22d4f038f2a107c020860b0bfa17142f1833720220e4c18a830d01a60b5479f8f0305d2217c43a886f10d222144388433075240fe1968f46983342045938c188bc70104100903f0bfa1e6c211802d00be423c82b86e709ce178c855503f8402010485290a9207d2f1e5e38998959f18dc56746238c461b9a81fc79b084632d402f85310ae215bc82b8d79207e139c60486a121571ba439050a98082429410085bb0b8a107c37387310e461c842b8856f215642b439886ef2152423c69385309fd73fac4d450ad89ce415c053908b05e21a8400850ab966e0cdc1c984e3062942a637487230e42422c2b8856f0d42429e007801105e1429601687958b7617143ca900700be428e84786e6a143424c4f0509fa12227e284ec5431455424e2a18a1ca11f14c41fd8c80a11340447f682e910f5409e8138d1d0952109244dca1d13f228ac63089d68083288c44d80410e0e16ec7e1839908fe344c841c63120fb06bc37340418082288a838c4a7084941964df8001135102a6054803aa0b321142a18fbaa0873ec483d4fab841e270a716cf9914612cf60bb851089eb38b44f54231a0fa1c32020c04111361714118860909ea107c82144f5913608c42dd900709ea18ac318868b07f63c72118c041113617142dd8201167a08c42ff87591f56107c2ff90439fb240448324faba00e13d4847862b20b23b3c39e83ed02ea05bc297423180822cf444d85bb040218547d5841f20861cf411881850dce38bc29685511382275450d8a31145212ec33b8b43148d38be0a78c80846338bc11883eca0cb35a443d5043964e01f483886af0e7a14b431686e702ea06bc12c82cb07d9401606884e6964f11a45934fe585860a0a5fdcf1d17f5238e23488e2990b41c422d4b3d8082226c2dd8b3d0bfe1d64642841f07263f62642d00707f6423a59ec041113616ec7d5841f190a15441c98bcb06da23644ab89c113aa28bc50d8a31145212ec33b83a91aee33b47f288951126225c31f821117d21f8c63187b50fde0d2459e86be990b14ac296846920e232127d5d007084213d431586312102017c00a908300fe1aba76ac153190138fe03f90711a7f15b42964bfb8c5a25645fd86ae990b054c8444b97942e27446f28fab089d233e29685310ade21421d3c34902ce049a020c89b0e3a0102149c9f1179225ca134c6bf04d21ada119c34f05260d2a107c5431365010611985710a5a04d403b812b1daa11fc031820111360e9c10790510c4e19d40bb81211a5a057403f85c50b7610243738723203618542128acb172e0b2c020828306da28bc51488d91236255c4e089d5143627dc25d843308b220244038b050fc6114410890050aae0e9466846c78a862672107c57100fe083a1d3c571119d0926007812f0492018a119c6c7212608cc526889b083e17142dd82010812148437382d5208641942b587171fea416c315862d20d214a41208615190a025c053800f1a7e139c124829d0a3a018c19f813f032208d40ad804106da28a451788d912ae27044ea84bb08b2202458287e31bf61bfc1a7834908f60e9c3a78e3e990b00f403c803905e209641658c84a0cb293429687271a5a116c05686a10c2a00447ad82f0a0871c8c39086a119b11b1e82182339136424c1008f7b08b6139c36382329a4f054c6934227844e0f9a119c45b0b761b9c8328c81015a15ac2b7805d02a6053c28e8ff51f0a427430a833f022e08cc1f3509d8bfe421c767909b8e2e0fb2363c89b1ef616ec10086e71902054c0a7873307da1b1c39050998022425e7ff8a64a12b27844ed8b8f138d3ba60ac8ee8a127226c2dd8f8f149a423a848c54313b5423e80384f521020042846c5bb0dcd422e4288e8d0ade1c92844cc810dcd421e0498833122141ae2318fc2927b03ac49e489b913641ac30740a3814600ea835d06b144542161998310a10704ec78e84ab0a5d420631582a90c6141fe52389b8a0fb41ec33b8d77137d41ee6bb89ba9c6b003c5328095002238d47ae50798c5e41de0408258a0eb18dc5ac5073838e) (ReplayFast.packedGroup 6 0xd5c81682830546188a43cc363053a0fa2418c5c508363bdc43c8062842f01041ff82170606005c10086070e762f0c214805f10612f0e85786ef0a62349c6bc42178606085c167c7350e01085e02083ff080206b47c7804106060ffc1fd8be10a6204c420c80631786144c374857f059e085a5e1c04107fe14c40988303002e2f0c2734be18ade0f240094bc38e763cca5b3ceed209d0ac615882c521350ac616283e704520ac2541d0670c2d24561c18879848e3f923e4c543144918a62618b8e8c4b091c79d82828c470a7c2fc435983fe4092181c04107fe10040d68a22842f127425586d6835b0fec5939081002501063148041042e0c0c0d6852b0a5a3fcc8598a8310a20d647c9827d010232d42dd8fb8835b18a40208bbb03590e461c889a68bc7285c51389d113e62884809838f99222da20d6c0410606085c669853106ae0fec31490791f260e3c2b780110792423437381a7035a00b4308839d058a0d047b443c98e5e33a21c7c0410606085c669853106ae0db483c8f930aa20e3c8468f94872327cc4968974871f085c02085e30c52334c298813107f62f842a884090c0e1834300802d144e1cec1c785691ba22f0a1c7c73b1ba2035c66e857e8607085c020820106063fcc85982ed1d550c0e669891505da0d8c0d8c1b10dcd085e314804104020c0c10b8a730a5614b452a90a5150604dc1ac827d071e188c393438f88fe40e42348041071e16947d18bfa871f11fc81c846900f2189431685bb10f1085e18186290082080483a821707220e3c38080630e521ba423f8be11fbd085e100804120ea085c2a8830306da18a420483c920d215ac85e886f110a006c43e8b6710da162c31b8a3b0b5d0f26100804120ea0f243e48be1218221e62ce90ac8f931e6c1e4c201008241d431485bb0bfa2c9c7a18b3e842f0c0c31480410c0e1e6c29883590c5e1a2410b43038c5201041008d2906061c1c1e48a730a56295403c807b049e1f2465086258d5e17f43cd43c98aa20c0c10080411a5218a443c90690ad642f4437888500362d9c3cd853115921b941b18625079132b61b0863096cf1024305886910ea12ec21981ed089e201c5518b73216921e61818201008234a443c879b17c214c4856859d159332b43184879860608040208d290c5216ec2fe8b271832401c294836505de3bbc03b857e860708040208d290c52085c3978302842f18a430380410f362f84436860d10d2180443784090bc621cc0df8ac910961d6c4208acd196a154443c870d0cea07b4194873b042e0acc7d246299446409c0208201217641d45b390330c52431a819c2010082288c85d9075213a288c1008041217641d48614b67a06608040208a2321762d9c83ac72b0a521b3a5b3cb670c53427437285290c512d9e860847f218214a4820836b049e2d9a819ca23008208046949075206611fc84e4d2985da34a283ad02720ea184a863d0c108fe430429486cf218e42fe86085290d9e2c9c7a1836b049e0954031815910f642fc7fc4f4385de0d5403c8f42a18f42f443d50c5a1861d3283ac5c50b7642ec5118041040241d486282ed04ae34e40d950c5a13a430e294904106c941d62dd90bb1446010410090c10a521b3c83a50c18a620d6431846cf85da1b3a85fc17f015d42f62b882ef027222bc7fc50bb944601041008a7314aa093c1c1836305da21ea0fbc1f7056142e6809870ca16f294c49850b5971e1b742ee50b38a5614b423f813100c541e66698914a04f010410090270eb22b7c83c82ed04ae0044858c13706d542960208a55071e1c1a83cd07900821e6c84ecbe110f541a63ac820120d21a6468e8446a0f3409c020907905da2cfa83cd027008241d659f904185de21ea813c0411ef604e47fe8876a04b129c25585f89ffb168402b4fa38b423e0c0fe80108497092c0d94f918dce0bb47354f3b844a0ac2743d041132939ae03c807b00ee4022665d09d13c92d9e1c280628d9f095c1b545e39f220104173820108122d9c2f190250d9e138c28986e90dde1e6c2118cb506221b9c5f083fb00c2069c0ed887500f221b443e807b110a359c302860d012a1c8400d84330cea18dc66546cf80823e4417384e7019a1b3c3738f930b3a21da367cf9109ce033442380410bc64094100879b196a14c43678e871cd6359a743c569084a09cc2874e6b8bc610240208f9116ce40944238201196a15443cd86cf0e563e8c3068a27178727cc5acc94f1226274450b88d112ea263c79d8e6a8d9f15441fd84e7019a211c5b382e7204e15bc37385890d9e21d4436887d10de21c444285a70866364c4108825108629ec83a8ba50036183474346cf96ce0b9c39581b10d9e0d8c5128fdb06da28345ac8a7111123f822f1c0411f220b9c2f184e317861e6c5f08ffd14ce41e443b508585ce0e047de4ffd85ce184c7fe81c910f53ff684286129787171420f8bc28bc73e4427382010082178c81280cd196a1e6c1fd9079007e01e403d8ffd0afe41a41e5507985ce3e4a812c2e721193f7e6c08d668bc701047c88201108e139c06a80cd0bc63f7c23f85311106184c81283810ef53f7e1738fde8bc7409417385bb0b8a107c6c6838b0bc5409630782e7083e3f7e1c580630bc7178c1b14f91805a01045b382e7167e3e3a7c1cfdf00211d3631590810d5d178e12790248083)))) (q (q (ReplayFast.packedGroup 6 0x24686381f7028a1c34388867507463d9c09c82ef14e642946b68f3b059a05fc048851d09c93d9e5b18f6710f629742358e8297832db45f48b5101de29fc27f46c38d9e1b0c09b8bc09e87169412b8a9105da3624316846900ba18d452a8a9f0ada06d40478f8295b711ac7418282928b0234043893f0866115a1c4c4331b250b36020879b1d062972129cdf3128907de5118a2f0aa2184c1c489ab059a270416c8adb0a5a322c295812108c611a4031812b025e2be443d868d058e094c0fb8bc1074618d47b64adb9436097456d4e27818e3dc256dc55d1356270416c8957123623642a885470a5a25147a1812115b6224a166c55114aa193c1668e270706430a1c4d0c70aa205141c4852b196a118c84d43898c2615441c489c1145e05145088a1b04ba151c2a4855f0aba255c48d88d91e861d9444a8cd117d21a0c7a9c1f31ea50e261c48a54a18f279c862c543145d0e2632783889e8715742af8549128a1d947a1870ea187093c57181c710f537ce3218df2a1831e6c27550bf91ca3eaa85ec37d0ec92f062d28f8b178200427abc0190b463d5a5e0c68d20b50a0e2d1846b080e2f046c341c7838e093414150bb808a116285ac5a308d609d2395c4630e5541ce7cb8a129c4f168c2358f8b1d8e3aaa61fc2e7187e018a61bce2720e619d461b438987120b3412781d1050542ce16b87789ecf2d8c43d85a31ecd429609c82ef14e62c5c1b5856d04aa003a5b1c5a505da2d8a2ebc681086e175a67dccfb112942761da83b715f1184e0a28612a13731ec031508d87460fa283cc00f169141d60048706928b15244a2506987160b9c820c36506c604c482048e78b46239a0f5c1eb0d063d4a827c47b0b5d411e0f6821ca083093c0315033806e00d42ee4bf988122fe40204b8184e22e0223cc68108f140c606684ea8e3740c43c241459caa051451186510b2e173c38d90330396074c8358d12a06739540a28a230ca2165c2e7903320730e5c3c250338ca2165c46f906b0c6140c613e86510b2e073c00484631a253dfe6318a3f9442379435b454b948e26fa0a2c145146111ce2a6854a828b286c2398a290cee1c6c4e08a2f12ae236472a83a9148e2254449889717d22c143f18c630fde40c410289d5028a075451185970b9e18d472f8ced0d7204fc25b82b31bf61bfc3b6836d0f8a0ccc7bf82bb0b02033c14282e9008e28fa0a2c9c1145e28a44ab88d9144626ac6fd859711ca3f2474a847b0c6a0514120862d0c621db423487bb0d5e0a14122503188e618522c0c1d50b2e16042e75027819e0c52239ca31144619242cb871b1caa11cc2e781d7039e344c2358c5910f531ee06a84ea8fcb04bc29644738e36288c3248609145e26ac4e082d906e6165c1d487e513260ca423947e58fca22541a4870f048231ea74ac37305b20d222c9c5931d2939562e080408e3739545118e5f0caa194c0988ef714aa14c4310846908d608041b48ec5076a0bb438d500b88662e3c2ee84c31a1d3fe62a189c69e773fe45394a4b9e76292a7f2c56f0d293f2e4eb843313f13ee61ae84650a653e7646f862c95c70bbc5714b1d9f362c7272aca230b2e3e7472a88e30e9a11ac7dc8fd50302004438d4fb991c61d34235852908c61b3c85f90c49cab01047ce8a231caa165c5398fb9039a29527dcc0411f5201ec03c86af0c5a093c52a4fa988d6101c31584a90e993e96296852b0262117c0314fa38082173a125c3831a72092a767c8df1d9e0762794c3351e513e765118609008231a42cb8f8b1d8e2be42e7813711be295c7ce81d9076e1b3a7cec27d039a41041b44af9801e2be2763c68d1d8d3e56205851091a7004c5d488d29f1711a4345862a926b139449a84ea9e871a0c6684f3b88ca01ea799c46500253b3e13e83668c4b18142fe86ad0c493aae00981370a6535fe25d89c69af3404c5134d0f83da2612214c5fd08512d763038428959f07b44c7483199323f12353c2a9054a17e210bc56f0ae23c3c00942019dee0d9a020c041002e0ffc2008217040214aa312c36f0c210c0e4e189d7143a27e44f484330ab20b7c79b42c1858226b2158c519108d085e383853107f61b9c1ab8eec840301041ff8401035a0c0c00b82010562085c31286a687db1cc41f68ecf0e411a9e4678d7900be10a43538b5c8c4b15c446780171af2017c1ff80190b8a423475582f0842f0ac410b855100820ffc20081ad06060804312807d10623ccc204842900be423c5678605144e411c7ce4acf944e28947ed8acf066e343c6bf4f3387fe171420d8fcb1d570cdc1c9900a9c6333547c546258aa22f0c3128bfb8ad215b4009483187fe005c20e88308bc733542f14be18a2640c25e1c4ab0d5920c629890530d4f35e437486ef1a4d0b064eb89e9132a284c453897a856301041ff853102620fec10b8551080206b41818201058215bc2b587310e42004c78786751062335415886a7020a27cc2618a17172f3ea463846a790621842158c7310e420aa420c839d0c223bdc44182b0858301041ff8401035a0b047c7462588020ff400c836f144e42e444a8409172d0b0602083ff0a6204c41fd82170aa210040d6830307fa00641008409083a0b0400984ab0ad20dbc718462385ce0e0419b8878858310041fe841d0832018c311860505821a9c312836d1f29188e12386110dce) (q (ReplayFast.packedGroup 6 0x23744e182f305be1e727cac3d300563bee87786e90e46439c38f8f95173e0abc46944fd814623e2073c0e7144d0d365b68be9069a13f418b85de84a7094c4e248a580560c8c44dca1313d2155e4fc858b1456256c48f88dd13ae104c584889b0aae156c404880710862a8c55085af18a609b44524cbb8e621c8c38f869f21b90c8e7c6832307a632ec68b4e61801e432265dc7310e461c7c1dd83bd0d3e003c0088cba984700ac3084323805607aa129d0ab137d07ae7cb80e78a861dda015c3d30c0e183402480e7165207ac4dd898d143e094c77c8fb1015600ac83d83a905be25cc44a832d17da3bea129d0a103d7039c1e98b290c1a012430381eb13b227141298ef913f610cc7fb89fb132e00ac61182df03da25f442b832d01d222ca129c3d301ce2ca47cf81eb87a6183430381eb1386275c1298ef913f210cc509858b1cc22652129c1eb07a6181c509858b07a620c4181402b81a60cf428c802a83d70f4c1298ef90c1a181c39d81eb139a26e44c589ef086637444b883a9207d07ae1e9873b04a63be430681eb130626c44e48dd112d20ea40f680e9065a2b545f783229df3144c87741eb8b160f4c39d82530c1a07ac4da85591df1402e605884e9df310cc4c08dd112ce3a9e7538ba483d70f4c39d82530c1a37448058987118225b41d484ad065a104477c87d50fb22fb44218a7b112a22742a481eaa01710cc8058963036f15640db8ad4a017162c8754b75882612b25adc413061e0c3405881b516b52d662198b7484a70f4c1298b591f5610c67fc858b0c1a10c4410884f213e16d62ac900a8863162c30685b50862427c875c4331cc32b545f5cbeb174910c6730898683d729840f58ad5130d07ae2c5903303d62e942198431127e296a5acc3d3106343b4806852c84a70f4c3038f9681cf285c51290eb144e0f4c303860d21d63e3c5068cd5106227444de89f30ab21d5405582b113e61564219898f129e244c468897516b2384c208884111022274129854916961d9444a8b6d17d213fc0f580e719a121364268b689063144c41844ad80860ea419684aca1e7005c07a50f1875226ca877c50b21db102c29550eb87a61cbc38f86970e463f94874c3bd0795439e38f8af50e45438619489aa87a70f4c5114af58fd22bd286dc0e9065a0c821e9d0db1caa00146458a4d0a5a14ac23183d30d422be409a812b21c1438e1dd8726a1c321ec03181cd1ab1434e1dd83bd15f1433e0eb85cea0fb12942374b1b96361c1a624c9f314de25d2232c9e111fe24ec62489da827701fc00b8465027614ca82dc7850a5a09f40a98062a09f1cb46df447788ee413a355c07f00fa1aaa138c27114ad3c4e789807687a7436c72a8005208a41f4870844911ce0f4c30a50218b2e433a124d05b049201e27ffc011001e3ffa2c0c3330b010f4e38f8727077a0eec1e983cf21a6023c008800f0b864082870d0e3000941f62cb808108d24384319907d04b1439622d8726a1c734747ca83bb11a5438623482749db70abc1de8cbd012a004c0088f4f001e21fc43682df09863b6a484c46912113a9600780111d4a21b286fc33303920c52213c333084d43761dd83bd14c9436e822860ea1b31a5c1dd8724a1af29cc03b4f8b8b2e3e2a86ac0111ebd116e29684eb02f2116a869c5971faa433e31690cb8346173a58bc469162d41160028733219e432c66c90450009434634b8720a19f00141de83bb15f21ccc7f250cd899e156c52150cb8e4a1a24511494b9296251449b50c98022004c43650c3937626d44d88fc1171d42764f089db18a6271a7cac56b1f0705f40bc8f950a653dc619f83ee9edb0efc5b180789ecf32d47a1c52d08b613aa0d6c5a308d606b279dc56b0e3d3c2e1e08fdd0026003c43f4e2781e200ea21cd05709d5001e00384389bd7130c65b4d4b854a06a41014cb79b8a37aa61fc13900f530de527870697470e5c186831505d20e5c3838657149e19645d180c920ae11ac7734ba38262352c61f4b1784ea29520a2c13905de389a002c005028a183a0d9c25703652b6e0aa8157061d1dde4f2814d13d11cae4fa814d13f11b0e04e80c08c271b5c65b862e800b001451844dd8c9a1caa26ac2ed06d10b36153836485070b643bb41f790862cd426e8826832b0ccc0e8823482cb0b640dc8ba3104d00163308004812315644e44005944607dc0a290c711b2246c4ab8a1b14222754517858b0eaa02444e0800513ee10cc6bb8895112632a45b68be9160a1f8c0ca8bf91e1619ac27f8df30a9224d43418a59135628f40b28fc8800b02444e0861313aa07dc5178a1b028a28442c5875512ae246c46c90c709ae14842778d77112a224c6548be9160a1f8c0ca8bf91e1637cc2a4876d0e9e1eec00289ab09d640c406a90570506118c0318a5d10f609342d282e9186d00163cb82d91f923a543bc80a1024e13540358005048906564218b051e16094a048c9d503ee28bc50d81451422162c3aa8957123623648638091112a224c6548b6d17d22c145fc8f0b15b60b344fb89350cd62e3c07789ab0d06133c2a4837d0ed21d943a38cd1032a057443d8f3b1ada29ca166ca1b028a28442c58091112a2fa46548bf915b60b34852887b0d863d9a166c2cd0d161a3457c81811ef10b360a28091143628442c5889517d232a45fc8adb1e8621ec09c8b172139) (ReplayFast.packedGroup 6 0xcbc4ae4dcb8aca3cb221bc4371b95070e01181c290f30ed443c424b85da092a7a5d04b09c938d60098e3498f3168463c4ba997523d2a706c05d1c19306e1738c1a929b0bcc4a64ea580263a92311c3b50c453cde00c8f749bc300646f042bd85b20af2793c6a11ed9065616581949af3174c6bc4f2585b2417a77dc2e91e493be61408f269dab0f543d94d898b4a3622765c73321b139ee2538fe698b7020462d465d8b2a19721abc3571da938be0b78e2e98a30b9c6284e3987fe3b2a6ebc8210ab603b46eb4abb8ca238e2550c6491f15026e04d823282cb19dc2c588010c7218ec209870f157622544498ca9192a2a847258b9502c9290e2cb86510b92290c2e546db8b2e194438d85ca897f120433641eb83d61cdc51a81ea893f1b6c24f84be9a57172469584069a2f073c0ea8b85847e08ec162820283d720c40f548a592b208f20f5c02b03d60cdc65388a5170a28744f489f9145628cc7db84c31bed2e1601581eb114a150c19b8ca713d62e144ed4bab899e2eaa0e7c1cf1cf52e164d989e11693279456a866b912a271c33b866a914b00ac55681eb914a28744f489f9098607ac5158b8514663edc6fb41eb914a07ac0158b4914492296107909f1df2345c2a1899d06e6229456a4e8f9d1e27aa77cc02b1db71cc46584e8f933a43c44b58ad517de35526f5c3430de535863ea8d5496932d2465dc5970c9217242e5900704bd326e1a286f8992318d435b4c858b2e28925e3c5970c9217242e5900703ae073c6894b498b2e19242e485cb200e074c0e58d1295bb073c54a4a43a00e240684081a30c61234e1978adc913716b418045d78b161f543ec8bed104e29ec44a84cd099e175c5a88cef14851e760da8d6083d707ac44d87310f3a32ec873479d91361e74193833706822f1c2a189df133a279448e89848f3b07ac398879c8aaf287428b8556913707ac015872f15121c8c7f286970de60c9c44d8337068243741de8c311db6003c0098cbd00221f1c5a4890110d9226e7c188d283d707ac850486785b20cac15e41eb90ce20c40f589c313d2284c51989f91f6e3e5c2c584c31b9a1c320f5c86703d51dde3bb89de90cf219c44d834106862bd65e588450a860b02371c32b0dc5226e0158aaa90cf00ac55640d9814a054406c46b18a2e1ac23cec02b0de51e56433811687a73edc826402b87a600ac0488a850dd2139c29684e502a2010452790a881231e54048871d00551e561e987950c1a024401587290e4632fc6df8af48f2b1844330802a812300ac1e9866707a620c43ca8bcb00560f4c642860d113602444f08a1f141613d44e740919796226c04889b9139a28544ef89ef07521e7244dca1913ca283c2c5889a990b1e5401583d319463f1227ac6b300e21cdc6df863519aa404c40040918b161acc03887371b7e18d44d38d79012227144fd89d909ea0b645794091990a162c40089b1139202446f54c8593b6324484e489b93ea3eb47d38f368f3b130c5ac479587a600ac1a6c7370f650c8e13f8e1b0f3a0c3209dc1ed1b0900ae1e9834d0f2a00ac72a889a80571e541e98323143a00ac50c89bb141618dc09d89a511ca222463189cf0976326a09dc323142e0d343ca8cb502751e561e983231376287c3ca860b190a00044d24c858646285c3ca8e55069a31ec0158e8e8f2b00ac1918a1d143e0d3450c89bb07a6282c31b8795134a23944408acd1df2410a3cac323069a1e5450b479d814e03621a6d0a106470f4c1a683231caa1e7444dc73108b61c8a3cec3d306462e141a683231caa3e3c3ce83d286470f4c44d8ef906460f4c1a6860b20b1226e1e9834d0c160c8c0158c84869b0f4c44d8ef906993b8e02084e4869b0f4c44d834d0e621c8c1de8f66869b00ac1a68a2b1426275c51989f9176310cc6488b54869b0c8c5e5802b04a62ec450789cd142a27bc44183a919220d3436e8b6897632f2c2c58ee30c6e0534470895f135e27ec4ec88e50866221c5b68be90ef22da45d884cd099e19e453f8a430ab613fa771ca2d13523eb41b98d77114b14b444981211dc5226e015889b114a3bec1e9489b80560f4c418889a869b10cc4a3890b119241fc44a8c4d0699226e44d81eb83d6345a7e3c3291239039e51280e714193e5e51586771465220e50786771429178e03f906e86470f4c19b85e3064639541e9857b20621394275852d08b63d0c3748519110601dc2cc86e7060e0faa7cac7fb13e515ee2cd857a9d1f395472f8c228bc70c8c1e985e3196a139422d86e90e4504ee6b48f9518f640c409d80771e85178e1e9832300561e5477c85e28f2b32d41e98ef9005631ec09d90310f2904ee473813b08911e566b490ac86470f4c3ca8323170b32ec51243239f1e1e5419183d31caa1e763988b850e461c7c47383bd07761a7c7ff47959f1e0f4c191860b00563a3c3ce8a2b13f2275c4ca879514653a3e2cb90ef1916406c37385171eee1304288479d864600ac1e98e551846170c72f86530c161e7451684f513f627644cb84bb066e0e4c7478315019e25f23cec79d0cee395461186351ff23e5c3fd89b49f2f18d476f4c238b2e173c7d481d7039e344c2348c2318b201e2611c6af204119ae5f48b6d13b61564335479d937e27d47e389d307522d62191c8a5064627a461189d7040a284c2c5802b14563e545198677123e))) (q (ReplayFast.packedGroup 6 0xe04187893d0f912f1e2ac90b8927b0e041738ad120821aa41db83b50cd6236e234853083cf079c39d86071961079e0f389e30cce1f240f3c667000e079c38dc73107721b6c35a88db0e363f4c53241e7800e2f1c4f088bd127604144ce89e5130a27ac687867706520b5c5dc8c31112a0ec41d78bed17d224c40f3893d0bbd2f1e3338bc7214130c65f88f6c97bb04c472f4bc78a86130c3338a331f6e37da26ec72f17890e2e17385a504ae2f1c7c3868b002204dc1b484dd07152f1e34682551f0d1c6e36d80111fba1c6a181c30313c12a1e5438672971311ac60c4b5580be01743374b4980ba075c54b4ad18b2e194c2318c189567182c19d8e329543173c02085ca92ab347c12d492d886635ca457c40908a91dde303820e8d6b15c41e087228b6b068410143c987921cbc7f285b51db23dd2145c28b0d6a28f40b185868ecf0f0438d46db8db60bbc09c88ae8e3704dc367807d0ae2435c371c46b1d551b6e35082551e4e168c2edc46b0c6516d61df8f0a89ef1c4438683a30cea2d8a21ac72b13dd0c0e3bb89ea8017162c5ee4007800e002c4f38a1b135610d42c4858b1422288c18190c4886b002c21a8a31138238b44fb89e70986238a21ac00b1bae431a218c73308623f9466c90d321a110c639987231fca434a181c6510e363e8c36d420f8b2e2b42005c00700162d5485080070606002c5aa81eb0aa2162c21a820f13f2284c51284371f81083e003800b09ee083c21a85430862276a27bc00700160c0c2c584f7114626e227bc00700160c0c21a858b0dba228c27b455781d2358a27bc9ef142a0ea45ac89cc886f181c5e3443596aa07ac2b785710dc50c0e0058b5500e726742a189ac801707ac2a8807313c227c4261800b143e26ec6e6907a80e72e241a68fab069a155c18181eb0aa216d44fc89e911ba256c5198f9709861c3421b889516da2fa4039843509ed16d61a6909f0aae0c0c2a18431969227aa181c34d1f5610c42ab834d0a860c0c51944318aae0d340f589eb0b6a15fc4f581eb0aa243c4388889516da42540f5843113be2a844f1443193d215444f590f10e2222545f48bed05be276c21887671a1e0c9427985dc8b6b276c39d83370aa206040ba83ef21e20b44388889516da2fa42da89c68aaf0d340f585510ade15c4398892d12aa0cdc398901d1b7a2e5c39884c30aae34442a190dd132a41344eb872103da2094219867514f6176a2abc4c30a86284c2ab828312f524b60f585710ade15444968ab31fae3d3c7c584c317bb0b7c7754b8983d615444cc899f133a130c78f89a917ba2e244d74bdd83d615bc2b887311862198c5ee87209e3f3c7c055860d0ecd3c7e2b785711fae198a757c2e900f110d621a8a7f0bb1238e6e68d7685070b7c75740918c6a1b4a003c0071436279c04882830b12162c5088a231e3e4314328866111c641ac3a64f1f94221c748624283800e0a0a3c4c78914293bb68598894971319dc386889517961de2003c091000e2d548508b551f56427c36e8b890b163bb478f85510a863f0636e8a331bef37dc5154f1f8aa227ac4f286770e1a22545b690949ddb198417990730c0e1d9c0554e8f97b635523b3c73b06820b44405857f03021d9a65bc1a30c592e262b785710dc62d563338ca319a925564de8b4119791b8e398866b07761c843508f8e8cd7003c009909889eb1b64264cb890da5001e00389e1212612366518a16801715bc2b880950e620eec4aa8720800f02442a886e3001619ac4da89fb1182240c4ed89f50cee1c3465b8895112e13242638ca917d2318c84889f90cce01c44f7863509ea2d345aa86b718561234003466b8cd63eac36bcca3137919ae33584c300161b8c2a882d90dae328c3bc8827112a208431485512172276236bc5510dad19ae00586e30aa227944f586770cd61c32005c6e30ade15c46de87310aa2002c5cbcf4f07763c7a005c73109863a3c333800b1dda328c39883bb0e4219d45cb4eed801e004c0088f8b161221b2747c4c30e62150c86e87210cea31c421989d696830eec5a04c098a6230247764dbd8e623dd41dd87210d42278a371c5510dc63f048618dbd10412ace2b785711fae32f2371c2f30cc215443718ab3213e1b5e16c85430dad2ace1a1873b125a02ac168860d101615fc0c08ab2925b15bc2b88fd71ee91b8e17986610aa224b4747909f05b2150c46e895b123e28cc4bd811f0dc53a3e74789da925b15442b785711fae3d3c77e8f75125a0dcc3308a649faf0eec7eb4f75801e004c7ba4fd78e5e43427c5c00f0026004443a400b941e274c20986290016208278fcf1f0e413dd6008887e8017210c00546d79fde275a13cc2790dad385e00b801905e13716266843517a502460f589e7143602446e2858b14463dd48624dc583d60a0e4f3828313812ace0c783ee850727dc2618a1b12ae23642a18a2f050621047c58dc5109e3f5c38e8a111c2e2aca7ebca311c5a19dc65b4e17953e385a6ebd04f14452ace261891b12ae20846eb8ab31fae28f254fc63b03822a7a7ebc67b03e617627c5c543145e19845144f83945e3dd65218a109edb1c247eb4e0d872a38326bcc6b31af13cee34c8f3b0b3a3ab45a3871f0aea024c15386331faa12040478c5f0bf138ae68c8e2a9a5716646954465917a1192796d05309c933f60128cfc92bb) (q (ReplayFast.packedGroup 6 0x1a743354ae381222b46539821283fb17cc0fe81a921623972547c5f512b217c2469c605088e2a3c4694acf894a12842f84ac98be612a42fa48d3888e00f42fa43dd88660f720e1c1c312f522de22f8488914b07b40f3474d859a2b8c17680788d8f0bbc5b2466783da19dc0f3465b95ca1c42309c27f03bd094600c8e0e848f29cc12882471f4a01e2256c34120c110de023823e886b04ec2e4848100c507ae21a89f0838725cc4bb814d12e104ee2e6827f0b91039e1a28d4e81230244038856b194207aa06ec3b90e45032639d834119060b44306851709ea011c45240718192024406e80710e760f4c6e3813b144e278c50b8a0d12ea274420989bd095a263a038c0c9012203740f5856d0276039c39b80710e0a0e6425f8c08827703243338f8e8193328c04880dd03d615b42b4843702761cec1e98dc715ea0cdc6b48aad1932140c0b280c90dca0bac03c846b11ce42042438b5c8193359406488f882cb05947ba40c98d1a0b2403c80c914ba363c30982a707dd059665e8f8b1eba41e477e809516ea398209dcca3086e03740f58551060605946b4865b0386150c50e8a33132a284c7cb811f0275196e37282eb116e42b20e1c20505e6154437385890a86287451989c3123e284c51589d71f2e047c11888e31002361444a863b03e232a40e1865a82cb10dc65180dd02ca175e4d289af135a305c4d141658606150c50e8a331386284c51589d7023e059221bc0dd0bae0f4c21b86071975175e04885970dce328c06e81eb0ada15a43639059066e35a4175874d1caa308c72f85c3072a0c5482b846b00f20f0c2eb474d812203740f58ca30b2e1b9c363905905d635a419b85690dee140c469807908d6239c3a6841b0b8e0e4c82b83148d8f328c16a859701ba07ac2a880910682353c3058517008e119456482c5047a08fc0f182a5055a06d43168635159e2b447d583730d8d2b4637f888711021f2c566823113d625f44d780bb06012b3e50e8a33135a25ec7cb811f0656079a564c56d0ad2429a45bc46b1712423c02f805d0ce51cae15686328c47104c4f140dd8f9203747c7440b91a2244c4a78a5a852f2324485894714b509de56785dc807700fc01d851081bb0374048827708161cec45b872b0c460a5a49ecfdf0a2e141214bc6b51b8e21fc434887510da21bc438850503da0cb42098043166206d414b46238ada15a485283b5001d141643f886910ea21b4438871b10e5102e3e4827701220c0c45b85690ada1ad449e42778122188c59f88b70ada2b241a184c101ba1414377850f081609da564c0911f42188c59f82ef116e15b42b482e705aa037456483a3076a3d7483c80130cc6025419481ed00363b840f34ac981223e843118ad1167e0bbc45b856d0ad23bdc2cb80dd0a0a175c03c846b04ed175e3578013199a3f7c37483e88a0b2cfc17385971f42383c803827681bb1f2406e8b8d07a6039c2eb88b681bb02443e48341116e15a42b683d30bae039c6a7860b1f42145c2828503008e2e140e98ac910ee0bbc09c800f059a02bc1c280dc950f26b416b8a8695932fec1da8bfb1a560b1420d823d1dee018c152813106cd2a1e4d68b9d12f5175e04883d30ada15a43e481050d6a175c49ece35076a095485290ad0b4611ac52b86330c6a19d48508543142628ac4eb858b1001175e04886b506821f2459f8d4f0c16175c177851715a2011c77b8b8503a6018c09888d3076a09541b348d38ada15a45fd9096916f20c4048465b943a196c50948a78c1a1ac2166c2cd06d11cae2d1846b17f61a3445b471b85ae229a160c9e912f60b044d68a13132a275c37088d28d9703c428742c7858e08f235ac2ed1cd9188e2cb87770c92401c56485308baf344430686b1008e165c3bb8649167e401c76382ed0c56080c365823c88cb182c19d8d1681cf039c50b43ed9efe225a13ec27d03c10f261408a8684ef165c60c8bdd0a610246003809104ee1cc41dc87230d6a15bc5cb4277812209dc330909e84ef024413b89ef13f627c46e9872a84ef0244333909e83cf2fc43874091800e079c13b809105ce2cc41c083c9077213745c08362879309dc33090a10122001c17383811662079c1e4810513be26144f58b810b160d8c1d18b4b138e22542198be917490f262618091066e001c173838104ee079c33085431426275c2c58b5a812309dc330873b000e02441e48fd71fca1ad42a18a64812309dc33090a104ee079c3308007012204144ce89df13d226144f582d70ab20ca42c588ff127622f44e38dc508661d542eb8ba508ca213c53d83b11086225c2a4889d08f22ee2048c27703ce198400383470a8602421e9c73b19bd0246261873b14263edc2c589d707a6104c41081491852210c168860d0cea02442d74277800e1c6c5988381066e0fb439883b9194e188c1f4822f04ed1c6e0f380070e360fb43c5893d068e278449d88ff020a26744ef89e513d20ecc4c2493d8e620ee43918551142e1cc41dc87210cea335461489d08f171cc43c543ed83ce0fb400387c98e6e1e2a38dc00719461c6c0f38ca307db0c0c2a181e7060628745098fb714562c244eb41e783ce228c0f38337000e0b9c1c0830f1662075c5c687c90e6240741dc83ed022638ea3e4c1e7066e001c1738381061e2cc40eb8667127a278c333800703ce2cc40eb833705ce) (ReplayFast.packedGroup 6 0x167c48a86e7053e14c41ab83e692232e1c7f446e394ce1a642ce86b50db60bbc5b48911170e1b8a5f8c56f0ae224f25f3c0cd04252f767f1872697ab100c6af4b9d8e5e373a5cbc68f15112e4662e8b8d91fa084a5c3c56f0ae2004a5b4c56f0d3e11a458b85330b4630fa568c58b05ae2e940df900a919f005c00c82f11ac9221606384e890eb221c5828b6d07e6364a439c637176521c62c58b9890df1e6c31787e98f360f1431947578a323af2363c3c5008112b646784ea81af1cc454580d719ca169c009800f00ea0044256803f1dc9169e2b78b44895b1cc406b8ce515160f2a151c8430976319206bc7310fd221bc06b858910e2169c545839d0e62003c1dd8b41095a1c8c3908e9d17aa15ac15186c70eae2bec5e58a1713a227cc4c780e512e91d5e72a875716d121be39887e910de035c43885a715160e7439890d5077612b4390867510e601e42cd861110e921ce06b8731073a2a2c2d3886f21aa0eec39082a30cea12b4438859910e621d657d8ad090e31cc43c58a8490df035c2c485a715160e743988dbf0b2e16942d18d37168221f4436803f0fe200bc416807b10e221bc31b8be11e9e221438f87210aa20ee442f887515c710cc5cc8d930cf619e44108b6d160a20e46fd8e46910b169c69b85a30b4a165c43687311b7e21f431b807b1682162433a8a8b007e2f847a78b9910e9035e5458731110a035c00887e98ade1fa438f40d78e622a2c4428ae30dce0bb454281a505d200542d3839d07761c8425686750546035c5b48ad10b9617345aa908b211d035e77480d695c72d04008856f172122163738885015a3a843988a8b110a1b9c0568ae305de2a140538c590b4e0e7400783bb0e4212b433a8b6915a23dec7074b6989d6395458ac66900812b8e5a0800f0ade2c52442ca4b0dce169c545873115c636fc5a08013012a2994777801b110a2e1c03a803910d22c2c7308ea50b163e2c25d8b690cea1c841dc82f11b060654231879b21352da66858b68970f0e7477e80131dde221407482d5065a07b419087db10263e2c572c0e508661b745cd4ae395160e745718f5f095b0d0439883bb095a0b1439183ef02ae363a571c6e70b4e2a2c1ce87311ebe0eec03c87210cea0a8c4398afb05e21e2c568841d1c1d2b4666a8a0d1fb6263c50b8bf5134e213c4218c0690e7184472a84eb0eaf139477486ef1ed5169e545839d0e623f947eb83d3002241e4009800f1f163bf401f8be1110a0d6c04a84330b4e1b9c16a87570c0e21b42c580e5886607b419680e901ca2e923abcaad05e221cc0f68ca10aa21f5a2d3cfd706b62b442d3435b8c020d6a2d3c589001e004c00880950b4e10cc4518ba510e607b4196875695a316247eb859d165202542a884331d4d2a2e39885711e0d255634e8f0c92131a6c484493d888e2a3a210ca951c1e07640308420922b2b3c2018a8e88530244214804090ef2f9c47c466b8d3a18ca312c03f007a01e45b285f70b3a1ab210bc057042e15c4650435b8d1e397210bc05701221cc41dc8ca11e1e085c756856f06b514a600c8011088e1a9441943bf80ea00fc1accee510ed07f62d082ed00223f7435281fc81930efc62340578122015c2ce891480af02441ac80c900ae15b429443d180fa01dc17783d08a531cec3008bdf16750326048805706b218043a680c9170e0042064c09106b2180439d80570e9a2a3c2bf85031572032422183d9155a18944aa893c86b3015c1ac8181026e2454367856d0dce0bbc6b383c988d60fea1acc9151946015c04885290bfa0f241ac8a8b00210d660488057122a328c29485fd079219ac65185fd079218141ac45298e9a2a3c294857e92ab0aa4363474d894e12ac2f84429890e10a2294c503088640ba1e4cadf0d3a0954319852908d60f243a647958afe3d9454746258afe3d5454743d192aa0daa14fc2a3053e17ca154c2a5055217ca1e3c9a313de35544b8424793f626bc6aa897c81f3093c327862c80af0244568809100ae18041238ae3002a0064176862500fe1a445958ac90be207e40d081a91e92012407c8b310e761b641e883cd078e1be41b487950a352b8e04880570c0218943488acf0be214cc2208c3e8c4b015c12380910c020edc1ec40578122015c312859f0b4229cc03d462580ae18943e480911f1e2a2e234869b15211896123805707c21b9c7dc807a80af2b8c1238057076e3f3a02bc24701220edc1da90090122015c29681370272322c01d8ae487b32a3c0478a8b0be5015e57182470122015c1f08b5d0dce0d742998ca31cd6100c31282af055617e2123c091048e180453983d916ea2cac7fe8b8c87b3091c53980910c02084c1ec8691159217c4220849b00f634e439d86d907ae1bca1ecca730122180439d8b8d05da2e1c008813706ca1bcc1a183d9199d2e3653980910c022d725b2c03d007e17d25aec52b0a5a04dc5478403007d091e048824714e62d745b2852c948b11045224b5d8426024257ac7371619091e0488ae3048e2d7448ac7c91f1d091e53980910a5614b409b8b8d20123e4412387c91f4a100c1c18b5b15ea0d8c2fe902d0cd224525c6c52d026e1f24539809119162b925c4c013002200ea5bac59f0b4200ea5b2c6e705da3d948064b5d94e61a6c6458b6300f52d6e2fa85f1055a1ab257ac60503f617d2572c447210e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x60a0d7c0070c6606bc6c18cb9010201f478d487b8aaa26da138c2711ead214600380051caa3c4404847e582c6223a352c007144d169e35189e68ae3193c5ab86d28adf075c2e544a18bfe2ff21abc6a50e3d0aae2ca8f768077063c7b8400780760aac0038091195e001c5458356884b100c2234357884a001c01d809106ae0aac5a283ca884b1cc40034249894214aa003c007149a15bc8278249000e0aac54085708493001c39685a6800f001c3f282ab06ae1d9c21282ab06ae001c3f282490ecd1f96155800706ae1d9c7f1856f0556321a3b3c00f1711001e01d800713ce413c86244739bf611ca3a5c67b1ea506a60d481fe84930ef46964007800e150c1244727824e0d3a371c5a111f1001e512803b0dc60aac003872d01b91b8e1ab82ab0e5a1c8c5a290e88db700dc0198c3d12051a8e4ea8413142110c62158bae86af0aac1ab84308cf3165462145718e5a439a2b7c03b1f1d15ae54b81d300c5156e2ad8ed2834f069c0ef43598b3a1f946f742ab807615bc2b882ab170e01d40078011007e15ac1ac80908c9717f42ca8a8e8ad70aac66c445b9dca0f2a1dfc00f00220efa155c03b08b6024421882ab0e623ab2256c59d0c0a2552155c03b01221674350856f0ad60aac1538ee5179a18ca22dc431209e28bc01d874a886300ec51180910e6233920abc3e907de3bdc1c9828102ae0e8220bc2df17a5092601d89e2827735fc4f24135925e31d449540ff814e1d2206bc5950dcd024e04989ba8193167c2d080788077035c21880d708b600ec064802b152603fc1248c8b0a5614b4231812b026a018c72f813b10f5092601d80d7143628442c580ff00fe275451484bb08b627040648a930a56109465a89f7126a10cc4d582d9049219d430d8b9918a618dc4278855145e2cd455a84eb0e0e113c058836d113509260648bdc81ff2a4c5268a93095a035c4ea8a29097600ec50d8af9082e27dc224843311d200ec064845b00562a4c06b8af90d42340c07f8a2f0b2e27044ea852d1e860924204864b0c6a113c4d58c9711c912b6256845b9526035c36d845b0ece2be2325c5970492397c2e3812f1d5e2d9a294cc8b0a5614b4231812b14ba4142256c0c91ecd120e0eb8d5888b71a7c2348a9116d11096645852d084a05dc565441795261a841dd8d1c86af1a8487140ff9e8632d420f905b157503262b7803b01ae336407f8a29208a032207fc0d713aa12ec01d8a1b1526336436d89c10ad627dc2198285209e28bc4ab891b11b2154426b8357089e03fc204893513550d5e4048807101a2c145b984511076084427f867911ea161a07fc2d9053a12ec2a485470866113c22b8357110e22044458b6d08a220f427f867901fd0d5e6fd88e50ed218dc3fc8416853b16446e240ff8b0e058407f892883fb1e6c211862f09060a7436a41cd8596353209dc59b039a172a08ac0d30629032634b8733059213d2049c9a506e6287201dc093007603242b581151a5a1674526852d08b605e472a83d881931a642ce856b01922c5c53b8ba880770454049856b02761a8c352803b0b2a1b9c295852d1d1a24440568f431eca2cf201dc5950dce15ac7d082ef05ce3d9401d8511083a004c079845282770454049813b1a3a1654373856b0a5614b447e845b02f202b45d48e5506ad045608a80930ad614ac296879b1e863c540bb8b7515da1434221803f0a2a1b9c1748452822b024c08a856b02761a8c5398b750a5a2d7409b81fc827715ac6634115812615ac295852d0f36045409d85e7167a3d9a09dc56b21c904562b5852d0a56032453981371e6600ec00886a3198d024e04981150dc604ec6968c8b0d321674526845b088e39542f8413b822a299c34c859d0dc615bc2b8813b1aa6111c8438e55014e13aa049c1150dc6024c65a845b1a59024e08a86990b3a024c256856f0ae204542ce869901261b8c06b852915062a3a294c44707fa30242724115822a3314294864b0e4e045429584358b2a2b3c42885c916aa10d251ac59f0b4201da393c64b1caa165437381150dc6035c295852d015a116c7a187271222305c03b49118032069483e84810b9d23f6295808100fa21447a1464b822a331408a852b0f36035c37189350a52192c33a90e48c973f6c4ea8a29145e27044d584bb06e61dca294c1150e5a28d208ac1150ade15c42948911095b1ccc6724115895a045409dc56f0ae214a42ca813b083a2fc208ac4ad01ae15bc2b885290dc6192c2cf844717ea1a9403c8f050bee023c0fd81152152139c28e88fd14422844517899313823f1c4d548fd866a23f25fac5710ade3fa2325c4ad0ae215bc3718bf1151e24541fe8438895b15bc2b88529122215bc2b885290dc6035c256859f0b2a1b1c79680790c9613aa256c6a50ade15c429486e301ae2fd43738c17088e12b48434bf58dc6306406b856f0c2e19a4833804117ea111a60cc56f0ae214a437180d71e961b9c60490670c2e305c3a484ad814e02b42564c17802e107449a82f0981339ec1fe8bf5880610e2371c6e31525024e2b7857101250e0e2cf8a4500250b0e1c182c307cd2a4e06b8a22949727445d98a208b9b165420e8fa10dce0bbc5b24357959e1684525413b8ae215bc06b8595027617345f88a8f126a07645c38a9303f6049208ac0d70ae213ac272851d022a044c0638cd900f2) (ReplayFast.packedGroup 6 0x2de40a790df164a0bac3a484671b05217e2ff86030666386c41fce370ce520be199818d1c6e2a0223ec60305a211f4343859d0daa37742f8447d8d0e167432686d508fa18aa416c12b0a611fc61a185170df116d63068519008e16d411e47958c0237aa3b3c9e70a7a2812349c6930d2200ba331c4690ad214aa172c59d0d221ccc63e8e29094640941728a8c8c97167473c44018802006403084871a2518963cd852b07f615e459384871211170e82b8f890a61164e66d8ab119c115d62b08b7119b514162df863288e315d42b9802e88b714ac1fd8794879700cc01a893085331c3414c8710877f1814000438d8c16329a1adc4cb15e50a2e19b8ae08317121c27240958e6e02520b5c0d5149d059627284e7090e1aa204ac38d0e0901d633285c3204d016e3988b41173e00fe784800e807305ac2c98e450ee900be0078af8803733042ef401399c215846fe401189961584627400f9f16016c7a78011001e004c01c801b005e025401f8c8d1eb900fe008800f002600e400d802f012a12ec02d85791e9e001c67f8e9f104a318c492887d0e5232fc3808675192100be008800f0026016c01788690426234a017c011001e004c01f8075005e116c7ae402f82ca010c008800f002600e400d803f0c9621b425d805b1e9e20b43f8802f0ab23b840c5828b19e610445dc88971132318c41e82690d7e051c2c382b708e10a2e2ac84bb100e203464a8acd10762194389814704d22a6435f86b714b20a2a0c5cdcb100e39a20b2c0110026003c01c801b007e192c43684bb00b63d3c41687f103163d742ac8ee102ca01b46e5842f106a21844038c39028e393c1348db682cb016c7a7855902c9062e00983be82cb0044009800f02ca00fc325803900363b843868011001e004c01c801b10da12ec02d8f4f105a1fc40178895112e22645b68c63107a09a454c86b7028e062c752874f19c220bc2a741658022003c0098039003600fc325886d0976016c7a7882d0fe200bc26184130a6a20fc0038f5d0ab23b84626870d112a225c44c8c9516da318c41e854119e6062c23a405b8022003c0098039003600fc03a8eef10fe059428b8f8b1dfa12ec1ad86250cc6192c302886d0a0a41e4209887719e60f2c17388071dca1d9c42f8acd00b63d72331c011001e004c777866310fd18960088013001e3bbc43f86250cc702445eb4625801e00440098039007e01d431285f70d3243521adc1650dde145c007801100263bbc1a083370a0a10842cb90d482cb004c00780111b0100e60088013001e1cec0b2800719fe299401c8f4f1c3a2ba444f40399f1605945328aad0cc60d6c04a807500260044007803915d641e439d8ae51bd63bf2532c07500260044007803915d641e40b2835b012a07b40038cff0c0e3e2c4368a651e9e10cc5c1cb5110aa204c74f4a6582ca004c008800f000e33fc5748eef113f299429e887e82cb01d40098011001e00e457590790e76227c331833718122e0c3038f8b10da331c7a78c031dde05946288876998f02542c581ed1eba004c008800f08662d4442a88131e8a20fc0488dd11dfa03943708b9a970701d40098011001e00e4575889f155a198a575c60d15d5227e7ae8b83113e015c67f80110026003c29a887e997b18042264ae583da0ca416b80e915ca29fe5ed8930913f3e2c39d8dd11dfa003c00880131dde3d3c83c803f0ab2227c53f809497070bcc80f4a7f8c0211341e545db9eb2176a33dc42b1b2516d62da823e899303ac53f85df0bba19ec712429f97060a7c34984c88a1314240bf8a8e97e30ba42608f6517e132ee2ca8de315a3362c2fa420d8e7614641a18dc7041a1be464189fb13b2287c303899708662b4450a4cb99286001c4af4cb198b215ec7218d80995f144c78884e717322dac257856d0a1532865b3892c991b19dc646884c92931fdc75a42239bc6110c2ca85fd129206841118420992f31044b84c87946615545034c658aaa280251ac5a1146a032403d8e5c988f36445194c439a7627e261fc791021530f62158f46986315645a58ab10b09305e0ff85f69523305c54889da985334f44f64c2393ae104c5094c198a7a278a60bca911a0d2e0e14f8b82981318045564b6b97322dac03f84ae97eb28cc7cb870c97e305fc2854b2d8a262cb25e6c73717992e1e287850b02fe2e1a5d4c51317512e265c48b9897bb418c0314b998a262e625e6c5131c3a1d5c3028ba989ca2e245ccce7715352e262898b8700fe05fc5b58e8a970f12bc2734b75953641c428748858a3222125b4c6391ea12d9e4038b731d3d2d760d08de896af06fc31b87f68f3310ac6f1418b8976051c2c381611252062c3cc8a590c760ad43604b3d896a382258bc53513d12bb64e289b5133234944b3446f959e11ba395c5bf0e552b2e0bf8578952f08f411d82cb03bd2a4e3728406818b031477345798af2001c2bf4005800e0012548c4c5098627b2545c1fb058a08f2541c08100fa0b1411e808f07cd2a061c98f7300c507ae0f589fa94ef06d448085890b65293606a83371b2a08e479f4911985e13ea381c3970e6e1c0a47ec345001923d61a0800d012123a6173830f1d0a035413f80629197065c144826503ea232c15d489b800e26da447c79b215d1c660d586e5159217cc34e861b07f6004215ec9c1057a26aa38bc7170e32)) (q (ReplayFast.packedGroup 6 0x272c4c4896f01ca27fa574ccd5104d2b7626583dc95b726f44c789cd12e92a2671888948e6b2fb47df40af815e01da167c2cf165e1cd45bf4697805e15e434b8a8895a327c42b089fe957339bc4fe4a818e6236ea539c723077a00ba17bc2f709c129ae56885f090fb0ba443e43398672409a532c99f1b5e156400389ae939b03a41968bc917b637b20d5c1ab1f250aae22182aa92b300642cd8adc926b182c5de492585d22426175807691d31ca4355c7230e421aac469c4ab0af1227e39b8b0a90ff2f6c620487d85ce0bac68983ff00ed0b4e2cb86491be10a861f583f105420b4a43bc59712023bd43c2486d8c0a1ac2278cc1d0e1910b61778076833700642d08de88207222c41e897d13b228b425d832b12fa32545f687cb138a0dcc16c82f312be248c4708aa705fa39f405884eb081211642278103085a10bc2c384f10ef2091c0cd8f808f13271449c85970f1221a62e485cb083e10740e981cb00c601dc06584e68f13271416c85a90c6a1e2472f8a3306e6239444387cb09ce02c406882fd065625f242fc2f3142a0d0441fc5970d6a2cfc70782ef083a01da128cac90bea37a47fa8250905f1a2c346802e8fd317f45ef8ab8881f1d0c2078a5889030b7c7018d9a88db18b4319848108d91d2638f872119d20604017411b8a320cf4069811a8ce311143a68e8a8cdb146475c45ef92423c422f5c9d313ae27340a689ce8b2319dc778457594d63b122a5c0cb00ed147e6458a7300ed14265fa8a1c83272b6c0c944d584ae135225fc5911c29119e1de83bb005d101e28785090a15075e2e585c903ae107c03141db84fe076a1e1c59d0d32141477243598a9628b2191c59d01021a6c644423b8b3a120462f883e845f08bc77d823b00f200f459e423b8c0a2bec39884ad0b3a00f402b8c590dce01dc1e48406845f167403c803d072a0e4c1c0848121462cf2112ca150aaa27f20cacd6500ed05de1db8362819f17c411285f8818b0edc017407986660e5c03c80c5032a195c52786590322033c794831521be0b9c175807704761cb40ad817707ce3a5c0bc83c3027a11ac3354177858a08bc116840702ee045a11dc3f107d60b14117822d1d86101a062c6e50b3e16840628b7881b317cc56486ac80f31ecc03c803d0666036428f823b0646005400b82eb16f21b9c2f2905c86470e5c199832306b20c340e48ffa86b30ba47fd4323872e0ccc07a817d02e20f9c1178bf1061908ee03c803d1b5a036439c872d00f20ccc11d8ba3144508ee2ff827f0392089411d852b097e11ac310861b06b23b7211dcd6d14461674373902505d600bc1e4807681b31ce43968397066608ec1918d5d01b21b9417582351eca2d6c03f874d18fd03661cb83331aba1ce403c803d16f20c3406b80d904fe306c25f90571b590c8e2ce86e7064601e401e833306122e8c6d644278302335a191c59d12aa293c1cb8333062a0c3c86f82e705d63b747b284070bea0634110882e84771cb403c8397066608ec2ce8a4f12aa0c8c18790df05ce0bac76e8407031a056c09585ee864701e411d872d06660c8c1738309174617ba203c59d005e2454751432394ce08ee11d87390e5a01e41cb803d06660c8c20385951c65101e62a86e505ce101c7fa8b5a880f1b94567874d0a5617ba191ccf7064619b211dc657032908d637282e905d639aa0caca2300f318140d1403d866600f403d8487090240c403c8397061a072403b859f080e13947b28195126a068e39b8afa832b0ccc1cb8e930c0a14720b9c4cb0ae905ae30182d1046d01e603c803d00f6121c62a8333084e034c185804702d6180c75b416b94ce19a203cc03d06660c3c18680cd039205ac03bc07700f105ae01e859f0dcd053e44a8ad480f70ccc6ca839317b900f619986e505d20bac01e8b65034601ec0a7841d090e19c454080d306121fa20a7c07b007a068c1998c550cd20b4427580d3061210da03dc03d03460bac17486e516ca0ccc3308eb100f6315467b816b0cda2a0413f80d3029d05ae2408172829f08ec336407b866610742438cf70cda2a0413f80d30fd100f617383330c0618142ff803d090e395c03d814f19ee2a0485480d309c630045c385ee829f05ac0a7407b8bfe121c21186030cd23bfc490814f0bd2034c0238194807b17fc302860305d60ba4372803d00c2120427580d30612011c0b98669046a2a4c80d807980f601e401742358bfe180c33483330bd6179c11a82c51e0105ce17582e90dca1d242038f65126900f63028a230726181430182eb05d20ccc0a780d501a6293c0318047059606540fd85eb007a2a4c233802f02e61cf41de8d2d1b1e0f9a0b9c3f102e6055a2f7ca3112f228144e089f70ac2132c6978d768347053c18482e901aa293c06980cd0b3a0ccc5b287e9034617ba41fc61b0be11fa624385ef80c608ee0238b4e834716744aa806109023c0420385ef008e08ea0a7c59d029e25540d18e370fd1109e71b84268fd30ccc70d8f5b084e19cc3438f008347053c199859d0ca2293c00e865716f20c5486f88e905d61d240d184eb07fa1fa42fa869b044225640c6882f82b605e41f3414f866620bc0a7885f209e293c00e8657062a056c474822f07ce05e41e1482f8bfe180c1998e1b0d3a07ec41f859d0cae17e472b84ea829f20bc199802f0d36217c527801d1daa) (q (ReplayFast.packedGroup 6 0x39ec6f1410388d20c8a073c651000e3e7c31a86510dd6192485f888b107a220456680fb1cbe04fc2a189e71366279447f80e713b604ec5308cf50ab2372c1b84093800e194432486eb0c6a024c5158a2d145226fc4d4807111ca0004440860b165a2b347d682308127194472f80930206001c80285190a2a27545188a1b191a27da049c0930ca2040e04890c68127001c32886490dd618d43ae8caf000e040c4dd8a1d143e024c7d882ea8207001c54489c5146627ec4d788e50206221a544c007071e2a24552438f8cee3edc1c74ad394663edc50e8f97071f27e44eb8fc1071d2a964e289b1191a26d2544c677148e224c44b8b0518c623945da899a8ebb28bc51889c1143626ac33b875d11c90ade67a82b71a61298e0978076917f11ac20e8438910b28bc4d58a3113820ea41b9865a8f131e244d746eb9cbe04c4298846b0bb72cfc216c2ed08591286277855314c63eb21e1c59d04ea0f0a078c03d0941038e51480398072176a02bc0df126100e607182b113520b5c02b8a190a32274c4a9891711aa0d0c1ce8a2d0dee043c305841d1caa26448328a2114060ca401c89f501e21ad46c040398aaa07b421984cb1d3e006c593882916da1a0c3ee889500711aa639b8de681c71aa402488850a321bac05880e28dd71aa402488850a321bac071c34301c51bae068839d0dd6015c1588dc70d52043c44288bf13a51bae354810f0562012402b88850a32274c33686eb073a038c05880d11e2222fe50c899103da26a44fa8fad0866288469b8e5f0b9e06d446f8aa50c5a1b7433a801a81c722fc0714a63800e280a354c3450a32353c08745018a022252087c51907ba19b4802810e85df1e6c17743dd86861464570410f8a32211c08742c380822484779410f80ae0b0c08783dd14061b9c69b86c711090f764d4839d145a283c4e98057143215541ee8add13e90f7602b80f11a6e1b9a078c0f117322212161ca2b06162b0a087c0570a320e744d483dd0dca043c272879b05860bbe4908ef30c550b0e6b88e750a15043e02b8519073a26a41ee8a890686146435a82ef1b0211ac87784e709ca14c45fd8b9908321aa41ae810f05850f765168a19141e162c4e989f51f5a077c42683dd0cea132c5018a890d6a0bbc5318076951323c48474a639242139251fc2d70b160ca470c42138e0a298c3804057947e0d0c39b85db0a32015c10980c709cd015e28c8afd0dee015c5158539140613943128b148bb7176c51fcdd11bce332a51dc2d7037e36c2297c7290de1015e02b852f0e62015e28b8057103a0ac42edc7371995015e436851706862b845158a2d20ca015c56181458a2e0d0c37b86cb15fa2b8451a81451ffa40bc7b2850f17c2139435380410bb619a202bca2b13ca015c29e8a028d97084c2f286ca81ff03fc23748b78032110c65d452f9e7628821cac39507cd0f660c083d881cf145c0738091146a036433184ad005d0c3604886f71caa1392185c0d90c2108d6306834119061cec16885b5010213d206cc0c9122a11bc33480d90082001c23781df1e2207aa0efcfdb19aa289c80985eb109a1fec50c40d986822454064846f01b2001c2eb8b2d000e11bc0f58fdb144a289c2ac8bc70bd62254449889917da2db4582883d1fc20de40ef851909ca102471841df85ae070c19580e90ea60f2c7408d931b563e9c0e8c42f1c8d036606c8efb08de245459680c915a60ac40238669170a07440ef903109d631ec03b806308be22dc6be844b1f4a404429741df800e070c512840909c61e6c187852b05ce15444de800703d63f6c66a81df15122f1a0efc0070a4232e44708923145a287c57189d881b30db4064846f1fb6036437f888918c61a948098a3e81b311bc51240c9922a11bc3028a85156e011c0ef8c09177a0cec60a8fdb0cd22a2c06c823f036a03241b6830b09d6102411a8a2485d70ea432d4235941a033e51d85b6819303241758c928193292c0e8800700ee032411a84eb07fa14ac5e180ce846b03542718063148a112c45b40d9800e0f7c52580d904420c346068315046a03242e14a4b8dca324c10941df8c0a245455b8513150a011c1a08a9703f2078c1e98205000e2de411f81df04ba289c2378fdb144a269c4e88a210a26253c468897513e62dfc07487fb126219fc2a48a4b0a8e1d125bcc915156e144c3028a85008e0d0454b81e307a60acc4d38b7916ff0cac4ba4b798a2611bc7ed8975149624c407489f294971f646318a4a952f066c54b4abb8d2617da309c61303be018424f4ab786820032542c51911f928d628b80f31d310326003845f019124562378f8e90ff020460b47b38dca1ab61748ab688df21fc048800700ae1cdc58687b31f8903260648bd5146a11ba252c4431abd032625286ad20fa01f4064891490ff1f2439b8a84878327cc4ba887f18910d5e3918b4506ae0f040174a438e6e370243bc737118d1a561678b3c8ae70f4c05541c3838625f220dc5730d29097e34f86a1005d03fe44f8abb0836097c2898b3f034a03fc273425f8b2e19442e48abb1486401c04a825e8837165c32885c91576106c1ff887696e3278c5b2c53514012ade1758f6514d5200e449880909762adc4014b5b888e100c00c8d831ac92d3e217844e821732940854b27886631bc5c74b258752120257cc55513b92bce37086dd0996) (ReplayFast.packedGroup 6 0x94c29c89b70b3a1b9c33a86fb0d66248431289250bfa22fa086c32d008612ec66e8f110162102467988071022203456687910eb620ec08681090b063cbc38687110cfa0c6c72382b904391d6657e900083a322144d982530682181475889c30a7226dc129860506822a140238a8b1d62270c4d88b2d136a259c45a893311ee3f440e8803d03de19d44de859d0eb22d6c2f841ef897615645dc88951126225c44c8bed16da2c14631883d01de13fc27d842f0dc2133c4cc87691c8e1d1c1d781ef0649266631f8bf70dfd07467e889b50ab2259c45a893311ee26645e5832b117e2ee444a889311322fb45b68b05107a3a0427f802903a122fe38482530cea26f42ce85f10be6226e21581e315d9221626b8535114a3eaa43dc9250dcd21d62b28b1e84a722144d8887b12ce29e44df89b9130226ec1298513136a2a94650889a84a7094c45f833715c221d245fc9bb1372260453c89bf133222fc43d8967065207b44d88aa5151312ec28984e508122e6467980df216e201a43dc87b04a522fe1ce89b1137226044cc89bb12ce2b9445f4a7994f22664451825294f3094c30389bb1372260439d8e1d136a28244b38ae51361282628c88ec93730d044dc873b04a6182c58189b504a60e3427789bf154a26ea4dccd1104a525de2cc8076921330bc74f425384a623a600389b7137a413c29c89c2917f26d402d89bc8deb07b4333425393621bd44da89c50ab226ec4dc858b116a24cc2198755178227144dd8253059e270c4dc86f5136a162c42686830cea15643aa8433110a22d449988f7112a15242a38a9d046a28f44c08a59174a2dbc44e46f584a60f4c4c089bb03da2214289825313721bd406f850f08562d444278a3f1932266237ac253137622140f689b1040a144c39d8dc7166e1bd44b38bcb177e0c9c0218aee914b03344db42539376094c36bc6d71385228639d86f490f70d0c43d8607155521ee43d8885936602446d4487b937e0d0c4dd839d0a322a94130887593860c34450486792022a820fbc1b903ee0c6242fcacd19dd1f9e4928312837b18ec0de8ac483ef1b7437081f6881f12442d885af0372103a3dcce5f03ad19be47287e71d29121e243866e8f1300f45fe475d82fe3d6238cc5130af11bae39487208ccf162c59345c1897628aa264c0ed09910e3e1c78a3285e313bc178457f859e23a2284c5590f7107f634681fc8a0b001c7d444fd924a13f21e1c69907850c2e185800489e30b7c73843d182660f4209ecc33085904e634c8be2819b328c2374077819a01da096c12d00ed04ce09980768187030c03b40c7818e01da07bc13900ed02b60568076814f029c03b40a5814a01da04bc09700ed005e00b813c81eb005c07b4015802a03d2242cc1d17690e56199839488b7281c2a989f888a3321c28443e18ca201c459e809381ce182c59686490ca201c40738341071a024c29c8371940628244ff89cb191a27b21acc3411a9d0c8e42f878885d7268400089b682db00e44bb41199312199c4ff40e781ce046432882eb0c9205b451989ad143a26547cb832282db0464328864901ce01c417586350156311c59e816d0e22225c6318539140627fc5bb89ca82db01c46ce851309ca170441f887a81cf039c08c865100e20bac72f813f0c9218d41b88ff71e063484444888118c62b34118816d0e16040c1d483590f7a22d447b8e2a86e3192432983a3023201c432886350b2e3bdc6948371145628cc50e8a071f2e0f844eb437186e2311a1f0c55509e22ed21b8cac306e214e44e543718a7227fc64689ed07c2144c7218eee86470b5c19488a4823319440388119167906be3988b410e3e1c8c34f83bd001d04663988118825f29e407b411985d601c472f86510c9218d40978049035e1c8c39085510cea1a7c30e861b11a61124565817b02ea187c19181191fd634ec1b8842d06d50dc61b889cf133625a44d8898306e60ca40f688750dfd0dc61b8853913fd0dc6219845109090466068851902310c8e50e8a07132a27e44eb843303da132c00d41af825e19542cb83b916820ef4017869f0e3e128c0d786e685e30a4c27d8b8f01d225a20cacc5903290bae72f865301ce035419b8393062a171c275412f8a2638742e084e4820715544c440e78ca201c459e4093945628cc4fc8a1d140e00444eb40739466270c4fc8995139a25ea038c0070dd601cc0738103012601c2081c0e700e61bac00386550b2e17f462c8323066e073c03b846b08b5024e2cb88bf0125039e07380730dd6397c329854313ce22fc63d80d50b8e4222073c651145d032e353866a81271b9c2bd890880e7039c2cb809300e6195437588bf000e397c2fe86e706461c64178812f019614b42738cdd05d615fa073c65100e61bac0038e5f0c6a039c802851514623e6444240e7800e1bac7ec86550126194c3288eff01ce1c6406b40e78caa1bac03988bf0126397c2cb810300ee04bc065852d09ce147473d8f15151d01ce32886eb0c6a01cc1b88a2f138226ac4f380e712f10dc632880070dd64164375809300e6165c32a85fd0646397c256800f02562adc69f851a81cf02ec433407380e6194437580e6864711a434d85051591039e003905880e7024c32886eb0caa194c2cb8eff00e6039c51783451e6e1bdc25686e70206003c70b82eb9cbe04ac416852d0c36)))) (q (q (ReplayFast.packedGroup 6 0x37442f2c7c915b5132612e836f0916132480945d584ba11bc1b78a012026131426589e313e61326289860504c20a2c5c38fcd08861794817448b93c609742378b6486df0dbc50b8ab104ba19d451386eb074632fc2a8846f1802269c53a848b0fb627cc409846f1402132c5c789d08917289c12e878b021a0b7c55889f308de2804265894f11a2244c33a87291e6a32fc2bc848b0dd60e8c2a889d108663a7c5e9829d104a175453d84c9064929d60b68a0314ea27d2558c25d0cea289c3758cbf07770eec238436f84ba19d45138cbf06de2aae7828470954b05b450189f5135229d67478c4086df289c12e8c0104ba11bc50085fd141a097451386750e523cd465f86050af202044f984cb094e263c4d38a750b1231e41b74a7584ba289c3948db914751bbe33a86eb074611bc150c9a7131e280419482d7078109765108a37000e289c33e867f14ea17f45128605131e27444a788d1122619a40208fdb1bca3e3478889f309ca156437786e90a3225d454786ff06da097441d883518c62b345d98b4b0566423212ec5871c8e061412e82a0951f22244458c63107a2ecc15c8e4694f3154c0a38af094eb404c5108a49000e28da524cd79143d28de6bd8a248b7716ec27449bf9f2e287245bc5fd116d26f62fe8dde9377263c6f29036936b144c7c685130a2e1ab425a8217021a024421480aa8d5b12d435680471f1a12d410b80910c0a167425686e7136214b470b80ad034a07e475446ad81221814023833b151626c448a8c8b0b3a21ea214c59d0dce2494356846b088610a454942cd8d0e18b2146c28d059a14b429884a3005d0a3609b8a7484cb08e4188409b8d6e1b04132828d0e89000e060800301350e2e834838b08c6193429881ad01ed2606074842b1e56309a474c42d01ad08e611c8924873f23a433280d5073e13ac2e3841d0fcd23a64c088e9163625de2cd8976930313ac474c41f20e922fe3728925113710742e748058bca110c43d4795895e43cc21184e88e93167481745f782b20d9a2b1c329065a259225fc3fd1c1d0d5e60c8a0084ef078c63341bb983a3bc20cdc5511d1501fe0cd89d11446158c03f851313e610cc28c804712ea09dc4d383571aae2b943eb898f03c62baa03fc9d104ee269c37d8a230ac6355c39d819b00fe335446885f70c6a320c4c7889b03da0b5c3a489f31c3a371c4ba84e5008601045cc8a0101be24c457787d5037e2cd441384bf1216251c52884d303751d2651185631aae1cec641898f13a209dc4d3819b15ca37444ba427793a2066c6ab8a230ac61b444f9833706ae17dc3a4882516da29ec44a8277194e289c6778e45053226d213bcd571446158c0cd86d113e610cc03f8cd50c1a09da3a4cd571446158c36889f306ae066c31a8b8f0e92132c4ba8a01141214640208a368e93066c6ab8a230ac61b444f9843306ae364a368c5131931158e4f18a2300fe23a21abca2300fe0d5c5138563012231922b1ca2306ae289c6ab873b0c6a15542ac8a0113e638742898ee286af001c5008d5714461cec2a9803f13e5066e03f8a16807f3f5c20d803e80ff355c51183570e7601fc4ba849d122901fe37d8a231aae180455689a705ae158c44a87cb06ae032444d898f00fe278c4028a0c80ff355c511819b0d1e289c3498601155a1cec0558e1d021a27cc2ac807e8ac70d5c6ab819b0d1e289c33a8a230c02291c386810d042e1cec70e8f9a86af355c0cd868f144e1a4c0ae8675144618042fb8a010e760d5c4ba86d1112a1c343878ef10ac60ebc4f988bf1c3a15344f146d19446355c39d860116da306470e8c4113e50d5e37d8a231aae1cec24e8b3c8337288c6ab873b06ae288c4c0810d0336355c3ca8a22893b146459d419b944e25d45118539140203246ab8a230c0214e450082171c3a373c4f9855903350d5e6ab8a230c0218d439786d106ae260408643578e5e0d5c24e87489303355c511860113022ab44d349b9826e29224dbc0071af526d62a488be8bef19045064249894e0922047c08f0bed26c62b68569005d26066bd898105e6266600380aa93030f4c6ab42f989e207265f78ad48337355c39d86010c6a01fc34981c90da21b4c040849b079a0f5c79885f680ff1bec6ab8885144e27cc074889b0c022ab44d3807f076e260400c819b0b42111c0f185f1126219d45f682f8930301f46ab860103fe0f442cf8a6b0be610ac33a8d9315622ee24b3c0ab02190726349802f05921b4a0b5c1c902d522fe50686430815226e51188bf144a226c7ed8c090562278c474c0910a7a280245fc98f0652269a45ac73b1b9d22960038a329137263c1968974910b1ccc3478dba8f231d945b481c10b6d124e5af868109251d662a88c8a8b7f17fc00245718c9615c42df46d78c060b442c1c4990da90c6e23384710e45094e39d87e883df35a403b410d910a26cc129810d137e0b3c60489c30a7226dc003831b0a2607ba18dc10d137e327412941ef84a6180428c89bd089a226c32541d18a323112086c8e9138a07440868547138614dc45241d18a9214ec45289c2821b1b5c44289b304a614e44db810d0a320d0c273875909c904364b38885136614e44db81d11302094c45a893311ee26c4021832d021a26d47e881ef137a19d42ce86e705aa0c6c27580b120ae1f4c235846903c63c6218dc8851366) (q (ReplayFast.packedGroup 6 0xcac06048a98dee139c1938d42914b167416648a18a8624ec4ab8b35114a22844548aa6886f320c306834105a2146421b48a9836a01a40338065009e012c02683d3125606fc4a382d3081522964a985431276255c59a8b0511ca18d431b894f128e165c4528aa7036a2a8442948a586520cac4958b93124d2286450895f0002320c28c832b124d22861ce83d3124e0cbc49548538a72250a416c559127d17460588301036a2a842e8859721510fde2d588a887eb0fd41fb480f81ee0da23e7c007000a1f3c087480387a6043a3e7c60b00091f367f98cd30a611ee606a8c368f2b165c0e98aa08eef0fec2bc852a8a5f165c0388aa089d30564416846b015d0d5e06384e883a7072c0e9806314c614b2191c1eb15722b442b0814d140d089611283230aaa321c0a689fe86471554501425d979625fa087c99713b2043c191897d04ba26bc1ab852f041a1c966048a270b3a328c62386e718ba2494235862518f6423a1abc33712fa276429785950bfa2bf4513851b149a1ee212eca2704ba328c519425d86ae165c4cb832312fa0cbc17989d90086043c3bb863504ba20443ad852f0bfa09442e581e31d350976191897d13b2043c4fd89970e4a28b425d892d04ba33ca392c99713b20c8c4be8043021e1c944fd47778df60d5c4cb89d9064625f4021810f13f61e5455a87cd0e4b1c9445787768f9b28b425d8c47125a33cc038825d84ba287a3cac6fb06ae165c17989d910d61e545168c47176a01c433a8f9d15411e561ab8597132e0c8c4be82f3021e276432482d311be18b4343852e8de3180432540db85121904321876d01b50d5e4ec8997064625f408789fb142a328c378852f132e06fc191897d065e2764021810f0b3a1804373864b05aa078c10d87a914a60d5a392c42b086632f450f46f194660cbc021895f11c2248c51684bb123a311c08686ef156a24b422c8457143e1024215859d11ce1752377c637037e0cbc424886b0f9e37e42d884df0572152436f858f08221da417f80b30e8d0c8e10683230a320d0c4504623883a176a191ca27041a0ac428c810f194628cc7fb8347064628e4623859d0c4a1392191c20d0562289c4d789970652043c7fb834313b20b5c28c89fb15fa287c07381ed0866165c2ed841d09d2173c05881b511be0bfc31688530f9908364f58f9f019a3692087c323021e0984519410f8646188c4f582b1135e265c1948517021e0d0c1068afd145a285448e810d028a3642087c3230c4627ac15889af132e0ca405586ef1f5e083408746ef8646188c4f582b11fee27ac28b8a270dc7390c2ed46a581222cf2311c4d71f3e0984191c3230c4603346d346239f3e0c8e28984e51712188c2d4851315fa289c19b83228c47144c3118e8b0a1e05fc33dc4af19b9188e2898f1119ba1e6c5b583fd144e167481790571946311a2f2c5131d16143c0bf87948a5f14bc50f4323935e28542fe832315f9168606384e68a5f27ec29786dd01cb1b84072452f93f603a421981ed17363a4441486df0fba0d5a0ddc1bb0d7d0eee19d8d4e86df1cdc19b839707d23b541f8425d881226f2111c08f06de09741118edb144d088e1dd8223161e14ba150c59517f9088e12e83bb0cda023c510836f0cea088c2ca8de30be610ac0f185a1064e0cdc2f285950cea17cc6f183371bfe3fd439884a70e4a0e8c003866d054117964ec897d132e27ec4d384bb008603a4498880f08ad0b0603b830e844725d44c7836f04ba088c1608a2686af436c4fd42c18992269a111ca0d05e60dbc1118a27011e1bba111ca2106de088c2908a368447088c4528a0684470cbc33a891d021a2a04513408f86de09742f283bb0b420d0c12e822306820cdc1b786750d4a289c04783570581168612e836f0b41088e12e836f0446179670e8731144d175621686e6844719d412e83bb0b2a17cc1b782230b43329c5134223866e088a297c36f144d023e2978729197e1bac79a8b470a06023a1ddca2106de19d452485a1144a32fc37583bb0baa28841b78a490cea168451286eb0746097439486f3000e068c1a082a08bab0dbc5108a490b42097451287290de2001c28c8b708b430dbc51089b71491132619b8ca6891701dc47c436f944209741b7848b0cda278a245c4d709910dbe1b78a250cfa19fc24589a70b4220dc41a8b05159a15240148547153a102a2d0c36f1f1e122c4d3897506de289480985d30b42263c19785d51fb628340df894906f60de44e8894f11a2244c33e867f1c8e157c38585591006102c42180828bab269c4c7836f144a253c46889130cfa19fc80986751bc610ac4e88de50086115c4048b050a9200a4723855f0a8e102a2d0c48b134e25d41b78a25129e2344489867d0cfe404c12e8675165a27cc4e885591c8e35ec01480d9110e378c5b6867a89170dbc512901304ba19d4245898f0a72280406c8c551bc607542ca83fd0f122a52245c20504ba25d419b836f144a253c46889130cfa19fc4e880430916203464a8865057220ec723855913e62c0c26442b9857218fc5d944c986de3e3a245cde513a2097480983370cea26ec22b842b0be2357c6f186e50b421b8c50680770c450dbe2378a011c02097439b870920263ac41a18b0d08de280470e8d9d13e6132c2f2425d86de404c2ea848b04ba11bc5008605099227cc2b089f30e6e) (ReplayFast.packedGroup 6 0x271462380b109d61734312414b80460834289810f03aa1c92011c20d0a32011c087834100460b445758235055a16d2011c20d09ae2dec4ec8a1f0a32011c4be810f040a23844af8a2d144e12ec6518a33004626bc2328a150c6e311c0a585510712208441285470a92210c631809b1645052e645852b124a118c03d40a186821cec168860d15d62f1411f81a10c25008e50f897d11c2257c26b8b7b13b202743e38807004606d4219897d06560b5c179810f086e28b451380a10976328c2278a3308120bf41b68373138a311c2758e3d0a620306146846b0859008e06084d716f6008c4ec40c18122369a011c4ef143e25f4195810f06820b5c470895f0866146c04e87c7100e0bfc17d836d01421cec168823500460fa2050c0b1145a12ec4b0409d886603a41958a5316e624c45cd8e7f0712381c8664023855e16d2001c097078e28c40cf8003004622843f18b0511ca09b423d854907523a540cc878d160a239423d800304da008c4508769012e246c16c83d907ee209c0018b0511ca09b41b9847b1142008c3b687bb0e9e1e5c3f182d904660284093806b02ce1e52010cacd14c1000e59a82d906e60c04010819f11422c14472847b0296000c2d48645160a025c16c87e31cb60f1c1d48a3080072cd416c83730602052c0108cc30006136c04e80c1160a0dcc472847b078e22843f182d90efa1e043c9874f06fa098c72d8a15069e0eb4292812680072cd416c837306022c140a588e508f6008404b88a1104e000c059891b14223b0485e400385b22cd41b98301012e284458283730296239423d802111421f8c16c837d06321d3c3b687970f021eec00182330a7a09120cfc097033e14846cb419f868e0bcc5828097078e239431a863706e6067c26b847b005222843f18b3505b223645028a2314223f642cb85bf0b9606d4661830102961d3c3b687810f7621120cfcb051142025c46c83c713ce11cc3da87930a9a28c429f837311ca1f8c59a82d9129a071418084db016e0914413819f069507160118b0511ca18dc1b9847b005222843f182d90e9e1db41ec87970f421eec41381c5052202840cc83a6848b2c142a688e50fc60b6426d80b7104e049c0b38244833f0eac1d6819f0e4d091674a8fc9048a067a29fc0970a421d9a1fbcb050a7e239423d88a10fc60b641fb874c8f2b396474a429186e60b641a58f25052239623a6c3d9104d1a5e2c589ee8b9f246c46c8a408b57165c81445718c123c8a294c4a31c72173a1fbc5251b46066479243c7800e025c6cb42418976345204bc041012e2c14472807f03fa1f8c1e3863504822b0c31b8d4087b309b43cf83f684831cbc59486890e420e8c0c08e95048218bc43784a31e221a5a020c1fd008236421e3c4b503fb025c0208b05000e043c1ec81fd11ea14a41e38a148a53001c08780c9095a1814343844d04923d741fd852908d639ea0fec041000e043c1ec8605166a0dcc16c81fd11510f6604b8007068e02440fe888f09c907f604b8041142a2cd458281fd078f41b451641fd8a3225f42b8810e812f010459a809703fa001c1e383d9144d15c61958aa7036a10da1ecc007012214644be837307c2165c55081b50ae10f1e0fe80070082025c087860b166a1bec2ca8f9f0a3225f41958aa7036a289c03885ca83fb14e402080971b221bec59e85130a32272c621896f0e622c2c4c48ae513fe027e50085fd0b2a3ab40d7874d07b1025e59a837305b201041ac810f193e0c9c17e80b1000e1bec2738b3c8083027c04b8041036a10dc0004041813e01041b98b3505b20c0401085a9160a239423d85490d6622843f181fc80832c14472847b0a92027c35988a10fc60b6402088c903fb19141d48e5a80832c14472847b0a9214e404f809711420df402088c50eda1d3c3dd878103fa06d40df8437131107f626b87e3166a0dcc16c8cc3108a0c02020cb0511ca01fc1b98635013e025c59a82d9068e06b41e38301016213ac66e804108461e6c0fe8cb500be01843bb853107f612ac7a0825910dd0f1e58288e506e60df423d85490a7222843f182d9004606e42d5876d0e9e1eec3cb8233024214b42a883a911c63a5405083c68ba30cac61d409f91421f8c59a8b0506e6239423d809f20da0df40b688d50a7215243b6874f0f761e5c67c83a906563a545538e7d078f3964122c06b024d027e1e38b0506e61c244728635012e2cd416c83470a72027c000860b165a0dc42e884eb083e107412285970f2a172c6b78d6d196d091604b8b0506e61c241a385390002182c596837105b22cd447286350ba213ac3f18cf902423dea04fcb050e12152429c88a10fc6282c4648a0f110600a410887930f6a0dcc1a3907f19f20ea444a809f1d2a2fb461381f103e609121e3c09705e622bc1d483bf000219b459683c7039227ba457c373160a239431a8b350bfa16542e581b5198622bc195816c915f025c1b98b350b2a2c1447286350bfa172c0da8cc305b20c04010854908f6135c45087e3005208443a787b50f02211619580028ae30cac66140978a8612d40488709160a1bec1a388e50c6a025c8368f8f13ca1674343873b0c0215c43164097960a0dcc47286350a92151c45e809111422cd416c82f3068e277c2fe85950b9606d46618301064e3cf439d89e51f1a00a40d688450e9e072c3c080970183))) (q (ReplayFast.packedGroup 6 0x12c0278087119a24dc48481dc8113255c09a892b068202244af8cb90e622c040f040898112256c09a892b12ae0d0404589530c1a1cec3f88b0b008e0282045c70912ae0194033804d00d2012c0278087119a04d4495808b029a19dc4a38d4f126e06843b88bd8811304d44958957179a098a043c24504da24fc043892f011a253c1d4859d18ba24ca043c26d127e09844ad82450e1204d44958957010e02241a0827f150a003449381a101d20cac085883884ff09b449f826112b609144ab893b04fe250c10b8933012e0a364498ad484ff098429e895a84db09844ad81351256255c302834116061e0a130c1351256255c30282611d610236044808d02ee2d0c5a54261826a24ac1a08956848b257c4ab8135161e24aa004c4eb083e107400487e6843304b403141dd8aa636aa0bbc5530ab232e209ac957026a05dc0ee41e18a6a24ea0bbc17712b60784066894283c324dc0328067009a01a4025804f026a23340bb895b059e254c0f082b1124e328449f8513051507864978219124e0cbc0f04219926e0194033804d00d2012c0278135119a086449f8b67129508660bb826112b5078649b806500ce0134034804b009e04d4466817712b60b3c4a980870112249c650893f0a2613940f08b991022037c61f4177843224fc0bb895300ca019c02680690096013c09a88cd126e32341224219843232540bb895300ca019c02680690096013c09a88cd010e0234136895f0cee34644308acd126e1c3429c84570aa2250c2158e8b012109b638482458a7232e210cc17712a60194033804d00d2012c0278135119a022c04688650d7e088c33b805b12bd07867398e4a82ef04d40bb8e4b12961024788893b012214f44a1417782ee24bc408875b00ca019c02680690096013c09a88cd0116021c194904682ef228c0328067009a01a4025804f026a233414b858b03da24dc0bb86d103bb24ec048824482ef24fc4a28433102e201a09ac06900ce0194027804b009a102c136895b026a05dc4ab808b011a0cdc2648c090dee254c0d088391076325463186c10c6a18dc4a389bd0812392a0d0c95f1b5615644da893e82ef09b44ad808b00d2019c032804f0096023402681a112a605dc14b86370d8224bc0bb88650f5a0ca463a417782ee09b44ad81350b3a172c03888528343068409a859d040a192c15481a883431a1c497826d12b604d42ce806900ce0194027804b009a0a4414b81e1034208640ee827d83c6192a10cc7ab114224cc1c28a5e83c30134027806500ce01a4025813505220a5c136895b089a192c546840303c610b40ee893300061eaa0d0c04d009e01940338069009604d414882970d0e24bc136895b0b3a06840f181dd0f5622844998369151a18b452e8131047507760df808b010e08620d0c1350c9505de497859d040a01a40338065009e012c02688df051a0a5c0ee81e104fa06940d0827f02ee0b344a9417784da256c09a859d0116023431b89570be62b2433a869d0d76003c431809702ee24ca148c64911490a3610288df125e04d41468291041e254a148c92f040a237c146826d12b604d42ce808b011a255c70789bd1bfe069431a85f3159219d434e800f0d7a218c58280970dfe24cc1b68176851b171c2ce82050522001c0cf8a570baa0a32148c59d0c5a18c434d8e38851b0004499426d9946255a131c0cd1276091629a8942844318d410ec3970e0d04d64ab821d026a0884122892f040a0cb44938e0d149e1c0a122c3290269087609a804d009e019403380690096088414b859d0116256c4ab860112a624dc31b8bb310d620f429c89430dce0874194892e843b24943ac8daa826b255c3008953009a013c032806700d2012c1108297040a087409a87ad10ca09b4651895a843b255c3008953009a013c032806700d2012c11082970116021c046824503c608743d68865194639944ad424592ae24dc30089530b3a021c04682450f621eb455a886508ae10ac2fc86751a3109164ab804d009e019403380690096088414b88d7048a299c3008953124a098c4068c9510762194136895b0e0a1ca43748dab004608cc416426d81160234732426385ce24cc49b859d010e023472584570b5a10ac2fc8ee5004619d46764245926e18044a98a67060e09147258409082613ac49d424586da202458283971a1a256a119c59d088617e4285875d0a1d08862fe8956841b12fc6f041c596220aea0cfc02314610666275840914ed059e0d6887a8297165c2b7410f924a01ea049c0f70a61008e0878023156e08345138023021e052c50a860b0126165c434414b944e328c4018a2d146618dc50f858b029627ec106802309ca10242d78849156a31844ec414b943e08344018a27145a008c0878b2d179a182c5198a1513b218dc2c5814b09ca0b0c5fc86750545052e087820d179a311a011c10f004618141068513144e16740a589af0f121c920a5c14b0566008c08783410c0a3ac4519820d100628b44ec8519008e25f426b8b7b0a260bcc0b38a15152e18dc5d981e310ca2fb407482d706560c820b3c14b00460834513859d021e0d043028eb10a26059c4de85cb083a08846f4416780e2311a0a5c023041a200c513859d021e0d043028eb114661464023897d09ae2dec289823f047a06d40f180e9029626bc16b832b06421f5459a800305fe) (q (ReplayFast.packedGroup 6 0x1741378ed7188911ce0ef81ea87930f240d8c1370a5a06c4216818102fe11cc1fd41b1885a3de40c0813706d606c41e84473826e0d9468f84630d9e13a4031425b803201f412d83fb1d8a117c77b446d8b32166c407446793ee38b42a980071409115629382ad0a760282227d0e1132509361268062846b27fc2c589cb056210cc4b78d93109a209433a8a7b046a2e944c444378b72043220dc99f09962682209c69713e1097612e810c881f182c2f5440b8216023a1fbc3f71329100e21981ed01d20cb45cd8e9110521b7c45943f793f2275c4bd8ae51359020e0df8843166a020c17f80a1016608321f4c98d029a262a191c9f113fe25cc0748012813b07ac2b083231405012e025809c87c3012c2e743d9809636da04dc04b01350f2e025879081b7012c06d40318062012c54743b38062012c53c43ab8062012c37743a7809600c4207438b80962da21a7c04b08e50d2e025803115c50c660188baa860f012c3a242e38096216a166c04b00620b8a091c0310096048a161c0311d810ab60188da28553012c0188e128423012c10842a38062012c1d942978062012c723427f80623882136c0310921098e025803108f10986018804b091d095e0188928848b00c4259422b80621d0a106c0310e8d0786018873e83bb00c40258a3c834300c402587748217012c0188cd0821300c4025875081ff00c4025876a80df00c4025806e8177012c3b6405580960152050c04b0ed1025e0258a58811f012c3b2408d912a2fa45b6838918a625c2045c17b11a5022616f89c0810f28c44e08a1b1422162c4714069938228a450d8a11132628c433b81ed07523612033c0670d4e06a2033c633094615f4236807d17a100de4d98af91aed00ce399841b006500d61cb8c370f0a3832019cecb005d00c648d88fb010e240c01a8923006200cc01b855909b22e5201ac031010e240c0198037000e241c265855309f207744124031810e240c034890f006600dc48b82cf123e00c44918007173a241c265855309f2208419b888511e6025c47b4031810e240c0188069121e245c3008559141223ac043890300d2243c01a803718121f5c4794031810e240c018803711fe0224033890a81130224475834300d2243c2fe88ff1d62150c48f4089810e01a448780fb01160c9c04780891215022e043890311fe130c0188037011a242c20984550116201a046c0fb11fe021c4818069121e02344798337011f146c57e408d898600c401980bb02121e1c045cb7314d10226043890311fe00c401b8067882611544038b7300cd021e034890f01122c3404588eb00d2243c47d8087121623bc046851311fe1c6c4798913085214d4483408d81122cdc4798087011623ac1978dc301421ea2045c069121e0224043890b006a00c40198517180623cc16b808d11de0ca4045408d8c0a326a045c1bf15dd022639b808911f6247c043890b0c6e1acc034890f172a32544328543176a23fc33a808f1e221674177408781160c9c034890f0bfa165401a8031010e247c167889f122e23bc45b808d1c3a2a540da8b95157a086a046c08d010f042c045833700d2243c2fe859501fe247c045832711e60f2c3ea8097021a1b9c10b842d05da021c106408b80d2243c2fe803500662c0c0458907000e085c49188f7034223cc6048917184e1f640eec80d17290686034890f0bfa2c0c0458907042e23dc56c88eb11fe02ec16c8035006200cc19587d2811701a448785fd160614d447f406980d2240c48d808b0ba600d401b81a10b12162c489890b07c207742ef8675048a248c33b89170c0e0b4c36986f30456228c0f042458e421c7c7ea847083c338742e485cb200e237c31741a183c240cc0ee890b10ae1f7442a8ab5034223ec03489031236022c01880370489078681981dd1216215455a80691206246c0458031006e23cc0f0833b11f609165808b7d11fd0786479903310ae23bc04580691206246c60188eb0fba1d6c01a803100660cb412241dd90ae1f743ad891b011600d4018803303ba23cc49a88ef03c2091610d81b506420b7c598810c83c3022c03489031236300c4758935065a23ba0eec8570fba246c04583cb064e0ca468888ee83430c9c1e541778d122e7c2338720826b0e0417380dd10f211c2085c539120d022e045891a8143294c1e5408b811601a448185d3006a00dc39d89170cee177c53d88970e1a15442aa8831120d023639b891e81171cc449140898e76245a043c51306b101a60348907010e14e448f408792360224043891281130b3c48b8069120e132c2778033006e1ca44918d9d0a021642043c069120e132c01a8033006e37d4485858b1d2101a648d85d30122001c49180690ab2021c4148b6d0fba22544898c25122e28244758b4b0746001c4918035006600dc3eb8c2711e60e2c0864087800e248c2ac8033006e13fa034c035006600dc034890b16a221544098087120e001c491855909fd021e47d8037006a01a45c1890a80d3246c01a80370c0e245c5ca880715462dcc2ee86dd14d1019e27786da80cb095c127813302521184031404f8e7236fa026ca03059e281200fc04b003e00c452d404b92ae021c0458943012232e4044893f00ca019c02680690096013c4668135125605dc6d58835159a2ee433a8677046a254a045c089127e0194033804d00d2) (ReplayFast.packedGroup 6 0xf0c38c4083866e1cc457b80dd026a022c540404d809a26841678a0700421cbc041896f017227b45008e290d12043439083c70746358205cc02100b62802041c021073a1a52026c2cf004216fc4e58c0913fe012c4c480fb009a27b45798402809b00843978177140100c633f82b680430084501810713ba00c44d08c090da206344f64031820e27740108a031396012c4c4873b1ba225bc021801b13fa013450388c5037e0cbc500803119521eb43e5821b043e02e40f180db180e1bc44ff40318046041c4ee802114061cec6e8896f00962624197801b13fa06fc4e58043009a281c4628887112a0df42a48547012e1f0442e88b10f561ec4421878f156a37e401885b308123c444f68d9d16962ee473482991cce098c3424031865e1b7c2c780828043008c025802105d6012c4c4801b13fa00844d081bf004621dc503814d13fe18dc08389dd118a272c25d8a010b3a1754194894906f200c44b783ab00862ad441e8cf308123c444f68d9d0ff639a433f82968063008c00d89fd140e05344ff859d139618dc025810713ba1464336803113da110c1198e8b0bd2019a018c6b30ff619d417784e48043008c00d89fd10ee281c0a689ff020e27740258337171a31744e584bb0096008c00d89fd10ee281c31b810713ba2624462810d023627b46ce87fb008219f411a82b112de00c414b8211106a00840854235857234046f9411b8976006c4fe8637009626244628513056225bc021811b160a37ec2a48547012e0104272840908b2201c64a8acd10ca29845da819b8cfa077208dc0430976202441b886308ae2ed415c8ddb085612540cd8296820f041c08d8a010e6e32ca0c4c43112a1046e0118107009616d4175410789ae2cf204fcacd16e61c4c69a8584809721dc59e804b12de206c3068a03150a27fc4e5801b13fa027c0118bb1029a27b45e68a06813f012c4b787310ead026e02287630341012e04f89cb023627fc025833b178a2c0450189ed051a008c04d81070cea088c6078cb3140e1c7c2a8801b13fa162c46283b906960432083ca03003621c44fe409b803627f431a86370e02281a025c01b134227f44e5811b13fe162c07d8205118a0f4c50184bb175227b4025884110c21f1c3c3880708ee3184204881906560b5c08382ff031216b404d411b961a027e07d809f02362ea44f6411b8236268404f8731031b13bc00d89fd0046367411a8370813f03ec08d89a10676272c3028b0313da30a40c6801b13fa302450186050c6e2c3c01187fb0cea088c2ce8c5d0be2027c086411b8e76006c07d82f3047627fc302811b13da27f450183410e621cdc4e580231b3a281c0238637152e1fec0f1867504461f5c2ce8d328477046c4f6873b140608ec146c01b13fa2ec44e5411b979a144c5038ab713fe046c00d89fd029a08ee3988022831b1cdc503411b8e76280a08cc6350e0503d66a2870e81cf0cdc39d87370c1607543588047047e345c1658c55054208bc24340419bb6307467a401b80361cdc59e801b0e62008c020860b0dd22804371810d01ce00044d040e780361cec39880410bfa0ac44b780230c16280c0868989065a0462020c01b0e761cc4011866d01ce1bb428989ed06e21654020845f039e31740868c291976027e1d4842b0a110106073851313da2684020810d013e2802020c01b0e62008c39b8a0700820a3204fc01b0e761cc4073851306e2027c376866d008e2a2c4d085950aee27b44b78023167e176c16a80f5083a0cac2e48e5f0476164421584411e8e00bc1d18129031a060a04fc01b0e62027c01140e780361cc401183590dee0cdc04fc2eb107e280200dcb0b13120aa44e5809f13fe173c500859701ce016c4f684330b9607b44d0801b1e6a18ac25185788037154402486750d3e006c5658af302362a422e7c2a9035e280204fc09f0551172e70289cb05522c2c4c489ff1402016c4f68ae50b7f25bc2dcc39d16790aa61548a030c0e1bcc1a1896f155a26842dc89ff161626244e585bf15ca38744f642a98b7227fc0118b0b131223144e585bf1ba225bc2e58337160227b46ce8433125a0aa440345cb8b7e374458586b3134226244b7832f0b7227fc0f6837113962a242dfc5cb0b7e27fa2e5c9cb140a008c58589890ba6173c4b785cb1146280c19685dd023204322eec2e7167e280208cc2df075204622e7c0230686371c3798a9113da181c6ce8c4f1405172e5028b0b12ce16d459e45bf940a16e658585fd15f602ac0868b0b004617f457d8f3d064e0d0c4b789a10b2a16e470e89ed1b3a30a412881e30fae24c42158bed1bc622545ff45b996161fa445b85db140116d63e48a048b232a4c216458185ce3b422b7c08100fa15e21e1c4a3094e0f0a2a6cae70f0914fe2ca8b5d0b9514f62c0841f00f5149e1968a6c871b0d041c64525866e2bfa280cd771baa37b227cc07110cd13a603b84e689b71a6c31944d9810201f449e44bfa00a293a250c4a113e9021604086e7010a2b22259cc9713f912460748a7f1881123e2bc802f1aea1c8a23dc5510aaa14ac50244658886187a22fcb93008e117c23244798b2e18aa22fc1d51e2e0cec62a84e304c90f2606a8977219e018a1dbc0d102b509be33a8dc904b7088c51141b1826e14b41e483b7137206c400c813702ea0fec3e6845f09d6139412d8ef70402))))) (q (q (q (ReplayFast.packedGroup 6 0x1cec556821a802708744ca85950bfa02e40bb802101ce27e40098aad04a628244d682510ac625ec0f184908027039c4fc89d7043a26542fe80b902ee00845198b3d0cda25ec62080e9104a004c40686750f323dba10ec5950bfa02e40bb80211466039c4fc8b3d0cda117c4bd89ad18820cac074882900261f7433a8277126105de0bb80b9043a28742ca81cd0cda25ec02380e71f6e27e451980e904b2117c1a08a8b135a17444e186e7036210b42e6838284b3087450e8177039a19b44bd80e713f202e45198995065a096419b813d039e043408f8cbb05be30f212cc0b90b2a073407382511bfe3eec11ac41d0ba908760bb81cd0cda039c05c81d307a62ab41fb41d3871e28aa0e6c0e70172181c2fe8ad3145505de04885fd042e02e44f48a3301ce27e412981cd135a256408f8c31085632ec150822f02ed07364eb80e70122094c2e08a2b01723edc10b810d203227a4519800106b2146c07d810d13ae039c4fc80b9146631342ca85fd11ba047c56a8c31013e225444b842b106a2db42a085450bea378c2c3855b03c619d412b83d9056a090c14d40e781ce181c0e681d30b2a302464e88b70a262a5421081a501ad074e073860703a6145c47641d393ae07344ca8a1d01ce181c4bd873b155a38744d681ed13d20b5c4ae81b505a628920e6c3d301cf074c352821d017228cc11a8217023e04342fe86b1008e3cdc4f48b0d01ce0d040e68a8b04b209c444a870f04b601c4137427192f626b419587cb17da2a1c3ce8d9a846b074c59e421d8bfa3aec51589d7132a17044bd8043043a318c4068f6f08b210ac2048de3137a19d4790421d83a6225c59e8217021a02e45198a471f7610a412d41d393ae144c1ac81d3160619b419b8c850dce0874721842c843b2c0c19380b9132a144c519810d04ba19c4203842b1ede201c5668a530a01074e28981d30b32166c20280a30b75074e2fe80b903a6144c1ac8a3319623c0a0e9ca250a261b8a0d4c2a5035102e610e89f9000e006c265845b01721cbc0e98235071a13745098271143a41347e5858b0de620a463883450fba19d4608902a84e32c3c11ac1d301721cbc11a8b97160e2e7486e83cd101508d6264821d01721cbc50e821b8de60d0c1fb41d393ae08744fc80070036132c22d80b90c1a181c300899514261bd450e4015802a43cc27e40b9800e08d40e980b90ba61cc410d8b3d160231ac70e421b846a074c50980b90b16275c003801b08b627e47e584cb18e619d45408417021902e650e823b13ae08d40e9897b000e006c3988a250d3202e4412821a84c7398c1f5421b99ca1c7c2388c4113f102e658789950086284c2e087af101a115c2158ee503c602e44ca89ad1d0e0cbc10d423b800e2cf211ac0070b7108b67b0902e83a7275c4bd838d132a28ac003801b03a6287465089f9043b016c51241d3800e006c58b838d132a275c2e081d30bfa1654003801b043a27e41288dff08120e744bd8cf3103e201a10ec5fd0e6238720e9c5fd099106be1748f3882ef02442fe84350b2a085c1508ab316aa423a09ec2e7070231744bb903a822b17f40158b310b7a3172083c13d010b15440d78d9d00460214038852f0b2e045413889010dce0434231892503a602aa042cfb3020e1c246ce8551043a1674373808519162492042cfb3020e087404284a10c6e0434532837311ca22043f08176843f250408640858b3a30241e98601089a233c0428446843b04343848d9d0aa23ec4015814d1f5a2ab42b941078e1236742a8821714aa093c10e8fb1029a3eb439d8106843b16742ea846b09b619ac7554203866e2e420c6c11713e105de3848d9d0aa23aca09ec9f3022f15642a98023000e006a08ac13d167d041e0d88a550d6a20bc327824f216a04f4317880f093209e200bc31716a100163308ca31b7e413c00283970182041c3288a4f0cae196406a8115006a0ce419a8b3303220edc0878f8509d6045c1ff822d072a0a3c0bc8777002d045606a860f008e045427583c508460ff41ff801903b6139c199807b0a3a05dc1f2823d0e56080a0bbc15b150609cc6c190230a21045606a8fed062a13ac273892506660f8c1fe851d02b601a41398d48820f087400240e3866a0452060cbcf05ce36fc3288a4f0cae365406a807b079e230c5c08d22800b328c3308177000a0e1c0608a2913aa286c50286770aaa1c3444b8c631e422f3a060cc3702620304741400582ee038c6df904f1946198400280470df6236451489d5143628142aa84bb0cee1c3429d8537112e318c5da82690d7e18d405d82b30e0e21641cc83db0c8e16a43078f4d1fb100160bb80e3008e328c33080050e0e18d451489d514363b7c4e040059b7e413c6518005020e3f641cc83df07b63d32071d04f194619840718a310236328c0c6821f13aa328c4fb8a110022041c0028a04843f328c50d418d9946286c65189d519462ec44fb4177a09e328c518411b8a2a12fc08d870709ca139c573841908fe420c0634135887e342208dc5a30b4a168203cc39700f21c1a083c5970ca2172420f854c81b7080c6a5868d0c5901362d2835680973a842bc401b8042006c5038729118d006e37d8b3d14020084398804d1406012c4c4801b13fa37444b780b913420cbc48e810d15021a6415189fe817306bc39884c9203a020c3088ead077a) (ReplayFast.packedGroup 6 0x12e410540338e6600cc673847080671ccc7838032848f12ac2f1857c8433000c6164181855e0604255802e80cb09541278065005e117462d8218818b0ed4062422f8c82025a116cb1309d1087667a810b069d086e45d81a0840730ac170831c83d330ac0fa401b803628120d9c2ed03650736443888117da2b343888246835b06c40d6842d01ee0dac7508255005d06f60e684eb083e107477b842d20820d8c1b2901511be04c40de41cd89d6107c20e8ef7085a41041b290150262072c0dec59b0496018a0cac9250329032e2e180ca817f180432581a9089a167464e8513017e2a320d5c5cd148a10b2065c46b0b3a322c275891907fa032c01741679312001c4cb41498d4211c2099c2d71d01047e03787c481cf0cfc41140df8806282a05fcacf084902e60f18058813f12cc4f7403f8e6200fa033c1ab19c5007e0488595003d013604884290122167411781668043041c6bb401f842e01c427c90071379004e0998364801b004c02689e91846275c05c8a1314660034010899500ce145c4fc90190292024410b810d013e302400f8a2a813f01340a48217021a008405c80aa80cf004c50989d7009a27a4010899512f61c6c4d6800d0a36052407380908043013459e804d0042003428d80df008e245433184ad005e26c402689150b3a1b9c05c8a33042e047c086860513d20d04645892504e22254523867518ae07e47894021809a1a9400680b90a2e3edc026901913f203ec00989e91846275c5098a3311ba18141e98a2b144a14d42ce8a07042e043408f81cd11c6027c0758841102a20d416184e10a82051c3be83cb017d0036033800d004223f44ca4021809a008410b8149809a2cf2010c021040a02e4072c93902190086102800d009a26b40108a0701ca4064073c429144903960268217021a02e46048a2b040a28cc00989e91846275c5098a25085227e400fcc4d13f228ac51985c11f6e2b540208895113232a464a8b6d107a06f42a084590ab6051c00f4021809a148459e400d804200344ca40df809a1a92010c04d13d202e40488021098a004c5098a1d0b16019c5198c23040a07b406f89ad02920ca459240df80260cf440e86f70e761842039c67f03d2079a033c97b00ce00361a0804d001a1a92033c9d70026284c033804d13d2308c05c8a33132a010c38d89ad0d4a28942e08459100e2b3459e8217085236d40864067809a27a40098a13190632644ca871b135901364eb8067009a01cc5d440678026284c0398a1d0b1601344bd89f900ce2654072840280e7019c039899480cf0f4c033407380ce180455689ad0026284c0df82d7009a25ec19680670c021cec70e89d713f2010c07480e715dd019e033807301be05fe3028b2c81bf004c0398067009a144c06f833716060056402850b0a1e05fc00a40df932a01344bd832d017228cc009807313ae144c0338a13135a3a1c80182d701be06c4101867b0a1d080e21584431ede40bc40485891815037e4d682d7002602e4519900314263a1c4ca804d12f60cb4039851300ce080c06f850f0a1a110c222857d19e23ff4817859d07a1080e4ca8073009a25ec4eb80431c3e3922039c0b9146627e40338a2b009a25ec26b801314263edc03989950c0a0d044eb804701d2073410189ad152e0b5c19581e30fae0fcc190842f10861f6c5f68813107a225462084fb028e2a7414c86dd08ee153c41581dc84070e045258c5c839b181400980b91466043408f8ad50b26142444a8a0708562fb406c8c270b3a3caa039c0b91f6e27e4033804d12f628cc0e6867504b61674039832d01d207244e181b10baa11ac490863304aa0e0a0e4c1c91bd901ce03380b9146627e47db81cd04b628ac33e867f00e5074e4128b6d18c620e41d9863b1c1501ce4fc80b90042132c2ce8205009a25ec7db8a330026284c46e832d01d23104039859310420ec459a81dd0dce317416a89ad1d0e209c17f80b304d90736026897b01d20cb451580131426081405c8a3300ce135c46e81cd112a225c6548bed16da318c27884ff09f62a644e1890d0dba1b8426784cd03d20794013822b03c2080c0ee87f51d0e10bc20a85b2839b02e43868a3280cf02e450e81d317520136009851900ce081440d8a8513ae18340e68847135a086c06c8d650dce1b1c026421b85ae004c5098a1d0b1602e44df8a2b11ba00842288895112e32a45f4877918c62a7c3a587ef055a086c5ec41cd8026284c0338a85143a162c05c881b0c1a26fc51589d7040a237416a85c1039a00842288895112e2fa43bc8c630e961fbc1568bd904d2086e3e182ba839b019c40d860d13ae2a1400985c1017228740e986e51426162c4df8a2b0a3228cc06c8a35039a2d4c2158be111e2420431a8ced176a270c432859119522fe20e6ca1d0b1628ac4278a7b17d2210c44b886517f2291c5da89c30c6a14142ea4067932a14640098a13017228cc0338a1d03da374439d8a2b169a213c1588a3f135905de12b858680cf0ac44d682d7132a0ca40098a131d0e14640bb82b1017228cc05589c30cda18044eb85c1135a0b5c4ca83291456146407d87d5101220dc43188931bb607343658145190e1c3433a825b205e08b422180670a1507364fc8fb7028e161c3f284e504ae10245a74177966a394a073c27d1449004e07380b9002628740e681d307a6)) (q (ReplayFast.packedGroup 6 0x1ffc18c81f1033a10ec1a8806d024d02c6007810d19922db444a80b115aa008a058c53918020032051c0e9001e043419580a31882006c052c0070392008a051c32b09de003c08688211052000c3ee800d1aaa13c46518af5074615fc0cf409580ae27c2046c1230119024e003801a811b14dc22a408588d60fec0654083801e259a02ec55d0ea9015e02b804913e6144c64f8341131d01260248057800e328c02d8c428093012400689f3059e08143948e1d0e3a1842025c0030fa901264f98049073a25d2024c51303da003c086832d203a269c272800317321f5402b400f809202344f9804b0092263c0078049142e1f2400685430092278c041873b009237444ba805d00922b944e84083811a012409c89f30f9200340498049011a003c01181072172224c582805d0a92028c44a82f30052151c0418539003602140de80b1012a25d41a18519061902565b68bed0f96329416b80fb01d20cac0808d9305e20c8417f80a107f2133c0cb820c810b1f240068049011a003c0498023020e42e44498b0500ba00a4051889517da1f2c02582d719aa19a41f4877902220ca426784cd03862afc07480a10642079410640838f920034024808d001e024c01181072172028c44a8bed00ba0e8c0628d55014a006c750835d06be0d4c373846d0cd204440e1404b80960214082404b80ba0bcc0468049010614643e483d3030206c406c8fa1202e13ac02584528107020c006834115c1020e046800f00921bec1a0835907a6327c239405d80ba01244d3873b07a60b3c006808d001e0124173808316620e0419b8c991146008c0da903b19aa01fc5c08a0d0b62210458e83a307d60d9c0b7811280bb012402e8095134d017608e8093011a003c0248473001a150c09e805c8227044c0c94093811a003c024873107721aaa046c08d01261cec0078dc71751024e3e4812f0126003c1a3800d0a8604d44f2830313c226144ef80830546267209cc049144104d604980490cd20a9400d8111001e2ea2097c3d3011a2f3400680930092036415041298a6a006a049c08501260172051c54300b9024e2898e431f42144c04980a309cd047602489a68127144c5ba800f801e18d40498595011a08d44de40a98b2a14fc12884d903fd024e0078635009201fc5dd800c801f02a408e801b011a06c43498ffd0c02024c39d800f0db213d424d887e801f023445a81b10c02024c16483cd07ae3cc400782491575047629080a9059e00340248d7a815304a43c58049025211bc05482230046367408e4129801a04a4096c007054104a6054800d020e01241118023023b0fb4386404b9c7a012a088c5191dc619b2054c0a5003602347fe80490362144c0a28cdd095e143c221901509c902963e482a4813b258c620898681271814046804915ea0d041e98b030126165421a81810dce06ac3bb409380922bd400680c90541023602e80858a861f24006405d93c601260248217167a1cdc10940498d6a012404280f7055101260428d650b460d84024863107fe388c0428d6506c2168c024863107fe0b9c14640499aca0b9c042804909d613940a881d08093106420e805d149e1ad402480a9030206c4469851e80bb02a4042805d025220bc6518672810b02a404e811d1aca0b9c042861d06ce023420c8200811b13ac272815903a1021604e80a9023a3594042808d09d610640c58062811b0274054811d010a35941738c450a32023412782550c4e018c20c8591073a12a43368dd10d8a179c357408d8b4618c41ff84e4810b0274054811d0b461ad4024809302b203440aa8367035a1c1c09782550c4e044420e84e3014a00340428675004615dc0c1882f001e1a6c386832303d602342f54111813a02a408e8d65009216442548449005e1a641574093813a02a408e809307fe13aa049c09d015204742d186b50c62024c00d8d6506aa1c1c15240a58272097c344871718d90126054809d0d6a0124052812d0239029628984e500be10741fe90050bc9012608886b50152027413d806319ba0294024811d885a30142ea40498d6a044413d806319ba029428980a91aca168c20c846105ce164409a90810a623114221802f01e62a6c0a48175048e229c024811c814b02946b285a308c232b213dc1110d6a144c04e824f09ca337414d818b8dca10b41ff90348223144c054809d0c32062c30e8ef918ba17541b382b500c609ec28984e519ba0ff471e850f02223ed215ac05d02c90abe2bb81828153328c054418185420032054c00d013a2d8c05482a10127095412781b114aa00bc2518ea101260d846b240a9813a2d8c054818105373594052836a830302a404e86e505ce10b431983ff09ca14646228e3d0bed02a6275862310dd027614d835d0d6a1b9c2ce85891aca03dc59f80a9014a0d7c1a980c5077240ec04e886f09d50276651802300360e8c33a81810d162a6c04e81eb0bae1c542658eec8553006c65182a58a72003214dcca3001a0a6c150c53900350a6e46d80c4836716940d9428d89ca0744275427d821a270213cca99011d00262758009083e171c83a42778b4a29f2139c599113509c616e820c84a7000c6d9422984a60772113c4430bf21294114822684df1cb47828b4514e503761c3872d07720374390857511a509663968b9f16820c6a129c547012d092e2c1862a8417) (q (ReplayFast.packedGroup 6 0xea401f82b10da200844b6843317d62d2a010c6e10016001c00f8023001e04341d4803f0da20b3c00681070e6a149a005c03f003e0b3c368801b0016132c621400b803e00fc3688c090016008c167800d020e0ac439d8bc5001e04340108973131a27344f84021803e00fc3688c090016008c167800d020e228c007810d0042104c47140218016008c00d80011e8a2db444a801f007e1b4401182cf00420032005c01b007e302400f800105621cec5e288a3006e132c005897101be262a01bc01f007e1b44604809480170b3c006800f021a007c01f82b10da21cec5e282df1812041c451800b052625cc4c689f1104220a419680e915d21f7418f86891821002e167800d003e000401f86d1020e3024007810d0016015a00fc03f000200dc00f82cf0e76228c5e28c09001a300c0488543020e2a444ef89db13c2343c333401f807e0d3400f823b033d007e0068543009a276c0838001006e00e400f89df0c6e04ec45e800f021a1fec33f867d00b608442a383a90f6a042c5a58895112622646548b6d0fc620f4077858702be058416684fb1cb2304a02dc00f086d013601b8039001a007c2a189df0c6e04ec01f800f021a3a240118ced0446013425a401f806e016c00685430a72006c00f89e280b700fc19b81a3072e01d4381403780da00fc01b82cf18121a9201bc03f006e067c80e805b0a3500de09d89e5007e003c033800d019a0dbc1598037112e318c08c86c080cf346c000813b13ca25ac45e803f001e04340488071112a224c44b8899192a2c14631883d0422019c08389db0a36161c78b8187130a010c7348ddb0215019e033803e80e300fc0108067809a278a010c00f0042043201fc067020200fc57a808280cf00fc0118071001e04340068543133a000c4498021001a01c4080811510da1ab201fc071000e2cf4080873100e204441378551007e0d0c033870513c60db41c84067820209bc0888b0f0e62167434c8ead1e6a019c812848e807f04041378f0502222c3c398803f00e2327c28d809d077a019c24784a71dca01c40038b70813b1cc4375811d031e234a01fc10100e222d464e83430a3600fc03882cf001a150c080873b133a008c04e86010df226d428d409d801e0294086407f840e232a038c10500e20404007810d00fe2a143028b0f07a62bd40118bcb001a0ea40548107039a1c442c4859d1fc2224c41380c906e6106a03fc00f021a01fc4cc801a80ff040407280bf134e148407282cf001a01c408080bf00fe22d4193873b093a0414007810d0006239441088870f962a9c04f81bf0139039607286a9001e41940cf800703010396072811507ba158c08b411d84c60fba072c0e5022f003c08b821f02cd045e1528ca3131d03960008105001e04340728115019a328c1ee801b179612ec4d3875313e60f044ba83a51882010c41281d3101a39a208ac00f001a087c096819e81cb0414038800f021a268c5068ca3001a000c0728821000e0e7404f41058202003c0868105001a2f340558111955609ba082c12d0202003c086817f015501c6080800f021a17f40388731020a2cb4055410580e21cc40118737001a04042fe866d0b2a02a60838101001e04346bb889511262fb45b68003133e25944c08d9280e304042fe866d1c3a3cf4193800f17962c2c2ca825103c601c4054810d02221f5408280030aa23674089c26f0019044608085fd1c3a3cf4193800f1616165412881e300e2006c0868059033e1c741524105801e04343ea8bed0006225400682cf19461c741118be5004502a64cf8a65083625942ab8bc880e304042fe8b0b1c3a16541288dff083a02a40f18f3d064e003c0868007019a008c038800d00b21f5400189a68203040408283d3000e020a082c101022a04144288101001e001c0118111019a003408681130bad04560808007019a00340118001020e04544cf89a5191a26a208ac007019a0034011800f021a044e0fe8893046104160808007004602440078104822304040038023019a0034048800f0aa2041c01581058cda2cb412e410182520404521810480b7016c4f141058252040468d800c8203006c000800f020a067c0c082cf19461c741118cd5179604041ad8056820304140cf818119461c7466a8101073a006c007810d031a27c44b984cb0505041600d82a5001e04341d48101003600041678ca307ba2a941118323002227ca080c01b17520f7415240a3891a0032000c001138e01b62a1800d019a04a2000c06d1392000402d89d0800301b44e4851300460004368828b001a028c2f582a10197144c19b830c816315442aa81150035028e03689c90046000400ac3371606144c292860501460052000c06d1392266c05887370e76032c581800f021a00041df840e8197003c086899b01621cdc006800311261f5403689c9064e1402058c00f021a266c03689c9160202961a080008147003c086839d056202aa036c117001e0434036839d07ba008c00683a90e22224c00182b1133501b6036800f021a0b7c08b898312d203a419680a30036132c66489cd1052067c3ee873114de0c841d181ed139e3ab44e840a3801e0294086406d801e043416f811707a625a44e988b901d2028c4cd80b10036001c0668023001a0ea43888509112a224c5f68b6d160a1f8c61384fb099e133410885490f26) (ReplayFast.packedGroup 6 0x434052416f8a72043409d801b051e349a0b6c0370ab605da0b4ce5f0015059e1cd80e682c30e8c1d483e71dee09f20afc09d0cb60db41b9854304fa052c01941598c92002a0aac785014a040c573411f8abe157438586bf04d22c4408f812682a3001c005414b822e0eda0a4c10301490516086862a827b1944005413b822e006a09cc02b0656008a09bc0c507d504d609581228263166c675412f8b3210742e4400981a60022095c113020e00ba094c0a52092006a093c1c5057d003613b800c803714c400d41238a5a006a07bc0f700350476531801a823304ac00d41178262006a08ac1370035044e2b6801a821b11a400d41078ad2006a082c46b0035040e231801a8033167c00c844314d504062cf822680e70ebc0394025804a0e9a078c081053d0396304856a81bf165407840d98b3e3d82066c6e510f9032e23f8400819316744aa40bf8b3a19aa058c68f0cf102a632a814a814b14ac00d40a38a66006a04fc04917b200fa000c001089d02760008466812b000423d4069800201a2044c0010111024600083e0810f0004043408580020af2041c0010b4d01d600086a280e300047c1406d80023662033c0011fb101960008dd880b700045c540578002264a026c00111b101260008a288087000439e4041800228ba01fc00113a900e6000851c806f00044fb40338002279a015c0011355008e00089788043000430a401f8002286a00ac0011421004e000861680233bcc27540078002004450880131436162c003801b006627dc26584671c5202244138821171e2752009c0330e661a2466282e51e6a15e2008c01300221a2432482770b2e18ac032800707721ccc2b88af7186a3b3c294401380261a2464740138066165c34486490c56004400384a30ade38e486540118c9216aa007c42d0025003631680650c55002e511800180820054000800b144100060068001097600fc00f800f0022002c003802300420cdc0868d77112e0054111802b141a117c2fe81cf14d610ac58c402b8022002c00f803f066e165406c8b8c802b007c01f800f00220ac400a400d807e007c00780110562003400ac59d0dce41540428924801b033400686370002001c01180150016088c7ca4011802200ac00d4011802214e4051402b802200544f8803f003e003c08680070562008c4b9802b08be00dc4c6402b8022002c00380cd001a0004011801513e2286401f800f141618dc0ef87fb0cea35a401c802b0f3621bc83b87768073007c01f833700c242d40878925091500ae00f803f18f6003c1bb8438802b0044005803f003e0cdc000800f021a144c581901d0516008c0068015143212ec01580cb0616282c31b8d6919ba01dc67686750bdd00ae01f801f0a260a2c0c04015807e005400f4021803e00fc19b800f0aa200842898b031d16407401185550036201401540218aa20044083818d0226041c01c8d9c8023002c01f85d3004208140268611009202c400f800b004208142e9804d0c2200fc00880cb0083006c03382a48023002c000802100ce012402b800d0022010c020404980ae00842e9801f0092067a02bc00b0002008410285d3009a184400880570f9e006c265840280af13bc00585d300ce0034083800f00b60004033800d09de015a033c34d007d013601f801f0346003419b8b03020e13242e980230016003c026805b912a08c2026c001009a00fc00f81a3001a0cdc5818057820e00445b68388809b00fc00f81a3001a0cdc58181070992008c01080010022010c0058041801e04344fa88c10cee12ec3868041112a225c44c8c9518c620f40b487bd052d0046026805b0046174c066806d0022006a026c00b0002174c02d802302da01340068c8d12da015c150404d803e0ac401f40218ba600fc00f802100b60134726828b0562002c00f803f12c6117c0e140578016007c01f82b10196070a026c02100b6008c005816d191a0002008c05b0046002c0b680110001008600f803f066e00840268057000e006c39884cb1602261a02bc001009a002c4c884bb115a008436e85d30046019c33b870d0eaa225444b889917d23904631883d0bb201b435f8269001a0a2414b404d804203ec2e9803f003e117c026807100ea015a038c04d00460004007810d086606da02bc023001601b40f5404d807e007c19b800700361cc402684cb1602310a010c5d3003e008402b85d30042008c036807101f601d62e98ba9003d01c6005801f007e261c22f81ea80db002c01f801f066e0004007810d19461cdc1b78b01056627d41d484bb2079019e01f801f066e019c066873716023672033c5510046002c01f801f066e003c00681070a262c0c01582250776040a010c00f021a016c01183a90041016e003801b054a0136600803e80730334006402196b20002005c03f003e0004007810d0e761b445e2800b000e008c1d480390042016c0268b59130d016e01c80210016001c00f80010046003c08683a9007e0ac43688b5912d9013601c81ed004200040058007007e228c00f800f0da2008c08683a918120cb42018413090100e60058007003e008c01f8c0905621cec5e286d1001e04344b9898d13e200de19682f88043002c003801f0002008c007810d075200fc158873b178a1b44010898712c610cc074850880431b740058007003e0004011800f021a)))) (q (q (ReplayFast.packedGroup 6 0x1b942d180f706d1010e02181031a26006c052817b013100b607f806b003a04e40168033019e1c1c573800b02361674081862b0036022c05240cf819e067c035801d005a00cc5e7827d0272002c065c0490aaa35dc44c883d11261f8c44a8b6d075200fc25d802b05ae013407d811b0e0e00dc1b681470996156c45585870a6e0d240b6824307b100b629a80ff00d60074000800b09ae16745e7804308961c1c57383990206122468980cb1e6e00b207fc0cf033e01ac024801d01fe2f3c13e4135821a031207fc03f0976007c33b86fb00560b5c0268001040a0ea45d08ced112a224c44b800b17d21f8c63180050fde2f6413480ff00660d441a481430a820c1c3a582e281ff1afc1348287158e0aea073c5951895033e035801d158101ae0c0806a8187072c0fc81b280d7067c02080490056007409c800100d600dc067855f0aba039c07f81dd1aa2224c44b800318c609f4024803f0976150c061803281ff00740158041033e000409c806b006e033c0738049007e12ec02685490a8e025c1bc863f0ee5003e56f859d04ee18ac0868105020603140178ef7001d039e2af85550aa2012433a825b0cee1c2c04d801f0b3a01342a485470246025c090800d0c7e403c13e40cf8092010402685490a86151c29c8033019e025c1bc80290c7e220432d8acd07521c3413e800b0cea19dc00f859d15be003409a40cf809200fc25d804100fa224c44b800318c609f4061867504b619dc04d801f02ba167456f8145005d030e28a888d0d7e002c00a82b31c8638443a0841f01a2031c0318ef7038d026e33f819a80fb354454e819b0e1901ae024803f009a03ec10285590a9212ec0358587106e20d45828acd1b96217c0148d51045101ae25d807d1102218440380290a8e025c050854307b21d843e087f900d6011415d88731a2901f65668dcb10be354412b40438b3a1a6c0a2401d827200740a8800102720074021804100fa02462a1803280fb000409c801d0086067c03e804100560c9c07f82d10c6a002c3268a5d032203440b080910cb60db41b9827d0a72030a048c5510aaa02943cd84ec81030ebc1d8826080fb000409c801d00860104168802b00fa1ccc0cf8543006614540058635064e193452e819102c214e40af407d800204e400e804300820b4431a83270016001c3268a5d033e0644073815302c20db432d85390aa2048a028c42f09fd010e1688b2f0e72059a00ec05109de00740cf80ff007e012407d80150c6a0004102807d0dba010c25d800b023600cc04184c7100216bc33b867d10922ad45d78459087a01143ff875e8087014400e819f01fe00fc0008327008501f6028801d033e03fc01f8001064e01f4021c0410086150c28a803280fb00fc024800101fe00740cf8051097603ec31a8205016a01f4404886311262ed454e867d04b6042c08d875f010642ea03ec05101fe00fc01580150c6a002c08d803301060242021c049097600ac07d8205008219a403680430b3a01f4040802f030e0a140fd869d030a08cc2fc842b0136000c3a4827c8137202441b889308ae393c54e809a8103020422280cf0a15061e020802b0c6a00bc16281871126063203ec07d01e61434067c539025502660178f1d017d02464218ad705ee2b1203fc0ed01d60242028c01d033e000410280ff002a00ac01b803f05ae01240268635016a05fc02883b10ace33bc0768895112e32a43e58bed16da318c1928c2b031619dc0fa87a50f46033c3df86c1057601fc13385b106020264136418b809218d406786b682ff12c433e8c1f10e902d631a867f090a3542028c01d033e000410280ff002a00ac01b80b505ae012402680fb0c6a042c0ee877d0f7e033c0b7817f09861334267822b037216c4420884b10862b343e888630d82049c13380510d860c020bfc76f0ef229c463188950b621b040e0812682df03ec0ee8037009a1b74005826d149e03ac09f825702d300dc04e89110b0d033e01f84bb009102d601f82d70092013431a8041029a05a45668a5316e633bc43a8d51021606840ee87bf0f4e02d417a81b903821bfc0fa8127110e34140678779099a133c04840cf8dba09b407583250e1613ea05ac04910ea042c3df81dd008200fc0268635016a033c2db837906f6210c093809710c612dc36040b5808200fc02480fb0c6a104420680b500a20df412b888b097615647b140b582160134047837b0dfe221c65487cb0b620c042c7804d0216024405a808e82d32104440886106fa1bfc17a837b0b6e104404b87fb17661f0433f82ba803b024c00e81598a72010200ec00b003a308209ec259001504de2a180408187045c26a815b01860466082801a81ff0564015832b004603fc0c8816881ff04f40bf8043008200ac0b78635064e03fc4498b0500061bfc13e836d026d03fe09e817f00860104024819f00560b5c0b78001064e2a740c682c5005e03fc1f581190752062c13e41198e22002c2a885551cbe046409140ff8c6a0e8c06287110e1e125c13e800b0aaa19fc07f81dd06e62394807866f1cbe1e5c3db88871cb204fc3e58da1060106361f883ef05020e8c0628711074215442aa81530245062e1c28168830f2c1400186ff04fa0db41da83e682df05bc0bfc17f030304b4020417f8cca0e6c610416f82b20c9c0058e5f0ca20104021816e82ef) (q (ReplayFast.packedGroup 6 0x24396806480130014004800b0ca22f3c0334009833e00ac16b800500ae000400a800b009e012400c8067006e04ec2658073001216342c7803709960274026803f0976313403f8ce10b2605a45b681d30762095c41c814680130e1c5d38a3a800b198400280090e3a067a004c00b001200cc00285a90df6009c00f85ff00ea01c2013c053013a00240198037004e18a401f4009800a02040054005801600540048053003e00dc024803f000a00cc04e8b08804f014c019803716da225456a807504f90026005803f002a014c01b804d0092029c0cf802701f6017c004817b15ce000403c813b0e0e30dc13e8635016a034456a81c902fe13ac44a80ed01d61024654818103b901e607d805f02f600ac16b8049007e12ec029809d006e132c62680790106209c4108837028e05b2041c04900a600dc01f84bb01f6017c0bd802b05ae01e42658c4d002a163c2c6807f0b2605a40b1816f0e0d01e61d7867f03760a240f3405f809200fc25d8053013a005401b804d040a00cc04180b7098614d4075813b04fa2b544718895058632543af90ba804f029c03c803f033e014c01b802301d202dc6df80150056000402f8cc9004e208205bc053006e00cc29a847502762db40a7827c811b005401980830fd9014e3308053011a40e4005408d8016014c0bd80530066023400a801f0b1601241cb8c21033e19dc01f82211001023603c8053827a002c00cc05300ce00643288bce8033014c0338019011700cc03ac5350275014e0298033033e00ac024800100ea007c04585a90a6a04ec13e8ba1112a225c3e58c63017a00fc0248677009a1bec25d8bb504d21504171408b8092067c00f867705ae013400a858b011604ec13e83a91742079c44a889703e232a43e5877918c62a7c05e827f04f1022e2aa808a80eb0004029802b00ea17fc064808d02560552046c535006501d62ce82d70066067c024804d002a00fc03a8535027609f405b8843166a07dc04680bd0dba09fc1c585ae816f1f544048893031102364218ad7104e15042a280b680a7001408d80010046020400a8065033e00ac024803f00be12ec2aa80dd004f1fcc59a8843033e155402484bb05ae013402986dd09a613440a2802704fa35dc2e88899107a161c07e852305fa0bfc75f826b0119009e16b819f00920e1c5e78c370c6a04fc01380cf004903762ce88371126161c38687111aee061433a83a304fa0e1c08085d480a7067c2aa82d70092013459a882700a609f42e8853b01c20b0c136838b004d014e16b819f0092013437d8347070e2f3c61b8635027e009c3f5826d01ba39f4029837e804f01f444a889717da318c013809b1769037613680970166070417f40a784de0444782872d0d32167406e8f35005e129c0a98918814b038c7de81a503b5017e09d800501ce167402f803915ce02943838c370256140c37388cf014e1a7441940198026001400c859d0ba9020632880810009056e1cb87b882470cd41cb8fbd01a6038c02e800502f624946ad8b810026378432c86310f663942056c12b015904560098166815b05dc0918115005d029e05680a70246006c0ad812b0c42186c1ea8ec882770e1c3838c37027604140868621085a03146b5418184da16ba073c4e501ce139a0bdc079000902de27083cb016e0b0a0b3c59d0f661b9a0b0c5510291057e08e812282bb0b6c13841539dca1a640fc80130be1051631c8bac81cf1e6c09440a581ce048c05285151c7a430209cc1030036005e00b8115105d03fe275879b0035039e55480a4819735940f78312818f2f9c37340998072139a028c56500a10206073841f1f850026004800b00bf018402f8c37149e16741c3804280130024330805f001630dc527904f070e067c065827c801301840048397066a034c03c8d5a80bb1b942d285a30581016e4808129062900ee0ea88bf0a7900b611c830e803b006c052817b1901005e08b80f51b1203da007c6750092096c33b800f003d000602d805d013a0264049819f006e00b401f80010cea002c343801f0e1a10cc00b889480030004005401796da2fa406384fe800300b400e8001002e007c36b8be2802f0264049802d009e010401f805d013a067c01b802b009a007409c80fb00020c9c2e984330076182400a8547002e20e444388950a920df40408b4a802f2db45f4801709fd016e016800100b603fc304814481ff0264049803f0dba017404e819f006e00b433a870d112a2db45c780fe828b00b400e800105a21b5424c85890c56002a02dc589005a007400080150016162c02d801f02871b5c31540ff803e1a1c00540c7862e178204cc02d0a721984020405d805a0544193800102720074016800b08fa007c0278041033e00fc015804d013200ec30480150b1601742a381590a9203cc0638a9d03ba025c1be8643038232aa063c01d01ea00b40278041005604e4449800304fa09dc2168e2701ee02bc063809081eb04142d1862a81e70ebc34181f301e9033e0e085b080770b4401d86d48133013c0208675105e1a2c10c818f01e609f40628099030614e408a4099808214e4089403b809e0104168802b0932026402f8061097a00ec13e82190cea033a01dc2d1018a033c41786c90075033e3178d871a96165c0d382368133126424f86c90c5e352c11b84791121022e2628aae80d7) (ReplayFast.packedGroup 6 0x403084a50daa01dc7f884ea80c31a4425e86d4803300040fc816a800b000449281050dca0b446c180190c5609d439582a70c9a0014366823c8087000472f80d509d610740ca40298002010c03080630af600a2031c001079213aa030c0010b2a172405480cd01ad017602a85fb0b2a017202fc00100aa17ec2ca82ab14d5017639980b101e207fa016c0010cba0e4c2fd804500c603540d780df0b2a13ac01684e7083a0cd4492811d007202bc2838a6a803b00040698e0d1f7a13ac3cd801c80770004199859d00860e4c01d810e80b700042ce80430c5a03d45c089251fda0354126807680a30004343859d007a050a025c0010d0e16746b4819501b21294082860303522a32021c59d00c2010a022c0010b2a2d2201dc001020a016a014c001083e10742e280288057000419981d504ca035472f803a8053249403b8fec80430004081812903320c42007cb3300010036000833300ba0b443738d69124a036c082890101c63da2003c12b0291000e17980018002005c0208091000616a4003819f009200ac026804109ae00fc25d802100ae00a401b809d001a2ee43fd8895112e18f431f87cb192a2db463180ef0a921afc05086fd0ff2057417d8215048100360108007000600340cf80290016027403385950cea01440228039008214e4007804b0caa059426a4051870a3bdc52f8e5f083e2412014c003001a00840338041001614e402f4021800e0124001800d007e12ec0cf802b009a01040108037013a0b5c0328bb9112a224c44c8bed16da2c1441e85490052161c2a387e507b203a40288133052d0196015800700060034010809d0082067c129827d0bfe19d412d80c31a063bdc02280390097096c020853909ce390c007854b1cbd011601580070082067c129827d04b6010429c800f1cbe06440a54021833e0104010821904fa14e42ff805f00ca01a2010c5ff008219d412d84a5024a176c0f1827d00960162006c00d00ce000c0208091000e008441f800a801b01040488045004601040038049003e00fc25d8205033e19dc015804d05ae01b454e8d5116c21c34387810b023e219443187cb160a2944014800c808b00ac16b80fb0082001c024801f000600fc25d84d7040a067c33b85a9009a01b454e8d5116c21c3438781090216047c3fe875f10ca011464a8547048101b6024803f0976013402088951126225c5f68b0518c601b42a48029013e082c183406d98ee3b3202fc5db020a1192004c567075a1c42003c00100be001c004405f825a0022013c1fb058d0026013800900aa017c005405585a20154005406988ca23a202fc29111be2c8202ac5fb0b2a1a1c02a400980120042006c547011d0026013802b00d202ac13e801f033e002401b809d0016003444a803f16da3a7c02f400984fa002c0048040801b19242cb870d001a1c42034c19f00d201b4005406984fa002c30485970c92083c098812f083e01a407285510aaa057a006c4f7074619d407c800d03b209cc6c6842d070a0d92036c6090c922cfc097842c80ab192412540278006005e01a80928007000c01580150022009c02080490c6e00dc04e819f009a015444388891102222c65487cb16da005c6318acd107a0a6443a82d700fa33bc03681bf16ae16c417f837b0dba09b412280b302d901b643a8cef02161efc31b81270d8215241224055808201240a68637009a135c1be85470a92023c04b80550f461ff403688951126225c6548bed16da318c16b806f037e137c03985b119fa0fd436e858f02fe01fc27d406f8f8201bc35c8d47057501be33f809b03d20ec418e406d808201241be804d0a8e152404b807c804f000c04e8041004e009413e4027833e01a40154025801614e402f4003802a0094029802b00160104001827d0b3a14e40138255017e04142ea40278a7202b2001c041009241b4001891d110e1f544498ca9033e01040a6863714c233d4013406984a60102012c00b008200240088015004a007c0cf802b008209f400187d50156180c05c864a800b00140ab4065800a10d2029c00500d901060028040804b002c002819f0082135c01280098a72002201ac00502b100260298009018a041c01a4025800a162c0158041009a09f416c800306e6213c4498493052a29840d0806f03ba1dfc3dd802500ca1bfc0428949110e220472c87790fc23c940a086c280cb15240324025800a0104015827d06e601342a480650dfe02144a4888701660704654802480cb190c117405f8012014c09a801a80a7013c0048ef706ca0464216404f8c9a04e201ac10d0145001e0028006804f0ea402c84970406086a00cc1050c6500460028010802f0de40e087f6802304dc0194007800e2892004c11714ba005a002c00900323004005839f033e009c01180050aaa058404a815b20ea04140084027873e1984091400580120064600800b0cc2067c060827d1aee22545f6839f000a01a41d4805701120cb45378115006d0066004839700321e1400540198066001402b8009072e0054005804f009230840cf8019011209f4029805f003e009c04e803480bf19dc5f94035801200cc005804f072e308400c827d000a067c0298069006a015c0118115139a00da029c397009e30840cf80050092015c36e84c3006e009c00f867719f62e82013c00502290066045800a8013))) (q (ReplayFast.packedGroup 5 0x34009800e8003000c0068013007e067c00780070082001402680150c6e003401b817f04fa015c01883a9013a1fec56a865b0cea22641b6837500b620f400082970045003e003800d00fa299a006c035000e0254008803b000d00260028041009a221c44a8008800f005c01a800b000a007c01f819f000e323401b4007800a007c006805703da067c33b8011001e008c1968085000d0036001805300560042003c27d011238fa002c049000701040488003000a17ec03c865d00e6020c02e819f008a015401680070132000c00285fb00f21974039808300bd001e0388075001e01ec6f0827d006e10ac1d48172800b05440208025000e015c13e819f000a008c00a8089065a006400682f9006d0066020804d065a0ea42aa8d77112a224c5f68b05063a2edc2a38df30a920794070808f01420ab416188e2801b00340014007800a001a006c04b0015001e001860300c60b4400c8047004e3df411f802f00720182002c151008214e4020800500ea09f40cf83a9000e003c04e865b06da0072003c0030c6a002c343805a800b000c028800a8007054401a800b000a00f400140058016004400186490b2e01bc04b841d020a024c6894003808214e4020809100060014032800a800b000c0338077009e002a001c011011209f400a819f003e000c02b81ed000a008c0078037013a2b54043889517da2fa461384f316a10016020804d002a03cc0f683a9065a149c0f387d517da1a044218895113a151c2a48a610815000e020804d011209f400a819f003e08140028037013a2b5414e8087112a224c2678bed160a151c6f98549011e02ec0f087df03e2016461380e9000500160cf800b001e011c031800d00f601bc0828005105e1a340898007014601cc717817900d90036031827d002a01dc081864d00360034010812106da21043f08cf880f301a4040865f00f101ae03380a5013e022c2cf80f701fd01960338065014a026c5c0806a810b02b41da82550109029603386e680d716940354001814a000204fc0c70001026e0658000812f0654000409596720002049c4830001022e82a8000810b16040004083835e0002040c977000101f63d9800080f72494000407983ae000203bc07b000101d6842800080e70e4c00040719e520002037cd69000101b63bd800080d30354000400380060cc2033c2e7000101961c0800080c70ccc000403d98d20002004c009043900ee000803d00750186000822d000201ec18484e6805f00040178061060a13040be81710ef500be000860300c21b9449283051656110c0178511084e05d43bd4061800200f4168860300f601842f686e680c3) (q (ReplayFast.packedGroup 2 0x5c01a8007008200042a1806b00650006000819f000600dc020800504fa003400a863700ae00c401f817f006602241d48009011a32a45f6858d0b1e2b1403f8c2704120c7a000c00500820004006803f04fa067c00a863700ae000c01b8561099605fc0188d7711c622542c6858f16da01fc6cf40038006) (ReplayFast.packedGroup 1 0xb000e025402085390082024400380010b3a00a43298e5f00e601a404180428003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h44 h46 h48 h52 h53 h58 h59 h61 h64 h91 h96 h100 h105 h112 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z949 u91 91),(R Z4135 u53 53),(R Z949 u91 91),(R Z949 u91 91)⟩,(R u65 Z1676 65),Z2678⟩,⟨⟨(R u71 Z313 71),Z3873,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1103 70),(R u70 Z1941 70),Z2823⟩,⟨⟨Z533,Z3958,Z533,Z533⟩,(R Z1294 u58 58),(R Z2196 u59 59),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u71 Z732 71),Z4034,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1508 96),(R u48 (R u46 Z2437 46) 48),Z3417⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3718,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z978,(R Z4158 u53 53),Z978,Z978⟩,(R Z1741 u100 100),Z2736⟩,⟨⟨(R u1 Z386 1),Z3898,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1144 71),(R u71 Z1997 71),Z2847⟩,⟨⟨Z580,Z3976,Z580,Z580⟩,(R (R u27 Z1346 27) u59 59),Z2276,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u65 Z821 65),Z4054,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1532,(R u121 Z2529 121),Z3495⟩⟩,⟨⟨⟨Z141,Z3775,Z141,Z141⟩,Z1004,Z1784,Z2770⟩,⟨⟨Z443,Z3919,Z443,Z443⟩,Z1190,(R (R Z2062 u100 100) u112 112),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u6 Z638 6),Z3996,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1419 96),(R u48 (R u46 Z2340 46) 48),Z3318⟩,⟨⟨Z863,(R Z4087 u60 60),Z863,Z863⟩,Z1576,Z2579,Z3546⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3826,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1065 6),Z1884,Z2793⟩,⟨⟨(R u27 Z477 27),Z3937,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 (R u27 Z1231 27) 57),(R (R Z2141 u44 44) u58 58),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z691 7),Z4014,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1471,Z2394,Z3352⟩,⟨⟨Z897,Z4117,Z897,Z897⟩,(R u96 Z1629 96),(R Z2620 u59 59),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3653,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z953,Z4139,Z953,Z953⟩,Z1693,Z2686⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3877,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1116 7),(R Z1952 u110 110),Z2834⟩,⟨⟨(R Z551 u44 44),Z3962,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1303,Z2214,Z3211⟩,⟨⟨(R u48 Z752 48),Z4039,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1512,Z2488,Z3433⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3724,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z986,(R Z4162 u60 60),Z986,Z986⟩,(R Z1745 u100 100),Z2745⟩,⟨⟨(R u65 Z405 65),Z3903,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1152 71),(R u71 Z2003 71),Z2854⟩,⟨⟨Z609,Z3980,Z609,Z609⟩,(R u27 Z1377 27),Z2317,Z3291⟩,⟨⟨(R u65 Z830 65),Z4059,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1547 27),Z2541,Z3508⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3782,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1034,(R Z1795 u100 100),Z2780⟩,⟨⟨Z453,Z3925,Z453,Z453⟩,(R u96 Z1198 96),(R u57 Z2074 57),Z2893⟩,⟨⟨(R u6 Z650 6),Z4002,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1450 u61 61),(R u48 (R u46 Z2345 46) 48),Z3323⟩,⟨⟨Z873,(R Z4103 u100 100),Z873,Z873⟩,(R u96 Z1616 96),(R Z2588 u122 122),Z3564⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3830,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1073 6),Z1892,Z2800⟩,⟨⟨(R u27 Z484 27),Z3942,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u121 Z1251 121),(R (R Z2167 u105 105) u122 122),Z3095⟩,⟨⟨(R u7 Z703 7),(R Z4020 u100 100),(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1479 u125 125),Z2419,Z3375⟩,⟨⟨(R u27 Z903 27),Z4121,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u96 Z1635 96),Z2627,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3660,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z959,(R Z4150 u60 60),Z959,Z959⟩,Z1705,(R Z2696 u100 100)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3881,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1124 7),(R u7 Z1968 7),Z2838⟩,⟨⟨Z556,Z3968,Z556,Z556⟩,(R Z1319 u122 122),(R (R Z2222 u105 105) u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u96 Z777 96),Z4044,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1517,(R u57 Z2502 57),Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3749,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z995,(R Z4166 u60 60),Z995,Z995⟩,Z1752,(R Z2751 u125 125)⟩,⟨⟨Z421,Z3907,Z421,Z421⟩,Z1158,Z2017,Z2858⟩,⟨⟨Z616,Z3984,Z616,Z616⟩,(R (R Z1401 u32 32) u60 60),(R (R (R Z2327 u105 105) u110 110) u125 125),(R u96 Z3297 96)⟩,⟨⟨(R u65 Z837 65),(R Z4078 u100 100),(R u65 Z837 65),(R u65 Z837 65)⟩,(R u27 Z1553 27),(R (R Z2563 u52 52) u58 58),Z3514⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3787,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1041,(R Z1821 u44 44),Z2784⟩,⟨⟨Z460,(R Z3929 u53 53),Z460,Z460⟩,(R u96 Z1207 96),(R u57 Z2081 57),Z2906⟩,⟨⟨(R u70 Z664 70),(R Z4006 u53 53),(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1454 u61 61),Z2382,Z3328⟩,⟨⟨Z882,(R (R Z4108 u53 53) u100 100),Z882,Z882⟩,(R u96 Z1621 96),(R Z2593 u122 122),Z3570⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3837,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1089 70),Z1905,Z2804⟩,⟨⟨Z504,Z3946,Z504,Z504⟩,(R Z1263 u91 91),Z2181,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z717 71),Z4025,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1487,Z2424,Z3382⟩,⟨⟨(R u27 Z913 27),Z4126,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u96 Z1639 96),(R Z2641 u123 123),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3710,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z974 u52 52),Z4154,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1724,Z2727⟩,⟨⟨(R u1 Z370 1),Z3885,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1130 7),(R u71 Z1988 71),Z2843⟩,⟨⟨Z575,Z3972,Z575,Z575⟩,(R u27 Z1333 27),Z2265,Z3246⟩,⟨⟨(R u1 Z798 1),Z4049,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1522 96),(R u121 Z2522 121),Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3760,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1000,Z1768,Z2765⟩,⟨⟨Z433,(R Z3915 u100 100),Z433,Z433⟩,Z1176,(R u48 Z2025 48),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z625,(R Z3992 u100 100),Z625,Z625⟩,Z1415,(R u48 (R u46 Z2332 46) 48),(R u96 Z3305 96)⟩,⟨⟨Z854,Z4083,Z854,Z854⟩,(R u96 Z1564 96),Z2568,Z3522⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3816,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1051 u69 69),(R (R Z1825 u44 44) u52 52),Z2788⟩,⟨⟨Z469,(R Z3933 u60 60),Z469,Z469⟩,(R u57 Z1223 57),(R u46 Z2122 46),Z2910⟩,⟨⟨(R u70 Z676 70),(R Z4010 u60 60),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1462,(R u48 Z2388 48),Z3337⟩,⟨⟨Z892,(R Z4112 u100 100),Z892,Z892⟩,(R u96 Z1625 96),(R (R Z2616 u52 52) u59 59),Z3577⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3854,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1097 70),(R u6 Z1924 6),Z2812⟩,⟨⟨(R Z526 u91 91),Z3952,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1286,(R Z2192 u44 44),(R Z3104 u122 122)⟩,⟨⟨(R u71 Z726 71),(R Z4029 u60 60),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1499,(R Z2430 u112 112),Z3388⟩,⟨⟨Z928,Z4130,Z928,Z928⟩,(R u1 Z1655 1),(R Z2646 u123 123),Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z950 u91 91),Z4136,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u65 Z1679 65),Z2680⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3874,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1105,(R u70 Z1944 70),Z2824⟩,⟨⟨Z538,Z3959,Z538,Z538⟩,(R Z1295 u58 58),Z2201,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z735,(R Z4036 u100 100),Z735,Z735⟩,(R u96 Z1509 96),(R u48 (R u46 Z2439 46) 48),Z3424⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3719,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z979,(R (R Z4159 u53 53) u60 60),Z979,Z979⟩,(R Z1742 u100 100),Z2738⟩,⟨⟨(R u65 Z396 65),Z3900,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1146 71),(R u71 Z1999 71),Z2849⟩,⟨⟨Z590,Z3977,Z590,Z590⟩,(R (R u27 Z1347 27) u59 59),(R u46 Z2281 46),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4056,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,(R u121 Z2531 121),Z3498⟩⟩,⟨⟨⟨Z161,Z3776,Z161,Z161⟩,Z1006,Z1786,Z2771⟩,⟨⟨Z448,Z3920,Z448,Z448⟩,(R u96 Z1191 96),(R u57 Z2067 57),Z2886⟩,⟨⟨(R u6 Z641 6),Z3997,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 Z1420 96),(R u48 (R u46 Z2341 46) 48),Z3319⟩,⟨⟨Z866,Z4088,Z866,Z866⟩,(R Z1586 u91 91),Z2580,Z3547⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3827,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1067 6),Z1886,Z2794⟩,⟨⟨Z478,Z3938,Z478,Z478⟩,(R u57 Z1234 57),Z2158,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z694 7),Z4015,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1476 u125 125),Z2396,Z3353⟩,⟨⟨Z898,(R Z4118 u53 53),Z898,Z898⟩,(R u96 Z1632 96),Z2621,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3654,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z954,Z4147,Z954,Z954⟩,Z1695,Z2688⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3878,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1118 7),Z1958,Z2835⟩,⟨⟨(R Z552 u44 44),Z3965,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1312,(R (R Z2217 u105 105) u123 123),Z3231⟩,⟨⟨(R Z760 u32 32),Z4041,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1513,(R u57 Z2490 57),Z3434⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3735,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z988,Z4163,Z988,Z988⟩,Z1746,(R Z2747 u125 125)⟩,⟨⟨(R u65 Z408 65),Z3904,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1153 71),(R u71 Z2004 71),Z2855⟩,⟨⟨Z610,Z3981,Z610,Z610⟩,(R u27 Z1378 27),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3292⟩,⟨⟨(R u65 Z832 65),(R Z4060 u60 60),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1549,Z2548,Z3509⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3783,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1035,(R Z1797 u100 100),Z2781⟩,⟨⟨Z454,Z3926,Z454,Z454⟩,(R u96 Z1200 96),(R u57 Z2076 57),Z2894⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z4003,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R Z1451 u61 61),(R u46 Z2346 46),Z3324⟩,⟨⟨Z875,(R Z4104 u100 100),Z875,Z875⟩,(R u96 Z1617 96),(R Z2589 u122 122),Z3566⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3831,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1074 6),Z1895,Z2801⟩,⟨⟨(R u27 Z490 27),Z3943,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u121 Z1252 121),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3096⟩,⟨⟨(R u7 Z704 7),Z4021,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1480 u125 125),Z2420,Z3376⟩,⟨⟨Z905,Z4122,Z905,Z905⟩,(R u96 Z1636 96),Z2630,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3703,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z962,Z4151,Z962,Z962⟩,Z1707,(R Z2697 u100 100)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3882,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1126 7),(R u7 Z1976 7),Z2839⟩,⟨⟨Z566,(R Z3969 u53 53),Z566,Z566⟩,(R Z1320 u122 122),Z2252,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z787 u112 112),(R Z4045 u60 60),(R Z787 u112 112),(R Z787 u112 112)⟩,(R u96 Z1518 96),(R u57 Z2503 57),Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z996,Z4167,Z996,Z996⟩,Z1754,(R Z2752 u125 125)⟩,⟨⟨Z424,Z3908,Z424,Z424⟩,Z1163,(R u48 Z2019 48),Z2859⟩,⟨⟨Z618,Z3987,Z618,Z618⟩,(R u96 Z1412 96),(R (R Z2328 u105 105) u125 125),(R u96 Z3299 96)⟩,⟨⟨Z840,Z4079,Z840,Z840⟩,(R Z1558 u32 32),(R (R Z2565 u52 52) u58 58),Z3515⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3789,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1043,(R Z1822 u52 52),Z2785⟩,⟨⟨Z463,(R Z3930 u53 53),Z463,Z463⟩,Z1212,(R u57 Z2083 57),Z2907⟩,⟨⟨(R u70 Z667 70),Z4007,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1457,(R u48 Z2383 48),Z3331⟩,⟨⟨Z884,(R Z4109 u100 100),Z884,Z884⟩,(R u96 Z1622 96),Z2594,Z3572⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3839,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1091 70),(R u6 Z1918 6),Z2805⟩,⟨⟨Z507,Z3947,Z507,Z507⟩,Z1269,Z2185,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z720 71),Z4026,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1488,Z2425,Z3384⟩,⟨⟨(R u27 Z916 27),(R Z4127 u53 53),(R u27 Z916 27),(R u27 Z916 27)⟩,(R u1 Z1644 1),(R Z2642 u123 123),Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3712,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z975 u52 52),(R Z4155 u60 60),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1725,Z2729⟩,⟨⟨(R u1 Z373 1),Z3886,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1132,(R u71 Z1991 71),Z2844⟩,⟨⟨Z577,(R Z3973 u60 60),Z577,Z577⟩,(R u27 Z1339 27),(R (R Z2271 u100 100) u112 112),Z3247⟩,⟨⟨(R u1 Z802 1),(R Z4051 u100 100),(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1523 96),(R u121 Z2523 121),Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3761,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1001,Z1769,Z2766⟩,⟨⟨Z437,(R Z3916 u100 100),Z437,Z437⟩,(R Z1184 u32 32),(R u48 Z2028 48),(R Z2882 u52 52)⟩,⟨⟨(R Z627 u69 69),Z3993,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1416,(R u48 (R u46 Z2333 46) 48),(R u96 Z3308 96)⟩,⟨⟨Z856,Z4084,Z856,Z856⟩,(R u96 Z1569 96),Z2570,Z3524⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3817,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1053 u69 69),Z1880,Z2790⟩,⟨⟨Z472,(R Z3934 u60 60),Z472,Z472⟩,(R u57 Z1225 57),(R u46 Z2124 46),Z2911⟩,⟨⟨(R Z682 u110 110),Z4011,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1465,(R u48 Z2389 48),Z3339⟩,⟨⟨Z894,Z4113,Z894,Z894⟩,(R u96 Z1626 96),(R Z2617 u52 52),Z3578⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3861,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1099 70),(R u46 (R u6 Z1925 6) 46),Z2813⟩,⟨⟨Z527,(R Z3955 u100 100),Z527,Z527⟩,(R Z1291 u58 58),(R (R Z2193 u44 44) u59 59),Z3158⟩,⟨⟨(R u71 Z727 71),Z4030,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1500,(R Z2431 u112 112),Z3390⟩,⟨⟨Z931,Z4131,Z931,Z931⟩,(R u1 Z1656 1),Z2674,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3651,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z951,(R Z4137 u60 60),Z951,Z951⟩,(R u65 Z1682 65),Z2682⟩,⟨⟨Z315,Z3875,Z315,Z315⟩,Z1110,(R u70 Z1947 70),(R Z2829 u53 53)⟩,⟨⟨Z541,Z3960,Z541,Z541⟩,Z1300,Z2203,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z739,Z4037,Z739,Z739⟩,(R u96 Z1510 96),(R u48 (R u46 Z2450 46) 48),Z3425⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3721,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z981,(R Z4160 u53 53),Z981,Z981⟩,(R Z1743 u100 100),Z2739⟩,⟨⟨(R u65 Z399 65),Z3901,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1148 71),(R u71 Z2000 71),Z2850⟩,⟨⟨Z599,Z3978,Z599,Z599⟩,(R (R u27 Z1348 27) u59 59),(R u46 Z2283 46),(R Z3261 u125 125)⟩,⟨⟨(R u65 Z826 65),Z4057,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u27 Z1545 27),(R u121 Z2532 121),Z3500⟩⟩,⟨⟨⟨Z162,Z3778,Z162,Z162⟩,(R (R Z1027 u5 5) u53 53),Z1789,(R Z2776 u53 53)⟩,⟨⟨Z450,Z3921,Z450,Z450⟩,(R u96 Z1194 96),(R u57 Z2070 57),Z2890⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3998,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1421,(R u48 (R u46 Z2342 46) 48),Z3320⟩,⟨⟨Z868,Z4089,Z868,Z868⟩,(R u96 Z1614 96),Z2583,Z3550⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3828,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1069 6),Z1889,Z2796⟩,⟨⟨(R u27 Z480 27),Z3940,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 Z1235 57),(R (R (R Z2164 u105 105) u110 110) u122 122),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z697 7),Z4016,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1477 u125 125),Z2399,Z3372⟩,⟨⟨(R u27 Z900 27),Z4119,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u96 Z1633 96),Z2623,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z956,(R Z4148 u53 53),Z956,Z956⟩,Z1696,Z2691⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3879,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1120 7),(R u7 Z1965 7),Z2836⟩,⟨⟨(R Z553 u44 44),Z3966,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1317 u122 122),(R (R Z2219 u105 105) u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u96 Z768 96),Z4042,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1514,(R u57 Z2496 57),Z3436⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3743,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z989,Z4164,Z989,Z989⟩,Z1748,(R Z2748 u125 125)⟩,⟨⟨(R u65 Z411 65),Z3905,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1155 71),Z2011,Z2856⟩,⟨⟨Z612,Z3982,Z612,Z612⟩,(R u27 Z1383 27),(R (R (R Z2325 u105 105) u110 110) u125 125),(R u96 Z3294 96)⟩,⟨⟨(R u65 Z834 65),Z4061,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1550,Z2560,Z3510⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3784,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1037,Z1800,Z2782⟩,⟨⟨Z457,Z3927,Z457,Z457⟩,Z1202,(R u57 Z2078 57),Z2896⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z4004,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R Z1452 u61 61),(R u46 Z2348 46),Z3325⟩,⟨⟨Z878,(R Z4106 u100 100),Z878,Z878⟩,(R u96 Z1618 96),(R Z2591 u122 122),Z3568⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3833,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1076 6),(R Z1900 u69 69),Z2802⟩,⟨⟨(R u27 Z493 27),Z3944,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u121 Z1260 121),(R (R Z2169 u110 110) u122 122),Z3097⟩,⟨⟨(R u7 Z706 7),Z4022,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,Z2421,Z3378⟩,⟨⟨(R u27 Z907 27),Z4123,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u96 Z1637 96),Z2633,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z963,Z4152,Z963,Z963⟩,Z1715,(R Z2698 u100 100)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3883,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1127 7),(R u7 Z1977 7),Z2840⟩,⟨⟨Z569,(R Z3970 u53 53),Z569,Z569⟩,(R Z1321 u122 122),Z2253,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z792,Z4046,Z792,Z792⟩,(R u96 Z1519 96),(R u121 Z2516 121),Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3758,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z998,Z1760,Z2753⟩,⟨⟨Z427,Z3911,Z427,Z427⟩,Z1167,(R u48 Z2022 48),Z2875⟩,⟨⟨Z619,Z3988,Z619,Z619⟩,(R u96 Z1413 96),(R u48 (R u46 Z2330 46) 48),Z3301⟩,⟨⟨Z845,Z4080,Z845,Z845⟩,(R u96 Z1562 96),(R Z2566 u58 58),Z3517⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3791,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1045,(R (R Z1823 u44 44) u52 52),Z2786⟩,⟨⟨Z466,Z3931,Z466,Z466⟩,Z1216,Z2086,Z2908⟩,⟨⟨(R u70 Z670 70),Z4008,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1459,(R u48 Z2385 48),Z3333⟩,⟨⟨Z886,(R (R Z4110 u60 60) u100 100),Z886,Z886⟩,(R u96 Z1623 96),Z2607,Z3574⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3840,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1093 70),(R u46 (R u6 Z1920 6) 46),Z2806⟩,⟨⟨(R Z521 u91 91),Z3948,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1280,Z2188,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z721 71),(R Z4027 u53 53),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1490,Z2427,Z3385⟩,⟨⟨Z921,Z4128,Z921,Z921⟩,(R u1 Z1649 1),(R Z2644 u123 123),Z3632⟩⟩⟩,⟨⟨⟨⟨Z35,Z3713,Z35,Z35⟩,⟨(R Z976 u52 52),Z4156,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1727,Z2730⟩,⟨⟨(R u1 Z377 1),Z3896,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1139 71),(R u71 Z1993 71),Z2845⟩,⟨⟨Z578,(R Z3974 u60 60),Z578,Z578⟩,(R (R u27 Z1344 27) u59 59),(R (R Z2274 u100 100) u112 112),Z3257⟩,⟨⟨(R u1 Z804 1),Z4052,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1525,(R u121 Z2525 121),Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3762,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1002,Z1772,Z2767⟩,⟨⟨Z440,Z3917,Z440,Z440⟩,(R Z1187 u32 32),Z2040,(R Z2883 u64 64)⟩,⟨⟨(R Z632 u69 69),Z3994,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1417,(R u46 Z2335 46),(R Z3311 u112 112)⟩,⟨⟨Z858,(R Z4085 u53 53),Z858,Z858⟩,(R u96 Z1570 96),Z2571,Z3540⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3820,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1057,Z1881,Z2791⟩,⟨⟨Z473,Z3935,Z473,Z473⟩,(R u57 Z1226 57),Z2126,(R u57 Z2926 57)⟩,⟨⟨Z686,Z4012,Z686,Z686⟩,Z1466,(R u48 Z2390 48),Z3341⟩,⟨⟨Z895,Z4114,Z895,Z895⟩,(R u96 Z1627 96),(R (R Z2618 u52 52) u59 59),Z3579⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3866,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1100 70),(R u70 Z1935 70),Z2814⟩,⟨⟨Z528,(R Z3956 u100 100),Z528,Z528⟩,(R Z1292 u58 58),(R (R Z2194 u44 44) u59 59),(R u46 Z3178 46)⟩,⟨⟨(R u71 Z729 71),Z4031,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1502 u32 32),(R Z2432 u112 112),Z3412⟩,⟨⟨Z937,Z4133,Z937,Z937⟩,(R u65 Z1670 65),Z2675,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3652,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z952,Z4138,Z952,Z952⟩,(R Z1687 u105 105),Z2684⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3876,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1113 7),(R u70 Z1950 70),Z2833⟩,⟨⟨(R Z550 u44 44),Z3961,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1301,Z2205,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u48 Z746 48),Z4038,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u96 Z1511 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3432⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3722,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z984,(R Z4161 u53 53),Z984,Z984⟩,Z1744,Z2742⟩,⟨⟨(R u65 Z402 65),Z3902,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1150 71),(R u71 Z2002 71),Z2853⟩,⟨⟨(R Z602 u5 5),Z3979,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1375,(R Z2302 u61 61),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z828 65),(R Z4058 u53 53),(R u65 Z828 65),(R u65 Z828 65)⟩,(R u27 Z1546 27),Z2537,Z3501⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3780,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1032,(R Z1794 u100 100),(R Z2778 u53 53)⟩,⟨⟨Z451,Z3922,Z451,Z451⟩,Z1196,(R u57 Z2072 57),Z2892⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z4001,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1428,(R u48 (R u46 Z2343 46) 48),Z3321⟩,⟨⟨Z872,(R Z4102 u100 100),Z872,Z872⟩,(R u96 Z1615 96),Z2586,Z3563⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3829,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1071 6),Z1890,Z2797⟩,⟨⟨Z481,Z3941,Z481,Z481⟩,(R u121 Z1249 121),(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u7 Z700 7),Z4018,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1478 u125 125),Z2401,Z3373⟩,⟨⟨Z902,(R Z4120 u60 60),Z902,Z902⟩,(R u96 Z1634 96),Z2626,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3658,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z957,Z4149,Z957,Z957⟩,Z1699,(R Z2694 u100 100)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3880,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1122 7),(R u7 Z1967 7),Z2837⟩,⟨⟨Z554,Z3967,Z554,Z554⟩,(R Z1318 u122 122),(R (R Z2220 u105 105) u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u96 Z771 96),(R Z4043 u53 53),(R u96 Z771 96),(R u96 Z771 96)⟩,Z1516,(R u57 Z2497 57),Z3437⟩⟩,⟨⟨⟨Z88,Z3746,Z88,Z88⟩,⟨Z990,(R Z4165 u60 60),Z990,Z990⟩,Z1751,(R Z2750 u125 125)⟩,⟨⟨(R Z417 u105 105),Z3906,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1156 71),(R u48 Z2016 48),Z2857⟩,⟨⟨Z613,Z3983,Z613,Z613⟩,Z1389,(R (R Z2326 u110 110) u125 125),Z3295⟩,⟨⟨(R u65 Z835 65),Z4062,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1552 27),(R (R Z2562 u52 52) u58 58),Z3512⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3786,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1039,(R (R Z1820 u44 44) u52 52),Z2783⟩,⟨⟨Z459,Z3928,Z459,Z459⟩,(R u96 Z1204 96),(R u57 Z2080 57),Z2903⟩,⟨⟨(R u70 Z661 70),(R Z4005 u53 53),(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1453 u61 61),(R u46 Z2354 46),Z3327⟩,⟨⟨Z880,(R Z4107 u100 100),Z880,Z880⟩,(R u96 Z1620 96),(R Z2592 u122 122),Z3569⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3835,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1086 70),(R Z1901 u69 69),Z2803⟩,⟨⟨Z496,Z3945,Z496,Z496⟩,(R u121 Z1261 121),Z2170,Z3098⟩,⟨⟨(R u71 Z714 71),Z4023,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1486,Z2422,Z3380⟩,⟨⟨(R u27 Z909 27),Z4125,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u96 Z1638 96),Z2639,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z973 u52 52),(R Z4153 u53 53),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1718,(R Z2699 u100 100)⟩,⟨⟨Z368,Z3884,Z368,Z368⟩,(R u7 Z1129 7),(R u7 Z1978 7),Z2841⟩,⟨⟨Z574,Z3971,Z574,Z574⟩,(R u27 Z1330 27),Z2259,Z3245⟩,⟨⟨(R u1 Z795 1),Z4047,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1520 96),(R u121 Z2519 121),Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3759,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z999,Z1763,Z2764⟩,⟨⟨Z431,Z3912,Z431,Z431⟩,Z1170,Z2023,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z622,(R Z3991 u100 100),Z622,Z622⟩,(R u96 Z1414 96),(R u48 (R u46 Z2331 46) 48),(R u96 Z3303 96)⟩,⟨⟨Z847,Z4081,Z847,Z847⟩,(R u96 Z1563 96),(R (R Z2567 u52 52) u58 58),Z3519⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3792,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1048,(R (R Z1824 u44 44) u52 52),Z2787⟩,⟨⟨Z468,Z3932,Z468,Z468⟩,(R u57 (R u27 Z1220 27) 57),Z2117,Z2909⟩,⟨⟨(R u70 Z673 70),(R Z4009 u60 60),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1460,(R u48 Z2387 48),Z3335⟩,⟨⟨Z889,(R Z4111 u100 100),Z889,Z889⟩,(R u96 Z1624 96),(R (R Z2615 u52 52) u59 59),Z3575⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3841,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1095 70),(R u46 (R u6 Z1923 6) 46),Z2811⟩,⟨⟨(R Z524 u91 91),Z3951,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1283,(R (R Z2191 u44 44) u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z723 71),Z4028,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1491,(R Z2429 u112 112),Z3386⟩,⟨⟨Z925,(R Z4129 u60 60),Z925,Z925⟩,(R u1 Z1650 1),(R Z2645 u123 123),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3716,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z977 u52 52),Z4157,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1736,Z2732⟩,⟨⟨(R u1 Z379 1),Z3897,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1142 71),(R u71 Z1994 71),Z2846⟩,⟨⟨Z579,Z3975,Z579,Z579⟩,(R (R u27 Z1345 27) u59 59),(R (R Z2275 u100 100) u112 112),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u1 Z811 1),Z4053,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1526,(R u121 Z2528 121),Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3763,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1003,Z1783,Z2768⟩,⟨⟨Z442,Z3918,Z442,Z442⟩,(R Z1189 u32 32),(R (R Z2059 u100 100) u112 112),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z633,Z3995,Z633,Z633⟩,(R u96 Z1418 96),(R u46 Z2339 46),Z3317⟩,⟨⟨Z860,Z4086,Z860,Z860⟩,Z1575,Z2573,Z3545⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3823,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1063 6),Z1883,Z2792⟩,⟨⟨Z474,Z3936,Z474,Z474⟩,(R u57 (R u27 Z1229 27) 57),(R u46 Z2135 46),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z688 7),Z4013,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1468,(R u48 Z2392 48),Z3351⟩,⟨⟨Z896,Z4116,Z896,Z896⟩,(R u96 Z1628 96),(R (R Z2619 u52 52) u59 59),Z3586⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3868,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1102 70),(R u70 Z1938 70),Z2815⟩,⟨⟨Z532,Z3957,Z532,Z532⟩,(R Z1293 u58 58),(R (R Z2195 u44 44) u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4032,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1505 u32 32),(R Z2433 u112 112),Z3415⟩,⟨⟨(R Z945 u91 91),Z4134,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u65 Z1673 65),Z2677,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
