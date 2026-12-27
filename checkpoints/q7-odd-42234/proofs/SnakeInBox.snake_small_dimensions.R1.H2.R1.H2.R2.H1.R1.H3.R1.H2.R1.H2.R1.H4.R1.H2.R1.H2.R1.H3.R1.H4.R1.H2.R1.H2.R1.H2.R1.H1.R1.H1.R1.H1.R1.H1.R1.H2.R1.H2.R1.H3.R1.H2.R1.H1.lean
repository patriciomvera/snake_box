import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2313934 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3244363) (lf 286725) (lf 286725)) (lf 3288719399) (lf 14832738507) (lf 1925227)) (node (node (lf 401425) (lf 3457393) (lf 401425) (lf 401425)) (lf 34638710399003) (lf 12544200348022960848916) (lf 8523735119)) (node (node (lf 14966841503) (lf 1105937) (lf 14966841503) (lf 14966841503)) (lf 4228259873) (lf 68725718556749) (lf 141304224522429)) (node (node (lf 10920688686960707141640) (lf 128656283091016) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 113812943986883) (lf 15772442787) (lf 3162395))) (node (node (node (lf 303109) (lf 3424599) (lf 303109) (lf 303109)) (lf 12819226791) (lf 7449731147) (lf 130307900137643)) (node (node (lf 5704491029) (lf 3506553) (lf 5704491029) (lf 5704491029)) (lf 105015911276699) (lf 990910679573102740) (lf 1144045712696983758)) (node (node (lf 11208532131) (lf 12482723857) (lf 11208532131) (lf 11208532131)) (lf 97322144410151951708749891) (lf 1135028616360984732) (lf 141304358887615)) (node (node (lf 8560118009301034123400) (lf 136354072559706) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1477224663142154248) (lf 130307766132933) (lf 3424553))) (node (node (node (lf 630801) (lf 3408225) (lf 630801) (lf 630801)) (lf 1466419) (lf 1712209) (lf 59930565189709)) (node (node (lf 120407060603027) (lf 3506559) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860077) (lf 12765561280206010400794) (lf 811059)) (node (node (lf 55528357437477) (lf 16643981329) (lf 55528357437477) (lf 55528357437477)) (lf 55531042021443) (lf 122610177917086) (lf 3227907)) (node (node (lf 129205167055019) (lf 138553901154406) (lf 129205167055019) (lf 129205167055019)) (lf 58829979623499) (lf 1612345298024710182) (lf 3522869))) (node (node (node (lf 647185) (lf 3424615) (lf 647185) (lf 647185)) (lf 1387141673934684180) (lf 5704933443) (lf 139104127639725)) (node (node (lf 6241394717) (lf 14630469637) (lf 6241394717) (lf 6241394717)) (lf 1564735) (lf 999919527894007962) (lf 141303956054201)) (node (node (lf 56628003266595) (lf 139649252048936) (lf 56628003266595) (lf 56628003266595)) (lf 125908377247941) (lf 6778806339) (lf 3244301)) (node (lf 7315234853) (lf 1053955576194228418) (lf 1071983720075411622) (lf 3490115)))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 1335429) (lf 1335429)) (lf 4228243499) (lf 15906513101) (lf 59930564976683)) (node (node (lf 1450129) (lf 3359091) (lf 1450129) (lf 1450129)) (lf 94902964506261946789871642) (lf 119311307530389) (lf 61030076833839)) (node (node (lf 6509830173) (lf 13422878792) (lf 6509830173) (lf 6509830173)) (lf 1441185969645944864) (lf 105181121517887267174711324) (lf 140754468700348)) (node (node (lf 1333091880732508168) (lf 119860995244116) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 927851487757353094) (lf 55531981545509) (lf 3490077))) (node (node (node (lf 1351813) (lf 3359067) (lf 1351813) (lf 1351813)) (lf 1450033) (lf 100949364644900102929465414) (lf 129207851638955)) (node (node (lf 116558702747780) (lf 3375485) (lf 116558702747780) (lf 116558702747780)) (lf 855787295844221082) (lf 136903762026697) (lf 1144045712428351662)) (node (node (lf 11476983971) (lf 14227767313) (lf 11476983971) (lf 11476983971)) (lf 15235326147) (lf 69825498701915) (lf 140754603065534)) (node (node (lf 58827831894059) (lf 15435874400) (lf 58827831894059) (lf 58827831894059)) (lf 128107668906183) (lf 1062977070778040516) (lf 3162411))) (node (node (node (lf 9887797121271134814212) (lf 3514795) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1532083) (lf 53331750395977) (lf 8389501029)) (node (node (lf 120409073901723) (lf 139269) (lf 120409073901723) (lf 120409073901723)) (lf 1024061) (lf 122610379350171) (lf 1859763)) (node (node (lf 95119098552483) (lf 17046683665) (lf 95119098552483) (lf 95119098552483)) (lf 55531042086981) (lf 53332690051105) (lf 3350935)) (node (node (lf 1053944579064430763) (lf 139653681234026) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12175328513094859710530) (lf 128108608643271) (lf 3522875))) (node (node (node (lf 1433745) (lf 3391851) (lf 1433745) (lf 1433745)) (lf 12819308711) (lf 14698586323) (lf 1135037413930598572)) (node (node (lf 85837127663781805736280084) (lf 15301640197) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823216705583) (lf 68725987057755) (lf 140754200232120)) (node (node (lf 11342766243) (lf 12483035194) (lf 11342766243) (lf 11342766243)) (lf 8412670172895966150788) (lf 6913024035) (lf 3162383)) (node (lf 11611234469) (lf 5167996997) (lf 136904835915977) (lf 3342661)))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (lf 7449600047) (lf 8707854109071898132676) (lf 13355938164705535279146)) (node (node (lf 14161191059) (lf 3506547) (lf 14161191059) (lf 14161191059)) (lf 11584834533905444192282) (lf 121510599237781) (lf 110621361574202983892762670)) (node (node (lf 10805805200) (lf 15301927012) (lf 10805805200) (lf 10805805200)) (lf 4765294659) (lf 139103053766861) (lf 69826438225983)) (node (node (lf 128104984289447) (lf 128657088397396) (lf 128104984289447) (lf 128104984289447)) (lf 1646665) (lf 1603336999258325028) (lf 3227941))) (node (node (node (lf 1630343) (lf 3539291) (lf 1630343) (lf 1630343)) (lf 3288703017) (lf 16040730831) (lf 1062978719843958954)) (node (node (lf 153933775536136) (lf 3473789) (lf 153933775536136) (lf 153933775536136)) (lf 1548349) (lf 16644776136) (lf 7315529777)) (node (node (lf 15235113123) (lf 786449) (lf 15235113123) (lf 15235113123)) (lf 14161633475) (lf 6376087631) (lf 141304359002361)) (node (node (lf 10994736881380318609451) (lf 17046683744) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 8560262142083443769540) (lf 1062977070777794724) (lf 3309867))) (node (node (node (lf 1286277) (lf 3375461) (lf 1286277) (lf 1286277)) (lf 12550824083) (lf 101553310987325458780586000) (lf 8389500973)) (node (node (lf 981886983818403986) (lf 11274616837) (lf 981886983818403986) (lf 981886983818403986)) (lf 8389107741) (lf 122610245066955) (lf 3080313)) (node (node (lf 774711505958748292) (lf 116559507521576) (lf 774711505958748292) (lf 774711505958748292)) (lf 117111478853827) (lf 12986944728738600452128) (lf 3514795)) (node (lf 3288703019) (lf 120410282221763) (lf 128108608413863) (lf 3350935))) (node (node (node (lf 1695879) (lf 3309933) (lf 1695879) (lf 1695879)) (lf 12349489318) (lf 14698569875) (lf 1957999)) (node (node (lf 12684894365) (lf 15704342533) (lf 12684894365) (lf 12684894365)) (lf 17114325179) (lf 51133398294557) (lf 208915598770268)) (node (node (lf 15503532199) (lf 136351925076026) (lf 15503532199) (lf 15503532199)) (lf 56629748359235) (lf 15504023779) (lf 3293455)) (node (lf 12685025453) (lf 6241787981) (lf 136904835899561) (lf 3375433)))) (node (node (node (node (lf 873787397950718084) (lf 3490133) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040468655) (lf 6376005711) (lf 131407546245323)) (node (node (lf 1220629) (lf 3408249) (lf 1220629) (lf 1220629)) (lf 103916399648939) (lf 8117540287063797563540) (lf 140203773485263)) (node (node (lf 6644080675) (lf 16912539772) (lf 6644080675) (lf 6644080675)) (lf 5033746499) (lf 1135028616763703500) (lf 1720444884026638398)) (node (node (lf 128105521225897) (lf 14630518874) (lf 128105521225897) (lf 128105521225897)) (lf 44535120437257) (lf 128108474425541) (lf 3309863))) (node (node (node (lf 756683911430455428) (lf 3211615) (lf 756683911430455428) (lf 756683911430455428)) (lf 97318524526761) (lf 14966972615) (lf 8389501035)) (node (node (lf 155037179543579) (lf 3383707) (lf 155037179543579) (lf 155037179543579)) (lf 8389107771) (lf 51133398278171) (lf 1657385143260282928)) (node (node (lf 55528088969251) (lf 15435874321) (lf 55528088969251) (lf 55528088969251)) (lf 46734143692867) (lf 12913288357932669026382) (lf 3162371)) (node (node (lf 129204227498147) (lf 138553766936676) (lf 129204227498147) (lf 129204227498147)) (lf 8560262142083443769480) (lf 61029808136231) (lf 3391797))) (node (node (node (lf 1679517) (lf 3506533) (lf 1679517) (lf 1679517)) (lf 4093943829) (lf 114912656949392) (lf 139104127639781)) (node (node (lf 1946378261) (lf 13422362629) (lf 1946378261) (lf 1946378261)) (lf 138551150198956) (lf 999920078253867210) (lf 3080313)) (node (node (lf 1368103) (lf 126455112319016) (lf 1368103) (lf 1368103)) (lf 125908377182403) (lf 1585320401323032608) (lf 3211529)) (node (lf 3288703013) (lf 129206509461699) (lf 1071984270166999238) (lf 3473729))) (node (node (node (lf 927837191354318982) (lf 3342703) (lf 927837191354318982) (lf 927837191354318982)) (lf 16644513960) (lf 51132995510293) (lf 7449960495)) (node (node (lf 14832607389) (lf 16912449541) (lf 14832607389) (lf 14832607389)) (lf 17114325151) (lf 68725987057749) (lf 1711436585126035516)) (node (node (lf 15503581351) (lf 119860189937736) (lf 15503581351) (lf 15503581351)) (lf 5302181955) (lf 15772475619) (lf 3424537)) (node (lf 15906349229) (lf 7315628109) (lf 1117020816129425576) (lf 3490121))))) (node (node (node (node (node (lf 548899) (lf 3342667) (lf 548899) (lf 548899)) (lf 4228259887) (lf 15906480331) (lf 61030211084387)) (node (node (lf 663569) (lf 3482023) (lf 663569) (lf 663569)) (lf 33539064487979) (lf 1531274456545656852) (lf 8523735087)) (node (node (lf 999903581619609754) (lf 1187975) (lf 999903581619609754) (lf 999903581619609754)) (lf 4094042145) (lf 68725718556701) (lf 139104127525053)) (node (node (lf 1333091880732508196) (lf 136352864600136) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 127007083520195) (lf 8634112179769926238370) (lf 3195163))) (node (node (node (lf 565253) (lf 3473751) (lf 565253) (lf 565253)) (lf 16040452263) (lf 6375989319) (lf 131407411962059)) (node (node (lf 117108525670547) (lf 3539321) (lf 117108525670547) (lf 117108525670547)) (lf 105015911211163) (lf 6376022087) (lf 1144045712696983726)) (node (node (lf 11476967587) (lf 12483436602) (lf 11476967587) (lf 11476967587)) (lf 13356277955) (lf 1826911) (lf 141304358756543)) (node (node (lf 8560118009301034107016) (lf 138553095848026) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1477224663142137864) (lf 130307766132901) (lf 3457321))) (node (node (node (lf 237573) (lf 3440993) (lf 237573) (lf 237573)) (lf 483379) (lf 5436465229) (lf 59930565189677)) (node (node (lf 120409073885339) (lf 3539327) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860061) (lf 12765570287405265141786) (lf 679987)) (node (node (lf 6778331173) (lf 16644186232) (lf 6778331173) (lf 6778331173)) (lf 46734412161093) (lf 139652943790238) (lf 3260675)) (node (node (lf 129205167022243) (lf 139653412798566) (lf 129205167022243) (lf 129205167022243)) (lf 58829979639883) (lf 1612349146650951718) (lf 3359035))) (node (node (node (lf 647215) (lf 3457383) (lf 647215) (lf 647215)) (lf 169328817504276) (lf 745555) (lf 139104127590605)) (node (node (lf 4093878293) (lf 14630821978) (lf 4093878293) (lf 4093878293)) (lf 4228341807) (lf 1810525) (lf 136904835801273)) (node (node (lf 1324083581899038754) (lf 109963645616186) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 7822338331541218279556) (lf 6778806307) (lf 3260685)) (node (lf 7315365933) (lf 1053962173263995074) (lf 136904835916005) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1597573) (lf 1597573)) (lf 7449468971) (lf 14832738501) (lf 13355938164705535475786)) (node (node (lf 1712273) (lf 3391859) (lf 1712273) (lf 1712273)) (lf 11584834534455804051498) (lf 121510330785989) (lf 69826438324303)) (node (node (lf 6509830173) (lf 14228185172) (lf 6509830173) (lf 6509830173)) (lf 175926021586976) (lf 121510733455565) (lf 1153060608667254972)) (node (node (lf 1333091880732491784) (lf 14227865684) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1035937878814244998) (lf 59930162274341) (lf 3457315))) (node (node (node (lf 1613957) (lf 3391835) (lf 1613957) (lf 1613957)) (lf 3288719401) (lf 14027448523) (lf 1071986469458690250)) (node (node (lf 270357) (lf 3391869) (lf 270357) (lf 270357)) (lf 855787295844155546) (lf 136354006204616) (lf 7449976913)) (node (node (lf 12013854883) (lf 14228267092) (lf 12013854883) (lf 12013854883)) (lf 13624729795) (lf 6510338127) (lf 140754602934462)) (node (node (lf 58827831861283) (lf 15704342624) (lf 58827831861283) (lf 58827831861283)) (lf 128107132035269) (lf 1062977070778040484) (lf 3195179))) (node (node (node (lf 1286289) (lf 3539297) (lf 1286289) (lf 1286289)) (lf 1466531) (lf 5436448841) (lf 7315693645)) (node (node (lf 120409073868947) (lf 1187845) (lf 120409073868947) (lf 120409073868947)) (lf 8389107757) (lf 121510733439179) (lf 1728691)) (node (node (lf 125905424130211) (lf 17046839422) (lf 125905424130211) (lf 125905424130211)) (lf 97926090784102505085681668) (lf 53332689952801) (lf 3416479)) (node (node (lf 1053944578930204834) (lf 138555109113976) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12175328519692063703115) (lf 128108608643239) (lf 3277119))) (node (node (node (lf 1695889) (lf 3441003) (lf 1695889) (lf 1695889)) (lf 12819259559) (lf 14295916739) (lf 1067481769849749676)) (node (node (lf 10537361557) (lf 15301910628) (lf 10537361557) (lf 10537361557)) (lf 1432213954964701230) (lf 53332555816989) (lf 136904768684216)) (node (node (lf 127004935774371) (lf 125356808634426) (lf 127004935774371) (lf 127004935774371)) (lf 8412670172896167501956) (lf 7181459523) (lf 3211535)) (node (lf 12684992683) (lf 6241755211) (lf 136904835915945) (lf 3162439)))) (node (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (lf 91277957943850287122169894) (lf 1695823) (lf 13355929156955920744490)) (node (node (lf 12013756563) (lf 3539315) (lf 12013756563) (lf 12013756563)) (lf 105016045559987) (lf 119311307415701) (lf 140203773485287)) (node (node (lf 1335331) (lf 15436144742) (lf 1335331) (lf 1335331)) (lf 5033730115) (lf 139103053766813) (lf 210015244632158)) (node (node (lf 128105521160359) (lf 136353669906516) (lf 128105521160359) (lf 128105521160359)) (lf 44535120453701) (lf 13134568224772871192612) (lf 3309861))) (node (node (node (lf 1122313) (lf 3195229) (lf 1122313) (lf 1122313)) (lf 3288703017) (lf 13893198023) (lf 1071985919098699946)) (node (node (lf 1269787) (lf 3506557) (lf 1269787) (lf 1269787)) (lf 499771) (lf 1794139) (lf 202317522370640)) (node (node (lf 8338730055520019054755) (lf 1187936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15235375299) (lf 8523604059) (lf 17249059068)) (node (node (lf 102816082665643) (lf 126459138850916) (lf 102816082665643) (lf 102816082665643)) (lf 7969930299079227113608) (lf 1892455) (lf 3457325))) (node (node (node (lf 1417349) (lf 3391845) (lf 1417349) (lf 1417349)) (lf 4094058533) (lf 114912858317001) (lf 68726792429645)) (node (node (lf 981886983952621714) (lf 11275378728) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100906021037) (lf 122610245066907) (lf 3080313)) (node (node (lf 1026913085091496068) (lf 119858042454056) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 125907571876035) (lf 1585320401457348640) (lf 3547567)) (node (lf 3020251173) (lf 129206375243971) (lf 131407143526567) (lf 3375425))) (node (node (node (lf 1433759) (lf 3342701) (lf 1433759) (lf 1433759)) (lf 12752191654) (lf 981901281160872082) (lf 7449960551)) (node (node (lf 14832378013) (lf 15704563818) (lf 14832378013) (lf 14832378013)) (lf 140200551866543) (lf 68725718605901) (lf 208915598770236)) (node (node (lf 11745419427) (lf 138550948364346) (lf 11745419427) (lf 11745419427)) (lf 5302198343) (lf 15772459235) (lf 3326223)) (node (lf 15906250925) (lf 7315529805) (lf 128108474212521) (lf 3408201)))) (node (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (lf 11745452199) (lf 7449747535) (lf 131407546245291)) (node (node (lf 237589) (lf 3424633) (lf 237589) (lf 237589)) (lf 103916399648923) (lf 990910679573217428) (lf 140203773485231)) (node (node (lf 2886000675) (lf 17046757502) (lf 2886000675) (lf 2886000675)) (lf 5570617411) (lf 995415378645057692) (lf 1720444884026638398)) (node (node (lf 6789194545579406164104) (lf 125358956118106) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1477224663142154308) (lf 128108474425509) (lf 3326247))) (node (node (node (lf 900799099506311300) (lf 3318163) (lf 900799099506311300) (lf 900799099506311300)) (lf 97318457409680) (lf 16040714439) (lf 7315742797)) (node (node (lf 102815008792731) (lf 3408255) (lf 102815008792731) (lf 102815008792731)) (lf 4094124077) (lf 12765570287955625001034) (lf 202317522141232)) (node (node (lf 3020202019) (lf 15436226662) (lf 3020202019) (lf 3020202019)) (lf 55530236715075) (lf 140202699612367) (lf 3187075)) (node (node (lf 129205167038635) (lf 139653278580836) (lf 129205167038635) (lf 129205167038635)) (lf 8560262142083443753096) (lf 1612349146651181126) (lf 3424565))) (node (node (node (lf 1679533) (lf 3539301) (lf 1679533) (lf 1679533)) (lf 169328817618980) (lf 1728595) (lf 130307900350669)) (node (node (lf 6241361947) (lf 13422862408) (lf 6241361947) (lf 6241361947)) (lf 138551150198940) (lf 999920078253867162) (lf 3080313)) (node (node (lf 25841275035683) (lf 128654135607336) (lf 25841275035683) (lf 25841275035683)) (lf 117111747322053) (lf 1859683) (lf 3326217)) (node (lf 4094042157) (lf 129207314800843) (lf 1071984270166999206) (lf 3506497))) (node (node (node (lf 1187857) (lf 3375473) (lf 1187857) (lf 1187857)) (lf 1531963) (lf 1531274456545771588) (lf 8523735143)) (node (node (lf 8117414157133615939732) (lf 16912523388) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1144019321196232862) (lf 53332555767837) (lf 1711436585126035516)) (node (node (lf 8486285992611741450374) (lf 13422559304) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6912794691) (lf 15504007363) (lf 3473689)) (node (lf 8707709976289488486564) (lf 100344827939109294114947140) (lf 1049465172316979368) (lf 3539273))))) (node (node (node (node (node (lf 141841429446660) (lf 3440973) (lf 141841429446660) (lf 141841429446660)) (lf 7449485359) (lf 14027432133) (lf 61030211084363)) (node (node (lf 1187977) (lf 3506545) (lf 1187977) (lf 1187977)) (lf 33539064487963) (lf 121510599237843) (lf 69826438324327)) (node (node (lf 1318945) (lf 11275395112) (lf 1318945) (lf 1318945)) (lf 175926021685296) (lf 105180088500219139439820828) (lf 140754468831452)) (node (node (lf 10920688686960707141640) (lf 138551887888456) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 127007486189767) (lf 1876069) (lf 3244315))) (node (node (node (lf 1122437) (lf 3490135) (lf 1122437) (lf 1122437)) (lf 16040583343) (lf 7449731143) (lf 131407411962027)) (node (node (lf 85771907383428) (lf 3187075) (lf 85771907383428) (lf 85771907383428)) (lf 102816351084699) (lf 778311) (lf 1076488969238724782)) (node (node (lf 12013838499) (lf 13422362641) (lf 12013838499) (lf 12013838499)) (lf 13624713411) (lf 6510338139) (lf 140203773386943)) (node (node (lf 1400875) (lf 139652607492186) (lf 1400875) (lf 1400875)) (lf 119310502125765) (lf 128108474179749) (lf 3506473))) (node (node (node (lf 630813) (lf 3473761) (lf 630813) (lf 630813)) (lf 417827) (lf 53331750412361) (lf 68726792478797)) (node (node (lf 102815008776339) (lf 1105925) (lf 102815008776339) (lf 102815008776339)) (lf 499757) (lf 122610379350227) (lf 203416228479026)) (node (node (lf 6778363941) (lf 16912449553) (lf 6778363941) (lf 6778363941)) (lf 55530505183301) (lf 139652943691934) (lf 3293443)) (node (node (lf 837765199746654370) (lf 136355146301546) (lf 837765199746654370) (lf 837765199746654370)) (lf 58829979607107) (lf 13208364209366475784230) (lf 3391803))) (node (node (node (lf 148439304618000) (lf 3506535) (lf 148439304618000) (lf 148439304618000)) (lf 12819308723) (lf 680003) (lf 139104127590573)) (node (node (lf 6241361941) (lf 786437) (lf 6241361941) (lf 6241361941)) (lf 8523341883) (lf 53332555817045) (lf 140754200363224)) (node (node (lf 1324114368627269666) (lf 116560715481146) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 8412634141899923931268) (lf 7181492323) (lf 3293453)) (node (lf 90673421238059478307651620) (lf 1679437) (lf 128108608659657) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 15906480325) (lf 13355938164705535475754)) (node (node (lf 10403094675) (lf 3424627) (lf 10403094675) (lf 10403094675)) (lf 11584834534455804051482) (lf 117112149942421) (lf 69826438291535)) (node (node (lf 794657) (lf 14630838362) (lf 794657) (lf 794657)) (lf 175925887369248) (lf 139103053766869) (lf 139104060407996)) (node (node (lf 101716168335525) (lf 125358553464916) (lf 101716168335525) (lf 101716168335525)) (lf 1035941177416278150) (lf 1603340847750594628) (lf 3522851))) (node (node (node (lf 1122439) (lf 3440987) (lf 1122439) (lf 1122439)) (lf 3288719401) (lf 14027448519) (lf 1071986469458690218)) (node (node (lf 172041) (lf 3416479) (lf 172041) (lf 172041)) (lf 846779546229620890) (lf 14564360392) (lf 7449976881)) (node (node (lf 15235080355) (lf 14630469649) (lf 15235080355) (lf 15235080355)) (lf 14161600707) (lf 8523620447) (lf 1153061708313116862)) (node (node (lf 10994520702001000833058) (lf 16643981408) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 128107668906181) (lf 1044961022799544484) (lf 3244331))) (node (node (node (lf 1417361) (lf 3309923) (lf 1417361) (lf 1417361)) (lf 1466515) (lf 6510223437) (lf 7315693613)) (node (node (lf 837756402579759250) (lf 1089553) (lf 837756402579759250) (lf 837756402579759250)) (lf 8389107741) (lf 121510733439131) (lf 15168323762)) (node (node (lf 125905692565667) (lf 102265856147496) (lf 125905692565667) (lf 125905692565667)) (lf 97926681079912863791333380) (lf 53332555735073) (lf 3449251)) (node (node (lf 1053944579064422562) (lf 139654620758136) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 120410416455883) (lf 131407277777095) (lf 3309887))) (node (node (node (lf 1302663) (lf 3457387) (lf 1302663) (lf 1302663)) (lf 104465954128038) (lf 14295916691) (lf 1135037413930401964)) (node (node (lf 12684861595) (lf 15435874309) (lf 12684861595) (lf 12684861595)) (lf 12819325103) (lf 51133398294605) (lf 2072701)) (node (node (lf 11745435815) (lf 126456320278586) (lf 11745435815) (lf 11745435815)) (lf 1630279) (lf 7181459491) (lf 3244303)) (node (lf 15906218155) (lf 7315497035) (lf 128108608430249) (lf 3227975)))) (node (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (lf 11879702695) (lf 5436465227) (lf 13355938164155175485482)) (node (node (lf 14161240211) (lf 3252619) (lf 14161240211) (lf 14161240211)) (lf 105016045559979) (lf 121510330671253) (lf 131407411994831)) (node (node (lf 2617548835) (lf 15704580202) (lf 2617548835) (lf 2617548835)) (lf 5570601027) (lf 139103053717709) (lf 210015244632126)) (node (node (lf 101716705222821) (lf 138552693194836) (lf 101716705222821) (lf 101716705222821)) (lf 40136939708425) (lf 1603340847750348836) (lf 3211559))) (node (node (node (lf 4899282953) (lf 3277149) (lf 4899282953) (lf 4899282953)) (lf 401453) (lf 14966972619) (lf 1941613)) (node (node (lf 50031738724379) (lf 3539325) (lf 50031738724379) (lf 50031738724379)) (lf 4094124077) (lf 52233044189259) (lf 202317522370608)) (node (node (lf 1351717) (lf 15301640209) (lf 1351717) (lf 1351717)) (lf 8338874188302428700867) (lf 69825364451407) (lf 17249059064)) (node (node (lf 129204361732267) (lf 128658162139236) (lf 129204361732267) (lf 129204361732267)) (lf 8560226109437932765320) (lf 61029808365639) (lf 3506479))) (node (node (node (lf 1679493) (lf 3424613) (lf 1679493) (lf 1679493)) (lf 4094058517) (lf 114912791199888) (lf 68726792429613)) (node (node (lf 1286173) (lf 12482723845) (lf 1286173) (lf 1286173)) (lf 139100906021021) (lf 122610245001371) (lf 3080313)) (node (node (lf 1026915284114751620) (lf 11275075624) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 117111747289283) (lf 12986944728738600452128) (lf 3383707)) (node (lf 4094009387) (lf 129207314784459) (lf 127008828350631) (lf 3408193))) (node (node (node (lf 1695903) (lf 3211631) (lf 1695903) (lf 1695903)) (lf 12752142502) (lf 1744981) (lf 8523735147)) (node (node (lf 12684861589) (lf 16643981317) (lf 12684861589) (lf 12684861589)) (lf 140200551866527) (lf 68725718605853) (lf 208915598639164)) (node (node (lf 127005338427555) (lf 139650460008506) (lf 127005338427555) (lf 127005338427555)) (lf 56630151028807) (lf 15369789635) (lf 3375385)) (node (lf 12684992677) (lf 6241755205) (lf 136904835670185) (lf 3424585)))) (node (node (node (node (lf 73733) (lf 3359063) (lf 73733) (lf 73733)) (lf 12819226795) (lf 5302214727) (lf 130307900334283)) (node (node (lf 5704491029) (lf 3449251) (lf 5704491029) (lf 5704491029)) (lf 103916399583387) (lf 972894631594852500) (lf 140203773452495)) (node (node (lf 3422871587) (lf 11274616849) (lf 3422871587) (lf 3422871587)) (lf 6644359235) (lf 1135028616763703452) (lf 1720444884026638398)) (node (node (lf 8560081976655523119240) (lf 126458467762266) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12101424440460528091144) (lf 130307497681093) (lf 3375401))) (node (node (node (lf 237585) (lf 3342687) (lf 237585) (lf 237585)) (lf 97318457376912) (lf 16040845519) (lf 7315742765)) (node (node (lf 120407194837147) (lf 3441023) (lf 120407194837147) (lf 120407194837147)) (lf 4094124061) (lf 12765570287955625000986) (lf 202317387923504)) (node (node (lf 6778298403) (lf 15704342545) (lf 6778298403) (lf 6778298403)) (lf 46734412128323) (lf 140202699612319) (lf 3195139)) (node (node (lf 102816082649251) (lf 128658296356966) (lf 102816082649251) (lf 102816082649251)) (lf 1663051) (lf 1612349146651181094) (lf 3473717))) (node (node (node (lf 918828892453732484) (lf 3359079) (lf 918828892453732484) (lf 918828892453732484)) (lf 169328817618964) (lf 696403) (lf 130307900350637)) (node (node (lf 2214830101) (lf 14227767301) (lf 2214830101) (lf 2214830101)) (lf 1135011022429847708) (lf 999920078253801626) (lf 141303956185305)) (node (node (lf 56627600613411) (lf 136350717116456) (lf 56627600613411) (lf 56627600613411)) (lf 125907840344261) (lf 6913040483) (lf 3178765)) (node (lf 7315267629) (lf 129207314768067) (lf 1044962122311188646) (lf 3522881))) (node (node (node (lf 139273) (lf 3408241) (lf 139273) (lf 139273)) (lf 34638710399027) (lf 1531274456545771540) (lf 7449927759)) (node (node (lf 12819095707) (lf 17046683653) (lf 12819095707) (lf 12819095707)) (lf 4228358193) (lf 68725987057741) (lf 141304224653533)) (node (node (lf 1384489) (lf 125357748158536) (lf 1384489) (lf 1384489)) (lf 6912860231) (lf 15504007331) (lf 3490073)) (node (lf 1433647) (lf 14027432139) (lf 1117020816129196200) (lf 3162443))))) (node (node (node (node (node (lf 1204357) (lf 3490125) (lf 1204357) (lf 1204357)) (lf 3154468903) (lf 14832771277) (lf 59930565173291)) (node (node (lf 1319057) (lf 3539313) (lf 1319057) (lf 1319057)) (lf 34638576115755) (lf 119311307530437) (lf 61030076833871)) (node (node (lf 270365) (lf 12483354682) (lf 270365) (lf 270365)) (lf 175926021685280) (lf 105181121531399715726917660) (lf 140754468831420)) (node (node (lf 1333088032240467976) (lf 139651399532616) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 127007486173379) (lf 59930162520101) (lf 3277083))) (node (node (node (lf 1220741) (lf 3539287) (lf 1220741) (lf 1220741)) (lf 8781505959783715651750) (lf 7449862223) (lf 131407411765419)) (node (node (lf 116558232961156) (lf 3219847) (lf 116558232961156) (lf 116558232961156)) (lf 855787295844221098) (lf 188022797254726) (lf 1144045712696787118)) (node (node (lf 15235063971) (lf 13422960712) (lf 15235063971) (lf 15235063971)) (lf 14161584323) (lf 53332690034767) (lf 140754603065566)) (node (node (lf 58827831877675) (lf 15301640288) (lf 58827831877675) (lf 58827831877675)) (lf 128106595147973) (lf 130307497435301) (lf 3522857))) (node (node (node (lf 630829) (lf 3490145) (lf 630829) (lf 630829)) (lf 3959840803) (lf 6510223439) (lf 68726792478765)) (node (node (lf 120407194820755) (lf 1106053) (lf 120407194820755) (lf 120407194820755)) (lf 499741) (lf 122610379350219) (lf 1859795)) (node (node (lf 88255274378863047984037892) (lf 16912621692) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55531042054213) (lf 53332690051153) (lf 3326211)) (node (node (lf 1053937981860438178) (lf 138554169589866) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12175256455500821782594) (lf 131407277777123) (lf 3440955))) (node (node (node (lf 1302673) (lf 3359083) (lf 1302673) (lf 1302673)) (lf 12416606375) (lf 6107586627) (lf 1135037413930598604)) (node (node (lf 6241624093) (lf 1089632) (lf 6241624093) (lf 6241624093)) (lf 8523341871) (lf 53332555817037) (lf 140754200363192)) (node (node (lf 96218610196643) (lf 119859250413626) (lf 96218610196643) (lf 96218610196643)) (lf 8412670170696942895236) (lf 6913024067) (lf 3326221)) (node (lf 11879686315) (lf 5436448843) (lf 128108608659625) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (lf 7449468967) (lf 15906611405) (lf 109411845445267746617638954)) (node (node (lf 12013707411) (lf 3473779) (lf 12013707411) (lf 12013707411)) (lf 11584825526706189451290) (lf 121510599237829) (lf 69826438291503)) (node (node (lf 10805821584) (lf 1106016) (lf 10805821584) (lf 10805821584)) (lf 1597507) (lf 121510733455517) (lf 2089087)) (node (node (lf 128104447402149) (lf 126458065109076) (lf 128104447402149) (lf 128104447402149)) (lf 1035941177349128326) (lf 1603340847750594596) (lf 3178789))) (node (node (node (lf 1368199) (lf 3490139) (lf 1368199) (lf 1368199)) (lf 401455) (lf 14966989007) (lf 1071986469458493610)) (node (node (lf 270345) (lf 3441021) (lf 270345) (lf 270345)) (lf 855786745484361882) (lf 16644776148) (lf 7449747505)) (node (node (lf 12013887651) (lf 14630920282) (lf 12013887651) (lf 12013887651)) (lf 15235342531) (lf 69825498701903) (lf 140203706269886)) (node (node (lf 10994736874783114616866) (lf 16912449632) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 119310502109321) (lf 1062975421309026468) (lf 3260715))) (node (node (node (lf 1679505) (lf 3342691) (lf 1679505) (lf 1679505)) (lf 12550824099) (lf 6510223433) (lf 8389501005)) (node (node (lf 981871590655615122) (lf 1187973) (lf 981871590655615122) (lf 981871590655615122)) (lf 8389107757) (lf 121510733373595) (lf 2039929)) (node (node (lf 125905692598437) (lf 109962437656616) (lf 125905692598437) (lf 125905692598437)) (lf 97926681115943859833552900) (lf 1585320401457348688) (lf 3482023)) (node (node (lf 1417261) (lf 139654889193596) (lf 1417261) (lf 1417261)) (lf 129206509478091) (lf 131407277777063) (lf 3326271))) (node (node (node (lf 1433735) (lf 3506539) (lf 1433735) (lf 1433735)) (lf 12752191666) (lf 14698569923) (lf 1135037413527748780)) (node (node (lf 14832345243) (lf 15436128358) (lf 14832345243) (lf 14832345243)) (lf 12819325087) (lf 68725718605909) (lf 68726792364093)) (node (node (lf 127005338443943) (lf 128655343566906) (lf 127005338443943) (lf 127005338443943)) (lf 4899528771) (lf 106993846205060452603936802) (lf 3260687)) (node (lf 11879686309) (lf 5436448837) (lf 136904835899593) (lf 3342663)))) (node (node (node (node (lf 1597603) (lf 3473749) (lf 1597603) (lf 1597603)) (lf 12819243183) (lf 5436465223) (lf 131407546245347)) (node (node (lf 945853788618653843) (lf 3375481) (lf 945853788618653843) (lf 945853788618653843)) (lf 105016045559963) (lf 990910679573217476) (lf 131407411994799)) (node (node (lf 2885984291) (lf 16644104312) (lf 2885984291) (lf 2885984291)) (lf 6644342851) (lf 139103053717661) (lf 210015244501054)) (node (node (lf 128105521160357) (lf 139652204838996) (lf 128105521160357) (lf 128105521160357)) (lf 44535120453641) (lf 130307766132963) (lf 3227943))) (node (node (node (lf 9740205152083120300036) (lf 3342685) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 401449) (lf 16040714443) (lf 7315742821)) (node (node (lf 155035032059931) (lf 3359103) (lf 155035032059931) (lf 155035032059931)) (lf 4094124061) (lf 52233044189211) (lf 1657385143260282928)) (node (node (lf 2751766563) (lf 15302008932) (lf 2751766563) (lf 2751766563)) (lf 1613893) (lf 8523604047) (lf 17249042680)) (node (node (lf 102815948431523) (lf 136354743648356) (lf 102815948431523) (lf 102815948431523)) (lf 8560262138234951729288) (lf 56631493189671) (lf 3375413))) (node (node (node (lf 1417373) (lf 3457381) (lf 1417373) (lf 1417373)) (lf 3422855189) (lf 114912791167120) (lf 110016824868412175078228012)) (node (node (lf 2214830107) (lf 12483338298) (lf 2214830107) (lf 2214830107)) (lf 103916332482716) (lf 120410684874907) (lf 3080313)) (node (node (lf 1026915284316102788) (lf 125355600674856) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 125907840311491) (lf 1585320401457250336) (lf 3178761)) (node (lf 7315234859) (lf 120410416439491) (lf 131407143297191) (lf 3440961))) (node (node (node (lf 1695919) (lf 3285391) (lf 1695919) (lf 1695919)) (lf 16711622825) (lf 46734814781461) (lf 7449960527)) (node (node (lf 14832345237) (lf 16644087928) (lf 14832345237) (lf 14832345237)) (lf 17114325167) (lf 53332555767885) (lf 1711436585126035516)) (node (node (lf 15503515811) (lf 116561655005256) (lf 15503515811) (lf 15503515811)) (lf 6912811079) (lf 15369789603) (lf 3408153)) (node (lf 15906218149) (lf 7315497029) (lf 1117020816129425608) (lf 3457353)))) (node (node (node (node (lf 172037) (lf 3408215) (lf 172037) (lf 172037)) (lf 16040452267) (lf 6375989323) (lf 130307900334251)) (node (node (lf 696341) (lf 3473785) (lf 696341) (lf 696341)) (lf 105015911276715) (lf 990909030104334484) (lf 140203773452463)) (node (node (lf 87650737709102135901454371) (lf 11275477032) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 6644392003) (lf 1135028616763637916) (lf 141304358887647)) (node (node (lf 8560118005452542083208) (lf 128657491050586) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1477220814650114056) (lf 125909316706469) (lf 3408169))) (node (node (node (lf 368657) (lf 3375457) (lf 368657) (lf 368657)) (lf 97318323159184) (lf 8781650092566125297862) (lf 68726792478821)) (node (node (lf 102814874558611) (lf 3473791) (lf 102814874558611) (lf 102814874558611)) (lf 8389107771) (lf 12765570287955624935450) (lf 811091)) (node (node (lf 3020234789) (lf 15704662122) (lf 3020234789) (lf 3020234789)) (lf 55530505150531) (lf 139652943790286) (lf 3219847)) (node (node (lf 129204361715875) (lf 136354877866086) (lf 129204361715875) (lf 129204361715875)) (lf 50033081294923) (lf 13208364209366475784230) (lf 3506485))) (node (node (node (lf 385041) (lf 3408231) (lf 385041) (lf 385041)) (lf 169328146415636) (lf 6107603027) (lf 139104127639757)) (node (node (lf 4093911069) (lf 14228168788) (lf 4093911069) (lf 4093911069)) (lf 138551150084252) (lf 990912328639266970) (lf 141303956185273)) (node (node (lf 56628003282983) (lf 138549740404776) (lf 56628003282983) (lf 56628003282983)) (lf 125908377215173) (lf 7181475939) (lf 3195149)) (node (lf 4094009381) (lf 981897982156300482) (lf 1071984270166769830) (lf 3547567))) (node (node (node (lf 270353) (lf 3441009) (lf 270353) (lf 270353)) (lf 34638710399019) (lf 1531270608053633044) (lf 7449927727)) (node (node (lf 14966579355) (lf 17046741118) (lf 14966579355) (lf 14966579355)) (lf 4228358177) (lf 68725987057693) (lf 141304224653501)) (node (node (lf 26940786663461) (lf 126457259802696) (lf 26940786663461) (lf 26940786663461)) (lf 12027736546106405347394) (lf 15772442819) (lf 3522841)) (node (lf 3288719403) (lf 13758980293) (lf 1117020815994978472) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p2313934 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x5d42ed4ba5949e0f7a5d1c40b06c52e862058368973f15c42d64b9d806a02c250fc513143d2e6e1c285d897331b5c5c98af68fef220c3fb4b978c6a16a25cac5250aa52e4e55e8898972307d402e4b8f82b2176a5c6c15903092e2e2bc85d8971305641384b878eaa2e1640e84a697071bc45c0caaf11512dfe2f785e915f12df631a86b896f71d5445b8b3496f32ae41314b778a5a2cd45baca83094d2dce44e882096e328a42534b6f917220725b6ca7710a12be64768b4711d11f2e3b788770f951df60ac85c28003000447a801f003a1b5445087510efa2be40584b6b8aca2da61bb85ba96cf11a43664b658ae61b3258fc23703152b9620c8b1e8ee7008c00f8ae48e9301943a4877296c70afc1464b61889e155a464cb530e251e8e42e88b90fe10006464800115f2008c00f801d01621dd43bb87550e9620a44098b2b0f460ac447c870909c6120c46e850d11ca23845afc4630a4a12f2000c00111c91e8e1648b2a8003043400041818d9218b2000c01d003e02c43bd874f0f461de43a688430eea1d5445b802116560b2415988f911aa1cc412488fd0a5a1c5c2ab871305c20b9c17e84470cf609bc000818096bb032c2704b27964e120a5adc813115a21025acc6c308fd2d5e346871296ab032c15747a78ea61e9a3d0c89d0f412d4e557885096a32d1437a4b4f8a5a1c6a5a6cac914e92d2e297871a969318d43794b47804600845504b4386be16a2464caf9168623225a2c9db0f752d0e17080b316560ac41408a2d11a92d064ed881491932be44644b3f8cf62cf62ae85ba967715742e04b378aba19ec2de48c99656232459b88fc967305c42ed4b3781660ac451b82b311a928de1248a369193007400f80b10eea1d5445b87790e9a1f5c464830a966b14b438b48c98086232438b87150a6e14cc102876a9667008c010801d0dd21b9413b85e90bde234447688e9046e15740c5859116632c643cf4b2f8d3a1c9a596caaf107d2cae010801f003a02c41318b1d0eed2ca61108078964f20542ac8b258e9a210a591c36d0b752c8658e87d4963f106c3894b1d915a1ee258dc7f3163322b44294b1790921df258aca77107d171634285c4962722e43e94b118da62c3e3a6889a8f0322943c04b0d913622743eb476b80ca02e43b58783914e1e0a585c64914e52c2658087b6960f1b545588716960b129c212871296071a043894b018eaa22dc38b4aff86fe129a0c0c2770302234257ec27715f709241374af9821a239257bc023003e2bba57ac6d511321d2c3dc826295e71b542b28af1913e29042de4aef88ba11fa576c2b90de92bae3a787a295d30ac41314ae78cca0172572c4f909052b8e37a8ae191322b7e45688aa95bb1d2c45586f494fb008c00f8a7c95b719ec38a4ad98a521c5a54fca9f0f452b5e33885da95ab1d2c569c8990da92b46159828a959f0f7427047c18ea61f02566c6d7113222b43dc825e95971d4440c4ac988fe2b1e42b8883102d2b1612f8ac390322b0642487be957f1fcc55ec8ad10252aee2c88ab9946a1ef255bc67b156b1b6c559c7151563225c557c8b9116d2ab62dd8aab94ee225a554ca450dad2a9e44d889d10fd2a9627486f495470dd42dd4aa18aba164254fc883113d2a764ff88b6953709341258018800323240008a9980ca05943b68797912a1e5a54bc021003e090c12f4a9585161f0e3aa87c295270d7c1dd4a9195161e92547c5e30dc92a36340871495171d443fc4a898cb21c1a543c4a90dc92a161be84a7084e16ea541c821113a22f2540c76d0fdb22543f64a7f88c614c41be84a694fb117c23f4a7b8dae290e52187b88f5f1e1c43b87ae94f3090c15f825a94ef22e442e4a75868e1642539c55d0b1d29c607c851f0802103c3184a4f8802293a537c1ff035929b618983e9078e0d34535c7fd114a1f8a534c5ad0b5610341b14a5b8876296a533c69f087601e2532c1c30c65298e2af86370c1929860b585eb0bb9297e2af863f0c15297645488679172219a52dc22500f129662be801894af100c0f6805c94ab06f41574a538ce626a2528c40309bd293e2018704949b1b2c14d84da949706cc1554a498aee1b32523c87f0d6929164298a43915a2262520c88310c5278e4f18004947f096c51ec1350b5d28ee07c82a89473032c26d4a3785e20aa251ac74f10ad28ce1a3847a945328a440e4a07827a281a518c2f10e5928be178872e8c3f187c3664a2d84920aa2515c5790d991cf639e800494531d544084a278b5e16a42f88150944b027c12e4a2382b209d2503c005028a281a510c47108de006250fc51100b9287616a89f09437093c1288018943318b431981f90806017250bc7310e5528563b5875f80921cfc3af4a138ce616f2508c73b141f1ce40024a0d8afe0f743184a0b8afe160400c4a09800a281e0248739114a1d72502c0051016229439c49f993f21da2501c249054d2806398872893ff1d544fec8970da127ee3fe89f9914a202a4fbc36d094d27d642e85ba93e70bc415349f18cc2197c02e49ef87b614ec26c49ed8d9227524f5c64913d30b2437949e7868e25ea1c0c38113cb0f5c19a49e380ca1cf4453876a93c31dac03249df8132025a4eec6f113b71d3445749d9911222e444b49d786520c9431549d582e217724e9c0cd000e01724e8c027011a03ac066806700b9) (ReplayFast.packedGroup 6 0x27c12f4cbf889e153a65ec8bd10c322744304cbb813e2f0e5e186d6997315e43154cb78dae226465ac74b11562f023aac377089e129c40e8755107e153a659c04d119e04940a84751925609045ec809f10321d443df8c9384ba09246494cb1802600542c14caf903e22b44454cad90261d2c4208552945311741bb8347094e28a423d4cab811602140358903009e233c1c783690769296648188cf0af62962654c74b10262f62653c5710d99329608686d50aa62c96592889a9947050c1314ca1806a050c58f4c9f82862a8264ec52309c624cc4958c9b813e31744098c998e96210464bc10d0aa532565b7889699270acc4914bc7813e2f1c62e4c9180ce012c647c095019d32361dc8926991701340258c8985e20b5a643c06b00d2013439487270e0e1c146438295038a04bc0988bb30c55321e035804f0c5e18b4263833307bd321611b86b4919324cc4a5893f0f722322641c67117d9305e27187048e9f1ee449f855f0e9e251c31f858f10aa1d344578c17124e12a4495893309f21bc260bc74f182d307e27c8932982f24fc2af87b9128e18fc2c788550e9a22bc429874b10fa24cc60f8c250de213f460b474f8f7224fc2af874f190318dc2c7474f8e9e24ca63fc45d08f51d3e36e804d0b0a013c335870509c6214c3a588410e9e24ac254850d124e24bc63ec44f18ab14942a7474f89c6215c3a7881717b12f3609386cc969b1ee449f855f0b0a013c0268b4d095224ac4998bcd0dba3152636c705128d2f3649f8bcd18fa1cc44a3863f18d931f65a684a9125624cc3dc893f0abe1614027804d18ab18dc2c788570e9e205c62e84e309f231544a34c7b8112021463cc27717552f365a68933095224ac49f894b0a5a2f3463bc6750e25313e3388712979b11740458085116e22f43aa874d102220845e64c4d86da0ed2464c52d0abe18dc33a88c90b1d2d365a68926981f0a6c0664b4d927e1ee45a6892b1266157c2c2804f009a19ac31b844f0b1e214442987550e9622dc43e8c4d127e18dc499806b00ce31b43598c4f0ce2303a63ac2e10e2d31ce2918c718ce21c9a637c10d0161318613b8270969b157c22e83471699316e158870c98971ee46308c4b18b6250c636c93f0abe1ee449989470b1e214c42a874b0e9a21f44578c250de2039c27c84fd125612a44938c17927e232c03d844f18761acc10281db182d1cee39d876900c91d7602483c70ffa1d724ecc6c513b21b5a635c1770bc131a60bb85dc98cf04345b04c4b98961614027804d0096233c335870d092202a2632cc610f7224fc631c55f0b1d318631b893e98bf0f842704ad985ca2b62625c93f0c6e312a62ec45d08f9312e62589430f72316e49f855f18b32aa42c74c4b927e18dc6254c578b061b32625cc4b1265314e46183070ea71d4c3ee4c4b8562312c3dc893f0abe314c62788b70eaa21442c74c538562312c2c2804f009a314c256849118ab19ac3824c538096233c25480a898a31a142dd4c4f8e623136621894a98971ee449f855f128e18fc6128c47915e1d3442a858e983b2fb44a547b9927e1ee43a5885f15aa250c6238c1c988319d438a4c1d8abe04d46208c1c989308dc0c44c4795aa250c0a18c4584ee247a621c67517d9310604480850336068c0ac85eb142624ea4edc9db10a930fe4998c3d889e1aca61dc44f0d7930e6044808517e92b5656a87b8986f1a142de4c35846e0c320bfc17f060930ce1a2858c986311945084c2f8cd61c32616c5cf04e930ae2718c29866e127a613c6350e19309631f86f2984711fc27d8c2188c22822320c55f0c820d242c64c1f89fe1bc23dcc7b9183b050c48f4c118e621c12603c2f112451ee609a8089010a301c49d87b9128617ac60847b990a624fc3dc8c1b8abe306631b858c8f73301c49d87b9026a02240428171033a17b449386db068a0cec44d813d028a1d343eb88cb00f6001439c873b0eba0124083809b058e0974183824117d1305e33b8a148e7f0434186473d8e7e0d0439e4c158216285650a80649827077c0ec830c982305c40ce4c07927e157c31b8673180d303e3938705181b14342a04c0b8f460e6a603c853026a163460489430da2225c3aa885d0b7a04546034c099812249c49989f586ee113c359887b117227d2604c089010a17d45fa4c0791961b4444b889b0eaa1d3442e887f0b7a16ec35986b50622105c5fb820100f62782602c6150c1a0fb41e349ff93fe2172601c09b04b9300604f8aee97ff04342ab4bfd86ee17025fdc2b3060d2fe60b1879517ef1cfc39e4bf584ee068a5f9c1590b792fc6178827497df090c159825a97db14b43894beb82b22fa6170827497cf027c1314be588be139423d4be382e209d25f0c75d00912f4e291852917a52f7e0ce891e97bb277444d4bdb8e9a20545ecc45d17af027c23e4bd5868e16325e9c4d9125d283e39d813d141d2f4604f8bcf959216325e6c4a708fe0db419b83b497970ddc2534bc98c7e1bc25e3cad510252f0e5e188a0978b027c4598bc3959611f25e0c2c90de92efe31c8bbd8de22eee56a88aa97730ed44934bb7868e16345dacac708f52ece3668331174a132c3824bb1834e06ac25e84bb016a0f141e08a08975f2ae42c747fd914a1ff216dc32507fe0da216cc2db00ae0b625d6c46909b52eae0b881a09753102420285a8974f)) (q (ReplayFast.packedGroup 6 0x13826bbc237061535d63248b3f1ae733b43784d71913a1fd2663c6cd0c5618b41ee8cc69adf18a41574d6d8cf619d449d8579127d282e3a58a0b0e5535ae033804b1ac535a633985ba9537233c4818a9a9acf019c02582491ac709340664d5b8aba19245ea4d578ce21aca6a5c8ad1a953386339893e991304342ac4a1b8cf6333230fc08b010a240c03583b907760d441c74485890a250c4998d0f125d12166ab8933143612143a584e319c2187c4a587270e561b946ad8671009a012c6b1863519121c1a6b1c93b0dca24dc6b185f5123e359c44e887f1909359e2fa891f10aa333a6b1c927089e1acc440810d110621142ac4d5b8ce20b8449b804d009e17a43498927127e19ac22786370e0e0ac45d986b30fbb350c3ec461f9aae24cc6708a1b090a138c49785290c3e0ac43ee4bb3821a0c1a3eec6e904ee247c0868237061a1f743ef884b0aa5187e4978529126e013402787070c6a19ac6ad82e105ca2ecc4918c910492187c1534d5b811602146b1893b0cf6356c38b836d117e220c44086b30d6a113c11b89271acb247c2fa83b89ac71b942f485eb124e247c11b8c3b16f621ea6adcb3f197a1c5a670cd57126624bc398894b0a521c0424284e308c6356c67088bd117622dc44e88ad1172208441587d3097a02cc5d98cbf124e27dc0458085077235862fa891f1abf08dc6aec10d061533864978529166a1c4c1728bb3124632441248ce09ab7118c2948841108e22b4424882b118212f459a80b31765356665e87129aaf012c027851e9aab138c5ee4a1b8096013c50d851e9aa72eec5764d518bde2a4a6a5c8ab0de1352636a89429997166c3664bb385c20b946654a1b9766249c50d8943090a24bc04580850096013c499851b06be0ecc1b684630a4a34d62538cc9992a1b6a5d9ca1b128624bc2718d349527022c0428a929437286c497874b176624fc66485ef0bc617c4493893b123e19cc499844f1a961c9c2f78927089e17c46a4891e9a9f220c4408d4d846e1aea6a5c7311a93252c2948713046e22fc6a3c6bb1a87220c4404cc994362ecc49f8485125e013402588cf009e138c37586e50e621bf44a589330a3614a4664848b1a8615c42ed85ab0d9a063409581509a8724ec6a18c7699931b944998731011602142d483bb0d8e33244934d45866e0d7c69889269a8722f419b835f113a249c3fa8d3186ee34be227839a97670134467806b009e19642b9862b07be005c1928a26943712143a58069009a012c467890300d6013c69d8d311286350c6a28bb30d52178c2d485ab1a5e146c1ac848b07be1b343188a1b03892ece026804b00d61cc4383872b05ae0a541498bb30c613516034806b0d4e1a943988a8e9a8701a403586fd0cb22a3c3524d319a7619c4242892f01160214034804b00d6013c2718d310c6a196435289330a36350c6a289270bca0eea6a2c44f0d662204441884518f9350e1af89271a83113c69fc6b31a7b2c4443f4d3b80d201ac2b985710d4934e619b8d378da22e4c23d4d319a6224ec49784e31a7216a42f28d369a73013c025851b125e138c1af8d37924e34d64998525164934c6025804f0a3601ac03485b30d4a24bc27189331a62249c699c4630a4a1d52698c04d119e0d7c2d485af0be60544697c06b009e005c09183df0c6134b62948ccc9a571c4c694c8b7117220fc64b4ac190322b0412e4d2785ca1c52692c1430b29348e1bb8b3c98cb1a4c6324d218c6e318a68fc67b06ee34765ba871288e7004c00b84729a37027c62e881910921efc1598d198486097268bc13517dd2b5649f863715aa318a688c5e70b511db63b6806497f70ddc556caad0da11216497804b009e146c28f8933090a1d2c2718d11128612a4493852517f633264a5852508c601a402688cf1206113c2a788431082211c44e88ad1092208441588c1094e12ec3898c7706ee0ef4338893f127615e466486cd0c66331e50d8cc697f71cc45fd872a8e9f178c3a7893697f712a4493844f05c204342a8884710920bc43ed8bfb124534561bb8d13894e208c44188630b7534464998d0f89c63436368889b113a210c685c525192d342642488469a0f0bc45054d058c721bc2681c0150196317a67ec3b3124d303612486cc8e9b1d3404c87bb04b9297652e860c941733f43a5806900ce0134025872f04920a9c1548a0b019e32440098c0d0d99282e26680cb14161b32680cae10df533fe36583dd141a0a942704cfd8e02013402582de94b319242c64a0b80d601a448188cf14b2282c3524c0d8c4a071a3a5ccf1181a013c026804b05be1d2c4918a370992147a3a5cc0d128e148c2718aed11561d2c4208c97126533ee324893699f332742a94cf78c6a16aa67ac4e3178133ce1788728993b2dbc41f4ae395c61b5a606cc9d00d6019c6064cf180d6019c2a24cef8cf61c4a5eec6d30c922f72676ca77115133ae3598ce9916e339e45c887a99cb2e0437a4ce397021c4a670cc770cf624fc515893a99bf154c37a8cdd95be210266dc6730aca16ea66bccd70615334e04c8cd299b30b8466a86b499af0b8466ac6710e510bfe17f855299a70cdc24e4cd199621b32667c14314e5333654e8712999728b44914cc980d2013400b857f0c661b3412481c4998f092c0e24cc58bc61aa2661c6350b192a065408064964b32fc59286d09983) (ReplayFast.packedGroup 6 0x1272519c45f1465369e17c872a9aef050c6bb8cce9b4b245c03c4da389b6137419883e09b3b15742af89bc9af303b426f4769914a1da26bbcab904b535ce19283e09a0f26842548978995f16ec5b6858c98131b1465784a6980f009c015849e913717344a380af126e138c3248947177a250a423c7370e4d204e5768c068b9b24dc423874b015e250c242893312761434495845d0116021427186d11a6e226444d8897066e0d1c25788ad113a22e449383b30776204c3eb881d06da17342f6847d094e247c055852d12961cbc5c2c2e11aed211e242850d015e24cc4a1874b09c612bc42348638486096a42bc47b158e1642423c9371256211c4a5855d0b661174045808500ce012c481806b0da234dc44f8337068e220c67e892710c60ecc2e0838f02b20054237832b09c235e45f880cc908f117429686d11a6e225c19b88b919fa2e1240ac3470e9f0e6c55f847a815f121405789331ae61cc43a5872b05c21d3c49d884709c614344958d071b3a204c40a8817115a227444187d510fa368c42b89370aba2ecc15887070c6a163c35a8135046e302448f4da38fae1cc432c87071b430ac45d94d9f8c9a163a6cec485015e1434495845d09c62f5a6c7cbed12652f6e5ed88bc9ae71d3c49d80af090a1434495894b126614b433d84e3116d354623e8d458156154a683c93b00d201ac49f86a50ce630744a5852d116f1c4c45e88b7113a22e440a883f198f154c64cc0ab18b9307639887268ff3326445540af9266251c3a7893b0e9602bc338867b108e252c683872f12460b8415c87f9115622b45dbc7d51765214e11b86bc8ff3251c3a5874f127602bc423867b1296341c49184e315d902be3a78bb7128e121449984691276138c6b98927089e0ddc6a88937015e217c42e88ad1172214c455887b0fe234143598d45127e18d42b98c1c815f1d3c49d8d73124e0ddc6a8893709c6251c5db84851266363c23485bb0ab602bc45688ab0de21fe466386350be21b3465985ae9ae7138c3a7893b128e2edc6c78d93126e15743248d5119fa0cdc4eec58d10ab277442a4d51928e19243a7893b0aba138c6b985ba815f16ec2ae89371aa2249c22780ae99fb022c042836d06ee33f26a2c3371a8a24dc6cdc55d14b11fe637886f50c9224dc6a88d45124e1fe43fa844f1092227444288430d760c0c2ac4d99889e365e1bb85bb10ba22e46cac7f11b2300d41d04d8f8e9e24ec5db84a9124e0ddc499844f128e138c65a80ae998f156c2ae86f1172e24da60ec5af0b5217c465986cc815f1fcc42083a1015e15625dbcd91128d2886576809f11662b2c62e48c988ba363a423c6710cf61c9c4a5482188ba206642f88ad10262f5a3a8c24904e91d3e3a7874b11922edc24288c90ea21b2c46789031442211c286804f08de0da4499892b08ba2064271894b0a5a208438b82e1177305dc13a48218116021445e88b7113a22e4410883f094e32fc1b68bb88ea31214464850d0e9e15e427187510d992326423874f0af212143a5804b009e148423486cd1536013402783dd09c235ac3378cfe908f1d3c40c89330af21214034804d119e240c2718847128e143432c892b0b5216ac22e833708f6204445c88b7119219c43498c1c919315e42ed88c9198d211e3a78819126615e4242874b00d2013402588cf1206013c27186ed0a4211a43668d93124e211c4a586931af21762423c52d197e210442388ad109222ac46086f10e2618d43388cc69b2712a46a84d91925611742718d8f97ae205444e8d8d915e2f026c2c6491b09362e5a0847a9b13227440a4d87854a1b3240cc819126536161a38d8388f635ee4ee88149033178c49b8819128e1924026804f0cde17a4493874f0af21214034804b119e240c271844f0a4211a46638671191b1acc632cd4b10f920662f489270bc624dc3a784850e96138c2868933125611741a3847b102622b44208819176f1cc45c1c6930e4d20664a5852d197d1d3e24284e3127e1d3c2f185eb0bd224dc48f89270abe18dc40c850d125611745db48198c6e251c27186f1115e22ac44e88ad0fea2104499844f197e00d425283a08e9f1d3c372893f0e9e20644a3863909c624cc5c18d0712460ae437b88ab115a1f5463d891f188f08dc39f4b839266251c31c894b0a5a2e0c63b48c98242288240cc48501160214271850d126624ac372845d0e62252c33a852d0e2622f445b889d1172208441f84a7197e0db4646474f890a1d3c2b88937103214346bd892a90331d3c2718571126e251c49f86370f72156c62386f08e9f1d3c025804f10323194290848f128e24fc02684e30cda232431c85a91a0e24dc49187b90abe311c5764c65903224fc3a5804d009e19b44648727128e012c027852109c6123c2d489371a0a276c6324d81913a2152464c04f009a2064336804b0a42123c2d488c9126d2066242850d12561d3c22e8933127e01a403588190e62252c353852d0cea17643898d7f86da2dd26becb73094d2066271874b090a1434495874f1af624dc373806900d635f4256809f17b2206442487bf1afe16b41d285dd0bb21a9c134872a9aff12144678903026a097c12082430d9a248c51084cd02460ab26bec4850a1a24ac22e84e305621c0c2d485ab066e04d423d881910921efc5f34d7b813e2d323bcc89d0ef135e66b38a9b0656))) (q (q (ReplayFast.packedGroup 6 0x137c32d89d09cc7269c274899a9cc3005c09783df0c6522765d1889c9cbf397428f84969cbb127407b84969be311b436649058e96142c4824ba3857e1bca48dc82b09d2222248cc32506aa242a48bc5db0bc20ea42ff4915857e19244838913968a1bca488c02f04e5243e02c80cc921b00c401785e0921718ac453866e921318b42d788a582462292483c14314f12416263850f114e0172481c46907ba0f54263890186ca125a44ec89d0de123ee25485e90dd5238e121814304b5231e125824d109923161ee8334917312a4456c5ef0dd5229e31581ed0c6522960f48150913b25a42748966912b050453948938faa21f46f8830c91231554447c8810d79006646f8018911723ec445488991ce2222441c8f7110521de47f8876909f23cc427484d91b62132424c8ef109120ee475883a9067234c419482f91ae20ba415c8e3105501e646780789053233c4144825919a2092016c02500591f4600d87d0911b00a45d14039804a00e201dc025007500de03e803680f3231c03c4011802201e2007c00f00f1003600680788033242c00c488b92320062444c90f0031220e48b801890ef246c00c484f922a0062426c9090031212648980189077244400c4833920a0062417c907003120ae48680189053240c00c482592020062037c06f003101b60368018806300c400c402f805e0062016c02d00311f46462801880e301c400c40498fa20122002c7d100091f3e3e887ce8f371f443cd475b8fa21d6a032c83b00c91d1641d87448ec721dc3b1474790ee1d1a3a1c8770e851d0644a87408f2322543c84809914e20ca3ffc8a70ffd1eae45387aa8f5322943d4478d913a1e32403c8ad11152016456882a8f8b22b43e2478b91721e2a214c8b908511f7e45c88288ecf1f7c3b347c98fbe1f223bfc7df0efd0fee42483fa8643212419040e9909203a23f0c849105d1ed6424882483cb220c0f2411f9106047a362c8930d891ece44886c48f1b2234362478b91121b123c4c88f0d8915be427856e8ee321342b74429901210a21fdc80707f51dbe40283fa86431f8419042138f6a084a0f2c7b303c9047e3c5811e8ecf1e3408f40e98f1203a2032c77100c91d8e3b7806480931d9c02447618ec201223a3c763009100163a380048e8b1d1400247438e8600123a0c741000929962c08a64995f15746574e598daa26b2668c09319a1340e2388d029c6f008472c4aab8aba2aaa700c5731c6d321e3988c869b7f19cc5b545c58aca171263dc0311b7d2c4e2f28b129773092c5dc4a678062299a0a3c021028d0d36011834c94db008c536434b80460d2a228c08308a129862be8a60806f007401b4ba383d238025d0c02b174529be2f58c7a88b300ac5d044578116115a1c7c031071d0e260188388871700c41c5438d80620e321b3c02b06cd11560458458847f022c22a40a5804e0292053c027014d08f6044823c821f022411f4087810e043a01cc02d007104460438110807700b401d41d183a229ba52dc03114b50d8e01583628153009c054423b811208ea0abc02902ad05ee017817a86d300ac1b4436580560d921b5c02b06d50556014815482a700a40a94151805205426b9c3ff1ae50b6e01582da9cb717c43754e598aba159c2b48739800a051c39c88a50f1d395e1248dca9cab03e42908e5380b60b7a728c3db09b1393e1ed86309c9b33a438a4e4b87b618aa724c3db0af21a543154e4787b610fa436c88310d938d671a86d49c8b2abc3894e4382b239061b685dc9c7f225c5578c768f7722743dd4e3d88c62dd271dc533131138e612882a890d322b44344e378cb618ac1ff85a89c6b22ac44c4e3381de0aa2718c0ff055138be0dd82a69c5b039437a4e2b879e18aa714c1ed038d389e0f0825a869f0e841d18311069d389627f8e2385a21bd2710c09b05a209723b2c04910761d9270fc5331c3b118c2534e1b8d7e163270cc6350b5d385e31c86f29c2b13a44c44e13889e33ac5f648819102220c4224e1195be207a3fac89d0fea0e826eccdd90d65383e63b8e0d97023412705c55d13191f2e3e580649c1313a4682418183020a9a3f3c8950fcd381e1588e05813209723f2c8a70fc9380e31b89909c03048c0aa4dff86da0ee26fec12b02520a9a6fdc6c90ae615dc6fcc1c7054d37de3388df586da17626f9cce90d6937c62a686bc9bdf13a43784ded97021bca455c8ad11561bca6f5c6930e5d37a6342871293f327e40324de783860a9a6f2c22902b2066a6f0c36d1bc1378e19b8de188820eca6efc5f10dcd339e359885d99ce21726eec4631311376e35a8dd98de6375e56f887c9bab0d742d44dd3917a1c4a6e8c2af054e03b450c476980ca1da43ab4dcf8c6a1af2334c6590c59199e333805b0cd1334604a8cd08fd722943f54dcd8b1e16542b0834a9b9705c41364dc980b2015c3354dc788d214343848bad1b8b13640fc80ed149e0172589c571070a177240ecb131039370e457884309fe1bd406f855298d315f46344dc192aa26c44b4823705ca0c12647c2490d9a0a9c15682ef191d36fe1778a5a9b7b145c28a805c9b7714ac2ab8db9882e129a6dbc05900b60b5a6dac10105f536ce22786730c721aca555c6d3155617026d8c2b912dd29a65348daf805616b26d6c2410d99222e44586c4965300bc5944dab85e21d426d4c0270056) (ReplayFast.packedGroup 6 0x2712772c463117a23046c48b73161e1e3468484a70da200044c984e51dc93b2e12187130ce2305c7658f3109ca179433a89c5164a2602798cc7713213b2e23189bf1e5e35462728cba982f15cc32c862b0e0a1c1c5278eac8ee33a8c3b889b1132e2694272845d0486305c79689c91d961594403878b108220446a84ecb8486265c22e89b109ca23f437284ad013e0e4462e881116de1f7c3c584a7097615ac7654b758f8e20b45d8828a8ee33a8c3b88b749e5f26244c7899108c63c8a5bac2431e5a3a8c797846316ea262c472893113563a9445e8d890f761e342b5856d013e317412e8a1109e213b415d8be09e5f090c4c4899f08ba3c8c4ce809f1d4a22f46c487bb08fe097c73fc337026a2e7a5bac2431e5a3a8c2318b751e460b941598b3507f639fa796c5730cb21c1438385a908163ab607c851a96eb3a8c5ba87b511823a925bac58516ea118c253836d161219c4786871296eb118c4768ea51d5a2dd2793c4ad0dc93ab6121898f09ca3ab475247718bde178c3b8898912f2267422e8d1e8ee317bc2f184630ee226a468f897a8ee3118c12185ef0b0a1dc479684a700023c9a796c7b5118233ba795c09f09ca11f2793c46306ee25dc272867b0e263ab645e88c11b121e346848ee48ee3118c2f1898f1e4a139465f8ead1085084e1408771042626bc78bcefb139d0fee3a988c28457347c4c242139d463c9c4d88961134a090c231894b11fe305c10989c3045627242b28c0906ee2a1c4c3422b8ae619642d587050e0e07d46de421388c6090c60b82b3129223f42b886e50952261c0868f1713923cac3bc87bb16e61e345ce8863094e15ac2b6809b026a04fc1b6837317ee28442d685ab17c22c242ee89e1066e18d427383c1089219c40ac82e3045606a41fd82129e57043415987d710862ecc39f85530aae0b8c11884eb09ce111450a4f178cb23c5c2d44c178bc617bc4e1898706ee129c6048b6f0aca20fc4e48cbf0cb2305a794c5651a293c9e751827b1df60b94159871711861d4c6e04f258bc617bc4bf4f238aca1a144038f1f91761c4a78cc43b07113c5e2478704961315c42f185d88ee30a047518771134626bc4e5895f139e118c12186d51132225c58e8805100e2abc58447718b0a3a8c1218f17139a26c447e8961134a118c36a8899113e225c4508b1d100e350c5b78d090ab6129c18e8bef026a04dc3a28f1f1e3227243b8865906ee16bc790c35f130d3c7e2d585ad0c6a0d7c78ec987046e30ea78cc56513860c744a488fd0bca261c1b98cbf089e13ac2738f190d661aec31e8f1b845a285278cc56d0cf2278a78bcea31d4a22f45878f0d1cb13c5631e8be09e2711ac1ac833496132a5c38b82e90e261afc36b889711422dbc68484a71de20c742128b089e2315c42d442819d460a044d389bb1e1f3a94786c8c30ea63c2e1728f0985662eca783c22d0d752c263b68b09026e1d02782c2e914293c0e364826e9e0329ec4714eff96f6225a777c9ab1d77157c40342819d463aec1408eee9dfb18d42c742818502258477dc2e51df30acc77bcb3511861d4c5d9428185023b1647182b3163a1f54449c23706090a060a1824308c6224c3c587b3100e3024428883f0f6e1f8445d800116120a0476289ce8503050c1218463097a154c14080ab04c13b160a184e31d8a163a584cef105d21c4c212873b1dee13ac2738be10576218a449c8931612273a449c14308c6224c58e88051df23bde77b84bc9df3138c0a187090562218a77bc28110c5224e2b1856108c6207c42084a700023bc4449854f082e0b8c4f14ef589523bce2f486e49de3020c03f85569127138c38287090c6a0ac411b88929ddf26c458489549ddb057c0ae89e29dd7269c292899a925f24bc008800d001e20aa774c24308ba139436a8899112e228455e880716de3b9e68484a71dcb0e4c2a74ee3869a3b8600287e89d9715b475f4393863a105c23d839307de3b2a76fc55d0abe263c34989909dbb1b1476dc7c111c53b6636989b69daf090c4034ed58da62682754cea9016d3b4e2538ecd100e02dc1228ed18e821e12767c0d7016d3b362ae85631d7d3b2e1a687e30fd628442b4837e9d93092c0bd4ec7900e22ea762c6350e093b0e2b185610aba11ec1a38ebc9d8313946544ebf883a3af61bf80050fdd3aee4d28b0912a53ae65088be11d6f13dc75ac34908f53ace1e48eb18e822002757c98b0a4a2622756cd8917ad3aae6c4882c96130b9458488e29d531e0c4f04ea78daa225c5578ea585ca1c5a471c2b311c53a8e751852d0a662662751c9b10a4a2692750c1b50c5d3a7e4d684e913413a76217843907713a6e15c83049d33070c6e84e97889a111c50a4e95806a062a749c9b109d22692748c21f044604ca747c1750bc13a3603b84351d1718cc45381c49d1301b403885409d0f10bc22b4e85821a1552741c439071d30de2b28c369d0326ac274899e9cff2ecc4d54e759cea39f64e4863f137539ee4e489c31cf319cc3054e7781fe033273ac9c91cda26ea739cc4b126d39c66ce863f0b1939be427883b1cdb157c2c64daf805236ba4e8c00b0ae624144e84d91889e36422a1c43d0d5201cc2a2453f8a8601d429f4e6b80e201b42a24e6988d615fc3664e678af61762529ca531355399631c864913692746234857306b20f7424f862b114e)) (q (ReplayFast.packedGroup 6 0x83410181889f6b2784222c44506e60e8264fc52b13c12dee271849b092e2dec04c8337130e00d47da4b7b892e0cdc7f08ef31376327c4e1460989c6252447e824310c63cc412e81370eca02643d8849b093e12a419b8987006a3f7c232836f0c123f64147839d8f8e35c45b9839d0a8e129a304c209035e3fb430483210f652a565dd8aed1c4a138c27e8a7b057e265c7b289bb0486252447e825d0132127c19b835f0daa261c44c889f0fee3f7c01a839f063a0c6c403476b9fa212cc1098b7b12aa0b9449888e504860afc54a88af11521eec3e18aaf04ba0a3438a8a8d01b21a0c3b54a9584860afc57686f307f22a5428280db01ca0a3412e87bb0f8d141628287471069401e072900594f609725bdc4b30486084c15f82e516f62474468852d0e2e22ec56f87c515da3894379828d0516400e27e81d71fad400600788329fff1ef43fb839a9ffb003c4414b7b89662dec7bc8243057e2bb427e852d0e2e22f445d88c10f761f146848281051a3bc47ec4f7984860afc71288af11521eec3e18f789c4338945a28e209ebb14bc12182bf1ff622a43e18aaf051a0a2c7ae87149ff714bc12182bf15da1bcc27e8a950ebe27843418715117a22ec3dd87c51ff33f641464a9584862a527fbc8b31a12154a79dc4fd1e753fd64ed86f29fe71a144df4ff1888a155a7f7c4650f193fb630381ae9fd71b242ed4fe986be16c27f3c3a312493f960d28f729fc715e42ed4fe186be125a7efc8631e623f7609b8a089fb70d6424b4fd99e623f5e3a3878701713f5653d8f309fa3084c7e88fd39f9a26c27e8c21305ca3f4c4aa84b31faa24c44728243057e1a0c7e887149fab255449888e50966090c15f8fd5151a3f4645e88bb0f762b7c3e28f5f1e622bb414685011fa21e045f04fd584860afc3b1873b0f0e3f5457686f30a02140c5f08a959e62075c54a87b69fab090c45788a90f761f0c7e8828c9fa713e45768b7b96f622a27e8cf5f01713f3e5208788960b14dc5824fcd89f228827c9c52f1f253f0639d8fc113c13f2e5f0834114213f262bc85e09f8f1d4c4494fc58e121c1c3328a1e9f8727847a984610e7a11ea7e0cbe11f322fda7dec7ff13c13c5e21284a69d4f158c2b08bf68427084c13d8f17136226bc47389331f7a262c234850d1af237144d685231d4d3ef64d88931048612cc1598fbd14493efe34289aa9f7b0acc17282430f6e2c743e18aaf0faa0a3414587150e2e0c1c105842701ae1daa7ddc67513553ee67a98bd708c311845fb4fb78a5a33ba7d0c7bf162e2b2c3de87f7146a027c01a83471f423ed65ce854d07453ece19b85ac9f6315cc2d54fad8252071278bcf171df6090c7d68faf85663e127d6c961129223f4121845d013e0acc171810d04ba1edc3df8b1d16de2b2c68487d518ba36ec39f84fb09ee1cec1188be09f572b0462e4fa98496093443b4fa78cea27127d2c07d0102062a7d1c0b309b53e861a3847b0d7e29d27cfc205041e060a7cdc6d511322af47cd4f9d8e7627845f08f530692120a7cdc73b0eda27845f08f530e823e66230833d08f53e5e58787c69f2b0cdc2d74f9395ca153a7c8c28d1eba0a2a7c7c5790c593e361a385948f5f02e43d781ae9f1719d44da4f89868e120a7c3c6b50d6608b474b4f85813e2ecc590825c9f0716040dc862c9f0313ec7bfc0a118b93df622e878c9ebf090c15e8f5b8142097278bc2131ebe3d6c78b4f7b802200340174f7984ba03641464f77806a06227bac60d07da185279ac5ad0b52048479a4f7381720a3a7b8c5730cba16ba7b7c4491edb00d41d14f6b849a025a7adc27b1df623fc4a58961132e2734234850d0e121c146e282b103f23d944dd86591eb60b5a7b4c64b089a1aca7b3c68113c53d960a18a7b10c53d8e58c8d249ebf084c7af8f169ec3012441b85089ebf09ec77d894b1af2265a7aec20b0ed5371638487051b8a136a6e3c9f10e0d35e628687090e0a07e42348c071b8e35e432c866300ba3d6e07680f509be127c7acc4351ae535e628687090e0a07e42348c071b8e35e407a805d149e137c0468e769af307e4234850d180e126c24f84a9081a0d9402e83251af13d5e0fa81509eab19ec4d44f5389f613dc3af4f3184863cc27a8c25f0d7e11dc2c84f4f826e04fc6104ac5813e2b145eb4f4d8bc62e7a7a5c46114213d2622786750d653d1e49c8a1499a72c6458e859119a6097a7a2c56b1e87119c4034f418e761f8a79fc68519993cf62738f3b8892153a79cc3371e6f16b42d48f3583ee0542799c89312b93cc615d8ee9827e096a773c18b031204540b24ee58fd61f8a3b8c6590ee236f43824e59889e26023b8c6650ae61c1c0fa81eb0b5e18b43188359086e2e92140c01f0042097a109cea3050216141098771132a268c4d788f9139e13941218ea5182f117445e88c11b122dcc773878c8ee316147518771182e27344d888fd132e3ba44d24c179d461dc460b8f2d04863ccc2318ee513563c8c72c8f3113513cce12189891342267c22e8f230daa2674798c8970ae22dbc55784a71bee1c4a772c2430b0a3b947524f2f8a9e2d6c23d4b87970e225a6a8cd090a9d305e7978d51135a1b4444b8aaf0e2619c460b8c7713553cbe4d086d1112e2abc3898671182e3b2e63b899e9aa3090c2c284631dca1c4c76586710b663c8c60b8f2f1aa2) (q (ReplayFast.packedGroup 6 0x13fc16186f49e77408c79d8a149933154c6c48c98a13b3624663cd09198d426e66e86f0a133138c62d50978bc616aa84ac64d0d69424e2b4815d0b7940b62bc86590bca40b43165079864a41ce1ff83649c433fec24f488f8bca3882055c0ab111e3fde37687329e433fdc576488f9b8225844d880ab139e3c84159823720f226c44b0823705664224159824304ba02644d8888f20e628944cb507586ee0e6a839c9611362417c83a9072911f258411b82b3111e41e64dd908911c5223e4b08237056642244479079132d223e4b082370566223c844cb1d210f1f5439f488f92c208dc159894911fa090c12e8863013204d4843908909c614344d2888f02163f54848c30d211b1d4c425488f9e6208dc159908d111e20fc3e9854f060a423e223844d05c62852447c2430fbe12ec3c5831f1fbe11341f6888f0a9d4236159823708ce3f7c226854f1096422e3a9873ea11341cc363845b0b5616bc2f785e3066e261c4e1844f06ee129c828d0510735421e159824312c2097404c8237129623fc31a86fd0cc6196433289c900ba0354839845b210e1f4c39f5073846e127c39f87d71ae241ca843c2b304862dbc11b894911fa1e2c253856b0aca0db47ef89c3089a2c24338873f0fba1ae2841c0b309c13c867909082a10b11341fb86b29f2b04d47ca50839b8227344cb90818da6226483fcb1d20f141f60d280b3051d41ee2b58740a0f3090c7ecc2b314493c866e08961139a273c1598f6513761b4c44c8b1d1e420acc121825d013209ec82f85231d46143480d8fd89e4337044d889611e422732821c36f20b93f5608580e50aa53c861598f651376252447e82430dae32940868fd51132227c44b88a111462c743fb8b6f1a121d4c12e8c030aae0c1c04c83f105c63c847ef904308ce36ec4f050778132127a83ac50d1d4541ce19b835f2076261a838c55d1385406e80d849ea0df3fec26d4f2189c611d44a488fd134a3d8423483f507e2127c7b68f20a0db11a4286849aa0d711a42868fe0a0d30fd46924dc19df637027bcc7bb04b937064aa8931048609ec17282b31b821f5c3ea87d30f761f145578f3110c60a2c5468715026e082c4f086751ef1419e1ff84dea0cb113c4a750638b5616bc2f78362a0c32d14576505f88d23a8a82ec465094d416e11986510d694166274905795da33742a7505589d22bb2829c0831d2d41465b787f0a09f118c403504d86da412e22e84a6a093093413750478dfa1362787c5291e1d41163ef883ea087300c798875ea0830b947fcc2b311253c367868ff8a07f156c591503d885a08fa7fcc2e50e2e1c545468529125a3c2c7fc86830fae1d8c3dd8787180602e281dc44f1ed940e673b84dea06f12a47f05035a01e1362819c4f91aa540c62d7902f914a18c2816c8a50b5540ae2389029849a1b3280bc4eb202d409e4e2855f136d409636989caa047113c65f80e10aad4086225863b0d65407e125901d8b021b3280dc35f096140661588c26a02f02d425e5015900a130a809c035073d40467fd84dea01f03fc26f500d8aae0fc42a9500b87ea153a804c1790bc1400e4d98b8b13693fee075808d01493fe612182b31fdf2ecc1468fed8f8a1f527ecc4690a1a301c24b849b175a136404c80eb011a033419283ff04ba01d403382b107c227c43864f9184863e427e8c6590e193ed67a989e09f5f0fe43af4f798f5606ba7aec6590b5d300e12182bd180538561218fae9a8b227c52085c28583069431641d785821bcc0eb828a98431a0c7834a958582227632886f28427308423d40ab842602ac44e8e9315da22cc68489b11d46325a483c4f91c292276055824304260afc44e895512a613a42948aed115e22cc3dd8d091a8a097244ec0ab0486084c15f8a9513320b9444e87b70f821f0c55788b5051a1c5c25b8aec913b0b947ae82bf10c63cc44838135026e269c7bc899912622394121827b113a2bb431a83f909ea1d84751871708c622f43c6855b0b56178c3a0856713513d764cc89ad1eba3de64548f6f955e3a8c38b4f5d857e090c57686d31132225c3e28aaf051a12dc38b439d84860afc277839c9c4315c45a14b7b8a6a1a046664a958156084c1728f79152a23844968b7b0f6e1f0455788b51ff61c5a5bdca95125a23847bc8243057e09ec7ae871711762b7c3e2889d15da0a341fc8fd8952b13a42948aed0ed72e0438b46098cf6263a1cecaed115e1eec51240ab9fa21dac4cb846912c2252447e89b10966090c10982bf0c123de405587b70f821f0c45a828d05162bb480186f28157265c54a89cd1ef2252447e8243057e097448389bb073a22bc45488b31ae21f0c684828d01563f621cec2bf0486097404c8f79129223f457684e309fa126c24f84a9066e261c01a8fdf08ca0dbc1ce82431ff12a5653d8d53057e090c7bc894911fa13f458887c71ff118267e8876b132e11a44b089b10966090c10982bf152a273430488af115222cc3dd8d710f86342412e8907137602ac7108b7a815713f40554b7b84861eec4b08863026e3cc44a488fd1fb21d947ef828f0f6208240d7856b1fdd02ae04c899716f612a44c38449015615625bdc49d066e0d7c7b789868c13265c4b08469152a273425982bf15da389437984fd0c121ef43df8a3515d61fdc58b8651132e252447e875f16f612a44c380351f6a) (ReplayFast.packedGroup 6 0x240039163001600240038079110600ac01386cb093e138c15982e50daa226444b8adf155e1bd438b917911154606379888aa2f7002c004800722f60acc8b1517f828631628bec10101fe0aaa8bdc009000e002c03c8883048243ea7c8c2e500160024003807911060904466801b0daa226444b88a3157a2c743e28aaf0ea6096c7af828b051a1c5438b8a8d060a045c0ec820b1f2212dc7e051798d9600ac013800b0012001c24f850d105614a4473517795161f6a8bac5610ac628427d0c1431f42097a8b9c053004a00a40cf81a3042a08ea868c34714ea097c35f90d095832b042415171846e060a8b7d133106545b633d8dda9227244c12e516b915e1bca8a5c50114112f160a18237224e1f5c18249d3856644f203cc8e7000e0024005914b11162f1403c88df13a63c362718c9a8eab11743aa4079800e002c0048bc52296222c286807911fe239c1248f0d11ad36be13385da96eb00ac0128055076e40f41dd48cf88f62af44208cbe8efb0d1c0a1885680f309245e280070012002c8a5888b119e1cc4365805100aa2dd4394843d0efa1a7c03c853d0a3636a425483891b5e1b9c8b4c5cf04e536be36482670dc617723bec0070012002c8a5888b0e622dd43948671178a233c47389d30d96014402a884922d214f4415851b08c636a425488db1796208c52083771b5e1df41394daf91b60ddc36486e31b5e23ac2ae8d12a2d3002c003800910922f148a5888b119e3a0c3988b750e5210f447389d3048200ac012805500f2150434d82230a1a08fc47988df0aca11746048377109a0ed41d986e304e52dd65e280070012002c8a5888b119e239c4e98725020245a44248b7505ee01e25bac72505c2235c27182410d961b2446680510016002400d8055000e14ec746882b0a3623cc2318da90952236c1598bcb16e62dd28b4c1010d9245a421c826b0bc145a6364800b00f208848b3c5db0bc217a41c448cf8e6230743958225119e1a748b348cf8492239c4e984e30d960144005800900aa001c42488cf1056146c2318da909521d5446d516785f201e24e9c6cb0016002400385230a5a149447f882b0e6230743958225119e0bd4150916700f1233e60e87310e56089436588cf00a6014402a82f900f2274c8b3c43709c1452e5e284e311ce1b2c02880550dda14846d484a911b6452c4758649089e459608682c90ab2337437d5163849220ba8b0d09b197d457e77685c0a2bb0bdc394514b8d9200ac0058009000e00a42d685af0bc617c436e8635109220cc1bb8035089e0e843fb8d71108a21fc65f86b30a4614b4338872711fd2f1647386cb001600240038c0711be11748a58bc51115456e291872a978b092446b88df09f22f1457651598bea1baa8abc145027a02848aac3491f95454e31a86490b5e23aa8a8c78b1151452e473914b11fe1b2c60388df0492235c8a7c2e51c29453621a84dea297014c02887310e12092416b4c63828a318a8a4c65d0cb601728a3c7a307414516196842d071d450e1bd837d13c52e4638387050b5603e45c8514185a60b546de805d081a1c1289fcd790a1a1c2438282d305aa103402e513983ea44e289ec45d013e2b0423f513b86460e3a89cc0ed05bd44de15481eb055d44d6103811b035944ce1648143224d44062ad86c722021632898c6cd011e093c018512f8abe19d42c6912d990a44ae58c887ca18f157c8638d20a2530b34083830ca24f36043dd91258b1e448e360825aa24333a4642511f87d20d2a88ed0c70b19446e499800f001a222288cc563048a1e3232ac2cf0caa1bca88bc563222309144034d758c92157433d91170e2a444488c85bb195e35d442f886100460fd458c8adf10fe29cc37990c30d66039c0ef8be115ca1cea88cc67b222e1c4c2ae8649223221fc43e8d8115be29cc37984a304a61e3288cc67b222e1c4c21183770e2a44442ae864921861acc39d880b2232163451a88b10de20fc42a38450a233108c1f7852d08a1445e32491159176444e56f89e8a2131d7c88451118cf619241068203166e443e42e86b4a21b0974561847ca21715ec2be884ea213108c4f0510782e209dc0cf510585921eec6c0826304b6026c36082450b1e1644329865506762822509c56514253a2e3648e8aa207009c01584a0a2030cdc24b50f38f1643ca7f3c08300fa3f9a29ac5350e2543fe29b8b56a1fb117c25e50fb813e401287cca4304b9074e08b81d3035d347634083731a3943de08c814699ef04d467b50f58c921af2879c7b7144943c632486b29e0b13cc27a8f04a1df22a43ef84ba970f11745c350ed95da43ae3e488b4a1d31b4c54f8188a1cf0b845dc50e595961eca871c22f0609438622e8950a1bf07e416b50dd874e0c8c1b250db8c56436619584330711435e43090d596e6429a869c45d100d34860a18d20a1a32b0c23f50cf8e2631dc33d89bc9f2f3e5c36950cd90161142865cc1b21932d4c63b50c7946a1e22862cd430d65430e04180810d75430617490bf8d061c52573c66315cd42f61a38c1aa1773e940a18934a1730d0c1cd50b78ae61964014802b0b5d42d62b28806a1671144024880ea1633d7c50450af8692192c69250ad87ea28222b7c0050add42ae471899aa153027c23f4f3385663cca853c377214b16ec35f84a6a1472a5484f8be1214313f432786f0a13f))))) (q (q (q (ReplayFast.packedGroup 6 0x45ce26c90b7887a18aa7a6c6990a761cba47bc217047523ce27c8bd68f3b0dc41ba8eec82ff088c13a40558016001c004817f11ee3d344248055216e23cc01580290ce648342d88635241e45cc3ce520f805200ac90685b10c6a015485b88f30016001c004817f11ee3d34424867304ee1e7641982370f3a1ad2906c17f11ee3d3402a90b711e6002c0038009109219cc2f885ef1066236c11b879d0d76113c47352018ea6206a8f7c07904e11e760048007001605fc47b8f4d0f3a0b8402a90b711e62124339887b110e2abc3a98ff9105e0bc48f751fb844205ea7a6c02b00523d323cec055216e23cc0bf88f7005600a43ce85b10c6a48048fd827722e547ee0ac800b000e00244248673106605ec11b82230d6a21fc4308c37140223fa3cec055216e23cc0058007001221240bf88f700f217c42f7883323f6236c03c8275046e0564111920d006a06243ce8a77186e1ca447f520d8ce61cc447388ff089e30dc42e86ba80ab0024003800b02fe23dc445805511fe483c8f485f10bc620cc424920b8cf6480a02ac05505c2483202ac00b000e00240bf88f7241e178c424920b1066222c8f4802b005201542d7857311e6484e3399202a423088c0bd5203846e0b246ed4055a41e178c905807900a601542cb866d0d9a09d4005800900aa05ec03b822304361cbc9018632a41f014c0158055005216c42d685730cd9483600380090016222c8f4817f11ee0bc446b89e9116a1d4c7fc88d3241709dc2f89172a41308dc18292078de6481656f87d49f8f1b6c7e388a2a40713441ef520180f209d28c0c17904e9386631a8e3482ff05fc477802900562e7c2f288db0016002400385710b5e386441986350db6227c6a19180a3df1c5447f5181846e30ec473417f801600240038e19106601e401580290da6227c52091810c6a16bc2ad857311e619cc2de815902fe09d28c0c00b0012001c70c88330da6227c6a1889915be08dc8f786b50ce6213c85b9180a3df002c00480071c3220cc11b82c90da6222c44f90b71a8647ba8fec46513c547ee0bd827482ff228c3a98897155e226458e82e10e2a23fc17888d7056605fc5f751ef91e619cc35a4e198016001c0048e1910921b5444c889f112e21a452091ef05620b2416282c70566222c85b88f30aca19cc2de800b000e002442488f30aca20bc55788cd003616ec8fe91fb02363dd430a8be1083a1cea8fdc17d23f647fe3ca8162a3fb01e4029800903fa08340e3871513e623fa8fdc8cd00361eac3af91351ee947be36a88a30ea6227c5208899163a002c00380091c3221240be802b003600a48f786350b5e16c42ad85730be623cc46d86730b7616f41b891f9a3ea2fe48f9c20d23e547de466801b141147d608e811504b547ce1008304a3e3081c5fc51ef8daa227c5208d43113221a458e800b000e002470c884902fa233400d8e35111642dc47986730aca34fc35a860b0c1a16f411782350236058c3cb83e70f5a1d8460191349c3300ac0148e189ebb15cc7ae51e98016002400391e8a2a7002c00480070df646c46829152a3db15648f5c6b1061947a631c864922a7454c427857311d5479e27786f4a3cb117c277847ca3c708dc8f0c44f0d753ba61628ee8a3bf0b1412d91dd83b20c128edc2c704ba03948c951d9858e042c8e151d789f22bb28eac4f91781474e0e082aea3a31e440a351cf884616ea8e6ccb50fa9472e10d862ca393070417982aea38f0b2418251c5838e0ab27eec13f1fb93d6e1638f5aa3871b5c5868306a38314dc1b984a6992b32545e551bf8aba21228dec5eb0dd546ee1a08740a3730b2404f84f9236f09743dd8d8c980f239c0058009000e301c48d4ff18a563fc28dac21f055d46ce04f8faaa363192437d4fa1813e3e82028c0510056009c02a849d220611a428f50d1828643428d7c67514c546b65728450a3571f8c04f834aa35345d42c851a78ca634948d2c3f50de12276167889ca3370d141f8839aa30b112c50a517b8056009c8bcc50d211f11a424f4f918a521c5c25e82e101660aa270cc5e7173d301e0058009000e13e48c684690031084e18983c680f31b24015802911ce461444f8d4300f23864469821311d616b42d785f30c6a30f446d421391ce461444c8b1d0492235c5f78079113e350c00d81451f2208bc10986b31806414a109c8e7230a226458e824911ae2fbc0a28f91027a01e444f8d431ed2301c27188a11a122af4466801b0b161ac48cd855911be042c1094f918492235c159807911ce46144518753113e350c466801b061a1aec182810b211d386603c9185113e350c44c8b1d0492235c364802b005208dc47186b51c3223aa03cc24911ae01e447f91791f22237a03cc00b0012001c03c888311ce461412488d7056619c460384e311461d4c5d98ca505c2148c3974c078d96301c8bd88de96971a045a551a38616037c18251a187de0fc463f519fa33a0c1c07080dd18b9467607380e318b9466e365802b004e127c2718c88a3332284684889f1a861aec1808558a32f0a640e24d1d8a6e34728cac2bf1c69464e2278558a2a700ac01491529f230acc7c85191828a0b1412d516385ca458a8c7c1c10c5946360058009000e138c27c8c070031462e849815f2285462623c825ea30f04242ac518580160024003807923071b5444151798016) (ReplayFast.packedGroup 6 0x968f48025020f22bc4f44025804e23bc8f4800b0012001c587918300aa23ac0058009000e45ba00dc09f00aa23ac0058009000e006c1628de1163a1f5444c88df106608c439f88e68037027c02a88eb119a006c4698143004a205c40d8a350f82097c13186c1058e236c02a859111d5009604f845d004a11fa015c34715924342012c09f00aa23ac4698143005205f413c88cd0016002400d800706920d045a5825f0f7a28d45ec84e3020e2f8401286e1180e222c50887050ac63bf2012c09f00aa23ac4698143004e23bc014817d04f20d241a0800b000e00241a3884d0bd22d2c12f87bd146a2bbc43e879f005600941dd844100aa23ac0a1802711de002c0048007046e348435d8183109e19c40ac8fe2820f027c02a88eb11a6050c57787d5058e041c61a4b4b919a006c3618b4b08fa2f8427d88e695df015447588cd00362af458e825f04c61b0c163847f11b70d2491448d391a6237c44c88a1162e236a46fc00b0012001c01482772305236e04f805511d62af458e88db04be3d6c09e88df06920d048fb48df957a2bba46dc09f00aa23ac466801b0d8611fc1a4834706822d2c3ab8be1006e041c058402780aa23ac0048007001600a4013827711061b4444c8b1d11b6237c04f8de111461d4c44b8b6f113e290455e8b190aba233400d845d150a11fc1a4834122b604f48fb82c7233e041c1868bf72447080c4f0515b80aa23ac6f08a7304c648ac12f4de1858a051413148db801600240038029004e09dc44186d1112e2dbc4738de11056456c46d918d86ee457e2318525094d456e003800b001237844158029004e239c086827711061b4445187531142342444b8b6f00f200ac01284630a4a3294253855709d60db422083b503262fa49114de191ce002c00480070052009c13b88830da2226456f846922f6222c8c68bc0804f009c4734da9915e19248994027800e002c00480271b520064234882b00aa23ac41992370286116c466801b021a14946f08a7f094e2f2c1bd884d1dda457c42187a122e13786003800b0012009c6d4801908d220ac2928029246e0434419805511d6207c5b98b191086333c2a9863509c613a4881888b0dc21c126d4c00b000e002491b802708b6015447588330aba027c91887f3103e210442f88e724660434426915f094a148c29685bb11fe19c4913872e804f002c004800710660154475802b004a239c013847508ba36a444186d1113e225c45087f716de3424257810d246621348ad84a71bc2155a8adc00b000e002402a88eb1066009c6d488830da2227c3fb9233109a11d425788e70b6600ac0128525246a0db49174da9804e1174473800b0012001c419809f021a48c43bb881f10822e744268da922be13e4296888b11fe489c398915aa2bf00a40158025094e155c1b6844107661b8c1da4da98016001c0048027013e239c419923108ba0154475855d10be207c5428143119a006c64d8857094a0d048af402791ce0154475800b0012001c419802b004e006491b849f1b52050c08684e30952236c1bb9239111645ec41584630a4a33e4253523980aa23ac466801b220a363291bc27900511f2e3e582eaa46b117402a88eb0016002400388330aba1b4444f8a41112e2dbc542889916322284466801b155616ec0af8eed13c20d0419087ff0b1a0fb430283caa4670ddc1a39012a4630154475814316322c746678aa104c6097c0f1922b858e48aa917c5f9076d48b615982431aed48ae02a88eb119a006c1fb922986822d2c5f05215a286129a907c2d10136098a8e5c17b0446472a868c14321a21b0453a51ef8d0a1c525a5c01b048a284246bc4410769014e178826e80a30b845d94029801600240038b4b11061b6c44f8aeb00aa23ac0148833028608dc0c1815923dd00a60058009000e2d2c44186db00a2237c90a800b000e00249078849113e290402a88eb00a6009401488f70336056459b88ff05e2420446b520f80f2014c0128029241d2d2e5a588e6a2df485c8b74b4b969623fc02888df00f2489c137515389f2454a913c2e105e2385446b4b4b8a5a014446f845d021a326c27d8b4b0aae002c0038009089e2134220852d00aa23ac03c802b004a09bc13882e102b2488c3eb8b7310c2129c59b836d11de48962f483b4a447043400d8bb306160b14910c22f20a52d2e02888df0a5a01544758c9b09f6043404f8079119a006c421883f10963624557875304de0b845d9830b16960b141178f9ca43713e44645153a3721b0c5eb405191ce002c00480072436014447f9153021a14b4399917b105648842a9855709c6113c88184a91099488603c883f155e4874170826ea2a7002c003800900aa23ac37484a911ce236c086852d089e155c421884122a62b7c23189eb105645ec44540518016001c004921b11ce0434028888b0e6245ec374882b0952118c29288db22a6210c5b0515380aa23ac0058009000e1e845b98bcb11de485c650883280a3239c37682c9180e014425488db22a6464e08688b31a12464a90fc2e7142948762998716a437002c0038009110601e4473810d0dae228c3a9921b111645ec4158525194a138c13782e123863c24158882f0e120bc439a521b8dae226456f8c071781486627c8c7ea42f009401491078bd6441a90ac07904dd483e0b88dcb11ee066a906c5690e81)) (q (ReplayFast.packedGroup 6 0x1d2e36584df0e96138238cc0f901de0aaa249d15718b900260038493107600c45c991630e3212a444180090c6a00b43688899163232841da840921a11c66003802f00621b245c985dd1092124c41d8719109a39ac3848f6111061cc44448877162b0ddc227810d0a5a2cfc58a85569ec3001c0048493005e00c43648b930bba212441d863500de00b43688899163229cc09a8f6100ae333c419823b03393d86003802f00621b245c985dd10921b4444f8d43109a002431a882913e2213c339916f0d6539ae36587190012124c7b04b93a2c6124c38c80090d962e4c25486dd1d123aec3844b93800e458c249871900121b2c4148e6b0e12460c1d6849f01ea27c45c951838e3239ac384849300121b2c7b0ce891d77381424f4e89881a0d92735c00722c6220c249883b00123aec44485230da2228c3a9889916321c6431a86ed08ea1b2c36488250fa23a2473584b30e3e243442485f70aba29cc1d6858d093e04346528c1307ea3d8406a80a4a2c71c64365849b22c602928bdcaa91835458e00380090d961c6424b840d09260d9419b849b107618d4018802d01ea1c2486883b922f6216c51a8753113e1b4444187310bea21dc4448833046e458c6ae517b8b1a34942ae88330bda2122868c00700e208fa249c0070e32002436586c9005e00c403886590cc6213c1f090d1110640dc4268493092e460c2d084d90bba20ac444884908c614948adc6731e51124e00387190d9643444419037109a002432c884f10522b9c33286c9005e00c4037802d1112113c249849f066e16842ee88491ad315941bb8c0b1ad1124e364849301ea1c2437086dd0476068479b50d1800e01c400486590cc60f844148ae70e321b2c868918322b60d7c8bd849ea307001c03880090cb2198c1f0882915ce1c64365849b22f703ac26f8e88a2df113c44450d1800e1c64004866300e219641f0884f0d961b24017803109b220ac23190d1109a1b4444f8a411b7e21242ee85a122dd43460038241006200b4038835f047e0ed436885e5113242d44244ebb800e1b2c38c80090c6a01c441485851d76118c41584db09b2100c1f089f101d6127c24d83651552328275dc5850d961c6400490d10da2226475d865f06ca45be24b915b8d9e12c2890c5330e253aee1208ebb109d434612090d1109e440e2af89d8a1a3001c36580310e32002431a86c9005e434424b83370dae226458c858d1a4a157441988490bda1772868c007105200244f880d50cbe1b2c01887190c6a09040168071104a1f443688889047e226444f889716322c746a18b6f1942127c1da809901d6015412f84db0286051441588330a4a17b4253884906f6450c508867f1ed22f82650c0070d9200bc0188337075a16342ee91be972707e4365866b1b920d6c53dc0a5093d1c660038009048220a437e87031b7a143428b8dc70cca20ac427883b0abe118c38c89d911051c66003888900121bf441487030a1a1c644268e891056149428b8dc7109e18d4037807109521b9477985f510921a944198673183a21dc89090ce8e330024444850d1056138c31a84630a4a001c22786c9005e00c42a78843108a2dcc6a18bcb17261aca004c00911061c6444486d111423424286882b09c6342a004c0070e3214544448071047e143441584e3006200b42928009109a12a41dc85f5106608dc086855310961d4c1868d5d0562458c383873110ed002600387190a1a20ac444852508c6138c364802f0062113c65f8843108a2dcc6a18bcb109217742f085eb0ce2002435d47198d921c143868ca1105629ec3988877111223fc8b185290e32230468490d118ce2132868c6cb09524186702849a94f7001c365870d1106381424f86d111322c6419b806f1fc61b240388ca1203618c44278c1b14f620ea80dc3ff07bd29ee441870d14f63814365901a9fc707ac8cb4efd83e208ea702c0f5014929ee365849b14f63812650c00700da1c3465087050d96381c398872311061b4444c8b1d1c0a127c24d80070482220c3688899163a0ac412d813511461d4c444802f005a24442588279021a0eb418682290339381615882411c09381e0038e6a99431b2c26d8a4d180f03b40664b93909219c42f04b75839a07ea5a5c1e9038923fe00388fe95df03bc0674ac988322782503c2e11abd23fe338867b121a2122477c52d0a9d23ae16486fa91cf0d241a08a0687971434234870d1c0e127a190ca8506f60f2c19048d38aba236c44a88df11cd2256539889511a5239e77689e1030607743af48df82be3e7c2de48db8282234e09c8a088463117423f814300aa0d0412f82630d8246742c7874103c61d8203cc007005e09041218bf1105d015609e824504bd00ae5c9847e8053027c0154027a0c229e2012c5790d2e463a00dc6930e51002e11b8c8510a61cfc20d8450801308dc4194007800e002c004801b004e23bc01287a1161e460c003800b0012006402a88eb242e20cc650884d095217a45ba40258fae01e4012802904ea0b845d988e68053009c477802902e208c413c4025800e002c004801b003201e401388ef004a222c45e884322f620ac01482b1056620bc469827902e209d417082f1243a23fa469c0070016002400c917b105600a44738525021a154c27191030dc21c22466c53318ed08c60058009000e485c4198c4711cd) (ReplayFast.packedGroup 6 0x248c81fc0cb09bd1e762b9893f0f3a251c92f8571127619cc045808509f2328c6828927115e0ee4430903e8f3b311492f86eb0ae215d4045808500d61cc4499894b04ee247c3ce892724c30e3c1dc479d889e15c449d8573127e19cc2ad807b119608dc35d887f10c231443ce85bca4bf15c449d8573127e19cc2f785f1124e247c4998237089e1aec92ec87f24b721846df52598ce648d631c9202988b02bc36386e5126631142b885730b2e17bc2cc893b127e1c144938497128e24ac651cdb309f221f456f8d04988b1b9405786c7009a013c49b9235128e1c2438282b10c6a19ac2bf8c451256125c24d910106ca026442d85f50f82328c48f4c45926e1b940579235128e1c1431a8c45129635b4026804f0cd615e449d857f1266156c045808508ea0da492b89270bea0ecc48f836d199e2db459f5257889e0d1c359912b0b1948d6622894b1ada24dc49980af0d8e156c02786491aea24ec2bc857b1de624fc1b28927092e113c49586b3225648d292acaaf17d9494e1bb8cae991713e41a389dc988b24cc37280af0d8e322c4a38c450ae234ec2b985ef0b3224ec393893f124e125c2918db31256221427c924b9a1232fa622c9371916251c374924b1889493e1948364a49719242ad81430b1e3d9e51a88b113d1322e05787090e0a013402786e50b2e19ac30b8c8a985f0ca47444a93809a15c42bc889b0562013c1648c2f128d0dbe2318ec72439056e54989270db622843da815b248e410a0adccc9249624ec1b785e7123e1b6c44f8aeb1526249c0ad86db112e491c7b3415b8f2e232c01a874102b608dc773415b845a056c0c44f679526249c925893b19920dbc24c8aaf0bce247c03d86db113e2bac01a876d0d0608b438d820d031112665578b0286df0dbc23286bf08b624dc3688897155e226c9238a9311322c644938abd1ece24ac38b871304222c74340807b119627845fb813d0b220cdc02a809909310dbe49b86d1112e2abc9238a931132249c5b787170e26084403d88cb2382129c3b6836f222e1d027b3c34718013326925893b0daa225c5578cc90af23d9a664ca93124e492c49d86d5112e2abc5b7889f0fee2bac44c8abd00d6332449b889b248e493c49587130ce217641c4846b0646125a928c29d0e19493e03d88cb08ba0d1c253847b08fe0db41b780e5015a0e8c1f885dd02b205c448f88db030d3326549924b12761b5444b8aaf16de332492387130ce2493c495845d1beb37d4253524fa49e3f6e2358fdaa49f01ac926c3890bb133265498cc9124d3d9e49f924718ed332627189330a5a2c92549d24b152633243688897155e226458c893b248e24dc0458085249a3d9c1d9524d8ba20e0c54d8c7504e93d9e2f6891f066e1c4c03d88cb0d061a044f08ea702861642664d24b1526491c49b893b0116021403d88cb07720eec1b68323066e1b5444c889716322abc5b784a70d7e1194389871705c2084454d827502e2247c2c881391ecd2a4e925893b011602142f28a93077224ac1b68cc908ba491c253524ba48e286a924c3770cf64292923c52d126549162c886c104bd490e03292418f32058a5d7c143175e238a91fc2770dcd48f631b860aa0e7275c83951fb84e247ec1374fed9fda0a2a91dc1c30c6121e63a48878a47314b438984a7084a0dfa85fc203217d0b0e37886f50c9e0b0c5f050a594ee2dbc852523780720ed2553c2370db22a9c35a52358c6e2f52919c40f01f20172918c4670e8148be16987069d53130c25d80db1d5148ae0b785daa453194c61952278706177290bcbbb0dea15248e14b0d961a1b528fbc715151a08144f051e9804600842ca51bf8bb617641c1817700614536234914d17594676050918f16b631728cbc44d09ee23ba8c7c10b09f6154a8a2c6cb04e1029e1dd9145076d024604880a6987f05642f889370bd624ec2fa8927187e02bc36e804d009e17c433791838e12322e6458728987f18d42ae86710b7a218443f8c3ea2df0224042819d0dc6066a8b1c5850b9a043436d88a30ea6455e62d8306a29308d450a5141866e1b5c4508d09162e225c5b7889f14822bac44c8b19021a11d4367807b00d2019c465806b093e125c04c84b101620e448a0892f08c614942538dbb194a41741fa84eb06961f8c3f487eb0eb60dfc4698036a2830cdc24b849f0dae026436784b10722225c5b78899163a11d446591410a4632941fa905d06961f8c02a8a10a0bb0c4482e51419c422eb2856c06900ce01ac22d8469094e1296292892e872b0cdc36d88a30ea6043460988a11a1211d403d806900ce232c0358311072a026424f846d08d611a4414892f022614946528fd521590e5618886db11422c5c08688cb016212941ca8ca507ea0d2c3f187e914221d6c09c8036a27f18d4356870d05620c32003c007227d44c6003914095cf001c57350d1800e45226e3c0071b8d2e460038b909f8b001c8984dc5800e37127dcc0071f893dee0038f7a8ee3001c3b84e99800e3a62037c00700dd2416003890480db001c0364911800e2442038c00700e100be003802e8063001c018490d800e24326dec0071b7937460038dd0943f001c50f4a57800e295a513c007144d0176003805c9433001c50c49f1800e27c250ec00714393d8603d88cb1cd7027c08680551bc202c47dc8ca18eb200da5c9c7e30699))) (q (q (ReplayFast.packedGroup 6 0x28443ab918b0016250c36888a1162e17e40be803718dd0f2e09c894723161734363849f126e125c62585810afe20a400589430da2228c3a98899163a023436484df0c3a18a41e5870d04860ac4491893324db014415752698a1a1212933c08b010a0d7c1da518b8ae624fc2b8893b0016250c933918b24ca247c2f98926a4cf15c42ba806b071e002c4a1893b0ae624fc045808524ca249c1da83b906be12ba932c9ff1b7d497e2a6830ca317156c2b8893b0016250c368889f148215cc49f86730b7a16ec03d88cb23153556258849c827304e46aa89370ae624fc005894309c62efa6aac00b1286355409c525d8c921bc2739c0cb055938b631f858e8273019c034806b0d8e04e40278e2d0ae615d41f084d9125e118c00589430ae224ec2bb8829009a071c49f86ed0d92012c36a8e731132227c49590b51482497424f808d0486248c16f82aca4bb15c449d8573127e0d7c6df89269ce713bc2b9893f00162efc4a14e2d926e38b4495800b12861b4444c8adf0caa2c7455e809f08ba01ec465805518ba11fc28185011f9538b6035806900ce49742c08e730016250c49b857912761b4444c8adf0caa225c5b7889f14822c742bf882902721b1c2ad849f0132023402a8bad125e118c4038243124638b432984f30de138b656f86c90ab6118c71685c1094e0564299827505e2252a716c07b11960dec5088be11c4a24ca3b3cb1d15be0b447168262836301ec465876117c21d043d4824503621d9a92ec9370016250c2ad893f0f7218fc62c525b88c6325664a86d099f71b4444f889714822dbc8534bd38962125a09ccbd30271307e1c884b082731b1c09c84971256307c67d4139827248a600584b099f7002c4a18bbb1a0a24fc2b98cfb0de104e6035804f245224dc2b985750aee0f8409c52298016250c291855b0c921b4444c889716322b7c5b7858d20ba1bc449983f5072201ec46584f909fe0d2c3f486550091277632489dc97a72f4c739c9370016250c19b855b1acb192469dcaa90b192f4e194806b0ae615dc6b98139905215cc49f85711276148c363806700d624cc2a0925f0016250c2ad807b119619cc31c86d11132225c56f8869214a428c306837b03562842005c6c70116021403580af027224dc2b885730aea24fc5e98927206e17bc495838f126611741da83370b3a002c6788c11128e167e27c8d6c8017359409c89370ae224ec2b9893f17a6249c2f7808b010a15d4035800b071e0ed42ce86731a76167c19b80af0d8e40dc495845d1266013c1f0808900d2019c26c892f09ca35b44a38c1d0e0a1c344a586e105621c4c0d188c3123e360e3a98c469adb18e46c14d659266013c0358139126e15cc2ba83e1015e1b1c0348067094b148c26c84a497a72f4c4a58933089e04e449b8571127615cc49f8673015e31b44a387310e0a18d4655d25d0d6531b692e8db297a724cc09c89370ae224ec2b9893f0ce6013c035857507c202bc5e9871324b622f2549c4ef0de11e7645788610b7504e62ad8139152615e43ce4c458dc21b740d14a93927e1ee4640479d927604e42c2800b0ab601ec02688cb009e16042bf81550f3a249c9278377152631144a3864924522c2c2c68ccf028a04f419d891f0e8245bc499876102b213fc16885c119da1bea622c0af0e0a1cc4499894b1ada2cfc2968d58952724ec1bb8581009a16140aa800b015e1b24363855b00d2019c03586350c3a16346678347123e24ac8b7849f02b23fec2e08c3904ee09bc26f8a41187e0b8449788bf243a252a3cec93b0b0a002c05784a9195617d436e891f199e18d43248c6c8273161400580af00f6232c027885910b62b2c3e081390f3a24ac5498927126611745ec809f09f613e423f8b4d128e15e42bf8cab0dba239c57487089527013c057800b0b0a04e43ce892b068e21645658c008f3b1b1c254924f093d04e642c8a8b10a229dc2c2800b0ab601340258e730af2160449d81550272249c4998377089e17041d08159006a45bc48f4139895202a2005c0af0d8e022c0448085009a013c005892b092e126c1948099027224dc1b2879d0af215f42f4893f077205542ea8a93033a247c690814316f11e7602786c7015e002c4958497065204e41b289370936026419b8c450ab6022c042893b1aca252c9239267117a36043dd8861248a2cfc0a1879c9acb1cc44a386490b1a225651a88b113d51e761b68d6482731b1c057800b1256125c194849b0ab601a4033806b009e15c42b98577206e24ec49f83e11052249c339808d09be24bc2318d150a4a24ca005c79d126e31142ad92650016249c1a3858d146a22c409c893b0af224fc49992571ada252c39889470b9313e468241399266156c6459257128e19ec398894a8017499402784750f3a49ac49b8c45011602141c883bb076617d42e4891f127649a44a58731128e24cc27c926d0faa21f4429844d10aa247c49b855b00f6232c2c7858d02720d043a08895101a0b34005526d9632333a934d24724d2290445f9266a4d70ca41b45269811602141dd83b30b920db459f893aa4cf35b438952658f3a24dc23a8c45015e1b1c034806700d6013c3248637128e24fc39885790b0215fc499894b127620a41b48d6d19fa2cfc52088bf1a4e248c38985230a5228e44974bd38d8e2f4a931d25511511e763ce8932a4bf) (ReplayFast.packedGroup 6 0x1ee649992cf124e187c4a58b85128629bc48f803523f219c4349844f046e1aec43f87a10f72062a8fcd2cf124e2e144a18a6f123e00d430f894b1266056400585e106da113c95c83a10a4635c460e887f128e19244294b85a3f224cc0ac810d0db622644518b1d0ea64b4c5c28274a5a709244718922a3f3232c9698a9b04920c3c49182b30daa22644518b1d0ea647e2969c61f1296056436d88a30ea609d4968d2d112654b3e0ac92cd9266187c4a592cd12861b5444c88a316321d4c9678383153609d4968c2e105e23c2449152cf8016187c4a585e10d262b52966c00b0c3e252c4998a6f0bd2247c2ed85dd046e19c43498383127e2a6c31b86b5110e1d4c5f48d5ca597157c31b8c58a59313ec5f052c78d1e1c541068c90a58b111c3408d3ea587128424d846b06c9240600a846d12014af665e871aa51b14b464c4c1f87720c8c1b4461f926614b494689272586307c95e861ea5874ae448f52bf8dc209ba95cc035021a08dc2278557108621143d08d711a86062c7b6858b18754a3660f861f0ce21c3c95c928d14de4afc00585e91be246fa95cc61f183e4ae495eca6f25194ae64958933021a187c60f86710e1e4afc946845d126614b4005806900ce01ac2f485d90bb60db40bb84a716e6210c2a984e5257224ba946c67b127549560ee81e30619462e1fc83f30ab13d86073875e983f24cc4a1861f0da2228c3a988a11a12226458c807b119614b40ad86810d06307c0868ca5095e155c23a844d0d5e1aac186830b01ce4a3474b87e503be373230fc9330c3e250c6c7c6d124aa225a648c55d0b79187e499861f05ca248c12482e100f6232c648892b1b1e22f46c08d890f7614b41378277123e326c04f84f7046135860ab81329923092400586cd169f0924234846d08d6324441482af025209d2469c469125d187e499918b127615745a789430a5a1c6c45e88c1118636046c487790f421eec5b988611a121d4c85385bb06fa0dec493893b1266234c49584a91ac2187a469c9330a5a01ec465918f193613dc4698f60969f2d3c499518b9266462c48f8a6f12862d3e3688897155e2d3a8c5d2bd11762b7c8c592c193d6251a8c5c585257a230c3a988bf1a86226c8c582b11125462e8c5870ca57f09240558922a57b2d3c49952bb8c9a2f8295cd2b70d99393633a8e4d19094ade238846f10514ad60d181a102420552959c6830d754ac641f8556a55b002c95652af8016121c1ac92ad95361b32955c46918194aa610789e0a54f01ac027846908da11ac1ef8a6510514a9627a84f30ebd24661ac8918a5471aa431652a180161b3294fc45d1a6d4a7616685030de90d0e280834308f545261179148a537194411a86b49d9309bc7648272a53316a42d781970bf94a5e2f186e69027204c39552958d061c4a949c129055d4a4623786cca51f0b2c3288e349e2f109c78b4b0596de2abc5824a3988e228e2946c07b05ce278258fc035163d4a2e1a69289816e0c4c26052878d062852942c6f1172f0cdc5cb528389de027c940cbc123cb2d048f24187826a061a6b5c0931ad649fe1278828a4fb106421386b2a4f70f7426c5279838a18ca4eac5e713a9336666c8304a4ef226455e8b58a4e7127c938c0150149462e31a8c84827309e4137400b827224ec2bc918b126e1ee400589430ab6316409c893b0af224fc8c58637126d47ae8f5855696b343ec1e5c09f16b104e68c589370016250c1e5892b0ab601ec465845d0da2226444f889716322af43fb8a4116de2a1409c892714ea2f541a3837703c231fc23f85bb0b82466c072820f142904e603585b32152462c1e5804f24d6022c0428139076942a6197838e827349c49398139128e462c2e686350e1a0ac449b800b12860f2c49586d111461d4c44c8b1d08ba1b242ad807b119642a4625826306920d0488b80a10e8209d43b082e124eb077418250a9a31624dc0058943079624ac3688899157a11742c590a8a4e7462c49b800b12861b44451875311322af458c86c90ab61634539827505c20f2c495918b126e01ec465919f11cd49c62ad918b126e002c4a183cb12561b4444f8a4111461d4c44c8abd163216cc09c89470b9a1b2403d80691196056409685bd02f6064c13782e1233e2f7c53988e70b192f7e31a86ad0e1a2aae15883048797002c4a1918b126e04e44a385cd0d921b1c2ad808b010a013c1e58337249e2f7c24d80990da6226458c8b1d0b1a164431a81430e1a247c158825d0486248c55583b902b6252c937c2f1245309d40c9826e9557462c49b83cb245216042ad800b128615e449d83370da6226458c85910286247c0268155009e493c044808506da0e9c5558159033948a649f918b126e002c4a183cb18df0cdc8bd4bdfa3160f2c19b800b128624dc2ad8bdf0f72312e3688a450b212f7e09c89472316173449b800b128615e449d83cb066e156c36888991632163431a870d0562164409a88a30ea6227c520804f249e24cc1d68089010a043489f830d0b7a08dc0ac8bde879704e44a3918b0b9a24dc363808b010a01ac24f8497189615e42bf83cb18de0e3c1da4c6f8272251c8c585cd0d8e48a424b43cb80ce01a403583cb125e04e44a3918b0b9a1b1c24f8937092e312c0058943013215e449d86d111322c7402a889716de232c49984b108c614941c884a706f6)) (q (ReplayFast.packedGroup 6 0x24ca1a1c34306723f7a44dc2bf122506c60448937170a250c0578c23113624ec6c9892706ee06c424f92af093506c649981b1215a32d440f4c238096029400a8a9b0016012c6f880a4983f138c5de489b9136022449b8c1f191600541ac846b187e308c6aa4c8b983e226c0b88089126e179c005806b07121772622c25124fd30fe044893700d602bc611849f06b220a41c48a609847012c0524c1f811224dc6c98943170b1b5c5a7d11311312d363688897155e3eda44dc89b1286022449b86ed001601340278b4f169a4a8454d824b1ace0d643a5815107ba19b42d74b4f83622ef25a6c93300d2019c035892f15af13a45de4ad588d229be1248b649137247c04489371b26226c493490182b22b5a469c5e30dd5226e499803500f6232c227810d046e214c43f8885110e1e846b88d090ea606240c58f6d074215642ab830d061644a410681df07ea442243ac55d1915204e48f87b59a86214a358c32b1d15187e1208c928b9b070c31644a5859244cc8b5422d957a2c64116439582d209b2044c3950d6224cc0448a35113e1b444a1885b0ea604342c285cd0e0a1c24158830705c21f04026804b05ae187c0a184a5123d187e005825b04c6090404f86cd169e24aa252c6b10c3e12944a546b1811228d444f861f12960e543988d48872b022451a88b1258106c6499806900ce01ac27c84e911a624aa044c1b1127615741ca89470c92163419b8b0b026a24cc045808510261cdc05786b10286247c04484971256322c49385f507750226044808518891ac60d8893b072a251c3248b0b0aba16344098737015e04d4667891f0d62056461c83370aba1b742fa8cfd124e17041a3886512561ed46434813836224ec43a894312660e544a386d111322b7c2ae86490b1a187c4a5889b194a148c409489b926601a4033806b09c613e4274892b125e11a48a04875836224ec2ae8395128e19242c68337161604d4005804b015e333c48f86b102b209dc37386e90bea249c25683770b8221943da8874872b187c4a585850b9a0e544a187310e0a18d40d8893b0c3e252c6678a73123e129609a827709491ac62c28089010a012c027819d22de17d4493834712564b0c48080a4894b022404286e70dd230fc0cd439592661b4445187530b0a17343588395021a44fa1cac6b1094a24cc0d8893b0da2225c5b7889f148216142e6855d14e6163444d83950b81226e19b81b1127616142e6800b009616e443acc87093e029404786cc8d63129423a8933036224ec368889f1482350c2ae88cb192216ec7b486b10b1a1acc43c8311089e1ee6770834a8d6306c449d86d1113e29042ae85bb1922228c3a98899163a16142e6807b119618d438682b123ea47cc8a144a5926606c449d86d1113e350c25286711ed229042ae85bb192224ac4518753114234242c285cd00f6232c3dc86350c9a1c34158810d23d647cc18691090d6213ec2ac47b9836224ec368889f148215742dd836d12561b3c045808517aa16343dc8926894b24ac49981b112761b4444c8b1d157a157403d88cb013e0154252892717aa0d1c7c4864b0c9a308a252c1b112761294367855d0116021443a858d0f730cdc3dc48758d9e1614005808b010a18d431b893f0c560b6c3dc44a5925606c4368889716de16142e6845d06da24cc034806700d60e3c253832d065612923dcc4af076508b670d847a836306c44a18a6f0c3e252c56a8693001621d449381b1128617a42ec836d170a226c49587b9028608b4360858f10b62b163d39170845b117404f893304be2b143db84f916de251c2538523183906c630f894b15aa1a4c300889b1256027c4998875124e1ee42c286cf169a17b448f81430daa226444f88a316322af458e8aeb215e49141318cc103060d040ed86c10d86090c116847d09f606c25a6c00b0116021402785d9070612bc1b483ba95ab226c495809f10ea249c5a689430daa226458c8ad4969b16140458085009e17a45a68c1f0775226e43a89271ad6250c44d893f259a05c448f8aa91a41226e43a89270b0a226c0258f61002a11ac1a88a7a9ec3187c4a5869310ea249c005806b009e2a6c515846908da0f7c414863302524b326b5c875124e161444d861f1296002c045808500d2013402785e909521b941dd83b90e620d443378d6b0d2618b42ed8fad254e3f1424d4d6b8c3e252c43a89270bd212a43728731128e022c04283bb06a20cdc2c2889b1266002c034806700d624fc6b9855f13ba13a4497846909be35ac36648758f7221d44a18f6114df29bc48f5163868e455e27c89dc9ec324cc086844f00f6232c01a8237257206243d28aeb0f422c5c54587d910fe02c47b683a10e7e357435e86bb01c60d140f18211221121d630f894b1ec224cc22785851136043436d88a1114634243a985570a4621d431a8637127e1a4c39782e122ad21d6499844f021a1b6c4508d090aae148c30f894b1ec2227c6a186b30ce21cbc17086bd045e214c48f855911461d4c3fb85850016013402781710bc20db48b1919b10ea19aa7b0c9330d9e113c30f894b128e192439b810d0db6227c4508d431a121acc6398556990f42b449948798ac604542c7469190f21a4243ac6bd129618042d9893300f6232c08682350aae1564291927d0e5e1a4417088751ec20c1a5c2c61f129618d43248c87128d) (q (ReplayFast.packedGroup 6 0x121603482b31246092400581b1128e1b341588089126e013402592b7090a323c7e881c6879701ec54d8cc10da2226455e8089126e002c2d68337079501ee0278927011224dc00581350b5a0cdc1af892b153601ec12b8253119624cc61c891f046e1d2c8434a9b811224dc0278927001616b41af892b06a62a6c19b87bf1596027c770847e80f7022449b804f124e002c09a85ad06be24ac2d58c8b127e0cdc31a807b11972b0c4a1407b9eb624cc09a807b119630e448f809f1dd21d2c43e8f8710a619e474b4ac3811224dc0278927001604d42d6835f12561b5444c8abd066e117423f82590016022449b81350b5a0cdc027892706be24ac93b86d492131dfc40d41b1811224dc00581b10c6a24242d5892b026a0b24499809f04c62b0c8a94909809e249c044893700162d0a0adc6a9011224dc02789271266002c621815b127e0eb46458908981f159c1bd85ba90530d7c24f474b963a2af4499807b119611fc24186c309ee13ec7a7825e895718d46458ce10d690b761bb9012809f022449b8cb3009e0d6416e84ab0722002c026804b0e9649a438687050e6a303c2f185ab19921b3409282d704a220a2607c2dd129624ec33d8cb31266113c19b88cf8a5a0ddc1cd90a50fe1204e12786cc8e97251c0d886510c9e0b7404489371966013c1ac894b07221d2c338867b1276491c40989430da22c3c61f4813811224dc035838916111d2e16e894b1266113c3a589330e2623046848bfe8e97491c4a5404f9966013c1c88363064a0c9c00a893312560b744a584ab089e0cdc005806900ce01ac409892f119e24fc7da8947182a1b34033804b181e1d2a60ac70d0e0e02bc39a48cf80ce01a4035893319660cdc22782dd129624ac255804f07220d8c1928813125e0c9c00b800b009a18c40e286cd054a1d2a409c52908be139479742dd895624cc65983370722002c0348067009a01ac0278813127e30544a180af119e251c16e892b06c613e400b8327064a1b3431881c5054a137c49782c908be362c8f342dd895630544a188cf011224dc409893f1266113c659800b009a012c035804f06b232ac234846d07be20a491d82dd19d532ae044893719660d649564c15926612ac409893f182a24ec2278cb3066e32aa675c0171266002c034806700d6013c234848b125e0f7c38685252476251c82c892299571b44622c89f0fee41d260accb30722002c034804d00d6013c34989d70c5618b41b183df08d23c9c515481389563ed44a388cf1286204c70d870c902712ac7da8947119e250c409863b0c7a24cc0448937089e32cc19b800b0562311449d8c15123e179c36b889f0fee05c4720839a982b24cc03d88cb046e1b6c44f88a31a861d4c6a6830d0cf219dc60a4c459266113c65983371ad1233e0578c10902724cc2278813195624ea409ccb30722013c4678363064624cc2278089126e311436885e71026227a467c089126e33ac2f38df1123d12ae6598089126e18d464585a1127e233c4a184ab19d7022449b8cb306b20e440358389188b24cc227800b24ca1b4449d889f0bb2350c6ab44ab928624cc645893f011224dc65985a1089e0e4425592651275233e645804d009e19b4467873119d5233e057804d009e322c3368089126e32cc2d0800b009633ac3728709119e0d6424386cd188a0b5a467ccb300d6322c6b98933066e0e44005806900ce0134025804f12560d8c19382d70d9a0a6c14984df0e5624bc29184e508be233a675cc8b127e18d4499844f19d53ed631c81b09e4f04bc41482510389386e934892b08ba138c69c8cb29b2b42fc9594cb399660e4404489371266002c026804f1b2a24ec2d48635191624fc336844f1c3633ac3988f27009a013c0058089126e16a4645866d015e1cc438485ad1992127c366808f1c0933ae67589329c3724cc0058089126e32cc2d4844f1b2a24ec1c88e1b095533ae4a5867519d6310a70dc04d009e002c04489370b52322c33692690b5a2f4c664c00b00d611b42358389105204842ee44ab9266250c026804f191619b431a800b00d2019c035892b095611743688cc9113e225c4a58d4316de1acc33885d906da0e24253832d0656148c2928727208e24ba6caccb3011224dc499800b0b5218d4645893f1a93113c655c673195532ce6a48943011224dc2f8891f0bc624ec70d894b015e002c034804d00d6013c65985af191619b43528731230532ce04489370be2247c2f1893b06ee24cc005807b1196168c65988a51f6a365453b8b6f1b7e129c49f852b0c5a19c42dd85c30ace3bb26cac933011224dc2f1893b06ee17c448f844f1b293ed60058ee188b61b3270dc3771266113c296867b214a36526a4c089126e35242f38ee11c353d86452862c9dc3247c499844f0722002c026806b02a21b4c00b8121113e0e246a185e10ce2353270dcd49011224dc2f3891f001616bc31a8df1926635ae22786d30f6a227a5e3c4f9178d35260448937001624ec6a489fd14ee36fc49f85af1917022449b86350cb2322a6a4c93b0d9e0e442fe86d111322c740cb818f026a35244a58d6717de248a6b3c24905e209b26a4c9330a5a1b6c924889699fb004c0524c938cfe3ed2645c1b1128d30fe49988bd184601ec4658dc3250e1c4a611c52f1605244e457909d116506c60d88d89020d06c60d8892b22a6) (ReplayFast.packedGroup 6 0xbfe29684f917761bd436b889711422abc68482ff1669471e8e384daa3ef11a45d691c789b2030c1ea805c9f5f0b243eb88af117a471c18389e9178207748fb80e11f5d470e08691c2a6071b1c31988a709094c06237847110914bfe1828b2104b54bf613b80389c5f0b4c71752fb8bea12a413b86eaa5f345140b4802ea5ef0ac41598a3712d94a960f581c8a1830bdc88f4f19829616b26acc6851ab230da782c65b0bc62c242ed9141025218ca546c5db1e32177229ac2830c190b0e44c889715be2abc8608a8d05861a0429a42c3952a3c1439d82c2951b225c55790c111322b7c54a8a8d0e76278495282c2a5eb00e41d941bf837e003a979c1ed0e0d4bc62a0872ea5df17b41c452ed8aca2762975c129039201dc74892e98bc2176c2f28388a5cf1a7c39452e58aca4a9a971c17702d217f2970c5e501094b7e36385af06c2122c96ec70d25b70b5496cc2d300b94b5e384870505aa2b9a334c6c70cd14b561e08a14a5a70b4c6de52d18abe309431f8a5ca59f1b1c34e872f0872178293ac1e324e947760ef91dca59b033c02e80fd05a64b0e0db82a6a5832ac469352338e521cac10f843d0019002e0059232800f002c0035131801644c2573c00b15cd434600590d09b8f002c6e34b9180162e426e2c00b1b893ee60058fb89af3002c6bc477180161dc274cc00b1d31003e005800e801b002c0064011801600426dec00b1b7931ee0058c7a9ba3002c6e84a1f8016287a533c00b14cd295e0058a568073002c01c403b801600ea52dc00b14b50176005805c9433002c50c49f1801627c250ec00b14392bbe07e8aeea57b11744ec52b7828a29cc0f1825aa5670e142ef52af8016013c0068011001e00c42ef420b845e082c35c52ad8016143c285805ca54f090c4ec4e2d8abe38b2950c5750aee220a7fec00b00223ff26d2c00b0a7614f46d252878e522d2c13a527f89f22f2291bc00b0bd248da93bc2e10e5d49a600589f10c5940060058011200138c60808e30a4cf19ec924d2bd166d491e28584dea47b18c4315821f038948ee34c82f923f1425611a9094a3f3002c007800d002220ba8cdc62b0c5e16048c1c21d03893f86005835f1fc216a42d68e5d081e07dc02e4fb7948222fc7db516f8a5a347a8a0c43306560f7a89fc01707b2071a897c5eb0bb5447e34f872ea21717942ed50ad820203f426d509d965a2cd2843c1ab1d6141462b2860aa08f112c1a2839aa02744d43d48be09fc712bc1d84fdf816e13027e2c1a503f53ed607b80969f5b189c2704f8788ba36127bdc0c7177201b27a7c1a50c193d1e6938b8197022e8a797c8af1b1231fa793c68517d93c4e21c85449d9b05e42ed4ec399c62f2275fc1f5054d3a5e5d18e8f97023a92746c3dd071139c61a392529cc310041f04e4188ba45443784e1b92d6050c4a64dff89c2136407780cc9be3015c2904dc18c9225aa697c3471a5d364e678898e9aaf15742c64cf1a2a626a2483c907131613bc4cc4ceb837a0a9a215c3fd09c2136407784070a410ff621583fd047d338616d84e109b203bc20585209993149464d4cb39f9e336a656c10d195a2f5a655c16d04d9322e07a82de990f09dc157812902f5318e0d2863298a30bdc34d8728987f11741bb8347089e41445e54c39844a1a92617c00b001e0044006888a982b0edc1dc840506d12e6e31a862b1cc92d2e111804f8016013a594c02f04e92b2648386f087271afc1c94ac388ba3b0a54dc17d1295282e31b912e8d47180473846438c86318a350c00b01d6017228ec6a100ee1a8a28cc51900b214724f9c6491bb5236e01088da91cf0084473494b8e1e370248cc3291231251e3648e60928723b47a3493f8abe48f249dc3191d7d0c7e18f8ecc926f10f474649338aca3142495c0831591249e2be8e8e9247160491d491f8d263f223a5c313223d187e12489f2895715d4789448584363eb21e5c59d185d06c60978fe282b7048c5a540af8af2442a045c3b7085a0eea044c00b001e00340088848810b2e6c035407b85f209d2035c00b001a0044007890c80d325740b889be80cf002c594404f801e3dea025c4f915c5002e025894b1266022449b804f124e002c2f789430bca24ec2f9891f046e1b4c44f8d430956228c3a9873f25a20ac416482b3128e248c505870c809b05442d7404b811224dc0278927001617bc4a185e50be601ac03486d3112e2abc387815a801701344a58089126e013c49383cb1286364c49589330116021422e800b16de14b40258dff094d01361e589430362251c3988a9a8017022449b804f124e0f2c4a18d93125611740358069013e06c44a380af00f6002c045808510221edc23f8cc10c3e098c19b8243056212142d683b512463f44009801702460e3c4f986a7237d012e4998089126e06c44a383cb128601ac0348067009e249c6c9892b015e002c026804b155e2a6c39886e1129633c42968c43193624fc2728c8b1fa224bc2d582d7149a2d943a58270953724cc04489370362251c1e58943009e249c6c9892b013e02bc03d86e70e1209dc158891f04c6232e11b9088879701ec0278927011224dc00583cb1256499c1b686d71132225c58e8b6f17de321c6068922879701ec36a8899163a0f2c5f3474b82424ada1e5c3cb0d9e022449b800b0566248c12486cd090a052c09082792289)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3349e582faa79b1634378939ba73626329e5c53b09b94f2636f8270a78736749e153c7936a26cc4be93c586ee24ca9e1c5910d464f060a1895a96a727144db89bf139647bc5a986a2a77f27344e786d1148a39d25e6cd9d179a4edc6258ff39fe627129dbc9b50d0a26ca770c9cd139e265c9bc89b09db31b444df4bcd8e2a22f46c08b0f0b223b62505c9c1135226fc5e3898e8323093c50584691492093c0c88a0b08d24e7c8a682970e1a030c15182f1066e4edc291843512464efc2fa835b00ba2f3477053bfa77a4eae9d58984a77b367473293b9219e22f46c08861277716344da89b31b7e25f29dcc9b1130e27244e18e75225636ca9dbca0b08d245340618017002613641e68365075a4ed6052849aa767273c9d8c52d135d4eb68808d752731440629689a89dc301dc5e8c23d03f5282e0c882f1049e005c1708a0b0aee17bc2d285e30be20d8c88083ff0a46248c409845b1dc21c3414a813302b24eb45e8867b0e3622f44308c37275f170c1bb8980a75b270c4d48959137a310c1fd8d5e9dc3148c2f785f10bc63b829d5c9cf138e26bc4e0935f9f6e36fa770cee1130a271c8ad89c09dc30b845e88717117a230c6c48b730ea6129c6c9837712f6357c4a74bd1930e27248ad89c294170644178824f002e0b8419b836905b60d9c02d840512460e9c2f485f50a3a4ddc2918bd10d8e367477091130e1a055c1588295026605649af8a0b271726d46ac89b29417499c4ac8a0b13794d7e4b089bb26be2f12889c9cf138e26e44d786370b1a2d4c6214ee18a463b826cecd9d136a15944d94bd19246137c14b85231026156c3868ee1138e26e44ca863708ba2f42770c2e1222622ec9c590cf26f9064612781910aee1694770914d06be0a8c9c1d2e302653b860c8857705e2093c1708337270610e421a843d12464e349d58ee1274d4eae2bb8c6aa70706442bb82f105c20cdc9c19101074e0eac2f2937707b6204c22d93a7a74e273c4e589c7135e4ea63688ab118854e9e9bd86d11132225c55e8aaf26fa4e2638a8b3514a54df64d89219132d4dee4e289930b3e26b29bcc4f91a6d4dde491851d087d44062d2857705e2093c00b836326fa0ffc49184dd0a3a0a8c2e7813283230bc49bd8469229a0a8c14b9389002e0f341b280c300ba0eb41ed870d049e0cdc9cf85f9029207ec114819126ee04cc9bc86d11cca22649d28b191cea44049cc53978a5a26b29c4d37b229a0a5c38680c3054611a4178824f05c20cdc49184d90a464e5c1ad805d27124e3a9d2c899112e2c649d1caaf219e39d29c4ce650a460b849d18135271239d42ca8b07136d4e8e0fd8229271239d438b88bd117e2c3c6a186d11f4e1ad29cfc57d0d994e5e2fb85ff0afa05ac0998135273e4e247328e750b2a26d44be89a7272b19d4709538990a228d4557889f0da2271462089cca6f70bc400b833705b60d9c49183a7272a1b1c9bd8523087a4e249c6c7350e094e269c7938d1cca31ac9cb86c123724e229d0c16902654dee19b82f105b6005c1b3836900b64e543638923049e13749bd82a30a3a17b42e78d60a73f272c9cec9c7259626e29ccc52d134d4e5649184d909be0a8c14b93910e1a148c9c785f90a464e34170939d026a4e2c67893991b3a312c9ca539d8a464e340b48e65049e04cc2ad9396a73713e44d35397a72e4e664db89bb05fe269a9cbc58d10b228d4565889f19e21b6c9cacd7513994e4e2af8c4aa72315f4409538f939e271c86589b8a71b26344cb90cb13214e2e4088817155e28d438b8e74a713269c4d5917b13594e1e69b8d6d13894e162c68d5f0ea6216a9c1d381079a4b729c0c4dd052e1c329bfc4f9177d4df62d28577049e005c1b183ff080a137421f82a30716174409951139cca444a9bdc4d908d20da41b38405074e10fa9bcc9c722f626e29bbc9bf138a26dc4e582c90ce627ca9bac2d500b923fe47f867b0cea02bc42453738d6a1acc37986f10896039c0ed8504a6e343ec00c536f985e4db66ba883aa6d718dc2af911ca6d32704277899ca6cf0ddc22e839b15161eca9b2c9ff19214d8e12882aea4f711bc93d468982be1a242de531b801e4c6a659c56519654d863248c58a6bf18d44dd82db0c5618dc4e4535d88d245346b984dea6b7127c9acc09920094d5e28684691f721c1432c8ae701da03d48a684df1ae6127a9aacbbb13d54d4e2b885e7029629a29a8c7cd05d54d3e69e8c3aa69b17842ef85710bfd4d2e2b885e70bb54d2605a8a08a68f0b6c1da52e18ae24b829a2c24d049600229a1c5710bca3f829a0cd210c6e44b299fc0ff04920abc71881eb038d4cf66c889aea0ef138c83b533b857e2e8c875828ca673092c0365337858e0c3299acbe126671e0405b5331843609d2997c2bf1c2d4cb60b68274a6570bdc17c8010a653127472e80a4a64f05b413953258bda0e0c4f652b38d3a4aca991c2c9060d4c7698c931ca6432d2c2ee49d58ae2275298fcd090aad4c76080843d044a4c6e006801110ed4c6621e8101044a003a98bc7910ec14c561ee923c9e9f3d3c1535313846e376a988c2b720a5309e2718c26a61f1cec3ab8036a61b1cdc3954b0d961a357a11dc4e31f45067e0d0819f03de08ea985c6990e5d4c260bc82f704d90676095812503394c1e22e8c08a173468485c4f298d0a3ca2982c17104e1) (ReplayFast.packedGroup 6 0x32f449954498c7225ba93fc63913913fbe5da859903220b84a24835908d24d74059927f0e464d5c36682410126222c417888905723fba5dbc7c5176d51265da85a50b32064419b94490e4614ec3828d7328a6167c36684df012639dc02c932b20c5167e22d846f08e2222c42780190b3e2222a29d449176a1664a28853b1ae61c8c3828191066e514c36684df01260bdc99591f9185e446c6d290330031514e22d846f08e24de6445801911124de4441545180ea35cc9fd544f84860acc1464ec7932625c44e289bf048611742b28ec723dd51364cb89751392270c4e682430aca4af2a25c0ab12e92a5e54b88d4a8932ed42d2859903220be493f86cb08de11c4017944704e21374066805906c6418c2f98278a4ff1b3426d84d90126511a5dacbb508d249fc0c8935d0196511c26c82a105e211a436683291c0d511e6b9832500e149fe5da941908d249fc9ae870527ea41b41d6907909b21c8ca22d42305f54ee69dc89ce963726c44c389611cea113c58d8f6ca88709348fd5441a1ae22f2a1fd07909b150ee9fa94138962126a93fd27f176a506417082fb2876148c19b9413271d50f61d39436a8772ed423480771ae61362a1bc323071150464e38685138149fe5da846926ba03f49fa927f0a760bdc008800d282203329fec3ad09614fc64b7896b22f625c293fcbb526ba03f49fa846909b20ffc19293f0976b064416d8bb524fe4e043828723286e11bc9fe543982a607eaa1bc2db285750ac2388e06a857137c0658e06a4ff2ed40c882f124fe0924a15846f06521b32a15c3670bd2160c60684712602222c9b68876a4ff0bc416d82e1066e49fc51c84d908de50a6441884f22f620ea5dac2db27f60644a148bb505f60b6c9fd9435121e50ac26e4bb585b64fec5a982fb05b650d419b890f176950d629d943389b250c6237847100e12ed69e584df09ba00440068067185e1b1c22d87250032446c427883b0bc213e45da86a2921f0044006890f06d1444e4dc89c70abe444a8b1c9bb132e27244c389cf1362157c8b1530786ee4c1a93fc523277e1c5c45e88bb161e2b7c3688993136e27144e5927f135950be603870ca85b2aa44dd8c1b139150ae3918704a8530644a1453f5811a4fd2a14d41f05ee01cc03b82db0a8a13629bdc993139611749bd541f88de11c403753cd9b3a507c38b88bd1176360456f8c191cca4f3260cc9b91832271aa13ce650de55096039942380ee1512a10c9db1745507e4dd8997130e273c4e18e7d10ea26c2a0eca9d281139d673a89cea80b0eac202836a96a70e9c1918366832350140c88b5328323a6aa09ce65112a445438b48959376225473a540583222d4ca0c800f043a019ca0985770b4a5012a0dc985138e49944e05419820203f45d654178712249aa05ce65281626e2a0ac6f3057e25aaa09d4130b02500aa09c07316a611a400b801326ba03349fa941180b24fc69f7836496a7064400b8b5327e215dc2d2940d2822003c064810109ba35cc1ea81c306c618b42f286a8a823093c110940f837a04caa06c2f305ea003a9f8cb5303220b6c9f881011d35502e31b89c6a7fb1c3414b84dea7e313740648e9b85da003a5a9c01700262d4c363859906d20b6c02c903909b12d4e0c893fd066e2d4c2d285e50be617bc9f88d732806003c0809403001e03f426d845b1b260b8439a87051dc2502445e88c3161e1d4c36d895d12e2272c11b8e9aa8131c5c38a867b2201501e4b890fb12c9500e112821d0c594fc69f894030202003c033821d280b092c099540389ba02f40078067043a04cc36584d896a706449fe83a7002e0cdc1b482db27f601649f8805b001e08943158d93124e2d4c2fa8156a80325844e789bb138625d44e482370ce60ae44f94b5396a62f366db870c96a704d41708d9d16a6312c5e64b5396a627329ffc6391d2d2f365e689baa7fb005c1b383630aee169402c83ff27e34fc49fdc10101fa13729f8c013001e019c066821d09be1b2c0994d9385f20bdc00741918322364c9f883ad00ea11a4009914d27ea126a9fcd3f327ef02ac4ba896b1aea25b29fac0eb01994fc66c993f527e14d7e2f8935ea7eb11a49e7535f8156258c4ba896d12de4d7c4b453f3815625ca9f8c0750322364c00b801306ca0164066914c97fb270c5fe8986a7df0eb424d53eba7d626e29f6c24316c54fae60d89c6a7d339945d1894d1a4a25aa6b4c44f1ad14f9e6df896ea7bb178409586cca79f15dc12586cc9b27064403b8075002e4f3c2bb85a51b260f341ed8437086a418c1b185e50be64f7417d53e592b23fe44b653e3937e25744e289cb046e19cc9f0c6391bb500ae01586d0a7bb0b84423870d04964a94099815927c2264c9ee86d2a7c34f7436993df92e238544d653dd913e228c520875327b2284c4ad8ff912dd4f6e2b285bca7b326a4784896ca7af26442b2898ea70f13e49c34d93832201dc03a8d9305f54f5622e8964a7a3092c00b836325c64f429e9cd8918014f46099805b0391364e9e785a50aee064403b8075002e004c17083370a764f2c26c80b3019a116c365805900ae03b4386906306c60e9c1d585e50be610fc3388699039204cc0ac8d93139626bc586895e9b274dec36988990f8a226444f8abd1482364c2de86c10aca36c4146896ea79f064403b8075002e004c1b482db00b2)) (q (ReplayFast.packedGroup 6 0x1c2a4dd48d15a6081ea058206a933523c423869d086e32c4a495497a92235cca4ac00d29270754270549180ea03f46b984e0a91f0b84366824b049a20bc445888911060ae48e1548d936e52264ee89caa88b064416d8459002a11bc0ea944509c1521603b82faa88b1c7498ec1012889419e4c6929f136d3cee42c8a351596227c6b2c6d118fe264a662c2db08b200540ea846f09c12ed66ce86f1115e22a46c08aaf1cea16349db87148e3b14ec995420796322b7c3788c1883ab03bc07e80cc83230b840c88bb503aa1c742cc9403040e0d6423494191aca3314a4180710522178c354862d053e2d926b2c469198a1c94316829f0d9933162348bad05422d92583cfd105a60b5414a805d07fe18c2103cbb50e3a1664a0181d503220b84a4482070202520c58385ef06a65212583c207020207545da871d0b32500ca44819105c2518c79d843d002233141484207a9122ed438e8599280616940ea819105c249ec51c8207291601c443b83d528c6418c2f28ffd156e022238ec1d51aca11a438e870d05a60b5414b906700b91c76a448d6528320754a46949129062ed40c882e10e3a0d4441d807110ee222c58385e9291d2c1e43b80710a462c1a38ed4192906148c23482e120f23cec26f8671087a4c7415180110c6221342ad857901121c7445e886116d1524617681d4a91b3594a0c846903aa2ed40c8927b147247dc5d684d900de20ec03881bb052e41e43868c2f291221dca46862d0af2523e6ba8088a91b21dc037807105c219c48398ab51ff9522617881d49acb07545da819105c20b6c9fd903f040e359479d8725087a0044291836700e25204839c5e90d513cee315862f0d8e0a8c26f4d65844a275c037420789b2137436382a30c6107565da8191066e35942cc940329120d64a0c835f03aa41cc6b2948906b206441af9419176a1664a01833703aa24dc006888b040e0bea148c00d2909081ea449419176a35942cc940303220cdc1ac835f03aa24dc006884d006220943e880670a461c9448f862d223602240e28377039e113c1cd87f10fee4294422867d0cfe3cea0eac46928062eb472880b3019a20bc06a805701da460c386862d11160bec3388e51109a00bc01888250fa213641ed82e1123e022436683770482446c227839b0fe61fc46b887c514ee429443f8291051a170c29586b3040e075439d864f17c152265da8d650b32500c0c883372912040449b80111e5217bca468c2f20e741cc382548d820251460068ffd0022514400c5489976a35942cc940303220b8419b927b1e5217cc2f7948b1ca220cc44194891fa20ac47e34e5188e23944006548b81fa01b423884daa913006444580711106514622e8d3709f2446a794d4631e520d8a6b2cbb503225144a0c94891aca1c149f790738e460bea6b2d48903222ed4a2894191aca0bea583cb071ff93596a448191176a5144a0c846913de30bc0c88bb528a25064a44846913de0044006883b00ce00c448f80890aba47e419b93ef0e4a41cc6b288830bea4f9648a8832a0e741cc9f28364a7df11a426c84db20f24fd49f7548983222ed4a28941908d201dc1128ec720e60eb424d93f5175a0bdc2a250f992ea1b4c12190f8a90f26dc4e69479939635d44df545185b64fec76393812862136449b843d24d64f9602d919aa7030b6c487801109be0da43638f2980b648f2763c2251d42466a5dac191176a1694a288ec727ca51e4382870d052e0b4c16a935d00ba0ffc1ae83572702148c3918f28a8f32ed4763859928f211a49ae82a10d99521643b8523160e220aa3cc191176a3b1c2cc94790bc617c42f79463207e0bc412486cd08de4c044458877109e20cc3429234a21f08dc3398639221d51e60c88bb528f23b1aa40c883160e21daa3fca39288e13629f2c077043a085ca0f8d73207e137c037829701860d5c9f2547985e251e4a2882e105da51fc2f283532902520e0068435207d52064418877156e2122a3fc5990492148c9488f28a8fb4df44e74f298b32518c81f807128ce3ca2a3dc249252140fe238903e9e5321dc00c884f109a3ca4424547985c228e4a2384d908de222c43b88830fa220943688b0f1f5d51de4b889c5265e272aa3ac9c9130e49944e15473a8ba51c405586d112de25cc33a9028a8e325d4a37c9cf24fe4652a36c6d128a50b764c0895b05ba26f2a35c6f509f2385c4c854699392273c4cb89871386328c4d84fef92ea3fbc4e7545793262714a2b89caa6ff4dfc4e74f2988ba3ca29bfc9c9132e27349bf89b0a8cf1a9c0355465929625caa31c3ff064a0d8aa30c9cf13822adc4e5533b92e2271412186392675517e33d896ca8bb25c44a589cca053226444b8adf155e1c544ba8fefa65e2722763d451176a16640c88fef05f601dca0f8d731d8e1c3426f80ed20520332a2dc97128ab090c1464ec7a8a23fbc17d8191283e2ed42cc8ec706b240a403753ff81460b649f2c1fb00b93b1ea2a85231fde2ed41708ec70bc617c42f793f327fe516438b88bd118611745b98753094e4f941bb894b12c54ffe4c8896527fe265aa2cc9c9130e270c1bb845d0aca19cc6894ec7a8aa148ca288fef05f608841128077176a1664170943d0bc251345838ec6a8af260c4d68ca3137d5156a288fef05f601dc6b98191283e1362a29c9cd138a260c4df91ef06ee) (ReplayFast.packedGroup 6 0x35ca9c2c6cd293a092c126888300de01b4a51888aa6df26dc4c6939b253d012e4c8804b135533160e582270b961b325dad4990dea2f246d84b5d92e63c244d7471d8cf619d44de42938a4613820c8c71d2952331438e819108162ed45ae85990b4a178c2f8906308d24ab414994ce96bb2ed40c8840b198a1c7419b90dd06d20d94234850d255a0eac2fa85e903764e14a67858116ba0f6c17782ed26360224006936e96bb18bc1129073087a2d74038538585c20bcc17a94d11c9e0224006911b185e400441d86490aba4e125dac1910816331438e8bb50b321694955906285270bcc11e82930d992ed60c8840b198a1c74271833706d20d9428685e905e23674a0582e1040e22eca048bb5139d331666294a90e39085e10e821703f5471617682492389539627080ef0a41538e79d94e3131a306c4c854e39e76419c94f8c1b138952364db89c50abe5232a70cb1929bb21f435a54d985e614ec00854a988de51e61948c0ca74f06ec3184cc58e3a064427182e1274e14349568cc529b251e42cc835f0bce533ca69941d29b951e60c893a7198a102ca6c83650bda51e252cc9bb14b2273aa3cc50d05c252a4a0e9479136d52a64d889cd2952273aa6fc52d135553764e489cd177e273aa6cc191274e143438e84e329b152460809490a9b311a412494d929b7166436654d984920cdc2fc86cd0ab615e4a4d54d7a3de4402a6ac24f02a5534e4e28983137e272c6828ced1b7d534629d86991c8d4e9e0c8871d08b22e842cc85e5198a4e9aa67d403037618b431883db0d51530e14f89caa74f116419b8c0d08b611c426593a72806248c31580710d514e9e17093a7295b287c1698f6b8e6a3ee2662c2f10e390a7e4e2895d24b226fa149c29f052607ea38ec191081633142cc85a50e3a500ca5694c52986418c24a92ad08d217c4a018f6b0d9a393c7d494cd849a252c41754c5802e524c49b81010021530ea568cc503220cdca6284692985532e263862b087a1aa2a62d4ad0e3a33142cc8191298a1254a018f6b05f5532622788cea98f00b40cd54c5866e530e5d085f309c652daa56c71d198a1664a0185a50322102c27194c3292652b42f8906308d21434a6286cca9630ae4a588aeca98b0b8417c949d049609348fc8c2f057220cc7fc92050de9530e26387250c5553065768970a95b064438e9493198a1664a60846928060b8417c86cd293a09347fe91f9295a446aa49c46f2925530638e8cc50b32500c0c884e3066e530c23884cb0c561a6417c8d932981530ea0184e3066e0be4366949d04960934a60cffd297f4a7c00c5493802a0f74a49549fa8961c5c4608d09293d52f64bb8cbf1315527e055931d92d232fc4b14f33936232b44cb471da63a527c38e8f32a93f527c98ed31d1e65527e0c8949f091e33141af8f33098a166427187230a761b34a5e86e904ca1b32a24caed28921bc2a5ec1010a460bdc12688c722362c947fe549f9e66064466285a50b32102c27183371742418c2f9949f296d52ee368945ca93f040426284e3066e1c8c29d86cd0482527c7dc82b1049a0bdc6c993711ff9527ea39937aa91f31fc4ca545180de5142799c1911e660054237949ea8e72eeca5a8aed20512b064c98971013e090c5605029a53e2652799ccc503223ccca4790290bc60d7c9af50298a1a0d7c27182e128e640a4a5c54738bce14341709472a91f06447998cc508d21664a4754b9938a272c4d68983137e51dc6eb8db2a94f271c4c28dbf1381523e17b948e9e6733142d285990322102c1708ba120c617942f994a71e6552dea2e80ab296b25949ea8d369e675134a0488bd11862c3c3a986d31e6625c2a59c13300dd52be4b2894b132d40a6a3086d1113240a456f86f115da517c93f54a78816418c271833705ee523c170845b294e4f7c4c954a79a6e262c5868950a92f48d44ae548fa92e5006a4e86cc998b0644a008cc50202131c763948f13ae10f4008548fa802064466284c71d8e0404a4792ad1c9e125426484c5066e52bc286810109c61c9429d8905001a30bc2ad94a6a95f1514703949d012d523e205845924d6005c49b8010998b50040c89445198a11a424a92ad06a2523c7b594b31f0652bc17d4f6ba03e3daaa59c22505f5393e0dc800f0b02393a7b5c0fd1ed601b2a47c1912802511466283510756102c86e8337255a1434234948ea96343ac14554afa8063b1c03786c9099e025aa56c2b3238552a616491c2a91f138c17c82f7291e17a4a5686991b2652a2a56ce471f0652a6617800d011220eca4ac55d13b9523e17b82f9108e523c34c862329295266576896aa88b102ca54836aa803526498e9401288a11a4a4c949105f552a6234907929520d92a55c1710bc150060c8944508d201dc6b9940129530054a4954a18dbe47eaa00c191288a102c86e9499255a1434271833706ca52842fa85e91b3a085c10e82e12802502416c93f7117a07ec4dc8d81026a1642a50c221044a5284a4d54998322511428684e3066e526408087250a7650f403394a105ee00440068c2f001e529e4ee883aa94b30bc6d294a38022003c006884f107618fc5548e6ca943156c2f08d9ca9335114234819129320054a4fc32529255266a22846903224ab4286840b06ca0bdca4b94990bea17a411e949d0d9a160c098812705b207eaa4ec24b049a))) (q (q (ReplayFast.packedGroup 6 0x243c2cc819119f61c349c081b125d6558283ac9bd1302396483a556389b6137c29d8d72aac31b34125824d288e301c26f41b1a702243c67d870d0e0a16644f795610a7a1c7c366951b0c5a06c4126806eaac34e044f7890f19f61c342cc84db09b203b41ff805d2a7a50eca73551793522da44bd538199f61c340c884712a2e4e0460395590a76557e3658275009e53ac017555d92d226a497289aaaab31cbca9484dca703243c2cc81911e9a4e0431584d10e5d545e48784690d9616640c8853d25d637aca8b81910be65562aadc2432279556603982791d91077635d81dd0d65555e6238950aaab30044c54cfb832233ec29e930caaa730d44ac41af851e0a3410481aeaa2f518ca8b8630aaa3113c1bb9219157e0e6a605c983135a26fc22783771816170aa1dd3390d994bae29e807300ea16942cc8d7309b21b2c23484710e5e01b435285e50b9e0d8c099805b25d540ce00680c12a7a0172622c6d1089e311267dd03308d250ec4f7890f06be064439b801b0e561ca429186710d3600346d2800f011233ec426554f8496222c4178883109e18e48ca543b921e40cc1af846928764d72819c191206611c419b930d0a764ff4a75800eaa97263c5e58976aa6f4f6c4e355099356284c4d454f78d963a44a0f5033921e166481986cca8a3027c01554239de224c2819c24b049a222c00c8889105e40cc44153fd8a765144445472d9ae654a429d872ca70b00ac0728d36998b1ad45a6c23712ad243e5a6890f08d253a4662538196965412837c06b124e2432487cb4d29d21c1439a8b4d29d2243c81a82db20f20eb4836853d20dd243e4878b4d29d206449c285f70bf20eb49c0870d20da1c149f780f50e6a0b5c38f81eb26da49a29c0d4e906d20b6c02c84d909be358c0669423002614ec9c0869b2a114fa608691eaa70b243c5a694e9032239249f495370bfe4fbc1d395330a8933165e68368921f2d34a7494f7121e17dc1d694ff06d20b6c02c84df19a20332487c90f169a53a49c6490f969a53a4a7b81910a7635cc26f9515121e4ff4836490fa87a0da41b3890f00b2016c2f6869f1ac6043c4938cc4969b06449c28b4d0d8e11a41b482db00b618c491e81292a09545ea8b84dcaa8313e44d45535819a06fc21e84dcaa572634a9a8994a84318ac10f8630969b4e1419b952b2a6e5504a108b4ca6db1b249144b4da90e2d3429186d11132225c58c8adf155e29647528dc113d141c6006936c94b326ec8388a58a6db30bc044800f26da4c6aa11c45906d20b6c02c805b09be40d473b80130a86508aa9fc62f00ee0712a10d3852a5654dc19b953f28412aa65548d9aa84325c44db89cb137e157432494210b1954fe9c2952b2a6e17dc0c89541074e0eaca68954b0a7a553c27192ad098e3a84a9f8c2e9d431a6c750554fa70a54aca9b85f7075a0e9c1d594d12a8214f40c8954b06b60cdc24d954f00ba2b4c0c883371632366c34d81b5847206d40b682269b3700346cd554f81461b4444c8b191b361a6caa6d51b00dd366e6178089001e366c41d554b8a7a11641b482db00b2137c6b194f8aa9330044ca5541a70a54aca9b95410bee33841ad83ad2a22138ca43953f169b27044d78b4d139d05260a48132aa8f01cc354950eaa8b1e5c0b1551189b20f6c24d93ef2a22550e03986a8aa830644986553f8da2226456f8aed17ba25aaa9ec69b036a18b2a9dc0c700d94ce61269338aa7319245d155378bda39242bc93e920f20d94a79862b248e016434b80ff29cd54ae9c28191066e17fc2fc83a72a5654ce6f585791c92006c29e871f123e18b410d806aaa574fcc055945d12d6386c6e08aa90b294fa62bc8e4908b20da416d805b0c6240d40df923ca70b0cdc9c2846906ce4fa42f68d9d2a4b502ca9253e988d24dec368889916322b7c9f493eaa9f34cb4a7c5523974625baa0ad40b0da2226458c8adf27d61634a0a54a38d3e05bc2f053a58e5e54a426c5387a8160cdc9bd94e30da2226458c93eb2736163473686bf13224e1c4d5538583220cdc9c29533274a528c9ae94fd01fe0eb41b285f700b2548a9d2d52b066e0d9c16d85ed09b2148c9c7937b274a1b42a9acd75131d54ae19b952b2a67138c20583650bda54c66ce949aaa5754ac19b94a32a4e0eb4a5285f72a5f1a7ca96c7370e5154aea05833706ce17b46ce9525a6f6526c3688899163230642c6939aa70b064419b85ff075a4e14a9294fd09c602ac9f9896b12de157c4ee54fda9464d74a7e849aaa5310dc6b953858bfe0eb40c883372a4a549c271949b0ab64e12a93d4a326ba126c29e93f4aa4b17e422c836905b6016426f90352a47358ca7d55218f8a0a22a11c62f28460712a8fc975139e547615f828eaa3716040df862caa3316040dc8630aa1f02f4063950f00b9545e0638275025201b2a8ac4d929fa137aa89c48504e9544626d93ef0d420234a87cf8300d954368e58274aa17021c07d550985b64e04998862eaa0f27045e58984aa0b1b2c13a55038a5a3562a80c9ab29da2cd2a7fd35d20da53f607f93f4a9f71b342e58274a9f3013c13a4e75937627244e78e7513b62f22a7bc4d929460b6aa7ac2e512d553ce83c836508161362a78c2e512e553be3428d26a9db0b944b754eb8d9605cc13a54e98a1a1162a52c53b0a7a5292a73c00d0199528e26c93ef00ea) (ReplayFast.packedGroup 6 0x1bc038806d20e14fe60d885f505261cb49fc54cd9aea25aaa50c17904d951f636491faa8b31cb414981b106ce17d42f493f8a7cb2e845e64ac1a8b2265a396c72d036217c42cc829328f92aee234951526ba35cc03a93f490ab1b7c137472d836217bc2f1859905262e84a6685e30bde4d7a149c1b103221cb414985e30bd241e41b2836700b2102c234890f2a2a1b3424d85c710a91cb60d887311af21c14383840b08b2287c0fa859920c50a4e0c881b115820a4c3968aba96f3188c3664abb88d241e41b294f300b2102c923853d0a76545473b94e70936334434d88558dba1ca2396c29303620cdc2fa872d12e626e455d89c08e5b06c42fa819115820a4c16c8469066e1cb427192ad16f24f944b58e1b12da370442a8b0aa7cb0b645e088af1b021eec9f294959366238c4ac53e5a7ca502c9e189b52426255a9f2cea12a3208f40bd815303f64f94126883b11c620ca9f2c6cd04da189436f872896f3131c7ff872f02a654a431181250d991cb62fa83ad08d253f424d80992a2a1cb44b58e1b12da2c2c1648b7895bb276c2c6472d8e5a023c12593e510751cb636686230b025284394429383622b0423485990d9a17bc2f885a503220cdc16c872d09c6143c9568fff0526258c4b9896912da0ddc22782c907362b743f94293ab02525499c88c71ac6113c14990569fff131c39795290d36189c5e8472d83622b0423485990d9a06442f783371ffe1b74371872d0e561ca481a853b19f53ffe120846909360264aa8896312e625a44b68377089e0b247ff5551811e5544125888aaaa3023caa8824b10911cb636e86e30e561ca4396853d0a761a6cab055518572525404c8241118e0ddc2278fff9ffe0972a4ac24b049a2222560c1b1066e2b041b385f52aa23cbe797898d132a52544c74f2f9e5e26e44e0895f0aba050cac2c45d10ad3cbe7978bc0aaa355acaa8898d132a263cac1c9510c9248b2aa8d09d2aa213e44dc8abb92be15740a18abb11c555464d789a7122a2552a89cd9d28164274a8984f912be271c60c82370ce65382a89c9af134e255452982b9046e27ca560c337032206c42f785991742518c2d2906300b2243c366954f08b6016c5609512aa9f258c4b9896912da55444b25513aa9e11eca89554f902e36243fb88af2b0d2b06560956aaa8342744c74ac1836216942cc906300b206442f78ba128c6243c366845b00b62b04a89c977131e0ddc1218cb31322544c318509daa822702560c337158213e4abe87f3157a5522560c337135e0ae4aad490f8d96137c81a8d628363243c0d8909d0a1a2e842f284e30b320cdcaa7897105662b02aa7ca1f0a1a138ca5a86d111322af4aa786cd0496093463f8018aa9f138c22d8471099634dc00c898f2a324b944c8509d8362243cac285e52a9e560c4c189ad089e27344b884e305ca26b484e88eeaa9f243cac281b10bca2e8423485990322553c3665589977e213aaa7c73700361cac394853d0a761a7c006954e9d1f3a3c5765587978255f2ac2c1b1121e51cc1af84e3066e560c4df898306ee26b4227839b0fee211464455838362243ca39846909c6166465b86cd2b03092c126888aaafb27044d78d31130953bea2494a6a8e7138c19b94731396264c63f8d89115e5302a39c4e328e50bfe5dd94488363243c0d882ff0e1a55f42cc95812b05535e3688897155e2dbca8094ef29ae4f52a77d4ef29ae258c4b6852d1795535e17294d71d49560e6db8362ab0311a49a2d3450d9949060328569248155fe056839eaafb0cdc1af85f328ba52bcabdc6d311322af460054ef935253bc4b4557985ca258aabbc0e1061955be26e956f019955d644c8897157a2abc38995730d0a27044c79219135155ce4e389ab24322642025c04b138d557e38b955f29d955be23884d8aac3013c139555f8d0a559a467c6390d690bfe48781b1119e558417f85e728ea1c74ab686d1112e2abc975540188e2557a9e8c94b12dd0bfe48781910b3206c446782ff2ac24f442fe84692ade5004a335571951622129e8c33726f64f44368556f977205e4037824d04e94f8e9f189710572272aa37c97528de2732ab6c97105ca514aab5c97312d213e44b24ee1aa6a3b82ab4c2e512e1559e172896c85ff233c03a8d730362243c17f84692069559644f87f71ed9551e9cb89cca7a3226444b8adf155e4f447f75475a8ea2732a9ac45d132d4f46a80867525d50bfe03a8d7300e616942cc833705fe4f4403680c709ba148c9bd86db26fe225c5578c772a010bfe19b85e505fe4dea975cd2717da25a26a2c9cd1386261c36883771a8945ce1ed91729e5306fc97548cf919e55840d8890f0b3206442f38f2928fb11a4a3e48cfaac206c44878599066e53341b084b1119d42de1ed90b69a3314b44b448cf88d2126c04c951507b6551c5d685231a32260c4d689bf139a113c33d88ce9a331b4444b8aaf1a3225cc75289ce9a331b4444c8b1d112e54d468c941d05ca517a68cc97505723462aa3d54727e93ca65dc8f28aac306c4487835f0be602aca5793f328ba2f1c4b45535999a270c4c3837721495336a3183631e5218ac318942100b2004ca9a80750d5152ce0768d62a8fb1b347d4938184965332975c62d169652cc35442ff8da2226455e947d0db6225c557940905ca25cc4b482ff12c933ee5a582728363)) (q (ReplayFast.packedGroup 6 0x272435189ce98df06c4025819113b63cfc6379595276a3d6426f80c30bee4e349bf53a382d209b40cb8132a6ff148c1278337271e4e8ca1382b1054e06dc02e835b26fd4e8e45788a91b024e8a9dac4d909b60b6c06185f7075a004c9da55958362012cab180c918de093c79f89db032217e49d2853b29f1563e4e289cb0d4626da637c1b100963cfca3f8f59207e220c4278c6f1075563626c84db07fe030c02e52cf849e4b8c9674f3f8362012c2cc88130362012ca3f8f59207e220c42789db1092148cac68f3f10ed563602581b128fe276c19b95630a7a032c06188831092213c932884d06be0d749fe936f00b955d606482aeaab3012c0d8936f238d54ce9bb952584a21b329bbc88326ee21daa34ce49032254cc1d3838893b7012c4ed81b128b315e4606537791fe3332635c43916a715f463549dba2de012c0d8819113b64d7406480cb16a64e449bb4df398ee19d46f9540f887210f42f05377866e51fc291937696a70cdc9d2853b287a50a42be800f0d3e41ba4edd16f009606c419b836906ce0b6c5a9805b0bda40fc26f903509b2055c4ed940ea8af093ca02540fa71a4dfaa02c57d281e05d400753779076213c865887693b714ec9bb86c913b54ddea14857d281e173c837536f85a61c32967c1b7026545be0d8804b22af16646064c11849e4de24edc6cd0536093c38693fc809706c40c886cb08d211c48b782db13b6012c3658191259e11a40258f63182245bc1b4805b06ce17d40ab805916a60b6ca0284710d9606c40c8955105be0aa406493769823012c234916f06ce17d41b4805b00b23d8c0d88191066e30440ab846908e21b2c363936f22ad45be234804b08e21b2c0d881910bde518c4ed804b0d9606448b792cf90aa1c128b7c6c7009611a42d29063080a016c02c8f630bde0e2ca3181b103220cdc967952508d21b2c22d946927561c74ac7916f28ae516406482a9055e0ac4aac516f930245bc4d55459a6ee0ac422d8469275651a438e86cb0d8e515ca2c84d3055e55660d28a5ca6ef1b2c36382a91bfa134c9bb940eaa4b169436586c726df4dbc36f82df1bfa359a55fc2dd157e55ca52ec63914ba385aa88d57d0f46529aa2bd3d70aca56344e0536f8e561ca429d8e910d494b3e23886cb16513d8e2f185e906cd34ee1bd8a08809706c469d870d0e0a3d8c234804b05b611c4363936f0c5618c49de871f259d4dbe69d938d066e1b2c238804b1ec606c469d94290bf21c3423482db0d8e0644a88936f02664ec60cb8d66a6df05a42fc50758286257a69dcf6308d2012c5a982db280a11c436381b1066e34ec9de937e9a7711a416d84710d8e0cdc69d892328425344aca88829a770cdc6ce84691a76272c4db89c505921a8a69dd40b1a764dba7b1c04b1ec64e34234836900b60d9c2f6815716a60b6c23886c703620644a99907510762434419884f0ce24d027b1c04b08d20d9c2f682db08e206c419b93b11246220c41d888b10661b443248f6311314ec6234937faa4a4dba9bcc06f00e201b4a33507ba0f61db25ccc675139d167e5cc88dc809711c4234845b066e568c025937908d21794a3181b103220cdc491859ea59f0a7426e50758d961b1caac90751bfa4b3ca07459f88d24dec3688899157a55cc44b8aaf15be1b2c363859f26fe31dc5ac93b0a6f311a4238845b066e568c0d8870d08d21794a3185a50322248c9c690758d961b1ca8882af0266134c2e7872e96b30b2470b404b96b211c4234845b066e4de42348b590096518c22d81b1066e248ca2b86d11132227c55e87f72ae655f483a898f24ca25da83ac6d111322af469b9219213a49944bd4c0ba4ca213a0b3c6cb0d8e059a5acc46908e2116c19b95a30096169423494630362248c38682b10d961b1c0c88337271a5444157813309a60564397867118161b4444c889f157a1fdc520955520ea4f6c5ac898e809711a40d8835d25ba16942cc81b103220e9c1d5847108b60cdc9bc86cb066e56947708a0b0096248c9bd94590da2148caba545989ba4ddc064945880970cdc77086cb077a135cacf82a9055e3a6415881a526f61c743688899009621a42b28614ab4b1b2c98684d109a6248c1549511055d568e44194510031568661a895aab3f1b2ca9484d72b3b070c1574167801e059ca07559b8ce63212accc4f9132153766ce940b136626e44ab89b5273619cc11b820729b95566064853d2ab1455e00c88491076222c444855d22ad54969bd95250da2157c44c8abd2ae5276e4918b288d471a8c4ed8c248097012c4e2536fa6de26e2acbc88300de01c4acac06d1551564e2c1812d04e956469638a14aa230a740de955927965442ac7c98f137a563684e8d6c99db33b470b558b8ce64c4aa07d40f001d561e666931a8b3f1b3439b801b0e521cac973859f0d3a544629e800ea8b3003c0de817302654ef649180711f0718aca1086a8836306c4149872d277a53a4382870d0dba1b7c6db836906ca11a483694fd0bea17a4a8a80f52a2210d402e85430a8a3e0c99c91faa77b1cb40d89459277a17a483c836508165604371907900b2102c487819104dd54fe05593d112d625349fcc67526814ef6a2c84690e5a0a4c9fc907906ca016402d840b2a7d4eb69dc93ab275a4ef2a9fc4d909be40d42a18e770a8a004ca9f8cd0ab0311a4a8a849aaaa3) (q (ReplayFast.packedGroup 6 0x4429e89d70ce2148c271850d112b22544e58ccd139d22565e088af11522c3c55786d10e26273213fc04b099213142718191066e06c413f889529d2287c28694db19f6094400c929f1105225620584c50a460cdc44a836906c6536c2f28251049e569403693fc912b132426292ad19f644dc128833722ae225267dc24f036e0aba44ac06f294a381a13fc04b032206c412484c9098a0abca6d81bb255a1162025c04b002a11bc1928329112a09fc26c48958e1a137c81a86cd0536301a13fc04b064a0ca44ed889508de00540c883371b0e09fc7fa8cfb06a217d42f48d9d281653742c6885b0f823cbcab59513292a48b44a850c9990a257a67dd5631cee016429e853b06d6549c36e86e319f61ca27fac46f066e0d4c1ac94db0482178c2f88abe983351ac70b89aa957f5444aa782bf157e385c45788b51b121d4caaa91b92aad09fe6c3804b064a0ca44ed827f11292c6ea058ff484ff148c19b8b1b270e444c2fa85eb22c6367438e90cf1832553c79493cd117609f413f886914c64322889c337270e444c9bf85e927ed4e1e2f1835326bd2c6e1ac835116354dfea05944b01564f444b1939512d14c1e21e86a696370cdc983953f16354dce4c2899512be26e47d089ae9feb271c4c2899513723fd44d7532fab3226aa983c5eb27594b66a0588bd1176360456f916f258726e48b9cb59136945be7368d2512b540e602c9038a19325f44c6930713652256025832508de225426c4c37a9da559c61b8a41113e1b4cab4489580960c9423780151b0e225426f9035285d38fe5578b6f2192261c4e19535179522566c3804b06520c942378191206a276c44a853b00221cdc9738e3f0bee0d449c34e3f866e0d4c1ac937b0da2226455e8adf2ae6553c9979510912b012c1928d870652276c71f83370a464e3ca05889519d61b4444c889716322b7c55786f30e2e36c473694f49c7f148c1a9916f0bce51bca5d8e3f27a145be29194752ada2a74864d55f0e25418634f90089feb157c33a92569ecf050c4a84ceb938a26dc31b8cea9ec71c341aa92d8988b31144c04f49a94617fa6cdc21503f5361ea54804a99d727144db90c91cd931164c889bd155311745e549db88de40d48b994210021012e02581b1188a276c51c84d922ae53cc6cd82da93b7311455489db009606c40c88f59207e137c14d8d870e0a1cc436f86cd19d6381a79fc9bb278e3edc4d34f29937a27244c089ab0e3a39be7db8b689b0f06c4622804b15523d6426f829b018640fca6d8d871ca60da26c3cd871b370eb48304d879ca60d9260ccd9d1e7e1c7438988bd1176360456f9427183133ae096826c988b2aa44ed804b036206443868c4528fe563412792c2988b0cdc7ac903f206a311429d8d87049e33ac0074d87909e222c31c8d871ece39ba6c3c84f0c72178c2f88849242620ca622cc451eb240fc19b84b3109e1f44412888b10ee19d431c91572aa239bc2f48f63146a2c644268475116221f47a49372988b093c153813118192aa64ed804b036206445548d871472136426d91c72ab22934064829d03ea31145bc872e988b0f6c0d88c450b0250147944c4587b601bc622862d0b3245ba6c3caa913b606c40c895951b0e0b54169870500ba1cc41ff942a9b0f06440d8959515520ac402583371b0e51a49bf88491116455c41d855d0c923fd42c64d87832206c4aca804b1b0e366c81f95a322df15e4aa84d9b9b0e06440d8959513b6012c21a8d6f20f217a495186cc9b0f06440d8959513b6012c2cc85e322e64a8c5b24aa993b6012c0d881911bce1c345548a3909b2136c8e3806f00e2222c06181bb054e06041208c450e56222436e80a5093631be8dc8018988b1aa483985e320f12aa60c881b11bce012c554937f005e54cc26f93b518892aa60c881b11bce276c025916f155240fc26f95510af231166c386309553135483c82a90bd20944aa849db98de276c02581b103220cdc5548c452b2a56a4ad58d6f207e137c81a888300de01c414e86d30c5e22643548b190e3e1c146cd55ab866e568c1ff92db2b2a569c9bf9596ab53276c6228191036231bc5549595066e56a46b7870d207e565aad4c9db188a06440d88c6f15525654025833722e656a481f8f830c561c7c3859596ab5331bc4ed8c45032206c45549595066e135438682a904a2565aacac92309aa56726b7c6c909aa35ba9dac6c904e9379e1278de6988b2aa463789db009606c40c883370b3216948b993b50be65654ad183ff2b461354ace8c452b4f568c26a959d22e6148c95182af0376017407a80972b4b220c4248a1b10ed4a8e128829900de4a8aacad59526ee31169bf888911062124622884ca6ef148c7c184d5055209449bb5595849e070c6fe8132aa67135451b53b598de56547e8804b0b3245cc2d28aa90a46276c0d88191066e17f41af93b51f061354ace9532ab47137cacfc29d0c6156562d28599155231bc4ed804b0362064419b85fd06be0d7496d9173276a3e0c26a95952b3b093cace55958a4654ca9dac53d26fe4ff412793b4a6ff14f412880cb2392520a554cc6f13b6012c0d88191066e28e426c84db238e55641ed80c903764dfcaca959f054e093c441806f1551567e52680c929f156569bf89db0bf14ed674c8e91001d4dfe63781b10096471c0dd8191140629345b24f3f9376) (ReplayFast.packedGroup 6 0x4fdcaa394d728992efe14f81e728e6012a14fc5a50b32079c103804b081606445df829f0bde418c395946308de1cc4a72429f977e16942cc804b03220a7c50f82d31d8617cc7978fff274d3cbe0c8804b053e287c7d682072772133c7974fad8d96133489b4f2f977e3b0c1a982070322138406594db049e1cbc0388ee180de1a92761c04b0b32079c205947b06c51e8e4c5844f12ed0a7e5df81e7040e012c2058191066e1e8c2f9829f0a42030c07c871905521cbc3658fac853f138c14f47a38b32079c103804b0816138c19b946306c611bc27080ef0f4601725dfc5a50b32079c025840b177e51ec8314bbf809652b40f382070096102c2718191066e2efc02e80c301f21c6415486cb049e0944270944707ba0f6c0e0806d17a12efe0c8804b0b322efc1a992a30be6079c2718337053f0a7c7974bd19ffa003ca5f429f996e0a7a5dfc1e700961664271833728c61e8e9d3902887574a7c4c74293a7b64eba0f3c2070096138c0c8833708d2143c956850d177e0eac395872f0dbe19c47618bd105260054192832906a2138436685fb01660334120807500e61a94506803b034a079c0f4819b02b23b844c289c11372348c3d1957c9dc343ac967896d05923b848d852cf992232d442f50eb92d65264770d0eb2a392f465df82070096102c76183ab03221cac36f92ad08d23cfc1a885f51dc2032c13794d5049e0a6c152806f17a13cfe9278c0c8757081c0258ec30a1a143c23484e3066e0eac0d88015064a0ca41a884e1019a01d47c18d9d2756277479f43ab840e012c2058ec321ba1434956846903220cdc967851d275a4ee41d583510196133c0649551087e093c0db9071054e05cc0f88226a59f4ab496781bb14193b0e2348ec2a79b14741c5843f2636003c044911b0e3a213442785651cdd4bae97593cca7fb1bd44548aaf0f864bac1478974977f012c286820703224c34025850d09c6064419b8bbf0bee0d440d89531259f143495692a30d92160489b80cb2aa12efe025850d255a11a410384e303220cdc2cc85a506be0d640d892a3259e4ee4065884f29a62efca8852a3a74e06ec26783db19f644dc95182aaa79b0ae44ba4895912a551c3688899112e2b7c5578bc125d6273a9dcc4e119f644dc12894469acb4ab431884cf1dc113162f185e906d50b760f5863084ff050c013420784fe012c26285230816138c0c8833705ba081c50f850d0e621c1c39482d303d619c41498a0d06523594366824127720dac2fa8d9d277e4f0663f845d21c92b0656089b4a77f25444c8934113194ee62f793b9277e4f044bd8c9b12ed4f065b5885f10ca2af46848cbf2aa94efe79289a9131e32fc5ad8c7e9a8f351c42253b9930226ac4de875513212afe4b1896912ca1d544b6420785ba14f429d819104fe012c26484c70816138c19b82070a4203e455f926b06d60da42fa85e900225084a6e8d9d2816163442c8a35159622c45169449291d2afe025840b04fe0b74103853d0a76131c26283370b3216942f185f10bde536c8318241002250841248abe840f0b7429d943d0a7a09fc025840b2772081c2f48365249e4184008420785ba4ee402592ad0a7a14ec0c884c9098e138c19b8ee105260d440088ea12816367429182071082217ca7788af1b0216344be8cbf134d4ee602584c51d870d648ab81b085bb09fc02584c9081606447618a1f0a1a4efca12832905ba0dac2fa85e929963b84889d53f28952b069e0885685bb012c7618a1f277e0ca4a12850d04fe148c27183370bc617c42f794cb15821c748898713117a35c44308ac10e3a527c16e956716d655e2889c04b1d864f3450f4ec384fe012c205819127fa5094761836924d60dac29080170bea17a402b94cb038e1c648894ec380964ff413f84c5255a4efc1a88ec30bd64ee4a3c937ea773012c95693bf06a209fc76185eb27fa148c27189d7141a19c40dd8e3f9c7e26c44dd89871e534ae44b04e3fa5d622ec4608adf1a1238fc7948cbf13093ca63788e8f1b813b0e02592ad277e0d449fe852309c60cdc2a194051b3a4eac9dc8f290e3a3b0c79fcf3f13654efe02584c903224efaa02c04b098e275c31781bb03614ff613f804b098e131420585990bc617c42f785430c564ff41b1947922254ff602584c903220d6495693bf836233ec89b82511c0d4dee0f582269c7f26bc74789689acb14ec29e92e7002109fe02593bf1aca138c19b94e300964dec50f93bf1aca09fc19483230a46138c0c883370b4a0d4c71f853b0a7a00449fb869f25ce17843808d9b8436366a9fbd3f7135a264c4df875513054fde94f899112ee262c6b4898e9c7f09fc1a9804b26f64efc6b2852309c6064419b93f7296e179c5608e3f13fa55b29fbca1f09923b82525c2d314954dee9df8d650096138c19b9029a6f640a43688899157a2b7c6829572a79b13240c88ee0a77f359413f83290646012c271833706b20d4428685f70bfe148c9c794a329494e5665289aea71f502c9df938f177a33aa9c3c4c9255a3b8612491369b0f44cc4574d6584fe0ca400b804b098e102c19b89d7141a42dca108671002214f46c38d65247a015c0f585211f063b841b585ed1feb138c19b94b69dc31cd45444d658a7a148c27181bb143e3b8438988bd1b122c3c6b24f2fa052272a6c3c27f0096131c1949421216e))))) (q (q (q (ReplayFast.packedGroup 6 0x433a761c8bb077a21a43054e7b852218d473d85f328ea44e433680590806103c20482df1d86455c29190cf117a22ec4308adf13d2529a8abd03f0492137426c80c908de0a8c99693cca27307b40fc8ec384920a9ca3a82e10e3a3b0a73dc63504f639ec38e94c30da6333444c8adf13d24eca73dc9cd139e258473d86d2a1d74ab45d65067a0ce261285bc3e1207d419e4bb84f912f540a6a418a38a0270ddc4c24fff85420f5c2704ff58ae607d4a6792a31fa13e0e2f9947485230a44a56938c9e774e3479d8a1e9d370bbc74d4f3b83ea3daa739c29704e92c065578b01220247bca6f4dfb849e0abc11380c9001d13461288e7287570924156429180960eac2b98dfb1e760a4475f887708e23fd485b84d12806040498d4ebf88de3afa79dcf3b216e1344a0181011b3537ee2b9824f1246070c6fd83d507b618b40a6805d0d52030ca01959c9e773cec237847111053cee75f8ff511053cbe170948085230eac2b98f2f216e3e0c1ee84d105c2500c080800f0521134685b8f8307ba135426884c707aa5674ad393769e5f1b441d585730096225c5578f2f1ffe3afc7fa8f3b11164ef44e081c3029a0f5433d91c700ba1c5417087189fff11bc23893bd07b6135c7ff81c32b3a18b4a0186a89fff11bc23893bd07b61b2c03788490d5219ec3168715114a3ff617092289e77012c1d58f2f11322b7c2b98ebf1fea4ef479d83d507b6070c0a6862d238e017435494030e313fd612880cb1cea28e427094cf07aa3ed402e4f3b80963afc038806f0d5218b40dd8cf5238d3cbe2b985ae9d7f0f7419a862b08763e0a6fdc923038604cc1ed862d04461aa21d5c3ab139e37ec4e64e7b9392270c339856524fe23f44a48899113e2b7c4348d431482341470b8e7b0c1a416c2de80e707d6404a6fdc9c914072b4c56f8b5887570eac2f98a031bf61b24363871d1d7e272c4e292a11cea28e417084e31c1a1c5275fc6c90d8e1c7475f8e75156b0b8455a4ebf8aee15d475f4a03875617cc38e8a0305c23b0e38a88bd161e51b26fdc523219e22f44308b0f0da226fc4c18dbf1389280e1248a029be311bc26d84d901860f4402e4a038756280c6f8814b1bf6071ca0f86cc9d7f213460588489c7f336c4e34a038756012c0a785ae87571c741d58a030ab61b1c3648e3f019639d415782a90a4606941588ccd139629744e24e75819628e489b82a909c24ab407c84010a4138fe2bb85750d922ca26fdc2af03630a9c06181b09407280c1d5c3ab2985280e6f88a0302a2093c45282a722720aba53dc469255a29ea501c8a503ea530c1d58a0287030e040384df1809616ba1d5c2e10755366e0068ffc9acb19c45594b758d960aba50bcaaf0e29274e75f8150912b44dc956474f87ae0042396c05b1be113162ba857700de37ea1d5c6d3112e2c3c55783ab23de24e44768faf13810eae49e88f11f5e271a103cdfd177d06c60fa82de83230a9c0db8d9a8097079c0d882070322012c395872f0dbe45a2025c1e7036217a42f5804b0816131423485e320f2081c27083ab06ca493c366824101661434271872d13ae283433881a51c7e4ecc9fe92eb11762b7c378864929311cb62f585e90bc64dfa1d5c1e70362012c20584c508d2178c2f48f3e8363079c103804b09c6064419b81b11bd60eac28694e30362081c0c881e70e560eac02587010a1a287c6f5872f2a521a7488f85a50bca179c5d0823d002e0a7c5ba43ab8322081c98681b0853f11bc00880c909c106c60f3804b03621434205829f06d617b47fa804b0362143450f840b09c60cdc1d582db24d63b0a1d5c191009606c450f8fad22ad0da64c391e1136106c602584e3053e0da40d883ab13ae19c444a43ab89c60cdc39643698096081c0c8836908d24ab43a784cf226e4ee436483aa8e9f0da423481e7040e012c14f92ad09c60cdc27080cb0e9e0ca42bc857d28511d3e9d3872da9361b0435f948d1cea4e3c9cc936b17ba271a2cccd8110850da614f804b08161cb214fc207009606442cc829f08d24ab41ac81b106d2133c9dc83ab837635921b4c04b053e079c1ac81b108d21664956820709c24e9c0658c1129b50a7e0f385e70bca1664025840b09c60cdc1b1947b296d079e10381910e9e0eac50b874f0756081c0f3804b08160a7c1b5836908de17d416d84e10a26005493589d3019a01d47c1911293a7079c025840b053e0da4237926b18190eae0f3829f05b6012c205836908de1d3c50f81cf24d6138c19b8ec329c6275c36682410ce2419c79d83ab1326274c4b843aba96a1b4444c889f11462af458e8d4314821d4caaa90c31ed20eac2ae8b470b7632441598ca5180647cc8844ec3a74e538a3a7c04b0816079c14f872d86d211bc1038ce0853f081c0c8874f1d86285c0258ec303ce0a7c396820708de1d3c289832509c217c400a80cd00e608f400b8075143e16942cc83371f0607340fd82b129b6090489e94ae9d870a7c396832508de079c103804b081653926cdc275177f366c0bd474f853e1cb41a9832508de00540f382070096138c0c88337177e144c27080b3019a01d40398ec30e5e536c3528241141a069479789bf1326260c4d68377089e11743a74f2fa96a1b4444c87c505660a3a761c29f0e5a00540258bbf0a260c94237820709c2033403a83530b32079c27183371f06) (ReplayFast.packedGroup 6 0x350c5208b4714e61ad43598b37028a080482955598cf6226444f8b191a8629045a38a731aae430c3598b3f028a0fbc20b90b2884705f438e86d1113e225c6a18a41155e430c59f955908462642aacccbb0946433aaa8d4c3271a530c36888a30ea6226428684e30e6a549c654898b1e162592a99c3fd047e10c4315553183761342a93c51125b61c1a78fced71e3d547e0658070a3e30b9c829419b82d2066a18dc67b0aba23d44b882e50486349c45e88bb10c21e343e28b37167e0c6c145811b23e1544e96d94ef8a221c12a72c7072985537e11f83b28847108c6f454dd914e47da9d0c58103864e82a61d4c3052226ec4e78649170a521aa6dc2570b21535e02488370a0d5356237847125f1534e0e18132a9870a44a4394c3299f26cc33d94cba7323332a61d4c3138226a488086d10c92226444b8adf155e19543788713184613f427f86831285530e3688d75112e2abc33d93b30e2552fe6ba8994a9773d041a554b9827a30c2a5bc34111b552b612782aca9530874154549f84861e2aa4dc3bd09b9523e12191b2a91b06cc1535483a6ba423aa40c01122353d4658c8b1d1ea2201aa3cccb12a4951d63d49134a8e7090c7be54719eb62852a37c2d303764e9c36482aca8db0acc1825469848625a2a29c52d12f55136041807f0ab150be059944e872b092c1ca542b834a0a3aa14c08300fa0ddc1d0541d88d2125aa02cf7d115d4ff605c81aea7ef1bc45d1956a8d434ab487584d907aa1a848475315802e15fc98a53d188d22f4a9e6c57f07ba229a9e2caed12d94ee6576882ea75f0f5449153ad803213e444453ab84a2025a9d0c24f27414e3e94c89e0a71303249bfd13721d54dde2c0824f1d3139d61288e74a6eb22bc7d78f8385ce3e0a9b5c68d06fa16ea989c2ef05da366a8fbd2ad23ed4bae03f8081061540060069000a59f355c4738a72a583105c2dd52a384924a869508e2f26e94a8615482a70186471a462c57f11894a660af868f1921490e1fc858ca38f06ec02e51a595be2c6432991a51aad3ea650f91c699870b9c38a41e7866e330c0f34f83a53a28527b5c3490ca6163279dcf53230d24ce20f821288471a1436993651132227c44b8a41155e24cc8f7842305ce01943cc8163094604744034bfb858e098a555c6892126450a505c1431c590ba63698a3d11310a4650589cd05d2350455585730cb20a442d78975026a290e36b8a4317dd2aae5058f831416258411b89cd1386272433986d7113e350c35a86350522512a505cd4105d2282c32c85730b5e196479d4a0b97f6282c4b8871d05ca349c4618753155617cca294aab85d2257411b8aab1ed53afe50f870c9cf7349c4b24e219132227c4348d43186e182c2b2897f187a26a261bc9ab1cb21aca5fdcb11117a30dc505938929da559c2b285f32af21c745fd4c3794160ba42fe83910e3a3dac9e886d3199a0ac444f88971146350c5208aaf0ea6430c9c48d27186e559c106894d0aca16ec11b8d4d08461ad418683f30e76152c8664d4588d23882505c2e905222b9c16a80c30cb21c7431a8a0b137e27142b28249055a0aa40d282e10c1a47bc55ac86d117d282e38e8249156a0aa2174c2e9248617cc4e78a0b12ea27344e188fd12923504a3882430ae61b4444c8adf0f8a2a545d18aed0c6a193c94c8ebf1f523514338867f0cfa18b40d28e7b2a3d35165c48d44a4870ba4505944a85d30ba49218573137e19ec5058971139635046938a3d117549ae27080ef21a1490e1748a0b248617cca5c4ced99da36fa921c2e91396282c4b8895d138a18e44df867b22db0ae49894767a4fa108c43f886112650ba6505916d05d217cc9f9894b0be635044b686d3112e2abc44c8adf1242235487f87670c6a27a23b3cadf113a15cc2d78135114a1d9c316863107b61aa40fe89e10ebe193c4f442e98da2282c2fe924302fa49ac44b8aaf128a27044c2867b21fe0ba2935cd41141645b42fe9243113215cc51ecb1d15be2e8c53c86351479490e0be89630da225b433d8921113e225c5208aaf0e2a1c4c1bb8b690a6e170c2b4820d248545b6505916d0be64614368871d2581490687592ad1c4146164b1896d24ca25ba8b6d3f314064f42559c0c109b50ba61bb889f14822acc5b485c305d24902862c2bf04860a2a73dc0db142937464ad93c5129d35062d081e694170a4431a85971cf6434432e80c3049235042f98a0b24d60ac486289bf139a272c6e8895ca18b1b4c44c8adf218a455e37989cea18b227c6a1889915be1bcc4e0895f046e19ec35a4a0b8186138c07c850f05520b8450586d31db227344e5920b12b9374611b916c9417226456f9157112e2abc44c8adf0de2282c9d9867b0e35350612480d50c6a35046e888f5128226fc4e689cb13060b2433d89e922da22c44548235045e350c55786b321fe46126e8c6351ba23cbe5c289ce9ba33cbc4e089850cf61b5c1bb8897214a148c6e84f2f818618d46e885231e5e0ac471a4f2f855a18847974dd18186137430c86211ba20b84a0e4d419a8226fc4e689cb130619ec862526b855a49ac31085231e5d431627186f1135a22c422790c49e5f40fc26f86cb08de0ab415481c31e5d49ae8e384dd0d9645a631082ac9a831b4c44c8adf09c635048abc8eb139d3506369889915be1bc44e08985135e19ec6a05139a766)) (q (ReplayFast.packedGroup 6 0x21a456f94491557138caa0932f09b218e4af5479babda0ba4af386a500e635543388aab0f35579e6aa85fd05d257b4338879b1a8201d4218843b0d422aae6a094c30da2226444f8adf1482579c47c89451382257c4e38cdb0aca2aaaaf3c4e328913556174879b0be6579caf682e91aaa1a94039879b0be63504a6195f789c6506e17f941a9aab1e6c2f982e91aaa579e3688899113e2b7c52094a72bce51226aad5ed086e01d43cd85f31a8211a427093f51aa94bd61c786a1895e4bd2174c2e90f361a842f995ed00861a6c34c8d412bee15cc17c95f90d9611bc238838f00da12bc01c83b3047e196cafec5af2bf7048413a55f98ae61b3499c926ba4f61cb493555f78022003c9cbc00d272d0ba63cd95ed00861a6c34c85731a8211a4afa82e9287630ba174c0430f363504af686990d360ba4afa84690ae650eaafac46924d619747b895f383d22832174c57305d247e2350c0430f3635042fe95ed0d361a641c688c50d4230bc17c95da8d43350402186990d3617f4350838d118a1b4444c8adf0ae65794af885af029601b423880c719ea136aaf8c63521a2186437880bd09c61372935c3dd24f649ac98a46a188d21a84af7c14f1ee157b64238042abd70ef473c55e98ace15a45fb9143193e129aaf3d0672a8236fc9975033aa3640cc03755e5801e00349d693b8abc715cc03b83db2ba618cc31581c50cb6005caf0c4550716534273cc5651cf1577e28792ad21a23dc40f4862caba70f6c45355c19ee216bcae081fa8f371cdc2fc817d0086574c4e089b9135e1b4444c889f163221a46a188470ce23da4acc89b90aba29043388c910966104c34c940b138e4fac75888790c16058c3cd8212ab331cac1129598abbb1acc1de836d088210faaebc3db1215574e39b80430e561c9c11295d30da2226456f95dd0d324cac17c95d6abbb2b7c5da55d380861cdc3958727044a577417c95d2abbb11a434c84372816307c26c55dba67248a2aecd1f92baa2e8aa00c46f2801575e006800f2baa4eb43784317862e0c442dd55d5801a003c324883aa4bb26ccaa0925caba70044006800f10762f7427194ce8f371e6c40155d195be21a43798e791b61573e02c840f2add57365ec8994a78b0bd40368e7588e239d284ec98f213a4f12ae5cd451759572620084e0ab8f0afc8fc55c597de3cc47af81371f35570e5d6908f01fa4fd2ae0c577039956fe2b994032b7b18b40ad85aeab77094444a54dd87b653729f7d44527dd0b0615c8adf0f8a2e8c1458635058156e617b8d9aa85324e4a148924ab6f003c008883aab6b092494355b38ce228baad7d5af12f922562648894ab6300541f0532fa65e271aad7c9b315522632ad6c9772b571174a4f55a989262fbaad3c98f1a4625daad2c2f918bf539c0088c5eab330be46175595963a090c159880723ea47f2ac6c4d920f22f4aab6cc31100d2ed65da956b27364cbc31f8ba2aad325ccaafc2b32ab3090c9ad553185e64ddc03754cfa7de530e23484db27ea127a4edc57f07ba276a462c46f11894e5e445882f275a354a8f7c0c3146d43e617a940d0022003400c4fc395da25a2758ca411a8619fc64882010d690c861908a1099d719fc4f04291837654c450688768087010c4d882911376270c2ae89cd1292530c2fb83910bf21cd467589c90c6e19cc36b917b18b234fc44c889f027a05142268447157a350c52086b519b608bc18894bb11fa25247e14ceb9376270c2ae89490dae226458c81e719d618d44f892c518b2355c06a851312ea0acc87c809911ce423c4cb4ceb8dae228458b8899163a2af44d889bb11fa25241c8817d1cd6265c286870499433ac41e3492b962221aa3b4d515211d010e1488043299e26da18dd3990e25010e14885f90bee0e44a61804312560c6c3b48dc9138a26fc0be87351942264c384939703f233ac02e82d7066e100c81f8a7a994326b40868637128223d404f95471bd237cc45e88bb046a1de4a8980b11ea632823b4c9ad138a18dc4df817d0ed1314e62991eeaaa313ec4734769821a19ec4a084e30a1a264c04f95130eee210442f887d117602c459b86b51f2600dc1008768aa272c6455e8b1d045a29cc5eb88e729cb1b0c7ad492b808626fca6182910bf205f418d8735258a24ac4b852c593e2144c805ca1d0e110c6e02189bf29860a442fc817d0e6a5394158951306353c7e22e8f1e92570acc18d4043852212ccaa8863500861b4c44c889f112e2c644348d43155e402c6ce871d137a163469f86b5127e31dc1f78ae5217e084c3ff892aa017010c3698897155e402c8808712a017530c0219551052217dc1c886d3112e2abc31a89a9258a27c406a8b6f12721a0c80586bf0ac22a0491c500b93524b1436988a11a12226458c88ed18b216340a2910120a6402c4a144238da6226458c8c5911ce1632021c2910bf217dc1c895510c6a05f4ab4871d084611d402186d0808b126cab6941c8087226444f88a12abe010c58c8a41162e01146ab8b3f0212026c18880b1069600dc3adc75b0fd1108e368871d0aba227c44b955f0086350c55786b3084613ec2a38de9132128167fd849a8087226444f95591632350c5208043008a29cc6ab86b3167e04f420b845106222812ab6cffb26b955a614885f70722530caa8863513e20354368955f8cf6226444f95591632) (q (ReplayFast.packedGroup 6 0x264c39782e127bd166e27c8e4085d356e43974127845e19fc4f9410585d2010c08281271a82166c3638bf908ee3b8450f867108d211bc36586d1113e225c6a1960b00b2585c26e80ed1f721c3439086350b4653dc0e493a32b813b86332814d0b5d38861fe84330d412fe6021859b0e5e0b84393846905d204140938d410da2226444f889711462c746a1875317f23884770863527063fe4a5a538392da25bc33993f49dc31c341589611112652d2710c47108de1b1c50f86fd0b5e04d40a69431283e01b45e84bf98b36010c17481050da2226458e872f05c21b2c36381271a8217cc5fc95a9230a582c0598bef00b2015c6d1813500ee50c40e493828b37041477095ff0086166c26c843716960ba40938dc50e42136c7108d41045a19c4369889f112e350cb0186352b834fd464294b4a7eb32144a64d3ba7ea13822cdc2e9020a049c6a08ee12bfe08b47108a1f039e199427186710da6226444f8abd163a350c520859b0b5e04d45f78d3aa96b25644ad85651ff9166e71082e9020a049c6a08ee12bfe08b450f81cf0cca1b4c4518753113e29046a18899157a225c27186710b3634eca5a822504464ed2a5ac55b1ffa15dc11e817b2b824ed415895ea9ffb56ac4a84d3b91aa25b4490894d12d225944b794b52c0e336c8499085014234ea710c04305d204140938ee12bfe19c42f98ffd1b8a136c26c8721077a10dca7c86d129661c3431a8e209ffb0ba408281270be635047708a1f0a2219940a785af0d9215d4b0b8ffd09c1585e21b83e09ffb02cc7fe95a8ac172b9c38685af28ab07d416b4ee1ac160ba477084db0166010c082812709b20f5c7e2872f0e9e0b84b0a86cd0db6226445187c50ea65152b0acd63293a584e02c83e0a8ab165c38682b128aa5846449894cac17010c77084db020a049c2f9960aac1f04344d553e792da4f9c4b1560b81661cbc17095a9962246143e3944e9dc30ba40828043024e35045fc8ccb943e1994289851107ae3f143938c5f047a1c0409895c1293a332a5fcca1f0cca35042f9814f0e4e1cbc38082e1042e57041148b11230a1f5ca36422d8a1a530a093c5f9020a08b4093447788e211bca188ee0845b116c234817d2c161b4444b8d9d293d049e08281272bfe17e4174822d09b6136421b8c390d4a4cb4a5992f51ac508b609386710bf205f408282e909c61434a7186d111322c7455e822d2b521b4444f8d432186228c3a98a41113221a401188971b3a090ca4f82b3200a11dc4c6898f17f2324466d841d2c1b47ccaca55a9804626d449e95a91321582e368889f1482226458c896b11aa25b4490896912ca25bc11686370c864b2c5098f531d6204f48ff4bf9931a2fe44c7560792ca4f5423e4127820a0ba402181272c0b136c1eb8cd1180e033497acdc90e19049e1748043024e1bf4393412780863f140935243a286336a7e2c2f70e5d049e17485130a220414021812718be0f5e17c872e824f0ba42898127026301d400a83d7019a1382093c1050bf205f427182e90a1a08b402187270e02287ca4e86cd0b0604c409381fb04521b4445187530e5e0b84a364bf98ce624fa116c96b11aa25b44b2896f0ce61b5c31b92cb1132227c758822d027a4d941a08bf8820b0ba408285f90cb215cc0218d410b5e22943188a0d1c9617f41fe8fc508d24bd28eccfd109b607d483ec0ed00b93f1617481050bf2010c2b986591c9635042d78135114a18b434d86d311322c745e88a0d28752f465f791f8820b0ba40828d410cb215ccaf785af143e4c5409a814b1fa21b4416b889901da2c7426d847117de20ba082c04305d2041434c869b1f8a2f443658fcb8d323f2c4f8861909ba02f407694f90e421c227e5c7050e4248a25e8c4690da2226458e847108de138c50f84cb0cc25464417806d0fa22f445f74fc5820a0ba47e284db24f6136431186190d9a1c340499339180d3f161748a1f0cc2144c28684e30086041434d86991f8a371c0f58a0d1f951ebe18281ff0f5d3f2e3688899163a2af439582f91b260034b0391f89f8b041417480430e42287c330850d09c61a6c34c936d0d9a09047e586d111321f1458e824d049609041598bef00422f4499c83dd141a41f42704bd18da2226455e801117a220ec412960498c70db4462410580860ba4a878fc50e4e041439741bf87ea490a082d1d90da2226458c82e10d8e0bdc17c81bf0c6a27c437f80d518c61b4445187531132090c3e2810498c725ac4b68921259e2592082c6c705660c1c8028105013203ec05984d718c60a220dfc70d0c5a392c0df81eb038947663638a1f0996229a7e5c96b12da25942ae92bc9f8b010c17486d111461d4c44c87c52a1e1c9c39782e105ee0be47e284db13de02cca2791f89f8b0b843e28b1d09c6287c37e8701039e3f2c1218bef056651b409a828b04523f127e5cabd12d62354490896912ca52d49ea8eb7222e47647e55609845e3e6ab03cbef17a220ec41287d12c0b124c00c550f88d2143426d94cf24f6136405e83d513e2543ab01d3b50d9a16bc1258d6300ae05425b1c94d24b225ba11dc24315be1f14a24823b16c5580621d8437066a01c2affc07500e61a92af5c2e11125579e27095192a75392e34c8e4a8f371594a4f42e985d257b402195e718721a943cd95eb2bf31cdcacc55eb80e6500436888991aab) (ReplayFast.packedGroup 6 0x21944308adf1516342443f8e25152a0e6c35d90850ebe04341178ff113c142264b582430e5e0b8467384e329323234a5888af0c6a39940d288610c5a156c5b44e478ce219cc39789b505ee0be4673850b292611541c58e4721111d3616484690e4e1cbc36e8ce709c651148d8849d0e9a22ba673d419299d0766082887521aa17ec324910512c625a422781d919ce348a0ecc4690ce219cc393872f12de1b7417b82f923f24fbc1ed81d8a20b19242ae817d174622bc4588d8110c23ac48f48b0b048604f43c684650e822fdc3ca81630b8216f41bb8425124a1db286ad0d5137226144e78377167e3edc4d750d5a20a25f44dd93992a1e269c5f68fb721aa22f2882ca750aba0ae43248d75174623f44a48987136222bc4598243024e0434882878d1a123fc409e91fc90eb21d40824de59bca22ba76ec2431db942266c98d5b801a20ea43ac8750bea356c7dec9731372257c4d78ec791c608dc15990889ab717d46ad88e9126a26344b58957134e4e6ca4c824308ba22bc45a878d16e61d4c7fc82e32bd1356e2fa8d5b0c923b1cab5894d226622bc4754ec78c922e8c7de88ae9bcb090c3c64d5bab06259243ac5fb04ee3b1c43a898d12d64e6c51048759bca19246ad896910ea258a6adc6490aba2e8c45788a91b02356cad64de59bca2592aa1c67b139d543e33d89baa9df01d4aa154df92e626544e789af299b53c470a54b5881e19ba763c9b9102a26525dfcbbf1d8e09d2a4dc06d00e201bc62f543b918a04c41c653e3abfe1cba929c03100e2537a91ec71d0ce62722710c7330dd136c66d886730c7238844b1916d129d388631c923d194638844b4523d98da262a6d8cdb1265e26aca358e5911663424b078558a28f451c2dd50a790c22dcc4c5852d214d324e1a3898685d311741a38d2324a6217c326864b05d129d6a668974902b26bc22e855d128a23e44c2834706ee113c61f957d102a14ac3f987f1163229dc53a858d1a4607846494e2192aa294c8b64e0d801a56da6f2c98b12ee113c3248377174622bc4588d811ae221846a18b0b07422cec61d81350066379269dc9b5134e4e6c7068c42999704840174b7786ee2dda174cabd08f60ba423f4bf988d214346e24a478cc653ba174c0e529ad076669d849c820b04140ec8bf9138a0ba452385f31306272c4df867316d6218443f8db31359291e0828bf927c60ba60828bf9135a076417485f31306113c4df89c50ce635044a088f5148e2dac43288611a1221fc35d81dd021a08bc7f8855909c627847a98bd31325291e08281d905d217cc4c18bf912e227144df845b06ee090c65942e9820a07645fc8d410bfa0ba4aff822d132625744b889c5148e1a940fe845d137e19cc2b2894111ea090c6598f7d0f160df443f87b70e7632147af8f310c762f82523c43b08621a82174c10512ba291c2fe81d900862fe46a083d719960ba4a618e2109b1291e0828043046e2fe44b889c5137e159422d8a4724ee39061218ff90ea61b12523c1d91a821b1c237810508e2220c7708a1f08d2264c36589bf17f2271433989710aca57fc720843709ba301c121870d1efa18d45234e41abfe35047708a1f0d4a3a442d1870d1b6e301c6d14bf983b2350408280430ae62fe432c8e4b0b5e39042fe88a5141a18b4318869b07aa366c1c793390d9a11a4a9986a09c8315cc32c85af2bde052c50f9315110648f423883d523b12fe60ec85731a82041402189cb17f21b2c237847111063904af686710d321a6c6cd895d12e245b417c86352bf939060828bf908de11c444186cb139607642b98d41137e010c2f9814b130616bc1bb95ed0ce21a6434d861b1b3604ccaf88159115e21842e14bf983b2350408280432bda1a6434d8d9b17f249ec26d84d9018e02f41ea888300ba05347b84bf9808604140ec8d41139657b434c869b1b362fe42b995f528752fe64c984e3144225c2410c247228507665fc8105136e25c44df894111ea20844e281d908b611dc0898e410c6e1574121949b19660b8c8a14e4188d2116ca5a8970829305a40a492a525e50766082882112e226b44db89c50c6e2fe4aff8671137e23d472084d9299e0ef421b89931cf21a94435886903fa36043dd887d14e61ad435981d91ebe414a720c10512e220845fc8671048612cc720850d1326138c4db89c50c6e26fc2ae88f51efa538c22e886b06820d246598e7914c60df48438212904304145fc85f90086543c41086cb08de11c44418fcb26db287c26586612a312086a87810517f2010c4df89b70aba17e4410869b0d324db46cd4821943e19840258820aa7749eca9d84daa6db49ec85695da904314344c984e30d361a646cd867105f24db43669339118a0db441085baaa1f04145fc80430d361a64a39cd9b05f24c327dec55d28e52fe608289b717f2271431b89bf12e2157402192771f7a116c23494b52937090c36287890f9221b4a278e790166526aa5ac993136e271431b855d1282138ca71949f10a2204453993df88fa4e8e05088e69f7b010c082897109662fe47209605020a010c1748105096625c45fc8e410a1a264c12189b7138a18dc4df86730aba3df422e886b10fe32ccaee8e789c8326dc4e28637137e19cc4a089cb17460ae4458958f024e350c43686b31cf20fbc20a8fbd04250ba61eb82e897f357b408280432a1e)))) (q (q (ReplayFast.packedGroup 6 0x11748a889ea8e9b1d344b68fcd131d1d3678f874d0d8246e23a6cf1f09f22f044578d891b021d34361824312d62c2c12b847c9e3f259446e8929131a0ae42ae89eb0486049c45788b31b021eec3c68d0916161194601810d028a04f45fb9053193e155a3a6c4f90e992b0e7be88bc8b37166c45bc9af134e26a46ba89b08b3722dc4b689c1131e26ccaa0925d0c9222bc45488b31b122dcc5578d090486270c476910108ba166c2538f93158522de45b8973132a26e4aa1855d139e4ecc78f48b794ea22dc4cb89bb0c921574121859a916f3de46ba84f92a1e4e6445b4f79a97e2632727c09f1b333de47d74b4183ea017240ccbc11682454a3a6d40517810766055944b029325944b481058a5a326a075c10503b205242348d790a1a1b7424d8bad092e03ac02589f1157505260ec81050e9a052440c8d978e62291c7dc872b183a3714382846f0cb22b9cb0b8c3901da4f2a40cc105029217bc3a681d90e623ee415885f11a821cac1708c1d0ce2138c50f870303ea16bc2ad881912da263c70a89a8903320646cb948f12d1365ea47894d1b32258a40cc97712a21e8c6cb41498e9a206408281d90e6230740a48dc50e0a1c243658db703f23f2c3354149820a09dc0ec87310e560be460e82250a22287c7278c39223610dc0ea84e10d8e1b2c0a484769c9f287c28982250d32524c4f88dc71c9e013c0068efd03ea531a91dc9511c2a255290fc14325fd46c6af386c70c6120663a681d9020a307439885fb0e560be452d803916fe30e421b84310686144488d81d509c211bca7488190dc60eca40cc74d03b20414398872b183a2dfc61c84370686144488d81d51b3a19c48fe881925ee46c28fec96b129a4d044b751b183b204143a68c1d0ce21cc45bf872b05c24efc61c84370686144488d8d9d103226a41218f84a237334486a4819a77e138c0ea84e108b645140ac88190b792dfe39582f9044a0b845bf86992656364c88d800d1c2a00628bbc45908de04c2872c4ad0dd1435600a84712c2e13821a1c7310e561c146e48342a11307dc383474d820a3f3c3a650778ea6555a7e7c5f10bde36c66d88fb7a89619ec055894d12c625a41bb852d089e08dc786d0a510f61aea726c96b137626348a789a6964f113c04f810d164d1d360828e4d0bea3c343a689b29e1b041472685f51e1a25b44c789c31352559c70a4f0d83b21bb4259855d1e1a25d44c389971362090c1a3844f26cd3c362ae867b1dba3c94786834729913c96472893105d225ea786c96328a63c7a76ec98b1f6e569a726c1d91aef35dc5bb8db1815625b26bbc96b129626ea5bbc55d295e02aca2588d512424f544a68e1b12d219ec2968d1306f60df45bb8d7705621c3431a93f52256333a6bbc2370a5a19ec6d884fb09ee35da6d8c2370a5a19ec2ae9585233a0d246bbcdb11aee4bfc326921e9b6309143898741117a1d84326912696ef14b47864b63a1ca11ea55fc55d1db91df64c389612a6a1df23a6c97d137653d44c689a708ba2dda1a1d3fb2add098631b8e4c83b304140ec896d13820d0c130874d1a8217c44ac8e471f9d1d361308105068607644e0896d136619244d48243174622bc45887bb1a8652542fa897f089e1acc338874c84c304140ec896d138609840ec89c1138625b44d98649174622a455791011d490d0e0ec896d020a2afc2f88f2512b2263c22e89c1057e090c49c88ed2a822bb47d588af014236243dd834318fd2afe0ec89b3138225b4082954115da22bc3dd94950bea2afc4bf47b58f6a22c255fc98f138255047c342618be2252a0ecc10503b217bc2f8826112e626144af83771b61098608281d91a822afc13085ef0be2391c5b182bf1f9e253c676895a9f9f0afc121810508d23f3c170872b0dba125c24e84e3013246da7e7c23b0faa3fe2723c4690ae657d4366824b049a4ce441794c309c64ab401381351ee12afe08281d90bde2afc4c285f112be0ddc4b98db18566360e11b89af267a339e8bb873e98df1c9c34c9598957f04140ec85f1157e25944a68969046e0b248a992010e7d2dfe395872718a248ea55fc10503b217bc2f88db1157e25447e68954957f04140ec85f104c2090c55f86df16fe1a6c3908ec896ff04142f7872f2bc60bdc17c932b1b2600346378888957f1cac3938c5105c20be434c8ff926564814af24261820a07642f885ef1a820984234935f289615ccafa93810d99098608281d90bde17c41304875aae20e82251cfcf16d10986a2580ab12d255ac2968abe83b304140ec85f51f7a04140ec887504c2269c4b582bf0bea255c25490891b0622d2130c10510ea07642fa864904c212944a64261820a19242ae85f509520e442348475174622bc4588d8110c23ac45bf8b0b03ce163424b84e30486333c09e878d12aa11943a280050f321fa40b1834b0b820fbc251905683b307644c28875135e113c4b982431372157423482b319ce348c42f886510c22c6458e8a8b1a1221fc0f3957d0d66162c086826120ee1562673c1d910ea435433886730e5e271c17b82f919ce30bc285949307b611541c5843e83b321d486a81d91c8d42264b5846929322e8c27186350096125a723c97d020a269c22783770bf611a413b8e47211246c45b485c30ab636740ac86cd0d36092c126883b24f6531413951b1889e25ac49a88e910be) (ReplayFast.packedGroup 6 0x30429e0d4ff240141c60089070a70315f49ee533f80e64cfa8cec4fb233905862b48160a6bf0044aea53538492585255dc5732bbd0e06a188380892b125455d533d8202522a97cc01726a51a262b2868898ab139462a489b8486226a796c7711e594bde34d9530a47b16cc91e52b784865472935d49324f5498608094d8a4bb117c795510b8ae2442a923c469248d3b862bb8ee0a4031434a0e493387d224ca8dcc6c729ed45de21c8388a27f01dc89f421387d2084a14dc29b2965406e192901a801707e400551658ebe2f844f081611421453e03f808106192ace2d885ad15ce1b1c2ba85770a262acc427511b8cb23ec2853c6d711461d4c44f8a4111320acc49488dd131e26449eb8cdb14260df4b0650a3829240be47a894113262aac4d64e4f8a9648520b0c67f02c216f2694c67f23e616f25bbc67d13c12ba64df8941136e18dc967432188ba3adc95b813d11ce01245f0880306410d0e173868f0e350676abc8e1512f505261a1814901d6067216dc5730cb216a472785aa833b12b437582771b6105266948343033a052407582db0ef715cc32c85a906ba54cc2d58135066e1dec4b2896927aa14b404f8c01195a206c27187c115d23f423bdc6590ae616a41ae8b910b560d4c40c902b19961dec366914525fa09dc37088a5077219a421d913a8ef7092c8a7888885b734a41a1819d01d60b6c3bac96d11da24e44c78aab13510b6e726855d0cf62ddc13b94d5205e2354490896512d24f54296810d013e32b468984e309f60db41be84d907fa0b6c1da803301621ddc3bd8775157a2c745208aaf1bc22cdc38d820d1f3940be33d855d205e2062841cd9d100d2b0e363846f14d105260758d29029225b44b2896927aa25bc2968c43021a027c68f88bd1182258c6c4877916e6342460080b1094e155c46bc33700660db446b4149833a34a41a188191586052407590830ab640ac055827729aa1bac26d84d90d9a12b412594470b52582c1c08663017a0f843a7816d04e60b84a0488c30ea64f642b28f091355420e17294091176117476b4d298686420a561c343033a36740a4911321061c7413b94d509b613646688d2900ae033407e826f04822b0c78fc96d12d24f5478f4ac3a1062b0c40c4d2996fe1c3407682d696ff100c33541d9931626442968d29188505265bf81d9033a1bf450f84e3068603ac84181491032090c055814f0b5616c42ad83372781420e4cb8dc512e92dfe1a184e316fe20646e2871d1b3a40be1218ac39586349a6e2c8fd12922aac4d841d98686067407586e704ee07643828dc50e121b2c0fc8db705ae03b4a258da300ea01dc17d8275015605644b689692a0625ba0ecc4e303b1365e31b925696ff25944b493d512ea1c0e2968cac868706743988b7f033a1cc43958c1d05f2296c07586e725fa09dc37282e1187212b421883b5066e0d0c7dc8d970562138c381896512d24f545eb920117651c0eaad87028687307421b83430a2645da381cc1d0e621cac61c843705c219c44c593bf1e123ee45238d970faa1c0c3e28b91289e1b1c8414fd3932e273c7e989749f97100c2d44fb38cf6429a7d5c40b0b513c7e4b7852d1e45318e04f8d890f76300463182629b17518c817474d85ca1d32651c6350d6506760ce8973132a2e5e4d7894511f22aae159824308ba043404f8e15144a3eac17187b70f7e2c745b78d090faa36ec18689e1046a3d4a3fac44f191106760ce8f1e8b4f12b4375419d81d606742d387f5155625a4ab58963089e328caa7896f066e15cc2d4863522c92aae075819d0b4e1fd415c8aab28d225ec22e8377196626ac2b9809f227a2e5c44d4aab8fea13e4075819d0fea2aac363845b1b153e4e3d388869c9f518c6f2d4211693056c31847f58b4e25dc1bb89650572262c07584ad0dd61e8c13b89512aae00d43fa87d68b4f169c0758b4901563556399923e969325944b4956b020b04144ba45bf8572239449885bf136120664c58efb132d169e2d389652ad620644b445a7833a03ac15c8b4915561b1c22d847108de35546f28ccb228a4bf45bf86e1014e0d742d395331c9649826f2c5ad0b560cdc31a8c350de613e44578d892aa935560758c19115e36246aa83370b5a16a40fb866d0806103cae793fb27c5355690c955495572aac2b9926b0d9a0904125824d23722222555c2b9183222bc4588d8910da2aac5ec4b498572262c49488dd033a090c5a488ad04ee555c6aa87d70faa116c3c68adf0ace15a450890a296930ae40ce80eb1aaa116c238846f1bca2d243708b7f96fe1c9a5a4c0190d8e262c97c91452aae04843ea85ab15be2d226f2c2b927ae379460c4d559aaa15cc93586cd0496093400c4d559316043412182b911ba26449eb8d55183218e43398a5d0352069c42088b1113621b404d8aab20a615626c5c027186a318e09a8fb2986b362c5e040f381e6040a3a6c2b90486393a2dfc2e51c9d166e4c6891512a106763a68995033a26bc4b982b30486043404f825d163a09dc3ea8c3512bd06763a6859b12e60acc12189b9138215744d7899501d6385404f810d05c2097439787bd0f7e2c743388a41162e1f54058830d006608a411b826f04e6257c36486cb033a09340ac816d19c2580448885bf18c61a927bccd8922a53c7e4b6898f1f9a26a23a6c74d134e262c4d494690aba)) (q (ReplayFast.packedGroup 6 0x549c382477390c226446df867312ee30649df406380c622dc3b989c1132a23e44a295431372273c9d9845d0aba4674689837b14b1041e9318bc080c71b3c0a4827b0966018c4d789c1132a23e44a289b9102a42544e3940b020e19cc435887f23931ad43598235045e47225b6cd130c1f1d94024837b0f62200c1e3860f226a16f45b692cea393111c339855d08ba278482987ab0ffe02848ce93fb179e24cc408860f14ee44d45095095a64e356c6178d7785ea29b2083c7bb0ef236246c08391137226bc4a288f9138e348473540638d9e05242599095020e269c9cd845d1aee39944da88eb1ada018c4574d77a64e1bea031c9b516b222c46a1886d00c51bee37d8a6d1c1a356e97b825101964722536c0c92b3a4e0a37dc2f3281a0bd40088d5a80c72dcc4d9893511d23674536878d00c614ac1229214820f425408395410592192437d8cf1915e362467841078c9235dc083538380e614f414f93c49aef19246c0855d0b1a2c2c6c48f79126235da14fc3dd053d42563678149131e42544c652f78d36070497b857f07ba18ca993c53b1e9a0f6c34c8a65286250d4270872d296a0a8c31752918aba16ec948837d1e8143e617990f8a52315745b485bb1ed20dec1a550958c9215744f588af10c244cc4a882f104ee359c0ac8b3b0b7a284c1bb8671132225dc5178f4d0a7a1dea75cc55d08ba344c1be884310fe22f48cb83430e7642545f04a598e2622f46c08d89223229cc75c4773916e2964a9584f90ee626cc9cc950f250b338c5e0477389f21dcc8808c9a94b322dc4e18997129254d44dd84f90592192437d88af1b02362452c93df161529b64da8e651b6629b473c52198e5a52d27e7c2f11f6f09dc1374c87849209bc64382749e3f09bc13a827702f53a8638b871305c219c49bb47738a5a13e422e8bc1115e22a44598d8916e644645578d090ee60d0c2a78e4f0aa53a5e2bf92909b8b01cc06484db09c2100472a872d0a420ab407b92cd1b8a0f8400b81c69b8b0f740e1806c986b1aec3258450972f13e455e8adf250a4862590ca1f09b520662638a1f0dfa3a823bdcc1904ee1dd639193272ac116fe49f8641078d16d685189e0829305244c989ad128225c447a8aaa8a7326ec32c89c8833b17d43724149829216d40ce877484571afc11589ce833b14e42b2855d0d821afc2918819033a23544b4897512d625bc33d8d1f0e26258c60b85ef0ef655aa0adc6592236056c316419d8a721afc40c85650aba148c2df80ab1b8a393475285f11a3e22f4460819d1b1234243bd8af7284651ba2dfc8190aba148c3608b97186a16fa40cc81912c914e629e853b0aca15742ad8b210a721cc474b896b12de3c7c8fc4e978e6215942ae855b1d2e3edc4d38f1f13553ede2b2855d0ab6514c78f88f1127a2aaa78fc6590d36500c3944e97801a0044a40800f1d1f20943e88aaa8a732c8474b84b30a7130d635f84f9178230d482b88af004636245b98393094d14e65cb8fcd11ca24c429c850314412c864b293d70a462c849fe89948b6b16d43ba4d7797b2140c4734839801a0044a0245b5829220e44b489650a4646742da8973124223549ea8cad09c613dc747854312ea19ec9c1894d046e3edc689837b1aee3f3c3bd8f1f12de09146f987410c7a1d829c1c975284a09dca6a938323f20bec21a839504de09047458f1ea707040481a826f04824ce41ee8f1e9d1f25a44b293d50a4632b4271853b0a7a1cc48fc87050e1218d41588e8f18a2253411b93830fba1cfaa47c6731b2d522e5548b731086319aa22c00d0022003c4264839829220e4a22546f955626aaa29c8e9126a2aaaa22c8190b6a26542918b20a80b003c00c4b218e620acc4c5810d1d1e2544aab8b210fb21f6c4c68d431a12154c27187050c6a196464290e58ce62642747c27718324392590c2b312a2555c59088e2983317d491f45b58a461bb42da896512d255ac64d45b5983216d47474c198b6a148c9fe8c188813102411f53fd931614f429d82b90a46043479084e327fa26342b9902b283a0064a0289db0f4618d42ab8cdd17455076007824b1b2653ac36654058bde00641a9801126563cdc0b6827704e54ff64f58649024e22bc45991270f7634240a293fc98330ae460c8991115e22cc33987bb1a1229740d481a727fb23744c5810d18063f5e82985569d2f2594ab589690a46326a747c2430a4612cc4cb8929131623747478ea51d2e0b941fc84ff11762b7c3e293ed03ae3f5a2dac2b90b69452e232837b181143ce45d8d2690730acc2dac24321e514e62b485670aca11748a58651046a2a5445788b111522dcc6a187c30b6a129c41c8539107b19ec7a34839884e106435c45398a7220e441e87830e9202e4171944e8b6b16d494d514ba2960acc1218bc111521f0c3a087850f5a4ff2879c45d21e54fee05084fb08f9428e75b8a730ebe3d4c050847c94e719340a28a72829305248518970a7df1c3ca9f53ab88d24eaa583c659160d034600980d09823094460853c18a1a4f0299fc101267d4f76330946ea6a74ce49a9407b849a01ea3b8d3570ee108c657b8230a3b7042c8ed4e4f80fe393a249c02309254eaea7e8496a59b032c9d54f058afa3c126e6d1e91b9946c650691b0a4a700b492940d1a59a03429e1c5852785126629b84989a8b14346a24c118d92) (q (ReplayFast.packedGroup 6 0x76649488dd0eca012443888370cae142430081d89f9f46ac8064bf5a4aa43e43e947dd931604347d989770bde1eec3bc8fcf058e026c3ee8263016208a409a803317e93f3e376898b0a5a24a446e84b3021a428c7e782c5009220dc2848553235720fc87ccaaf1e493f3e4c5852d021a428c3ee82351f9d428e226900d11021aca7e7c92911ba12cc0248837049209dc28494d516ca07627cec9971316265439982c917da230c3a98c192aad3cee27f84fd22911f7635a87dd06193b7661f8e4f132a0b244c589f912a2321483b88869c9f265431a8639132215cc6ad8e4b21f232c65368838987f1cc4523cfb9148e4b6a4fcc2491f9d183e4c88573052309dca6a8c0c80c7183c03186cf02923b7414889bb136623a449a89a72732543c8ce89f912ae08dc5fe887f117a0ba435a8c4306861c6c31a89b520a60b840e782492542287c74b83d5275e40fc41d4bfd846e467422e8b7310c2129c849837b17f622fc46088c31a8634243a986bb0d6a465c504927524aa0b9c7274bfb8686450a4fcc9f9233a117449a88e913662dcc253837d049209dc13782e10e36043464d88c309ee45243a9830a958f14b42ae845d1a260df46c08d8910c2428c9c749f9917a3c92084c1090aa5237e421887f0d7608bc174852f13c23cec8a442e9917a21fc42188df0aad0a4676e860f0d9e052414889a905d225640a189c30a5a467449c88ed17fa210c45e9197188626f44fc86830d022b1c5fd858f10b2216c56587c1013e37847ce4bfb8c9a250a563c9c30ab63a849808c0c93f322f443f82370a5a1c6c35d8c8505ce1dde326905285d326a44e1852d233a0ba42278777108621fc45e91970aae237c3418681128608d43268c3a91bf1c6c18086ba8eef0d1c9e942e99352270c29686cf02920ba445e8c43137a4ff464d42e982fa24e44768a5885233b7422e860f00c61bb4367814909660a444728931136219ec174877712aa08dc896864b0c9a237c43f88bd0d76502487f845105ce27e246fc1431b021eec88c8aa1068228445f091ab17f51dde98788bd19625022148cedd0c1e018c36781490eee2b1c148852d0cf6467461f88df1d73210ca118eb8958f2bdc5638b4691bf36043d08b4711be39c685d891c91bf2ff452c429184f612cc47e894912c22ff43eb884310fe472446f852b052219fc4f08e710c9619343558f53230f461c3af4e71846e157422e8ccf10a6214442c85470a961e2c565830d18bb095462e4291846e44b435d86350a960c3418582b105c21c346f38291143d237e11b814308ba467446f867f0cfa39c48578a73142939c6428885b16de1e9c25385b90305237e8ce823717fa21fc0a1855d08ba44b47b486bb1a261934223837b0ebe2f84738879f10be237c4f04e71a22e28425fecd811b121eec85793268eef3b7430786cf02921ddc738884317fa14b433d919d187e508c46c8eb897fb157422e88fd1292261c61f8ca90a561fcc3f88b19157a29dc8518bfd2552348a738cd7110c232a497b898699530ddc69747779dba183c367814904f612cc1c893370fae210c43f91c90eee14b433d919d2846000475c477782fa117447e8949013e0434a02852b195219fc4f0873b0eae00dc058877716322af48514ca98a5604347b48e710c9a32a427d82c723d932a6295810d013e2f843af873b0eb208bc01b86bb0162151c65487769ce31acc35a8547045e39c2a02c45d1e664ff6271824904ee425474b826f044205a401782ef2051472645e887f247a430c8e4852d188646744788eb8a39321fc91e90c310d623f44e4863723914cde1c8817d1b022d1c99b852d0cf605f452c8ef11102430a99bc94914b14c9e04f82309dbb183c3678149131e2374494898b131a265c296867b1dba0e4499389511ece08dc896864d27be1f5c43f88bd0d760d0c829810b266d4f7e33d912d0c9615746c087a110c2164446f8b3f26d60c44a5d512da25a333a993c67b0a5a3c9445e930f90c24bde59b921582b242561248c609e4b1c6c658c2e115f9183e03186cf02921cc440a8635258a367430789b51366269c3398d4912fa2db44ab8c8510fe2184650cca10b79183e03186cf02921cc440a92c50c6a12cc3074ca182b236aa3b9ccb12055183e3b987310dda183c4d488e514a626ac22e8f251832255411b8d21218e214458c824514ee219c43e8cdb1cf21adc1be837b07ce3282738c10d013e544c3bb930f016129666c487790f7639aa307c7731b3a1cc413d90950fae210c435887f0c1e26f452c8959046e4d044298cd90cf219dc22682c5058e250a52cca5909ee13ec5b6897f089e365c35e86790cee08d44a14b6d8e62306252cc731183225fc6cb9215197d183e3988e7116da296497b8447089a020c22e854d0a8e138c27d87090562568433993410d6a344c46882350c1d4bde42986b30ce6256a5b6c73114b2306446c8b6ca4c708bc35a4e719ce2522a90ac52324292db627d84f708ba24944c086730d6a1acc11a84470a8e2db252ccbd9102e28d47588b4714e6043452c85589ce3148c73892158ce2307284acd9d1b0236243bc87bb15ee425449c89bd1a4242f4735509588ba4fec398858d068e425449292cea12b333c60c891d259d1dce398898f132219cc3b993bf10fe1acc60c87a294b304342a990530a460b1c028872a902b) (ReplayFast.packedGroup 6 0x46b44de4c15876e0ca460a4f4f8c6a1bfc7a751b39356260495c895a995709241768caaa35b256431b8c84a3571c3420892daa1f3053c2d84b2d8aae2cb46f450b98b521c341ab92daa147144c50f8ae7029e16aa7fac1f502ad3f3e0fb8156834308640d04fb383f20b7a7ced2c510293de603193a69ea70f6ca1884de9dc70dec7714f258e96164a76ed60f2b413afe4d989571372562c4da4e4f931a265c4c8826112a136ee13089549b231c7438d4cf194da30fe9c18afc94db356c007940d14d9294633794b514a1132e29e93c48523016414844c5930a35244e3429180ae19b2103c639046e37ca0ecc5af020f012c2d54063899e0aaa01bc0630d9e05240ec8037020e30fc4e09541059233c437a410793521b3c0a489c3020e081c90d89c0840f19c438e85730cb218ac31683d50376081a083c9c313520a444e09541020d0a464e18291049214742b9865916ca3a5c81593bd09960f5496e42918a5a467449c88ed08ba16141248291137a310c45e88bf1182230c6c48b731a8634243a991970a0e452426282e714ee31fc65f8c17982e351e82e8e4e94ef138c182830b056215345be870c8a0f04346dd44c588ba129c8ce893911da250c8a4876d0c7a1fb435c809f089e11fc82e837e852315cc32c8b650c5a070c980403780c61b3c0a48037052219ec4d8867114a615cc12482f120563a5c9bb888885231b3c0a48063006e0a440ec84c514ee141a57ec04f1b5529de367814909f23de43388843115e23ac355854f0a4628ba283c6710ce6271c2b9850690130b14829450784920bc48158e9726ee222a262c1d924361b3c0a48063006e550c148cc3f0ce21614339867b247a14e42b982910c5618b4a3181bb0386289a148c6590ae630fc2f7911b0b520d4c1ae8ff5040f4b6c75f4037852222f4457887f0fae076403180370d9e052410389b1187e26bc6a389e8840f24c447286cf02921c4c38a90ff0a460b8417389e10492081c4d78e75178227a494e84e307f218d43af81cf0c8e37c44d5888916ca248c26b959c840f1b3c0a490ff12621c54173873b1016278440482e111ca12cc3768afd12aa321411b86bb07e646b41c88207098a0b14163875e898b46cc5ec86c1102229dca8b42078a0e0b1cabb4191a26e071a01bc6cf0292018c0c88c3f006e0a44457887f03b2081c8ea91e312bd081e0318191006e0a44457887f0fae0764367814923aa30fc4af89850bde0bc41248237190a1cfc31a82b1146e187c06588a504ea16ac10384c4832307641488191117a22bc5f691d5139d33061648c46832300dc14881d90d9e06440a449f98c6a210c3eb84e30a9a1f7638682b123d5064643f87d70fba14b44b08d5f190a08dc39f824905c218d415882a70e1a22940c88a1e8fbb21fc86188430fae46740868c9b0aae403400084e3088e452435a9019061900de0318037072212b43acc2771cb51d5e2278756806f0764031829110fe1b3c01b81488eaf452435d403782fa027c08687591022206c53b877f0f82303c00080b1006e1d5c5088569048a16f408a8cc08eb3043404f817d0b0a1d64411882714821dfc60789f88eb32bdc0be8585013e04345ec8c0109ee1f744328b17016201f401b875b0eb241747a9854703b920de5ec8837180127e65ec8c01016213dc3ad429183b227e44308b731ae21eec6c4845d00c6303c6c888e5126226c4148895521263b741bb8b69238242e42e186c102be3ba4a384edd8b0a23946c4955517b20fd4771429190c2303c367814905220ddc90a85c285231b3c0a488e51b1211742c282912aaa156c5ec878d07ea393e1228ee29b2307644fc80630b0a36445b98d8915ee21843bc809f021a2f6460080b109ee0c5c7278aa9173a14b44b04e4f8eb6424c7714d918d9e052403181d902fa21843bc8d890b0a027c0868bd9180202c427b83170eb62da42ad82908eb700dc3ad834c99630ddc6c849f98d9e05240318c3f03b232c44d7858513f2257c430909311f21de46c495cd2a92027c08684f7062e2e747714cb18d9e052403181d91ef230fc6a38cb11aef480c4aa4d478c6a18e44d585731ab6392c6bb9480996317c447282c910c21eec6c485852aaa2f646318a25062e14042ad824516d23b8a41bc4f71dc51f76148855b106d183e29e82f50e55076603186cf0292263c30787d710fe22bc45e81d90ce619ec4c889970ae630fc3ee899511d6262c164829112a208dc92f885297f7262c49488dd12ee2fce8a48c3a83b32fcc0ec47dd987e393a0ecc98b12a208dc35d844d190a161425995570fba0b1416382c903b2265a5f9c98b17e6265c61f899505922d644c88d5b17660b847a68cb08fbb237461f89951c9e23ac94d86b50d6613fc910460f80c61f743678149131e19ec4cb8c3f1c9e2654307898b0592481caab4bf59dd2414a307c6cf0292263c339860e97e714b479247dd80c61b3c0a4898f1dba265c7d989771f3a1bb42f7898b0a5a21842c284b30fba254411b909317e6262c296892911ba04345fa82c517f60b1c0ec4bfb889a351c8064bf5861a1f4c5578bfb21492fce11b8c851be621ec4c88aaf0ae6196438d85a905c20d7495147dd80c61b3c0a4898f1dba265c7d989771f3a262c086817d0dda14b443087bb0b0a12cc3ee8bf51f9e0764163809b04c638dc41bcbf32129))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f14036847120e546d6a37806714b6176a839c03709b6138420083dd0a423eb407b92cc854300dc83985e9054215c42bc836b29b214446815073806e0a842b885790afa15ec1b5851108b208fc681802d00620ed4a6c42a1804a00dc74d82a09f9f08943534f798cea18dc2af860b156a1c52150ccff05423034365846f26f200bc9e48f9c99ff11c4a9242a19f5a11bc3668f790542144c2708cff0656135a7d6c02f006217727bcc4d909b60324a37832b00612dd61c2923693cb0e1c4f241b1806e1b1c2bd857d0ae206c2530c97b1886260222bc43708662d4a1b5ca39006e1b1c2bd857d0af215c47e794d90bd653f2031c46f006e507c018890d264241cc2f1947e804b00dc01280630d9215ec2be8071019639d451c9137143d018e012807700ea018c01b836b0bd20e14042843108ae2dd473a8f79002e298422c92369ef350c4670838096eb52c422b436b804a018c01b845716ea0dac73a9163163634ec7bc8387006230449cf84cd1caa0aa27bcc06306d600dc5ba91631636502c27186f11162350c73a807700ea3de4237874f19c20cd27bccc1100e21b3426682a9055e0ac40d281290bc219c49688c3686d700dc5ba807700ea144450f836b1f5a1b341278251182258041c3874f23812dd67248f7924312d062968fa888af009422b807700ea11bc3a784d8949b05dc6f84457947200dc5dc80708367265c4c38961005226ea012c063006e293473a80250d8e15ec2be81b1a9b233842158031005a4892012ca4d1cea018c01b81b1243206cc2f4802509ae0e0c60893790d9a05d426691b50d4d009673a93d3004a00440078031264106ce0318a4d0362486473a81b308ae51ec1c44457806e51ec60893790d9a53fc2668a550d4d06ce73a8063006e4f4c012801128fd06c65268e75006e526422b85e909ae0e0c60893790d9a05d435391b916ea06cc0d844d78bba176411186a688af115c1c4832b08de136222bc457149a018ca4c86671cea51ec01b8c1126f20d9c36694ff0d4e2dd40d991b90186135c15384111681526673a8063006e4f4c93d947f0bd24c8401893770d2e003a990d32120dd51fe1c4906f0d2e20e4a229481185e383427c8f86949b018c01b9499149a15ec2be85791f9e1444a74823f1a06536401892369f9f00dc2bc857d0af61b1c51c84d928fe536401883fd246d2936a588a4c9f7719d44c84fa99f7626c2526d49900c600dc51c8a4d1f9e17a47d486cb08de4de40ba86a7036646e415382d302ad05d62ed8175025255d49574fcf806e293451c949900c6115c60686cb08de0e241b3937929fe1a9c5ba91b909ae3f3c8d554ff8bc241bc0949574a9fb28e426c947f006200b41fe83b49ef3144496d8a1f0a2627c40dd8f78a933395c01b52f7a5ee310a7d4c6cd09b2136ca4c8c10949b293436592a10cbe0f54386959f09b929363668fa9149a53de330870c9caf09dc72b54d98afa15ec2ad80af10ee222400c883b109a19d46cb52578abe495aa67c98d13764e648254cff93e233faa4cc32b019251be2ee8b4b0bb1018e01b85e30ae2018c3998e7528de37c4a678177293151be01b80630e66533c73a85e30ae251bc8df807327a61a9aa6ac38306a62312a67c037286712b454752f988de005c93d947e958715c41c492f914d1018e01b85e30ae2018c03a80771be242e4561838525c210c4a1994b1246e28e41ae949925b637f2a19c571214605aca194ac38ae252c456150b9886e10cc2ec4ac3947213642378ccb158537c62ed843b0bb9018e01b85e30ae237c4a6a80630bc615c485c8a1f03ee3eb41a98c110d9942e67e580c315ce16a485c870c80c73e7432c911b299e1c0445280630c6153562b890a3299e3f2c06480c328ce2b9c0b385a9102651faa67c6591fa216a485cc35d25b537c601b85e30ae237c4a678d8b2171533e01b8571296352c450f50b98ae228e47e580c315ce16ac2d490b9286e4be666585dc9f9713746d183ff1f95362e32c911b1b1616a26f8c0370bc615c497c90a31472533c6f886652171533e1c4802f0bb9532643f88af190a34144ad54c785ea0bcc57e4cab84ee32aaa62c5650c1952fe1e8841082cf01cc03b941f0296059aa59c9c1137244b44af54b19f5a3032a57c5750aee01baa54c5750aee01c2a4cc38106a601c25aac25116a9524e0d282269bdb37b438b477d8efa26eaa45c859159631fa5bac1b316ea136aa38c0171e6d06ce51c81bd036637c403753bd84923034594857501964ef481f546f9cea500459454538ae606ec8688630a80b092413b909500ce09ba9dec3e1226e4ef29fec1f70b52100c02e4b29902609246068575165107de2d681f70b514f4e9e280c91cea567403653c580e601d414f53bd80b20b7a75fd40b1d7d371603a8dc4a75f016402b866ea71f23c449e8a14a6e723a449a8a14a66f103c336509da13a2702409c57710254c9ea5482aca61f26549b989b912be2614980c6c300514bde52c88bca03b093c80e440587720edc202823e9fb325a47ec898a8f1f1e3c0a352c5934e25ec85e89aaa553258c8f1894ca547013c0cf529b84ee456292fc9af16b226aa90ac1c7055502a607b80a8a3db09dc6ef4e6189c2398426d51eb938e4d044af51c99356583c72c8556965b269c4da897d021a113c59651c189b210fc2888454a35b) (ReplayFast.packedGroup 6 0x30ea8e0c6731bb1458e2b98fe0940b11a487592ad140943b639780eb03423d3421b84e119a237fa0d0d2a3169606825bcc469095240dc1af8fe10a1642a411f83b0844b08945bc819d21da35e462891ed04ee1b9c075853b0a7a30bc04491f9220a3832876d0ed04492fe664e855696f308946288bf908d208946288d7916f21cac3948f4d0a4614f433891f9185e02248009481057208dc901873f26be1f5c54390d728892de662882f922c61c9c07586990dce00341328b791bfd458e17c82e10a761c948fc8c2f2902400478482430faa245416085731c193c361bb844f1e1943b66ad8bf98c1e2fe47a68afc97f3356c3078bf922c61c9a5fcc699298d217683c862f20f20f2c3194225844a14ec39582f1044a14ec5fc84690e4e10dc26c84e10166138c395867105c203ac37286e7095209dc8e090ed12be26144d794a710ba478a876d0ed27d9089611286a50e4e1ca429e8011001a003ca40884f15fa0b846bc91f9185e0ae431c8bb3240a2e8a9d6c469093e545405283332c254576a4a896c9d770f2c0254225a2ba11a475d86cd00e619c41128b4b0432087c9d6800704925074139806f05b209dc8e0947b2816199ca59815317460ae40fd88af11363afc9568d8101324f0c19b908ea8f70d6479b86e32651519e70282aa9d7701cc1128b4b2769001e234850d0e12001c75d53ada75a40aa0cec4a90339505e2349563211d4eb63649286a6f327d4901894ea65f14ec5974a878bde2a1a968c667009548ae34b922aa4671a54aeb5225871251ba90aca691e6e054402d8362a3d705c463051c1929a25bc91a8972a2cf42e4195946e94b717ac0b88277225e177452d82728efb11bc1ee8dfe8b8f18d42d4940a899700c4017806f1f5a177c2bc86a686d7138426c80ef026106c601b802506d601d429e82f50192183c6f587310996093c0d882a88997032417a853d00e601d4265846f09b606c4396921486d7009401b824905e234ec2e3801501961df45aa82a90a7648cc57e87311ab60daa69dc2f11771171e01282f1049200dc69d85c70a762bf498486df25cd34ee01280371a7614ec57e869f00de05e42bd85daa2c714ec57e511f92be261495c89ae924f005c00783890d3e249a85bc95112ee4ae44c650738c6e42f4895885282eb15f4127800f281a1a7c0ba4fff82de3cda789c69f00de0e0c73345c7806e17a42f1877d004a3954789857b0b8e02bc00c80711076213460e8347185e11749d68d6c9e271df401b80251caa3c4c008948100d620e470694450ce21a4c7e7c84f1b2f157c6cb4f13804a00dc34e943100e2279460e8ce08efb00dc0128e55002611c40658a39001a138434e83db079a30743be4e5585e6447a729d5571315360e4af8d83130934ee0128037102a156c363857b0af215c40578889006200bc016801900de01c470685df0ce2365c42694fd08b20ed4203823e902b3eb415191b5223e0042151c69d070e1762012c037004a34ec2bd857d0af20a8c06481011c9d13460bc85de86d7018c72a90b6854700dc69d857106d617a4a6c8025284a40a469d86c9006e15e42f4857129b2032c2be8025284a064417084e30b960a8c50f82d309a238a49e48814885f293c81f436b804a3c4c01b8d3b0ae215e42be857b0d921b1c2ad80251ca601dc217843d00e2032c814819109c611641b54e539ca6019c7e785de9ca7394c95785df00de086c5aa4e53a60e087c5aa806e9c9f01cc03682510321339667287129c0f113c64641b3aa6a06ca6ddc439087a176269dcd3b004a00dc60686cb08de134c6dd8e0700e60404157959d02521a9c8b34e07801e06f415791b5044a17a4a0b4dbb981a11c42378e07004906460c882ae842b086410a85da9b47086c10f85da9a77009401b940f181a05dca184d03a3d626e267fcbd9132d2d0633a898096373e2c4dd4ac1921a0f744854a178196340c51c437986f228420d8ce551b46018e02c8e52804b00dc031807703621b1c2bd857d0af201c40658a3909c21004012877d8e5a14840e380f909a1009603181b10d8e00dc2be857b00e2032c2708433086e0ff42b88a3908b2100427185790d92156c03b802525b61344714881506d6172c9e4436b85c2177c0b88097246e393c04c877d1c9e1174727847d1022205c5578a3514c20dac7c5834722de18dc560436b942e2042151d40b22c62c6c37888a9155e1c545a0871683630dac0d88063004a0b8401b817708ae37c42f585e30bd20a8c22d8cff2816458c7278b1b1a763ffc99784f91b753ffe37888af11523624557847b068e298267fc69514c90a8e12784d909c21cb41518d6086d700940d88037049e1b3403181771be2115c1508297099a4f2438442a189ba093c2888a1f25b606de0db82ac83630094031943119fe1b347ff807080c700dc15080630d8e15e40d8836b0196340eae48d0280c7009474d80629823224c4b04063806e3044031907308de11c49bc5073806e3044031802520e603241769466a0e7009460880630542136c3968e552389018e150907308de11c40368062a0e700dc2f485e30542009483980c901960a8ca3f927b24322832839c0370bd2178c15084e109b610041ee852101ee4b34036947e98230a840128037236a41cc26b8c111b8b11bc2388fac9823032401b8dc509c20cac60850738192)) (q (ReplayFast.packedGroup 6 0x2442307c365249e4184a584265a0f25264a79857b06d64cac366872b04ce1b7c2ee4225a0f211a40458629181a15ec92794f30a1614ec29e903f00de2bf20e6c277011608940e686e1265e244413285230a7a2de2132c08b12224cbc23492410e56016c02b95a4839b11a4045862902a6480424b849d2652142c7fd824d039a14ec29e800d05ee46020e6c01508d2398403b81cd047a199c9ff422581160bc412482250dc24cbc307891115f908962349201092e4ca444a8e7483ab11a40458629007607542b885e320563eb4373835904ca3cda0eac46901164f8c31481d520f21254112848f09b240d4a1a8bbf286e1b9ca3787231e050896375906d25a1075604593e300760754112853b0a7a2efc37387230e3e55840bc8feb29412efe29e853b0a4617ac36e891116f35204800944525723832488c2f725cd0896234808b0c52430411286e70e62199c11d823d05b21314920462984964e7a262c1cd28710b0661b86b30d6a2d34690906512a908ee0b8819e844b022c2f586dd265e1cac6bc87272656364c17c9599001a36ca0eac08b08d21bac994824d2056172c138408b844a1cc423481d509524bec04584c504760b0436f92fd0c521dd44f78f4d07b6138c1708b290a76138405989109653257c4dc8ec512e528160a182b304864bfa488c2c90dea22a445a87c30ea64fb418388ad821a25a23bad13b080918a616092fd044a1b7c0ea808b25f611a4262901f02a612a49948629076e005474142c1844a1cc40ea808b08d24bec262901f047612a437582c10a7614f439195610eea0d44025806f0c6a40ac2ad861d2b02138c488804b0c6a0b2447588af116a36043a981e70efb269c5a6873e8eeb4124994408b895222b42f7835f25fa022c5bc44c583aa4bec25482250e6211a4a0584c5066e0d443ba84950936138c3be89119382257c4dc922d12e51df66ce89dd1d7d1dd61788c0d0492564a262c77303aa12a42349328858303ac5178c0d1ace04b490841d5844a1cc423481d5138226141bb82c11fe2407c4b984c50ae640ac159888b1b060d64afa82770ee913160ea82250e620b047f88973130a27041bb84c504ee1dd461f44c58566360a160c2250e6207544d78985089e27041bb89c7294e1314a8886730aca2184a058337228e21fc01991e312be17c413b82658eea4de20eac2250e6211a40ea823b203e1df42b986cd20560b0413b86df04ca51ec79b8f4d00de4ce4463883311120cdcae3844f046e339c7b642c18efa00ec0ea8573205611a480f82250e6208ec50282c10e461c7c4e889108583089423485730d9a0904815901f0e6208ec723833706b224444638833105e22241708721089e3db416087f2940b08942f8877526f20d64037802f033d1df623481d5203e0894398823b165209dc370815305b21df429d853d0e3e240cac084e3255a142c48286c90afe493c6d9849d001a02645df8635113623ac4b58d8712991df6112873108d2407c13b81530dc208ec5028629066e53cc83c80151cd2246493d84e10efa090433884e30166073c30082c90dea22bc4548d810f761f0c12d8e1b292a513c95b82e3034a045c0e991b10f5a18d43c892031aae051a314ca0508d20894398823b05b212749948ffb20561384311861d0c521cbc0fd82f704792ca60ea8469203e0894398823b165214ec38f8775071a350448c90ec9a8323148764b29844a11a439881d504762ca4375901f1a8230fc9208057287643b6a218db3906620ec48a882e987f0894234873104762ca43758c3f1a8311a4a79848f24f530fe11284690e6208ec594803b2482016c02b845528760e2ca688c3f21da4ce41374c3f85f20bdc9514b298bf61dd4075423b85e2356c80e8f4d187d075623481d5279e0894594823b0a7614f43918d410dba1b843ba95611b6640ac79b835900dd36ce11281d504762ca46a086e10eea11a49e7947c9a830b2423493cf1a8209dc9de849506b2126c2719449116222d46a187531dba484c2ad8565205621226a0c2c908d21bac6a093bc8477089423481d5279e2ca401d80eb1b661b8411d924126f251f40fb423b83aa2ca46d98469066e0d64247935d274a13649a982e1077a1b342ad91330c7226f44d5896f1302396411d83770fe60e6a9bcd241029e068c0f985b0a48311a4920513393d222c445a8adf10da1d4c899860b1cf219c493b93d89b6703ac1648469279e1bac13b8db32056156c9de84950936138ca2488b1116a350c3a98edd242718e490989a912fe113ca3f5213a42619cc9bc8954a77b125c24e84e3013251248db88af048621849f34db3940a015c02d846926520d64a4d4b29844a1cc423482f104922ca40658e75146e14ec44a93bc96530bc459441d5844a1cc46d9827703aa4f8e1788afa83ab08943988db304ee1dd4a0589e915be07541de93e311da24e44d4897f021a3cea9f1c9e9116221b456f8e79226723c449e89ab1302583c79d41d588d21364270850f19a207549f180cc8eeb14ec29e87749b67502c75f89e9115e22c48998d4312aa253c4ac8db312b552c629d853d00213fc62348d5b203a3fc49c18c2ea9330c8ca79547f90a625629c1c46927053afe1648ebea78721f464253838a761a641ed94dd09c215fca8f5205801a00440164ff180ea4e0a79dc44f108221f47f885591e76) (ReplayFast.packedGroup 6 0x33ea0f9c2250a760e340f982a5098e12ac286853d10923aec00642a5811611a4152913a98db0afc4e04849909e2224426884918da222a560c9c5139618e456042a583e60894045846910264f4419b8f5906b240fc4278889109a35a442441f38a46022c6c181f30a7a08940458a17066e4d741aa82a499a3372486f42a59b3a0a921aaccd1180e4bd473b41f38116148c6c1808b044a0d540f986c91a82285c19b83290b0606f415382b11ac65444ac786d111322b7ca134d63811608941aa81f30d92350450b83290b0606f4153812d249e016c29e853b22621c7c6fd94f9021d350629e853b2962003c2c149d1938a26dc31b8ac083e7022c11283551b3a07cc338871f142e0cdc482940b15821b4444c889f1632350c2c68c37136649944be4905a2621c221aac53d0a764984179940d1b4a02240068c0b288907ce04582251b3a1ca4482833703e60a96a058ac10da2226444f8b1914824eea0f9c729120a4d740618f59207e0cdc045822508d21b347f58f63054a52c41aa86350cd607cc113815913a22b064c189c5135a35244df49d19b3a1b4444c889f163229042c689b3142626d2482c08b0e6e022c14f42259ac62b044828daf1ac608944828deb24d61a4c2bc846913de570c1c485a10bb124166b1846914561a4c2bc82250a7614f44828d4113a20e2483785a1011e423a560cd63044a11a45608deb24d653cc6f595c31b5f1a4c393808b1ce92b0629d853d124e358c2bc8693120a3fc4112808b08d236bc1c49049002a0f7481c8ac09b5f3d24a374d63a42236cc2b884690d9a36bc723822524261364270850f255a358c0fb83592671484e2b890b91ae616a414893fca42336cc2b88daf1c8e022c234850d09b24f4485c8d72a3631cbc17b8171255e10cc2ef5181811611a4ac650658af615f40364daf9c8e089404584691b6615c42f386cd0482168483284e3255a14340e791810ce236bc31a85af026a46c44e28639139546c63688899113e228456f8b1d1a863424a2488f9128a26bc4c289c712be32fc227902104be096c29586bb01c63c6a6d7d1b10da236ba8c0c08b108d41966d985a108d215c43668e47044a136c04994c3211e02f405245a18b42012a6d9c08b20ca138c286940b230219c46d986d12363226444f8adf1a861bc44d78c3d130946060458e4720ca143442351778d3e211a8a3c9c7127e26e2832c4691c8e136483c808b17a5391e04585231c8e35048a38d8389c614348324b798d3e05bc2ed8b790bbd350629d853d124e15c46c183591a81451e045822508d244ee50b84952825426e5d189689c8f022c2918e4709c61434112913b130627144d689cb197e18e484d513b85fe3afa832d40b20ca260c4d6916113954196368889915be1bc475fc9af164a2612723c08b0a7614f449384691d7e52c4a409445001a213c22790651c8e3fc2832c08b1b4a14ec29e86710e3e41847069357185e18e469f50618c6e34fa75fc22501163afc2b884b127553afe34f853b0a7a022c23490650d9a3afc1c4906120dd3afe2348ebea0cb0894832808b0a7611a42ff86672946012c1c4832b0ed144ce99d89caa1db513c4b950658a7614f44938225011611a43669049294617fc75f800920c3023c0499416a09311a48bb8323065654548bc4ff18a7614f403549e58af627940084ebb85e656ec0374e479d762f4a112c2251c8d3fae1278008844b11a41128ec58ae2303275fc35917a5089629d8225011617fc75f943d00963aec74494a329613afe29e853b15fa022c23482f325ce2f4c73ac50d0e6d381e2b883591026381c3664225844a391a151c57b0545391e72a8a2f05e2092434e938915f924ae7068d9b185e24ac52f4e0784a23eb26d9d40b1b5f260c4d68e071395361e16490049b0714f429d857103ee16b46a0946f02a252c4533816f2695089629e853b15fa1a7c0bc82250bb5285e04593d0853f12c490041cd936e25f459289a68117073404585e908d223ec14f85790d2636bc515429f8116073447d85e9053e285c34e92b304d21cba50bc29f039a022c23485e911f6285c1a88e611b06031c860800c9b0712a423485e90c52361a14fc1cd011611a425485e90dca1cc414f88fb0a7614f438f92af142e0d446c1806f0afa4e7c09585da9b0712a423485e911f64d0c50b84950936138c19b852320564bec2ad940b1b06257c4e389b912e62ae64718ab91a41360ea2488af116a36043a98d83057236cc11b830d13ba04344d34db392aa04347904d8392d6386c2c94a17895211a424b850b047e4bf41dd429f839a12a404585e908d24e4414f8d83142e1a745174a1788d2285c6c3cd8706a200b401884049b0f11a424b850b24a608fc1c183b09b070a7c234808b2722073425485e90dca14ec29e87230e3e4abc7898251019622549ae8496853f022c2348a2b0d2615e480e8d5b04a24e0c48694b1053d350629d853d2449339e0b785de98cb042c1834c3f821a2b7c79d4bbf8656399a5bcc57b0711183e2a9854f04cb042c82942258bbe15ec8bb41d5a992360463282c0839b022c2348629039a15e43498a2b2056303448683dd1d16229c62892ad0e6224643b441cd88d2022c31481d504ee07342b885e3205651ec7d641cd83aa022c23481cd20f20894132853b0a7a50dc30780590a16491cac094e70dc2))) (q (q (ReplayFast.packedGroup 6 0x28c46d2492b8abe2d5481f8251019606941de82a90c260ac443688b118490dae0458da505e611a48bc8d4509be292c5bf870d06d63812112c251266107ce29e853b020e0e440458475096607cc338871f044a39dca589481001a003c706884f20c224aca52844704271d2c53582129cef07cc34f81070e3e1c9433891731ced33ee26492ad19f63aea8b9c2250a460e4423a84b3270e460273bc1f3043e1a7c083871f044a1c943388523072211d42598e7716aa460273bc1f30d3e3674083871f044a39dc19b8ad328162c6456f858d22e64faa73bc1f30d3e041c38f82250ce2148c1c88475096639dc8c0cd9d141e1b44a0a8899113e0fd456f8a411b6616ec188834b0fc61ff48a5841d0425452e4348adf2816182ca9191469cef07cc10f87250cd7423c7fd9466844b14343828709044a07e433541f383e61434a0584e30a461b4444c8adf0de24e5273ace0d17ba30ba5d3ca7b174d283ea0586d111322b7c37889730486283a57fca7b20511fae04582f31cea1ca20f9c53d0a76148c083839108d211d40f98e7729625204006800f23f2383442787d10c6e157c3688899112e228458c886916de34242c6833720ba44c41a587e30fd6423ca8a83bd0c26182c73c81ab0cee30c457f513b8abe52e4a4f4e8386563a0a898c3f507de153a876c5ed02de3c4c2be85daa1bf0bdc9965039a93e25ca67bc9c70abe26e2507cd9d138e26bc67b844d141d36ce6d989c0a0530e0c19a4e7783e639dc814935d012640e2824c55b0d9940e604582f704de4cb413c502981160054009853b08d2423ca8a808f07c2100c5e68f9718ad283ea0586d1282a2264450802315be201c684831528460d2c3f187e7141e5124a13909b09fe0b3c3b04a0fa73a283c4dc4f978e6e244273bc1f30a7a041c2348f97066e0d4424a935d00de126c73b8c07074a37249c0870d1f873674a0a4f978116423c6c180f51b921c3417b952c9e9317e401c83b49ac701641ad8d8283e714f429d81f315f933de4e089b90ce6418253dc57b0afa01ba518c2f32a5907ce0f982f3011654b20f9c1f305e6041c38692db05a60b541ad8a7b06d70944116d33116a907ce3338dc905e614f429d810703e608941f092db207e06f4037422588d20d6c2018d4509bd07ce00a835114f635145254107811608b45188225020e03ac0f9846906d601cc67b85731ac6143c95690d1029a07dc2d58359029e220c0bd807a9ac749ec26c84db07aa02f4063805d21a205344414cf7811608b44c189ad089e041c4db8cf709c614344e586491ac6323267bc10723010dae518836b044a022c1168a31020e03ac0f98d9b0d3633da75fcb1d14f1391e9e7806e9bf7258c691896a9b6725b4a9c89b29b0f15cc0fb4d638ce2211a637c69907b629949c14201889e07748f0855d26ca3da42dd820117c20dd439d4c0b9a46269a1b5c10703e6089423489ef07b60dac28595e0845b022c0838a31045a1cdc368889915be302c2348c6f1782138c26d80fd0e5531be0838a31045a022c39b8c6f03e5302e11281071ac628c411681f31b0e1a640758469001a47e46178dff0dae4654311889926be2b7c58e8c0a9b0f28c4116808b020e211a116c225020e03ac0f984690a1a136c26c822d07aa02f4a9d80c700ba27c40a690791b0702948474a3183e6041c8fb8d691ac628c434c8cf09463022c0f9810723ee35a439b8a309ad31434330936e9ac7022c112810703e6356c075869b00e633de423822d88d21434116927b29e60d848ec911a969f159c8a54ac18cfa4592536c6c30519240e6ad8afc853f557c4b641078116089429181f3020e260c6d289ad137e0ddc227890307360cdc14f8a178e6e3142481c44f0fee21145ff41078116240c39b82250a7a14ec29181f314da2b04368889915be041c50b84e31d7e2c947e141078116240c11281f30a7614f439b8a6d0da2227c3fb8899163a2b7c19b957d18a22d3ca588bd12bb218d409a8573020d2b06628944494db14f429d85231ab629b4a589481001a51140448c2f104a1f441bb86d700f2361c592889f112e039427e8a4116de429425390430cfa1afc560490383e611a4286890326ae1c1438489f101da03d426f907922f1240e0f98bd30a1a022c67b83d50962480483689030ae63f442d08d4181ea291267bc50d096256025e9c71f0e46143429e84691ab640a480e94b100121b349508d6f0cbe18bc92884de976f159436888990c725742560d28f22c91d3e5db945a83e7089404581f3158207cc112808b130626fc4e289ad089e143423483771b7e2194545839b066e2f4a0f9c22503e61d3c28695f683e7022c3a7850d0e6e0bc40f9872a98172e8c67b8a7894af3e5c876414d8aee05342d5474f88d207cc26c808b0e9e285ca9488468e9f022c3a793d1092a12c48364a4595ce017438681f50b551d3e0f9808b148a11a426d84d9044a28e406180c90e9e3fac52b8c0b052e1b3438683cb17a5302e3a782a725b60f340449445001e302a52bc29d14ae1c32522c08b08d207cc26c80771ae62f4a424c6d1113e1fdca1488a11a12350c44c8b191b3a23b44bf89bd135226cc2278637164a408c83086bd037e19dc8a442a58da229146ab41bd849e003c0de940d054d07ce0458225054a138c28681f328362b020f9c2a509924ab429d81f3281a) (ReplayFast.packedGroup 6 0x7ce0de829f08d2423ca8a83dd03e615cc366808f1c8d07ce0de869b03e60a7c234908f2a2a3a0c1fe83dd020e022c0da853d0a763d241d4808f21bd0ea6234908f1ff6360c1d4806e83e706f42bc86931fe20a7c29e81f28753015c528951a83e706f43498579020e022c2348497211e28ac0f99515011e0f7403790ed0256245a14fc53d0a76240c0de41b58a7a14ec0de8107011611a4286920122f2087ca8a83dd053e06d42b9960b01ea3f420dace8307fa3d2480f83a90d9a188c30e870d0e0a03d470282d70e4606d400643a9811e002214fca2b0af21a4c047800900d641bc1d48ba6843f2f4c7ce41bd843e041c045829f066e0d7c3b989c5136e157c31b81bd15ba51da3a7d33904e906f6045821f0ee625c44d6829f037a11a428684db09b202cca9482b324ee1d3a3b9c107053e0d7c10f81bd011611a43df8a0f108e1dccaff95291bfd283e507850f0f7e041c14f835b06a2087c0de808b08d245dc423869d18be3984a4880c71772526a507c21f0f7e041c14f835f066e3f0c23481bd09b20a7c6b98433020e1efca94835f0cce012c19b821f0bb2156ca0a47bf853e11a40de850d020e087c26d80b306be0cdc04593a505c21b5c9f882ff91321f14a27429f843e06f4083808b053e572c956850d0d4603ac0fb855b05fe26fc47a8941138a272c4b894770ce60afc4578a5d10c206a40d5924285ff06f4083829f2b96142c956821f0d4603ac0fb85770a1e11a42ba949b01161434271884721aa02cc98682e105fe295a351c5e50ae207da14fc21f020e0e44045847509661a8c271850d28161efc4e289b7139625c4a3b82bf116221b450789bf0ce639e48e08415053d283e04587bf0d4614340de91770fd7211c34e94728f7f1efc351850d09c6087c0de81070722022c23a84b3108e19c46ce8a0f0da2505444c914b126629ac3a547bf837a11a43df84e1077a1a8c286808b09c6211c3388ad328162b7c43486f1228d1efe04586a30a1a06f48bb87bf018e003439b8b2e8f7f1a8c2678107037a087c2348dff20ca1b3481493388d4706f4ae5466babfe03f4397436b80b20f4403680cc862f0bcca46429f8abe34144ee88b110da084c52f421f843e14340de808b05230bc49864265834a184210fc469037a136c06184d91472360ca948a2e837b022c10f829f12e236940fe89ad11ea06f4291829109c64ab428681cf1396415c1328f208523022c4e2810706be14ec234908f2a2a0ef4148801507c2100c3f5888f139651dc4df8639116221b473c429188d2041c1af908f2a2a0ef404589c51b4a14ec6b193ad052238141f093570e1a0cac391871f0c6a402436689bf0f7e19cc73c816d10d24f0c4ae429f8116087c6d282f3020e06f41af8469053e2254128866a853f022c10f8da505e6041c0de835f062e086c351836a843f087c95681cf098e143427181bd0a7a14ec291829f15e200340fe86d11132228456f8d09289223e430789ae95e314f429d810708d22bc4a58800f185e213cae386391c692bc61af94af03ee17943688899113e2b7c5209449138238fc1b693cf095601ba14fc29f043d19ae99484c7255a041c1af82f3295e33ec0fb83a909550a7e1789386843f06f4083835f211e11a47fd84df077a19ac578821f053d2c8e636896c852311a41af908f1ff6137c6c18d63275a015c14883e1168616bc00b8a318be6054214fd569053e2edc518421f837a11a4083835f211e3fec26f8b230cd6022c39b821e964714f429d8107296200346b183e0843f041c1af82f3062e087c3944af18bca484a335c469037a041c1af908f1ff6137c29e853b01164d5c391871f0cd607cc3f583e10aea1b3414f8a3129621efc339856502b22bc436d4a31aabe25ba3f5c66317991efe234835f211e3fec26f86c9011e582c6b1805707c2005c0e58273044e09e40cac199032a16b20f9c5e5173e442c09081f28cd706f49ab8723020e0d7c84784691ff614f429d88130cd652c40068feb032119ae08381bd26ae1c8c1af8317043619ac351c25104e919ae0de836b820e0d7c8478ffb1c0a28da18bcb550cd507ce2f2857122163ffc97041bd811607cc4e289b70abe0c5c19b81bd09c61434a4441bd862e3d64083835b06a20cdc04581f3136e271431b855f135a23d4259935d037a25c4121836b137e163488e8673195e214458c846506fa219c43e8e79298a3da484383c686d7022c0f989c5062e0cdc083835106b63d649ae81bd016636941b5913305c254ba1b5c08b1b4a1a7c08393c1074a0eb426841bd936e14f429d903f0186220c02e81bd05624b6c0fa89cb28ae1a8a18bc08b03e626dc4e2855f135a3694083839108ea0dac271850d13962f2445788b1115236044308d430f7e25c47cb83168f7f131c0458da508d20bcc3f5889519f619c434f86c9066a2c8c4df436b811607cc4db89c50c6e157c4d68da5020e0e4423a836b12e21efc4e59477115e22c44548d8110c2350c690895d062e1a7c5184317857e26dc31b855f11ea26fc351858f0ce6421418b834b22761f8a518c08b1b4a041c2f6816f1257176c36482f704e91efe04589c512e2090c291846922f20264a8a83bd0566043412e87bd0f7e2c744368d090faa182c2ab86af06190dae04581f3138a26dc31b8da505e60dac4e5892b1462087c3354a318116)) (q (ReplayFast.packedGroup 6 0x226458c8c1b112e2dbc44f8a4110d22af411c8f8111cd08e622e8c1b068219044d48a53150a16fc83089fb08a107364c5898d131e45ec339929082eb059c01785230d3e05d40e689c512e2264c121829b047226da14dc45d0d3e157c8638c0912ba0db426841cd82ea1a7c0b3802f039a08e60bc910a844b157ca4f41cd8a461b444508d0928461a7c0e684930da2225c5b78899163a2af40fe822511e226d44b78bef08ba3e04825813d028a3adc5f0875f06f22782112c6d1112e2dbc0fe829b113e350c44c8b1d044a23a44b58957233a3cc4ae290530cee3532112c8991632225c2af92cb1a423ff470d41cd8da222846848899163207f446e898b1322263411c86430c1d05d634f8167005e148c17987290e6e10440ba81cd138a26b44db8993044a26dc31b802f1326250447a82f30d3e0e444ae90ed019609445aa903f264e06941de82b114b204343eb884310d6155c18686af0c2108966908143046e214442d8b6f0f4e060c0ac845d094e0db49da85e082eb0bcc1b3853d0a7617940ba8f1304a2329a0e6c2f30d3e1ca439b8167039a0892268c5ed19cd0736017852304721b4444b8b6f05e61a7c29e853b039a05d47898b55043641342ef41cd805e148c11c957b05e60d9c34f8337039a53ea249c89716de226458c8199053711742f6816f094e0db42ef42398da2225c5b7889916320e4446e8991131a157c8bd81bf259604f482e87b8844b00bc29186d1112e2dbc179869f0e521cdc20881670a7a14ec11c81751e262d5481f81a51b46086c1de855b0bbe0db482588a11a122264434898b132208942a7423982ce1a7c17987290e6e00bca718337039a0d9ca7d42258c261aac30a41cd86ce1b24128824f00de0e0c57f85e109aa0f4410d92db055506664d589a71a4225520b3c02f0a46059c0cc8149230a1b4444f889714822dbc62282b3048643ec2874199805e148c0cc84e3039a3e5c50f82250ae21a7c76642258ae2199434f85a10bce16bc0fa88a503de3ee43918238839b089436894e31132228458c8d09043e508c2a78e590f460734249855f0535124e31b81cc85371b4444c8abd039a124c62c4225930627144d689b7132632fc2cc90bc83333e5c29d853d124e507c34f8167044a066439182210992179c2b88fb9269a1b3414d83890656137a264c70919a21c12112c69f0a7614f44938b79044a15c42ec94371e6d089629d853d124e507c34f8167044a1b342bd838909a1089629d853d124e507c34f81790449066629d853d124e1a7c0b381990b42179c2b8960b00ae072c087823982f2089a0ccc53b0a7a249ca0f869f02ce17fc0b78225033205bc3668a7b0af61c346db83e109be030416b823926f506662ff816f0d3e066411381ed039506662ff81992611089636485e107120cac00a84df121e301c97a41678a7a14ec179816703e72d2c3a8416785e60d9c29d87290e6e10440b381f3044a0054065825116aa40fc1f09563080651e42d890df1149089617987290e6e10441b382251819104650f84c914950d9e36584d314aa507a112c1f305e61ca439b8e87005e148c36494af13a21b4444c889f112e228458c87f714822dbc684821f28523114ad788490a1e463c11292db0dfe0d9c8d594bf09aa2954037436786520d9a112c70d0c6a4b3a0f9c16705e614ec0f9801516aa0e2410d85de83e7059c53d8ecc82cf0bcca96853d0a7607cc493824f0bee17f40b38a4883e70bcc74381f300964b7420894bf09aa01bc11293628a1f25dc6df898e874f26a44c58aa912f50a7e3d18bfe843f4b144c541f385e61ca437f81f3019638e20f9c2f30e521bfca0f91ef15ce17dc53d8c0c837b1d7c1718c9e836b05a413a417382e24aca083c1c70c3d022e17b8173049609d2017c1b5020e00bc0de808b08d207cc311884683e7022c0da8107053e06f20dac107005e004c0de84690a1a54ec72881398d363f12083c02f0a7614f400682f7049a022c09c802f0a7614f4006824d21bd033639f8968805f00bc0458107036a0d7c0f9821f06a20cdc0de8469203e565a017c107036a0d440de8469141e11a40f9850d09b606d4083835b06a206f404580cd018600ba066c05d1ad2033210fc10706b60d441af81bd08d236bc6f585790d2627bca0c91b521ba41ba0f9c08b037a06d419b810706be0d440f9821f074e11a4337901f00dd0e9e29e853b1ab61bec6d28089185e1924152421f8116041c0de81b506a211a410f802fa03e20bc444802f1106002413a82b305c2470a0f9c53d0a7615e4349906f1fe224341d38ba6836b245c0de81b503e611a43b9850f0c471a6400680c709c2188c8154773837a06d40f98daf255a1efc0758d8703e611a40de81b50f7e1dcc0458daf0a1e14342718903122e19c43ce836d118a283e80f806c8f3b283c36889b7139626fca60855d0f39283e44c889f15be29046d985bb0aba25ac57689b8922f022c0f9850d036a211a481ce751b351efe0de81b503e6143c2868c6f19e11dce03a83db1bfd143e0de850d01160a7e34d884683e7572c0dac1bd053e07cc26381b5255a143c2b98abb21a23dc434d8b48836b022c0da829f037a285c337c53d0a76369461791f926be465230ec05900ae242c33783dd2a9907ce14f81b50a7a14ec045846903e6369461791f92b8e55621d4c5f31e31) (q (ReplayFast.packedGroup 6 0x225c5b784b3039a2a1444c8abd15ee350c58c81fd0ce6284c86180650e921e6440185f712d618dc43c8aa702c507366ce845d0da2225ca4f896c839726fc22e81cd157a4fec0e54623a0421d5a30ecc851a9a18f4829460fa0a635320f9c2f300e601dc0f9860e8b6b117449e89ab0b6a26d2307c10f1f89166e2cd8599021e04e40178321132517de33986d11132227c4348a4119b6303c60281ab228516fe1fe93468b371664017898f1ab62644179899305371b4444f8a410535166608790c08a7b0ad43af453b8ae24ba2287c5e30ae251ba0b7c4af0809043e087853b0a7a05bca404507801a003cac442398ab64af20b7d4b10a7a14ec006800f15fa47e40178e8f1071043e087816f005e00dc11c801b0e6215e434d8d5b0a7a14ec0bc90090bb6178c2f486df071240ac98483dd279a1874a1094b5121d134e2bc85eb245508e601780370af21a6c29e853b044208748da891f0c6617a4746422d89f2134a0b7c10f142e043c017816f045a08e42b98d5b02921b4444f889716de228436482f70a1e148c684942315d6226455e853b2152437c13a81590b32463c283845d12da25ac4a6837b1d6e08dc46d81828b3317e4368889716de0e9c25780391829143e291904a847308b40b78239021e00bc2918d5b0292141e01786d111423424a118d5b0a0e1b4444c8abd15ee2aaa283c6d111322c74249d4691fb108e6087802f02de08b462888190a46356c0a486d111423424a118899157a2c649ea896911aa25b411c918f06f6022c283896b0aba29cc75b849321a5141e32c89db205620ba116c10f1ab600bc0b78149131e00bc0fe8d5b12ca1b4444c822d163a0ddc4bb892911ba2fbc09a9143027a04dc4c689510be6446a116c89716de227c52088991252237429190a5094e19f435f95950b8105be0878579005e356c291816f0e6e006c1109403123e18d41b6822d0da2264c4b889cb08ba129c15c8e110de508b644c8b8715be26545d1896482df08b40878d5b12e226b434d853b18a205e47e488190a0e26dc0b78ec712b905be08781790d363f241b68d5b12e200bc4c989ad02de41fc3f9416f8af248ac0b7934b0bda26dc6978982845b1b44116810f112e2dbc2bc869b0a46412c1b69008853f253470d9170845b1b4417b810f0af21a6c7668523005e043c00d8819114234244c5869b1ab614ec0bc8fc90a0e08b42f6829e8a0f196488589db071113564e289cb132626b42e48adf0399134e44c88a1157a331a268d4b71c590d9e15c8899112e2c3c56f87c516de370c5d186470c8a2f842688807094e091c1b344d18f021b0c61881ab1ee5131e44c889715be427426389ab12de475c4e344c78aca40e48ea949f12d1124e1228a0886cf0dec508427f970e1b5a11cc97127aa34d2116c99312ca26347808950821f043c116802f006e1a7c1b3422d805e043c0d880370a7a14ec11c89b5045a25bc13f877b12b508b64da802f036225bc01b853b045a256c13fc23704860acc0a1891525fe271c170873125cd08e6087802f006e14ec0d8827f047110468958c3a84ff1a7c291827f0bd205e4495427f845a09fc398891084ff10444be8963129e419c13f89848823502c2088493217a087c4dc844f2736415a249ca35163222c443e8ba324be30ec11b895e882325a44b5894d089e41ca11cc02f021e06c401b853d0a7626444b2869f04720d9e2f185711d9908e64c6855f0c6e08e44bb89110e6226543bd859a84730e445d78951045b17ac5bc422788ba1b4444c8abd15ee2084403417586e62fca0b3c9631ad62532087c02f02ea043c4e289ad02920bcc1b389bf005e264c291919d039a059c0e541cd90be0a6a0e5cb1915d1059e124822c821f08e40ba802f06421174aae84b30a46059c1c881cd0da2226444f889711422af456f8a4116de342457b904b2846043c0cacaab12dd043e1b6845d005e14f429d84110aca284ca4f815916b20bdc13982750116500481c86c9048209344178353066a131cb0580570396043c113871f1f720ac4a03410f832a043a208caab12d90c868538964847300bc29186d111320bcc1b384b302ce0e440ba81cd04720c841bcc55b18190c86017899105e60d9c8698241045b1b3411694ae847300bc0ba84b30a46059c1c881cd06421b4444f8a4111320bcc22e83790822159419086d111322af47c0889716de148c8258af711423424a11889f1482350c43482f30a7a14ec208867314260dec0ac84d1148e1c7c24982450472284431d8f1489a31cdcada449386ce092436694af01964c9c04b82b126b11046368852311423424a1182f306ce0e443688899112e2dbc22e88a11a122af4283904b08ba07f44098a8106fe0c3c82e806f08fe032c12889de86f326a4a848565100e05641208274864300bc368889f14820bcc14d898e84731ad43068229292507360fe82390da222846849423112e2dbc44f8a4111322c7455e8b191b3a07344c888f1135626d44de896f17de3e041218320839b1b444508d092846225c44f8a411a8636740e683792b5625aa1bcc6d111322af458c92cb18361174aae93fb11cd08e60fe82f30da2225c5b78899157a2c6411c8991135626d44de8f8108ba412c539837d1d6e4e3a11cc6d111423424a11889f1482350c6ce81cd047226cc14dca1302b21d4211cd2cb0da2) (ReplayFast.packedGroup 6 0xbfc8d8943483971cdc4238b2f2b3106f60b3816f005e12cc46e8929131626544c889650396263c9eb8d5309fa13fc15c86d71c6a0d9c32381bd242d072e01781cd021e1cdc59782830e5505be0b3810f0521059e0b7802f039a059c0a4810f145e0bc41128431086e09244c981cb0b6a1b1c23b82a10186133457391ab0b4257ec2d541cb85e227140e589ac85070be441c416f805e059c14d85f7021e0734075816f06420a0c840896e850712cc017841305061b4444f8a410ce6303c6a185352186159444c8abd15ee3e04179863b22c90c86017816705360c82143d1a320a50a0e4c588e512d226ac529845d0da2159444c889f1146201c4348a410ea6091c5098c0f17ee00143ca8803180a06a414182871126058a0b7c6a50e5e0be46c9932b001a4814018884f24ca05bc42645f7821e07344d48645082600bc4c7845d12da03ac3688899113e225c4518d430ea62c744de88ed04861dcc84182e30bed191635283d701110a6e0178167039a043c517875d0c8a19c4368889f1482303c6a190c311322af43528413086210dc124829b132223c47c082f30c6a1e742da84770542133438691ab25b60f941ae875713011e763688899157a3e0422e88f1113e290458c8d9d136a29cc75b91648537059c178829b0c891dee5118a128b6b1b342da84e08ebb1b4444f8a4104920bc451195088c8b07340878a2f0d4a104c338802f131e26a432289bc8d5f07a40e346458dae226455e8f81113e350c587893911da0bcc31d91490d762f642a389f88b6b032ca5442258d4a08946cd454b86fa191229ac2350c7a1ad2179d0c315ee1ad435991a12291089617a872e82cf14d40b3822484fb0acc12182e303523fb47fc422592e200bc81741958cf23c1a0b3c535005e059c4c888f1127a06544d54167805e089429a810f039a059c03a82f90d5e1cbc338827d05e61b5c45187530a9608dc7fc88ad0615152e91d894c85e71b5c44f8d4305e6353430e9081113e350c6428635046e2bac44c8abd0ae24f544b488d527f64aa482985e5041a16ac09a818285e725344aa88d1123a2aaa13ec6d711461d4c4508d09113e350c44c8b1d11ba262c4b289510b6a09f415982371e6235341719005061a414c2a58fd482cf1b5c451875305e6104c34e872f25c20b842cd85b50dae225c451875325d6227c6a18899157a1d7411b8ff91126468c57b8969058a059c954863b0cf228523aec94d21c223443b945b592ca3fe44a8459b82e24d2a112c02f0a6a043c0e686d71132227c58c8abd1a8608942cd82f90e5e19c42da90810dae227c6a1889910d224a44c58991131a1d748bd82e3127e41847b48313088e113ca5d45b592ca4f544b488d5124225bc4b586370c82418435a844727f64522112c02f0a6a043c34e872f05c216d43ae86d711461d4c975841311322c7455e8897044a1dec47889b517de467c09e824323be5824a36477b88261b5c4518753112e226455e845d15ee1dce975946d293e08bc2b5856d13c5089611289aa8ebb1b5c45187530df73c244c545b592ca25a44b785b512d5166e36b88970b3620e230ec63d04661ad213ec23705c20b8c13e872f061a19c4085861c85e715c4006800f00d6205433885e505e51abe2b885e721463f2c05e866f95ce2f3452246458a56412a2dac6d711461d4c96591dd11322c6431b91e90c824bac44b8b6f113e350c55e845d233e16d43af86791e2e27822dac63720c2488435a422592d2269c22e82248b370034008800f23f2383422e8225109d16660ed896e8a6b043c0e68a2f05e2092434e8afd01922ee40c844d5801a089a17fc57d02d637c2179c5711b3652040089445244a1b4422785e7113e353c800422d9316279c4d3422790725204008800f288a3f3c70641cd805e07342cc80368443138c23e421d85fe1b620f9c96512d225ac697896283b7258c85e896a839b00bc0e6859903b626fc0a48d5b05e613520edc10f027200bc08781cd0b3207cc25981db043a07f47e28671044e11743688899113e2af456f8d430a6a26acab9896f213e08b48428a95044114d64348adf0aca172431c90b51c2e14d44b44227938e089c4b9421d827208744578b0f1db1076e4c589950272076a110c52b271d07ce0e6810f03e508764d489c10b9226f20f9c2f32619076e4c8898f1252237436886390ce6226444f8adf10d2350c5208d0528d639e435a86b3181e13f427f81db082a1d720e6c599021e07cc07581cd043a01cc03b869b0ae61964700951b2a7a4c54819941f1641087601785990b3611740f98149039a16d408780eb03fa19143688899163a19bc1138d170b3601dc0878ab3066e35cc94f84e309b21b1c365941f23721cbc110821d0265089e368889f1482350c2b2867319b6430c113466f805e16640a486d1113e290408780eb27ce25bc5098cdb02b20db417b8fc500e601dc0178275280209346ff83fd2a523f8a322c0eb12da26f422e81fd0da2226444f8897163a350c2fbc93911da527c5f7855b0ad615b409a8bf70b56278431a84470cee1aca2dac02f0292043c07589690da2226458e85b51a2e446a2dac02f2aba05220e6c10f02721664017859b03e605240e685f708ba1b4444f8a411b3a225c5b78a8511322af457b8b1903fa16d22fbc59b08ba00bc2cc81f302921b4444f8a411b3a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4c0798b09053600bc01b8385043903ce017815b036207340878037018e072c2bc8deb05360be41ed8e492b9e48ca063c02f02b600dc06385e30ae20734079902b237e1a7411381f305f20892113c5710bc60214533850e81e7031c0ad80f3043b00bc01b85710bc60a8c6f88a692056332a079c02f02b600dc06385710bc6073407981f308de11c456141f3805e056c01b81cb018e178c9098571021e1364270872d266e02f47d5805c81e7004491240c783e6043c6d3815b005e00dc06385e9043a1c8407986c7044b2ee46e240f3843a1c8406381cb02b607cc0178037021e3384215807501e608947bd8e60844b0e0c8f5923681e74ce49928383246d031e0ad81f300ea00bc01b821d0e42031c365846f08e201b41c4817718d21b7c13640c7843a1c840ad81f300ea072c01781b1006e07340878ce101e6138c26d9035018e0756195838881e700bc0e5810f19c2056c0f98075036200dc0e681d5018e398427084db07a203cc29040c78cce031c05e8bb920ca0b64036833506d6017414485eb13da47aa0eac15b0ce200bc0e5940b006e175c139827703aa4c3a10ec1f3021e0f5a0f9c21d03e6056c01781b1006e07340878b2f0e4e004400786710506135436385e9236908760f981cb02b600bc01b81cd021e1c8410e85e9010a4abc363817319c210ac5ba421d805e056c0e681f30e4200dc10e86c70d9611bc238806b00e205dc9e48df0843b00bc0ad81cd03e61c840e58037021e33844f2821d09c6136411284571b2508760e5815b281600bc0d88227132a1e8c10e8c8c844f00bc0ad8037039a072c0878ce113ca10ac0d881f30e42089c5a982250506527421f8071079a133c7da85208507003473082831bfd0896333802f0362136c26c828300e20f34060805d044a0b641444225805e00dc2f58224851308f42624283801a0dac1f04227805e056c0d881cb044e00dc0e6810f19c227941c48433293a37fc141827714424c3a141c15b005e00dc13885d52055089e9ea896b12e636144b1421da8162374494898b132a26444c689772892157c33b88b115be27746a18f3b068a042c5fd41f382b600bc0d88037039a043c39786710d3a299c26a800d0022003c90285e91f5a16fc0f941cb821e056c398872b05f2072c017815b006e043c60e86930ce21cc459781b1039a0034027800f240a143c11385e90b7e17740f9c6c71bfd072e017815b021e1cc43958037183a0be4533416f819239820b3c97f23c625620adc1cd021e00bc0b3816f02b626b40a48deb0d2615e439381f307b63924ae98633090a17841b683851306211c1ed8633034a0b844b8802f1326072c37e8d2f27961fcc12182b3016654820f9c16702de043c017815b0292073414d41cb839626da0adc167021e056c0f98699108d07ce08781cd02ce00bc0ad816f261a49ac6c982f9272d06f65dd93b882b7059c0ad81bd0ae6196472541bd821e059c0b7815b0d321cbc01781f3043a104c14186d111322af457b8b1d021e1bb425981bd08261a6439782e10da2226455e88a30ea62bdc3e28b1d0966090c7c082b317de51b48ef92eb045e3e6c4f081170f0602e414441bd935224c44d381bd0aba05147af84230c96162ca6b929e85071b4444c8abd15ee117444f8a41163225a4490896d12d63adc5398f8117c2445c7cd8a110cfe303a10ec9650da2228c3a982e10df507ce017816702b61a64087816f07b61cbc39382e10af23924ae986330dfa460c9e58b5301660db41c286d1113e1fdc10e81f282b7059c087816f005e073414d80eb02b60a0c2b9865905b616a41ae8b910e4200bc14d857301d6446c09a82a10cb20b6c2d4835d066e1b4494f889909c62c747e88a4517a202f407881028543290c4b2428382ce05bc0ad8671021e073414d86d11132227c44b88a3157a350c5b787530542117457b828305c20be486191f929020224706854b1d6e3e048a4946c8507059c08781cd05361b4444c8abd05422bdc44f8a410fee05bc0ad867101d60c841b38283071e11dc266908112d5133699c8671098f288c6484477839a043c017800d009e003c706940104ea48146548dff0b7e231a141c6d1112e2dbc2a5889f1482303c22e88a11a12226458e927b0506138c50f836d289a073c2dd85c30aba3bb44b58e3717dd0d9e0b3810f039a1b4444f8a4102de056c3388899157a0a8457b832108ba269ca40855d192216ec0ac836d05061d3a190c10f039a0a6c4d4896d12722aaa150c02f02ce043c0e6829b0da2228c3a9889f1482350c44c8b1d02de056c338898b1072263c4c682f919223b7c7b481590b761d3c01789651252237493d84e3143e073c1598d2918064424652415b821e073414d80eb005e1cbc9358d9305f20e3c00680890da2227c3fb82a102b652040068839240a20ec2df8ca928890a866ff86c70c66229c8c1429b9bd61a4c2bc82f900d50a0e93d88c509c634e20adc57302b5072e32c95bf0b42056a0b7c167039a043c0b782f11e9a4f4c57e416f82ce073408782f104923d3471792a115fa287c1ea80c909b9059e0b3810f005e05bc0e582910291072e08781cd02ce1fac0b7c16f0da106f65f7896882df06f422e816f0396059c01784c6839706f40b381cd021e072c39b8b2f0e564cac17c850709f252020e5c167021e072a112c72f05f2) (ReplayFast.packedGroup 6 0x366c36d889716de0044007800d0b2e5114017892f231a5202287c5e70ae217721a2c02d1b361b44451875329020d14222931b0022003c0068f090a1d1a9657386650cb20b546fc4345888a4c6c0078011001a0d14287cafd105d0d16222931b0022003c0068079005a366c1a2888b05c2013c159827500124dc21a2c445263600bc497846302fa00b46cd8011001e0034368889915be2c74287882f17462f4403c81e1100e0d1471b80888a1f111457e931a899720943e88bc100f20b244f484f509e6096c0f08be0888b0044007804f001a111417082e50ea220ba222c00f001a00440f38897155e00c402784451882056c7e48adb011111166b281e6876727c438643458ab6003c008800d0062013c48f85dd02b6179c2af883a83cf00b43688d9a805b00b4a4041cd84ee148204dc4630a66347a016c00f00220034018802d068a51140e680890bd2026a0e6c345288a003c008800d006200b40e6809b813610120e6c1cd0137026c017892f001e00440068345288a12a400c84e519910736008800f001a0d14a2285ef107615742fa9001039a16cc04d802f099e079c4458731183a2e9439586a505c20ecc22284590916145c5778dbd1b8e4f741588237060a20bc3ea82430286334a222c7050e1218d41588bc4876700c401692530766197c203870483cf0044007800d107600c4016891b26be32346f189dc839b026c017892f068a5114267800f001a0044018802d0ce23074617891b03ce10142f785f510764d7c800855d1bde277445883371a8607341d941e7813600bc008800f001a246c497852508c60d14a2284a9195a006204dc345288a003c00680112636079c044867b001a003c0088345288a079c04d808883cf17a4265409ba63614b41a294450b661c4c45e8d8103ce218404d41e7801e00440068031005a1afc22e8463003220ac25484050bde20ec83881e72401026e60785b30a5a0d14a22800f001a004441287d1009e1c4c45e88bb117e36046c48d43088a143c41d8f69222e29cc76b882f212a28448008be10286026c2a5450f801e00440068031005a17bc20284a9003200dc92e892e888b51140078011001a00c401687d10aba15a470685ef080a12a441b8018868b0d140448445122e4c6a222c00f001a00441a28089089e133c017892f0a4a46344118b731a86210c2a784e31236222c3988c1d0e0a19c46514345801e0034008802d068a20cc2f5827725450d16007800d002200c4287883b068a4c6c017892f0a4a4ae21a2c035001e003400880310a1e20ec22788250fa214b447f844513de3db41a28bed117e23046a18d0903ba1aec8118f1a93df14b422787f10fee35c4557884510fe1c6c81181dd1ed21aec3af9222888b12643f884448b2f01c4037806d29020d7c2cb84e30a1a145449792530a4a12a46528d9a8b2f27bc363835f006201c4016849f13f208fc1da85971c0a1c324fcc059014927be1af89ef00b2016c33184d1146216ba4f7c9ef00e201b4037835f290200c4412802d0fa208fc92983b5095217942f98d9b0112010c800892f07be1b6c44f889714822dbc8af8a7f06f63bb4509815b0cb216bc8d58de493df01c4036806f06be520441287d109c614346de892f039e07dc35185250bde02246cd8b110db6210c44f88970212153c5208b6f089a457c8298be106f6058450849e780ae06ec934446588ca15ac40349e5932e13e44e749df8a5232b24e8cd010da1251e4d888ad0b711a1e1e186870c150b7600580f90afe0b72192c00b01f215fc2d782dd88160c9416e805c925724b40178948924f354446047b98f7232c22dcc237089e00d40868559108621143d08d711a8631241d085b923c1245e33d8e6f0a5a1afc68f4911a24e45aa29ec0570a3d0ade15b853c921b06c47514909939e14a44d14903a28218aa46dc17704e1231e5df88c521724932462c57d20ca29ec03892ae915b3a4c4e748898d8e11bc2388fad02d62a32441c45d131521de2968b351506412a427d535109b00bc42348499cfa273a423c45d1bb920e648480b09043273caa1871290331f8c3f4873b009210940ee4815a26e322c15441b7849e06da3f5d06d0a1a40423dfc64b25751ee63f88b6f23191e7611b87bd15d63a523b9c13504c51d760a18b0a8e9f1eec6c48997144a090c4ba8025134a49744d8437186e20dd44f1410989d6042237dc9a919de26c2333c98d133613944d34645920e268c4d784e5132917de22f85b589ca32b22a5cb1d222e098c50882c717c115061648d988a4317ac3734507a1720f8226ac38306a60ed2268c05d15ce3752267c541005e1512266c40f0a3513164df8a131389010e017804288ef117423e890709ca268a215c5710bca16a2211c46b08da21da1ebc7330dcd0f467518754879b117c4d2438984ee46f401b436b92ea0acc1218037132e289458e87d5021a3e1418682e1046e09cc0b8896086cf239c23f43358d9252aa190c12f0d92251c31684030c650a8e1648237239a0c12150cba312cd0a6e0178633025e3a2c8c1807700e64bc2144d5f326290a0e4cb8c931375089e8d08450844b1ec40d6421d8c7219042688e6c83e7350c0e6c44110a5072e178872a82b70044006800f109d043e22886b281e719cc2b286d1113e290465040c785ee1caa017c02f021e07340ad8037018e)) (q (ReplayFast.packedGroup 6 0x25fa654c2e512cd328e04b806c99431ca408087269927090c4ba43cd879a265a15ac2e3056a4c42648cc7d1102478a603d0530a9d21be3f0886e899b1c242668706924f249c7524bfb97f6301a645c36d19151d562928754991719c45844c6f8202133a636c7051d5a1c1a287c18d0a1d317e2bb8150988b0db48af4c3188e6204a617c10922c930963988c158e561ca4aff8c11887a133a25ac7f5021a12d42ab4c078ae61964544870501f201740fa832520c52ffe8f18ce91a4d2fee32f870517e7293c20581bc97cf31ec13a4bd3802e15f45464bd1930e113c01d8469161e1b5c4e68d710f7625d415f824314f2097409a8099093e0cdc1cd8377220e270a3cec9cf136226944568def0a73337463e4423884620ec4c389750b0a18043ac89610f3a18d429c90d1139e39745d18337115e35c481d89b08f3b1d642b985a906c21e744e78bc50a1a41b46a08fd08f3b25d415f85730b5604d43ac8961084620ec4c382430f3a096a41dc4a922c5108e2b9842310762ec60a585ad090e1d6241dc97508d2090c2b98bb1139e0afc5e28635107616b409a9157115e1eec12d483ba1a2035431a82bf12c211a42118243129223f41af898713d222bc45888b5046e480c3dd8d430ea61af43388ee91822112c78282e30ebe20ec4e14bc58ae616a42d58de5114a2ede80d84370c592ec62b98659223616a46f288a5203610dc3344baf974e11a42118baf038615cc2d48b212036248a5d7c2c90c6a43444f488b50ea630441708de701da56725d3c573203a2d9479b8251174b0d640364b919be21774546943728e12e1e6f0805504c60b1c8aa454b8286157458c8b1d199e16446f0825f07ee0d04361854a96f3004c63491bf08761a9a5bad0ef0de12d562f68d54969319f496086b2967f2fdc19f875e96431b1c588c62d086e18c257fc4330c652bf61648be695e305646244aef85da474a574c07529092b7611b88530c6a00621e8c03707a22b6e27289a486d72b7413b847513620dac23a884f1d462b6a56ed2fb132d2b6e23a89b11e6613944d2836b804a0daa567c9ed26092aee2ae83410692008c430845f166e19ec59f878d0e26047445d88bf100a21a46a184bb218610743a087ad10020f2431b8df314c62ec40e84ab7823a157427684f114e61d848aa87970b22094c08e8d2902c51e8e4c2897d1aea25fa37dc2e11cad02264bf80891365056e0d885190f461c0439884e31d46211c79986fb1316056c4c446fb9d4632b41248bd910222abc8f586fa82b704342a9824902b528a633d9120921b10048a047a38f4624342718ab7183209dc8f6897b0a42269c51489a8956f06c442387a3121a138c6564ab3849e11cc9cf4aab995a26623d1c1cd121a30643d189771316138c4c781b11312153c554c84316e64632486c52303962432553c7f513612a56051806c952749ec51c806c904320844e04a85a3ca2a4a541c46f159d2a060e194ac94d313a48778dee94cf159c7a141a1a30a25c20cfc19f00e6068252bc46d08d601b436383a986be0ea252ac38306a20ec2528cdbb28dd292e2bc80770d2a49e2521c8810d7128c64dd89a70a52266a512c6950d2e0032510c5d92c02135a50bc5db1be21a9a507c47100e311bc036406f93364b2c4cf406d80da01c4037800c93f712c425049f9817a137a4f7c99309de2682497d2bf12371bac97e8e9c82e70bdc17c8173001923fe01788ff0c5a18ac8c1805b228123fe017865b0cba45048c18632911714cc71e4769a55a1da241dc9e10cfa321241bc5f3168520ce22784e91919128e23184a2905f2bac3fb8c491c860e7a415c5730cb21c142d4840b1721209613b895a8d5b1ab418647d185f20032347d0ab12a5165e069950a8997118c25e444593620fbe4e489c31a92261a1a2c9a918ce25fa0f3c50d0049056e420883f100a2abc7c841419d3a1012044ccbf16b628ca035ca8d065a1772027c5290a9d00c63248dee80333a547ca8f6c802325f431b8980801f380c4c6400d801a003c0088031068a400400c8089009e38342b8906f264219c42f2944503ce227c6a191e32901013e1a29001001e004400680310032022402784452636247c0ad86370abe00b46cd86d711322c642c781411836228c3a9889f1a8620943e88237190a214c33886770cf20fbc035934d0d920e4426591a3050e42ca265c04f17d100660168d9b0022003400784cb00324c6c3e8834520021b6c44f8a410b2e424c60782e7104a1a3c29b89e28d1f165c0168d9b0032561a2cbc0190cf64c6a265c02d1b36006455b931a80f31b0412287411dda1db434785bc803300b46cd802f125e1b5c44c84630022003c00680191076157403c880680332bf400c41bd8cb215cc8184019801e0044006802d1b360d1480084cb00321b4444c8b1d157a00bc497845f104a1f444178bd1037a01e47988137066e201c23d856709da42c20dec00f002200342658019005a366c3688899037a222c017892f163a117c5e88079026a201c2ad85650b5e19640ad41bd801e004400684cb003200bc49784ef15fa06f2265c597185e2bf40168d9b0da22264017892f08c606f42798011001a003c41782b9068a40043e28b1d15be00bc49788250fa22f4403c84cb1e6204dc85a88070f52159c9a481ae837b0044006800f005a06f46cd4597805a) (q (ReplayFast.packedGroup 6 0x25c017865908e2148c8688635070201c46f689b113ca2742038c0c305622a0431a8071183e3d4a1c0d0d101860b841c082b114590e0670c809681ef11c486880c30cba03da04bc65908e24344061865d0ae626bc4e58097132a03de23492ad09be4534310824918de0aba04bc52301861254124807128623d4c27180f7253e2c9419b8985012e0e02038c0c304922bbc0068e3105de03e4157862113f240fc0384495ab3a070c98c8633086a3a6a238d0d1018611c4ace8a8101f213741ed8e9a88e343440618a83152601b407b8471259911be22e8b04888b1c342d882b10ee510be006869501090d5612f847f20ba3f72195c6c904e204b48fd422184423f4217fc0df01ce154a0dcc46b0a2a36f4330951903722c841ef42aba0f22464744862a850709441698a1d1b7a1c12128c7090a2e371a0f3cb5104b5068e08091b482ab04ac2fd414d9f7e26c2098c10b0aad04ae004812b0bea00bc00388b728160fbc38e8e130f4504ae13b8007005e0f5a004c009008b07c4254803b0bd60112049cffb248d00962f58277220e00945d5404584ee05c48838bab17a600960f781548013002401b824d23d5002601b81a30bd600bc52d8b3900ea01cc3534007808a00242888513143e001c01b802f004a178c2b886650b5205346e286cd025637140178093064604c426b40939b8a141c036809309c104aea128dbb001a135c1919338808b00242718007006e01140f3812b048247aa0f3c02f132e26c41b5898705062c9a095c04502fa00bc00380251c9a04ac4b7892112ca25a446a86751b2e4bda095c02f000e009417280af1176230c58e87531e123f6205ec9b11e3a2582057cc412a01002609580bd001211c40038037005e00940f384df206a136404980c1015e12b488981f184ee46f2057c02f0bd202bc2678db5125d079e0178007004a04ac0048015006e079cb0b83e10866444c2f581710bbd079e2018bcc82570024003812b006d02f60048007006e02f4095c571205502f6003802f004a1322004c007006e068c01780250256178c3378007006e04ac2f181a30012079c5268007001204ac01b81e70bc6068c0f88fcb017a46d45dc41f18012001c01b81a30256079c00b85e3158600bca128b7883cf178c0d18dc5206a13646dd84ce8257001c01b81a3001200bc012812b1b921c3407684dd09be11bca12806d260e3514889412b805e001c0128037034600240959112834715ec2be806c8257001c01b85eb005e009448786cd015e371417f816b0d4e44ba057c02f00e65094ab740a386da21da004c007006e00bc01280af0e1a028c6db80088147001c0518036815f001c01b802f08060024051c5eb0bc60116003802f004a444a004c009177e23142834009886e1a9cb0b807314f6459a003c02f08d214340038d79001248048bc86dd095254541de812b0e1a18d40228ae70cca028c9208523284a4c1c46384450e3a433c45d88c110d234248e49051068901162868469000e00248bc951502561c342018ffb015e0112095c0092402001c8bc8d790dba1bfc05285b10a1a11a4a8a8ffb008a36dc057d14d2b61029607a94548013001c6bc850d092a4d7483686dd0dc212a401d80af06c2029400486ff01da0b5c52281f503e2053436481a323f50026286935d06b211a438683cb15ce1b3406093cf001102be003849520da12a4286935d08d241e481a84d906aa14342348007092a41b4254907909b235e481a84cf005e2ba437086dd1e0636ea052c50d08d20d641b08571151a2914366812b01820022003c007135600bc23482510952079c51080af1819001e2868469005e001c8bc95cb1ff650948a68545215a079c0528e05008a015c1558813038d079e286801303cd01160528e0525e9001e003825109521b74022850d08d200bc19b935d0186032c064832b20f213642919425099e4c1c21c8865219e2304684842e90cb4e44733806c885f0d148658b2c84a3143421740458a1a11a4022802f000e26c428684690dba12a44c3810d10ca270c9c8825090cb00bc4d8844f0a1a35246df86350c6e219438689bb1a124b6c169855706c2148c9204a21939226f44c08e590e3a14b486b82e8885f11a4022432b86c22b9c96e425183ce01b42bd82510646511c97c903514a10946036857b08d200bc8bc8a21065640420f3c469005e032c1288a39229a50942a290ad0321001e01781e703621c2496d842f000d104611b8637082234826c5c7311ae5360e96b8dbd0cca48ba6b9c24905e2072c394843d2bfe4a1a6b4c1c30d961b1c09985a3164135966d489ea9ac7241c9404d5b82ae3fd48444d538d9647aa6a8c9af0fea261268bcd171355353e34c869b001935160b5912e9a83269c31b89aa9a2f345c4c84adb95b6265a00cc44f046e478c43f87a11ae2006269cc253060934d62b98d8a96b726744c789a919a625fc68084e516b61fd268fc5291bd1345e92e899e9a03267479589a899f7263ca62899099e3259c92e896499cf0f0c96a4c6b8af2006c3498b830202133c635893699c30acc49c88ed072226a422783451086211442587bb1ae2350c3a9886318063c2417087290ce21acc7b4858b0eae33761b9839a90af090c3d9481b813e215c40d87c1170d334e4ce845f131d33464a9845f12a1332e23189a4998f25f44b1894f157e) (ReplayFast.packedGroup 6 0x253411b88d50e2622f445f88c110c2350c684929927ea1aec08487769233235422f84e508fa1bd4071847b0de20fdc49084bd03c64cd248bc0b70979243e8d2959091ff193416281452249231e3418cc2918b1afc3618f5091373a9c2c7858d027a2cfa42ac6110c2619e433b907a906718e433a88328b97172c0bb883d819e1b3241cc83908f920ee22789ae845708ac4e7447788ea11da410c6ed1769204e05f827481a7033c06947f98aba2d223b4c4690ed119ae07f866a8fd7157ca47415582aa010a3e4c6cb20211a1e2b286868eeb11a43f54773818a393a0dcc46d03711be63498cb888db4db4507424da64a02fa067c46b049902fe12580ce80db02fc03640c5818a01b2065c0cb00d9023e047806c812b0254036424d88da01b2046c08d00d9033e126806c802b005406740138026033a353c2a1164119be7e3894c8c4333a461e42a18cb214644e58071134627044a288f921a2035431a89af0cba1cdc14d86d5194a227c44b88a309ce350c5578b6f0ea60a8453f914919ae1ad209cc07700e6133c09c45198c6a196403880270c8a14644ca898913161bc429287f88a331914310865d0de222bc6c485188cbb268c29289ae8c43191431086f1193626ba310c8af1b12191428cc84717ad0a864848820804f01ec28c8573181a12342f880710cb218d49e786cd049a01b41ac85ad026a009c4d7896921362d1453c40278542118c29286210b2e26144b184e9004d1886421884116e62b7c6f795068543238449689a312f230fc15045978a4a113c63e855709d20a6a28cc07b0be215cc236846b176201b2246c5f114ae20ea1ecc94b12cd0e363898ea528bd01ee32c807b07b20e3403886350ae61ccc5438db10ee63a8c1248c0d1cd211b403691151d410f661c6865900e201ec31a83d91382268caa190c9084721ec557912087b30e3431a83d9131e482c4a843d98c6a01c41c6809f150a254c905899c871b01ec4e1838d130e258432c8071128d0e3603889a50cb2273c31a85ef071a12a45d78422871b273c4cb84ef038b35ec67f40f79a02263a069d215064e3cda03dc65900e2034c28c90d10ae607141ec85ef071a3cdc1a9806d049a1b34048809523f61b84628817b04ea01ec178808701ed0f660e280d309590b666eb8c3a838b034c32c80710c8a18d401c81c50ee623ac16488af116a36243a98bd91ca5071603880d3071a0b640e2438d88e64f3a0e2c5ef0cba15cc79b877500ee1a6449b81c50e5e18cc47f83fd07710b662f780d300e215cc1788c311e6e1dd448d930a853704344d740d380e2434432c86350ae61a9c16c829b0d9611b4235848700da0e3406986dd0dc6204c3938729228a507421a82f12605034e036807121a2196c32c86350ae616b409a812301a61dca1c6c6f90ee50a6e16c86a70cba15cc60686cd203e093403683591e6e1b7414d86990c320e34255429b85361ca41ec932a85b343442b982d90d9a407c72e824d17490b6632c86a700e2434431a85730d9611b4235806d0c42122c24687730df20b641788e9885b30b6433782f90b2d19be365872f04ea4c0c21a901a8c4311ac23686cb0cb61a9c22a807121a2196431a85730f92168c235838b08da01b436587730df2204c045941d107a0b8417882c910aa1ba41348133034a19bc37988af115222d45b987c30ea6431431093d910cb46344b3466f92d251a4337485585e20b8422d86df0e46451421f8159077a21544aa897b213600d445787a11891215616486f3115e22d45b9875327b221542928d5f12a521565348bcb12f120f639486df1d91204e17c88550e511be606a86710d361a646c9802d102635dc1648dd90df2376c041844d088e00848a44813817656723e4c06d00e2434432d86590c6a15cc37285ad026a0484091877301a61c8413a46f98de622bc45887bb1a86218c9fa40d38c660f7c03a8435010e1cbc51782e105b2034c37c84e301f602643e484e9113625a23e4c89b12cd1dce4e089a312be26bc3dc89848df31be4420884b15be1d4c4758b5c8df33544013896712d2149498e46a78bde12a41af8039014e20ea337d0c5057e1f1c3e487bb116a097437c809909c61282310d0c512c5141e4e789c11346026c4c24471943627021c0c9e5136101c62b9847108d219740388381090740ac80f806c88e31964038850708e2272c4b889ad1f9a264a238c02f0cb201c431093f30ae618d432c807108e2178c31086a72ad62594378809f115e36245eb848308b619ba353c02f0c4202aa337c6291e71188632c802f08e218842568659005e2d5423846218e662a3a1edc3db14951516915842e8a0f00bc32c807129be18d432c807117764fda270cdf1033d11c632c80710c6a030423886cf005e273ca78946088e300bc8ca897512da25a433d86d71a7e333444c85471a950306060807102910306017865900e219748688635255a0e04238802f018227044e18b232202559c6f640c188d240dc01780c1289625d44e789b117462f4445740c188d240dc017822b0182135a115c67b135e4ecc4c2822b1cdd135e4ba8963122e25a2060c67b170211a43898523175a03049e7806c892b34f48614471939627344b8883d137d0e0623483dd06b21da207bc2d901f501c603880f70361025e1248aee80e3025c07b8071135a486c4c9407181ee)))) (q (q (ReplayFast.packedGroup 6 0x25944b481db07fa25ca0edc00912ca0734056873118d625bc0ed943312d513862708975005e1c0e4b3800912ca073466489688a5f01c424182890b551386004896512d21afc0e68702886b10d463743fd8a4a2462066c571172d00264b480cd0072253405680090bc607341ed89630fea0ba64178844819b02b400485710bc64bec0b8859b04ee00ec270400985d20334056896925f625cc4b58dc100110ba606692fb04ee00ec06680ad0a4246f4398852f12d225d441f852d155e31dc0128d53203e25ba066c0ad05d2259c23480cd116a212c1fe8007090614bc1ee8774819b386c4a680cd12d5120e2bc848285d3386c4a6896b0f96056456280ad02ee033c4a6896b10b6212c690852f12de15e4366826711f60ba437447cb815a033442d88b51096230c1fe8d2112de15e40e680ad12d21fd44b185e91dea176c3988671224225d2297c1cd095221944b443fd839a2f044b940cd92361d4c3d380ad046e2c7c4b18ef50e6203344ba82c707f90f6e2f184a906be0edc1dd8385047d0ba64b58963129a0734056823712361cc44b48975089e14b49f7854f0af2210c42287a11a860a7c9548c3b02b219c431a90db0bc107364b482e912ca138c05681cd12ea295429784fd09ce25cc4b38469000e15e44ed8661203e4d141ed927b07ba1f2a4edc2e912ca02b44b481cd12ea295429784fd12e6139c4b38469000e15e436684e313b52956174896509c602b406a84ff09d625cc4b38469000e15e44f886cd13b7276c05f41cd92d20ba44b284e3015a00bc4b384e912e61cc438286350a4a3bd44b1844f015a04342ab88451a86214c0e6894c8a5f0ba44b2852f12c60ff497d894c87fb25a4086870f095202b42f486e50e6623540be8237007214b440e8a5508820ff42ab86bb0eea210c338867512ce2dcc4b784630af237d252ac0ad12d214b438784a90bd21b9439983b914aa0eec1b6835f27de15e49a2845b019e129c0bb8b730bb622f4627481d846e043444288871a121d4c2ab873f1abe206616291f08b3304840a8452f8b320ba42978969089e0e44056803b021a20642f5852d0aae20fc13b8aaf0476310c269896e9033113c1c888d51242253495480350d0620743fd83a1126e20641a7481d806a08dc086877f0f4e1d4c0588b1f04b21cfa2ccc969089e2214684810d0a5a155a297c9690a5e113c086849925610ba627180ad11aa248423a896909ca13dc27d956b12ce00bc0038975103a258c16d896b0b32214458c8d8110fa0ba249bc44f22921d5c49b86bc85d32dbc227852d0932412c1748175126f1a0c49b42db8bc60b6a40ec02f12ea02b4003852d0bd229444a68a5b141e31a45dc836d05c2412c40e8d5e94b715e4241838324f60f74733900f1821294612691ea949b02b40038fd129aa0ac452680bf23d5293605685e90af2253411b80cd18c61f5a417c0350ae22bac4178e7f163d28e629b8b02928f342c4b440ad815a251a516c09f1ac524662728cbf108621046c48adf100a24623aac4e50ea917162f78b4289af448c5b440ad815a258c4b485c5129a25b451684d6815b1714056877789520d7c2f7803908130eec1db842d047f0d7c204823f168616c402d8c5e8b8b02b42f8896d0eb209dc97d896312d21ddc2e286c9017e0d642d486350a3235244b745c592d225d4296896d12c60ddc05685c512de009c2b985a9090e1b322e2cde9117a21845c485c48eef25a405691ed12da00bc39889671552165a056c96d12d6251c3bb802f12ce02b497d896312d228e4398897309d2292e8c9803094734bec4b18969005e259c2ae84630a4a463468a915b103e209c338896f15be1d4c018872912e627461708da104a121963fa89628bf3149467c918c815b25b44a687770bf225344a3823712da25ac3bb802f13a2386c4328251056203343eb87a10f76062c0568262945b00bc3dc89668eef25d44b68a7512e61ddc4b3896d128e11a4003901f12d2143423a896b12422c544b184a925f64804836894d06a22a5411b8e1b07664f7c15887d70e7d1dde4b489750a5225b433d8713117a21844a3896b0eee4bec6fd4a218a52139422f8a29117a362455d847a93cb14942778913006127464b7867323f9251e4b2803712ce25a42728cf1021a36244218b94925f46344b140c18d9e001c060850d08d2276c46bc0bf16c921964b989eb1aca22bc4a68d8910ca25a497d8cf090cb25b44b989eb115e2dcc4b1886512d100264b1897313d222bc58786d112e20b242f58009089e37643388b38801322bc58786d112e222cc68489730b0a15e400489670a4a13a464b48c5827a231488b41db8b0a258c0ed834729152226286938c884f05c41268274840b109c102873a8b33259c4b1896b11aa2484444897111ae3e340a2896909ee4b24271859891af138c4b588d5124225a427d85990f7d222623a93d512c625ac1a394508f9740d4267459992c625ac1a388d50b3218d48ba858c8b33258c2cc896b068e23544ed91a908ea00dc2bc8e1b0bd6222424145f98f9608dc0be896b0aba16cc70d912d1b8225cc398896912e217e436d8899113e2c646a18aeb1482164435d92a90316235c2dd47cb8e1e25ac2ae88d5124219f433f892f12e21b6c45187530f960b1c8bf89378e761efa3e5c7cb112524be4b58731123735944b947778cf6) (ReplayFast.packedGroup 6 0xbc4a985db02ee033c704895f140209ac3664a0b889e20243da8671046e00d456e8a0b0d8e2c8c44287db10a63574a0582e114012c8e01a810d089e2c5c5458d0901623db43fa80991855282e50585d895bb15c45848a0b9416176a47bc025130e3ea447b8961006a00944c38961089e272440487b50ce210444dd857116122e44505c36d02b2282a47bc8090f6a19c401d81efa20e29a40b8827717561b2413681ef11ed2a6621c8c1c952309245914a4b93021fd44d54a0b874220965488c489013282c3398025174a00bc4cf867110122e0460e85230f6a1cc43728a53104a12a42fb8b76904b00945d28a0b0ce600bc4cf880917021ed439886e714a62e243dc8824941700945d2880917021cc46b98025174a19c43da8a5310122e0439886e514020b8460e852300124f6470a87db131e34242548a4a90132a643398025174a00bc4048a0b14a6583c5ca899e941700945d2802f14152a660128ba514a600bc404899d021a14942a98a0b90822b7c174480994a63a04274867313390ba65e08b591d0103360668840804b19d44d5867505d2256c38780250e66271c38e8d651982486c7c587d70fb23eec54385710f4235c46a18b411cb22b72174c70f004a1ccc33a87b502fa209437340258e3a19c450582e925f629a42cd803b0afa0092174c7b50cea001c505871d0e1e3ea4b078bb10a5224f447886810d0616cc4ad8039046e0ba41ed8b1b15321f5c421873f0aae04244044a998286118c3d091191532060a174c67512b61c745a091b31f160ba48e44a0b800e2ec47dd8675135614cc2fb47b5941619d44d58a0b0e3a17ac3da80070bd21c3c2f18baf16352ec633a899e975f267c29491b296ef43944c74a4b868a19cc8e44a0b94161ed43988a4b23da30642f58b770ce2280417887310992138c3388a0105e2002460e87310a46001c5c48a5319c219cc4cf960f0bf1292e3da867114020bc40048c1d0e620b842918a4b175e2ec45c48a53089e3c24086931f0fb52ec600485e3134e25f42648f0909c6492c3ed4baf8bd217bc5bbc9b30ce626d2525c7b50ce22804178800905c2292c2f4824316ee256c0a1823705664bfa5bbc67315722562525c585183a1cc450082f100120b8429184c909c646cc5258ab9129d292e8d98ab912aa1fd48468f0894172e942f18b1b0bd2261c2f587b5000e26947d485251e511ed63da802f16ee19d44d587b5005e272452585e3163617ac505852d23651ed652585e3281617ac5058baf138e26d44c0895b133e26ac018844f0f692ebe52585e3281617ac50582ff135e2e5e4aa8d65134d0bfe17f895f12a62e5c4a742ff975e2ec417f84e90822266a5d7c237175e2ec64dc841113092ebe17f82d985b23412525c71d174a00bc5254ba5a47a270a525ca4b14162e245c08ba5137a267452984e90a7234125d6c0dd12852e962f88673133e294c339895b0f722e22525ca0b02aa502c5c48b81149626745298b979bde13a48c94a4b8ce6292c5294b8992fe19cc4c04a4b936a3a04525899e941717bca0585e917021c742fa8a0b139226d44de895b005e267c5298031115e36046674a0b8bde17a45c0871d0bea19cc4e189b312b200bc4ce8a53006222bc6c08a0a9703270433989c696ef48f44e185e30bd62ba25b3c2491d2e2d9a5b4d54313812d9e2348c0d203e2a4c065809709be4534006933d1add2d5e2f18f10954f2a9c4c34a6b94d60f225a8c2770e6614825a4c675127d2d163658496902b3fec40a4b3f8a621db2596ca29197a2cda204c35f0bde12a42044b278bda2ce2591cb6703612c0e2f082750d3a1f42577c3590b5d013602d8663009923ce1648aef24b2385c479895095df2644164899f23ce22bc6c48d1691e722bc6c4925919a223cc4aa4ae9939e26ec6b2896095c346bc4e34ac5a21e36fa561c67f16ed2ac604a8c56950b18e4acd4a83a3da256253dc09f131129d64a5800894d317ac59c4a5b8af23034067892308ae3a6c5dc44238846321217fc97d094a253a142c5c1041e16ea0f1c52509d222644508adf1a121bd40f1880508c60bfca268807097a2f84142933294ab13d47114a4d88c627624efc0cb194510ce21c843309b1276e0bc93b52011251e36c8ab12241246e170842692331e1c7ef4865813e20e240dc0ab001118fe323863f26e51c0e33e86ab230e33aa2cacbe10f7e05142ca44e196ae1a348e7446d87f231fa1fec6d115c24a720edd17522fd07362ae8b1915be201c58582530de5041616491e6815b16248c44009839a0ff405689731b821bc44598d090012251c4b34009805e25d400480ad12e607341fe8dc10de222cc68488af12ca4a344b440ad801225940e68969015a259c0178104815b25a4056800912ca117c25983fd12d613840e688d5124209dc70d881b19e102b64b4800912ca117c25980ad03b617a437387311d4600244b281cd19590ff60048965039a0ff4381873112ea25a423689670f97117c4ef446d87fa02b42b881db0bd200244b28a4d000e11b4297470387fa076c05685e91056001c38147758e663bca1fec97303b602b42f4800912ca07341648bc1013e22bc8db8d890f761b0c2408e7f15f9076e0ed897512c600244b281cd015a25a42968cbf108620fc6c48b73155e31fc825834706da25ac6418b0883b700bc4b389630012)) (q (ReplayFast.packedGroup 6 0x31fc57b9197182d0b667518d2b1332262c5ed912084b306c440d418792c2061c12c81f305b20b6e2b985ef0baa19645a14259830e0b6c25489bb04b2270c4b0814303e62ba421c850b10b6333c5508635066e02ac00485bf8492023438684971fea0b5436380cf0386286459085be811b145c6de82d3049206ec734834f191e0ab45908581011a1272285c96113760b6c0c381f315d2050c4d887a70f821d4c8b888e302b20024124850b1b7a281c717450b8952142c15892db04c60d6c04c84a08a170924734870d076619840ab850b0d8e534c067450ba03e2a5424d443982861434900833715422d9c42d8edb001109660c385e903e615e412c82db11f610e4366934504ce489a21cc2db04b207cc2bc81870bd226ec4d889610d96033c0bb8df108723b1c00444398386296c50e834e85b7258416cc9b105b206c400482b30e9e1f5c623425992c226ec0c389b1139e2454004825909521dd40c34259932e06c44f289a48367138c2858c8d0ce2242a0c3c961130e00d44d88187132e213c0d9809f021a20e456d8381036200dc16d8006830f07cc4b08987006a26c447b8187139e196421c810d0ff61dfc3d3875301622c7c12c8c46830f23dc2b98961130e00d44d889030c6a10e43f887fb16de1e9c0c389c3231a512c95589a4830f178c5c885ab02b2061a21cc9b1130e25842278cb108723db2481c6ed11ee25844c38903151626c4227879d19623db403884398872270a481c6ed11ee15cc4c389b1110a1e7461e80710ce23d840ec48f7930e25844dd81431362233e58f92b90f4a417c591485193e23d8a1e8c99707a2270a410c5e31a6920269808fa08f932d844d847b5972205dc13380d30d991c8e0678c0c8b9330341248e69019e070c3028b210b911bde067945881fb03f400946058c5a18c421b83de8b93018c1a745bf9d221aa21f7c671004a240c2ec434f854e0bbc176800c83e70714003834e838b071406681f31162350c4e489cf0c720fbc4c341c5838a258497d81f3115e36241c08cfe838b27240f988af1b0234844dd85d50702273c31c81c487df30f44d843858bde0f5a1a7c3850b9107ce0f989970b9216fc2ea89870b0a27244e786391362252447e80cd1fde227471286f109c622b427e846900921fa41a789610be20fbc2b892131c0e1b343e4849e869f113c01a8c3d2ae20d3a2eac733150d16fe4e481f30b92273c31c89b1132e252447e80cd137600c45e489a509c613fc27e8469025625842df89870952125c19b8e6d10a22c64433887d14be298c82d88cf0d660ef43b28049088e1ec440183c70006074413d95808b7f11a42df45c9939217244e18565000e265c06685d512c208dc0668007139215942ea803912c226944d887b9130e25844e480cd081226ec31b94e1199d17561b5898719963a8c68a45c9932e26c42e485e9130e178c4dd85eb12c210444e445c9939203342e4836b007609dc10cc1ef1756086411d45c99362258401c85c90d8e11ac0678177151a4d041ed89ba8b9316fc4c384a926864d044dd45bfa3c62c8c44241f383e60e1221cc33716ad0e1623a82d993622b6c1e68ea31e6507ce4d889c90b920b62066c0cd10120bfc37681f316aa07cc06688090f6a05ce0b98277049a372a0f9c2ff019a202401287b50ce207cc4ad896112aa18e401789530a4a13a4086855310822b7c0188ac912ae087610e910a85f301dc03984cf1ca907ce17f86ed019a202401281f3005e1ccc77a81b11fa507ce17f86ed019a202401281f319963a8c74987331dea3cca0f9c2ff0dda033440487b50ce200e421c82f105ee0be400692e1070a4acca05826911f61b9c41085bf0e4622c40f9843e8873202406686710f6a00e417f87290e5e10e436482751e0617543708140887319c42ec85db1d9a02141c18177017e4cfc36682c9019e241c5e088af116a1eec3a98c4709250bfe0668809004a1ed433882d905fe10e44e384390bbe23ec97d92fd12be10244dc8d2102862ae442d80090f4e09241788a2322e1177e4d785398cba26543228c9a85ff009416c8fa91d460bfc4cb8adb19350bfe01280cd06d6258401c8fa91392102458d8d2102862ae442d80090f4e1d4c124917117d6357a16cc02f000e273a116cc1d0346280210ec4a926860d7c0678121173d033647b88090f6a19c421c86710f6a202417f821d004a213c47b802f0c8a03344d789ab12f6262c4aa86391a0a35b411b88af11620cdc11687a11a8615c442985ad0bb60e6409a8b8c843b12b40f840cd8c8a087416c8991133e271c6c28c7d019a26d216cc64505b225444a9895f0a72172216cc44f046e0b644d1865d18fa210442288051a8612ec302885285b318e416c421d930224944bb894f12f2261433c86771ada149431c85c916ea22bc45983c507823604684918f0e7608745c942ff91ee00bc40487b50ce200ec0f7843905fe25ec4c088d9124a253c4bc89850cf2043411b852508c618e427485531082212c56f88050ea61bdc25d91290596339a17fc6710f6a202447b8439007607bc17f89af135625545cb882f11622d6217fc2ff11ed10e660e8a010e620bdc08086e7001a09a421c85de85ff113c33887b5101200ec0f7802f021a282c4ad89530a4a155c420884b15be1d4c56e857112ae18dc17f8a0105c20bc4784800895bb) (q (ReplayFast.packedGroup 6 0x18d44c389cd062a0b343688899157a0c7c2d4833726f90c7e2f28042859b0e044cb89cf129223f44d283cd0da22b8c69b889905720b344028be10ec21e043f3928a862b273c32489bb0ca2193c31a89cd1362252447e835f111e20dc5a185af1386258402181350da208dc456889f11422b8c6a18aeb1a120b340c1870302be183a16ec005139e0b744dd83150c6a49fc2b989cd0da2226458e8adf0722273c16487fb063e04d41318bc10132138c1c0846928250c7e4e686d111322b7c4e782c903b21fea18ac9cd000a3cba16ec9cd000a4d544e7425386fe3b941a542478ac6091c3c540bd888e024e33b9060800b00144ba8735139a324c1598093132e1b5c44c889711422c6458e88051a122fbc12e8135017a02643b889bb04a60e4418a82dd22f2222419b83510c6a355c24189c285bb27344d886d7112e226458c88051142342458e8bef0566097475189a50722252447e8fd516de118c16e915e862b2dbc4d8894911fa116c234905f134a457c7ea82dd8f160c7c8ba85890976139c2ca4253800a25d44e689b10e6a324c04989970dae226458e8bef026a02f43b889bb027a05144508d09112e2dbc4a488fd130e094c234905f134a408c8218f3d1411094e4c38735136200144e68c930126265c4ba86d711322c745f78135017a1dc44dd82511b6e1804159825d01322284684889f0fee350c58c8949044a094c24f84e3154d094e2278337091e0e6c38286351aae4d3c61e822f084a1a42112c49b093a0b741b240bd939200144d88735289627346498093132e25d415980bd13761b648bd855f200a226419b8807013245e466540bd939205f44a488fd0b0a4d5c4d280bd0ae2179c5cf85ab066e0d7c31a8ae7130e0354227934f0db234fc1178235161e19dc673914909ce1dba05ec9c9056623f44e18ba50dae4b9444c889f08ce2c746a18a410a6a4f6c8fa8738812725d415990fb1399002e32c8a8910563d7438283250be62e82002c735000a27247ce8283079a265c4d88093139a002c3688899157a11f405e82830142265a05ecf9d05060f344dd8997136234dc4d2827b129223f436c889916322af458e88051d6e23fc4628818801700144e489b10e6a024c13d89cd129223f496b8a470cb21dc4544882b0ae626944cb83cd05624b6c36a83e5149e102c69b8bc31132227c31581bd1eba028458e88051a8619c42f9813506d2096c11a8245103100164d88735012609ec4e6894911fa00144dd8a471b0626944cb83cd0daa2f0c44c889701422af4402847b001609541628f450f1615b440c874307d22462005cd83132e26c452383cd0daa226455e847b066e228c3a9889f1a8620145e180a1134a4b5c13d894911fa02f496d800b07ca089440c856d048a2762112c601046a14d431e8c3b174a10ac4c340e98d92090451f40bd90d22c745238d83079a269496b894911fa1c1c26686350cca03bc07486c90482096c85a8135138616b42f385e5017903a630082a9264e0ab417081c7034a0c14089822f046a339c42a40058abe18dc4a488fd0db245ec62c8899113e228445188691a861d4c074827b129223f48bd855f0db2225c3c583151142342444f8d43113221a458e863718b204f40a28745000a1ec43f4822511e63d6c8ed834a844b42141f4883881d304f40a2855f0c6e09ec120825704a603a44799085067e0fa433c8745044a184a074c55f0c6e09ec0858307061a03a4170822f01660abc17581a50f9a2154306842100c9024e13d89cd129223f427192d7137620743828709139218d40fc92db0abe2dfc1f2840d18b21b648bd8145027a22644349551132e23cc27589a5012645e2479c55f0eca1d843d88741062624fc41cc6130cf206b240ed00b0e0920663a387610f0e4a243a047fb915a1bd44e7465f87aa197c28895a28fe3283c07c80f513f20f7465147a780364cfc0e540df81be038c058477f95da25d23bac0170b021812144c1f501ea0172047c4690ae60764144861c809711a401786cd024a023c836849d0e66012c372461d817e1b32297c8b7146214a44848d7513390d762f7807b05b103c601285ef030e03c440d81b106ba268c4e388cd117a362432295cc8a1714cc942435d859223cc28589911312263c31c88cd0ae20d72285c2c90a1622bc6c48c6317b215c49b4450b85922d648f3899e81e300942f7857301e200dc0d880710a5e10ac5078c69074a1dd2078c18714ea00942b985ef181a092423982d91e6e18d428c90d1066e0d4c0368097085e0bbc15782a90c360ac40788b0902060db429188470c3a211c285461d932a1bcc6be88ae8a172dc4600435d917a22ec56f86f318c6265216cc5730b560b642d44355933e13bc4c842d9914a0d741a9860484b322f445f88611a861a2430e8a14804b061c2f7825910361d3c01285850722211c751850b05b21dfc49888e5133225544c5809f224213b427888bd1b121eec5b983551a8e30023bfc8470efe13dc27d84e5125a254c470899f14f608dc40e8c43117a22ec4618d890f762dcc5fe88690ea609241aa8c01133a29dc360833708560b847a7477f932223744a8898918ee08dc08684eb1182230c40e8d090ea6155c623881914ed1d3e2b9911b0cb222942d48bb70c61142e12c881b0bde061c41592d7004a138c16c44399182342445e8b731b12) (ReplayFast.packedGroup 6 0x210c4228d891a8631fc19b8b7d08550b364478635031204d404080831f4a1e8443f86bc83130c944a0803f00c2010402f803d02564e3c0be808100fa020c166836b0ae2179449286db113e350c57587f7031205641d08fe706da0cdc2d786350d6e19c49a642cd807e0184020805f007a04ac9c782cd06d7018402f8041007a00fc9b990bb16623482166c57105990c96498836b128a04ac003892d064a221468483a38a4a3bc21b5c12b007e0184020805f007a4e3c1b582c9240e453a1b5c06100be010401e86350c7e15c484b4325819a430a184c13503e50b36040808303e61b6409a889f0b56350c6e74187810201f4874412b82562514040807f0592061c18641f38da62a7c7d2412b82fa04ac0f98935009620ac3a7802f0e69012e4158659223615e4398874f114a0b34506804b01e22082166c65922361d3c4528a0d059a048450788d6859b15e432c85a90bba0e945c84187825615e4040807d0fae1f643d08d43030d07ce09585850af205f404080831ce21e7c57587a1163a1f6443f88e3229e1af48618921056218d433889e70e1a17643158a1f1219061e8618901031104ae0c389410bd2249401f804100be018401e812b26e605f4040807f1ce21e7c3d28aeb0f422c745458d090fb221fc7f3834712520b344a288e312420a0c39881f2859b020404190f483e70c2c86194230e22010a0c3c12b02fa1b6444f8aeb1ce104ae2f185e5124a25042bc808100fa020c36b889f1a862bac3fb8fa5074604d419b8dcf0b5d030606d8ad28087061c06081f1061207cc06089b1030e270c09589bb0be2009c2b9848d0b5616a44c3814b029e0cdc1ac8361019e01746988a950fee126c42280431b7a0b32095c9c3061207cc06081870b0a0f441b58987064a04ac234920120f2136426f95810a86030c532885101950c964d8810d06490f461848187139e19241e8879d25f6261a1e8c9cf0c92270c2ae8309018226c40958469092e0cdc2c68859151634c44c3836b030d0c260c380c103e2061c4d883d106d6261a060c18704ee03040c381f309a60c2425485eb073f00ec11d40c193860c2425489871362061c08681f3064a04ac5b389750182273c399910523da26ea060c30903e612a44c389c313620434192812b16ce25d423480c113760e7c1e6c523287e572a1cfc55d136204341bb88fd12921f244218d810f7635c45b9886121ae29cc601904720862b02192c9b1134a3a8c8c68c9d0f910c260c3836b09590b364d889a5115a31f215fd5650db5074e19b84a081b72c7415f886301b61f1456f82bf038a385c44e86f517460fe418484f500421d943d881d309721e4c1218807064a0b3206dc1c501b60c960be80aa81b73afc56f8ba30c920afc37a889d1c2e1f1419280db256e074c08b91d10f590c960108adf17460afc37a83f9113a385c18487c50e8e1d943c387b10172074e15f8243051a4adc10481d283af23d44f141c595be2e8c31c8adf005e07144cc8e25057e1bd41c48e630dda19144cf857311c22b7c15f86f517460fe431a83090f8a2c741218a79147a07841b0835917c218143c08fe4838b00bc0e28adf057e1bd474f83891cc61bb432282bf15be2a9447286f509ea2e8c1fc83090f8a2c741218a7903c21d943b087b1079a201c2ad8325023228f419b835f12f61b6444f87f703ae06bc01a839f2691075e3e28f450c0e075a1e6c4b92462045c95b439f863a0e7a1c4cadf13d50e060d5861283af4d2414741c5838a2b7c5d181d70c92269c82a899a864b078498b82cc83af00bc0e281d713762b7ca9c41c583ae1bb41928381005e0e240e2802f006e061c2f885190ae60da42d443898702075c376802f16a2061a0d1cdbb03450e061928adf057e1bb437a8e170c8a3a042b98a3d06d30d64243861c864b2b7c15f81d70eb2061c37a84e30dda00bc3228fdb017e2e8c31a87c50486385c74085730c3a033c51e83610c0a06940948be90515075e56f89e917820fe43e282e527da036c12181d706120afc58e90c504ba007c3b2879317c229e408b8a9b059a55b2184cadf061224ac82a89308613020403f82bf05ca0c243e98aaf166a24c2166c58721ed07a63688899157a34dc9fd915483670d44938849c825700bc0c38043137604ac0f485eb0bea00dc4c3850d139e26c4324844f059a1b2405f83dd03650b3601780431376061c0f485eb006e14344e78649136217d40958469203e261c2718e69059a458429189df01d50b36017818704ee07a42f580370a1a124471041e983d200bc0c380370712294425641e9805e061c13b850d07ad010e271802f03d2273c0218325030e1d640f9857300e216a424782cc867f27540b88be6864b07a401789cf09c632dc4e64043805e010c2f1800483d300bc50f83251dc2283c0f480430ae2179c606944a83d30c9450f8ee10a2600bc19f8369029e07a40fa86c90aea512c1b2c0cb0559010e017804306ca061a1b4ca1f064a07da1b2c5f100850cfe1928ae70b610b3601781d9029e052c51381b1066e1dfc16688ae864b0cdc271802f0a1a265c19f8571006e0c9219fc5a1005e14344cb833709c6428c0c38325a53e273218fc4470a4e153a18ac35b26b50b762d481f70cd90b366c4937c800b001416689cf170a2732166c2dd000a273c93f89cf0c9226ec2b986510c9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32342c8fd11da1a1447847f181ce12ba080c7f1020211a49e283dd0afe40d495681bb274e07e48be47f18202005c064807304920f86177819082df3994378410181920404875824905de44da080c16f049211a408088950fe240d20b7c469049201d40b78101112a40d41f0805901921dcc9ae8cfd093d1fc606482a9226e0f54ace87f100b91fee138826f02b21fea42ac67f24c521464d695470a4a00bc4d048038842200a41cc2c718c9208679685f117f52066705898e8ff70b8492447cf884a0daa0ebc95312b2026c4a7403d807a075a0f4c03d03d11f3601e8c2e84b300f412c47c9807a2cfa3dfc03d13c51c0e01e87028b2b00f42ca47a5807a2b0a3cec03d1e811e4e01e88548eff00f4673476d807a24da3b2c03d1135081601e82048ec700f448742b7807a0ada3b0c03d156d1d7e01e87be8eaf00f47ee454b807a152a1b8c03d06e11d3601e8b8680f300f403c4691807a1a423a4c03d22a90d9e01e83668a8300f42a04201807a08020bac03d02e9188e01e86228e8f00f479d4743807a282239dc03d0ead1ce601e91648d6f00f446f46b1807a2962350c03d27bd197e01e8ac68c7f00f48a4460f807a1d322fcc03d2745177601e92ce8b4300f4735458d807a4dd22c3c03d1f05154601e93488a8b00f47d742c3807a0b0a2a1c03d1d5108c601e82308a0b00f44734501807a450a25cc03d1f3512be01e8504892b00f47e04491807a327a246c03d13c1121e01e876c884b00f439d4421807a1d22206c03d0ec5019601e806487a700f43a343d1807a1d92024c03d00910ec601e8760874700f43af436b807a2f82196c03d1dd90c2639482af01fe304216dc5ed0af21512166c7ef06fd08b622f84e517850866420854e83e70d6405f41899fd2053c6de40bb95562622041c2f5054e06ec1548de7018a15fc01780830176138c6de8189131634344c441898d9a116c65d40bb81760eca041c2f505520a9c6f380c5017627c471887070e6206ec6f5802f13421c344d689bf00ba15fc6de84070816264c366832d0eaa260c13a826f095e1a840c983b08103070c0dd80c501760f4c02e407f80ea0d3a03ec5790bb2575c0ea890a80c315e43498a6880bf176454c822c808309248f5403f8a023ad200ec03d003a285201ec1f31282086401e892d006e020448e89310312508c4218d7125f650a201ec07d128a017c01f8061007a010410c894303e62504040891d00fe020c498818909d2155442185f91b12249497d925d125101f61668931031224aca11807d10890b3616d805f007e018401e80410432250c0f989410102247418489490e6224c40ce892515520b32184c2db03e6250402f803f00c200f402082191286020448e809b25f6249216dc1f31282086401b892d05b624c210cc30904320dac4944219810224740f989410bd623ec01d821886d7020448e81f312820c242f5893100fe020c0c4845d0aae210c5b984a7064b0db45674309810224740f9827712810bae3398d3e80d71b1c03542d980da0172166c3a3126107ce49886d51142342477881898a4a14b4495407d9a861fdc86186710102247403e80830cea19ec49e893902e215e42f08b3906da17b41d08924830f1ac405f412b817e0d445a240818102017c01f8061007a010409589430312250433d8494810325240c48941010225140c380c102b236ac49040818dda06244a0805f007e018401e80410256250c040807f01061b5c44f88a303e6350c3a981430d76214c8a7830b0ce60acc32b82eb0f9e21ca0c4c05f007e018401e80410256250c16c8925031224a401b892d0eaa24c20c4c93105b224940c4894500be00fc030803d008204ac4a18309125a24ac00384690a1a19ec1668bff126a24847e885730cbe4b6a184c2d9124a017c01f8061007a010409587b912850b6e03e807f1252117c272886485b306244a282d912921cc4017892b1262020403f808305b619c40668a01183a148c184892909ca224431a870718da016c527862f052a466a184c189128a0b644a482db0ce2280417080cd0e620204030805f008200f401f8a87050609449b989210562090c90f42db8312251416c89490e6224ac498817d218621fc44287a11a1239c40418a8718aa24a216cc93100be00fc030803d008204ac4a18189128a05f4387867b218621ec55782cd126a03c4254906b05b624b429490ce859b017c01f8061007a010409589430cf6430c43f87a102fa1614738418980be00fc030803d008204ac4a180810106062449282cd108621fc35d867b125624c42748c7c859b04ac0c48d71285106260c489350bde0b3409a82d9110e1d4c164914e85b3020404186bd0d7618d47d880cc859b062449a85ef00be00fc030803d008204ac4a1817d0102020c7d287a110fe1af435d8635019a19ec4a4802f05b1062602f803f00c200f4020812b1286020404181430c922c2c89586bc830b0d4424b412b82560c244a0412b825600fc020805f00c200f40c29373031204d401f80610082017c01e938f0102020c7d287a110fe033431b86b6830b062409a812b010201f40418571059a249418489410bc60334192818502b217741b6887521850c261848188864b3e4c86142cd831204d4095817d059a0c940f98940864b24a4040807f010603c4066870f125624c427285250aa2) (ReplayFast.packedGroup 6 0x644cd88e10cf6467432f8eb88463010c7518475108e00644cd80a312a617a405d80ab14f6050c27b800904920984170827502b245c43cf8b19157a2c7411842618146254c00c899b1abe09843e9899f0af213ea051c343014629444bc40a3887626641a183b713120ce427180191336028c39880610cda267c06692568147010c1a189990bd60edc4c491eb008227b465480a289f72abc5b7871b1bee412a1a1c99d08762664282897916da26641db898902fa00644cd88e10686216442d8acb162e1f042d04343808626641db8989067200644cd817d11c219ec27b84fb0d6229cc45e86b706d6111c2a383430849141621d8019133626742828731162a010a282c43b0032266c1db8989068e157419c84e3089e1fac4cf881d0012090c9b3443b8032266c4d183b7067227ac45787bb1b1226242818afd0a0a30021dbc019133616e44ce855d087606744bc89990672138c1db80430cb633544fa866d8032266c31a86490e0a268a32dc377089e00644cd855d05c20bdc178841300123c243eb8d810f7635c44308a73037e300c1d08285003916e600c80448877006421d8045133910ee4cc8019133623841db80430e62268c324810d04ee16e41c48746876f266400c899b162a196a19cc999067226241db819d12f219b42f5899d0032266c58a80430fea212c3a9884310c200644cd8d23087619c406689a313a22802336d23f076f0edc4d187311332010c7518339131200644cd810d0aa609dc41f85b9155e2c54752899d008200221dbc0191336192419c898911d622cc68483b70cb74bec4bc45b98d9e25e46839158887700644cd8999162a010c2ae864922c231cc4fa4339813e00644cd833912f23e2455e8841076f1fd44cc43399192268c23a884718321cc47518aaa83ef07dc2d483bb06722ea433643398b520eec1db865b2079068e8488558816315cc2f88061004e16ac0a5872280330ce44c4801906be0d6421d8339131200641af8979066e068c058804313321cc44d1899d1a621fcc56f81c505d200242a0c573004e172221dc5710bc610ea00cc1a30162010c4cc8731134600642f18b57173e18d409a89e9021a22bc45a87bb0ea629e4660932300121bec4a94019867226240d180b100861cc43678541003225e468385ef0b0f10b445c45418ce203342b98139004e1724ade4019834602c40218999089e1cc44d182c91bb218d431c899f0ae616a400c85f112a50ce60d180b100861cc419c89a2814f17bc25480a6816302c43878733034510ee035861c886b22944e943ef8ae601ec2e443d993120ce690d8998833f043466f40b1816226742b885e3033e19c40668e010cb20fba0cfc0b1133a0ce42f1857123d62ce44ea827702e2093421d803b033d0ce63878ea31332254c38988bf1a86478c19c40b18e1e3a8c4cc867b0162254c11b8f0d067325e43bb80f081631b3c33d870f1d4626642c2817d0eb2374c0868d890ef22dcc86b8d07131229ec64d8c01016213dc82e875a8347068c8f688cb067226742b885e30f6a4a5a19cc1a3008647b44a988cb12f219ec19c800917fe266219cd1ed03460ce44d188cb12f2254c96b899909c616e219cd1ed0346232c4bc804312a61bb447083d9049210d44f48b59113a18d4327899f0ae62d942e4845b08e6262468e80d30b0e16342f18a7b0a823624430899d18020ce403c443591522abc46388af10c21e8411b88e1093201943cc803518923b9c196867b181d068e3d3899d086a267c0d1872b05c203344cc88e123da254c6af87d710c2336c3448949a12614023d3c1a30e4b1cac59782f683471c942b885e303462a3c8f6872918222ee43d38f3700120cdc1b48243056644f44c447258a4610d43928d7300111c968f68953046e26744cc8435019a267c2b28c151e1a0b844bc8a87108e390221ac9990ae625244ce851923da31444a989df0a4610d460887250ce203fc6438237178a3c342f7897893bf072c4a049498ae6178c4a2c945170510d639484350c5525160d1801a91972a1c078468f8566254c465868e9283314439382fb0e5524f65fc8bca90431dc4410493980ee01cc26749378cf21dfa34fd545090d14ee03b869f0a7524d680b9045021124c60d481a70efd24b682986b29257148c26e8ea292531fb4243492582d64d2a490c0490fd10bee17d869905ed2476125827092330cac366442da5fa029e1af83b7077610b485480a71fc10a1e93a82868ffb1ff41b542fba9de0bea48ac3d110e2195a487c9790a4a25ea486c35f206e17bc0538a570071242e99383e09213309439880c718723282311c10b0c4518863108d1e831317cc28b8ae70311240e067849e896b113c25a49018cf6108a29ec05b0a7923de3498e8a91e701ac9a242158ae231e410a823a80db092457386650dfe1a9403691c4842f085ca4648f18c7e29da063c4cf018e0032473cdbd091e43e246fca430aad235e7858008915b128424e8dbd1dc2033a44dc57b205122560b88a8c80d7033c0bb806a912319c42cd44159d0a0f9c20a87ce8fa305ac5e942f785ee1f42447c4252199222605285ae837b0d7c2b98837037921ee31f830c90eb160431847678aca19ec3b38713117a22ec43088690b76107473c41d98ae20762439c6711f1e21960668fa690c717cc0c4882994ae20a21f0c24907c2)) (q (ReplayFast.packedGroup 6 0x5cc09581770546033c5154309935e00bc32e829b03b201842a9884302e6177c3d0895f007210244dc82a320ea15e43498b8f22e1076603085ef0bea0a8c03085e9138200bc00c846303b21b7c2fa895f0bde26e41848abf00110c2609c802f05e2359c0bd8581203e11cc6fe959d0b9203b47d942ff824205ea174c2f126ed0aae4af8ec713710a8e0668d0283b301842f485f503b225cc178824903961ca460a83090c3618940e1950c83b301842f489c1005e006423185f512be17bc55f89b880c301844c2883b005e006414d8463135e197449e4061930a07644dc89af107600bc00c8061138e0334a0586b310fa22144348d09096a24fa030c9c103b226e401780610cba447a0ecc9af130a07644af802f00320a8c3dc89c0854707644af89851076178c2b88b9102b23cd419b8035104a3db20ecc02f0cba00640ec899508be26bc3228cac83b317c415182ab0ae201842e382ff03b10aae017801908c619741558984854700bc00c84630cba26141ac82a30557541c5b9884305550a8e2b882a2855726bc017859700310a8e2f8889483b326bc4c2844f005e00ec14d865d11be08a463c410581b621f432f8d768163272c4e289bf0aca19cc52e407d80e60bd40c8407b8d9201f2038c0710162076415580710032041427488e50dda14c448384f509e601ec45787d70162076411b82c905d222744f483050ae60dac31a842505c6172400441059b1a01ee0388ea301620764291807b0ce21cbc17082a300e23a8c08283430162148c1f7807b0ce21cbc1708019051a1e9429288e503b208dc27984f507460b2c18287d515be227203dc52300e23a8c058810506860fbc146807b0032149447285310ae621840ec8237074a241c27984f50b8a243c1bb85c302be10941b582cb0ca2376a1f7c5730bc61a4c6f58b091c02450431588a70c663c145179182874b01c400c852511ca14c41a18585020a21846c480b103b23a8c11b86ed0a460b241518bc105c222c445a8deb1a861d4c1468c0f0d76424c3df815f1a520b8c2e1800907de0e4c757439f8f5612321a1c0b103b201c4155cd651dd5041628780cd016248d40ec40b180e23a8c00c852511ca14c41a18eeb05561f1c45782e9020a22745e08eaf096e13cc27a80b106d6002421282e327d90aae6c480711d46006429282ab051a118c1a18eeb0be209dc3ac839f0a1e0ba42b288a90f1609040299468873f15cc28c85a9066e0da44838c7f1d5d0d0e155828d02fa157432489eb059222bc45881271b02350c5858b4724fa04f4430869f0a02170217dc2e105150aae2918071018e3a8a075c0a10e85031e2f58277218205cc1cf4071805e3fdc038407d8aea032c9bf407181d601c491f81d880e3031c03e828d24b201c2146c66d135107663368954818f01c430080cd068600240638f47008501f6291872480e3143c33683430a4601c4021872b0e4e2e0c34d82fa80e30d0c00480c70e1e3a8c7a38f5500fa01c45ab81d9151e0e9494b407d86861c3c75180c700121bb47a386711eaa15e407585db00fa2e8c45487c305ca0ae436782ab051a05dc507428d8e1e3a8c2918fa305190aae90c872d090a21ca146c28d048228aa03ec579011e3bd403e82ab00b60f543b4408f80e2023a1a1c0c701d6148c1a1802f0362010c23486e50d12143c8fb901d1526123c6c393991aea516488046898cda0d0c01780430cea1b9c13b8d768687148c1a1450f8cda26aa063c0eb0a4618d433686390c9226ac4d385730dce1b942d585a9018e0e962b98689005e023c6f2803728c603c41d2850e8d13148c75187271bca1a6480d466d8a5a1494021802f0031031e3368ea30e561c9c17a8699018d19b656a81b081d703ac336852d008519b6075802f0a4a0062075c0eb0dda19b44d486891d4622dc0d885d50be211a44bd8955158a29bc4d546898a46072a336c5eb0bc62e5a1a1c1cb1d4503ae2918009057219b4751804301d60b942f585e312aa0d0c4d3466d80120ae4291802f0032118c344866d28d21e2c45489df05d119b64d485230aca19b2344c02f0a4617ac2f189551dd608dc63889f28cdb277c4d542a58da22284684889f054a3ac4898879d0695197e6428c3d129d196e4bd8c0b135106de601896681a314546de850d25b603440db45bf82862b3221dc6c709350dbe172836e876f39e43ce874a81770b2c92a8e3481471e946a640198032266c0518953076e028c11889990876268c398801901760a0c3478008817710ec4d182310e6202ec38484cd01de1c1c31a80a312a608dc00c899b028616e41598a37001102ee0518953046e08c421d89a30e6200644cd82b1017618d40a185b9a24e1f5c43f8cd8817708c421d89a30e6231b438284e31b6e072c2918847017514163dd88e28877028c4a980191aca266a1a1c649241108c64cc80a312a600644cd82311aca268a19cc681091908c600c80a3046226244a9899b0d9e0ce40a188cf1a0e3a8c21d84fb133a15741a144fb849215e452d883d0cc205dc0e18d608877028c4a9801913360ede4cf80cd26810d0e05189530032266c0a18043133a19ec89693410e2618d44cf88bd0b7e360419b85908673010c65480090146254c11b8019140a266a118c0191336028c4a98231101225e2130c85322563492118cea3008608c44ce80a312a6) (ReplayFast.packedGroup 6 0xc040db80191342238482983a30ab20fe469f45878032268489193608a9b225c5b7889f1a863c5c93e8db91a7d122600c8ed48777270c017899c849b093ca6941f78ae208fc0fb824d0d99092e29192411d4508fe2f2857106be08fc1258f36847f15c436681f78d96153411f8a57007207dc254827883ef0d7c2f28571115a07da11fc5e514ae0d7c3518b9f0b3212245898039047e0eea2a6c27106be1a8c2f28b9f02e216622a3c6310c5a53bc21b8b4a875315dc1d440b1859202c229cc0cf092e126c1ad8a9500b9147e032935088f33c5c1f8c67909190a162ae8b3b050a1a7a1ccc57912890d2680c8c4684c30d241a08b190a9629cc075420f8d0e0eda0c5c203061905962278926815b26cc0a1817d11da08dc10783f104c226fc36c8899113e228c58c8b1d15d61d4c47f91710316059407380490fd211e48bf8d250d8215841cc80ad069511e60be814307e21b6444c8b1d11461d4c58c88ff113e2bac8b881651aca18d484c89c084c305f427189a90a8e153413089c308f218d432486ab13821c3415895531c8a1f4a23cc44f0a9a0fc411b814302fa23b428f80e7058a01243f484790fae21fc1858c850422414a23cc1431b021eec6e68d2508f21d3228fd553224e1f5a130c9a9046e050c271802f133a13a44e087310e0a1c2431a82b10b71083e11b89b302fa050c271820f04c21ef458e8d4315d6226435d88530db23e7c31a864907f219344df89c10e0a1c3439882b11386554c34080e11285098610782371366050c476851f0d7a098443f83f51b02449c2c780e7058a158c2b087428a3f050c0be84e30c6a19241fc864d1382147c43f87a122e21c341588165a3e6059228fc237028605f427186bb10a618d41fc864d0a3e26fc36c889f15d645c47cf8c5b02cb23b4aa9826323ea03740b287970761147e31a87050e1a2f7c39882b10422270caa982630d022eb2107c2371366050c27187d70fb21e843dd8b0f1a8645c40c586d90d76214c10789bf0c6a19241fc864d13821c1438687310562270c131868101ca007228cc02f0a32263c66989a9005e2674272828d195914664d485190e621dc454380cd12fe147c3fa88451a86478c541451f93521cc4543897f089e1dc4086802f133a23b427184e709d61c1431a828d1212237c209863e8a3326a4017899d138213a44e089a9021a12fc283c0710aa512fe65a8840896f11342738c88888b127c04c8444896b270456b89a8882b0f0427684ba828305043c18bc11166342445487df115e1eec94a82c9096a091405b825b097e04ec20a44b5978222a43ef92950282121c3c19231122d123e40a849b091e12720a7c14f1fd1123e205851f01de28ea242c1c31bce018c3ba41d5a172075223bc533155e1f7c5828141097a1e0c05b43c987923f7a228cde7038603f607e82ac8873153c2208c4d20950fbe085863e8727412c57b839318a90f6e27c819e874b15a45fb438f9182342465f8438870b09a42d34309861213e4038891317810d9606c80b686bb0334671816e868700bc1ae430991ca11d404f830900860d0c0d8860f00110d0e23a8d6300310c2623a802f145a0062155c09b12f50a8e2fd8c6b09910a6e9388e8884634484021422b878a0f040d387428257157442f887d1176138494c8425190a08dc4058c3480c3018409541d98ce22e2c066419d869213b463f415d9176201445e8d8909e211f406c84bc82834a54246406182ba05044af85eb00c235520a0c061276605740a089b902fa1ccc77a911e82bb05044dc8061139e23e44e08b690aba067411881d912be28a459688bd02be0574430936b181e1efa10ec4510092203a0ecd2fb033a0184283419d828201844e781d90f460874399819c843b26bc030814103b226e44af907527e60a8c12484691382018423a81411372273c80e8b67181a4ab42bf81bb06ca0ac462386a10fad07661c889c100c208aa0a0c141130a01844e789af276604ac0ec8469043a270414d824916ca271ca0894411e4d0a6e03093b3139e0024a788ea511861d4c5ae421d83b20a6c0308141130a26bc9d989cf0ae22a440048ea51182342441d855683b301841188141130a26bc4e7821d03b2165a10ec0610462273c4d78f0f12e6118c095814127662704a838b73117a3c9c4e3857305421722095c061276626bc4ca8c9b025619120ecc843107e2dcc5578e1f19164482095c061139e04ac4ca414180c217540a0827700c203c20a0c061070904ae0d894cd00110276254890c80c3018404e812b03b20c242548586813b01840ec812b013a19c410e89af061212a497d8039055625cc1248a2f1cd23a741c78140861326bc0178538813b26e409589c1043a15740ec8061005e0c24326864b0686197404e84a925f6344c01c836d080a050498582e105e22ca204ec65d135e23e432289951a260df41bd8c97108636244308477013a1ce21a1c02f08c60062184c12b137227042ae80610e1e0d0c254884f06110d0e0958061253652ca184c12b138200bc32e8061135e12a46898645132a0df464b8843108a36246a18477013a0bca10ec061135e00bc387821d095219743228995109e32b210ec1d90dd609dc151412b805e0c242718645043a15e4349812a843b00bc184864500c223ec0ec817325fa0f6c151412b80c212a40ec821d0bb6))) (q (q (ReplayFast.packedGroup 6 0x228c3a988e125b60f9408f86710d661ad4223863f0a3e20e208fc01913422664049896705aa4b6c15889a50da6227c6a1885511461d4c520811f0ae6266c3fc851f1765047e00c89a11332024c4b383e505621b4c44f8d4310aa225c5b78a4111322c7455e88e11432069414c872f0d9a148c22d806f0a9a129c4c4850106f64fec122856923ea047c09d873880a3062c4d281b712f200644d089990da6228c3a9823900a208e400c89a10da6228c3a9889f1482267c4d188e105160c0c33882010d82091469482d8840300644d0809312ce268c96d83e505a6226458e899f11c2096c100898900de36f418a420183c2226458e88971eb60dac48a855d027a0802181c9a3133e08e414583030e5e08e400c89a113321b4c44c8b1d04b60784802809312ce268c96d83e5114234244708523169e3f541d88915027a1d02181c0191342024c4b386d311461d4c44b8b6f113e290436086c3048a34a4517852311c20b2e28084a6851700644d086d311461d4c44f8a410c6a024c4b388e10e1a084c0c081bb1b7a262410186c1048a34a451785230a0209fa101c0191342024c4b382030301084e049821312cd08e631a899f1346024c4b382b108820814109cd4f0492020a102c2b10032268404989670e1a138c3698899157a06040dd8dbd13123174101c203047218aa101c09312ce379c0408a3684033d2c3c541b78032268436b889f1142350c3fb8d09036e0ac416282010c6a268c271870c8403266422788e10ab20c0c8f0870307ee34c20dbc0191342266436b88a11a1208040db83f908923222100c0191342266436b88a30ea62284684889f1482238441c810b061a080c22786ad0ab2039480286c1048a0dc20dbc0191342266436b88a30ea6227c6a1809311c2113c0db927503ba19fc33e851e836f1b5c44f8a411a860f441d188710f4a080432b418b826e0f644cf806f00322684049896714de05fe9aa899a826f006450189a0817704e42cc406f826e033a019c137133e044c4cc80191342238422d806f13461b5c44c889715be21a45b7817f09fe13f405d84a703161bcc165836b0f522e8c01981ad084a107478b8610806700644d086d70316084c44f8d43006621544ce418b826e267c0378639134502ee36b889915be14ac14580ba82ff00644d0806f196e268a05dc6d711461d4c44c886909fe13f42a480bb06d61ea4212818b0dde06dc185820503a205fa0dbc211036d062e0c592168517427c15c8aed1746485c27e864705c60e8c24842138032268436b8897026e267c4d2905f042501be00c89a1026e267c03789a520be27f4109c999155e3c9c38b90e7133901be00c89a11332122444c8b190d961b1c09b899f08ea01bc04989670d96122410992df02422fc2109c89f1482350c09b899f042618d4145899d1b7e566c4bc83a912a50a2e00c89a1133207dc4bc8c3d1ad619c44928952842700644d0899911322c6436586c7026e267c23a806f933601bc31b80bd183604d4109826580662672109c89f14822264434867327b636fc0ac821304ca04ca068c51701a104de1458441026d0a2e00c89a1153a04dc17089a5166a266209bc137133a0a2c4cd855d0032268408988e101261b5c4b3889f11464ddc6f38a410ea619c41588b3d1a521402145c307064204dc2c08017049e4ddc6f3959d0d3603b4868828b06c216bc0a582ff04e90c8609b832112ce4ddc6f3959d01da53bc0094321934a00644d0827b13321b4c44b8aaf19522cd20e2c0ed002504fe6078a10826f00cc09b412f8d2616045159381025e2bfc1904137803226844d28bb905c21b5c7b7889680fb03fc03e403380322684019813f13460b2409b896705e2092436b8899163a2ee413a80cf02e2254c653899b0286161a09fc0191346268436b8899157a26648a98988826f00cc4d1801913421b5c0e2889880671104019809307d500ce26a826702e2254c0bb8159088200644d08999006624e429188e10dae024c44c889f112e259c55e8aeb16de10d42d38989108e08dc0c18137028604fc4cd85710d4a16bc2d583370bca31fc015897909ee410c07545a7803226840678ca71456266c0a1806e89ab11040498afb12cd11061788306806700cc18343878af64cac1c385e0806709241788275003226845178e550d3a00341788deb133e19c40ac817102ee173c4a987730db6227c6a18aeb190a00cc31b899a806726646a68c4923c6110401984d512f10dc61b885ba8b3305ec5f84597a9b600aa29cd1bb08fd0afe1fa82be8887091434f4185819e061429c414f8be6053a1f5c75112cd05ae36380cf08d605ac2ed85e1281e4bba1e3c14322e10c1e049896685b314042dd428ba38e18120dbc20902fd02060e081bb010200341e7913f05b105fe30686110ad60fac20f87fd078d045671b85bd0b7604542804147849205fa049c243056609ec04982e30912226458e825d1142342414581b7060208d40a3428b89122664159908b1145051e4cc88e1022f3f547eb4093856600644d0848911461d4c183824311322c7412e80dd1ff20c148ef8bef0f8a2384145944f022e07fc3d780b90f0a1e1c3c883d3081a051c2218092836f148c4b382b3003226844cc8ea30dae228c3a98f0905c20b8c248872f0ce21cfc4b382e3003226844cc86d711322c744508d09046a) (ReplayFast.packedGroup 6 0xbbc03389e70122021c90e88bb100a01644f88e2b00b9016602c82d508aa10fc1de83310976025427180fa8153010414c80a90dbe0caa054c2990afe1604363804103622074054881d0492328c07789f11b8e146c14b829d149e09d4317814702f50a6604480410bf60e440d8884700320924366847323f61b8c36f881d1666138c16582e105de0bb4178800d00863a8ca0488bd117622fc6c48b73100a350c07b84bd1c3e0dec14c42cb849209d48e5817b13e2070438c429982b60ad433d84130c0202cc1658295053212ec271870d0c6a108a165cb21143a0ab214cc86102b60a6415ac9571442255214cd093190a0fb4759415b92a226340a186a0811301040d88249186220843a785730cb21b7c2f191cb04e1014e1698efd2569010602982d902b6010416081b11d460a6440e80890dba006415a845f008632ac13b824918c209bc0ac82e105de5024a028087117a22ec6c48861100a03dc165830313e22874183847d097a026405980fa860f2cdc33343038e1a0b4c96d8efd256a114c1e783af23550b2e37682ca85b312b404442cb854215cc58385a88113014c0ad804105820ad40d8804304ee092472d929b1d46006413b8c6104de05641709409117a2dccad783a709ca499c04442c18e6220746c542b58082014c0d88249008638ec4c7867b00321c4c46187531182342445f8d43117a2dcc4c588dd04ee29fc086810904de40342a982e111e105061648bc119ca337c454868d02162abc0a0405384ee092436782b500a6062a15ac061061206c471d806106120b240d88645033e262a14cc2490032010c14c85851d46211c86782b5058226444c78c6102b23562160c01909ca0e3a15ad0cf1176201445e8b731b1226a44d5898b11ca0aac85a84150722412c1228ee32aa90a660be801900860a644d389a91356262c751845f11ca37a46ac90cb1e4622f44618abb1b0221843a987608533033400c80430a520a644c68991131e003c6f48621219622ec45f8eb110d2083a14cc043003214a40668713117a2304684804309ca14a464c415d86120184124801908ea09940ae85e91d4647ac066803904da0a2e2729121117a23046c48b731a1231fc19b843884db269c13689aa82bb11d4184806104ca0572136d34112a90576066827b08ea006422f8ea32242000445e88bb02ba36046c48b73100a087c272838f18fe28cc25e84bb06823b4a132c2490ae2178c36691eb004a30c40694229803e008413142019b3a001c6c58ea30d9e062c86788bb10d222fc6a1807f0492066c10080fd0562230c3a980cd034a04a414a826d04ee1df45318edc81fb033400382490e1a18d407e81a50c1a321461b92fb12b503f607e82a68337005c235883d065249ca03fc0071b163a8c367818b00fe433c45d88050a7e147412484e30e02145c28a80d1019e20f42c1832f0666066c99383e1087e115425481b28337006405984ca80ff001c124819b1b7a145c06882d3107a1c1c2c181ed055a01fc00a419b800e362c75186cf0316433c1248705120a18d46e482290335080e02084fa83a712cc13282310e1a0b5416980cd049222f445f821310c2350c6558c371d463bf413b86cf031600ec02292b504064f1c36e81d32195099606682490d9e062c2598dc91d4608c445e88bf042621846a18c37008a4f1c8658337033508c6066823084731b3c0c584e3096620743828905019a18d46e48ea3049208a411c82e104ca084c8904265808a09dc1018395120508e606686cf0316066c38d422989523bd410184a0833722fc6a180cd0d6a08a445e88611b021b3c0c5803b0426011413b8d9d04064f1c2c7849f026a066c0674213917e350c45e8d810581081639881ca840733f493882018b0620f20dbc00912e1062e02189cc830b0f141e08742830336f40c2417f8c6218b421b834e826f19e4931411ba01a154c1b580e5058e0972071c14322fe16fc12d80e30ebd028e2a78131037e0daa049c2371a520c340859053014500ce0868c12803300644d080331346046c4cf809302fd046e01981371345024e2b9809312ce00cc4d1818107b101462c085cc806701443878ea30065000e0b1811b00063012019c033133a00644d08a1b00a100ce244889716de2abc049896700a21c3c0c582e104923a8c3898671036e266c2cd8571181a116c0198473094e10d41b689db0bb22ec435285e51eba518c31541b780a2062c1738489112e226455e88e1036e11742379117090e027c29c41b780a2122444b8aaf0e1e3a8c0498967049226240198a2b1d95062e4cc80511dfe12220c0c033181904ee35f8589005500ce01980ce823f08dc0868b0d188e0ac415a86bd184e1562079d131069501464d28265003226840498967134a03cc028406f8aea2bba028c09312ce269417889a5003226840c589a3133e0144369889f1a86215452088991632238408f821300de0b1416382050cb2266c3fc8765091901be10980191342024c4b386d3113e350c42a889716de238403786c3048a28bc29182ca80df084c00c89a10da6226458e8b19030201bc4c485dd13361964101406f80322684049896700de04ec7e8935b13360cdc6ab413b85061bf409d41818126259c06a8f5b13e22624386813b830206ec6de411f803226844cc809312ce062c4d1899f00a21b4c44f8d4310aa)) (q (ReplayFast.packedGroup 6 0x1ba40148061004e01640428249107a010c04b85150dfa493c0464097804a09247348cab010a033c24d8497152a02a2036c02900c2009c02c8085004a033c021824902a60274734806d1b7a126c24b8ffb152a025c054c3b31e3e0ac417082952812217445e867110c23bdc32d409d804a092441e80cf0113160c194807f092d02160128249107a033c97d84a902a6060402b806d0366160a036c2d30cc206ec0fd8217047901660128249004e20f42b88059117212a42f7842c80b300a40308249004a009c0678b65107a15d42b88d8300863a8c02c90cf04ee32ac72d85f1117a01b447387bb0e1a4b6c1b0844480b300a403080250492009c41e8571019e2d9428e85751b0600640218ea30a7e0e2c86788bb100a118c06284e30e02145425e83e308aa02cc21f890a804f00a403080250492005c0688027010a15dc524905f0152027404480c503861a9c02c8668818b01840668043219e22f443088c30ea622fc6a180c5135626a42b29516818b059c32f83491ba102a60fb85e311e5021601380250052018400b801900860214101857d2722033482f8d5304da02a44798713123a043446086df1a1208e42a940a9804a00a40308085272215f410185e916f20bb4a754085804e0214044c277123902160138025049200a403080d10086006404480cd04da14a40424089815a3fd4a7b8156810b009c01480610086024404280a9011102b62c0824c810b22fc6a188bb10d2009412480d10e1a0214330858102ae0932054c2491ce5024675090ce8113009c044858115023fd41264089805201840218249019a433c13688bb117e230c4348d430ea6021415882d524da080401240859b3a009412480d10e1a372407e40278052018400c8043004a09240ac8177025a04a40b486cd08b6417c01380851d42151c45d88bf0c6a28744028d431bce2a0413480b3097a130c1de86330ce202243fd8cc4811302b44ac408580860334867938b117e2cb46a191ac804f00a4012824900c204b4366853f025204840bb80d1002e4b5c013809d25be14741c586ff0cc60d3c22a83e3087d009e0128249004e15cc41e81c30a8d00a601486ed0032010c042852f116e13a408684bf0aa5021e56f8dee810b00a437680250a821bb40218029003200942ea873323da021404389bd106625fa043c0430032021429484e9219e23046848a4b008600640428529219e22fc6a18a8503ad02164d589a912aa18e44804029804a092401481f70bc601ac8f58b6500860064066850b09d23a044aa8639084500a6014804280830334109823080530104014405981221aa2020c0250c6a296c73240298dda006401282490d9e00a44328a5b14564ebc0678fb308a100a688a9120804b06c413d802500b2010c01480610612263c71d88dd003219140a0898a8053016401281b1005202140208249145615e4030830912a2021c6b280f11319021e18489511aca26342f180d280b306c401280610c8a2f04012806100e20c240d888470c8a006402088a9116a1f7c3a984bd016628dc1588e52805301040128061061225440d8824900520bc432280710362211c184898b1322006431c8e09116222a46a187df2b3612f44c780b305f201640c840298362010401280610612010c71d8991040e2542012c0410362006401480cd004a262c0438d8b1352010c15580f104d9009601480cd008206c412480a9277e30c404481b11d5e01040218265004a1c4c4c7944112ed02a601481b10032021c6c584e50f96010a043c0290362092402c808701131cc41788729040a01f4608408782ba010a02cc1b1156500a60d888470082006404480590052021c05480c51402010c751839101ee16d44c7815b117a28a207bc9a7131623944aa89a91eaa027c2a5812a818b010401c83910362211c00c82e105e2010c7518717117a22ec6c4886101ee000433d815b056a424c14589a704c25552054c1b1018a0bc405480fb008503160d882491402010c75180c501f719ec5ad40c580321c4c45e827516e60564ad78b2d16b5021e0d880850052022402082490ce202440bd808704ea02a602081b1108e006417082f100863a8c38d88bd117e2dcc6a195af074e552c5108166810f01040d88085005202440bd80590112092401c80870ea21b341778c7b001a10c41dc83b5064e11648fd86e1103902461768146810f185c2bf804100b200e433881b1010a00a4044801902f61d4417082ef05e231ec00680431d4610c438d83b5117a230c19b84591b121d4c386955505622f94729408588e6407a014c059049228ac2bc81b108e6021c02f853f0112010c01480850d2a010401c826f04ea175c20286e1103a024496d8407081648da042c2491d9a17640428383018a0aa408182d50221017e2bc869300bd00a60d88847008200643878ea3015203ec333802909ca254495c8976805300a44c540fba97a325c4d3802992aa00a44bd40a9908620fc5b98aaf1c3e1c4c1b681d8810f15e402c82ef05da46d421783851be1019e445921c80b302a41248a2b00b220742f48579036212b43748067012230b404340919c661332043d2db143a293c31540678362211c00c82e105de0bb41788269001a010c7518695243a35fc7e440598bd206c42398579108e006412487310dbe010c751853f04e209bc2e785d105c2) (q (ReplayFast.packedGroup 6 0x2244aa809700260024017801908c600e44d4807b08120d0c24989ab0f361eda04bc02f0032118c0098009056651a411b89a702862ae46b292ff13560184170873100360272025c5711e6e11cc3144041812e010c00980090112255402087d7208101060098009011225540208505134d010604b804300260024172808912aa23942c2804113523d54a048237117a22fc46188611a861d4c64286bb060a468c93a83f3057224542b2936b04b1010646992970bc6025c021801300120b9404489550e660104025897b015e20bc45f4097815202244aa80130012025c47d897b006a02ec0ac8c490f3e2c7406392970e62036c03040c792aa004c00488e3134d03162f18571172102ee04b827304e20bdc05f869d070d025e0548089012e22e403d40979352004c00480970112255455f89a68153004c0048097011225544c5830900c21cc437386e9095a17bc2f489a7013b2afc4d44097812e26a435f808912aa23940098009046e02a402182e51eaa349c45e88bf118621846a187530b7616f464286bb060a057c20b83f3056e123204bc08912aa025c2f189a7013a02ec6b2806081770224009800901761cc405540bb8112004c0048c6b0155027600980091356033431b916d013a018204bc08912aa08dc0098009012e26ac066809d00c20ae49f0409d800e027204bc0890dce025c39980a9805e02762318018812f004c004805f0155022604489a90026025c017801908c60274030873123da30644d3897b0aba0ddca3484a318e6302204ec01300120c24038898b25f625ec5e580db103d025e13b8089012e22dc3998dde812f0224009800900860b94a0488bd10c23d54367809700320524003808f25f6196a04bc0890026002402182e5281222f43dd89a9013625ec97d8492811302242f5827702e6148401d80c70e3e07ba044c0130012010c044806100e2023675280db11750226021801300120b942f58089000e006413b832500cd022652884d3007617ac13b823a80f7004c004802f003201ec4d4895512f651a42318377157e269c044852300e2018439889411966143a044c377005e006423180130012129c8ad881f1356036c0308731104101ee03d828d12b225fc95c8519136501ee01780190a4a004c004807b00c2021615c84e9033d01ee017801908c6004c004873100f6253c46c8cc7104203344848981082601fe2b2810d0a4a0acc62387d70fb21f6c4308d431a12303c29a900d0f9901ee292805988c6113c086893c80a7004c40d4041895203c2016c1230d5d009e1cf81ac804b125c72f840f080218aa009c249004a004c01784690086009c7348b670906407c5b2850d255a032c0dd88b7226e0ab41708088804f004c0128249000e009c40a802d226e4ab4a41402d8026001c0308249004a11a43668041004e01c40178043018609d409680cb0336138c1ae4027805a004c00380610082009c124802508d200bc021810105c20bb4006805301863fec038807f0936066c84784330dc6032c19b8c6925b23642029c00700c200bc021914d09c601c402c40418026001c0308249004a11a4366802f008604042bb85710aea032c02082e105da2c0400688a919ea4532020c5750aee032c0c8893900f500b60128013049211a43668027005a15c4195402d8026001c03080710492009423486cd005e010c08080410afa15ec065805305c20bb4016914d00ff138c02cc76b02dd014e12494a1032101060138013049200942348918804f004c003802f004a4bec13b83d70be217ac0aa40138492009c1788fb7002500a602b80ed020d004e01382f1004a0924014801300821cc450082051b7a0a0c21e807d05a60c5c0164041804a004c0678029004e14f402c82f10492187c13a821b02f628ac0e340138052009c17880250492034429e80530082016451b866b01de004a02cc0f905bd014e6f38581038629c2014c02705e200a402980591bce56740768fb30909016601280270492014c0678a2b0175014e0298027004a092441e80cf00520bc41378815091e127c370832903961ca43b98c1080a7009c1788249008209d40458dfd190e03b43358012808334ec013402985e200943988a01040a0b041418c1117724cfa013c025049200a40308027107a016402982030af6011403f80851ff6010438682ad055207b48e2404180b200a4030802500a6011403f8027019e010424b89050032080c06680432242230c3a982b105a63b743be81810c6e074a020c02900c200940298059008a01fc00c8203019a09b4254808d0dc21c1431a8040811b00941018043049209bc13882e10b961b9c0e986350e1a02261588ef6810b0094124883d019e10ec24f8ca3095224141e586e10e1a0a5c137407f8052018402c802500a6080c066826d1b7a073c2718043003209ec2948463224223043f084bb097a342400085530a9e035c76783e700db1e041b5405380b2009c01480610032010c01282491d4601fc141805309c61c046de81bb1c5e0ab417080b3281222ec40284ca80a7009401480610492009c02c807f1cd2021441e80cf00a60ecc3868a950796127a029c02500da00a4030802700b20214124807f05061b74370803b23f632ac029407f804a092441e858300fe066c16a92f480db01640148061004a0924013883d019e0224012806d04ee) (ReplayFast.packedGroup 6 0x5172058c007271902be00392e280d3001c03440a7800e09e204ec00712b9025e00389ac811f001c47a408d800e1cd2042c0071389020600389ca80fb001c4c1407b800e12c203bc007132501d600385fc80e7001c4df4071800e26da036c0070bfd014e94a8424808701b405b404183aa1762017c007005e0064231885113963a7c25d402980820bc4124802f005201cc13a808b043605e415382af156203b400a402980820bc4124802f04ea010c0b88169032219ac55880290029010e12482f104ea010c366812d02f6174c00d404384920bc413a802f00a605ec09480430cd60aba029c00704920bc40178bb90322033c04a8053038e0a9c076801500fa0a42029c2f117720924020802f0032015c00a807d145e19c4a058d03277e017c2778bbc80830bc4124827500e237f430f8a37043638a4016804102f615c436685af064e0252020c00704920bc413a80711bfa187c10d8e29005a06940ac804102e248a42d8801b016219c4029835f059201ea038c24905e209d4038812904360a740c8407184920bc415780ed1f6601c403a824905e209d42e7801a80eb001c12482f100e248a41578275005e19ac021817b00ee1cdc943407184920bc415780ed056209bc13a8159008201c40b8818d05be006c2d88671066e01d40a7807b800e01ec4e289bf19da260a03dc6d71132227c56f8a411c2e0a4c4de4075805e1c3c42780750dae226456f86f51c2e0d5203ac007138a27bc6b6899280e3092417882af04ea01c403a866b1696133c517407584920bc45dc8571086a16aa038c2f1049200bc03a8077008605ec34e85711b7628ba030c223127228ba02fc007292e271202cc575064e16ba029c02f0dae22640298355196d014e4348adf005e00645e084ef0c7233ea020c041004a33ca020c041000e19c44e582f1049209d40ac8b4b0d3a27044ff953680870a9c0e282ae80830bc41248275008228bc99f80ff25250106003824905e209d40ac89cb138e19c4020877317722bcc4e04041800e092403a801700fa57e201dc18f276100de31680810c55009600387368037001ca964013800e1cdc00d4011800e4092004c84118f9001e00980090082001c77d8042800f001c0088037004a00ec8f68731013900ee00980090566001c0088037108e090c020866d007623744c78819131a043436287890f1a1f043a98a351482210c12e8d2914e6045a01dc007002200dc00c88470b6a0102012c0370032211c020802509ca00ea012c041006e006400988470012090c4c789510566009462387b90fae1f544bb8d89216a0d0c68b4011800e010400980090d9e0044029866d095a3bec0f8818b216e021454740538022001c25681f10082004c0048053005e0064022c4e51a3500460088019005e29440294011896617a400980090486001c02086cf008a138c272864509d6237475782b3021a00440c5873102e6017c38289512aae03344c88635046e1f5c46f827d0f762fd2022c007096617a4020801300121b3c0228eaf0566043400885530316212c0b99076808b001c2598847008200ee3368cac80730ddc2318c0880230b9477b40078026002401c801125f60104003802f003202148f6803b0486118c02c88d912fa011449a8b4f0aba192c326875f100e30241d18a1110be0df40b0848c808b118c12188d912fa043449a82b30aba215c88e878d1812342489887d706fa21ea01dc66d0081001e01c801100764bec0098043011a011400c80070a1a11a40478061079a025a030c01300120104abc8ef8808b004c00480431e1e010201dd2fb0076011201cc0130012090c00892fb00821b3c01d804511da0a344bf834500c20acc2278843108a212c0c583bb0f7635c46a187530a3200e4231893527b226cc1708cd504b630f47b4858b19ba1cea022c2770bd6085402240618026002402095671df100e60098009005e0064398905900c10046020866d00720044009800904860acc057802f003201ec0388463014e23444ac8957021a157442b878d181224d468487d706fa403443d40af8082004c00480431d4a0fec46b407180720044017801900f6029c012c04108c6004c00482b30cda04346238b2b126a1f5c3ed87a10f762dcc684915d14fe457c806837b0eae0cb48b8401180a601040098009005e00640088ef5047e1cc4030807109d22bb445484630fbe405c00982c900122bb445a87530efa22cc68488af0f76010412181e705023c240a282e3180d004605785e30026004436386cb019e172c48e86df18d602ec1518d5b1b7a04cc0f592f2802302bc2f1802f002600442bc81390d2628ac0978c6b11ee1cc436e907900490046020801301761cc415184e30cda004205dc0cd00260024030940b020902be05780858e620212057c06b005e0064020801307321b9404286290a4a02bc26484e3002303340088040815f15c41b48f36810b00bc00c804100260024030807101090236021806100e2004c0468008815300bc00c409d80c21914009800915da22cc6848041021a141a04bc67b28820e32008c0111102325a008c65f0022113c35d8b4d0c6e46ca044c60d1262182a025c359173d01060448013001202ac00980090566010404489550072025c04e85e30ae2012c20480c500d6099c366404b8bc600bc0099469131644f419b804a813b))))) (q (q (q (ReplayFast.packedGroup 6 0x98c04488670f6d04fe0468708814b01fc0c48829005a0d7c2f985ad026a026452b86d711322c746d6825e805b01fc0c483a9105215d454a8ae70e1a0ac42f9835f0b6204d404c8af500fe06241d488290aea2a545738a5703ee17cc1af808501fa11143db8aaf18ee00b40c5407f83ee295c03f80a5105200147fd871d029e156c0a88085001201cc0408097027e13a47938ec300310546002871d0dae225c55790cf0a4644840b0414f83ee02944148ffb00fe295c00285f306be20dc2e382dd080624ac86780ff117a22ec5878adf0de21b4404b84e9003102960fb807f029e0d7c052414f89c604fc0c540a5814a053c3688005112e2abc12590ce814b138c002813f0c6a029436a413f810a020407e8e0e814b001444c889715be2abc378913880ff02a40fb807f027e054423180a482a307dc4de86390969029609f81f700fe02a40148151014a4bb20a8c0c112dd04fe0fb807f015200a40fb846300e602142b280a522a2031a092c1b70163118c97640a5848606dc36b863911322ef456f84e9213501fe0548081138e270423192ed04860186014897280af15c49a293cf1eae01ba026c13f03e100e60658160801318d40e380710162062c00481c50102015c01c807d005b0d7c042804d0be6062443188370b621c347fd86c9014a437c178802d055d0136054846301fa01cc3398565012e0434689836d06fa018400b806f095605440fa83bd0e1a138c026406180e6027433980a9011e02fc030812100fe06da030c0bf279e018207dc0bf00c3029c8fd40398162062c0048061010a01cc2b280a9072200e206cc70d014a127a02bc085001201cc31d863d038e1594058818b0152018404b807709ca117c039808f01fa3df45b18b4f105a1e2c01c90fd10220e4423e834d01b2248201cc0fd007201f2026c4bb208a154a004c1c700e215c4058818b0152021431a81c5010218f431d81ef013a00242d7842b009a092409281b702a207d438684e304fa0acc11b809700fa113c0478c91034619dc0ea404d8ae218d42d781ef01521b3407d8173009a054402b81f502f21c3207dc5710d9a18d421585af019e3b846de870d0242029407d400983de02742b880a9012e021402d85e50b4a01f42278195017e1b3400480af026605cc29d848b25be4a9438640098ae21b3422d807d066e02a404b80cf00ee139423d8abd0011065619b80a9012e01bc03b845f09ca11ec40b8abd1a862104054808f032a0c7c0ea855880b707bc2b880a90b56016c05f812506b20d5c109815080b715c405486cd00b6029c46d405b82a2033c02d821380ae05e452241ef8ae2179c2cd817113aa16a434e832305ee204a0bdd3e506c502c60e38061010a05ec03b81ef016201c407e80970c6a085422e8213066e20fc2158cbf00f9085622e8c7f04262042058c70f012e18d427184f901620202109caaf0f16180c389420782e2285a102d2d70e0e055c96d41ef810a01840bd807700e615947be88bd03dd009e104802682f705ec0e28081010a071c102807083ff0f940ff8f74840b025c086870f011a360c0db8f0b05ca0acc3ed8c531a1201cc3fa81f700f905ee0e280810e1e18d40bd41e783ce0582101c147181901860e28061038e01c4040820304020812101c08100c21b0c31a820283bb138c656852902ba0772101c077012e05ec07e8cac82f7138c05840618152071c03880970c6a03f4030816d8bee01da030c09701fa080c3618241010a08141788121194e2924039915b00fa36ac0b6806102f505b6431816d1ff60642090c0cf25be04840a580a704e1081612181b6840702a4086808109d2337c15c81fa840302346c141ff834a4b6c15341fb805206da0f8c63d0c760daa0f7c0fd1bd1079e0a38ffb093e126c1af807a83bb055c02e41ab835600f20ecc191127205820ebd2310761075608587ce83a713ac3e740b5900a1f1480b80b514d9072e121836e838f1614042863700e1071631c80848343139c0d041b98c7a18ec085862307460fc20d8c6db1142342463341318db622846848b2509c6113c09880a91e7a228c3a9889716de227c6a1870f22be0dcc0ba873b0d2208445ef419f889e067c09881b0814719fc33e87a5084a1f940798d570c9a1aac05141b3a09e02a20d8c4250ebe30ea0d6c5a90b5e17cc452401d889e1acc35d801d06ea04342ac918b034313ac31f401d889e1aec11781dd07420e6c842810d16c2156429384eb0039067e22785571e7a0fba0c7ccdb195e217c430886910fe182c53186870d6a063c3a5419b8d6a0fcc35d41418a4a05020c7c1ff0f3904be296812e806f014401b418180ae514a0bcc4b30a350056259801482e712cc239416f89660f7a00cc4df0031059e26c801882c3136c00c40cb819600620aec5130031030e06180188193032400c415b8a1a00620abc511003105561ee801882a70f5400c4149941e00620a3c469003105062728392825f19ec75c412da3d21d92095c66f036d03ae00f80ea82530c44129412380021efa088c0230e91041e124834e81a3093c06841058372033a081c59f011d040626e801881ff11c40404007800e3fca07ec00710a103ee00389fa800b001c002403d800e00f207bc007204d03c600381a081af001c26240d3800e4c4a066c007290d031e0039476818b001c9f840bb800e) (ReplayFast.packedGroup 6 0xe442d99459134e1b5c44c9117112e2dbc25388e5042a350482e854d1d7904fe03380070152149429186d711461d4c44f8a41113202a447289a708c6445c09f89a90aba28bc3388c0f167a28442808d291d620556163875e827f2c6409f8241145606641788426827f02a41bc904e80cf001c0548067011e01f4038809701fa055409f807282ab118c227918d06ee1574699893d103e344c2738b190cfe19f453981d4827f025c03885b3049251641788085082201a413a40b58c9630ca033c0070db2226403380b5027e23a40a6897c827f001c36c889900ce02d458c813f15f21b644508d09112e2dbc44c80a908ea118c8af810b222e05344bf814f94fe0dec0a782a4829b02a436c88a11a12042c44b8b6f22be227c6a1925b026104fe00386d91132225c5b78067016a2284684889f1a86201405485b305f20924a2c8c0d05e215f40c880b308c6457c085911709860004098893a8217042c2758b94826302a479e8b6102620dcc0dc8174816b2c64054897b08c632544d4824928b20bc413a81710331019e00380a90a4a148c00386d9113e290403395b30cb5019e00385231b5630342e98a2e800f00140038067028e02d40db8f0f012d02d682f80cf0d9604fc36b80ab112e2abc38b82e10369019e0338007013706dc15982e51dee025a033c00700ce0e4436b8899112e2c745578b6f013648748908a9729ea08f41088711100a3a948af84631e2e445c0e3850100fd026e36b8899000e225c55787c502b6026c03380b50e2e05346779566829b28ac05f811382aa07e205ac15b2a0231dc04dc5231a320584172942e800f001405a8067072209ec04d905f027e01c40478147019e044c36586c708ea002404280f7029a01cc0038de9117a22ec6c08869199e1834305809d034a0f140b48133142204d43f18f24829b019c04d80cf0d96065a09fc147019e044c22d86d71132225c4028aaf16de2c1494a8e1f091a071c0008bf68137001405a809b01fa01c413d80670012021407b814d117a22ec4028869027e118c88c816505ce072c1e281a28397150c345860a82cb053445e8085027e118c3c6911911861d4c45d88691b020024047827b072211d40b280070c1a182c1e2874114221eb43f181d10e9634e42c94165829a22f409f846322322dcc1c885b3010a023c70f893b1ef104fe46187531182342407e8097011e11d4376810d049204fc1708bb3107205920a6c0fd10ca1c4a04dc09b00ce0e4436b8899112e2abc90e9121029a02d436b8897113209ec108871116de2abc40284631c3e2c1424387ed038e48e42d993b70d0a445c28041c78632150a0a6caaf224208443888b6f100a23944d384631c3e445c58284870fda0534a2c850113510536108827b135605341bf83c50a85026e033809b0dae225c557824918ea04fa0b2c2c502c904fe05a815b027e4b6c16a835b093e3fec67e81d8827f056c09f40f581860aa205ac08d0505026e0ad813f05a64b6c1ad824a80cf03d404d800520be051c0e3808f00fa01c40db809705ca0acc56c8067117622fc4608373016a350c6848f3d0ed9071e0a380cf0dae225c5578b6f2242487470f86712af20db41bb8b532acd026e00281c7013603d20e3c0f5019e417c36b8897155e3a841154187a03e061c36641658aa640340e340f5811a001403d80f509c6056c28a8217039609441128099040e01f40db809701fa059210bc0f50a2a36f403d808d25b6085c0f6823b1e7e127211dcffb075503d603d808d0936125c07a8704839708ec0e540f584b227c407a825084cb127c1ac859d0c39072e0c581b701ee072a103c6d7112e2dbc5578899163a118c90e8533160a55e4a7a9043252a015409141978d8e05dc13880a70bda081c1768bb88137033c0a385330d961b1c03e809b00e601ac0bb806d04e2065c9d081330012021407b8865034a183455a8c7684c30ffc96d422b828e033c115921d0a660b845dc8090845708ac4e44167828e059a12ccdc90535009e0138a62847b26c4172896884771b6c0008897155e08ec4c3823d12e9047e4d4896d023e2562129c36d1c39093e59a8004849b1b0c260423f92d23ea4693423d88c6272436d889f1a86225c4dd942d0c6e091c2a6833b026e1efa11dd21d119a53b211cc889093d08c62ab888110a5086e6d5861f05e237f410d8e2880831be43498040845726ec2af818b08b61b6444c88071632225c5b7889f1a8621a456f8601046208ac69089608457324c4dd855f045604d4640422b819e05a44dd86cb0d8e04cc0d2822b052a09d2118c84913d2273a115c55f028e1804067811308b623f4068870d0c6a18343098671078a1d045d2813716a61f244fb42238aba19f455142198b5e04d457a42178e0a4b4c3834215935645ec4d3418f9b3a01c4042800900e619cc0c742138c020024047860b045618320fcc351113504a68988128838f14241e9883482cf1c1438481f902ce0584527907c838301ec24d41a3878600f20cac5711a2106260e0869b0c5905e6341833882a318ac0a9805c810f020403e809701fa113c27480870431053e508875e814b030c00c407f88c6448494a92391e2e24a2016c1f706be17cc03f81891052026401688370b5a18d457386631ff604d414480d5014a021403985650ce6023c09f80a9029e28dc0db414f8566)) (q (ReplayFast.packedGroup 6 0x36f428a81bb030257bc588835902dd04a60038033018a26a44bd86d9113e29045298b6b1355042631a8ae70c1a035489a87a906d5031636c889f15d603140848ec4822f06547b0410992f6033c96f80bd026a2c7c4aa40c58ae225ec36c88a30ea6225c5b7889f15d6350c47280a90c6a196457389ab01aa04dc762845b019e153405e895510a632142258671018a38741b6839715e21782062c523091a0e8c39782c52bd502f62f387d080f701ec7ed40b5925e25b2044c2450e81010e10080068067001c002808d0ee2360c01982e500862a741274043953a08fa019c96912de19d46968ccd02b6148c0b34007806602240038043036e01c405480730aba0acc1218097011e03f423188070f661e243ea885f0fc228d4079901714e6414c05a864b0ebe0e8c21287a506fa2cf205ac55d0f661f84403887d10be44743fc86bd034218fc1f484ba8113001c0218033036e01c405e879f0faa207c044855b01ee1a4c09c80b50286045a05ac0fd0b6602a40348253123d02260198007008606dc05e87d510821e7c159807101e603143de87b70f861f7c04486930af204e408480b5013a045e7fc917105c2056448f9505030d02d62bc8693048605c459c80b5123e17b444690d90c6504262d981b7048604d40a1809d00d202d2044c86d146a0acc0388009010a02240a28235034e0792044c085001202a423180fd012e405c04780890efe0e02062c1b705660314079c2e321c5031603882430566096c0a2825d01fa025c047810d022d02f62d980070066010c0db82b3048601c458c8b1d0f8a201443488e304b6027409a8145027a01a405a80f7011102d634985790272247c0c386cb019e05ac0998deb034a0bea044c0a908c6025c07e901700e2023c0048085016a19e404440b5a02e02140048213025a19dc24640338086001c05480bd016a269c4b589b30db2226444b88a3163a2dbc3a98bef018a00cc5f780a90232269c474915f1c6e14041718ff8818b118c953409397ee2844049878e816b02f40218007015202d430086d91132228458c8b1d0f8a342457c80c50252090c15981092322158c0794129800e02a402180bd0db2226458c8af9018a2284684889716de25b4094813e80ab157402a413f8db222644b6855d209d04a60548475048a04a202ac01d0cfe0152094c52522be042c8c6814e818b1b644518753113e290444c8b1d28d225a44d482b311c62fbc2ae8a671a5204f45fb879502c61e949b240b59b3a02d436b8899018a042612181b2818b25b436c8899113e350c43480a908ea25bc06286370ce6215461e820e816b367405494691499015622780b50446015205ec043000e02a42d980bd0c02042447489a712d6090c36b84631132225c58e880716de2fbc08c915f063a15ba084c007017a010c05484630212180405486d71132227c44b88a116322c743e28aeb16de342454b88ff0252090c1598247100e03ce2b087450f6203ca094c6930152022c8af80cf06da28ac48f833502b20a7a08dc171123d04262bc869301522394a34896905661b647b28899113e255458e87c5222e201c3fb8171167246442b0891f0bda25ec1b690d9208e18cc2a8942a81e706bc25b8550817b010c00380a90dae226444b8b6f01e602f400b857d268a116c04594691ddd022e00b80bf0afa02a48af836d01160422079c6d711322c7454b88a30ea622846848897134e25ac4da852508c6090c5f7949f08ca0464508810d1826046a05ec0cf0086001c054846302521b5c44b8b6f0152457c1b6852508c6226458e8a97114234242d98475029a03cc05e896f0486238c4ec895b209217b44f64129a8d2440c4d540438086033c365800705e209d41378169014d04260bb8b0281e7260405ed17b017a04a2033c525029901560ea81d30ab1010e02180fd000e025c038808f00ce09ec054870f033201cc2ae80550faa207c420885f14fe0924178827502b216f433f810d027e154a02ac475000e019c1c880430332063c03880730aba03f404b808f01522c6458e824905e238bc6de80f300aa04f404c8c290b2103ce086855d08c611d453980f306f6457c6898823104e2dcc33f8a410ea6210c59d81650212403466783a323fd03ce5088bf701e6210c43087a5098d03ce3f180f3021240342ca418f80e201cc2ae80a908c60024042818f06fa0dec0d18789223a21b475883b6834702140398673268200242ae808f048209145088bf705e21f8c3ca81a310be21f406b813702c5068e58c88691cda07fc1a54199981a0bc47818427014d059631a87dc82c304f4625413f8342147c18540a38dae225c5b784a706f6228468488991632028a021c007027e02a436b889716de118c253889f148222640cc8043136629fc1bd824905e21b3413a855b02b2201c2de824502c9010e00381990dae226458c8af900ce04fc0b080a9112e2dbc23184a7114234244028b1d072209ec88b824905e209d40ac804306f64d945fb87a48087118c253893b021623fc26184b70085066636b889716de001c0548463027e129c0338899100a0e4417c9459000209240cc9049222106662d980a904920bc45dc8191016624ec261419785e22f8a0b0c6d7112e2dbc44c80a9134e118c253911702c226a42ae8a7f06f6413c12082f104ea05649b281658cfe048a0b0c0a908c6) (q (ReplayFast.packedGroup 6 0x1c403993f90ece117400188bd117622fc6c080931a861904406810e8007021422e886500e61d9c0479121118e123403284870ffe1e64049885f01ae1a7c001911910d5024e58c88071cda0d04044406d80da23f44e489971376213c4e186d1285a153444f8eb1012501b638e8d9d02061b4444c889f112e2c746a18a41155e1ad403689b5136604dc6208aad0b7a140417e91f480f709ec03d80850316219403880f727f2027403b845d011e027c5e78341013222f445d88bf0f1a44644348d430112298c35a87ad03a1026648d8c4080f701ec47e89c9132e26ec427942d0db2227c2a68d43026e024e88183410112121a03dc39100da26d458d86d7113e225c6a18aaf18820b842138cc480db01ec007845d0da2226444f8abd1a861ad4359822f234201b2007c00f132101ee0818fbb00df1b4444c8b19163a23fc55e845d0d061a044628179090e14e4050812c80db15344474057868e117424c9385084a1d7c179405185e618fc3268043843a1aea006c6970d2a0034064810102a6186496e4039936618048018fc902e201b2019c9f102a100b67538bd4801f003c4c6855f0db2316444c889f112e051409e88691a862abc013cc77188219d493e8026802f052401c4007800e005c021803306be07dc01686590ee215cc7ae81ad106e18b434d872105fe541402180a9002e001c019802d0cb215cc1af81ad0c5a1dc441b81f71eba1a6c17f8721026a19c404e8751036e0acc23180fd037a0ef40398b6501b202fc271830f097620b441887bb10c21d4c89185bb212634a41be803c805b07dc0398097011e0024042802d0aca19cc04e959b10fe21f4443886110d21d4c3068d5f0412252466d4033802e001c021805100ae00cc03985730cb201f4054809701fa118c5e58d331046138c3fb8fd11a620cdc2d485af047201d40a580ce80af15cc32c804100e601f4054809701fa118c5e588230fee34c419b85a90b5e00ec03a4051802e01f402180a9012e0024042806f036e01440398673187a21f443486871cf253141e281a90355014600b80430012001c03d809700fa113c07e805100fa113c05481ef013a214c4428d0918fa138c02b870c80f7005c0048007012e01f422780fd00f6014602880ce80df005c042800900fa025c0378d4900e501be00380170012025c03e844f1d8a033c07e8051817a027408682308087005c0c580430135013612182bd01ba0972019c6590081005e019870f000e014400b835f03ee013432c85731eba20dc0d681350c5a1b643388899113e228c58e8d4315d61d4c54b8bef12da25a44a68237190a35340c1844702be147c143404d800e00cc0548051002e01bc01681f70b0a1b5c44c889f1142228c58e8d43148234243a98a97009a090c1598bef1dba3d1408f86731426159429a91f5012501364b6896f129a0494339810b2b360914026406f83ee026200bc051006602bc00b86d9112e2dbc03786d911322c7454b88a30ea6225c5b780a9016a0acc079806712fe118c8af80b1100d01be05482430169005e00380170cb200cc020c5730d2618b437c804121b2179c48f88a500de02fc2e540af802e00cc02880a928d225a415986d91132225c4518b1d16de1d4c12d80f3015e26a4533904f14fe15a409140af800e04d47ae83610cb201bc01980a90ae61be40b7934508ae033a00bc0510066005c05786d911322c7454b88a30ea62284684889716de227c6a180a901e2090c15980f308c605348af880712fe02c62b48500815f02a404cd469135202c44d540178066005c0828099002e001c02880330ae21b3436b8899163a2a5c9a2835901d20acc03389628133005c0198105000e01ee2b886651b7a01ec9a2406780ce02a200bc01700a225a4003857100661b6444c8b1d17de04d403785af0b564d1405f848b0b96033c38681330a764a9200bc03300a225a41599469000e15c43328dbd0db2401444c8099163a2fbc09a826500d61b2c06780af002e04cc29d81c880a300cc0038d83018a0d7c0fb80d10cb215cc0c480511eba20dc39082ff0ea10346003810901a21b2c09040d1821203440038033018a00b40548d0f000e07dc1af870d093e0b5467e927101f5042600380331b061bfc10d40d1800e00cc062802d03ee26a44d586d7113e29045098159014e359a062c0071b0600cc05480c501a2196402886930e4204e422d80cf038621d4ace86d70a4a0ef40599015113101462b9865900a2279c0678dbd027d03460628033000e04a4084814f0d8e033c96f80d102961c3403a92db06c216a20a7c0070066031409481090152056c46c897f13021b5c5c485651132227c44b88a1163a350c5208b6f1a12053c29a84e30a4a042c53f8c0f0a9e113439c415b806604a406286d7113e350c44b8b6f114234240a6414f8e1a4b6c1248361088a49bc03a414d8152042c0a6410984f6053c31a88d912fe260436b8b890aca0bac44c889f089a21a46a18a410a6a0424509414f95ce035436b889f112e22846a18b6f1a1205360548525231a457c4768130825300cc06280071d8a041606786d7112e2dbc04540c58066001c4bd86d91132227c58e8a41018a26a409486590272033c08292df00a21c3409a86710562135a09cc13f027201d45d3413f8ae6196438682b125b60d8424f8099043104e62b986590152) (ReplayFast.packedGroup 6 0x26c53e800a8047001c001870f109e001c00180270dae226444f8d431482225c5b788a11a12262c4c680a916321fdc46e898f163a23fc02a8b1d1632263447f898f10322374054852522be042c051837b1ed20ec40448022804f000c054802700a2014e4d3809f045901460138033800e000c42680a90dae226458e8b1911fe1b5c44c8abd01362c64019911713b204442cb402b84ae00aa013c007000621344c6800700061b5c44b8b6f113e2bac4c580a900a2009c622891e804f05640b8802680a326442af9103293e4b2c1208965032e3d9a027ca67241a201a019c6c10dae226458e8abd033a464488b8561005b03ac09d825e8047206440340218a4e123200cc00706da000c054852511ba15c42d98131190a25dc33885e50bb1003622f8abd0019002e58c800b0c862af42af88c51e96201c088847f04ae4e4a006c80508fa0d9487e400b8c8202c2001c007000a0234001800d012e01dc00c865915121c1400580b505a6117c0ee400b8006023400c86590e0a2a2407c800d000e02ec00582d68033003400c807300e21574010800700ee025c047800501fa1174689837b06fa4674097845d1b123adc6c08a7310c2157439c40198042003404b8003011a001400c882b0bca179c03e809d089e478c44288871a121d4c0279041036d006602988bd1b1200340038077012e497401680531182342445e88bb001a01c40038077012e000c002918f08ba4464011803305ca00640db403388ba1f140478019036e513c76b80b90ac23b4200cca250d2a0324069824917720062011c0030af20034002803305c20b940db8249004500ce001800d000e01dc2d98053117a01c404b803300090086001808d0ce20144010405380420014016871280330aa4157814925b6189c0ab8018805b003407e4021801a01c40038003000a19c433d80730af203f401088bd005a0014001800d000e01dc04b80338f4201cc43b836d1f9205641e380688043003407e8003001a001433d80730af219c40038021005b0b8417281b70492008c0b680968047279c01982d501e9008638b8004801707d4005400d811a000c01180510ce2001c36c8897155e226458e8abd0cb21c142718a8901f20ac42b9800d000a00846968d27016a39ec46a82d7005a073c0f581f51622002c354812b03fa414c8cc40518cb21c1454480f90ae618b431581eb149e0172010c8e5004100b6a7293fa8047001c002800d0046363c0038005001a008c36c8897155e182433d80511365008e36c889916322be4010c98b13523d54049400d8006023400280070af20034010882b0bca179c36c80ab113e350c01186711a5a02d495440238cb218b431588a528c63d72010ca9d000a0084006802d063601440024021801a00b4001808d000a001c029401f8046007c010924480a715e433886d1112e2dbc2d980512732533c752836d12d62d4c01c89e704920e4403281490066057416a80c3014a45a438540518da2226455e8af7001d00b6006800517da001c4c6800d0006001434186810ce223742bc86d10a5a226444f88a116322c746a18d09005a25dc59389511ece23fc028864b0d5607542ab405190a611346e680530fc500b629681b0801b000c0468005001a1964544882b0e0a179c4a5896917e64b6a006c005000e262c00189a70daa226444f8897157a350c557802d0e2a08f4557871505c2092471787130a46231c47285792242015c237805101aa00cc02e8157001900b60038003000a1a0c3408671134e262c47285b311061b4444b8421091a10945b787ef101e00b43af9385068e0d041bf806f209500b6368889f1a86226455e8b190af200b44bd8b2712aa089c429402d91ca00b2001c0bd1182342445f8d43000a000c04288650012001c03b809701fa463c0478535026e24b2027d2d7016a138c02740bd8006021404b8c430009000e0018a9d000a08fc6219500801f2c6458e88ff157a231c61188c5091a12e423093fa800709ec0468005017a000c22f800f017e4b5a007c0bd0006117c002827b001e02fe27186d71786225c05084768007023400180b5a5ae08140ae8ae680070234007815d02ae4b6c383805d25b602f400280070c6a07b436b8249112e0a9c0018aaf05c23e2c9cc871a801f02f40468005000e02fc38582b10dae225c557800f0dae226455e80031a8211747c080b4817f02f400280070c6a1b5c44b8aaf0006003e4d38c431369000e00286d711422c5c44b8aaf113e1fdc6a18899163a2af458c827b001e05f405f8391000600042d040bfa3d2117410f8a611d6e3e040ba8d2e817b001400389912752262a05ac09f06ce2bd2058c64306d5019622f86d70a66286c44c889704fe2014557846f118e0192057c417083209fa028c0510c960bca04dc4f11efd01be29b8683084a1c4436888a30ea6226455e919f0ebe01ba021c19b008502661fb846c81271b5c44f8a41181e225c557845d08de231c246848701120e944ec407b823a058a036c6d911322c7458c842501c61a7c43c815523e9019621081c70599009e4a88f6722e1003e007808500e24fe404e400f8da6003c44c889f112e2c6458e8d43155e009c4da895b22de23fc8bf8143215e0d04360856301d6097a013c8690cea1ad411a8b4d118a009a001c27b072201ec6ce806d011e02140c5807710ca)))) (q (q (ReplayFast.packedGroup 6 0x12600189b90db2225c55789af0066226458c88a11a12227c6a1800b08ea257c0248985107630840018c2311f214b481188ef081a109441a875f20d21422024c003006626e436c8899163221a444b8aaf008e002c004907512be26bc44f8aeb166a0b84409815922e1011e00189b9138e4fac5708b4918ee3104104841f100624ca019c5b3008e4d5447489a709d214a459289470d061a0436b8a9d1132225c161880516de00ca023c00311f226e44d786d91a5a2dec2948899113e225c450867117321a0c6a18aaf16de34244e38047009201462bc8b26808f000c40289af0a5223e405580470093067c4c24047800626bc2d98391006714a4231803322bd011632784f3177900fe36c8899163247a40ed403b8ce22c9a01bc0031f7900ce0e3807e801f039407382628017000c0058071001e0334001808100ee02a427780730aba19244ee86f1068222bc4588d8110c2350c585813d10aa1fe401e400f8006002c04080710c9201dc00780a909de1bc4454845f002215e43498d65013a000c04080a909de2c9c7c3807c802303dc019878a801f000c005818b00e202043248077011e003c43e88bb059227ac48888af027a05146c08d89006e231c008403788c204b428180a10e7a120200cc2cf028a449a008c48d02f22b94878400f8006002c03883890101002e001800b132a4d544c6400b8016000c4dc939b196d002e00c8003002222846848897155e22644d788f9001602a40078004801723144028b1d157a2c6422f84e5045a026c005819d063e34dc0f485f90682367c891874105761e1440083c8805b13bc65b401f8006025c04080fd07b5006636b8899157a2c7456f8655005a2c6400f8018805b1b0401640198dae22644628018805b1afc2b18561007e00b2019c003048607ea00ec6d1113e290444b8aaf09c2226456f8655003a1b0c3b1802b85a2401c571402380920dac3f48a110696058200ec6d1113e290444b8aaf258e138444c8adf0caa2c7488b85010ec60a140a1920e80331b4444c8adf0caa2c641fe8f6b06d63d2c4ec81110056312a00ac00325850036227834a8013051c0894007841a3dda001c015000e000c0048097001a02a403b81b7008a025a006c03300e6008c2b986590006001c03b80a904920bc4717800d05aa0064268875500f90066001802305e209245b2803300b202a40038018801b092451b80831a9e00da004c003002a00240db82b3048602a40038077012e13940234009800600540038077012e008c2c2800d00761f5400482350e7d002600380030152005403b809704f6008c01d887d1082139418f8585001a0074004804788be027c88640098d820914004401d812e03f48c74009810a0024272845f011e007201dc0771d8202a2006c0a9010a139404782b1058e0b1451b861f0166069401d827b01520214004845f011e011c2b5856d0019011e3c4886d0c1a24dc309403b88be091412a818508fa3aac126401d830a007401d844d067a3e646c4876e80770e8c1e9848d0f0e19e405b860b10de130200ec0850012023c3a0803d076208bc33c844d0d710036272808f01fa2d7c006882d103e21046c48140801b3b440064019807605cc21a40158006011c36b8899157a02a492e80070006011c36b8899163a014414088a30ea62284684889f0fee350c00c80230152263c0298659002a096c09a8f5d2236016400e817b0be6394a00ec9d706a619c400e897680b3008c88d8f5d0ae61964001824905e201646f382611245016613a9229239500560118573000602a400382b105663f444b2824905e228dc36680831bce0254077801480a7001c4c780030e1e264442790b480a3000c02386d7113e290444c8abd003202a492e8003048609040118007131e25941788051132209d413780a7031a064c88d40518006001c121896505e209043bd40478032000c054800711ca262c4d486d708be226444f8abd100a21a46a18a41013601444d5805313b2299c027856914222fdc00180a908be1e9487d82c5008e0dac246822f0335014e00c89a9000e000c36b889910d2227c6a18a41131602a455e809b00a226ac4518753112e2dbc472870f0d82014c02bcd29048a090c3608a7f0a02121c28f85c10f2e224c03d4053800602a422f8023056209541104051800602a4003898b08be23942b292ed25ca19cc29a8a13048251a412282f103fe06141b594750c29011e3c28023000602a415882b3058a3f4405b83b109c60efc2604019800602a436b8899157a006492e8033008e26aa019c0230006001c32c8693006607bc37c902d28c5011e00180230dae225c00c80a9113e350c300805300a2011a029c45f16de02bc2988f17078610a46a6836d13aa2552023c6d71132117c403856d08ca2af453e809b113e350c4348053008e18ec1e084ed23421254105879280a71b5c44b8b6f113e350c31f8bf7142211e40f886b480a3000c01180a9000e0904a348ca705e20be40b986a5032207bc04a843500b100ce01185710006196434981171eb9009e04c8915058a389a00cc00700061b5c4508d09112e2dbc44f8d43004615c405488dd13162134292810b00ce022c253897706da17944ea8f3712a2016c31a80188047000c01180070152025c03b84e501fa326a011c0030046009c02980a8804f00cc011400b957a) (ReplayFast.packedGroup 6 0x1e342b3856914fe00f2003c01d00e6013c164808f000202a444e89e917822954327800707460dac607848d14220df42b485ba803b000405480090b0a008c00e8053007e011c36b845f1132227c44b8abd1a862dbc00f860114fe026c01382b3058a003c178801b0ce2015403482f2804f0074000803f0dae226455e80a90046011c04d889716de29fc22f801f001218044518753113e29046a18b1d00a61614387802f001e0bc400d867105e6009c3608056805f000436b88a30ea62264054845f04864a9c0798a670ad21efa00fc89f148200fc000807900de01b42db8032803b008c00080a9003e0004054870f109e0b2436b804515c6226444f88a309de13d456f8a410ea6237444e89e90762001c00e4023800200240548031004600fc00786d70566090c23190051132227c0178807163a1fdc2b982a1224604d42d7833706be00dc03d957e80470004004803100ba000416480a90dae01145718899113e228c27a8adf163a22ac5208753113a08a40038023076100c6124802905e202a4734805b019e0ba46f3959d0d32018c076816f0075001e35687a501c20e8a000c005000201cc33d8097009e0b2407e8bed117623044618adf1a121d4c9f489e8800300140188087000a00c436b8897155e5024170800111461d4c44f8d4311322b7c004808900ea26a47aa895521fe4a3c11b80072252010a03acbed0a5a1c741c680910ae632dc4f48249019e10d403f84e30c6a16ac24f849b075a01d2044c0050dae225c5578031001202244d48a29143632dc0a3852309c6079a044c0090dae225c557940905c214b41c68091196e0924067807f09c620a40e040878dae225c557889915be2c3c4f4889d010e1264081864f0b1a262a018c0310009021e5f68bc70c11005e2918016800f1b644508b17113e2bac44c8adf011200d400380df0dea03840728b9c800f225c5578a39010e0e8c44b8aaf113e2bac0bc848d0e2a42fc00340898ca208cc37981df1d29021e327844b057e2ef2041c5710405020644e8e251846123485083a280d72dec02287ce80d30fdc48a405d818225b202dca6f005100ee0c0805c8063016c040401181820042017c0a900a200fc2318565006500b61ce8076804b07dc2b8806b279e1b340f98f36804300b44cb401f805a263a008c00f25062592006c46f0b19002e00f80768007002404b807100d202a40278031116634244588d43115e3604454864909d2023c005847505921294893809d027a000c04280111cda04dc2338a1117ee1f8c010810d0aaa11340064003804a013c32480a9005e01cc635803b000500be30080970152013c01888b31a1222a43ef88b11a8622bc4308d810c9213a46ab87f901fa00bc65f83e9062629ac3a54069801201c40c5804f13d622a45578d651aea03f47528717036e0b8403487508007000c0434081800603fa017c003005d00a600180288037000c00d40138006004a03fc003102901ee001901280f3000c5c0406f800638fa036c0032a6d018e001806280cf000ca3240618006573202dc0032765016600180c680ab000caa44053800623e2028c003138d013e0018080804b000c01240478006265201fc003138100e600189ce806f000c4c240158006257a007c00312e500260018009001e23a44dc89b30da6226444f8adf1482227400a80a9008a29541d883a30f4a008e231801d981e02240274015801e00244d989bb2a1e532a007c0030012003c0548015138226a42748bdc802b000c00780a90012002c23a855d0db2226444f889711422c646a187f714822dbc6848af9002a26bc53980550216457c231852506f6028c7b48022802b002436c889916322be4007800b08ea005405486d911322b7c2ae801d03c637ba00ec65309fa2ef2007d355001d00562ae86d911322b7c32a8b190c922f740e68b0b0de606fc09e80e703ae1fc2007c003001227042ae89cf11f2003c0be86d9113e225c5208aaf258e138459b844300d9003e00a80090db2226458c800f13861d744b0400f8012005436c889916322b7c58e8af9003a19544ac864917ba050c8d3800f007e0daa00ecb1915f2157400e4015800600244e0855d139e41d44af88f90db2226444f8897163229045578aa1258e13845b48b3d166e0c4403c806c8013000c01b89b90012005416480470dae000c4dc82c90d2615e42d9889915be036c379896b173600ec86c8038808f000c4ab86d911461d4c44982e10025005601b8ad315be005201bd355006d00ee00182db05ea004a01bc6d911322c6400480370076046c023804980060db43498579112e2dbc44c87c5015243643198e1d034a148c6f582e1009228bc4b9404984862b42023c69300a100ee00180a919ee118c019c003006500de001895f1a42271c01b82f1002500ce44b949f00c100260018009139e4d544dd4009801600cc01d8053008e269c36c8899113e225c56f80db1a862abc44e8e2512d6308c004897d089e365402489e880a74d544d38b1b1b1d012632793728013269c36c8897155e00241249399252a1c5c75082e101960aa41588ae309fa4dca023d3550077000c01989b90db2226444b8b1910d22abc02389af009200ec4c2883b00061b6444b8aaf18462284684889f1a8623e42968b3520462d8494a84250ebe0c0435e403b800615e49d9803b1999)) (q (ReplayFast.packedGroup 4 0x29c27183f511b60d34187801720b9001e12480068023001400486d911461d4c44b8aaf11321f1458e8053002200e4054803108c6003c159824301e62fbc52681190026014423280190a9a1efa00cc1190c7607843038551051d004e0028009000207dc36c8897155e004401c85710d2601247e485d9002609ac2e54011800200340419121243a233433882e100a24ddc37b400d8002003c03388911a4d00160008005003200340088021003b0bc40098028802300140088019800a000416480090ae2003400c8249006238d431a927f28b239a406781c31246115c0bf801b80c605ba00cc00d15a6002400081f705922b7c06d88ab16b225d431a804112dd003600282c90db22b8c44c889709ea2b7c58e8aaf113a08a4463806a800b006405480050db2226456f889d05922b8c4f483f9163a08a444b8aaf161e231c040800d131500660a380010012020c23a80a905921b645718899112e2c3c56f8b1d01b622ac557822912ea193c32886390a8a231ca768081145612bc120802a800f0cfc2cd4001803a013c00080a9000e4a0c03b4007800202a400e846300e6013c164808f000e0bc401880710c9235944f58127039a22bc42f91270032006c3388114800f0004054801d08c601cc02782c9036e090c06d87d5103e217c0798007115e) (q (ReplayFast.packedGroup 3 0x179c0b8804b15190026001800103ee001402782c901b61f54079887d000e062c2d986010d2601042cd8635013a480c429841b0d21001e001870f000a013c1648009000e02ec0058249000215c404180250d9a39a42e580cf015a070c6b485a3020e006c3184009800a00042b885e7167219c400481b704920cfa004c005009e036c8794007800a013c432805e800b001400880470002001c01c9081003a003a003c0050dae225c557889f15d6002400085b31472231c00684870f2e001c00a82371dce00d40008009000a004402386d7112e2dbc557800d000e231c51c84870fce092413d8899157a161403280611802) (ReplayFast.packedGroup 2 0x5000e062c001801d0001000e0028007031602a402781b7005a001402782c9036e036c3ea80f310fa000c000808f03ee01f400481c5010a016445787bb14f204d4005809d00be08dc4298f310cee0c34225848d009a0e8a005c1f70ae2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313934 : (runProg 6 (evenMask 217) (s2313934,get4 s2313934 0) p2313934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h11 h12 h26 h32 h43 h44 h52 h56 h58 h59 h61 h64 h90 h91 h112 h122 h123 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u28 := (R u32 (R u26 (R u12 Z1387 12) 26) 32)
  have u96 := (R u32 Z1587 32)
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2313934 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1116 7),(R u70 Z1940 70),Z2700⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3829,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1431,(R Z2142 u58 58),(R u56 Z2814 56)⟩,⟨⟨(R u71 Z732 71),Z3941,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1595 32),Z2346,Z3200⟩,⟨⟨(R Z972 u28 28),Z4108,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1773,(R u121 Z2532 121),Z3441⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3719,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1153 71),(R u7 Z1974 7),Z2736⟩,⟨⟨(R u26 Z440 26),Z3863,(R u26 Z440 26),(R u26 Z440 26)⟩,Z1466,(R Z2169 u122 122),(R Z2853 u120 120)⟩,⟨⟨(R u65 Z821 65),Z3987,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1661,(R Z2381 u112 112),Z3246⟩,⟨⟨Z1002,Z4137,Z1002,Z1002⟩,(R (R Z1824 u44 44) u52 52),Z2579,Z3510⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3759,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1216,Z2011,Z2759⟩,⟨⟨Z613,Z3885,Z613,Z613⟩,Z1490,(R Z2301 u61 61),(R u57 Z2927 57)⟩,⟨⟨Z858,Z4009,Z858,Z858⟩,Z1701,(R (R Z2430 u107 107) u112 112),Z3321⟩,⟨⟨Z1045,Z4156,Z1045,Z1045⟩,Z1860,(R (R Z2618 u52 52) u59 59),Z3570⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3787,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R u26 Z1294 26) u58 58),(R u57 Z2072 57),Z2788⟩,⟨⟨(R u6 Z648 6),Z3921,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1534,(R Z2328 u125 125),Z3097⟩,⟨⟨Z911,Z4047,Z911,Z911⟩,Z1736,(R u57 Z2496 57),Z3375⟩,⟨(R u6 Z1076 6),(R Z1901 u69 69),(R Z2646 u123 123),Z3629⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1124 7),(R u70 Z1947 70),Z2710⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3833,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1449,Z2147,Z2819⟩,⟨⟨(R u12 Z752 12),Z3956,(R u12 Z752 12),(R u12 Z752 12)⟩,(R (R u32 Z1611 32) u64 64),Z2354,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R (R Z976 u28 28) u52 52),Z4114,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R Z1794 u107 107),Z2551,Z3456⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3733,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1163,Z1979,Z2745⟩,⟨⟨(R (R Z473 u76 76) u90 90),Z3873,(R (R Z473 u76 76) u90 90),(R (R Z473 u76 76) u90 90)⟩,(R Z1477 u125 125),Z2263,(R Z2857 u120 120)⟩,⟨⟨(R u65 Z830 65),Z3993,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1676 65),Z2385,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z1019,(R Z4141 u112 112),Z1019,Z1019⟩,Z1833,(R Z2588 u122 122),Z3517⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3763,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 (R u91 Z1255 91) 121),Z2022,(R u56 Z2764 56)⟩,⟨⟨Z622,Z3899,Z622,Z622⟩,(R u32 (R u26 Z1494 26) 32),Z2306,(R u121 Z2943 121)⟩,⟨⟨Z872,Z4013,Z872,Z872⟩,Z1710,Z2439,Z3328⟩,⟨⟨(R Z1054 u69 69),Z4161,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1875 u5 5),Z2623,Z3596⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3803,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u91 Z1353 91),(R u121 Z2096 121),(R Z2801 u120 120)⟩,⟨⟨Z656,Z3925,Z656,Z656⟩,Z1549,Z2332,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u91 Z926 91),(R Z4082 u112 112),(R u91 Z926 91),(R u91 Z926 91)⟩,Z1744,(R u57 Z2503 57),Z3382⟩,⟨(R u70 Z1089 70),(R u6 Z1912 6),Z2681,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1130 7),Z1952,(R Z2724 u61 61)⟩,⟨⟨(R u65 Z403 65),Z3840,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1454 u61 61),Z2156,Z2832⟩,⟨⟨(R (R (R Z791 u76 76) u96 96) u112 112),Z3966,(R (R (R Z791 u76 76) u96 96) u112 112),(R (R (R Z791 u76 76) u96 96) u112 112)⟩,(R u1 Z1644 1),Z2363,Z3231⟩,⟨⟨Z984,Z4118,Z984,Z984⟩,Z1799,(R (R Z2565 u52 52) u58 58),Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3741,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u32 Z1174 32),(R u71 Z1994 71),(R Z2751 u125 125)⟩,⟨⟨(R (R (R u12 Z553 12) u28 28) u44 44),Z3877,(R (R (R u12 Z553 12) u28 28) u44 44),(R (R (R u12 Z553 12) u28 28) u44 44)⟩,Z1481,(R (R (R Z2274 u76 76) u107 107) u112 112),(R u56 Z2875 56)⟩,⟨⟨(R u65 Z837 65),(R Z3999 u112 112),(R u65 Z837 65),(R u65 Z837 65)⟩,(R u65 Z1684 65),(R u43 Z2393 43),Z3291⟩,⟨⟨(R Z1028 u5 5),(R Z4146 u112 112),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1846,(R Z2593 u122 122),Z3524⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3775,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u121 Z1261 121),Z2033,(R u56 Z2768 56)⟩,⟨⟨(R Z631 u69 69),Z3905,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u26 Z1500 26),Z2313,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z892 u90 90),Z4037,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1721,(R Z2457 u44 44),Z3337⟩,⟨(R u6 Z1060 6),Z1883,Z2630,Z3613⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3816,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R u91 (R Z1372 u75 75) 91) u123 123),(R u121 Z2109 121),Z2806⟩,⟨⟨(R u70 Z673 70),Z3929,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1573 91),Z2336,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u91 Z933 91),Z4087,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1749,(R u121 Z2516 121),Z3388⟩,⟨(R u70 Z1097 70),(R u6 Z1920 6),Z2688,Z3652⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3713,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1146 71),(R u7 Z1967 7),Z2729⟩,⟨⟨Z421,Z3859,Z421,Z421⟩,Z1459,Z2165,Z2846⟩,⟨⟨(R u1 Z802 1),Z3976,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u1 Z1653 1),(R Z2376 u112 112),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z995,(R Z4132 u112 112),Z995,Z995⟩,Z1812,Z2570,Z3505⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3752,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1190,(R u71 Z2002 71),(R u56 Z2755 56)⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3881,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,(R u32 Z1485 32),Z2283,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z849,Z4003,Z849,Z849⟩,Z1695,(R Z2406 u15 15),Z3317⟩,⟨⟨Z1037,Z4151,Z1037,Z1037⟩,Z1850,Z2613,Z3564⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3782,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u26 Z1286 26),(R (R Z2063 u112 112) u120 120),Z2784⟩,⟨⟨(R u6 Z638 6),Z3915,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1529 u90 90) u96 96),(R Z2323 u125 125),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z898,Z4042,Z898,Z898⟩,Z1727,(R (R Z2461 u44 44) u64 64),Z3352⟩,⟨(R u6 Z1069 6),Z1890,(R Z2641 u123 123),Z3617⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3825,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R (R Z1427 u76 76) u90 90) u96 96),Z2135,(R u56 Z2810 56)⟩,⟨⟨(R u70 Z679 70),Z3935,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1579 91),Z2341,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u91 Z942 91),Z4104,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u43 Z1757 43),(R u121 Z2525 121),Z3434⟩,⟨(R u70 Z1103 70),(R u6 Z1925 6),(R Z2695 u120 120),Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3670,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1118 7),(R u70 Z1941 70),Z2701⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3830,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1433,(R (R Z2143 u44 44) u58 58),(R u56 Z2815 56)⟩,⟨⟨(R Z735 u75 75),Z3942,(R Z735 u75 75),(R Z735 u75 75)⟩,(R u32 Z1601 32),Z2348,Z3204⟩,⟨⟨(R (R Z973 u28 28) u52 52),Z4110,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1775,Z2537,Z3443⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3721,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1155 71),(R u7 Z1976 7),Z2738⟩,⟨⟨Z454,Z3864,Z454,Z454⟩,Z1468,(R u43 Z2181 43),(R Z2854 u120 120)⟩,⟨⟨(R u65 Z824 65),Z3988,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1670 65),Z2382,Z3247⟩,⟨⟨Z1003,Z4138,Z1003,Z1003⟩,(R (R Z1825 u44 44) u52 52),Z2580,Z3512⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3760,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u57 (R u26 Z1223 26) 57),(R u56 Z2014 56),Z2760⟩,⟨⟨Z616,Z3886,Z616,Z616⟩,Z1491,(R Z2302 u61 61),(R u57 Z2928 57)⟩,⟨⟨(R u26 Z860 26),Z4010,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1704,(R (R Z2431 u107 107) u112 112),Z3323⟩,⟨⟨Z1048,Z4157,Z1048,Z1048⟩,Z1866,(R (R Z2619 u52 52) u59 59),Z3589⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3789,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R (R u26 Z1295 26) u28 28) u58 58),(R u57 (R u43 Z2076 43) 57),Z2796⟩,⟨⟨(R u6 Z650 6),Z3922,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1536 32),Z2329,Z3098⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4078,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1741,(R u57 Z2497 57),Z3376⟩,⟨(R u6 Z1077 6),(R Z1903 u69 69),Z2675,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1126 7),(R u70 Z1949 70),(R Z2721 u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3835,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1450 u61 61),Z2148,Z2820⟩,⟨⟨(R u32 Z755 32),Z3958,(R u32 Z755 32),(R u32 Z755 32)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2360,(R Z3208 u125 125)⟩,⟨⟨(R (R Z977 u28 28) u52 52),(R Z4115 u112 112),(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R Z1796 u107 107),Z2560,Z3483⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3735,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u32 Z1168 32),(R u71 Z1988 71),(R Z2747 u125 125)⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3874,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,(R Z1478 u125 125),(R (R Z2270 u107 107) u112 112),(R u56 Z2862 56)⟩,⟨⟨(R u65 Z832 65),Z3994,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u65 Z1679 65),(R u43 Z2387 43),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z1022,(R Z4142 u112 112),Z1022,Z1022⟩,Z1837,(R Z2589 u122 122),Z3519⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3764,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 (R u91 Z1257 91) 121),(R u56 Z2023 56),(R u56 Z2765 56)⟩,⟨⟨Z625,Z3900,Z625,Z625⟩,(R u32 Z1496 32),Z2307,(R u121 Z2944 121)⟩,⟨⟨Z875,Z4014,Z875,Z875⟩,Z1715,Z2444,Z3331⟩,⟨⟨(R Z1055 u69 69),Z4165,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1876 u5 5),Z2624,Z3610⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3805,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u91 Z1359 91),(R u121 Z2098 121),(R Z2802 u120 120)⟩,⟨⟨(R u70 Z664 70),Z3926,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1560 u15 15) u27 27),Z2333,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z928,Z4083,Z928,Z928⟩,Z1745,(R u57 Z2505 57),Z3384⟩,⟨(R u70 Z1091 70),(R u6 Z1914 6),Z2682,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1132,Z1958,(R Z2725 u61 61)⟩,⟨⟨(R u65 Z411 65),Z3841,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1455,Z2158,Z2843⟩,⟨⟨Z792,Z3968,Z792,Z792⟩,(R u1 Z1647 1),Z2365,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z986,Z4120,Z986,Z986⟩,Z1800,(R Z2566 u58 58),Z3495⟩⟩,⟨⟨⟨Z141,Z3743,Z141,Z141⟩,(R u56 Z1176 56),(R u71 Z1997 71),(R Z2752 u125 125)⟩,⟨⟨Z580,Z3878,Z580,Z580⟩,(R u32 (R u26 Z1482 26) 32),Z2276,(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z840,(R Z4000 u112 112),Z840,Z840⟩,(R u65 Z1685 65),(R u43 Z2394 43),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨Z1032,Z4147,Z1032,Z1032⟩,Z1847,Z2594,Z3531⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3776,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u26 Z1274 26),Z2038,Z2770⟩,⟨⟨(R Z632 u69 69),Z3906,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1516,Z2315,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z895 u90 90),Z4039,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1722,(R (R Z2458 u44 44) u64 64),Z3339⟩,⟨(R u6 Z1063 6),Z1884,Z2633,Z3614⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3817,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R u91 (R Z1373 u75 75) 91) u123 123),(R Z2112 u107 107),(R u56 Z2807 56)⟩,⟨⟨(R u70 Z674 70),Z3930,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1575,Z2337,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u91 Z935 91),Z4088,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u43 Z1751 43),(R u121 Z2519 121),Z3390⟩,⟨(R u70 Z1099 70),(R u6 Z1921 6),Z2689,Z3653⟩⟩⟩,⟨⟨⟨⟨Z35,Z3715,Z35,Z35⟩,(R u71 Z1148 71),(R u7 Z1968 7),Z2730⟩,⟨⟨(R u26 (R u12 Z433 12) 26),Z3860,(R u26 (R u12 Z433 12) 26),(R u26 (R u12 Z433 12) 26)⟩,Z1460,(R Z2166 u122 122),Z2847⟩,⟨⟨(R u1 Z804 1),Z3978,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1655 1),(R Z2377 u112 112),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z998,Z4133,Z998,Z998⟩,(R (R Z1820 u44 44) u52 52),Z2571,Z3506⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3756,(R Z189 u76 76),(R Z189 u76 76)⟩,(R (R Z1213 u96 96) u120 120),(R u71 Z2003 71),(R u56 Z2756 56)⟩,⟨⟨Z609,Z3882,Z609,Z609⟩,(R u26 Z1486 26),(R Z2297 u61 61),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u26 Z850 26),Z4004,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1696,Z2422,Z3318⟩,⟨⟨Z1039,Z4152,Z1039,Z1039⟩,Z1851,(R (R Z2615 u52 52) u59 59),Z3566⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3783,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R (R u26 Z1291 26) u28 28) u58 58),Z2064,Z2785⟩,⟨⟨(R u6 Z642 6),Z3916,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1530 u90 90) u96 96),(R Z2325 u125 125),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z899,Z4043,Z899,Z899⟩,Z1730,Z2488,Z3359⟩,⟨(R u6 Z1071 6),Z1892,(R Z2642 u123 123),Z3618⟩⟩,⟨⟨⟨Z315,Z3826,Z315,Z315⟩,Z1428,(R (R Z2138 u44 44) u58 58),(R u56 Z2811 56)⟩,⟨⟨Z682,Z3936,Z682,Z682⟩,(R Z1584 u96 96),Z2342,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z947,(R Z4105 u112 112),Z947,Z947⟩,(R u43 Z1760 43),(R u121 Z2528 121),Z3436⟩,⟨Z1105,Z1926,(R Z2696 u120 120),Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3674,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,(R u7 Z1120 7),(R u70 Z1944 70),Z2703⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3831,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1434,Z2144,Z2817⟩,⟨⟨Z739,Z3946,Z739,Z739⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2351,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z974 u52 52),Z4111,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1778,Z2541,Z3445⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3722,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1156 71),(R u7 Z1977 7),Z2739⟩,⟨⟨(R (R Z468 u76 76) u90 90),Z3866,(R (R Z468 u76 76) u90 90),(R (R Z468 u76 76) u90 90)⟩,Z1471,(R u43 (R u11 Z2188 11) 43),(R Z2855 u120 120)⟩,⟨⟨(R u65 Z826 65),Z3991,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u65 Z1673 65),(R u43 Z2383 43),Z3257⟩,⟨⟨Z1004,Z4139,Z1004,Z1004⟩,Z1827,Z2583,Z3514⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3761,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u57 (R u26 Z1225 26) 57),Z2016,Z2761⟩,⟨⟨Z618,Z3896,Z618,Z618⟩,(R u32 (R u26 Z1492 26) 32),Z2303,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u26 Z863 26),Z4011,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1705,(R (R Z2433 u107 107) u112 112),Z3325⟩,⟨⟨(R Z1051 u69 69),Z4159,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1869,(R Z2620 u59 59),Z3591⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3791,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,(R u91 Z1349 91),(R u57 (R u43 Z2078 43) 57),Z2797⟩,⟨⟨(R u6 Z651 6),(R Z3923 u112 112),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1538 32),Z2330,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4079,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1742,(R u57 Z2499 57),Z3378⟩,⟨Z1079,Z1905,Z2676,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1127 7),(R u70 Z1950 70),(R Z2722 u61 61)⟩,⟨⟨(R u65 Z399 65),Z3837,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1451 u61 61),Z2152,Z2823⟩,⟨⟨(R u32 (R u12 Z758 12) 32),Z3962,(R u32 (R u12 Z758 12) 32),(R u32 (R u12 Z758 12) 32)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2361,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z979,Z4116,Z979,Z979⟩,(R Z1797 u107 107),(R (R Z2562 u52 52) u58 58),Z3486⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3737,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u56 Z1170 56),(R u71 Z1991 71),(R Z2748 u125 125)⟩,⟨⟨(R u12 (R u11 Z529 11) 12),Z3875,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,(R Z1479 u125 125),(R (R (R Z2271 u76 76) u107 107) u112 112),(R u56 Z2863 56)⟩,⟨⟨(R u65 Z834 65),Z3997,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u65 Z1681 65),(R u43 Z2388 43),(R Z3261 u125 125)⟩,⟨⟨(R Z1025 u5 5),(R Z4144 u112 112),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1839,(R Z2591 u122 122),Z3521⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3773,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 (R u91 Z1258 91) 121),(R u56 Z2025 56),(R u56 Z2766 56)⟩,⟨⟨(R Z627 u69 69),Z3901,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1497 32),Z2309,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z878,Z4034,Z878,Z878⟩,Z1716,Z2450,Z3333⟩,⟨⟨(R Z1056 u69 69),Z4166,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1880,Z2626,Z3611⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3806,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R u91 Z1370 91) u123 123),(R u121 Z2100 121),(R Z2803 u120 120)⟩,⟨⟨(R u70 Z667 70),Z3927,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1571 91),Z2334,Z3158⟩,⟨⟨(R u91 Z929 91),Z4084,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1746,(R u57 Z2506 57),Z3385⟩,⟨(R u70 Z1093 70),(R u6 Z1915 6),Z2683,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1142 71),(R u7 Z1962 7),(R Z2726 u61 61)⟩,⟨⟨(R u65 Z412 65),Z3854,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1456,Z2161,Z2844⟩,⟨⟨(R u1 Z795 1),Z3970,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1649 1),Z2372,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z988,Z4121,Z988,Z988⟩,Z1803,(R (R Z2567 u52 52) u58 58),Z3500⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3746,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u56 (R u32 Z1178 32) 56),(R u71 Z1999 71),Z2753⟩,⟨⟨Z590,Z3879,Z590,Z590⟩,(R u32 Z1483 32),Z2278,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z845,Z4001,Z845,Z845⟩,Z1687,Z2396,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨Z1034,Z4148,Z1034,Z1034⟩,Z1848,Z2606,Z3542⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3778,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u26 Z1275 26),(R (R Z2061 u112 112) u120 120),Z2771⟩,⟨⟨Z633,Z3911,Z633,Z633⟩,Z1517,Z2317,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z896 u90 90),(R Z4040 u112 112),(R Z896 u90 90),(R Z896 u90 90)⟩,Z1724,(R Z2459 u64 64),Z3341⟩,⟨(R u6 Z1065 6),Z1886,Z2636,Z3615⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3820,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R u91 (R Z1374 u75 75) 91) u123 123),Z2117,(R u56 Z2808 56)⟩,⟨⟨(R u70 Z676 70),Z3933,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1576,Z2339,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z937,Z4089,Z937,Z937⟩,Z1752,(R u121 Z2522 121),Z3432⟩,⟨(R u70 Z1100 70),(R u6 Z1923 6),Z2693,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3716,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1150 71),(R u7 Z1971 7),Z2732⟩,⟨⟨(R u12 Z434 12),Z3861,(R u12 Z434 12),(R u12 Z434 12)⟩,Z1462,(R Z2167 u122 122),Z2849⟩,⟨⟨(R u1 Z806 1),Z3981,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1656 1),(R Z2378 u112 112),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z1000,Z4134,Z1000,Z1000⟩,(R Z1821 u44 44),Z2573,Z3508⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3757,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1214 u96 96) u120 120),(R u71 Z2004 71),(R u56 Z2757 56)⟩,⟨⟨Z610,Z3883,Z610,Z610⟩,(R u26 Z1487 26),(R Z2299 u61 61),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u26 Z854 26),Z4005,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1698,Z2424,Z3319⟩,⟨⟨Z1041,Z4153,Z1041,Z1041⟩,Z1852,(R (R Z2616 u52 52) u59 59),Z3568⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3784,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R (R u26 Z1292 26) u28 28) u58 58),(R u57 (R u43 Z2067 43) 57),Z2786⟩,⟨⟨(R u6 Z644 6),Z3917,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1531 u96 96),(R Z2326 u125 125),Z3095⟩,⟨⟨Z902,Z4045,Z902,Z902⟩,Z1731,(R u57 Z2490 57),Z3372⟩,⟨(R u6 Z1073 6),Z1895,(R Z2644 u123 123),Z3619⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3827,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1429,(R (R Z2140 u44 44) u58 58),(R u56 Z2812 56)⟩,⟨⟨(R u71 Z726 71),Z3937,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1589 32),Z2343,Z3198⟩,⟨⟨Z951,Z4106,Z951,Z951⟩,(R u43 Z1763 43),(R u121 Z2529 121),Z3437⟩,⟨Z1110,(R u70 Z1935 70),(R Z2698 u120 120),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1122 7),(R u70 Z1946 70),Z2707⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3832,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1439,Z2145,Z2818⟩,⟨⟨(R u32 (R u12 Z751 12) 32),Z3952,(R u32 (R u12 Z751 12) 32),(R u32 (R u12 Z751 12) 32)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2353,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R (R Z975 u28 28) u52 52),Z4112,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1784,Z2548,Z3446⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3724,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1158,(R u7 Z1978 7),Z2742⟩,⟨⟨(R (R Z471 u76 76) u90 90),Z3868,(R (R Z471 u76 76) u90 90),(R (R Z471 u76 76) u90 90)⟩,(R Z1476 u125 125),(R (R (R u43 Z2191 43) u44 44) u59 59),(R Z2856 u120 120)⟩,⟨⟨(R u65 Z828 65),Z3992,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u65 Z1675 65),Z2384,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z1013,(R Z4140 u112 112),Z1013,Z1013⟩,Z1828,Z2586,Z3515⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3762,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 Z1234 57),(R u56 Z2019 56),Z2762⟩,⟨⟨Z619,Z3898,Z619,Z619⟩,(R u32 (R u26 Z1493 26) 32),Z2304,(R u121 Z2942 121)⟩,⟨⟨Z868,Z4012,Z868,Z868⟩,Z1707,Z2437,Z3327⟩,⟨⟨(R Z1053 u69 69),Z4160,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1874 u5 5),Z2621,Z3593⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3801,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u91 Z1350 91),(R u57 Z2081 57),(R Z2800 u120 120)⟩,⟨⟨(R u6 Z653 6),(R Z3924 u112 112),(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1543 32),Z2331,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z925,Z4081,Z925,Z925⟩,Z1743,(R u57 Z2502 57),Z3380⟩,⟨(R u70 Z1086 70),(R u6 Z1909 6),Z2677,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1129 7),(R u70 Z1951 70),Z2723⟩,⟨⟨(R u65 Z402 65),Z3839,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1453 u61 61),Z2154,Z2824⟩,⟨⟨(R (R (R Z790 u76 76) u96 96) u112 112),(R Z3964 u112 112),(R (R (R Z790 u76 76) u96 96) u112 112),(R (R (R Z790 u76 76) u96 96) u112 112)⟩,Z1640,Z2362,Z3211⟩,⟨⟨Z981,Z4117,Z981,Z981⟩,(R Z1798 u107 107),(R (R Z2563 u52 52) u58 58),Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3739,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u56 (R u32 Z1172 32) 56),(R u71 Z1993 71),(R Z2750 u125 125)⟩,⟨⟨(R u12 (R u11 Z532 11) 12),Z3876,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,(R Z1480 u125 125),(R (R (R Z2272 u76 76) u107 107) u112 112),(R u56 Z2869 56)⟩,⟨⟨(R u65 Z835 65),Z3998,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u65 Z1682 65),Z2390,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z1027 u5 5),(R Z4145 u112 112),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1840,(R Z2592 u122 122),Z3522⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3774,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 Z1260 121),(R u56 Z2028 56),(R u56 Z2767 56)⟩,⟨⟨(R Z628 u69 69),Z3902,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u26 Z1499 26),Z2311,Z3052⟩,⟨⟨Z884,Z4036,Z884,Z884⟩,Z1718,(R (R Z2456 u44 44) u64 64),Z3335⟩,⟨⟨Z1057,Z4167,Z1057,Z1057⟩,Z1881,Z2627,Z3612⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3808,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R u91 (R Z1371 u75 75) 91) u123 123),(R u121 Z2107 121),(R Z2805 u120 120)⟩,⟨⟨(R u70 Z668 70),Z3928,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1572 91),Z2335,Z3178⟩,⟨⟨Z931,Z4085,Z931,Z931⟩,(R u43 Z1748 43),Z2511,Z3386⟩,⟨(R u70 Z1095 70),(R u6 Z1918 6),Z2687,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3712,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1144 71),(R u7 Z1965 7),Z2727⟩,⟨⟨(R Z417 u75 75),Z3858,(R Z417 u75 75),(R Z417 u75 75)⟩,Z1457,(R Z2164 u122 122),Z2845⟩,⟨⟨(R u1 Z798 1),Z3974,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1650 1),Z2374,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z992,Z4122,Z992,Z992⟩,Z1806,Z2568,Z3501⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3749,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u56 (R u32 Z1181 32) 56),(R u71 Z2000 71),(R u56 Z2754 56)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3880,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,(R u32 Z1484 32),Z2280,(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u26 Z847 26),Z4002,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1693,(R u43 Z2399 43),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨Z1035,Z4150,Z1035,Z1035⟩,Z1849,Z2610,Z3563⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3780,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u26 Z1277 26),(R (R Z2062 u112 112) u120 120),Z2778⟩,⟨⟨(R u6 Z635 6),Z3912,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1528 u90 90) u96 96),Z2320,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z897 u90 90),Z4041,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1725,(R (R Z2460 u44 44) u64 64),Z3351⟩,⟨(R u6 Z1067 6),Z1889,Z2639,Z3616⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3823,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u91 Z1410 91),Z2126,(R u56 Z2809 56)⟩,⟨⟨(R u70 Z677 70),Z3934,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1578 91),Z2340,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u91 Z939 91),Z4102,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u43 Z1754 43),(R u121 Z2523 121),Z3433⟩,⟨(R u70 Z1102 70),(R u6 Z1924 6),(R Z2694 u120 120),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3718,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1152 71),(R u7 Z1973 7),Z2733⟩,⟨⟨(R u26 (R u12 Z437 12) 26),Z3862,(R u26 (R u12 Z437 12) 26),(R u26 (R u12 Z437 12) 26)⟩,Z1465,(R Z2168 u122 122),Z2850⟩,⟨⟨Z814,Z3982,Z814,Z814⟩,(R u1 Z1659 1),(R Z2379 u112 112),Z3245⟩,⟨⟨Z1001,Z4135,Z1001,Z1001⟩,(R (R Z1823 u44 44) u52 52),Z2577,Z3509⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3758,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z1215 u96 96) u120 120),Z2005,Z2758⟩,⟨⟨Z612,Z3884,Z612,Z612⟩,(R u26 Z1488 26),(R Z2300 u61 61),(R u57 Z2926 57)⟩,⟨⟨(R u26 Z856 26),Z4006,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1699,(R (R Z2429 u107 107) u112 112),Z3320⟩,⟨⟨Z1043,Z4155,Z1043,Z1043⟩,Z1854,(R Z2617 u52 52),Z3569⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3786,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R (R u26 Z1293 26) u28 28) u58 58),(R u57 Z2070 57),Z2787⟩,⟨⟨(R u6 Z647 6),Z3918,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1533 u90 90) u96 96),(R Z2327 u125 125),Z3096⟩,⟨⟨Z905,Z4046,Z905,Z905⟩,Z1733,(R u57 Z2493 57),Z3373⟩,⟨(R u6 Z1074 6),(R Z1900 u69 69),(R Z2645 u123 123),Z3620⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3828,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1430,(R (R Z2141 u44 44) u58 58),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z727 71),Z3938,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1590 32),Z2345,Z3199⟩,⟨⟨Z952,Z4107,Z952,Z952⟩,(R Z1769 u3 3),(R u121 Z2531 121),Z3439⟩,⟨(R u7 Z1113 7),(R u70 Z1938 70),(R Z2699 u120 120),Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313934 ok2313934)
