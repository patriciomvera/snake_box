import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2311898 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141304291885280) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 139652204838996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 46734412128323) (lf 123709890977949)) (node (node (lf 647199) (lf 3350935) (lf 647199) (lf 647199)) (lf 129205167038635) (lf 8560226109437932765320) (lf 9445746397716005191840)) (node (node (lf 819742003801809030) (lf 15704563818) (lf 819742003801809030) (lf 819742003801809030)) (lf 450611) (lf 62128917192783) (lf 61030211084331)) (node (node (lf 12684861589) (lf 17046683665) (lf 12684861589) (lf 12684861589)) (lf 68723570860061) (lf 6510288921) (lf 13503584176538449985582))) (node (node (node (lf 1089541) (lf 3178765) (lf 1089541) (lf 1089541)) (node (lf 127004935774371) (lf 131956697071716) (lf 127004935774371) (lf 127004935774371)) (lf 125908377215173) (lf 53332690034767)) (node (node (lf 401425) (lf 3342673) (lf 401425) (lf 401425)) (lf 4094009381) (lf 129207314784459) (lf 57731139018789)) (node (node (lf 101715631349911) (lf 12482723847) (lf 101715631349911) (lf 101715631349911)) (lf 4026826772) (lf 8265082710607389065360) (lf 1941613)) (node (node (lf 12819112095) (lf 102265856147496) (lf 12819112095) (lf 12819112095)) (lf 4228341807) (lf 123159866671304) (lf 141303419314353))) (node (node (node (lf 1368199) (lf 3162391) (lf 1368199) (lf 1368199)) (lf 26940786647049) (lf 1035941177416278150) (lf 123710025195727)) (node (node (lf 10134659219) (lf 3309935) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 3984911095072614334532) (lf 127558852591782)) (node (node (lf 10404224882845128286226) (lf 16107044871) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465886920854) (lf 46734814781461) (lf 68726792429613)) (node (node (lf 6509830169) (lf 125356540198966) (lf 6509830169) (lf 6509830169)) (lf 140200551866551) (lf 122610379350171) (lf 2072701))) (node (node (node (lf 630829) (lf 3309861) (lf 630829) (lf 630829)) (lf 6789194545579406164104) (lf 128106595147973) (lf 436900847076180000)) (node (node (lf 702645114753925252) (lf 12214902838) (lf 702645114753925252) (lf 702645114753925252)) (lf 1450033) (lf 7449731147) (lf 128108608659625)) (node (node (lf 1946378261) (lf 14227767313) (lf 1946378261) (lf 1946378261)) (lf 103916399583387) (lf 6376071191) (lf 139104396091597)) (node (node (lf 6644097059) (lf 116561655005256) (lf 6644097059) (lf 6644097059)) (lf 4026925088) (lf 68725718605853) (lf 69826438225983)))) (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 1026913085091496068) (lf 128657491050586) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 55530505183301) (lf 139103053766861)) (node (node (lf 1433745) (lf 3260741) (lf 1433745) (lf 1433745)) (lf 129205167022243) (lf 1663051) (lf 7181475939)) (node (node (lf 13745439023113) (lf 16912523388) (lf 13745439023113) (lf 13745439023113)) (lf 3959873587) (lf 62128917192777) (lf 61030076801067)) (node (node (lf 2214846491) (lf 102264782405656) (lf 2214846491) (lf 2214846491)) (lf 8389107757) (lf 6510288981) (lf 62129856946225))) (node (node (node (lf 565253) (lf 3293453) (lf 565253) (lf 565253)) (node (lf 100617059360931) (lf 16108011632) (lf 100617059360931) (lf 100617059360931)) (lf 8412670172895966150788) (lf 8523620447)) (node (node (lf 1450129) (lf 3342685) (lf 1450129) (lf 1450129)) (lf 11611234469) (lf 129207314768067) (lf 468429893160960036)) (node (node (lf 6789122479188201341064) (lf 14227767303) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34088551858214) (lf 696403) (lf 62129722712109)) (node (node (lf 14966579355) (lf 123156577386536) (lf 14966579355) (lf 14966579355)) (lf 4228309023) (lf 1794139) (lf 1085497268139327664))) (node (node (node (lf 79790579942186610048679940) (lf 3326231) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 468400752277356552) (lf 48933166964805) (lf 140202833862815)) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (lf 4228243499) (lf 15906480331) (lf 7584161893)) (node (node (lf 120407194837147) (lf 17046683655) (lf 120407194837147) (lf 120407194837147)) (lf 12416516248) (lf 396363501956268052) (lf 132507057873125)) (node (node (lf 123705863954585) (lf 138550679928886) (lf 123705863954585) (lf 123705863954585)) (lf 140200551833759) (lf 999920078253801626) (lf 8389361724))) (node (node (node (lf 1679505) (lf 3309863) (lf 1679505) (lf 1679505)) (lf 8560118009301034123400) (lf 114912455614601) (lf 123710025212121)) (node (node (lf 1677910035) (lf 13422862408) (lf 1677910035) (lf 1677910035)) (lf 3288703017) (lf 4058707078566841499718) (lf 132506789388489)) (node (node (lf 4093911069) (lf 15033171985) (lf 4093911069) (lf 4093911069)) (lf 855787295844155546) (lf 51682952757318) (lf 8855504637150434525356)) (node (node (lf 11476967587) (lf 15436677192) (lf 11476967587) (lf 11476967587)) (lf 5570601027) (lf 68725987057741) (lf 69826371108926)))) (node (node (node (node (lf 1597573) (lf 3260675) (lf 1597573) (lf 1597573)) (node (lf 30239321546787) (lf 125359358771296) (lf 30239321546787) (lf 30239321546787)) (lf 97926681079912863791333380) (lf 139103322218701)) (node (node (lf 1695879) (lf 3227975) (lf 1695879) (lf 1695879)) (lf 1053944579064422562) (lf 58829979607107) (lf 7181459491)) (node (node (lf 396330512580509704) (lf 1105937) (lf 396330512580509704) (lf 396330512580509704)) (lf 4094058533) (lf 114912858317001) (lf 486447590205374506)) (node (node (lf 2080595991) (lf 123155503644696) (lf 2080595991) (lf 2080595991)) (lf 139100906021037) (lf 6510288969) (lf 508967238281003056))) (node (node (node (lf 1613957) (lf 3244303) (lf 1613957) (lf 1613957)) (node (lf 6715398561535624495238) (lf 138554169589866) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5302198343) (lf 6376087631)) (node (node (lf 1812111379) (lf 3342687) (lf 1812111379) (lf 1812111379)) (lf 12685025453) (lf 5167996997) (lf 15638241477)) (node (node (lf 7969822190145161576584) (lf 15033171975) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091751) (lf 745555) (lf 68726792478797)) (node (node (lf 8191210140627843104918) (lf 131952670539816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705591) (lf 51133398278171) (lf 811091))) (node (node (node (lf 6198790635083801870468) (lf 3277083) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128104984289447) (lf 44535120437257) (lf 1144037465621381278)) (node (node (lf 46731190542357) (lf 1187845) (lf 46731190542357) (lf 46731190542357)) (lf 7449600047) (lf 15906611405) (lf 7047258153)) (node (node (lf 102815008776339) (lf 11274616849) (lf 102815008776339) (lf 102815008776339)) (lf 2287666513556575436826) (lf 121510599237781) (lf 139104127639781)) (node (node (lf 1008894837821472912) (lf 119859250413626) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4228358193) (lf 53332555817045) (lf 17249050813))) (node (node (node (lf 1417373) (lf 3260715) (lf 1417373) (lf 1417373)) (lf 10994520702001000833058) (lf 128107132035269) (lf 123710025179297)) (node (node (lf 2080563219) (lf 14630821978) (lf 2080563219) (lf 2080563219)) (lf 91882494582086001678942224) (lf 13893198023) (lf 1080992019110461640)) (node (node (lf 6241624093) (lf 1884177) (lf 6241624093) (lf 6241624093)) (lf 499771) (lf 51682550005782) (lf 62129856929871)) (node (node (lf 2751766563) (lf 139651399532616) (lf 2751766563) (lf 2751766563)) (lf 6644392003) (lf 105180088500219139439820828) (lf 140754602934462)))) (node (node (node (node (lf 1335443) (lf 3178761) (lf 1335443) (lf 1335443)) (node (lf 10846928735012546469894) (lf 138553498501216) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 125907571876035) (lf 9298154428528259072156)) (node (node (lf 927837191354318982) (lf 3244363) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315234859) (lf 120410416455883) (lf 57731139264549)) (node (node (lf 84122774184073) (lf 11274616839) (lf 84122774184073) (lf 84122774184073)) (lf 4026941476) (lf 123709085556937) (lf 15839617194)) (node (node (lf 6375596055) (lf 131951596797976) (lf 6375596055) (lf 6375596055)) (lf 138551150198940) (lf 123709622493385) (lf 141303419347177))) (node (node (node (lf 319495) (lf 3178773) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 139654889193596) (lf 1384489) (lf 1384489)) (lf 127007083520195) (lf 69825364451359)) (node (node (lf 3422740499) (lf 3342701) (lf 3422740499) (lf 3422740499)) (lf 15906349229) (lf 7315529805) (lf 128108608413863)) (node (node (lf 50029725442067) (lf 1884167) (lf 50029725442067) (lf 50029725442067)) (lf 104465954168998) (lf 6107586579) (lf 62129722662957)) (node (node (lf 6509830175) (lf 109963377180726) (lf 6509830175) (lf 6509830175)) (lf 69823216672799) (lf 423388948615217178) (lf 2072805))) (node (node (node (lf 630801) (lf 3277089) (lf 630801) (lf 630801)) (lf 128104447385737) (lf 3837319124235667931144) (lf 53332690051105)) (node (node (lf 86321931657363) (lf 10201636888) (lf 86321931657363) (lf 86321931657363)) (lf 11745452199) (lf 6376005711) (lf 62129453998121)) (node (node (lf 837756402579759250) (lf 12482723857) (lf 837756402579759250) (lf 837756402579759250)) (lf 270248416591036442) (lf 121510330671253) (lf 139104127639725)) (node (node (lf 3422855203) (lf 128655343566906) (lf 3422855203) (lf 3422855203)) (lf 4161241136) (lf 51133398294605) (lf 16980484285))) (node (node (node (lf 253969) (lf 3244337) (lf 253969) (lf 253969)) (lf 102816082665643) (lf 128107668971721) (lf 141302345474257)) (node (node (lf 87421443301523) (lf 15301910628) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833321) (lf 1712209) (lf 1080992018976014504)) (node (node (lf 14832345243) (lf 16107044881) (lf 14832345243) (lf 14832345243)) (lf 4094124077) (lf 729173) (lf 69826438324303)) (node (node (lf 3020234789) (lf 15436775508) (lf 3020234789) (lf 3020234789)) (lf 111063963566275) (lf 105181121531399715324264476) (lf 141304359002337))))) (node (node (node (node (node (lf 548869) (lf 141304291786976) (lf 548869) (lf 548869)) (node (lf 95119098552483) (lf 123159932829786) (lf 95119098552483) (lf 95119098552483)) (lf 55530505150531) (lf 121510733455565)) (node (node (lf 647215) (lf 3178821) (lf 647215) (lf 647215)) (lf 102816082649251) (lf 8560262138234951729288) (lf 9445746397716005126304)) (node (node (lf 819742003734659206) (lf 16107044869) (lf 819742003734659206) (lf 819742003734659206)) (lf 483379) (lf 53331750395977) (lf 59930565173323)) (node (node (lf 14832607389) (lf 17046839422) (lf 14832607389) (lf 14832607389)) (lf 499757) (lf 729161) (lf 1974385))) (node (node (node (lf 73733) (lf 3195149) (lf 73733) (lf 73733)) (node (lf 100617059377319) (lf 138553766936676) (lf 100617059377319) (lf 100617059377319)) (lf 7822338331541218279556) (lf 69825498701915)) (node (node (lf 663569) (lf 3178845) (lf 663569) (lf 663569)) (lf 7315234853) (lf 120410416439491) (lf 59930162274341)) (node (node (lf 119307817394327) (lf 12483354682) (lf 119307817394327) (lf 119307817394327)) (lf 1499191) (lf 8855378520966094717072) (lf 62129722712165)) (node (node (lf 14966595743) (lf 109962437656616) (lf 14966595743) (lf 14966595743)) (lf 4228341791) (lf 123159866671256) (lf 141303419117745))) (node (node (node (lf 1630343) (lf 3211543) (lf 1630343) (lf 1630343)) (lf 468400752277372964) (lf 1035941177349128326) (lf 140202833862875)) (node (node (lf 10403094675) (lf 3342703) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 14027432139) (lf 127558852591782)) (node (node (lf 10404368998033204142098) (lf 16107233392) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107875993) (lf 51132995510293) (lf 110016382146554406048989228)) (node (node (lf 87046200935750735069642768) (lf 15436529718) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551866543) (lf 122610245001371) (lf 68726792364093))) (node (node (node (lf 9887797121271134814212) (lf 3162407) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8560118009301034123428) (lf 110514274869385) (lf 436900847076114464)) (node (node (lf 954848892909928580) (lf 12482723845) (lf 954848892909928580) (lf 954848892909928580)) (lf 3288719401) (lf 6375989319) (lf 132506789404873)) (node (node (lf 4093878299) (lf 14228267092) (lf 4093878299) (lf 4093878299)) (lf 105015911211163) (lf 6376022039) (lf 139104396091565)) (node (node (lf 6644129827) (lf 119860189937736) (lf 6644129827) (lf 6644129827)) (lf 1597507) (lf 53332555767885) (lf 8523726942)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195139) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1026915284114751620) (lf 131956025983066) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 55531042054213) (lf 139103053766813)) (node (node (lf 1695889) (lf 3342661) (lf 1695889) (lf 1695889)) (lf 837765199746654370) (lf 58829979623499) (lf 6778806339)) (node (node (lf 18143619768329) (lf 17046683653) (lf 18143619768329) (lf 18143619768329)) (lf 3691405347) (lf 101553310987325458780586000) (lf 495455339820105802)) (node (node (lf 2214846487) (lf 109961363914776) (lf 2214846487) (lf 2214846487)) (lf 8389107741) (lf 53332287332377) (lf 62129856913457))) (node (node (node (lf 1122437) (lf 3326221) (lf 1122437) (lf 1122437)) (node (lf 127005338427555) (lf 16913318012) (lf 127005338427555) (lf 127005338427555)) (lf 8412670172896167501956) (lf 6510338079)) (node (node (lf 1712273) (lf 3162463) (lf 1712273) (lf 1712273)) (lf 12684992683) (lf 981897982156300482) (lf 486444291670442020)) (node (node (lf 7969714099905612644488) (lf 14228185172) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34088551858198) (lf 6107603027) (lf 68726792478821)) (node (node (lf 12819095703) (lf 125355600674856) (lf 12819095703) (lf 12819095703)) (lf 8523341879) (lf 52233044189267) (lf 1153054011597390000))) (node (node (node (lf 79791760533807327459983364) (lf 3162395) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104447402149) (lf 40136939708425) (lf 140202699612367)) (node (node (lf 1677893651) (lf 1105925) (lf 1677893651) (lf 1677893651)) (lf 7449468971) (lf 14027432133) (lf 62129454227529)) (node (node (lf 102814874558611) (lf 17046757502) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 414379549934518292) (lf 139104396091627)) (node (node (lf 123705863938201) (lf 139650191573046) (lf 123705863938201) (lf 123705863938201)) (lf 860289795624386718) (lf 120960977551514) (lf 68726725247036))) (node (node (node (lf 1286277) (lf 3162411) (lf 1286277) (lf 1286277)) (lf 8560118009301034107016) (lf 128107668906183) (lf 123710025212113)) (node (node (lf 30238650343447) (lf 14227767301) (lf 30238650343447) (lf 30238650343447)) (lf 62125695672361) (lf 14027448523) (lf 132506789388457)) (node (node (lf 6241394717) (lf 15033573472) (lf 6241394717) (lf 6241394717)) (lf 103366643761306) (lf 51682952757270) (lf 9298226494919463764140)) (node (node (lf 11476983971) (lf 128656283091016) (lf 11476983971) (lf 11476983971)) (lf 6644342851) (lf 68725987057693) (lf 141304358756543)))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 15436873824) (lf 30239724216359) (lf 30239724216359)) (lf 97926681115943859833552900) (lf 139103322218653)) (node (node (lf 1433759) (lf 3342663) (lf 1433759) (lf 1433759)) (lf 1417261) (lf 12175256455500821782594) (lf 13060772240729089523746)) (node (node (lf 396334361072549896) (lf 1187975) (lf 396334361072549896) (lf 396334361072549896)) (lf 4094058517) (lf 123709085573321) (lf 495454789460115498)) (node (node (lf 4228112411) (lf 125354526933016) (lf 4228112411) (lf 4228112411)) (lf 139100906021021) (lf 53332287234073) (lf 508967238280806448))) (node (node (node (lf 1105927) (lf 3260687) (lf 1105927) (lf 1105927)) (node (lf 8486285992611741450374) (lf 139653681234026) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5302181955) (lf 8523604059)) (node (node (lf 3422724115) (lf 3228003) (lf 3422724115) (lf 3422724115)) (lf 15906250925) (lf 7315497035) (lf 15638241445)) (node (node (lf 7969822190145161560200) (lf 15033491552) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015777091735) (lf 680003) (lf 68726792478765)) (node (node (lf 1318945) (lf 138549740404776) (lf 1318945) (lf 1318945)) (lf 69823216705583) (lf 423388948615282762) (lf 811059))) (node (node (node (lf 7379454313395251101828) (lf 3178785) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128105521160359) (lf 48933703852041) (lf 1144036915530023070)) (node (node (lf 5704458261) (lf 1089553) (lf 5704458261) (lf 5704458261)) (lf 11879702699) (lf 8707854109071898132676) (lf 57731139051561)) (node (node (lf 120407194820755) (lf 11275477032) (lf 120407194820755) (lf 120407194820755)) (lf 279256166205636650) (lf 14564368581) (lf 130307900350669)) (node (node (lf 1335331) (lf 123157785346106) (lf 1335331) (lf 1335331)) (lf 4228358177) (lf 53332555817037) (lf 141304224653533))) (node (node (node (lf 1679517) (lf 3309867) (lf 1679517) (lf 1679517)) (lf 10994736874783114616866) (lf 114912455598217) (lf 141302345490641)) (node (node (lf 3691175955) (lf 15033171973) (lf 3691175955) (lf 3691175955)) (lf 97318524526761) (lf 14966972619) (lf 1080992019110461608)) (node (node (lf 10805813403) (lf 1884305) (lf 10805813403) (lf 10805813403)) (lf 4094124077) (lf 1777753) (lf 62129856929839)) (node (node (lf 55528088969251) (lf 119860995244116) (lf 55528088969251) (lf 55528088969251)) (lf 13356277955) (lf 105181121531399715726983196) (lf 140754602934462)))) (node (node (node (node (lf 1597587) (lf 3211529) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 139653010145376) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 117111747289283) (lf 9298167940976408625308)) (node (node (lf 1187857) (lf 3342667) (lf 1187857) (lf 1187857)) (lf 3288703013) (lf 129206509478091) (lf 59930162520133)) (node (node (lf 101715094462613) (lf 11275395112) (lf 101715094462613) (lf 101715094462613)) (lf 4026941460) (lf 132505178579145) (lf 129758144315562)) (node (node (lf 6375858207) (lf 138548666662936) (lf 6375858207) (lf 6375858207)) (lf 138551150084252) (lf 123709622493337) (lf 141303419347153))) (node (node (node (lf 581639) (lf 3195157) (lf 581639) (lf 581639)) (lf 26940786663461) (lf 127007486189767) (lf 8523604047)) (node (node (lf 5570224147) (lf 3162479) (lf 5570224147) (lf 5570224147)) (lf 8707709976289488486564) (lf 6241755205) (lf 15571148998)) (node (node (lf 50031738724379) (lf 1884295) (lf 50031738724379) (lf 50031738724379)) (lf 104465954168982) (lf 1744981) (lf 68727060930637)) (node (node (lf 2214830105) (lf 116560447045686) (lf 2214830105) (lf 2214830105)) (lf 96114251522628260181950494) (lf 414381199000682522) (lf 2072789))) (node (node (node (lf 237573) (lf 3178789) (lf 237573) (lf 237573)) (lf 101716705222793) (lf 3837319128084159971336) (lf 53332689952801)) (node (node (lf 117108257235091) (lf 11274616837) (lf 117108257235091) (lf 117108257235091)) (lf 12819226795) (lf 7449747535) (lf 7047028777)) (node (node (lf 981871590655615122) (lf 12483436602) (lf 981871590655615122) (lf 981871590655615122)) (lf 279255615845777434) (lf 14832803989) (lf 139104396091621)) (node (node (lf 6644080675) (lf 131953878499386) (lf 6644080675) (lf 6644080675)) (lf 4161241120) (lf 68725718605909) (lf 16980353213))) (node (node (node (lf 385041) (lf 3309873) (lf 385041) (lf 385041)) (lf 129204361732267) (lf 119311039013001) (lf 141302345441441)) (node (node (lf 100615582834835) (lf 1884165) (lf 100615582834835) (lf 100615582834835)) (lf 797232803100295312) (lf 62127843434573) (lf 1925227)) (node (node (lf 10805813397) (lf 16107315312) (lf 10805813397) (lf 10805813397)) (lf 4094124061) (lf 5973385241) (lf 69826438324271)) (node (node (lf 55528357437477) (lf 128657088397396) (lf 55528357437477) (lf 55528357437477)) (lf 1613893) (lf 123709890978005) (lf 141304358904033))))) (node (node (node (node (node (lf 286727) (lf 141304157569248) (lf 286727) (lf 286727)) (node (lf 125905692598437) (lf 125358956118106) (lf 125905692598437) (lf 125905692598437)) (lf 55531042021443) (lf 139103053766869)) (node (node (lf 9961593105864873607174) (lf 3195205) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204361715875) (lf 8560262142083443769480) (lf 9445746397715736690848)) (node (node (lf 1253401) (lf 16107217008) (lf 1253401) (lf 1253401)) (lf 417827) (lf 62127843418185) (lf 59930565173291)) (node (node (lf 8117414157133615939732) (lf 92369177608216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 499741) (lf 729113) (lf 62129856946281))) (node (node (node (lf 172037) (lf 3244301) (lf 172037) (lf 172037)) (node (lf 127005338443943) (lf 139653278580836) (lf 127005338443943) (lf 127005338443943)) (lf 8412634141899923931268) (lf 53332690034719)) (node (node (lf 1187977) (lf 3195229) (lf 1187977) (lf 1187977)) (lf 7315365933) (lf 129206509461699) (lf 486445941139456068)) (node (node (lf 119309428007063) (lf 13422362631) (lf 119309428007063) (lf 119309428007063)) (lf 34638307680279) (lf 8855446076609906966672) (lf 68727060930667)) (node (node (lf 10671579287) (lf 116559507521576) (lf 10671579287) (lf 10671579287)) (lf 8523341883) (lf 119311240331416) (lf 1153054011597586640))) (node (node (node (lf 1122313) (lf 3227927) (lf 1122313) (lf 1122313)) (lf 468396903785332744) (lf 1646665) (lf 123710025195679)) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (lf 7449485359) (lf 13758980293) (lf 15503769766)) (node (node (lf 87421711769747) (lf 16912449543) (lf 87421711769747) (lf 87421711769747)) (lf 12416630952) (lf 414379549934633028) (lf 110016824881924623630434348)) (node (node (lf 88521357631641) (lf 128655075131446) (lf 88521357631641) (lf 88521357631641)) (lf 140200551866527) (lf 122060556427466) (lf 8389492828))) (node (node (node (lf 1286289) (lf 3211559) (lf 1286289) (lf 1286289)) (lf 8560081976655523119240) (lf 119311039013063) (lf 436900846807679008)) (node (node (lf 1237015) (lf 12483338298) (lf 1237015) (lf 1237015)) (lf 62125695688745) (lf 7449731143) (lf 132506789404841)) (node (node (lf 6241361947) (lf 14630469649) (lf 6241361947) (lf 6241361947)) (lf 104466222637226) (lf 5570617367) (lf 9298240007368016167116)) (node (node (lf 3615787041520735256611) (lf 123158724870216) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 4765294659) (lf 68725987057749) (lf 8523726910)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 1026915284316102788) (lf 138553095848026) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 55531042086981) (lf 123709890928845)) (node (node (lf 1302663) (lf 3162439) (lf 1302663) (lf 1302663)) (lf 1053937981860438178) (lf 50033081278531) (lf 6778806307)) (node (node (lf 18143619751945) (lf 17046741118) (lf 18143619751945) (lf 18143619751945)) (lf 3959840803) (lf 101553901283135817486237712) (lf 495455339820105770)) (node (node (lf 4228128799) (lf 116558433779736) (lf 4228128799) (lf 4228128799)) (lf 8389107757) (lf 5973385289) (lf 62129856716849))) (node (node (node (lf 1220741) (lf 3162383) (lf 1220741) (lf 1220741)) (node (lf 127005875298467) (lf 17047535742) (lf 127005875298467) (lf 127005875298467)) (lf 1630279) (lf 69825498701903)) (node (node (lf 1204243) (lf 3211615) (lf 1204243) (lf 1204243)) (lf 15906218155) (lf 1053955576194228418) (lf 486445941139210276)) (node (node (lf 7969822190145161576596) (lf 14630469639) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 30239925518358) (lf 5704933443) (lf 59930565189709)) (node (node (lf 14966579351) (lf 15436415016) (lf 14966579351) (lf 14966579351)) (lf 8523341871) (lf 52233044189211) (lf 1153054011328954544))) (node (node (node (lf 79791760605864921497911300) (lf 3195163) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 101716705222823) (lf 48933703852103) (lf 140202699612319)) (node (node (lf 5704425491) (lf 1089543) (lf 5704425491) (lf 5704425491)) (lf 4228243495) (lf 15906513101) (lf 62129454227497)) (node (node (lf 120407060603027) (lf 10200743953) (lf 120407060603027) (lf 120407060603027)) (lf 33539064487963) (lf 121510599237829) (lf 132507057873101)) (node (node (lf 725166411895472272) (lf 109963645616186) (lf 725166411895472272) (lf 725166411895472272)) (lf 1144019321196232862) (lf 122060489179290) (lf 17249050861))) (node (node (node (lf 1417349) (lf 3195179) (lf 1417349) (lf 1417349)) (lf 1400875) (lf 119310502125705) (lf 141302345490653)) (node (node (lf 2080579607) (lf 14228168788) (lf 2080579607) (lf 2080579607)) (lf 7583703085) (lf 14027448519) (lf 128108474212521)) (node (node (lf 4093878293) (lf 15301640209) (lf 4093878293) (lf 4093878293)) (lf 104466155389082) (lf 48384015122454) (lf 9298240007367613317292)) (node (node (lf 93469629776035) (lf 131954818023496) (lf 93469629776035) (lf 93469629776035)) (lf 5033746499) (lf 68725718556749) (lf 17181958366)))) (node (node (node (node (lf 1335431) (lf 3326211) (lf 1335431) (lf 1335431)) (node (lf 30239724199971) (lf 128657893703776) (lf 30239724199971) (lf 30239724199971)) (lf 112713432342723) (lf 8265136760400524181660)) (node (node (lf 1695903) (lf 3162443) (lf 1695903) (lf 1695903)) (lf 3288703019) (lf 12175328513094859710530) (lf 1876069)) (node (node (lf 396334361072533512) (lf 10200743943) (lf 396334361072533512) (lf 396334361072533512)) (lf 3422855189) (lf 132505178595529) (lf 130307900137643)) (node (node (lf 6375596059) (lf 15436283928) (lf 6375596059) (lf 6375596059)) (lf 103916332482716) (lf 6510288921) (lf 508967238012370992))) (node (node (node (lf 73735) (lf 3293455) (lf 73735) (lf 73735)) (node (lf 8486322024707362447494) (lf 138554572243056) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12027628456416746422278) (lf 6376087583)) (node (node (lf 5570207763) (lf 3178861) (lf 5570207763) (lf 5570207763)) (lf 12684992677) (lf 5436448837) (lf 128108474179749)) (node (node (lf 1269787) (lf 15301640199) (lf 1269787) (lf 1269787)) (lf 101717107859607) (lf 679955) (lf 68727060930661)) (node (node (lf 2214846489) (lf 139649252048936) (lf 2214846489) (lf 2214846489)) (lf 69823216705567) (lf 3468402267056396386330) (lf 679987))) (node (node (node (lf 237585) (lf 3211553) (lf 237585) (lf 237585)) (lf 128104447402121) (lf 3837319128084159971396) (lf 1843297)) (node (node (lf 5704491029) (lf 1187973) (lf 5704491029) (lf 5704491029)) (lf 11879702695) (lf 1695823) (lf 7584161865)) (node (node (lf 120409073901723) (lf 12214255633) (lf 120409073901723) (lf 120409073901723)) (lf 279256166205636634) (lf 14564368533) (lf 130307900350637)) (node (node (lf 2617548835) (lf 125356808634426) (lf 2617548835) (lf 2617548835)) (lf 4228259873) (lf 68725987057755) (lf 141304224522429))) (node (node (node (lf 1679533) (lf 3178801) (lf 1679533) (lf 1679533)) (lf 10994736881380318609451) (lf 128107668906181) (lf 141302345490593)) (node (node (lf 3691241495) (lf 15033475168) (lf 3691241495) (lf 3691241495)) (lf 132503030849709) (lf 14966972615) (lf 1049465172316979368)) (node (node (lf 10537361557) (lf 15704342545) (lf 10537361557) (lf 10537361557)) (lf 4094124061) (lf 6510288981) (lf 69826572574799)) (node (node (lf 3020202019) (lf 123159530176596) (lf 3020202019) (lf 3020202019)) (lf 13624713411) (lf 105181121531399715726917660) (lf 17114579134)))) (node (node (node (node (lf 1597603) (lf 3227913) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 15436906596) (lf 96218610196643) (lf 96218610196643)) (lf 125908377182403) (lf 1826911)) (node (node (lf 139273) (lf 3178833) (lf 139273) (lf 139273)) (lf 4094042157) (lf 120410282221763) (lf 59930162520101)) (node (node (lf 119307280507029) (lf 12214255623) (lf 119307280507029) (lf 119307280507029)) (lf 3355738132) (lf 132506252353741) (lf 129758144315562)) (node (node (lf 10805829787) (lf 139648178307096) (lf 10805829787) (lf 10805829787)) (lf 1564735) (lf 119311307448473) (lf 141303419347121))) (node (node (node (lf 1122439) (lf 3227925) (lf 1122439) (lf 1122439)) (lf 26940786663433) (lf 127007486173379) (lf 8523603999)) (node (node (lf 5570256915) (lf 3211631) (lf 5570256915) (lf 5570256915)) (lf 1433647) (lf 7315497029) (lf 15571148966)) (node (node (lf 50031738740763) (lf 15704342535) (lf 50031738740763) (lf 50031738740763)) (lf 101167352037526) (lf 51132995625029) (lf 68727060930605)) (node (node (lf 53328528777241) (lf 119858981978166) (lf 53328528777241) (lf 53328528777241)) (lf 105015911309487) (lf 423388398255423514) (lf 1876181))) (node (node (node (lf 368669) (lf 3195173) (lf 368669) (lf 368669)) (lf 128105521225897) (lf 3837319128084159954952) (lf 53332555735073)) (node (node (lf 117108525670547) (lf 11275378728) (lf 117108525670547) (lf 117108525670547)) (lf 12819226791) (lf 5302214727) (lf 132506789404901)) (node (node (lf 1286173) (lf 13422362641) (lf 1286173) (lf 1286173)) (lf 105016045559979) (lf 14295802005) (lf 132507057823949)) (node (node (lf 2886000675) (lf 138550948364346) (lf 2886000675) (lf 2886000675)) (lf 34088887386144) (lf 51133398294557) (lf 1153060608667254972))) (node (node (node (lf 647185) (lf 3244351) (lf 647185) (lf 647185)) (lf 102815948431523) (lf 8560262142083443769540) (lf 9445746397716005191888)) (node (node (lf 100615985504407) (lf 1884293) (lf 100615985504407) (lf 100615985504407)) (lf 1080961229026328720) (lf 53331750412361) (lf 61030211084387)) (node (node (lf 12684894365) (lf 16912449553) (lf 12684894365) (lf 12684894365)) (lf 8389107771) (lf 6510288969) (lf 13503584177088541573166)) (node (node (lf 6778331173) (lf 131955623329876) (lf 6778331173) (lf 6778331173)) (lf 46734143692867) (lf 123709890977997) (lf 141304224686305))))) (node (node (node (node (node (lf 286739) (lf 3162371) (lf 286739) (lf 286739)) (node (lf 774711505958748292) (lf 15436824666) (lf 774711505958748292) (lf 774711505958748292)) (lf 46734412161093) (lf 121510733455517)) (node (node (lf 1302673) (lf 3227973) (lf 1302673) (lf 1302673)) (lf 129205167055019) (lf 8560262142083443753096) (lf 9445746396616225063072)) (node (node (lf 18143619768341) (lf 16912449541) (lf 18143619768341) (lf 18143619768341)) (lf 417811) (lf 62128917192781) (lf 61030076801099)) (node (node (lf 1302559) (lf 100065759117336) (lf 1302559) (lf 1302559)) (lf 1024061) (lf 53332287332425) (lf 62129856946257))) (node (node (node (lf 303109) (lf 3260685) (lf 303109) (lf 303109)) (node (lf 127005875314855) (lf 15705358442) (lf 127005875314855) (lf 127005875314855)) (lf 8412670170696942895236) (lf 6510338127)) (node (node (lf 1319057) (lf 3277149) (lf 1319057) (lf 1319057)) (lf 11879686315) (lf 129207314800843) (lf 486445941139456036)) (node (node (lf 88520954912905) (lf 13422878792) (lf 88520954912905) (lf 88520954912905)) (lf 34638307581975) (lf 8855446076609906933904) (lf 62129722712141)) (node (node (lf 12819095707) (lf 119858042454056) (lf 12819095707) (lf 12819095707)) (lf 4228309039) (lf 123159866572952) (lf 1153054011597586608))) (node (node (node (lf 40134926082057) (lf 3277079) (lf 40134926082057) (lf 40134926082057)) (lf 468400752277372936) (lf 44535120453701) (lf 140202833862863)) (node (node (lf 84672462880915) (lf 3187075) (lf 84672462880915) (lf 84672462880915)) (lf 3154468903) (lf 14832738507) (lf 1908841)) (node (node (lf 102815008792731) (lf 16912539772) (lf 102815008792731) (lf 102815008792731)) (lf 12416630936) (lf 414379549934632980) (lf 110016824868412175078228012)) (node (node (lf 123705863954589) (lf 131953610063926) (lf 123705863954589) (lf 123705863954589)) (lf 140200551833775) (lf 122060556427418) (lf 8389492796))) (node (node (node (lf 1417361) (lf 3227943) (lf 1417361) (lf 1417361)) (lf 8560118005452542083208) (lf 128107132035271) (lf 436899747296051232)) (node (node (lf 30238247673875) (lf 13422362629) (lf 30238247673875) (lf 30238247673875)) (lf 7583703087) (lf 7449862223) (lf 128108608430249)) (node (node (lf 2214830101) (lf 14630920282) (lf 2214830101) (lf 2214830101)) (lf 104466222637210) (lf 6375923735) (lf 9298240007368016167084)) (node (node (lf 11208532131) (lf 125357748158536) (lf 11208532131) (lf 11208532131)) (lf 5033730115) (lf 53332555767837) (lf 8523595838)))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 139652607492186) (lf 1368103) (lf 1368103)) (lf 97926090784102505085681668) (lf 139103322218709)) (node (node (lf 1433735) (lf 3211591) (lf 1433735) (lf 1433735)) (lf 1053944578930204834) (lf 58829979639883) (lf 7181459523)) (node (node (lf 396334361072549908) (lf 1187847) (lf 396334361072549908) (lf 396334361072549908)) (lf 3959840787) (lf 101553901350691461298487312) (lf 495455339819909162)) (node (node (lf 6375612447) (lf 119856968712216) (lf 6375612447) (lf 6375612447)) (lf 8389107741) (lf 5973385241) (lf 508967238281003088))) (node (node (node (lf 1351813) (lf 3211535) (lf 1351813) (lf 1351813)) (node (lf 127005875364007) (lf 131957099724906) (lf 127005875364007) (lf 127005875364007)) (lf 4899528771) (lf 69825498701855)) (node (node (lf 1543675923) (lf 3318163) (lf 1543675923) (lf 1543675923)) (lf 11879686309) (lf 1679437) (lf 15906709733)) (node (node (lf 7969822186296669536392) (lf 14630838362) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34088551759894) (lf 5704933395) (lf 59930565189677)) (node (node (lf 14966841503) (lf 128654135607336) (lf 14966841503) (lf 14966841503)) (lf 8523341855) (lf 51133398278219) (lf 9445818463007429755056))) (node (node (node (lf 110512261243017) (lf 3244315) (lf 110512261243017) (lf 110512261243017)) (lf 97318121824393) (lf 44535120453641) (lf 1008928926708908190)) (node (node (lf 1946361877) (lf 1106053) (lf 1946361877) (lf 1946361877)) (lf 7449468967) (lf 14832738501) (lf 7047258185)) (node (node (lf 120409073885339) (lf 10201735192) (lf 120409073885339) (lf 120409073885339)) (lf 34638576115739) (lf 14832836821) (lf 132507057873069)) (node (node (lf 1008894837821505680) (lf 116560715481146) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1144019320927797406) (lf 1810525) (lf 17249050845))) (node (node (node (lf 1679493) (lf 3244331) (lf 1679493) (lf 1679493)) (lf 58827831861283) (lf 128106595147913) (lf 141302345490649)) (node (node (lf 3691192343) (lf 14630469637) (lf 3691192343) (lf 3691192343)) (lf 7583703081) (lf 14966989007) (lf 132506789159081)) (node (node (lf 6241361941) (lf 15302008932) (lf 6241361941) (lf 6241361941)) (lf 1548349) (lf 51682952658966) (lf 69826572574827)) (node (node (lf 1351717) (lf 138551887888456) (lf 1351717) (lf 1351717)) (lf 6644359235) (lf 68725718556701) (lf 17181958334)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 10846892702916925472774) (lf 131956428636256) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 117111478853827) (lf 9298167940976811278492)) (node (node (lf 1695919) (lf 3195211) (lf 1695919) (lf 1695919)) (lf 3020251173) (lf 12175328519692063694914) (lf 59930430972003)) (node (node (lf 88520954929301) (lf 10201653272) (lf 88520954929301) (lf 88520954929301)) (lf 4093943829) (lf 132506252353743) (lf 15839617226)) (node (node (lf 4228112407) (lf 128653061865496) (lf 4228112407) (lf 4228112407)) (lf 138551150198956) (lf 5973286937) (lf 508966138500743216))) (node (node (node (lf 188423) (lf 3326223) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 139654083887216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 113812943986883) (lf 69825364451407)) (node (node (lf 1812127763) (lf 3309933) (lf 1812127763) (lf 1812127763)) (lf 15906218149) (lf 6241787981) (lf 1062977070777794724)) (node (node (lf 32437539397651) (lf 15301927012) (lf 32437539397651) (lf 32437539397651)) (lf 105015642742935) (lf 6107586627) (lf 62129722662989)) (node (node (lf 53328528793625) (lf 102266795671606) (lf 53328528793625) (lf 53328528793625)) (lf 69823216672815) (lf 423388948615282714) (lf 6577340466))) (node (node (node (lf 368657) (lf 3244321) (lf 368657) (lf 368657)) (lf 128105521160357) (lf 3246987285079943315464) (lf 53332690051153)) (node (node (lf 83418980732527781374738436) (lf 10200743941) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819243183) (lf 5436465223) (lf 7584161833)) (node (node (lf 120409073868947) (lf 12215001142) (lf 120409073868947) (lf 120409073868947)) (lf 279256166205571098) (lf 14832804037) (lf 139104127639757)) (node (node (lf 2885984291) (lf 15436562490) (lf 2885984291) (lf 2885984291)) (lf 4094042145) (lf 53332555816989) (lf 16980484317))) (node (node (node (lf 918828892453732484) (lf 3211569) (lf 918828892453732484) (lf 918828892453732484)) (lf 96218878664867) (lf 128106595131529) (lf 141302345474265)) (node (node (lf 84022336846697872777953286) (lf 15301640197) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132503030849705) (lf 999913480378728646) (lf 1080992019110232232)) (node (node (lf 12684861595) (lf 15704662122) (lf 12684861595) (lf 12684861595)) (lf 8389107771) (lf 5973385289) (lf 69826572574767)) (node (node (lf 6778298403) (lf 125358553464916) (lf 6778298403) (lf 6778298403)) (lf 13624729795) (lf 105181121517887267174711324) (lf 141304359002353)))) (node (node (node (node (lf 873787397950718084) (lf 3260681) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100616656707747) (lf 128658162139236) (lf 100616656707747) (lf 100616656707747)) (lf 117111747322053) (lf 6510338139)) (node (node (lf 270353) (lf 3211601) (lf 270353) (lf 270353)) (lf 7315267629) (lf 129206375243971) (lf 55531981545509)) (node (node (lf 88520954929289) (lf 12214919222) (lf 88520954929289) (lf 88520954929289)) (lf 32988704571412) (lf 132506252353737) (lf 15772237994)) (node (node (lf 10805829783) (lf 100066832859176) (lf 10805829783) (lf 10805829783)) (lf 4228341815) (lf 123709622395033) (lf 141303419314385))) (node (node (node (lf 1237127) (lf 3277077) (lf 1237127) (lf 1237127)) (lf 57727649128487) (lf 927851487757353094) (lf 105785658228184424664121374)) (node (node (lf 3025491222364862709779) (lf 3285391) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3288719403) (lf 7315628109) (lf 127558852591782)) (node (node (lf 50031738707987) (lf 15704580202) (lf 50031738707987) (lf 50031738707987)) (lf 855785096552431766) (lf 51132995624981) (lf 68726792429645)) (node (node (lf 6509830173) (lf 123157516910646) (lf 6509830173) (lf 6509830173)) (lf 105015911309471) (lf 122610379350219) (lf 16913301716))) (node (node (node (lf 630813) (lf 3227941) (lf 630813) (lf 630813)) (lf 128104984289417) (lf 114912455614661) (lf 436900847076180048)) (node (node (lf 117108525703317) (lf 12214255621) (lf 117108525703317) (lf 117108525703317)) (lf 855780697969082534) (lf 6375989323) (lf 128108608659657)) (node (node (lf 2214830107) (lf 13422960712) (lf 2214830107) (lf 2214830107)) (lf 105016045559963) (lf 990910679573102740) (lf 132507057823917)) (node (node (lf 3422871587) (lf 139650460008506) (lf 3422871587) (lf 3422871587)) (lf 4161142816) (lf 68725718605901) (lf 2089087))) (node (node (node (lf 385055) (lf 3309887) (lf 385055) (lf 385055)) (lf 129204227498147) (lf 7969930299079227113608) (lf 8302034753247350751392)) (node (node (lf 711652314142883974) (lf 15704342533) (lf 711652314142883974) (lf 711652314142883974)) (lf 1080961229026295952) (lf 62127843434569) (lf 61030211084363)) (node (node (lf 14832378013) (lf 16912621692) (lf 14832378013) (lf 14832378013)) (lf 68723570860077) (lf 794713) (lf 13503521126143666798638)) (node (node (lf 6778363941) (lf 138552693194836) (lf 6778363941) (lf 6778363941)) (lf 55530236715075) (lf 139103322218715) (lf 141304291885296))))))
set_option maxRecDepth 524288 in
private def p2311898 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c5e1b883da900f15cc58b8807101225ca5abc30306e20c62404c7b912de202436386c912f602ac0548b510f9a1ea25aac6290fc52d4605580a90f592d2e05580a90fee1eb2404c7b912de1eec4b189770d1202a40528b4b03de07f4404895316a2099437286e712f6257c5a9c72316452d460448067041e0884113828d12ae0ca41ce839f06ca256a5a5c689015602a40528a970d4e1aa44af87210e460fec4bd8b4b0f5e12043fb87fd085a260c4b585290c5215a2403cb1712ee1ee44b786890f76258c2b9890f11a202ac054809b06de1f443ec8b33100e25cc40486a70e4625ec5a587ae90130c044ab87b5015202940f781fd062a254c2a4822704ca102c373895e900f1a243db831b063214bc296854101aa07dc0ff800b0d4a201c3968809169f20840314b33815602a436386c916652d3630e868296971b1c37186e512be254c0fe8a9696930c0c59fc5290f6d2c5e4bb897f167e2c5c4b5897712fe17945a487c50e421c944bd80ab01522cac3d44b4992fe25dc4b7872b162e25ac5a0c5e50f892c8e3678b22962f2d0458b8b2d8f7a258a58bcb170d8e25fc05580a9165a257c36a897b14aa2d1e39087a8965b14a429d85730b3e2cb44a74b41962e1b1c05580a900d2019c4b7876b0d921ea44bd4b178ae62c5c4af85990b3e258c4a78529165b258c4bf897701a61efc2a3854914aa1f0c1fd87210e4a0c844bd81ef0dd21ada58bcb170cde1954596897712fe234404d808b0112021c034806700ca11145a0896f0f7a258c2d2810514aa1c94399897b0ff6260c1cd8387165e176c2f789670b8e1714256801b003a1cc40318159051a208c1b2880d073a21543f383db0c7a070a5a2c30714d52d0e3f2839d06c92d0648788d101361a2439586a50d4e1f143e3840907fe0a84593c17100c6208440481f70622201c3db853500152c5e5938b170f7a258c3638b2d0156029c341861d0ae602942948b4112be167c4a780d30ad2152421683fb09012d0636380ab01521b543d6897a964f25dc4bf8b27167f258c3de896f167b1cac52a4a6b901229aa593cb2d0156029c341861d12ee25fc054806900ce2c9c2ed89670c86260c3f1876f12f61eac3d686af0ed52c9e2b980ab01522cdc4a7859f12be2c9c4b787c50e421c944bd8b2b0f5d2cee39587c4965b25fc2b9806900ca173c2a789630c3619dc596895f0b3e2ce64a78b378a522cd6069854696671ebc4bd4b178d8e02a44b78b1716631b244bd4b2d815602a459686c70daa25ec3d787210f892cb63e28977015602a4390872512f62cb43d74b2f870e1f22596c977164e25bc595c6dd12e52ca6069831a964f1a243958b22964b1c943e24b2388161a92590c0850efe20d445788c0912b231c44a439987ea13142144397873201c41cb4b1f844e09a258ec22b0d792c6e26784229633133c2144ad795ae2c644d186cd13cd2c6636c86cb13552c5e033806901561dac3d74ad795ae288258ac04702292b5e4f686d3136129de3058a769567167c342456195ae2acc2b04ab78dc61af2559cab711be2bac46b834315652c4e30e8af496232adc46f4b0f85ee1eb2586c43b0d752ace072833d044e23ea2b0c57911d6158446d8ab30da21ef447b4ab381ca009c0128023063a2aac122830111c6083c46f8341073a0f045594b0b841e1b12584c42d0d892c1e1078328960b0ec45634b0391fe1cac47b4b0191d62bfe2bc8abc95fb0eac3f24afb841e1af257cc20f06792bde3148af587561f9a579c2ef04912bc655588e295df18cc576c3a50fcd2bae2c28ad7804e009455e88eb06420e1c3dd89069157136456b4837918e22aa40bc085102e20da574c37d06a92b9e284866495cb1ed42a44ae38a121172570c15706d91d763ae807695ab1d243d447618ec22b5256fc2270d792b761e0836695b70b7404c4ad98c5a199456bc4db0fc52b563b1807695a70c24194484b918e212a568c61d0fcd2b3e0d783ce959b1f9c27387e4959702140a1882f159323244264ac78c521f9a562c39d0fcd2b0e2b484e50fc52b063ba87e2957f18cc3f34abd8052009455dc5290a912ae61bb87c8953f00a40128a9e956f009c0128a98956b188c3f34ab38fce242a558c2cf0fc92abe013802506412ab62fd85c695570c0c554c027004a0c72553c5d50f91219e4628866954b10842434aa3885a15a2550c02700460922448c8c511212a7e2958548953b00a4011845909ae1172438c851117e21c254dc30306fa0c6254cc30106392a5e20586a8952b1cec39e806295272254463888295230a2438f4a8f8d121c8c3864a8d8d121cac3854a8b8992172a544c27906d12a1e3fb87ec950b1c8c3524a8381920c72540c1570b8d29fe20286a494fb03bc1954a7b9016002a53cc0cd0a8d298e00581ff14c529de304807694eb0e4c52e4a738e321c7c15c84c900ed29c64178a6f80c620344114a6d90120334535c807001529a6254871c94cf0354532c00b14c7018c40388c71041298636486a694bf20b4463889c94bb1d643ab807694b7129c52cc64b0b89295e39a8a55870e1f1a529c4f50ca1294620589e4886f10dc527c4a307f129361b185c69497002c042880b119220ba524c82f0109291e18487b6948b0fd438b4a43844e1b02520c57f0b06279251fca1d0d9228a251ec57f142128ee2bc857f13e9) (ReplayFast.packedGroup 6 0x7ac1b24c57885a1aea62ac56b18a718743fa4c5185b20db2627c5190cfd297e52f8084989b0a241b24c4b8e6a1f1a624c5d50f89311e29889f28ecf0db41b2817714e51d763af875c8ecb1d9403a8766988b02144168874911b231c4464c438d4e1ab4345840e9883089c19c4c3f8d9a2e9a61ec22d06811da603980710ed130ee077856e987317ac3e481690cc130de1dc8c358c7a1f9a619c9a9142e286c4e982ef074a0f62309c43f09da1ea2308c6110c2601da618c6270cca30be26b8568985b01cc03a8394985715d45d04c2986ee2762613c4cd0a4130961848c23873e0ca256dc04115b530861e187ee974b161c2958ba4983f0c0c18089b6983b1a24513482d918e20b260dc3f50959306640287ec978b202c5e2482180c61dfc41088bb918e22ea405c96f02c618144b185290bfe28ec4b585cf0a8a0fec206840b080a151c40586291832260a405c95f12e6243c05580a5013623442b4856b0cbe198421680af09ae059c24084350dce223c4a988c91046202c031800b03f20e0c1828318983319a43e787ec982f021407b8833117e211a60ac3030631304e1e0834098230c0453e4c0585de1e5a56ac0ab01522b525f1c2ef07bd2f7605580a917c52f4656a896e977f006c0628b8c909b0eac4ab46198816115230ac39d0fc90d3e062836682c719a405580a700ca01a42e7896702c60d3c30a86190d0a30143ea87d318210d3e0b189670156029c05285cf069e183c4b5884d12f614c430f857f17b62efc4af894f0ad215ac21680e517b92cae0fe831c909b0d3c307896b0cd225cc543898312ce2cac4b7890f0136173c298861f0afe2f4437289530fc616cc2db86610fce15ac27080b70322057c1688085105e232442681fd16ae05025e8cbd1069d185e05580a9168d0d3e33480ab02c6029c03280690c2e1a144b3897f165625bc2e78be112f61fec4c187c50f921c841b7834e981f088435e4bf5808e0912595cb2b17892f3e36386d5154a257a59cc39d074a2f3a595cb3912f62cac5e84b3997ea1f4c3ea89670b9e2ce44af8c0f1823260c1a7c6330a620d3a607c16312ce19a405580a7014a01940348c0512d61854210847f180f10b45ffc5310c3e15fc2b44b3982c6259c33485cf180e1e0c5fa87d30faa259c2e7898317fe25ac30789630a5618cc1a7cb390b6e1f9c09a839d069e2f3a5ffc65510052fd60b189670cd202ac053806500d2173c342896b0c2a2fd44bd8c0f154a2ffc4af4aa5815602945524bf5815602a45fa4c0f92e61b7c4af80ab014e1a144b58bff97fe260c3118bda97ff02ac053868512d60294298861f0afe2ffc4af8421154611fa606c50908a9302e2c68544981311441244c07814e02ac602896b0c3e2ffa602c7f90d09300e30f8bda9803188c3f14bf9874a1f925f2c30306352a560f78b5690631a243534677906202120b1c96702c618cc600898282c72fe44b385310cee15cc487809b11a2173c60089830b6616dc3f187e70ad215ac16884e5032e0fb405b8085105e23244268823112e300c4b1860f12fe2f943e287c912f6058c54a4c03971215140b084b1028212541a787070f6d30065fc86770cd21fb25fdc6910f6d2fe64b3866900ca01a42e7896b0c2a185c5fd859d12be187c5fc898317ff2f6c543897a97f304145fc85cf0ae614c430f8ac7032e1f8c168890f013616cc2db856909ba02dc0428833117e211c57a80f697fb02ac05486c70f592fee4a7896b0ae6173c5dfc61f177d2fe6311857317ef14c42b54bf58eb61eaa5f9c3b10fcd2fc6298861f0ad52fbe284866697db006c0ab8b8c97d7173c3e44be981ca15ba5eecbdd02552f9e2e78b2e8cd319a45e2c5cf178919a6334808b010e1814307864e97cb02ac05487c517c71c843d54be18e6a1f125efc37712b52f762ac847e97b714242c8865e97b30c0418c4bd787a619825eac595177d2f4e0fe86a897a302ac05487ad0fa61ea25e7c36712b52f36069831c979707f418c4bc98b1e2cd259cc5b30f6e1f8c244870716712f1e3b78b398e2e25da334c08b010e2ce43348650978b2cbc4bf4b3980d2019459c861b0c86186259cc087011619a432785bf1672201c3eb871697870dc41aa4baf86021eda334c9630b9e029c0528669175e15e45e0cb89175b032409580d3129d2ce64b18579175e173c59c8579014e02945d64bbf838219825dec1fd06412eee1778246975f03944b185290c3a2eba5dcc579176f14a42b54bad975a04aa5dacb3712c52ece5d8894e96a71a245a94bb18af62cda5d7c5790ad52eb60648b88975703bc2b54ba9815602a43a587aa974f0bbc3c84ba5881615125d1c6430d052e862948544973f1dbc3f14b9d885a12025cdc6890e461a9a5ccc6cf152d2e5e0db8664972b0c2459f4b93845a1b125c8c22d0d812e3e2958546971b12b42e64b8b92c62e26294854695c7102c5714b878a121e3a5c2c5090f2d2e0e20486a4970314cc5354b7f8c3a17125bec0ef16e92dee39587c696f3179c5bbc52d0a5e29925bac39f06552dce344872d081a1a925b8c6890e461b243524b6f8376033c0874b6d8016219453dc8c910152036406840514f52dae0df8a7194e202125b4c42d0ad92d9e150829b07c12d960778b6386020cb25b0c0ef06592d7e180832a96bb033c18d4b5b81a62aea5acc1c10cc9)) (q (ReplayFast.packedGroup 6 0xecc5384d3d8a621eda69ccd391a6234ee68389b49a73341c4d44d37942a34d634487b69a67039419d4d31874a2b1a697c13f14c934b641e88249a57142422d4d298146027c3324d218b6e34842d9496792ce005c00980151149349e18185290ba21edc2b4865f1a4b0fbc26b8545088e12d468c4d2386061eda685cd0b028134862b4856b1a3606443db8141060a203c4274d1f831602dc0af81409a3b101421a4d1b8d1a345268cc4111106345e44684349a2b00ec26e84350016224a689c3030f6e0c7460a868b0d1a0354066837914d62d3c688c5e31a1f10342a24d0d9a0a2bb2685cac9149134263308ad90bc629c2683c371124d341668286290c66280a682ca1b0c3e283a681c27b0e35340627784f5090933fe1cf837707b133f6144876699f7141c2808a7099f327641cf835499ef22fc5bd88ca99eb271439589c099e706a40ad4cf1943617545074cef944a1b444da4ced84561b12675c28919321c62674cc990e2d339e04b84f30e3e246c1454ce58dc61aea671c1ad0201149e277852699c313d42214cd195da334266cccd919bf28cc3958a2499bb2fcc4e38b9f1389336e0d4815899b328cc6668a2499af022c043865099ab3074669c72b0d49334657a89b6999f232c45f8ccd8d121a92661ccc3145e1cac5104ccb8f321c5a664c1ad01fd331e20f847e998b06b40814053814a014a661c7250e6a287a660ca110baa281265fc92f138132de4c780ef137926462bf85851321245e62f8916925719a4301892a98bf0df43e3494b854e1c624a3c57f11e1250e45285d511e124fe35e86c508d61be249dc07302b124de02180410d8924ce38b891b0ed9081e0f48206925f07f454d492b8b7e181c48d8076922f245c3e2492786062f2a48fc39f07b1246e38b82ad0e3d081e1548206922f274c2ea89d0803f241400f491391da247a488c8e112352426484891691e323d448948d5921a2442465c9011195232647488c8918f236446348c591fa231245fc8f9117d22ce46e88b2915f239445748a591e2229204cc8d50131225e46a88969113234c444403d805600f2019c8cd006522060108880924700bc62f48cf85a632da029c02b00a501460158050809702740254049813a0122026c09d0099012e01a804a809300d4024404d806a013204cc8cf0131005e00b8098802b005404c40138026026200fc943003d247e495801e9237247c00f4917928e007a489c933003d24464a5801e919724fc00f48c9924e007a463c917003d231649d801e917f24dc00f48b39236007a457c923003d2296497801e912f244c00f48899222007a047c08f003d0236046801e8087010c00f40418082007a01ec03d003d00ce019801e9103232c00f40918122007a01fc03f003d018e440806280172204005484991022122042c8af0109204e4578812904f22fc4134815917e2052408c8bf102121b645f8888903f22fc40f4693918a1a4a407c8c5101d217e462885e908b2314422483d918a20f240ec8c5103921ae46488a490c7232444b485d919221b2420c8c910b920ee464883a906b231c4354833918e218a415c8c710811a4e4598692810b20d4042482790660212031c82b00c520964128062902b209c031400b902a002a409c81300152046408800a901f203c00546138086184a65ec7f717f90bc605082f08387027c0e140d7804a035a100c027040103de01b80f6842f00e410b42198072086210dc039043510d601d8434882300a4208440f8052103a209c0290825142e051850a8097008c025404980460122287c0a30a1d1436051850c809b008c0264c5f8552317a65bc0a9196d309e0558c2695ab1b7456a4ba98fee2ea258dc03116352c660188b188a4f02ac29344438086110a21fc043087d11060218440884f00c42134053807a014a290c0ab0a41149605585248a4702ac29140e1805a0382071c02d01c50bee05482fa85ff02a417f41cd814e07320e8c0a703a1014601e805094a706b452940ff807e03fa080c03f020108d60208234846301041184103807e040a211c03108450bf605482fc841b00bc10641cf814e073a11bc041046d08ce0208232885300c4214442580621092215c0310855082e017820a841300bc1044207805e081a62dc02d18b5306e2628c1a873300c41cc4cbb8b0a03bc197832b041e1ed45b486c2997316145d54cb7854e0bf265ac1c107b532ce0c1861b196301d41cd4caf8ede1f92656c4a70b8932ae58386bc9953129c38b4ca7958e27d2652c4a709ed31d663a89fc99470edc3f24ca18c522e7a64fc04f0265322631987e2905f1c542e54823991a1de4042882f1192208c64487330e62018a64ec27905bd326e0d4836699331d343a78076992f0a041b24c9582de1f22416c82d0109324e156828c99230a8c18c4c8f88b611741f28412991b17ac645c38f0f9132263e387c5071e0e342f48062990f0b441678328990b0ee4641c62f0fcd3206067838f063531fe1c787c918fb05bc18d482980c622bc4144c7b8c6631e6298856898ef1ec43524c7593f631ce39287c698e317544f94c6f841e03941964c6d903629ee53d800a98d7018c2078825110f23144434c6985860b041944c6786de0d92632c7b517552216464888498c71c8c4fd4c61885a1afa62fc1e904153176027812898b7030c0ba80e298b3) (q (ReplayFast.packedGroup 6 0x38fe175873d0f2138f60128027063d38ee136877704e621cc414871912e938e60518cfa9c6f0d640f882729c6b04bc098817b039d38ce29485689c630fbc21a4e2f8e2e1f4c2e24e2d86e2353a1adc0b106b5387670e85c49a6320f406b415f82be34c43e088009c57141c32f4e29906a09ca713c3a51b5938262be850917b605ac3324d319c1234c45768d050c3a286430285c71c4b04d418183a51785388e28287270f1d388613683529c3f083c5844e0b8ef2382a70ec1a90b95386e41388589c33199425b86609bef1b6c0238df69c2f08bc3624e1581ca0442709c3ef0ad1384635d8a1c9c1f05d406180e09c1b1ef45114d2b807600d4695892486f70c0c1bd4e0b83fa1b446a14e099a622bb468289f512d224c42d48d83074a1f9456683711595381e346868b097e2992565c30306360d541a980cd032a2b2a63ec40708690dee1bd8c7c9c0b12fc5374e03949221741394e0183e20c725aec30306f62d726ffc26d0e3137f6051809f0ccd37ee1bf87c705320d4a6a2c7771a8937e627e843108b537de45584e508b535361848d4c9bcb03740c24dcf897229c26dfc4c30a4133c61bb8cb4922f101c22e415f82be36fc48b8cf1157131c62f28c70922f36fc0af8917135237944d349179b7e057c6e78917140637b61be830315720d542d687e6922f0df460a81f106060c6c1bc892714060ecc1da896911e624c41a58917157212fc2f08a6f1052292443988b70c6e37b46e68d6115821d0a6eec5db1571373e6df815f1b9e379447789651bb9373e6f28965125a23bc6e74de58baa2ae26dfcdbf1bca26d46f8815e9beb065c0c6811288af13f421884569be7066c3138a489b8f064c6e34df186fa28044938def8f7a28926f6c0b1016a0d643db82c91ba537966df85a902be34c46f289a89bd72b240a14de98be2379e40a88a69bcb0df44b488f306062ae43e38c7d1bc712fc2f888a906f2018a6f0c0151165377e05880d69a5b34b406b4ddd86060df455c8c8d06aa1f9c2f4862f1b8d35762f48d5c9bb713946ecc56f0ad202ec07b4dd7815e14d42b54dd589fa19926e9c70504e5374625085209b9f2ae42f48c8d07660ed4181837d182a0de46e381f114de20a41ac8a4910e618b413988230fc5373660a83791b9707c45324dc98a6a02dc2b54dc786060de418d8815016221440a14dbf82be36fc6dc8a1a9b8706343304dbf82be36fc6dc8dc29b8b212c5a74dc386060df43e383530fca1c84380826d0e3228526dfcdbf02bd2b0e31d8ac29b831cfc5324dbf9b7e36e44d44dbf87660ed42d48db9126223cc4b48dbd86060df455c87c706f230546c1831b097e07c4066853f169e209440787b7109620d434781431b7709cc1ac4db98bca2ae26c8c62d1b211006416840114913436068811488032d3c2008a7a986713942b443eb8d1a1a2c53d415f9a1a057c50c83eb0f7627d21f5c9a914360e941b8892714222d5c0f8853b12d223cc498834b0fca1f9c51d83eb0eb630ca1f5c61d09ce0dc41f5818f07b536de50b876f142936d66b88b351b6714b42978a7a9b63197422e4daf83d60a2a6aac80f0322213c0a1415f82be34346988d55136936b61b88cb49b570e7c4e54d559302252448583030b5216246c1837906e22d5c18d81f1019a36ac6aa8d8702860d526aac589060626044a4890b06e20c6c06980cd16ae07c41bc8d83073e0e841d18d950c4e14a42b5856901ee10cc6aa4dab909e214440788150bc610026d4c629176d369e40b86771126211407b80cd086a369620585489b47027405082489b4304d42e34d9f88161b4c2a287b1152d366e16282cf048536562c48d9487d7360c18185a91b36173c53c8d9f0a5a15141f587b69b3f204440788510cee050c165835a9b3b151c2a58d6d081a2d3a6cdc7dd0b8e36661b78d929b2f20b45248b4f1ae210342a54d95905a19dc5248b4f1ae2100453c880e9a27162418181fd0da235bc6894a798a5e29e2200c52d080215126c9c13506a93646455865e9b1f03342a44d8d88161ab2438c14310e209ca6c5ca210ede287a6c4c27f0e31361e1b88d8583720f6a6c1c30306f635e606a831a82bf35e40af8a389b03005c009804094a70d0452986c49aff011c12347138e1a12cc389415f82be26ca6becac910ba09cc1ac80b1028535ee023845c82bf25f44a283a50fca1f9c273862f02bd35e66988d778f7628026bac7370a0e1e3a6a1c6890ef6350a0afc303074a0dc40af4d7383fa1ab2565c2cb1595057e18d835507b232d41ed80b102be0b8c06b883d0ced34fe2798c1a827b14ac2a285b70b661f9c3f1813d0962138469f4d718bce178c537437986060de26b7c31d0a831ec42a086a89adb14b42978a6a966b162c59a4d6b8a72203a6b4c74500c622e26b3c971127229c26b2c6db13cd358e0e0811288931124223865e9ac31a3c29b87b69abf174c6aec5030cbd356e3ad87a486f30de46acc1f90631355e124824703aa086a6a4c88d110534e6517850913d5349e15587189a1b34e46a486951a0a28ec6868a1b1402349c5074d559022211a6a9cd5313ea15dc4f24d538aea15f44f04d5189fa29c26a7c2ef07b135361d8832a9a9720e406b4d498f7a34e26a3c6d705de2e1220ec41d07f134e66828d3915da28926a2c2e50f29350e3538a490e5a29ba6a0c3b51a7f) (ReplayFast.packedGroup 6 0x1ac01087c1070e3e24640839b063232d44898b67073a0e7c1d383a9115e0d941b38dcf0bd2250c53781550f7a29247b88cf69b9f07042ca88d3119a00845ea87cb0cce13646e74f89870e2ca27c3c6271ba935f647080ef0b0207046be4f8587063ac27c1c7350f953e063b78a8e9eff08c43624f7d8e56333a7bdc1f914dd3de63bc882c9eef13c436243b987720cac0cc87e69eeb1cfc6b984bb0f893dce05881409ee313547ac4f6f86ca0b641464e5f871a397a7b6c409096e11527b5c6e711893da63648f678f7223e27b2c4bf0d593d8e0068011001e3d863dd89129ebf17b43e24f5d959637a27adc4e109270f9c2494c4b86fa312a7acc2870131370e3158dc29eaf03d42b54f558c9a17127a9c04d02213d463668e909b0f0e8c6c34f4f81ca2ee2641c3b519053d363ba863b0fd13d2e2bc8b889e930f7c0b483d89e8f1b844624f458ff21fb27a1c2e7190e1e527a0c4b5096e2e8279fcf3d07b605ac0b38b889e7b05c40b68b889e7706fc1c283da9e73083c036802b005e0af410982fd11ba23f437382649e6f187c32f4f3581aa151a799c39d0fe93cc63ba862d0fc53cbe07781c29e5b0b9c64387909e5718ec5604f2981de043a793c39f11c93c96079832a9e4707fc1c183189e430a8c5384f1f876e3c7664387e49e370a1c38c4f19965e242278bc3ab06513c5634d87c49e2735b4788c7b71e1f1a7c2a44f0d8a860c7234dc7b70d361512785c689167d3c260de86669e0f14c42d94f058dca2312781c5a1025d3c0628f84869dff1b4477ec1fd0d4d3bee3238a869df3192404c4ef781ca06cc0944ef583660f6a779c68b0d1a29aa778c06d005600bc133826b05aa0bf2777c2ef04853bb63468a64923f0bbc48f4eeb8a5215ec5d54ee98e6a007a773ca7903fe07dc772c0d51dc710342028a649dc313cc2e54edf834e0f2a76ec1a3039d20c63a083890f951d560ff88308ea71d543a980769db701cc038876a9db3053c2e54ed78c3a15a276ac5291da715ec7364ed187e6110a767c36d05560e6a766c36705560db2765c19d0cfd3b2617786d70f29395e2858e57113d3b1e1c581bb07c13b161958ead075220b273dc7c70f8a0e2c1c484b71cf53b0e3538ec18f660c6275fc3c106c93af6258840e9d7725ac00a801311e13ae62e385cd0306131c03b4a6383ee298a75bc38d0e821f1a75ac68d060a1eda758c03b14de3ac2759c37d06353ac62718eaf83362922756c32b059a0cb2755c533085e15b2754c0cb1d4f0c1c18d4e9b809e120a747c015002e00fa71ec0a3013a11744ae4e3b8c6e1f8a706c1fd0da220c26f1c52b0b6d35ee2cb8d7a9bbb14c42de43b38f76383209ecd131d1e04f44d883a50765371e6de835287670ecc3f3891911b625441be830315720dfc2f685ef14de0d547428acd032a29226dec1d7052e09ca1d9c8db12a219541d987e69b771b244d54d7d81a6043a6a0c1db04010ece1be830315721f1c1bf8d7d06aa1cec0b28de885970b2c524413d9d1e344c09e8d41076535f61be8303157216b41aa4d4186fa0c0c36b8ab90f8e0dfc71e83191d0a0dec390873b0e4a07c46a083531c761f926a0c37b06060df471e87e11d0e2d3c6e388350b5a36ea1d9c37d060619544a0890312f2249c1bc8ab90f8e0dec25f8829116e1d0c1d9870186a61c043f243b395720df43e384bf06f60ed41d98d410c6e36f46f1413d9d1e04f43f3892f07660ec41da87e3173e3a6c4b68d7d0f7a377209ec37d124e28843de89fd0fce25e448189410af20ecc1da83791b0636f42ed813c9d371dd41bc830315520ecc1d8837d0dae2ae43e3837b0e761e244128d4110ce3a6a752c5df0bc235026eecddd12c13a8e2bc8e329afb2a6c0f883791d42086c432830306fa0c6c55c837b1af93a8604e80a10dae091a74fc13f0276035a74ec37b15713a6e01a8d569d330b9c1ec4e978a52269274ac46107e61092749c3f709e210fa748c1fd17353a3e1818e711366254448c89b1074a0dc43f38e850fca2b343b789af1c0626ac3a88e219c421c62701c37106062d5c1a9835503ee07fc0ca8e029d1b22742854e8b806a00e449a8e8983fa0912743c0a301421e52742c3b31d071ddc3f24e819b4607f44b64e7f880e1152342c3eb0f6d19a634280a7015619a43434685814e02ac3424e7d807600dc2b64e7b8a16018c4504e798bb22992536ca6d169d39de20687371ae539c67388aec9ceb101c2ec85449ce339c41818941120625e41d2837106f22d5c18d835506a62b343f281f1032a02c40b082cb010a209c5248a7b10e621441398d61028539ce2c18dd89ce30e947164e6f86e22ca2736c0d30a9139ae3d885689cd317a439d87c49ccf17ac1c087c89ccb221c4124e6385d61e5a730cc391aba2d3a1bfc37f1cbf1cf43e34e5d85461f1a72dc7330f8d39661fa84c50849395e4428a6f03f6310a6f8c62917b5344e0af89b51a26286c6dc8df09cab1cdc39c8e45903a2092689c15f136a26044a4890b143639145008e551a26289272ac15f0f7228e2729c5291401394628384bd0f1d393e34787b69c9b14fc41287b71c971a3c4074e4582be3912724c42f1c81391e0df816f0cc139163dd8a389c8712ec6b94dd39c36070a0f1c1e31ba5371e414887306fa0c0c6e34e378a522a8a6e3ca9b1b8e38da720c5330ad1)))) (q (q (ReplayFast.packedGroup 6 0x15a45b6c43316da085a7b5c38306323d0e14d83d898ab07d411f85a111ea0044007800d0afe23b4294839d188a15a421688c511ea00c40158011001e0034373848109f2197c2e888a50fea193432580990d8708943614c45873a314a436c8e1060207d447a857f0a52381c46988cd176e15b46f986270cee224422b8ba107ca10d222bc8d3004219646b8838308272d9c18c43d38afe234c010831b1f2e2e2211fc8e103ea23d42bf8e071286236418088d3119a1674474823f074e31541e980070a6a03cc196856b0c4e3d0c33b43d38a7615fc46988cd188a206c6f98a49009213f42188f871bf2115c32f856907a61b3c25d8533107e21b42094c458a76234c466883b07a63e1c6228f6a87a706fc1e980d706353dae41d853b0022003c0068bef01ae3dac18d4bef80ba0e1418d83e102de2fbc1784c5591c208fc1d381f511ea15fc703894311b2234c466802d005608e41a28c551be629242188f871dee15ba62ac239068a0034008800f072a22bc11f839d03ea250c46c806d00d600b40158c5501ca04a47cdc1cf033a0d9c7c6c7bb0735315611f839d11c207d447a857f06022334010832d1d56084453d853518a908fe47081f511ea250c46c830100d600b4015832b01ca3cec11f8239068a04a4780c1b3039e06840ce8f00847f14ec008800f001a08fc7b5c387103f1eec484423f91c20c040fa88f50afe0cac07983291c0e250c46988cd063608fc1ec439591c207d447a894311b20c0446988cd0022003c006839f06e23dac48983950ae6167447483db037e06e460a831b15a60cac1ec80af047608fe11f8c6901ae20e441f882d103e01246fc4f6b9ed60e56036806b06960e541b888e1073e250c46c802d00563e327b5c8e106e230541cf8ad3041e07d429d802b0022003c006802f0b420f64170823b11ba3dac1324f0191c20044007800d07b62c5c1b78f009f332f9c4844f97870635c27cac30116e93e46143836c9c8b39140244f7b90be08027b6c5e5165d3d9e16c87189c3707847a14917850e0f0c1b648578bb62cba34cc38707b107d67b688ed11c219544a188d906021a642cf88e91c3624347bd8d791c0e07d41d38c6907be070c42a8857103a245a703c301075203d419541f591c20c047b688ed0022003c00685791286236434c859f1c3624347bd8d7911d214a446988cd03ea206c52484310ad215b426c80f308aa116c205840707fa012447c8e0706320e1c3dc89089c0f234c46680211b9707e46e541f591c20c047b688ed0af2250c46c86990b3e386c4868f7b1af223a429488d3119a008448b8819103a20b421885690ada13640798455080e0ff44128a7b070607d418c4d79870a35e248bc5790a52234c008800f0042003448b83870706242453784070a92033418b8e071ecd3dee47480110d8e1b5447e89050d7610fc3238f218ff61fb248bc57906360c6406688d3119a00847908a7b03e207d402489169e43234c01083fd085e2e8422a8459096e3dec0244327919a008419381d51f1508fe170820f005600bc363823f04ca237270dc94311b21a642cf88e91eda23b42bc852911c2195418088d3119a0eac1958f3f01ea3e4c79083db07b2070c6348e1a9e43238429485791f260034007801107563cfc180832b01ea3c8448480f311a6233401083831f22292453784070a920c5c3dc88f90d9e0fac54b4f938c7610c42b44f9191c23c761d583011e393c8647083ab0602234c4668021070e1f9452a8b2f06322b3464385ed1e41245e5378f41122d3e361ed8f271ed306cc0954f4390ce085a58bc39f162d3c9e47083010022003c00680e50206069419581ab073e3c061b388ae8d330044007800d11c2250c46c830100da01ac016802b0d3223e43dc890907360e1c780812b01ca040c0d2832b03560d9c7934f0192862364470806b0022003c00681b303920f6c1ce839f075622bc486836702b6373e32187f48d33250c46c8dcf068a3db434a87bf1ed23db4476857911c20c0446988cd00421a6418c831d16ae0e0c1c280cd1c0e10342028829104a21cc407868d0d4e3c0420588e89e031a3447083010022003c0068f01003e1c8c7c684f91e8609d40f2820f11fa3e3e37386bc9f1b00c40158011001e00347b584869c0f234c466802117421ab470386a89ed30044007800d1ed21b3c4828f0111911a664708f6d11da0c0429486990f6d3c06018802b0dde3c0234cc1f703fe23847b688ed0af208e429489430602234c4668031005600440078021001a1a7c345869d0d32152447e80d5019a29ec535881b169e01247a0845d11921b9c24384830a3e10b400f856d0ad23cb43c7819909ce29227b6c94311b20044007800d0a76166c7b1cf6312122f9c6be4dcf805a00ac006812f0266067c0814d7d806200b42af49438b0a23844a188f51afa0034008800f0602373c4848f89122603bc1c38ea9063232041958ead065a0ea40ea8f6c9f173aac53d4f6d8b9e234c4668031005a00842af87bd0b3223e447481ff0d9e3aac53d880f149220942188f6c9b9f23846e787bb11da034c2c78f8b07a63ca27c5cc1111c13dc61d58a7c9b9f0c04008800f001a2ca47b04d7d9afa2ec44764d7d8022003c00687bb1e31250e006800f0022250c48487bb1afa23b24a1c011001e003447081c10caa0c0446988cd00da) (q (ReplayFast.packedGroup 6 0x24143f787f50fee24241cd83871d7e2b7467981a91f3607d41e08f589f4b0034008800f006223e40fa802b005e23641a188b303fa1b445ab88af078223f41778243041e1b141a087f5085a039430e856e9ea71fdc3f7481f87121f1a017c00d0022003c0178913020a3d4c40f4f678c662e7a7a9c8fd0056295401888f903ea1cd4482834911cb1b9456f402f81a600c447c8fa3020a00ac017823906911b4e36988e4957700c447c88d300420c7419087b5070a15242068f66805f034c01888f9005e0c746bc81f71576103420584051ea500be069803111f2234c01087b50a9210342058405005e20645a7804d037604527a9c8d3119a00845a78a6f14d6206c0748f529f470e0c0ff83209f4304141a44f9d85d207ec121423d822608f41ef4f69806223e44698021097a3d9e202802f169d3c167b3823291d314c47ce48e583fa2cac3d98a9691bb0ffc34586a8805f23340108307005b0c14535402b80563da4474402b9e0a00ac35d88fc805700b4476852903ea10b42b688fd01ca10ec19d8f9f11ca0dc4782803111f200ac017839d124e237413582e107b13e7e0fa83bf077a02627b4cf050022003c006802d11da00c447c81f5005600bc3678f691f3d2be60728af89f3f2374133822711893e76319856a9f371f1c39589009e4f22ac2874f058022003c006802d11da3c9c4828f9b1e0a23727cdc6c70022003c0068f6911921b8c4624f69806223e40fe88d3119a00842058a971b3e35cc3d887b30d1a1a2c25f85491af235645364f278022003c00686c7006223e401688ed0f063c9c45986f303fa0bbc121820f1ed13c9e3c18011001e003479388c49f0f18747a74f2783ea01b4015802f1e4d104e2f284129e0306e45384b3585ce38e2209cf890f6a2cd219bc0e51e0100b619b865500220034007802d118e00c447c853b11a600843dd8909070e3e1c1ce83db0376104c4868b2f14aa2afc75b873f1bd1104e01888f903ea0f1c20987ed14ae1fec4824f878022003c00688c703ea3e1c486833b19921fd27c3c6550a7600c447c81f511a600845978a551d6e173c39f8d7d0b3223a47c38de91a662dba7c3c8d3119a00842988abf0bc23e4c1d68f63875e29c219bc011001a003c01688c711ea070419b881f03ea0e1c1ed8f01873a0cea19bc8f5005a0394007800d002201b403580ff199206ac0d28bf1114a1eec484839b0b8e0d9c2e78ab911c900b601888f9001e003400881f5005a00ac47e8f630b3623d47c3812901ca03f45f888a50f7624241c38b7b11960cdc19c822f1e02026219bc03111f207d40158011001e0034017839d066e0f6417082611166341c4578ac7078224327c3c1f500d6048c0e781a106753d8e007800d002214ec7b14f858bca2e827accef71eb13da60fa833d0d8a03942168f478a5215b2793c22718820bf41304f01894e1f1c62ac7210e2d00c6008800f001a1ee44848031121a31545974ef78c961fd262acc550f7a23b4006800f00221ee448485e50bb623d46e788a4806301b403587b907363c9c62a8011001e00344848ef7003e1ef447688d3119a00c4010802f14aa2cbc72f87210e7617bc2ed86b7169e229478083af074a0eb4457882d06ce0d9426a815505b2026279cc18d031e1f9a793c011001e00344628c5503ea0d0407287bd11da14a42bc8ef1961215b262ac39d0022003c00687b912123bdc00f8f27070e315403682fd03ea00ac0178ef10662099217ec2d705f93c9e1ce8f018022003c00687b912123bdc00f838707b20bbc7a388dc9def0044007800d1dee231277cc3c10fe93bde008800f001a1ee44848031005e1b7435b8df38e42295262acd4f116530c60d280fe969b1fe43f74b07860e1eda4a1ca5512110b0616682c083bf077c0ea831885830b041ec48e188162c8c3d8854890db17943e4445783662d32209c6471df10f4e2ed87c8872b14ac2ed8546847f0c0458341f583ea238411f890d15ee23d2193c2ef0a121e5211fc00d0022003c1ca88af03ea250c46c806d00d600b4015823f1dee0e74193891307a63e6c09543d3847e0034008800f064e244c6be806d00d63c9c3ed839a864f07d447a88e10afe08fc77b8c550602234c46680210a5235e4209832d176e15b44368df307a6115c0668ba1064e101c7c28318882714a40068011001e0e5445781f511ea23842bf823f1dee0e7462a8e071286236418088d3119a01ac016802b004203940958c450366073c0ce8c310cc20d9c524836f082635c277bc8e103ea250c46c830100d600b4015832b01ca3c040954c5591c2250c46c8301005a00ac1d38c691d5a0f7c0728f68847f23840fa88f512862364180823f11da315411c83451dee3ce41d3821306513ce6470830103ea23d42bf8d591af2381c46988cd004229246ca8d7114de08447a08329188a197a77bc5290afe00b4015862718623bdc5dc4d598706356262ac1f5047e168447688e111ea0044007800d0afe0c0446e8c55074e31a419483d9041e3ce41c388fd12123e7430e8a8698ab2374470830103ea23d4008800f001a15fc11f88ed1af216847038395115e01b4015802f18aa0cac19480f3041e3dac7c381d5063223f41b783870dce24241328f9d0c3a2a1c46782fd07860d927cec6e71f2f14a4630cc610ad13e1e294857f11a623340108d950c4e) (ReplayFast.packedGroup 6 0x3eec2b7856b177210b43d887b512c62b144a986c5041e089c1968956958b25bc5e28ac51f7b157c7dcc0c916552b164b783fb17a521364b9890f0156029446884451f7225bc5e28fbb109a1b1c37386e312a625ec562856f0ad61f8c21687b10a6a14cc3ba847f086a0fec44786a903e629ea562cfb9109a03944b986e312f61b9c4a986c7178a3eec4b7890f014e029404d88d11f7a253c09580c9158a255c07a80f31f7e33ac3f187770eea29240108a7a9f7f03247df4ac5814a029c09580c90dce254c36380ab158a11fc1fd8fbf83fa3ed27dec0e512e62f147dd896f0156029407780ed01d2255c5628fbd08fd2b1635c8ac506813ef6371897b0dce254c36383fb0fc6243c04d88d10eee1dd452483eb17a521367dc8bc51f7625bc4b9890f015602a4052809b11a201a42428487085a0fcc1fd84290ad215bc3d885350a6603943f187e7073a0b440cb884d129e30ec4ab8341044e254c36886a50d521c840f987a914f625ec3ba8a48909b029c052812b01b63abc4264fbb8156029c30e86290cfe25aa7dcc9730156029436f8aa5090a121c4b1842d07f614a405580a70ad21874314896b0cfe173c2a24fb78af2258c7d687bb12fd3ed635487b306393ece2428ed1090d3ec62218faf87ee1c5a7d6c7df0156029c043806700ca022c3e0838714aa2cbc5bd839b0e42173c4bb867f0c3a194c3f38b390b861c5a7d5c377136d3b5e3708ed69f531c8c3854fa785121c727d2c81711853e7e31487e30ad2139421a4e8385863a0a1c0c7c50f921cec1c08b4e9ad714dc6b54f9b861a1eda685c5bd0b66064c0b28d0a9f33147c2cc867c9f1b1b947b4c2250d793d8639f8b829eb3357432f866109fa05a4538491192ae0054009801712213d3e3e486598cb20f6a773c7e5159a3ce41628a489dc3277461189c89daf1b943b648e18b1a238275cc029004e1ab2757c6bd0d7610e411680429d1f018c45c87429c831a747604db59dc2171a6c0c575197935f64a78015002e004c4634d0986020ca267ec5070bc6026265ec1bf0bce1982486c7f912192cc665e8b3099e70bb45384ceb87ca3902674c36f07c131ae63589730ae61af456f820f12ae0d1c18083290b3a0e744b187f5193314a476b4c6b885a1aec4b9400d801a3ae25d1c00d1d1d1d4e0068752973b00346c04b89801a33aa55dc00d19f9023e006808e94ef0034674492b801a24aa046c00d011900fe006803e812300340484041801a0102021c00d008524de00689368ebb00343ae4611801a18423b3c00d0ecd29d60068c988ec300343b04a73801a29da03bc00d00ed29b60068a7294bb003452e4a63801a29d2529c529175d250e06981c100423e8c08a8db510360132482c6690a5215e405580a7014a0224043808b0b3e253c0698b370a92173c1fd890d0d06259c30e8569120a2e72486c0ab014e2e8a482c0d30a62243c04d88d10d8e2f242ec87b912de2406017895311fb1b9c4b948f9900a1fba47acee7171123b63db87c5191a0fa42f485e518d523660c080e091a7132425648cd8b3a04aa452c4c509551b4e0bb815885530aa414541f5801a07d2307c5890a8d150626c8eae83eb24dc46241b18c7a0ebc3f440998c52197a037c3870f9501b6206840514c501ae2b684e30ad500c60fd81f314c900be294854903fa0084202831d06421ecc1838f3d0d4e203c152882480570034020803f06020c0c4888c13115d00860fb8305063900461818d34801f034c369400d804215e40068011001e244c01085731afa3e642b98d7d0022003c006860f128d008601888f903ea0044007800d005600bc46c8343116607f4368802112021a2477f872b0e5e24247b0803111f21aa455d854101aa3da43db4021801a0044007803111f207d4015802f11b20d0c45981fd16ae22bc47e802106623e7c36286bd087613c44a186f880430034008800f006223e40fa802b005e23641a188b303fa2d5c457806d00d6294c03788a50e4232a478d809902aa00841b38f8d122500860fa802f11b20044006800f005600c447c834311661b447ac890d03fa2d5c45788d3119a00840c380fd02aa0d041b381b1041e0dbc0d981c91f3a090c19088f505c603543148d08914b00c447c86d103fa234c4668011001e00840068a550d4e1ab448487b30d1a1a2c3dd8d5906320c744768385081a29b2037c00d0022003c01888f903ea00ac01788d9068622cc0fe86d116ae22bc035806f114a0d9c0ad809501fa12ac482834092871c5c390874b128522960068011001e22947ac890d06de18cc01888f90022003c00681f5005600bc46c8f59121a0d0c45981fd06321ecc77f87210f6a0c8405988a516ae234c466806f0fce0ebc1d68717091212ac2d985bd09aa05bc6854a53801a0044007803111f207d4015802f11b20d0c45981fd16ae22bc035806f14a633cc1b3836f06321ecc77f87210e2e13cc2554a538c3a0044007800d03ea00ac01788d91eb200c447c8343116607f43688b57115e23f4036806b14a60dbc1cd832106321eec3d988ed1dfe1aa47a780d51ed20d041078f9c94a700c447c81fd03ea0044007800d06ca0d9c14381a90b8602643208a53120b1c5c10787210486295417789090e9624127acc00d0022003c01888f903ea00ac01788d9068622cc0fe8b57115e01b403583c11f4a))) (q (ReplayFast.packedGroup 6 0x243c04d88d112be167c4a780e901a62cdc2a483210042101403681fd14f605ac40d804d02290c96482898316661c8405580a71f9a1a0c30e86690ae61eec3dc880712c625bc3a5897b0d92240419286a706222cfa192c5290ad215ac487809b11a20fbc3f187e70eee1dd40cb8a4907d60c940748da6920b2ccc39080ab014e3f34341861d0cd215cc487809b0112021c468808b121a259c3dd87b912c625bc598890512be102c59188e10d5a2e84724868d019a03540ff8e789c0734244ab4bc785de0f82599c7b91f9a1f741b780ab015225bc59987bb12c61eac480c6690ae602ac0538fcd0d0618744b785290ad210b448780a5013623445e383fb081610344af859f0902253c0698900978f15cc2948569085a2ee407280a7014a152457280c9129e04a42cf897316871b1435d82530df12ce67e68089010e022c59c8967168618743ee87fd15812d0e7e689830156029c34187fd0c662b0259ccfcd130604243ee866f0ffa2b04403897b1672171c2e284a917f2256c0ab889705122d0a59cc0a71f9a02ac30e867f12de201c37d890f0136139c3f08777178e1c6425485c71c06256c0ab8fc8824b022404380670fca2fe41ce8b3912b6055c1b2828d18b204944b94afd8ede2bf2092cc3d0672049407f4fd1921e026c1ec83db1e7e0b9c6e94fcf90a6070a560c98315821ee44b74fcd8bfe058a7e1cadf12a52b067e1897b021215cc487809b06461f9c1d683af1f9a04142cf859b12be258c56085291772102c33b8549108a375c07b4fcd9f9a1eec2d24fcd873a15cc2cc89630a522ee42b480e5085a25cc36282271f970d2419d4fc98512225a572cb2901a62b927e3c78907b93eee14f83d89f730d04129833a9f6f0ea40da83da9f5b055c1b54df18e7e1f1266bc5df0f8932561c78c95064109d6487809b11a220945a7880f106a0c1413a81e498df1cac3534bcf8b661bfc3f14bb58212260a562c6e312e520260448087011617942ed896b0c86259a350c1570b9515961918aa5068a04244c186a1070e25fc2b2896b0ff219a22b2c10913061594350838712fe2d2c4bd838507060dbc70383010afe1ee440487211589202605580a501161eec40486bb0e2e0e641fb8b8b890e10fa562c90f11a23cb471c879707a232aa350c3010152029c0528bd9063607bc064826518de04aa2b2c3010212260c05380a50aca039409580c90d42258c562897f168f0e1c18d4ac596962cc44bd8bcf12dd1a862bc8b4706360c74350838712de1ee44bf4aa5814e02940438fc48acb04244c180ab014a15944bd86c90daa25bc4af8aa5090a258c216884d8af23d1a2b2c0ab01522d2c3d48df312fd04264b981090af215fc2c1896312d6257c2b28fb712dd1a4e30b8a548d0b02a40528227068609a22b2c6df154904264b9884d12be04242b286dd12f61a147248fbb0d262e2a342cac501ca159405380a50d0a0324095894f01a62cb2349cac501ca029405380c90256253c08489730aca1b744bd884d12be3eec2e78df117691a1608489730aca1b744bd884d12be335c0848ac512e6159437089530dba25ec34a890f11a22e7c3428e01101e1a4c29a80b90f6d1a164b981090aca1b744bd8ac1158a1b844a98fad0d0a38061828e009f5b243c04d80f10cee2eb63bb83ad0fd11a1648788d114f6210c426895f12e604242b286dd12f62b0434286e112a61b1c562890f01362eb407680470cee1ddc17287e9059a091a5d6c0f7032e062c5f1468592e604242b286dd12f61b844a98ac501ca21344af890f014e029404d88d101de03d4079894f025603243428fad1c922b045d68a4a9f5b04244b98565158a039405280a701de253c09580c90dba25ec426895f19af3eec5c5c5cf1be22e2a5d6c3b70eee1fa2342c30b1c01159656286850aca14cc29a87b50f6225cc08486c712de2f147dd884d12be2eb44b187e70fc60b440cb8cd709b61dd422a897b07f61b942af8fb912a5335e487809b11a2292453d81f70d520fec01080c90abd1a164b9896f178a3eec426895f158a1f9c3f182d1032e243c04d88d11f2615a45248677085a10bc19289570d8a089c75a8953101e07f4057830706390c9648788d101e60c943424bad81ca102c5a34109909a257c4b98ac50fbe0224043808b175a25bc5e286cf1f7604244b186bb085a10fc1fb85690a62259c3dd85c512fe3eb466b4fc395ea255a084c0e5121e029c052809b11a214a420585690a8a1524216842f019205bc6eb812b129e03bc084895708ba12dc360820f044e254c5e0c03104892eb64b98bad1f761ef44b1852918ae15a25d6c7b912fe21344af8ac5121e02ac054809b11a2173c3e287c90e420a945d687e70fc6065c16887a912f61dd46f8873b1492258c79e8a6e975b2b1407285cf02c6029c052862912d617ec5e08962968f029c0528529175a1522562cb4712c62b147e14fc5826604c406081029f8714a44b98fc198ae15b25a3cac5109a257c05580a91f82173c0b186051be225fc4bd8b470f893f0656289731f76315c2b74ac5958a2cb44b98ac50dba25ec37089530d8e21344af890f0136022404388d1011614a42b588e90ada01ac6d4863d1f76259c4b585cf0bfe15144bf8407088e1f243e282a51e7a29bc6a28a489be3173c0b185fb1be225aa7dfc04702212b163638973178a) (q (ReplayFast.packedGroup 6 0x234404589670a6213fc4bd86d5175615ac2b48e4912ae03b4074897308622b54107822712a6011c122824705ca29240f88a7a95ab19a405580a702c61a0c04580870ae602244b385310c3a15a421686c512e52a96107822712a6011c5dd44ff831e258c33480870112022c4b38531064a25fc05580a702c61a0c2cc895f0b36253c30e8573121e02a404d806711a201a45fe856b0ad239240748973085a2f743d587ad0d8a1f143e38ed70dba083c0b885df12a625bc0238bc082c7063c4b185fb02c506d63f381970ad5063e192897f036a13fc2b9859f12be14a40cc857b031d06661c585ef0f91063e0da84ff0ae614a40c78983064a25fc5618199020a1954487809b11a22a9456a881514de20b442c8b3903861f9416283de95ab0e243e387410e661cf44b7897712f62b544b94aa5836a0664192897f020a195404d88d110a62d3c0e1880987121f1c14f83e08af717b4203854489ff063c5da4199831e260c1d781990fcd0f7605380a500ca04cc09880c101c506660c7863d1305063e0da8105064a25fc2bd87fb12f615e42948aa50bde176c2f6880912e606645dc856d00d610b41ee819b031e0f7c17789530d8a083c113832f12ad0f763ef8655166e18fc41b87f5073a0f720ccc57b0af20c944bf81b50ff625ec55288090bda17bc29481050caa026c468819918661fd41ce84ff166e397c40a88591767070c1ef43dd864a25fc32a809b11a2214c5a781c307120f7259bc90f01362344562c2e719e513fe1ce80f50316255c1e0895b06ee3f1c3e3419992e615ec2bc832512fe06d43fd897b014e2a942e780ab101219fc2cf895f0daa176c2f685ef0a521f7c0828655013623445628b4f104a205441b881d10b206642b4842d086213fc07a81970316255c59b82ef12a62eb611386c4966f1e443e183dc89ff0c944bf8655121e026c0e1882d05ce1e443fa87c3073a0f720ccc6d50332159c31f84ff08b63b240244ac58e7a0bb43c84aa5836a15e45628973154a255c29480a7014a151c064812b0266039419a8ef0954b14a405380a50112021c1918565154a151c064812b01ca040c2b68019085a1b141298230958b06d443f857b0ff625ec192897f0cde167c4af840b12de2ae44ad89730fea0e741e08957158a254c1778698958b1b84458c23f0d7921fe2bc8ba08b4b0394095457b864a25fc294857b0b4a25ec5928977064a25fc044808701161fb430e864312ce16cc3e2848918a916962bd81b50cd2167c4af857316a225cc36e896f08162e822bdc32512fe02ac05385cf10121a0a1ebcf15082106d60da894f0af602ac05383d70d06173c59b43d787ae260c4a7857b064a25fc4048b3687af06d4334853b015602a41eb897b0f5a2b142d243d7929e15ec294832512fe39e456181b5121e02ac053809b11a22cdc72f85cf0bde17b45378683149218745d6423d83d60db20dac32512fe2ecc2f685db0bde14a44a7857b0caa026c46883d712ae03bc5d5856d00d621fc1c48063116206d403f83a70c7e2ac419741b58136243c4688b4f1d8a0c2c414886914de3ac4524832f036a08f410b48ad8eee328a43fc0ef00d62eac192897f0caa1f1c04d88d110fe0a7c0318a6f116222b47db863e915b243c04d83ab1dce0f6a43fc90f01360f641d383ab0752205c458863e87af0c944bf894f0af6021c044808b1766176c4b385ed0bde173c294853b0156029c04d88d11b4e22b404080831586260c3fd864312f619fc72f85a5105229bc43f881b07ae0e1c1ec832306060eea1ebc44505de254c02683d717c61f1a1ebc3d717bd2f8e39a896f0dda2b7c4b94bdf8af6034c08a48ad864a25fc4a7857b010e02240458bb30bb6259c2f685ef0b9e14a429d80ab014e026c4688fcd0ff6190c4bd867f0b4a111472f8a6f103622b407681b50ad6044c0cd8be3009922b604380890116259c32187df064a25fc32a890f0136227c4568a490a1618fc1738569085a2f7c764879512a61b1c521897297bf0b443fa83d907822f7a7e6c32512fe253c2bd80870112022c5d985db12ce173c294853b121e026c4c187ff021239e433785a51f9a2ce452487e512e60b1437183d91d5e0ddc540895a9f9b253c192897f176617b42f7809b11a229bc1c487c71f930a8c7c5c0d3064139e6076863d0ad5369e192897f1f12253a619c4e718652ce6487809b075a0ebc5244af3808e2bca599c4a91f912b061c483d892031364273878e864b0c941f7c7bb12c50c9619280a71f9a02ac3fc87fd1582187433f857313061ee44b7897b0c7618f432a890f01362344294890116720dbc1f781050b3e3f444af83ad0756102c75a8a490cee152442280cd01ee3e2a1f7c3250ffa1fe456087b912022ce40538fcd0156187433f857312de0dbc29d890f013623444a785a51d52034c572844506420fbc036490d9e1e2f32480c325014e3f3405587f90ffa2b0430e867f0caa25ec4c1863d0c761ee44b787211202167c4a786c9121a1a9c3d98bcc921b0c940538fcd01561fe43fe8ac10c3a19fc32a897b130618f431d87b912de1c84480859f129e11142948573121e026c46880d30a921a7c59f830700da0c441f7c3ef16dd240629d85730d92257c2d2840b1646238408289010d59241625485c49203243c04d88d1019a0c5c1f58fd1075a29221f7c5290ae6) (ReplayFast.packedGroup 6 0x254c4bd81fd1cee3ed41908bcd0486101414e87b30f6a0c0c18382e50a8e179c13a45a3824a02ac05280690d7610e42d18429090d164e073859312bd1e0662a848689ff039c4af84ff0b2725dc2c98b69044e254c36881fd0d1202ac0548e910d4e25ec39086e30f51164e087881e89ff039c4af810f0f7625fc27f859307f61e0440fcb6512ad1e06073895f121e026c4688b69045a2ff4113889712a602b40fe8c950d521ab475b868d0d1637022c9c08b010e04944b587bb12fe04244c1859501ce257c08780ab014a164c2168b6512ae2da435c8227090e254c2aa892f0f02256c3278ef88f031af434a8bc5044e3abc4a9892f12b62a040ab861d17d2031a2c9c4ff0f7625fc08489830d2a0224033808b00d21aec67286c50dce25ec499876d0e6a12ac38c8b2d1b5e07ac11887c706de2b7227fc7bb12fe04944b58089010e022c20b843907f212a424489670c3e14c42ea85b281cf04944b580e712f614240e085930cca18740848983021e1fd41ce8e03024a25ac073897b0a1207042c986650c3a04244c18cfb0fe9091630e87ec81cf1b3c08781091306041405480a509fe1fdc4bf824512a61b9456f861712ae207c07381ef068e09aa073c90f0136234435686a711ba1f1c20487b30d1a0e2c1968b4f01ce29aa122c6cf021e091227fc6cf021e02ac05487ad0dca254c122c0471d11043e107810f0d8e1af2087c10f12ae04944b58c3b12be164c10786c50d7a10b412286e512a60844109804708b6116427e83ff0f0213fc0894781921e026c46880eb01ce292a27fc125038225aa122c20f0d8a10b435e810f12ae04944b58c3b12be164c34a809b11a225ec28486f904721154204824512ee1c8c5cd878f0f2e0c9414d82cf042e21944198a6f10ea0c040de8bee848b30ec10786c501160914390871709c70fdc21f43258d1a0c92122c109024a25ac61d895f0b2625ec284820f0d8a10b43c782cf08aa102412243bb9f4a1e02122c79713061bec092896b013623440e082ed0cca199c30e89010fea1e041ce88bd048a0f6a10cc7230f1d043e61d895f021e011c11c812512d6164c10781050382044c07283490679043e08489831876257c3678323024a25ac2c9820f121e026c46881c119fa0d04072810f02262dbc06584ff059a086443288691066219c1f5887510fa369c0cd83bb010a0dc45ab84e709c613641f08b6708aa0bc47288a6e9b4f1b3c092896b013623443328e1908a220940ff86a889ff04244c18cfd024a25ac0e08105010e36b41ed895b06de13fa67ec12519f625aa61dc20f1876255c5b4c12512d604244c18ab70b2a1b145b480e5068233ee1ce83c11b5a256a5b4c695178a04944b58089010e019c0458069085a10e42b78bf116d218744b3852912c6171c2e287bb095a1db45968718987703bc107812512d630ec3da85951de130ee107832b073a04244c1812512d616543fa86c50c3a10b461d4b9b8d922e6a679c1250afe25aa651c3fb0d49315624283f308510426084897297c70a7c15283e0967318b46ea478d8c5e19a61d787e6848b05c45374109824a25ac1228be317fa1a54487809b11a218a42bf81090cd225ec3ba877718aa328c08281c117aa168c332853b0a0e1e343c383e107be05c41d78b3919f622141508c429947257c084812512d615fc314824517fa026c468894f0b3a258c2948cbd19fa15a421686bb0d8a1b9c107895305de3e741238a6f1036012a62ac97b024a25ac2bf8323121e026c22285090b4e199408281b90cee21146ec842d0d762c5636282270df119a608481250fbe2c5437185a10f7625fc4008668962b2c544034bfd8d8e1b447e14be3824a2d544b54bdf8aea36a25e8c5d516752ed639c8b4e975720043d54b2d810e0194596801905120562596c08900ce225c0ab828a962b049405580a90f5a1ea43a58800848b09144ab432583aa1a9a122c12515ee25aa0c7c7770f2904960c78963024a257c2cc82451769049658a832512fe0494596895a966705ac1ed4b2d874a0ddc0c789630caa026c46881090b360f6c3e3894f03762ae455f83d9097e0a7c6f44125824a2c564c18245848a1fec5d54821870e058e180831a824b09143ef83250ffe1e0c4bf882102c6063c4b18655121e026c0448087011604242c1859b0cde253c3f187e5036218ec319839d075a2ce4416896710d621d42e28a81024a2cb43e484bf0be20174763816f02d62c541784b2d813623441b7838b07120d945378731166625da092c163048a19bc54085c5064a25fc3f283ab12ae0e743e3836f024a2ccc1b24821904225dc596832512fe091408489830ff625ec5e0c72514a92cb64038821864a25fc6f9832512fe09145d58bc10ff6260c596896f0f06063c4b186fb015602a404d88d10f5204242b9859b129e25cc37289531d6e37dc0fe8f751b3632544104b2d831e2cb25e0c0ab01521b1c3678bd0975725ec192897f031e258c3de8a5712dd2cde0b78de895ab17842ef8a6e954b0a2438c4245848a25ec192897f0cd302ac0548df30f55091619280ab014e058c34182450c86260c0c789630cd216644af859b129e1874043806700ca1b543f3839d12e62bd41d2895712b62a941a0839b09ff0d3c07f4245831e258c334859912be166c4a780ab014e058c341861d0ae6243c04d8089010e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c30c4c678d122dec3958b3b0ef61a9c7b081710542205453788a7149218bc31c85f098ab1b7c35e4c3b873a2b42618c14f06d53036140871897fb0b5c3d44bef834e171a5f4c83310b52f761c482ed07b11f2e1c58b330f952f165a7882d06023cb25d4c37706122ae462f837f15a60d541a984bf02ca1c945a782c103ba38a20cac5bb0b6606547b947af8dde1eba5cec04f08fd2e1e17a87aa96d71a24591425b80ca096c0284b6989d636fa5a8c0f901192d2e15382fa966308bc35e4b2d835e1af435d84f509fd2c3631e87e7032e15c2572c7e70fc616cc16884e116412b8e11581ec95b71a246694a95898e12b2541c5751e6d299e4ea81fd1341299665f899e930706ac1e5497f8b9a17140bc815892f701c430d497793b61cd44ea46cb818a05622c3c6cb0816161c606497380ca004c5d1441393f2284c209899492df31c44fa85db140514b629681f714cd149627584c30a4925ae1cc85cd0b8a05e4267861a92c70194143876692bf0a044adc1810735255e1e387ee92a70f141b889dc929f019400a801700262422487c7210e2e330a47ec2d704d10496032812491c31ec4692413d8fbe04f2468c6fb19a91d563978754917b14c469048978146395a43ec6cb170d208e2c78ae48063009c018406d804e01b20afc7df02bd207e47d8d6690171a247d448078d9a39da2bec57d1bf11e061f68d1487e30fc468d45418146150214cc3e71d79078e14c81e285530b646d741e983d20aa2276c48309da121a349c065002a004c00b88c48d0b2c342d14617818a30c22d1c0650026005c00a89368b27036c06344ff80ca2b6a092c0151739026e4c687bb13350196092896b00ca026c4b743ef8bce151a1eec3871f150d3e3478dcc85cb185419c42618bca30aa0c7c38717b1026e3dc87bd013625fa08ec1b916d5042631185d50cbd039e065831c81573a0c0c740a998361712052c3c10671026e7b689628117006c0ac408983823ca2043c43f0d7501a61d58d0880cf1dec41140658212260c08e84ff01ce253c034809b12ae1eec3e683dd100e0194044806706760cf41e080a480cb0474084898309fe01a4073894f0f760f74403812512d6258c2c487d10136255c34a880b0112021c032808b01ca03ec5f88bb912ce18742e385c502b212a45968ebe814f15fc5f840a59b5e1c6204dc0a9073e256c1ce809b12a60c8c03480e7129e029c0528087060207f45ec831d06de0324094834f020502a604d895300d2039c4a780a7014a0c040fe80aa813713fc04d820f00d2039c4a780a7014a0c0419680e50252032443e83ee8137026c4ad80690d2a02a4052826103de0c04172839d1246319c5ec42e5814a02a4034826103de039c4a780a701570cac0728a830251026e03480a9014a0e7c1848329041e2a54130406981ce253c092896b014e0294034895b0156255c184839f06520cac07282e512a62d5c1b88b1703ee0c6c16081bf019202bc09585930c2e026c4af459381ce035c41c8833042d0b9611c83448157039c4a783431a0e254a034c2e50212260c08e84ff0fee25ec073894f00d2255c1a183c112a607f41778243041e0d0407287bb12c6314c5dc406986461a5418083450472164c4b18d790d0a026c4af88fd015602940348780813704944b58589023a04244c184ff0fee25ec17280e701362344205850908ba168c72a80488d0b0c040848983023a13fc1728d79024a25ac2c48323068a08e43fb897b01ce026c468887d112e1cdc39c8a6f1036012430b8ae312bd185e084898311fa31aa2c9c7bb09ff047409284ff0f0620122b2c32d063602bc06b44ff92fe25ec3498a55070e33cc27f81fd12a61bbc4af86a305ca1cfc3a080e7024a25ac04d88d10f9232344148a6f10f6206c13a80491b6113fe39f874101ce04944b5809b11a2325418c83210f92205418385e5107e035a172c0e7129e04244c1812512d61b1c36786c916621b444b9895f12f625fc4a986170d0a255c2b2859d1682258a08ec11d0d8e1b2427f411d823a25fc1728a54823b207c4af811d12a61eec4b1859312f604244c181fd117a0bbc68389570486256c10783c106823e1c3f8411d81ce253c08e834312ae0fbc45ec59312f60c0434a880b121e026c4688d79117a1f741b78bd9063607fc0fb88970e6e1a745a78d6d0f6d22f61808d790e4221f444bc12512d61624487809b11a2033444b810f081a10140368bd90d4e0e0c7764897819a04944b5890f013623442f185430d5a1a940ff81f70d16299243ecd79024a25ac2c4890f013623440108fa3063a36742f18f13169d047643e88970f76039c4a783dd023a0cf41138972912f032404480a9014a01944ab8301063a07bc13582610dce1eec11b801901c521f6073894f014e029462e813301ca15cc2ce8963176e187408487ed1305207e092896b0b22164c4bd85090d2a202c073890f013623443dd8963081611742d187210e721f741b78e41152e07f40fb80491032206c6b68d710a89168e20580e7121e23445918d7311c21a343458049019a31b22c9c9730212260c5a580a901561eac39086e512a62ea44bb86891df913fe5a8897a85cb1cd45ee897a81cf039c4b9427587b60f8416182f0821f31dc2a240e78b261bec27f896301a604944b5858b01ce257c08781050d2a168c36386e70dc6) (q (ReplayFast.packedGroup 6 0xa0c0f6506587860f1400a505ba09209441ce83fb07323e9c2e281af002a13fc1e1905aa0c728c43918a34a0c30d7c2e5505f8fce41765128a3316e228da82dc2830c3a1b1c0f681ef20b31f9c51290171465412635890489f6f04ac7db505785b61c6282ac7e71459412600e8429073201cc82450538af22802824d04920a306bc0d385c8a09300640ac85ca9b6b0f241e3801484a309446da8095012e0f3281ecd1313ad05d60ba8158a0131b1c8194db5a07a094404a801907f6192c52d85c51b6a1264275813502b205cc3dd904908ea108433f900920a23062574ccc315d21a944ea5051a00e0e7436386ef209e2f4e5118bd31365413e81789d520970c0c57450098d8e1b8c373904b2012330c62f904d934235cc4ea504b945e288451a89b10e5635ca824c01d0d62109281ec6b12079411e097813102f6038a7dbca131f6e275a822c52913f1410e29489fca08327f45ad8998a07f14a44e75019a03227da81ec251012e02541cc8019003a10a40398159079a192c2e450358c3a40ce3f38cd884a31ac4128502fa00e1aa446881fd135d094681987bb206a13cc7d386c707f609448178c3b19b140d61289033205e007436385c50932129c21286e3206940ee3958efea06b1eec1fd9034a07340dc15d503599b20e745159035143a009c4688975127a381266cccd9147140de0f79035a00e1aa450e502f803a1b1c52c8a5b0932109437186ef200e0fec81750338d62007412883990d8e0fec21386e30dde40ca815d02b145540ce7d39031a00e40be4d68bd3143940b64da8bd314492eae17d8baaa057284c5eb89f8a04f28e43148a18a03f18a4509501b946e18a450b5007983a2872128c6b104a140162f2854484a3401400e8db5204e12642e184eb084a11d412890070cf90946802901b1b6a0d8c1af9027003a1264212814f00ee129c3dd83fb203e0944379501f8dce407c51a8a311446408e7a889b2a03f0e74363902319861b1c66c8629203e26a40fe8a10a05328bc4d88e0d1441409e80d87bb200a0fec7d385c5201618741ce86c7204540962bf8a1aa0471f9c66c501ba00a0fec1cc901aa04328d45188b9b1445407e66c86ad203b18a4508501b9f4e17142e5864106be404440187dca033179450850178d121aa280ac9f713f62dc44fe501394222dc450a500d932e2dc44c95005803a192c80685c509324012806c6b1201a0d7c6da500d8c9640343f6425184060aec12881eca023402c807ccc314a9403632583c1012a007400c88050b8a12642758399084a36d42cc855d08ee0d8c0a7867f020601dc0e6812f068a097412b82baa01728d4804ca3116e2288a803c499003a1ffc802c7bb20071ac42145001872601da211c4cb08453ffe0a7818106d53ff655c88ae9ff701dc53bc4a114ed3fe60d581a506d93fde0d280c502053fd651585db140d3e1e00a8f869fe71cd43534a9788162dcc296ca9714f2152c29685449fe336d460d85ca9fdf1eac3d282d3054e1bac17d4ab38a3e2aca360c2210d813fb635d86c50dc208c2722c1bf038239127f5c37716f534be37086bc827704ec6974fe985ba08c27f3c7210e3233d27f2c5d5165d3f8e07d83489fc30f2432487f49fbf14247644fdd83520db464d82ab05193f6e42581409fb3289c7ebcc7314513f5643d82749fa707041c38a5704e93f4611183409f9b07dc5354fc784460cfa7e1c6e71b613eee3238f449f6f36b44ca4fa98686014c09546c18dc21b027d2c37113bd3e2e16b87aa9f0f004c00b88d49ef338a417482489a1b06ec6864f738f5a1e9415982fa9e87217c4124f3789521c5a794c7250f213c5e1f184949e2b25bc3e44f138d7a08bc3424f03845e0f1c19c4efd80a63c0a65fc053025e04a433d85a097d304bc0948173039e19ec3f642c78c8a32fa14bc1d5058e0a5c5f44ef18ef63de273fcf411cfd3bb6113833c97af15fc31485e50f922f5c5634ed78f421e6415d4ec78b8e17140a784a100ed2fa610b8be9040138161c3869907b62954597829f1dce05ac7024c978722325a56ac3c70fe90ed67428ad5076a3a963ba8e3a876b0ed41bf8ea5105a0e0256ace8506fe1f9c5668639105a292456a83809d7b0ddc6394285850a0052758c6c50d7a1b7c21f4eaf874a0d4a10fc22d043e1bda748c79f0d0139de36f86849caf0e4c1c880769cab13d43624b218fca2b345904e51854a3eea714c2a11e85380e18582111e2d37e61b18cf29bc3287436889ac80cb288c36889b2801b01940064ba380ca2e8a3a9c0650ea52e260328b889577019455d4a7780ca29da00ac0650029004e0328012802f019400b475d80ca1d72308c0650c211d9e032876694eb019453a476180ca1d82539c06514e50146032805080ef019403b4a6d80ca29b252ec06514b9298e0328a629bab01941b283670502053c03b4dc18dc636c621d86be9b5f01940928013002e005402186be9b532adc35d843b09fd369e03286070c0601da6cec33902420d02637c68918dd359e1d58a3697530e7c5d44d2580ca297438c4d2180ca005c6f04d1b82f21b2a68ac3c30fe9326e0d78c9a99fb180c2e54cfb80ca00540098017115d33ce16d828a99ab13c41fb84aa894b0074252828c997f019425080770c0205242e34c77803603fa365c1a50d9531b60d78bee98d71b7435e46198b1a) (ReplayFast.packedGroup 6 0x289a054c6b1015113de32084f684a30b6c16b82ba8153435c52280a90b9e0fec12890390c0a42ea81cc0a904a2173c1fd9008a06f2dc44fd500990fe4052534c3c30c96005a128c0a90aae435c1fa8251015229a45399009205b0a0438e500994d209440548a73099e10ac37786e320d2435c1f983f507f61f6c1c890e10d8e40241e783bf002e0e7436384f70c3a40b2804c2db05ae40e2534c0a9099e10ac371825121ae0fd41f9906907f61b1c804896b0b9a18040aa836306be01dc53490371dae3e2c27b8016a013094486b83f507e641a487083fb148a4022870c3c3078a005c32584f6a1bf164c01e50dd8dd61bbc21250c1a182253a3edc1af0fb5436e5978a2aa1af02a42ab90d6994b192c65250d9a05e287286bc0a907f62c6458d86df0b9e435643f89f88827104c51550a7803612a485350d38c0201da849cab921261f12868c52913fd433e4e7813d1401433619590cb81de2622864c7c9145509463588250a18f28ec68989cf207e1512861c5cf216328ac856cab913ad231e2c285791319094612880a9118e425e2df8716918f094405484cf1d2a42b423890b10ab218146d38417118e425c86150c592ee1f12861d0c31b124312861c5cf20ae430a84bc5fb073a1b8c3778d13212e28b2862c1ab034e031c04648c7815242c446390bea18732946c4894f0026430645f8be1003d42fe30285fb18313ede4ee8a191b5a266a463c0a904a242b4238847708ea133c74a85cf148a10a42fd86070ab2181465286e3073a231c82b83cb130606847db50bd95722752463c39d07920f1c6da81cf129e004c67d8ebb0666231c1bb8f4f17a942ee82d87c52015422e8459054a15b133c72c90ad084942e668989d913aa27745338c6ea16f253c7bec017002a004c7be50b58d8a401a128c2510aae02a246ac57f14311f6e04a81a718361732128c0a907f60e645748b190036094446a85cd0d8e1f6c0d783cd035e17fc84647db835e17fc53985cf0c96005c27f82db05ae1b1480387db057607bc51d86a9206b2e844fb48d581522c648348ae907320e741fd86c711aa40d485a50098c3a0e7480450b5815242c658c8399215b006c853c2510b99429643f89fea147416c3e248d5803609442e786c70b9a06bc3f5864b09fe005c36282d7200e1eac82d87c5150909460bc81a702b102a635890a5215a31b485390b12146427c0548251073a42cc20b88d4a167396438b50b1a14e02a4857cc0d1d8d42b685080a8a157004c46a50a9995a004a853d0a318da0f34852c251015231b48518a5b002e004c27f80430d8a1a4a851d057015142861cc871681531ac405448d595a22352847ca81211e171284fc01309e61a8284ec5a3118931d63e485e518e92bae4ef8aeb1471426e7c3813d19f53af675e89dca133160c2bc89e0a12f2b1c4e9509593ba28e475ece7113652bae5198ebd146d235e57588d6a127276439289daa12328cc3928a36997340fc65c898897870c0c5e1433382560ccc09950799a26277a839c3031cdd404604b83ca8153404405482511fe2055c84785c50f7631b41ce83fb20e61b1c1e18a59002e41e2847cc1b07ea0242054d0110f7602a2846c0970ca1422e3738d12a1132724608899aa1032764831c9d514ce405a198c461210102a66368331079a02a430e90628153025c054508786de41c2840c3f3087d41f606280fea0f71cac706433184a20fec3638ff1034e0cc432587eb0c862fa483d82d70f5641de1fd9055201641866618c5ea0ab27644ea8b7113b52fa623884cb0a410cc67f881a704a2171460d84c507ea13ac04b84f1084a0244148847508ee03140a680770fda41441e581a702ea306433f81cd17d20cc41a186c50de541463d086ef04120e5c15d5011a0220e6483e907704a20fec82a85c520c21fac82888030c82420282ad011073241f42e290610fd6187482a508584120aea82ac39d07f641541ce86c70dca40b63f3902ca107003c4cb502d944a28cc344902ca0c341843ee507da0ee094483e8399073a0fec36390350b89420600b801320ff232c45f8b71003d41f61cc905107f61b1c52c907b802e004c83cc94f1efb232c7be88bea0ef40441cc9051073a0fec04b83c30b9617141af861d20ee1f7483a905ea0ef0fec839c61d20114046808839920a20f341cc8a590b9624ee00b8013127610a2808c0930732172c80885c520e6187416b809720d20e741fd905f0f5641d63fe8650a0e7024c3f5808b8fba30b40bb808b085140461cc85c520e640420bac0c302e940461fd9010a0e70b5c83483fb0f561b1c1ce87eb20692a165118a31150a28d2838ccc30f8d41be4f5858d13f541b64ee8d07136541ae213842b003624ea834c471099610aa824c4cb0f552ba623083f3084d09461288c6d002a2ba48349057209141a635a9068a0932ba482487bb04a2306c2e2861d18da00541e19063873a0fec80450598fce28e2574c25118da005457486b509fe005416d81ec95d3415c04982dd05b607b40f7801904a2306c4bf8ae9073a0fec363861d20b1416e661906314452ba682b82511b6a0b5c16d82dd0126412400e8019073a0fec3638c1b1fe2171409a81590fd601cc212846108e233b43d5900703da307c0f786a915d20eca824c2512092416c35a9069002a05540d785c9154a306a834c2dd20cf))) (q (ReplayFast.packedGroup 6 0x31401f4dab9b56277a8a2c9dd13a617944e75143a07245065aa8a12a27f2e7c4ed513da07a1f9289dcca91b3944e614281eca26f18a44e951358c8a43d42e35133894e19042e2408b8d62022a898c5c70b96192c60d512f86b244b61a98193028544ae3ca829f0f1d44a65e389aca24f0d641aa82c904e54496009814d222d448e1a28128a24328ac4fc8f85142544665db89f885171c6488c8071029a023c145511d9a5225a288dca1713a625a44798ba9137d43ee4b088eb13fa26ec5d489cea1bb0e7c4e350a1873e26ea84dc54902de1512845cc1f0f6d41863c8901585de26aa669c5a3150b33b449b408b950a334c04590eb1c3932e665c89b69557030401f408b81164284542408b950a334c04580a907f643ec55586430c82306c2e587bb202a4184379900721fa307c59f50618c3a0fec214893b00e61b2c87f901295572a1466990fb0c3a022c05483fb15561bc4379847508ee1eec214839900e6172c58c90dd0d961eec1fd864b21fa307c51d9007039e41360959041167e40de81b89f695572a143dd8aaaa027418482e4ecb938227145b889c695572aac04583fb2116109a555ca8519a643ec30e808b0c96306c2e58b190f760fec3638429084e01cc257847508ee1b9c36581cf0256415451d8aab2082404c6948ecb13ee2d6c4c94ecb96e224f44fd89af132e034c0174cf98bca284a542d04d19f22a1432290e70b8e11d42388eca950b022c542904d223a446c30e909b145a2bb488a89dca1372a14826911d22361904198808b212a426c38c911f85b21b1288dca85209a33e487385c50b8e11d423884a70942446c33f511d99f2190c52d90e70b8a171c23a8471094219fc0ce911b82e6446686b9117a21a01da88ac97714a9444e6ce808ea223080c0f6510f839e2332886c27b0e314136542904d212a022c885ca1d1456275c6258a28a12b1b9c859504d950a022c05483fb0df21bcc230904d212a1fd2826c6c720994256654864d0d8a1c6416c85a2a09b42546898977209943f687e907d84460ce41a0834320f9442611286c4a20f416c3e3900aa00b416c1fd83990b8a190c51d9009201640643528ccd0f6227ec8028a14a20b41dc66c5103833a0732874c61d21bb417483bd0390fc5418666e9054950b022c83b412fa0aa4184542408b825e022c850c7bb214140f61d589b69b3b0a1438c412f825e36742678cf9084a4374371903c9b3b022c6ce90dd098a1c5a6cec12f011642cc23886e321d238741cc855d1c3a128404990f50b8e06b432280c71b3a2eaa87ac14902a6367403b50e98e2e1c6425384a107320a142ae839714562e8c04782d304f61eac03b8801029a171c33a81849fc70d0419c8fe3007d32965d1894e9633171488285ca825f022c09784cf1d2a10942388ca5015243a458c8da71b1243745158f050c9a16fc6818ba29e0b02a43fa4ba38026348467d892f117d04be5d180a9011643a487a847508e24144377847714561c5c3fa83990c9a170c2ae8397068a04bc7e2818519c63fec0638d89220504be1a281d1025e039460f89d716ea29926cecd8901192e8e054808b21d243d423a847120a21bbc52d87f50fde193466587190732170c2ae83971b3a3fec6c4827b1e0a004c5d183409b3b01c40c282a91b3a0742881c8b3117e24bc45750f5a166022a874c6e30fde39646655081942a33f45634bd3a1ea3362045d0e919a643ec3dd83990b9606a45e987fd01152f4e8818bd30dde0fec3638d13210144160d48174a20743a4880c7bb084d43ee2e290eb8f760e62874cbd30d8e43ac87486e307f6336430e90f5a1f640ca874cbd321d643a467c80a907f6109403980752202187436390f4a203190460d864522021bd42e58cdb21ae006417b8223051e0b7a880c5cb0d96435c87fc22f068143f60098ba3024a0d02874cbd307f61b1c87486e521f143ee67e90ef11a228aa87cca1d145643de4688a26a1eb336456dd03315b627741d889c895b743c41d88adaa1e7158c3db4adb95b62752878d0f113812b6e56d89d8a1e3271467a8ccca1d743ac67c85c50b8e439c60d84c509d60e6423a86ef012a025c7cc867f02e60e5c03b8159003208241488ed6a1df0e944ea50ed874a275a875d0e70dde2f4c874c6c72171439e72c8425099e1712872c3a513b933f61d289d897a702a47a98bd299a7181458c4bd399fa2f4c37780a919a542de325864d216d435e0098158a0a3190c3fd867d19f317ec58c4cd3a1ae1b1c515900720a20fec7f8813519f2334a828c5cf21792f4e0548f530152435c67e86ef200e0fec3638bd301521fd4325864d07f61b1c7be80a921ae1b1c67e86ef0f7e0fec2ab8ff1026a107c3f787a121ca023c062814d068201dc16c9050a1cb08a416f826d205e2754871c30306fa0d627aac9fb10da285267ec0a921ae401c1fd86c71cb2109421386f500e601d426584cf19fa29647aa813502b20064009828f05ee0b7c3d582230fee43865158cd321c2275a669d04b13aa334c4ec50d787f61b1c37186e51cb2109421380530fde1fd4039807519fa1fdc3d087fb0c9a3b74325813502b20064009828f05be08bc1a285531f8a435c67c8a23146226cc831c1fd202d33e660f9063138a30a467c5063a0c6438662f839f19e942f685e87c9167630a286bcfb72096420281cca290ede) (q (ReplayFast.packedGroup 6 0x6c05483fb0d8e3b742b286e30dca1b1410782d9045e3fdc82085a100a62904071812b1c7a3e12820c6e30dca014c1fd86c706ca0dbc82f83450aba154c0998e3da32641022b2c6b107f61b1c2b28a2b21ee40d22b2c6b1200e0fec363853b082e106c52086f500ee0bcc149827921b20b7c1b7820f044646140138a2b21e238f4180831b16c60c043e387c9097e05bc412883d01de1592873c2d5057510a61b782ba86c30cc41fa87170b9638741b084290d621efc0a7841b00ee1ac420b86f907f602a482e90e7002e089413c90f985e60b7a873c61d211e089c72a508f8fce132c5cf8d66a06727f48bd887e88530d8419883f50e2e18741fd86c70d6244121b0c33107ea1c5c70e85cb015210a4873908f0dba1e841fa85cb06c2387430e83fb0d8e2004320801705be08bc819508fa1ce1b9436e87a1029e423a875caf51381423e847801d041201dc15d8279002e190440050e78d620fec36390f8a1b309e412582baa12b07dc354503399b240cc8b88af513912a1600b82fb215d10a654286e506620fd42e58e1d0d62053c054842919622a1419883f51c3a1b1c2e5814f0e2e1ac437280a90852425400b83610c3a0fec03b82b105be08bc8198cd922e245cc8c18a22a12b42bc1589094885300741048429212b01dc847c41b0f7d10a684782f508520aea847c017215e0a9c1b24a8586620fd438b86b107f61b1c8478a8506620fd42e58e1d0d62053c37a9095002e2fa486c509587f64254857841b05f201da86cc2f70f5542be27787aa950b0cc41fa8e1d0e2e1ac430e83fb0d8e190400b8a85211f1bbc81b4a8586620fd438b85cb029e02a41fd86c70dea0bdc2148a8520930bdc11182de950b423c7eb903289972bd44e2442984f2412403b433188520cc404580a9150a436419880a9011610a454290e7099602a404590af1509439e7d385c322ed436683f84c520a341fc2e1917706da0a04143807703022314828909ea16f1c5c857c5c306cd41fe2e583610e3941460d680c69e0b19340ab8917213d2a1621490af011510a678286b108522a143779100a06328b480387e71c7a287435486a505461f8c1688dc39272284c1d7882d103e21d40df8274950b0cc435883fb0d8e40c2214c08b20a234fc70e861d1e0a0cc42148a850d6202a41fd86c720fe1bbc86c8365050600543208cd9148240cc51590b7200e38f450e87e30d4a1aa446882d10e821f0c013893d13d6370c50a50d98d620cc41b78a2b216f1f1c859ca1d0e56289a847ca251466234451c507f8d620cc436383fb206d4146782833101162a1435880a907f61b1c873908f0dde09f41b28391206f43645154f0586621ac4214808b150a02a41fd90e920fd11c651d900c88532a14358808b015244c40aa903708521bbc72c8a59002a0a0c10e82f705bd10a681b808b150a1ac419880a90d8e1bd423a847708e23c147a990512262053c0aa83fb216e0a0c1b2836f039e0e6c03a82f508520b7c10782291fee28ac82f855d02562344820c9c116ca264a81bc08b2262053c0aa8a8500321ac419880a907f61bcc378847508ee41fc3258643002a0a0c1b2836f21660e4403b81cf083e038c51d90fd201b3fdc0959041206e208c80650b3a262055483f864b002a0a0c1b2836f07f6441a83fc3fb20fe423a84ac641229d423e2e285c7098a053c03b421fa322087c516903922f93e1e1d589c4950b0cc4045908f1a7e132e35088c48663022c054833119523c6c3588a8509960a2400a8ecb82aa0db2542c6e32165132e358808b099607d487586a089970cc4358909506621ac40458f1b07f61b1c26581f502ae1a8484f8399035a157406344cb950245fa213c61d1f0e2bd448843318d623b2c37184270f761ac40458ecb0dc6439c72c8e1d0d8e1b9435080a906622a142128075041a46543208097099645d28c9d017199a1cac8c1505f943e26bc4e281fd17b12a161fd918686631b8c72c86a107f61b1c3f78a590fee0cc454290b69d971ac404580a907f63b2c7f8815502ae417c8c986e721ce08843dd900b1caa0054141908706c9464e7f8814f07f61be420f807720ff09f41b2836f0722441a82fc3fb20fd3b2e358808b07f60e6457486a11c3a17148c9907f0c3a2e4c82e8ecb0756417a8cad067045600528c9c64b19a5464613e81eca31f0c048c6c9c71ea2267a8c5c6ef206146267eb87e6a30f22fc45990631195092e12582dea30b1aa45ec89c0a30707f44d951819ea2232a8bfc8bf1212007c45987351ae5383651189b31c1a28c2725ce4b0ced359e6b389c6a2fb3f5c3f2517ba2be27f28bcca27178228a27ebc3ab13852f1e7eb8a2f178e26ba8bbc28906d945d65d586f8a2e740cc8b88a23202e28c28b8c3ab21e145be2f289faa2db005483382d50f5545ae00a822920cd45a635490359476288c80c9034a0cf419c00a51678b0627a28b2cb191fe2306c04a8174a2c7287468389aca2c30e7c4e1515f946a179450b4cf999f228aa8aec5cf07f6431a6e1cdc31eb1456e83c8d13027a452465089d2a2b340e48abd0ed0fc945560cb8a4882370ce408d8340a2a70e944e6515182d60f828a7ca4122413e165188a151f0a27ea7aacf551461453687687e6867f04944b9833ea297394c2a4513f98be275a66eccdd227e276209ec13d13b5452609e89d8a28f) (ReplayFast.packedGroup 6 0x28ac8018fb906720d0c07f50038fca359c6398f86978f0d941368a2b207228a45138725164a1c3c5d5c5cf0912171230dc15715023b341b385cd1b4e3a440c184c70c35144621385110d63187483b4511884e1ac428881550def3b3480246b1a0721852288c511040e0d941b681770151144621387bd0dee40e40458615175640140a780770d6214448338c5914560dbc7ec45118a2212645e384d28d6340e430a900520061ac2802c00d06cd400e0ab814f011e01dc24e85c5178f3a4481546b18d620a345704baba072185437b808b175609e41b287ff06de28ac37b8bc7165e31d40d985cf14263e1634184790d012eae81c86151d9a055c358827d002a0d941b787ff14562f1c5978c750366173c2e284eb0d06284a358c693086f10dc04844279f0a1ac437486eb1e361c6414082890466109c3228c9b14560dbc78d8ca90f92173c83f84a10a422eaa213cca91e361c64144801712e642ac1ce8341084d3e163588f6f9e3632a4349815508ea171a7aacec71d2317f48694e5b871a1f22358c7bd0d6138f6251809099b3128c00b497b80ea25ea358c6e90d612fa61c48e5a97a70e2472887c68d6328b43588a2b144e27e48b38a550e661cc40cc8529075e0eb45b0cac3103d1ac64b8893911f63814515436192ea24f447f8e05146102a615a839a811702a41b087f50115038e00b81550b99022e35a80e3011618142678b6108561b9c2ff86b122b92d86071808b0c0a17fc35a86b10b9e0fec37090c68d63038c045860514e61ad426785cf07f61ac41cc842b205a2f4a20dc2111b29022e35a80e30d622d840458a45099e173c1fd86c717d217ec20d90ba97d30fec2158bd38dc640225b0cb610d62038c26786b506c2173c1fd839908561b8c4b590a50c0201dc81690a295132a241194b87874a36aa575c053224524ee4fa850913c11ad635a80e30b9e0fec86a46b581c6181423ac5cf21b5105655c89d286c3038c5b084151276173c1fd900901c611d45398b6115d60fcc2e780a907f61ad41b0864b0c9a005c86a87ef0d8a1f54544c2d921cd0d8607184750bfe2d8430e85cf01520fec54490c70dc20d82544ca730b823b32335c3911511105633580e308ea29cc5b0893b0b82133c05484148cd7038c23a85ff14e62bac325864d0fee2fa45c38016882b0fec363866b082a10aa335c61d0dba3b341b0447596c224ec07185cf07f611d43358a3b214a40cc5928f848cd7038c2678b6108ea2bac51d83fb0cd610ac37191208cd70fec20c86dd229d11d65b0893b01c6173c1fd84750d62402223ac0e3099e180403b8aeb08ea0bd4336866b0f552d862ab80e295d7038c054808b099e400c56dc5c11d9a369a542c27d06d924ee84b80e288eb1904322801688e326fc2f289ba885345bc50a4331999a35cc4d741f393d626bc84189fa81c70cc41fa80e30b8904f6748867e81c70cc41f983f5003602a41fd80e303e6172c70e87171632336c0b987bb0d6241ac23a8477085204f4325864312762a14362822f08e20dc482a4a859476401c37990fd1fee307c826413d87f638742e5906b085204f454286e722b52a161fd90e8827b1874320905d150a1b9c09e4a858de643f480944298d8e1056371918a83e702a420a864303e623e20fdc9bb16c226320f9c4150c86192c19883f51c3a005c00e871701c6006c2e58cdb00e20a3c0b9815d00e62c641f983e301520fec36386b10852105c37186ef200e45a481a8027150a27744a2897d13fe26cc50c90a503f607cc2f1830f969e29ac1878b3e950b23446148f54885304d41fd86c7085610a437282f7200e0b7c11190e088531bd4362820f045e3fdc0298553085115961cf89d488531b1c1fd812b1c7a307c7708c2920bd105619883f501c61c5c30e83fb0d8e1054214900b20b633643e387e718523334877442987f60cc407183f51c3a1c5c2e5801b19b6105403883f30d8e10a43728cd90aca20048468a848acb187432080171c2e2b6a214c61d07f61b1c5e9441b8dca42e220ac61d083610543708aeb027b04f45cf914888371b7420ac61d06c3453451640e386620fd42e5814f06c2006c3dd80e30d621c5c70e83f3003a02a41fd841b0c96190c00b8f530aca44243628edd0df2082416c82d5045e11d423b841508e210a403b45659ea61bc4379841500ee0e4417990d888370cc41fa85cb06c21eec35887171c3a0fcc00e80a907f6159403a841508361bc47b7836f200a053c76e801b01c61be437886511476168472a822704aa4032802c33107e60fd42b286b1082a106c37886f91c3a1904884801688370cc42b2807507ea0d8435887bb20d21c5c70e83f3003a02a420d86e51ede401484687d1150940c60fe89a4a00b1ff454287ab05aa1b127b7cf6f0d89159619883f50b96053c1b087bb0d623874054807708560e443ee836504f2005c32088030dc6106e3c1833107ea172c35887171c3a02a41fd86c70aca12bc20a841b0dea08e4802836f2062005c30e907d231228b2818c61d09aa190451d9030a00b0cc42b2807507ea1c5c1b08e1d003a02a43ee8365051a025c83a456586620fd41b086b10e2e0fec36387bb231610aa1b0c33107ea1c5c70e83f30d8e0d8432580170d62159480284170de2410688486f88acb0cc41fa85cb029e1c5c1b086431c3a192c00b86b107e6)))) (q (q (ReplayFast.packedGroup 6 0x81408c8a2b0dde17ec35a8c670caa14ec11c87830b521f8c3f3839d05a2257c2b9859b12e224e447d89951d6e2cbc52a84bf1bd23e1464087b515851ad635a8e591db229d27eac1190dde27a27c2c3871f09257e2af8dd512be1d9a45dc6fb1756081408c86ef0f061b1c4b888fb13d228744fc8a2b0b1a3adc0cc87e30fce0b447ea8b4f11761dfc30cc4e509b618627eacf610f6215ea7c2cb2f075e37a4042816b1fa9319e28e909e8a5b102c2964b778a96151406a8b769757081450e8a2b21ce3e1408c86ef0d8e289c29d861d0e562eac75c877912e224e463389e8a1cf081450e8f85040a401c08c86ef145627e4513872b164627a2870c0910959437e89f8a2a9f0b3e1451550dba27623127c2cf8521b542b68568a130bca27e286dc9d7060643b471050d580921172851c4a9123541ae55c89cc9f0b18747c2874f14561c843e285cf1d8d3e167c2901e91e3244c2f288f0a0d312a46548f1b01c53e1630e8c0d1d2224145408aa511893d8e0a785c68def197c53784d7113e1bda62cce05172f0eb47b14b4180c629bc4508a490a1a2e5a37bca490a1a06e43314119840a046450e44799b4e3b1a08ccb410f7631647c282050dea1bdc5a08d1d011604644d68a2b1a26275c0fe87e7073a200409e838706423754064855f08f243527d8c1fd1f3305bc190413d981a369a08cc08b040a1bd428f85990bf604f4899855f0c8a3ec46ce871708fe12a42e180510232437a7c2c2050dea1bdc5a0861d027a407a68ec74d0942146c20f860309a5067604f80a107bd04f62cc85fb155a3e6409e9133120a1e640b9819d011641ac0e68d9d0abe036c0214b418dee081437a8d1d135a28745a0874b011643647c287e7073a344c80089d69f0b1d2c2ff87fd1f0a1f74322864106de249c3498f1b13ad2d064fc88fb127225c42228783145641a4257874d0942146c04584d3213e173c509858918722d043f187e71b22428a834ca2b13f21b1c83450a38e820b44851506995da275c3f3839d1baa0dbc3e387c91c8207f483486a89a43004c69050d98e96128428d860909a540066ea8c97200143563d5871905a60ac417d50bb913a143285cd11d12c216244b44d1d840a1bdc37a861d1a3a3e1480f4d1da172081437a89ad1456347480f42c39b361f9416182cd0485427e3a6808b2175347632a84450d8e3adc4fc819911f624e44b8863b0c7a15e429490d514de427c42a888f05c60eb41ef87e503860b3c123810d0216152468e884ca1ab27e420685ed21a9434e2868666a19318b43178a49191a29ba863c4bf0d4942ee3a684a10bfa134a599c38b16661f2285cc205143942de5398ec69f0b1d2c2ff87fd0a3e1f747c2867d02fa167c88185c6a15712842694ac185d22b02852c4bd0f8937c62f48df0a147018c53788a11492143479c86649ec706647b1509f8c7a15e45248a6f0bde3cf43e4507597f227525a2c4df09251bde37b8a26916b1d1445a88b7105203547008b4506391bde1029075200e1bd436389ad143a3bfc390872f0f7627e44d68a1d03fa458c4eb88fb127225c437b8779213e1f9c1d78d4301aa0e14190509f8ef223ec49c89710fc2427c6a185791e7d427e79c862f07b6284c1b785ff0ffa1f7237bc7e30fca18741ce901f0bfe1ff428f867d0d061bdc84bc59f211b06740b981cca0eb28ac1029075144d420e445840ea0ef17ec7cc5075a00e26b481d8a1c97572cec5d58a8ca0d72ab428f85990bf63e6409e8799033a05cc04581cd08fe049c2af50698a860c82833cb3d143941465ab89d6a09b2fe44e75035938e353c4cf42058f7208126d0cda1209508161028a2c9ebb17bc2f68b4e807f03ec01f42059eba08144eb83a5060640d20bcc1790b9940d65158e2186fa317c3908e209ebb08148ac8f5d145940ce0a685c68a1f205c450850e9ebb081437585a913ae344c32a8971127223ec51589ad06fa2ae462f83a506f212fc3f287e7159a0dec7ae502b86fa404e18183528a1f116422d84b50a1d403638a836aa00b18748c44f6f8b9e2f1a65fc7c7145508161028c598e4229545154bc78f8a28aa526cda70b8d1ace52a8a3888eb12b435042358dd21bac10284750f7a1acc62c83c307820f1411a8beb0d262f1c3258a4d03d9316604587f50c96193465f8f6f002a419c1418c5906da400e0a7839a9edf192c2208f6f0c86192c30e839b00e6053c0c0817d06da172c14684ad05b2006c801834101ca290488c5003998a2bac2094f6f86ca0d9c14681570b8638f61fc808e997f190c32584410c9a01d4766852102ae316c2e183f9118a45ac8b68345198a32fc2094beba13e2a025e3c6150d251ac61e183c50d25185671e8a588a23192c3f6442789421c5a102c7b904090cfe1b682df02aa0052102c205067e32a42139057035e1a4a213c717095216fc2509051216d0cfe7b7820484a71c5c25488c4840b28b421390390d621854102421f8b8e17140a7849d00ed081635982050a221bdc0a7815500ee094c10f836503da0dbc10e8015093217142e790c8843f053c03b81550506005424c821e84a7053c03b861b04a60d941b78a2b118a12745f54253829e01dc146808f093a087e23a85c4840b14443768427040a087c766815702aa2f1c1b7900504a6010451590392006088c19f84a317d72fac2e25005a072) (q (ReplayFast.packedGroup 6 0x14843d54657801a190c2ff865696b700345f7897b0d621bbc6fc87ed0c96193489d8f3716b6004c17b87ab1b7e148413d8dc29bf300345f78dd58c861fb25f7c00d0fee1efa5bbcab9136d25ee00687bf1ea61fdc1e18b769177004c78c46b1801a22ec358897b14e63d4c38c8c6d227633ca4bdc6b1001a2fbc3f6864312f52fbe00686b10ff625ee858916322891ac645d86f50116003435887f721b229cc64046b1917600345f78ffb029e25ec32586b1001a37e46ea4bcb80562f2a6fcd13b078a45da6eac00d0ff625ec325864d1e0a1c641438017129e23c45974bef801a2fbc678c5110d631ac43f74bef9b8601dc0a7897b0b7e332a4bdc00d0fea1ac425385cc91770034038897b0fee1fb438b85bf11761f724bdc00d0dea33c46068d8904120e5c4bd85110fda1fbc3268251002e2e8e0098b5a92f7003437a8cf112f630341cb8d8904123b5c13d8bef0c9619344a7801717452fbe48287f516b62fbc8544cf18ff6147c4a587aa99073ff44844b7f977227e25bbc3c50a221a4a5aeccf113192d6e48488af11e22ae2486c3c520ca005c0098912915341ac4f7482f8fd637e42e6400d801a28b240dc737169e008418e8d6d0d461522378c0cd00d9146639b8b7684af17d443f42058316070a006c205001a28720dec7b51af1045652e860b105d003600682050d8e16a40de8721127228a408a90072072289c352878f0f22202c5cf87e5096a22ac741849310c6150208aced9001a06f436382050de61bc42228257022a265451485191152284c52e8a2911f624e44b880d30042206c4eb882f94c620ba28cca5d02ba265447d893912e21c843e085a90caa1464454c7bb13f11466069858f084e1ec43d9890c884f298435281ff081a01b403188a914f1045611c8114837b00340de9039084e28a45bf8a26884f00340de8ed90bfe450a0dec08b04ae3b64102800d0de211143798239132a04542c28519084e06f228cc5190f7627e45ad852916ba275c1818d230d3e2f325aece571baa415c6368ca90d25206e1818c831d0a2d747988b29179a0a846ca41bd9426200c71387dd1cae275a08ac99511f624e44b885cf0c0a29cc2ff89f90526284c80080d3179200842a58db31ada103440d8b4f009a06f408a4b7f90162e7c2448b7e9d5f14a469189d29b27055c0484257801a095c81c91410d8e003410286f1088a095c8038a29207216a432a8a270e462dc43c787e3096a1364285870b113a225424942579db2095c3ec825706de3b642d487bb0e2e128472b8971127227e487689d706060c6c06a88cf97f21f9c5668aca84af439c76c800d04ae200c3ee8a5d105e43b44eb8d9306e23bd2417c14f105e30c212bd0e71db2081400686f10de6095c46781cb1d5e364e87689d706e20c0c18d80c91b260612757c1cb00e201cc2cf804f1d8e187432086451d5e0d0c8c44eaf82623f144b983bd1ba92f965fc913c919f297479b91330e2e128403b9135119e0aec136828104f63abc67d4257840a00343798ed90de2167c027892304ae34940e5813301923ffc4eb837117c9439e76c860b21ce43a2467c8cf1a4943a669289d704da3abe1b883031d5d439e53987598eb2303228cc5192155435648d847891db1f1c18888eca1a7295c51c509fa03a1f8a800ca130b2a26527eac7b71f0b0c543544f6180c622a645485f483db0a240f64ed9801a08145148a1d14ae28aa75dc9891572266a6dfc7ab1b7e1c6a006c00d145939b65a78a6f105a227c0dc90d29adf001c18681d7225d349e1ac83a302851ad616987aa8caf195c35a4c679862053c5bcc2db06cd29b613c83648e0314a44dd46b598ce1d2c03b87dd02ee171a32bc7631a4e1f72296c0171d75087e53a8d02823335bc3db400d840a29b435a8119001a287430e914d0dde1b1c3dd9007043e18744f48971127223ec51389f90b1a2dcc59187e70fc61c84397877b0ef214b4380865714251c063fe86410c8a1f743498e5705ee14743d5421f8b9e29cc2ff82931ec100361028a1d0d8e081408c86ef0d6a29b476c800d0f76275c51389e911f624e44b8900713f216345cc8b7316461cbc10f8a13060607dc2968b790f6d087e39089d70ffa1f741b7830321da1c02006c6c7040a046437786b514da3b64803823913d2289c10f87bb11f624e44b889f90b1a2e640f78b7316461f8c3f387210e5e1dec3bc800d142614b432bc5e7075e207a10fc9e90d8e1eec47d893912e227e42c6840b173207bc5b98b230e421cbc0fb852d001a284c2f386571ae22d3c22e881b1ada39b4024400d95021ff43ee8391001a395c2e2821f02aa147424c916d11893b6680385cf14e617fc30282931db13d868038ed9943a354c4b8893911f627a45138a9713f1398640d90d494db29b435a914d0fce0e748008c971b8701cc7fd4c819cae1f72536ca6d0d692eae09a8bc2964f0dc41ec4a6d8c3a407c3a585ff0ffa319c3ee85c702ee01dc45dc2ab14d91ad6363820502321bbc5d586b5145628748038971127223ec4f48a2722ce1cac3538f6111762cec5bd8e49164d257e29a87b691771d0435382a10f8d1ad61028a1d0d6a2eac8a646b594561ad47ea8bab02321bbc11c87830fc61f9c1688a41223a23ec5098fd71d6e357461c8e6106460e1c1d78a6f1056370c43b84e51fa639ca35ac8bb1756) (ReplayFast.packedGroup 6 0xba565c4e715952d066948b409eb334a47ac4d438ef2350a44bceb9112d3e7e2bf8f9e91eb00a447a4e7b814639ea6fbc5971bed41f63ef908e9dcf02847734c439d72310a73fcca9224915de2bb8e7ea05f1a548174e45812641f2011c0231c89429e36a8b849fbb024c7ee4a47802e291a0bcc64b02f13d8e3058f629fe715648b24fa99f5204b2782c6c91fe52a0e2e88a829b531b8c6d4421f80e2087a5c3cf0515012d9e1e18f52968b429c4824a69835e29a2452c34b170d196e2588b44894b025c25244938962124a1fac3f511490a6e14d82a316ce196c3cb4d8587463612855c0d50bce3d2a835c09f01420f82834c62b20cf06e433050458e9232a280cc0b1224d404680387b6a00326345be89ba9fff13c42424ffd8e4621f25c0c53517013b4624284871da23dbe76387f496bb42845ae89f496fb0c245be48bf802622fa268c4d10ed9148e27584c30a453d6e20589f0879b415c1e646b180261ac2799ca211e33287c6508a1083cf079c0204d1b8b8a346c2e646f181aa1bc25a4cb4913493bd650a81c1132d3ba680389d7208a348a76cc9d51736276a044c9d3136e02244c44ec7812a4042742c3c90fe921c61ec83db057e06244384e838976431a713c39f12210c36202830c9bf30b9c6ca4dd1945e3b244d74dc390aa070a5dfc39d1a9d131e0628bbf0b9a131c2e34dbf9b3a44940474da1894e246a606c4a712652e7669189dc826306840d58130972b33ec62f8a478026005477488be8dd7410c52389c6882715cc5ce88c6861f27744ff8b95139108d626885c482672ec44ff412382461bac3748053001a30343dc8da10c96193432187bd0b420c3c6df82350eba053c468869307860d9c0be818108260d14099430f861e1a4a6dfc7b91b7d36860068123181a368411a87210eba053c7b785c69b7f1e6411a4da18e923c6c834871919520a243498d55878a186c0464c0d82461ee40068c0d0c86048c3de8d03a15a28aa606c1230f7200343fa800d181a1fb2679c49900ed33c626385cc99070df467d4c0d981a28aa616cb5706f2361c6c181f11b29303600687fb181a0e7459785cf1b424512606c7bd02450c3e78d8a75029e245a0bcc4a7061e05e452d4bef894e43525e5c74b20ad0c3e53a8ca8861b0c341874b8d8af227fa468c3c10fdd1ac600a8017117d048e00686b119e2048a386cb3b11a22dec3958c6f005212ec1b7817105420d945a7826d112a1c347ad871096ff28c44848b2e952f006c2564a77870e417a484c42914611ac600687f70d611d8e51390671455094650c89c90112266a091c00d04a2375435881230ec61bbc3dd900713ae0c0c484497b9a0e26ba484cb3f11e327dc68389a48ec7003412886b10f761b1c51d8123200e16a437a88f10c3a192c5138763143a1fbc4eb8a7712f6242253bcb4913c125ee85c87c11c922dfc2b0897b0e421d843528b2302ba12ec2fb87551bcd25ee01b839d0fba0dbc181835306aa1edc13780bd02ca3552484c9d721722424473892513c221fc47a8b569213275c4848721164627e2484c39d0fba30b429087ab05c22c9a3b1ca730ec636fa478c00d04a21fb245dd0d7002e2e32459c5cf217a28aa358c6b11455094600682510c3a048c3fb87fb200e1ac45188a190afe2774511897d128a241c363830306e22d5c3aa87b7063607dc29985351c8e203c86f872d10491ac60918657a1662952145c5430d51094600687f70f321e843fd8123200e09441454511a17a451480c8c5f0e5628546dc89fa8517171c09a828b13ba3ccc5e1428b8b8e04d414542ab8f860c6a145c7f5073a412c4ea8b3d13b109461cb86c70b9e42f4483894512fa288c4ee8a1914620dc46838b5706061d544d981ef0dde22a42c88a9713fe369c15d826d1e660d4a091c1230e9e0034128828b0c863d52145c00d02461e641288a75029e245c3a5872105161fb4325864d05563c1400b894f002a23c403742ab8c9a192c2e78cb30b7e0d9c54883c314d222ea145c12314ea09440a7800d0e9e1d2c390860708f2296c2e5864d1e0a12a41298a55129d094e1e18abb011d04f6858813d22890946091874b04971c8486f413d98be28aa091c2ab001a048c3dd813d0d621bbc1258f371166193478290da849717ec6d3851105f21eaa09ec00d0556048c09e892b1e6e193489d86430c96195c045824b0dde329489d8209072e3cdc047825114ee3fea128c39704a21fba125c6f50a421eac17b8692827b00343f681238556022c00687f70ff61e7c09e839712121bd4129864b0c9a1fac89d828b1e6e42ac349808f049601dc0a680dd0abe06142d38123018d092e3d0897b04f6092a145c64d0c96173c6d385bf1a062d6a129c13d0f3e022c0068253120a296c2e390ab05152d6e00980171905242600687f7027a0e5c3fd82ab01161bbc484864b0c9a44ec104892b1e6e329468e808f12f601dc53bc14d01ba157c0c2859d03a125ee13d8ed692130aac68e813d001a094c4828a5b0b8e0a2e87a913b0515094e00687f7218604f600682ab1166193489d813d1e0a094a459cc0d08f11ac6155800d181a369c7638f051e6e193489d88bf116624241c38bca8caf01cc53b45118e2e32a46e842ab92f61ac4377800d17de2d6c32b85110fda1fbc326913b1b7e1f7438c82ab19e536fe539860905f2))) (q (ReplayFast.packedGroup 6 0x157c0ac85a702e62baa8e9c6e50f7619343d087eb23863f9e70b86c5183e083c16c8ee1217a29547f387c30652417c5bd8564a387006c1fb86b90b960b7c0ac8071051d3b5e3de8ed70136021c8df86bd0f76089482d911fa052416c1d9903b98be27645338ed8a047317c4e943b38766408c5184ed78c3a190c76b85cf0c0a026c780d093146a28645ed89ee9daf09e43de809b0f76190c32586f920b6442421f83f70b9604d447c8bef873a293e52a82b99786277204dc09b04a609e45f787f5078a168a13cc64b0c9a168a0f3c7c91392288c8c18bd881373c0413c8d1505721fd41e287ed0ff62a1c0f38607039e173c36e839d1df21b94029853b0a9e0d147e2919d14ee2724608809a8f3f293c00b41e78b8a171c540814f06be0d8c66c85a309e21264362807703ce3b5a13cc2b91e021b74325864d23661e7c2e78da70c0a16fc13c8a691eef004c358894f1676232a534c3c315b509e653491bf0fde09e417a879905be022c35c83f88f3f193432591b305723c0437286dd0f761e7c21f8f77002604943588d21129e232c85a903a9eef1eec04781570d422de464eccb109591e7e78082b914d246fc3f787a10f321e7c64e85c307ee447c1b64c9d81160fe42e584d30d72053c64e80769e031ef415c86f91e0234548e185fb155a1714540815519b224dc8d982211eed47463028c18a3873c048b7c7bb18313c063de82b90c862904326864b23661874363916f237e244435880130a5a232400f88cb11122204019850917362f6c34487231d061e5c3c78e090cca00ac0ff8c690ee23c028b7c6431aab0f0c3f787bb10090ae66aa8d151df2470c54387ed0fea1fec1e28daf235e45bc3de82b8a2df45c42e242b99b5e0e742e786071b4e073c15c801902061af42ad820f04422bac8ce8a771a12272253bcb3b14ed0ae604881570b9a13ac27886bf04620be43d482b922dd470e6aa91c31a2a17ec55685c502aa45c46d751c38f7630646aac64b0c9a190c8e18d551b5e1fdc3f591cfa33e468c1b68365029e44c465885210f5147365a38a22a3971b3c36889a2a39308946974cf7929e0e1c67b51c38f76470a8e3c9e71422351c4d551c593ce2f6c50851c38c96193432188051aa9299653289b69a3710e423e46cb9a3612b454a80730d95021e32580869aab30846d745518fea069c54a91b50b99040600d81571aaa04045408551018d42161e390fe85230a448424cf192fe336467890e0a383185c1a051bf8c96193400b51bd8c962fba01ec013002e00f28ddc013002e007a87cc1f71701389e7138cfaa19b307c86689b691fb3b1c1e584ff11f909ee13d90f8a37326544eb8b7d138546de8d491710b9946d61fb86baa367007400a843f19d93b2e8328ecaa363023c21c86baa35f10f435d4cb3845e1afa23accb1196611d28d6c0932249133e58e80148857133c21551ab875627228d4c4f50d75469e8ba89faa34b410c2b45125a24a0db28d1c2d50d7946865008a37146628945a989f0a33f0b6435e519d938230444c9519b93fa28844cc89b1001e27b28bdd17b13f9262e2058bb1131546660fe89a2a32f0a043a787189b17362c5125193926e12a44994bed82ae2fb45405191886629aa658c0731961463668489bea283129c5484cf189e22e4a13ec60914e6395c13e836a97db33c45f64471939211c48a0518b89fe1af2405c76f101545d650a8a2f22ea287a527c43d149d46164f289ed194227aa8bfc097012a33642e2517d860227028bdc76f13f536de6db8a1a9d971af411581eb1d9636ba43ec9bf137221f44e051758b0e27aa8b9c9f7144a4074719517189e21aea801c4f108f90cfe19f836506da0ac4801516f855a3eb28b6c49d09a545a600b80150026007c5e088ca83e707cc50f5165875633d28b1c2fb054e0ac41b2515d856e082a8adca6d00ed1d4e156913106d51c7614087530e39186e79c83da81c7038c0aa861b22ee0232071c093012a038a8acc8ff127a25d4538514f91ee24d44b68a70a2930bdc111826896f32de41b55143841608da8a0cb2f139144fe1d5832a9deb284450b89e516a62852193c9cd064e268254ac5cd152a171a4a1ca151dea34e4332458b8b16250a89ed18d138944d64e089c50e46271a3f4cfd70fd10ad615a820ca2630ae41cd51038faa395c25086a08fd340e43f44a8b84a60054832910289a31db42688a8a9827094c77b91030d252446092897318262442897cef9138d20be417871ea24b3b34146512385de26d2890c3a705ce0f7a88cc509158a1e52887c819169e012c0fc8248a20f06e4332510585ce1e4248bc3c52205094e1298157122d440e0aa9177220522fe1e19065078a005c45f5103812619346aa80e38952038a129c28704a612a438f490d87862432880ca270d260f0c4b150f78fce0e7455d50f187563812874c6f10631439e2548289011908de135826705aa08da7e3c3431f8d2f2e5e58f52a1b72ca44ce4c278f5a309c3d349138026005c48948c98026005c00a88c89227005448950d98e92415a86ac37106062ca468389848d03167c0e48680a18f139c26c879287df03541f748ed804e23b247ac57911e90e061bf8380a187013c8874e7f82a639fa011c09f00453efe2cb8fbe97eb1b6c5fa50ad8caa057a7eec1af1fb92f1675c8bc490371ce440d402f957a) (q (ReplayFast.packedGroup 6 0x416c5e383b311031f14706412f8c9a192c30e809b088a14ec476812f237e14b4009801519f61ac400f88cb110200cc4a387230d921a245cd86a519d611ac20788831eff1a2487c8d229e430fdc670446b897612d432f43b38dce3da2097c8ed0c9a187404d84450a761eec1d980ad08d60fec7f98ff1029a031481190c3025e0f1c722412f9322307c7908f7f200e04ba811d05b2076402a235c3b3015a006c00c87bb11da187404d84450a762e544c8846b200e28fc0978d55183d11ae3dd84450a763c841e390ff045e385c55586bd08d6157a790d05b1e421b1c7bb86bd044a40ea790cc1f20b604bc3d883e90ad210b4884903a87d328c43448a22825f04bc1f484bb096a424c4afc65f14310ece3dd88ed0c9a026c1d983fb082e474c0478b1d1e410ece3dd905b11da0ecc664895f078e0d0487f8223200e40ec281495f8766264447687bb20b6187404d84450a76307c4af911f200e28fc3db8a2b2126408c2f4853507d1447e3dd905b0c9a192c04d913b095a0fdc884911ea2772c642af8e6b210f023c669822b1f9b11ac35e4e6b88720fe24afcc1f0f761874222853b00e612bc66d85cb093a023c7359007147e257a1d9c8ed0c96026c2ce855f1632037c29283b3078e046c11782230452010437983f708f90ece292859d0f76416c3b28fcd095a01dc00e83f708fa11fc02782090de640a436282d505b20aec84383b29f9b14942ce87bb20b61874257849d011e408411586bd0dce40a473583b30afe408a735c7bb19da10b429d8e6b1f994086670847d08fe013c3794fcd983e111411586bd0d8e257e4af83e89eff416c7bb8c5f20a915964e0856523390fa682d812f00521edc1f4911d081e220c4438f7f212641c481185eb071a20927bfd021128a3f345114f21a00e28fc0974d55878e23e2667c6f300a21202476c64d0c9635548df852d00260054358801f11961b243918b9b199e19343258015002646fc46586891112026c222875511da1eec4a74c6798ce456a5cac0db0b3a157a290c6e704c5026e7bf85211e421ef429091b50bf6296c5ca809b0f76245c8854a47929e33ec5238c5e972b3dfc29087bb0bf61714556913b236a2414250813514b61fd41ce91d91b7e2e544a751e194aa140a89dc09b0a4246d42fd8a5b23cd14868da913b0136048c7bf91e1012a43d43038da70c0629d429091eb0e3143d648285c50b8e12840a48a7521e947868f091b523de2f9c52d51efa36a3dfc89d91e123de1fd41ce8b4523e6004c00a8cfb005638828f9cdf320ad47867bf913b150e47828f8c2f90f5147be8da8f7f08f3465c23c51ed922e1a4a89dd16f1eff46d4325864301361eec520864d0c3a47a48f685a911f624e44b889e9142628ac4eb8f7f0d26437c3908c392276023c5ab8e491aba02b41518b4f109635bc53551ed84963cda38dc71b23d70a9c3d451e98c9a192c8f3c2530d2547960ba91e3834e1fd28f0c09b14553eb60ab8bed0b9a13ac3d482a705623eb25e3d05b178d477e52787c307b147764e489dd073e0ae2155cc1f14563b5c1558a5499ef005467b51db8f5247663908a4ea3af25c480388fb127227a45138a1314522874284872317b6382410c87970cca3a0c3b891d583722b128dac7bd01361eec3b1519380ea32c471e476b8c9601dc3b5814f0f521e942e587eb095a0db416991be9c7b192c326906907862de40ab836706ca170c71e828ca17f0be4135906d856e1ea2834c015050641941b24f7f86fa28aa575ca191b5a2772281ca231dfe26ca04dc503013617ec3218aad14b624143fa81a7087e09fe27f86c481371ef4281809b15d61fd43f68b4522de05e421f86c50d7613fc16e86e50f32069c1e48719149a09fc1184aeb8a06026c325864d04f224ac7bf8f8d15d6410682084a9087e1b1427f82d90fde1e6438c50418e3e332c16d87ee9eff192c32691b30a0624ac13c809b19e210fc3dd801b0952464c2e5807319b533c682086ba8a071ef428148a98daa279a281ccf10c0a173c04d8ed71152140c5f7809b20d21fd47bf83c7044e36bc27886bea0d322a43fa8503013617340d38adf1eff3da41e54cf18a0622a43fa85c522e233c27bbca350d92288a678c5c7034e462a5f7c0950aa1140e3de85028f432df44e445039152026c5f787bb0fea1b943f687a10f323ddc2e786071b4e180c14985031efe22ec1e58cf1052300641cb82909eff02540d383c9152a173400e83f71efd140e3f687fb0fea0e7456a8503217a28c451189dd13921a241848fe7a1e60caa7bbc39d0f76171c09a8ed7149e0ae43e1904b13aa35465bd89d897df22a485f88a901361eec82d87bb0b8e04d45f787f491531ef43dd86430c9a192c30e809b115236bc6a885cf1b4e0a4c2814d518c9a192c4548daf0c863da404d8aeb810e014c00d91b50d761af458c85cb07e608bc2af81591fee0d142d38173025122a63dd86430c9619348d9861d01362bac2e78da70526140c8df8f768a07290415e88a9217a447448389451432198432f9069037e140c6a84ed7a17a32968368a2295d73b5c37287bb0c9619348d9809b15d646fc6524aeb8c962bac21f8ed70f76026c3728fe695d71eec326809b00362bac8e9c08b1fe23b6c0ac4aeb8c863b5c00d86e50c9619348d9809b23a6255c3f78cc505ba1b141fb8b190b96) (ReplayFast.packedGroup 6 0x48c67084830447013c76b4209872e0bd4371919f1f1a082415d87211101080e325801d0c9a004c061809b172a030400d801904060f1c10e86171556172c2af84ad0eca01d428d812319c20a3c240904900a108761e382228407192c00e864d0026030c04d8b95132203043dd822b156e1b8c67291a3041e022412a80c914aa157c39084650f51030e00d87bb02ae1a841e18c9d06cd010627c90bd12bd0076326864b0f76026c00e83fb084201044a78f7d0d8e02a66d786928083026c00e8417084203043dd808f0082173c3038da70b82156417a8277015208a476e80c3068e3b5c17a86ef043a080c131422987862a12054c3c704520b7a020c01d1fe204d404d8417011e10843dd864d0082332405491d3163a049c19fc3c704520d02093c65723b902a67f8809b0842193432587bb0b520f0c834814f050602a419f9195043a401c0934041803a3fc404d8417011e030421083fb0f7619340208ff323a6336c58e817301860fe46f0903681871674662812d119a013c1a2404181361674060864d0c961eec1e19069029e0a0c898839b1dba0cfc04582f5045208743d4834508e63f1200ec64d0c961eec00e91bf129e00544658b3d0f7a1ac200ec7bd0136030400e85bf0f76010406188b288ff42f41ce8fb687f30d0c02791488567430c155c34502590106534801d8182026c0978123003a08ac06087bb072e026c1e387ef00823324111c0e11f9501062ce855f1632037c08d8f2104520104111847d041212743cd8a8900ed08ae06081230f76026c60f822b13220d1c2b280890192157c1fc820f055628ac6f08ed7205e295435187c306310aae17b8269055611ec3f58b0e8557098c49182de846f0bdc0388edb0f5211ec8a1821d04d108ae2ce855f01922c647908483009e0aaa097cab70dc608ac8d8401d8182026c325864d025e157c23f81230b3a33242b983c30f76187400e8b791d9a0db41b78cb10506248c16c876b068213e423d8347046e417c1598a1116b2264a159cb7b0565007604d812f0abe167466483c30c9a192c00e90fd1f95007604d80c10c961934097855f08fe16741e187bb003a023c141833f08db083c1fcc65704a9007604d859d068e170c80380c102460f0c3dd864d0c9616a400e83f908ca11b409390bf228511fe8438ce507ee030a097c12f1c1e23645bc412f87861eec06f812f1d9e2de2097c0c10136170c061812e8567460c5e3412fa00e0f0c3dd864d0c9616a409790fd024d04be803864d07861eec32585a9025e049e6f0812684f745f48e641539d022542097c0c10246155406483c30f76192c04d804f1f66146c633836f197e04bc8be831a825f289c3958a2a824f25c438640c39cd62adc115808e8183049c06086430bf61714250809b0f7a1eec5568a5b0b3204bc0a68b870186054c2af90d705661fd439086f321bd04be09380c10c862ab43de87bb0bf6296c482812f04f631b43fa427b824a005402186c5118904be049827b025d0ace73f910d1499030604d80c10842049c3b682b3126611fc885825304b124ce04d841f0842049c8e887f514b631b4379476d856611fc04d80c1083e049c30285c7029a297473f42b388fe026c060841f0842049c325864d0026094c3dd855d1266170c06380e5056610843dd910a85671bcc3d0876d05660ab416f820f044a08bc48b49378da226c248bcc1f065a29944e447a18116467c38c46f389fe462c74a86c488ff11fc8b744d1982a15940fe899f16fa261223fc1270182026c210841708c21eec8f4910a88c319343258cd304f224dc2308b1c86bf1e844ee40c1818245ba12cd1bd122e004a12ac99b16ca27220e6c34704c504be049825302b10306060892b024d030609787bb0c9a192c3de8a470136049c09780c10f7a07343dd864d0c96095412c8d55024e338c06382918b86092c38b425984f6336c12c85cb0de601442928f21090109ee039807112661db4254911284b3336c2e584a90942023c03b8203043a44e212ac127013604bc06087bd039a1eec326864b0aaa2c6425484a10a4a3c8423f847d199e096412a91391556023c07080dd00ee443413d82518e420e747db8c5f219907362ce855f163212a4292902081c30f1c7e840c18136049c13c8291025e1eec326864b0f7a07341af85c30eca157c06480e1018242144c88089983e0224759825081c3038449b807109a236723b2c555210e031c6718e17045e3f321afcb190e3e157c16c919f0dce24fa148c4a91cd507362ce8b950abe44ec06f84a9094224dc03b82851b3a0adc571412f8f761934325812704a62a2c8df81250026010c36291e7024f026c09785fb0c86166455687bd0f7617143b28127083e306c0458095012e144c278867f090a05cc0e68077009e0bfc8b887f506be0a440ac435fa00e416c814876506c60d7c15d8a1d03de2982093c12f0c8617ec04d8aad0b32157c8f2809b025e17ec32185990b8a157c5568e0f024e1eec0aa8d151525049e28984f10cfe049c23f502389e20fdc54a4a6d878629b2080c09b0b3a0064080412f825e45ba5e3cbd913912a4e8b4894e825f1ef4097429985322a4c24948ed89ba124a386ca1d22021c34515412f825e181432585cf0c9a026c5e388ed00252f1e09786050b9e19343258bc7237e00548604bc7825e181404d85cf11db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134c2e187d116f1026e4c6893b16b1023677a89f4807b395c633402b87861f343f7401d8136030400e86430ff641da00ec0a91b4e030400e860714ea362485185cf007a00ac04d82090f7603ec07f808d020242c207cc0f90b2504063fa86bb03420f244c18ab70e3208c40f482a70f5211a4135834701b6010207fc01d01360304104802b007a02a407d87bb1b4e181c53a80ff1b12173c5ad40ff8a2a129c38d40fb88f20302054c01d14b600f401580c121ea005404d82091b5e42a448288c4807b026c060801d1a3a00f430380fe807b026c01e8421018200ac2e3801d120a2b54104808904a6024c04b8d1d0aa603fc6df87ed0fea01c40a6879b05ba023c7689139041a013c8dc40898126025c8c587f4807b007412980930056171c48280c115aa025c04d8d1d0f7604046df82510fe900ae00e80c1007a00ac6d385bf043d00f604d80c10c9a192c10480a8805703043dd803d0136082400e802b0fde415c596824a805703043dd803d072e026c01584170c9a192c00e8d1d0aba03fc04481d1025a061404785c3050a1c7a044c0c1003a026c68e80ff011200ac2ae87bb007a0e5c20b864d0c96187410480fb0f5236fc3d084f9030a06cc509857f0cc903ee060801d0136347407f8071011200ac2ae87eb0f7600f41cb842104121c840928019029a04b4063820b0b96039408f812101f61c5413582df041e245a092c09b082e1eec23090de81131e741698718807b026c326864b0182082400e8253015100ae00e892b007a1eec326864b003a049404491bf0026253c00a8cfb00561fbc1ce8e20824b00f43dd864d0c9600743f58089237e04940098973129e005467d802b1c420d0471340898182026c00e8d1d011203fe53a91168113193400e810103a2030404d87bb007a0e5c09680ff025e08744c88397011203241488184825b05346f241018182026c2ce855f01be29d48868ffa807b1934325861d01360304104801d0f76094c5458259237e14b401e89470086120424184f90b3a2d646be406f82262532020c04f11990076037809b008210843dd801d0202173c096847f0fe904b602081010a9a181c2e7806f1fe6026c20b8421003a1eec3fa87db039e04b41118332825b3b1c36582368203010403780c10f76026c210801d041217142e38c1b09e204d428a81010fea0e7415c812d02ea3b6c11487a882eb0e7409a841f00ee154c0ba848484530b848ef41018136007402085c51836030428a8097012a171c09a84f100de1eec21083fb04121674242804f0d0a1fd46f0839d209e0ae2037c09b0082108406087bb003a082477c806f0c0e369c2ac822b045208dc3fa839d07860404342809a84533be406087bb1fee040c3a98fac80df007477c809b008210841fd80c10f7608242e285c7183613c48b88155029e14547fb806f0fea0e74080c657211101be2ce8237090a03240278a2b1bc240bc13d40418f7a00743fa806f0202173c02087bb08fd04b675d90bd15d5049e1138db080831ef404d859d0202180c30385cf00de010400e80c104121eec093812d1d0a22ea096c5150446121a093c09b0202173c0378041003a030410487bb024e02545f78ed7025a080a0f3d0230b9904b608087bb0b9e01bc00e844307ee173409a90bd23b9049e1e587f48203049c00e85c701360304104806f0b8a040430b87bd026a1eec02087f5073a0f2466c812d21ae145424c84f100ee12040bac05105f2476a096c07300e23b6c256851509e21ea4240825b05f6093c19e4127803a171c03780411dbe1fd2080c59d23ca157a037c7bd01360304104801d02ea3be4080812d00821eec115806e820303043dd809b0202049a037c3471b4e173c10482290a2a079c17c87a90e420adc131820f00dd079e02884810876079c1c38a2a82eb026c0608209003a01042e3814f02aa2a042e2812d0f763be434287f504520d8c28a84990c2a13c403b848100a211b4888406f80de0952096c01d01360304104859d024e08ac096412797da055c09385cc825b0074060809b041201042ce81751df2181c2e787bb025908ae1e287f4825b16740e782290a2a121c027822b068a0324081812c845709ec53b918315322722114c01719ed05d62e285c71502055466c8127002a12b4021803d0a36331a093c515200501063dd801d0136025c04980410b9e181c0938ad50456006c2638a9502ea08dc3de8228846f073c2ce82b284571ef404d80c104120104049801d024e25fc303815920462b542e787bb1dae080c114cebb217a0d7a101c59d1d35049e00e8d14808300740608093012e026c10487bb0b8a171c3de87f5073a0b5c1e383c31b5205d42af859d1f6e0d1c020823711fa056423d801b11a61ea2020ced7200e478451387c30e5613444ea401d803a155c02040c5844a030e0278264803b0304325864d003a004c04d8041083e3fc40a6807705ea1eec06180c5026a34fc58c842104123b742a98203043a049c672845f0f521c8452a91dc84131b8c0914203883e01dc17a8421119a04b4861847708c611cc1a28e170f52401c39091e080831ef4060864b0c9a00740098203003629a42e085cf0f76187404d854f0ab6031c104899119c608a40918ce1008211f2114c22f156d082600e82030a9e0064325864d0026006c53480c10f76369c2e7809b0412) (ReplayFast.packedGroup 6 0x38cc4ff8c5f139d026e04d801d1476187411182dd1c6e1b12111c01d14761fbc015861d1c6610b436282d90f9a1c62105c20918462704683899e841326845338eee813700744fe801d0056082412989cf13ea28ec326864b025a10b404d83c70416462a104c6c70dae3da44d2412d8d8a385c1078208813700740158253139e27d4494896111d61f0451d861d0b52026c8cf86bd0e3208bc39087511376002c4fb409b8c3a007451d856f01ca00ac4fa82530c96082c11786c5025a08a43738fc70135082e00e89cf1252258447587c10c9618742d489bb21422b4c10786c5025a27dc00587211e6e10fc3738228825b1d4462a8f37087d002e2b485330f6215bc352800b08d6222c096840e824b1bac4ed402b803a082c092802b1a05082e00e8125005627e40bdc52913ae0c0c3dc9010824733e4597402b803a18740158783147604944fc85290246111415e8e33177239f485c8a1302f61794130865f0cc211ac26b850d0316297a0bdc12500562d9c5154123824a00740bd89f9024633e4858412380560494091864b0fee309c16b8f5282f700ac00e8b67024a27e450983c30c96110451585e504c21f241fd919306de319a092c01d147600ac325861d024a1b7458e86bb0d7a10b4107822f02f646c411182551c6608264dd90a11a1105ee325864d0056049436e86bb0d7a08bc00e918b1ea610b47c68a3b0c3a0d148e7817b04aa38cc5ae89fe82ff27ec4e789f71fd627fa0acc9fb13ee2dec4ff412580561934325801d02fe082458e91b10036088c0928159045e0f1c7f141598452307c0ac820b142236e45118da91ea5082e785897a82b3307c11489d91e162752092cb1d05ee08940ac820b018a0994290834708d20f1c82481250f51082e491820b05be0adc3f587a684ab28ec81f85688447006c00e83c302ae3d4c23a8b7882ff00740158f8d044608a40bf83c71ea614a428883e9173905fe00e822904a2307c1a2817b03e63c2c737899282f7014c00e85a10c9a192c7e281cf02e605ec039817f1dfa172c54b8cc484a327644ea8237939a299c3448b98845323c44e7422387863d4c3df421f8a1210c45c291d50cc908764e68d47134107ee50889d30d121edc1849085137d002e184839f01e60ca4192800a825b2f6c7048b850bee0bb46f3402b805628a40158a27003a00ac2d4861d025a2f043dc8a2a83a300744fc412d947628fc07d8ee88203348c4eb40fb857a28a4078ca27217227e450e803d973607dc3918eb916e61d545b8834b0a5239f47198bb90de2284c855806d169e03c441a88951b2e09c43b88100805700f4015801d0c9a192c07d8c5509fe1fbc3dc880481f703ec8218a2f144203fe00889da81f7187451d90b901f604b415e80ff11fe24f450f89d916ae14a48558e3306e20c0c0fb81ff1a222d3c5378d8706362924066919081ff0af407f814d11ee24d44ea89ab1b02361c1bc8c2d1c7205d63b88ec8829b1a245cd8f511692299a01ec3c30fde20143dc83c30056007451d864b0c3a00f43638ecb23622b8416c86bf085a46943648e3313ed00f600e802b088a28ec15e861d217200f44fe89411206285c8218a2f1442469468883ef0eaa10b437b808702b226c2043c1fd005e150c80b403d803a187451d90b907861fbc402802b010e03ec09685e3007a24f450f85290ad210b40a689af02b31b9c361414d83fa0bbc01782430a86083c85a86a8807b007430e80fb0786192c01e8ecb23622b8416c8f96807b007430e80fb0bce178c22286e7007a2dc45808529176e15a449a89ab202a1524072842d1daa443c06480cd029a055c063414d99da461c36283e3041e29ac097c1f1048500f61e187ef07f60f0c3e8803d14da119c71e412d808a03fe29486e7044a318207dc9fb13ee3d441d989a4810f0f0c015864b010e3b2c8d8919f15c103060368b9a810f00ac1e187ef100a007451d900907f6187437380450cbe13e401ec0ff0f9a00f2022ca1514223d444d4402b803a28ec30e85a10056021c07d89d71452284c1b8830313f227a418d8b2917b6142406485430cca11740d98045132a16945db40878056007430e80870b9e03043dc8f008183022c3638f6915ad022e51d9009011a42e432f8d39011604bc8e2812d0d120302097c9ed08924692096c72323890306060811f93da2c8c51040c1a38a34ac47a86a6811724ec4fe40878c9600ac00e861d010e20143f78957073a0b74362843f07ee172c09a82b922363c0452787c318e9021e015808701161fac3dc864b0c9a33c421f83f70036172c0ac86d30ed21f72043c7b91ed2014c326802b003a168451d861d0d7a021c35d820f045e006c2168c1f02060d14823919b03e604bc060408b8f72192c32691b3005600742d085271476187437c8225025a022c362842d087e470c1fb916d05e6097412f85cb00ee3c0c0b9811f1f8a04be8d385650e464692096c6f9044a187439087691dba047c16f8125855a0a3a08fc6f90d8e168451d825d04be3c0c7e28c1f0aca32e44a18ccd06e2400418d85431315040638788ed199903ee4f486d5145100ae1e187ef100a03fc01580fa81ff29cc2e0866a81f7201400e8a3b0c3a1ee451f91d6805700ac1e187ef100a467c3e88364818307ec8e380a996a646645cd402b878623e41e187ef0a4e00ac045803d807a)) (q (ReplayFast.packedGroup 6 0x73e1098e38818300ac5438295078a007c045801d00160e740118a3b0182410c0e741f3878a41948dd41cf944226c43688a2f16e625044bc9029231e021c34d40c180562a1c14a83c5003e022c147801d1476002c1ce802302a6011406086b1126a270450f88f7135645f426a8f3f1c0e1dcc6ac841b065103061ce809109aa02a482f89c5135e3cfc70383830602201c643915881532a1c17f87ed0e462e6c5b881ef07f602a43448a8102ae1f542e6836b091209b438840a9887610dc36281eb0fda1f343e787d1057617146188cf281230f148328013002e4604690408b80161b9c3424023922627ec4fe89bb13ee2e6c8188d09041e3f0a00fc01d052a0f141ce802b150e28ec005829b003e285c5179043144227b4344840b0d9e2e64804854903fa07fc18b85e307b61974011845c803f09ac00e802b150e022c13d800b052a0e741e2829b147602347438d2b003e1ac450f88f713ce13542948f3b03f6098a00fc01d00562a1c1358a3b00160a541ce83c50536023469580910df2022c00f80ad150203042e79008803f0f140158a8700160acc00f408b81160a541e2839d00562a1c00e800b053609f4048c26b003a002c0158a87052a0e741e2829b1b5e07cc0e785a114760234695809100a60d147e280a883e7053c30591710b9102a60f980a9233902461e28daf235e00741ce8a87055a303c04885c70b9a408c05685cf0d7e402410780c105bf34244e042ad878a36bc8d78157181e0242045c02b150e007414a83c5073a002c14d808b04fb28bc4e38a2104f31a24529408b803a002c0158a87052a0e741e286c705361be451d82ad0b8e173413e85cf14e6182466c9009052612b4870802904f21354056808b1a5603044b68a1f13ce3cfc3158773080e29c2060c40b13d6257479f80c0855b0f140ab82ad05671fb4159809104421b1427887cf0b890ace00e917f08561e7a156c3c520ca005c45f88c916a6232a14dc8eb12c224a44fa891313f627f44dd89f713c213543918b711e76429c2048e0715890a5601587f485230a3c49b8a20851f1b5c6dd428584d6288436789ec84f744d443e427993ea2944508401f8a5a005c00a88c90d62232c7fe801e84ef273c2c489d284d71b24454425f978602264e68b5313a9002e044800b04be048e0918a2a84bf02240e841fb8c563d5a044c01d0016024c04b802b0fea306468a83c705ba08a475881df0fea0b74049809701122adc82041df8a220fa4187417593fe273c4dd8377061238840ac400b80562a1c00540fb8a5239f455e8971144e28740fd803c80171ee4005408f873e0c24611832b0f6e03cc07a868f0d2229ec4328a49042e14040ba400b801628a42d482bd003a28ec005808f01f600ac56a81de84b32af412f8a4883bf2af460f852912e2284c4eb89c3073e308c7038d831e4a09640ef856881f71ee407d42639c46446207dc08f04a614a4005801d14760af42d48a3f157a39f40fd80fa84ab2af42948e7d03f725c45138a1d16e6289c5098a1d0c56189c3aa90ab14e1023e0e8800b803a00ac3fa82dd01263454114800b150e28ec0fd82550c4e18ac04b82dd1d6214a41e3839d057a16a404780ad04b2271c4db891d11be25544e08a491a22097e79f825c84b3189c3158529157a39f479f819d104e29244168851028609641848ad304c6097c5a7426386e60f6414a835084bf01842f1840103aa2d5a12ec19d158a29bc1b983d884b3276c4ea86c91a220fac537829b0e721a9a047c09705ba3ac429483c7073a0af4049808f0d8a462c0e991b3085a1b1c22283b3109a00dc2b08259136e25544e090351492344479e825b86e629ba12cc0370a5203cc0778f3f033a0214524867710d22074025825915a6085c7bc8d71080109660ce89d5134234447bc8a6e8453006c11486c484ab002c015801d147614a43fa82dd15461b120fdc00b0a5200ac3fa83c705b60b741ce87ed150e345400e8a3b012e26fc4e98a1706120cac07280f50d8a10b42b4825500363ac40fd8a150e3234943e9903284ab00ac68a87f505ba1b144b4893105b60af404980970fbe462c36382291d6210fc0fd83b3142a26a438c82ef0e42431c1dd879084530fdc4bf400b80561fd41e382db05ba0e745438d150f82007451d82bd012e16a44758961125227d44e789fd13760c24114801b015a3ac44fb800b0c56189c524832b07d643ca005c92912c223ac36482551612002a12ac7210e461c644fd42298fea0b743628d150126025c00e897f07ee10fc1d98c55045100ae015864b0c9a1a4c0158278825b0c0c785409b806e305a015c01d0056094c04d812d1a05088e4ff89cf13760ddc8508309166637ec1a9835515a607746e48870825b00ac5e5812d003a026c51d82550446187471983c7003a42e45098bb901ca00ec19182bd14520dc418190731b0e0c6c4ca8dd71f8e305c4d6850109ca3b2212ac02b0136094c4eb4223993228a400e861d0056094c85c89d71426187465e8bb9157a0af44e1839f06122b4c07980f503bf00ec1b88f6b1c5a077c5b68d94825b00744fc809b803a28ec04d802b044610b430e8e330259088e326864b0d763394820412d9796094c325801d13fe273c1bb87c70e421c640968f3705b22adc21f409b8056007451d82530c3a026c40287ef05ba415c3628721085a) (q (ReplayFast.packedGroup 6 0x27d44ff8223139e42841bb8f4e82b3007405480f1003e002c01587f50fda0e745a2880502ea056435e8179841e05e20bdc3091c4105e660f8ee1231a0ca42f28b7682b31b8c3728799087e1c64362813183d608c2054c01f015200ac2538e2f0fd903ee3fa8b451d6102a607d802b001602a4091c7f50792168a07dc29501e2002c1e5802b0fda1f3c63640e386460f0477b80e3122103c6078801f005603ec0bc8c1881f703ec1e280f1001614b41e2894f003a3db448640fb81e200ac00f800b011e304a078c02b003e002c3f6822b011e1a4c2538a59216e1f4c816408f8fea0f143f685a3094e45046d0882e810720945a7880f026203cc756402387d21eda00fc01f003a008c0418d028047023c00f808300460074005802b01e203ec60c87f5073a0f246d791af165e24242f2914506ee1f1c390872b14220f6473b82e10c261aea07dc5110dba3062078c08f003e020c011800b0056306407887f5073a0f244a791b7026a0ae2078c9dd0a521b741f48d22811f007c0418023003a27e400e89ff139e002c01587ed100a1fd41e48913011e2ae42e7917114b1023e36e817e8107023c011c01f0046048c0e840238106007400f800b0056008c7b780f10fea0f2c0ef86dd0aa103c64fe8a3522be2cba011c02b00461fd400e801f147603c407d817b18d6083c1ce815882f7002c01587f5078a1b1c6d7839d02f607cc50a89c5143e32ec36886cf132e26bc4f5804f0876145424083fb04c107ce005802b0fea0f143638daf1eda1b1c0158a1116761b442e789a91502303c30a417b8d8e00ac3fa839d003a2724511806519761b3c4cd89ef009e10ec28a896b090103ee00e8a3b003e008c078808b16fe0074078802b0fea0e7407d8c6b041e0566684847081f700ac3fa83c5001603ec7b68abd0a520e744be83e91392288c4a781fb09aa05642a286a9199a15241518d7114920c04634831707b105662058da913dd03ee50c8b3d142103c601587f5073a00744fa89ff13f626ec4868b3301f627dc0788b3b0da21b3c2e789a513c22a0430a82211f8503ee11f8c6a81e3135400e89fb13fe24a44b088eb0b5227dc0ac872b16761a2466683890b9e17a4540861514de018c5a781d311362e0424981fb151a0b2c38840838f06008e00f880500561fb200fc01f0046020a054ce850d25008e011808f80563be2041c17b03a1008e015801f00462a1c5144023803e289c00f801d1476008c4fc8a13157a022c294897113ae270c0479161010607ca044c2ed0e521e42011c7b90045021e7438abd0f221e3c7a08ac4807b1bf459f4023803a28ec3c1801f147e27e400e81cf0b52284c011803d143a1c8c3c882e704aa03c201ec2d101f5008e50e819d015201fc315803c803f00ac543801d1476007c043802313fa285c4ed8a2f2086240c4a0897906460dc418190ab1b0a2cfc59486890d1e1a4418d8a21012203344d88a7b1b9a210c44785e301ee2e840358c7d0ad9008e0448087003e00ac543801d1476008c4fd88ff127a25d450a89d916ae14a48558d87012226bc716837903e20e846ca8e3918663742011c01d0112021c00f802b00163a1451d85a309aa1fd473b839d012209440e78023033a09641778e2d1a9e0f7c7a48abd13a60e0c0dc821d064e1c9c3b98a7084b326844d48e9711b607ca128c9cf1c5a2692048c2271a5d022600e8087003e00ac00580911d0a02220e7c03b006e3d1a0a6c0f700d5024600e801f00562a1c26a87f5073a053404881ce84173cfc55e819d0d122e6c5b88b73167e38a418640919476067426a8091041623fc49e8a1f16ae3cfc0fb83031b0e3dac6fc8b26841713542948abd1cfa07ce0ce830306e2361c5e18b271a460c6c05882e70d1e1a445254091812228520e7c8eb125227d44fd89f717360c0c79d83711b5a3dfc5e1831b1072377a0a6ca3b033a273c81f89d311c624844ec89d520aa3b646888f3f01522d4c2028e2900c618ac44984351c6502260448912826320b453580f300d5021e3dc8086825b0dc45ab8e2d052e0d4a043c01f00562a1c00e808713fa276c51789c7025a2882043c01f00562a1c043412d8a5203061848d3481532e6c71486c90e463ae45b9819d0a523cfc0548a6f0ee630cc52440a98e46086459a87908123274c0968a10811700ec01b884c8113004c00b801519f61ac429480111195021e00e8087001600ac2d487f5073a0f2c0c3808901160d141478c1f0416083c35e86c5127e11bc098856521aa05344ec408b8dce2fba044ca3b010e09ac0468089047238b412840899a56067404489d922ea287c4f58529164e10c468882e704b1022660f8d79033a3dac6958aa90112097c593837116ae0b9c1a9831b1c7209bc0668d9502861dc442782191ef5021e60f8aa9125227d44e789fb214226ec4fb8b7d1e760cac5cd83711efe03cc6a5831a803f00ac77c87b9003d008e36a86d71345007e00e800b00562a1c14a839d078a007c01184451476022c04889791282240c50b8a2f138e28844d881f309aa3cfc3688b730eaa342404382131cd9024614a83c5003e022c060839d012224d44e08a1111ee26ac8be8f3b1ab23b246848e07039d0246060802b150e0a541e2801f011644f400e800b073a008c2948a3b15fe011404881fb1cfa02a4855830120be26bc6e883290706) (ReplayFast.packedGroup 6 0x3dc215dc52913e90ae672982b380160982156cfab13910a6e6d588a520790a5e4ea8d5113b90a5667a89c884fb2b4c865832e84f7337c51c426f940a28343958a0884d714743d24263875626f2130c529188d097e4528ad284b3468c3d642559d9a256c1b342539396208451c42518e6e2ed2125c96f141a28642e889fe847f29ac1c28b4e846b3bcc347874284533ad41828bfb0e8508761fb91710959084e154871e841706b40bf41df902e224c2948bb70ad2305c004843483bb452c50041d188721064240417f8c9e002c328400d80160032073c30701cd05ee63781f70eaa1a2459d8b7b1d060c441c787b7104a35ac6f4416380da152209ec21710ca21a453d80850a66189c2198568825b1a245d740e3831a062c195408f811e187400587e91459023e30e800b011e423c51c408f8f72187400580e30c3a002c09686c9011d04b65128b9f143d023e30e800b02c6023c09686550c3a002c0bd861d173e002c2d48a01121625244c089cb20a61c8c344830103a104b609e800b0c3a05fc096816282ff3374519412d8e462dc40968cdd1f4904f630e800b027a05ee83e8a32827b187400581630e461a2430e800b16e204b41b78b9f1936048c77f89b50dce46a4328412d827a27ec49e8975138a287c0968bd8827b04f40b1ca251b161f8a09ec68914c22e7c85c8a011292272c096c6f102c5048e5008f5b1449038e51b8af5138d023e04787bb1469023e30e800b0f7628e45cf8a308047092c82b401d8e9e252c3d3400b825a008c00587fb0ff2007404780e313b628d40918c5e81c7008c00e80e314aa048e3908ca881c7002c3fc87fb012e023c04a8ef7079628ac04780970016190c0bf813c811f129c005864315223d542e690a31b25007600587fb0c86023c0918a290016190c011808f0ff2038c0bd81dd0016190c56a81230caa00744fc86930a520c0c0c3897111f60ddc3db8c5f06fe07cc0cc873514de209442a885f20a23e240ed8201038608e489441dd8016190c3fc8123145505ee4eb81238fea0f1c09140e38016190c12980e2811f002c3fd802302f628a400587f9011e16a437d8a2b1386077418489d683bb275c1bb839f06fe308c5ba8b3306a60d540ee80b710e105ee011800b0ff61fe404786430fea0e740ef89db146a05ec4e341df8046002c3fc801d011e190c3fa8b45073a19540ef820b136e307c710420b803a002c32a80230ff21fec04786430fea0e745a281df183e082c00586430fea2d141ce86550a5215e4109832914fa03d41078e211cfa06743628eb112ee1f2c35e842d087e1b1c2b486e7120205e44d0420b803a43ea0efc9c9171a27fc4be894513ba14a41848b7d1dc22dd479f820f01ea1b1435e842d087e15a437389b302f230cc26c8ec8811f002c3218253011e47b20e9cf410a1505d61fd887e8047008c09641258e621ccc412402b87821fc2011c02302ea04944ec88ff00161fec5178975003a27ec61486430b521f1c72f87350e7606640ac88251096217c0158d6f04022efc3fa4125804605d4114800b0ff600744fe89db06ee410c3e087c720b61cc40cc81251452002c3fd8903128225e400e89fd13b602444d883031a460c6c066834e824b276c4e3812521ba0c243828352839f2404617878e82eb05d4513817500161fec1148a2882eb077c0118175003a073c105800b0c861fd41ce80950ff6007432a85a90af2160c475896113fa2784392843b0a2639dc27b89f707322dc45f084130f9612ec4d28ac11bd1073e0ef800b0c863be43fd801d0046073c4fd88ff127a25d451789c50016190c3fa839d1e7e14a426a865503a607ce39d8f5e83a72f7453788550439073e0118be702ea077c04a8beb0c2a074c01181f30a52002c32187f5073a3be426a87fb0caa1f7c2d48aff039e08a44e3897904262ccc07a80f3201e39dc4f6857b17d220945a7880f106e18fc724422ba0b62952114cbc10045088e73d8c04843b067410980f501de2b145d942138ada387c19741f380161fec00e81f2841715e44fd41df8046002c0ba81df078a373a0f9cbc113f9077e00587fb22d1008e011812d9baa002a011c00b0ff228ac011800b0ff21fec0058643003a27fc5c6812d13ba28d451889450fea0e740bf8f770416288a0bfc00b0c861fd41ce89dd012238b44d9412d8a52277451a89c902fe0c241cf8695025a3b82011c0230016190c77c41d19af2109a0bcc2ef0426374c1ef402380161fe432187f5073a2724458800b0ff2190c3fa801d13fe27245c6839d0d8e3cfc2948a31128a241c4be83011a12381c7b587b70046083c0f0868f18aa020c36289ef085a15da0bac00b0c861fb400587fb02ea45e400587f9145605d600e800b0ff21fec04980970c8634543fa8ad5073a0b741148eb102ea14a40bc417f93ba0c240114179a0b6307c52a8022827b048c2538ca9046a303207dc155152903c63af87a881531b7435d402b96ae276200fd0e90a89002e078801f003a00ac054800b0fda201407d8ca90e4204f207dc4a70e3e368466582a90d79002e00e80a901e2002c01580fb0246340a0acc37f1eba0e0207dc01d015203c468185a9003a28ec00f86fb01e202a40bf815900561fd407d839d02f10566015800b003e056400e80a901e21fd45a28db507922e8a0acc01d015203c40ac8d0282ff)))) (q (q (ReplayFast.packedGroup 6 0x1eec4e787b913aa1b242c488e312b224840fe880704ee277c08c83ef0ca200bc3148bdf019a11841f58f31158e10dc8aa446183fa1b2477f8b990d520944202882b111a118208cc7b10f6a0462328c1fd179a2f243d984671dfd09de4e789b711c6248400589d10a5610fc4e982770ba20fbc6cf854514f2101430f88bc887f1fe4213c42712ae0a7626387f08413277418082390f720a3c53389d50f76273c471895912421944403831d087e05b4066820914c235cc6c6868d04233bcc771829d221d08264ee87bb139e08e43dc8a6706020c74066828f0ca205b44ea88e312b2248439c825104123bcc1088ee30d5119463dc8a6717b1156e3f78ec70ab61fb2327c869042d100e1f586a70d4a07dc201464d93821b244e3464b8e1e1c443b987711c951136223844d0a89192650c8509146908d66c18aca8007000c11a425f8646097a323c1a923c5086636482188c870c0479246138b1a184a0fac59115cd056e0a891ac8297052c0fa415182a207d206cc0d903e9036e06d81f482af055c0fa40ad815a07d200dc01b02b5006600c815a82070064081463f93662fd44f7462b946a26cc57989ee8c4f269c2ed89a48c2b174483346138a5639d2307c3712025183631a80f5177105f6506861f143105ce0be817305fd180e8d58a388b93051c8bb442792ae0f2421345c39fea27e22e0cf690d090b1e74882c68117022c49445bf8a5215e456145a58bda0e1c62c882d17c6214c1eb81c28833106468d45a38f6a183a2c9c7b10f8a14f435245638caa187c2b1901a82d305a40b8842a8af70e3464887c68acb28dc2b1c00b1415157603f80810efd156e0d7918a8ab306fc33245579cb2306c275804f1ffd0c3e18789be8aab284450a8723142d11ce2398a008aa71fbc3f681af02fe104c67384f5172515463a587188a9f14c44de400f933e26ec4c3800f1371153677d8f5312ae106a296c3031341149e1d289d0818f031c0fa45218fde06bc3f6451b8606277a289c0e517e114464d7872b135513de2cf8686847f00847d1823f064113464f689eb22a632ba22fc1af02fd108e22f8422898f191c324835e898b13d40d6835e858f0b1c70e44939f460c740108321060e0e1477144678b1e034c39c84930a92208c3da84668927034c01086a301ce0c840b88ee289071a3410b440394f6100c537447f8e321c7c26484aa88fb1fb43f78c21035e0d7a23dc20f177511e62b4856d0c3e32da23bc3bd1f2111d617786cd048511ce2e88a0e879f0dac1b281a7079d11c66e28d1e88db0f141e1835e81bb03740fa443f86022f3217fc28906d5094e21c841708f9093e2c28998838f0d7c1188e54825304a450241458992335435d41298d92282a07cc531018101ce298856c808711b402188e50dca1e943d382e100e628e423881c70dca010c3d382f900ee01cc51c82f705c21e940948a1b0e321c5c2758b6906be051c0a2836706de06040c183e103823db44ce8a010b3a03e42af90e707e905161ce869880e71b9402187a705ee0be43d287190e2e130c275807706be1af435d82a919aa395c64d8f62808704a437282ff0e961c6438b8f8d0d7a1aec8b8822107ee0d7c021807300ea094c1278473087d01ce37282ff0e961c6438b86bd0d7608847c6917106be010c10788e5139601dc3ac8c2513bd010e1fb804300e601c40a28cd50552182c8818c9b0b8d11ce812874b0e2e01dc7fd84c50986283c68284810a622a8a17fc1291001094e3a687a9038f130c38b41298dca094c09481c70e9a14743d441c784a61ff437281291f1a071c17f41498292172a17fc7a90cf219cc28b835f21ea0bfa0e3c7210d6504a647289cb0ffa1b943d1879d05f20bdc094867b08e601dc0e381cb06be26746548a0f0a6216140778fc088e71b9435e86bb049e1c5c262849f22e22e2a094c6e50d7a2394126824f041e04a2238c471139511be42b8a0084a71b9423782f704a60d7c28b846d0f49094e37282530d7911a63a6826a84a7239423782f90dca093412782530e96184438c87170f4a1f7415484c31cad094e107846914ea071c094c9cb04a62d8c06480e501de04a44ce44698e2e1e9426184690d7511c667f89de88df1b943d3846d8e421d2c3594469858e3352233c1711035119621d8ce488c712dc60244618ad615a407b8081086907364fb86c913f9030e06181cc88932fcc2b18d4c86ff167c027837e888707dc0038021063205b46964127878e0f24093835e88831c0c2d94039806e00e45b1891c886f1f8c16887e6885715fc330442786be191c3f644218f120f8220dc3c906bd104e76387ee8067279c39189ea802f318c4fb401588d61512009c199002e00540098889006622bc64183a51bda233a1fcc1f71ad61eda1ebc8a3097e2d3c7e485f0876714c43198d0b0ad20fb424a41bb837609d21ccc5d51cb50e062e88f4a86ff147c377848486eb037c0e5812a86bf0054009801721390d462998e4e869f183462743479402179451c433d8e52398a068c0d10a8d0cce4b2800b13010c9e29583d30f8a1514152816d097a2d3c031888b11720ccc19e8313064e08d43db433d801202cc1eb43338a5615141fe83278a8a12f453c822914d50c3e314861f1396002c4de430d84f6002c137425b86ea096a17fc6bb19aa1c5a179c9c91472409c57a42cb98ca) (q (ReplayFast.packedGroup 6 0x203c1148725058e2762196c42f1d562c3407b42c791c608444ac8829116e0c8c37d87430f061ffc33540138e42002c4ef802d05261cf45f489db13b2004c8998f37058e436438c8d9d05b200fc1a0431f805a27742ed89d10016277c2f6821111c6256449089b7183e16fc1dc8f1f149215ec5374209841229544ee420993ba1f0c75389dd005a1f0c2f68211022227344718959124208241fe853d065a209440783050f6e076c18f432d85460c82104c111139a00b42c6853b04110846016821113aa1ee40cc89dc842300b429d8111139a102c06a858d041340fc2a4402d805a275a017c3011a7900b601689cf0f762cbc4ee402d939e08244e8802d1242256447187bb13ba002c4ef865521e200ba016c9cf0f76277410489d10016277c3de89d511c6256449089d314ae381401689db11ca0a6a016c7bb13ba1ef44ea8eb70222273436788e312b22684533802d1eea2d3c1c78f988413273c10489590f7627742f088e30bbe1ef44ea8eb7169e20942ea89d3022227343678921005a1b9447286bd136e307c107832d042207dc6b587b701e63bca108cbd9063a1f0c0578ef30d4d00b62e78111139a1ef44ea86cf0f76277447189211342299c46e82110f860c8418c80b30059084647189211dfe35cc3d98ef307f60c7407380c91312166c2af42098f7627743de91148223111408889d70dbe1b9c3718209139e1eec10889dc841314ec08889d70dc6276c37389a10dbe1efc3e082090d3518e631c8668822304444eb469f8d3e3c322adcf4b0a8a29e4772421193aa3adc4ed86c91342299c7ba87028223084419186d3139e04444ea87b9183e277459785db13a2002c36641118da6273c088855b13b91bde60386ba8ab70c8c60f86cd0016156c4e886bb0ff210b45ff89d28d9b0c8c14d8caa82230c8c471895912421f040cc86f70016277c14d811117ae1b3461b8be519a21a4c0828815169e21641db8bb28def15e44718959124227442ed8be1064d1b4e19187bb0f7a27744ea838716f629544ec87210d7a1aec38b8719041e0aa4369807500163352108c9b7005e1bdc4e787bb0f7a27744ea866b0422295c4ed42118f7a1e0c3fd821113bd1c0e4ea88e312b225dc86287c7188605c473246f78dee277434dc70313be1ee44ea802f11c62564490866b0d361ff44ed469b8a521a6a381c02f087e26da37bc6f713be002c42b89d08def00bc34985bf0d621bdc0cc865511c6256449083ad172e0e243e387c907a6169237bc8e312b2248470246f389e6117a36cc6d918091bae31791068ae303942b846d3936e0a6c684427d84fa2772365c1f702323ad21cac9d90f72275434487bb139e1fe4365832307291b2e00589d10a56422a1e5c54d0e963d4c82b85210795073e61981ce8d87089c1a043b789ce0b14416427d91c614ac2e885470f9205b42a287c5097a25641528b4f109616dc058814103121982088c9dd219625644908bb90c7a18ec0888a49076e2ac413e4111a196262429485790ada1a4c4718959110a1b0c365854902220f9422584108d9b0eac5e946cb81a62622361c5290af203443498eb714dd03462f780d08d2717b4852887e80270a4c5f489d9208a0b1c009466b805e1954471895912420e544ef866b0f721ef44ee89cf070e1f1c59785db0bde16fc70286b10d2519ae4eb89b7072a277c3358783042323944ea88e312b224844d08a670da21b0c1c38383070a27743dd89cf207e15e43288eb504223b8c7b285448d871ac436888e312b2248418c83211d821ed40648eff0d520fec25e86c3139e1eec4ee8e05165e3adc1d685cf02de2d3c2af882d0ae62b0a361c0d50a862cbc1084693875a1692335c39513b619ac4e7903f13be238c4ac89210d2627743dc89d50d371afc36485790b7e3ad435086b114921a6c02f8737081a363c20146bf8e720e0c0ff8ec114c11ac61d78c348d431ddc1d687e48d3729bc6bc909b060e2032349c9df11c625644908e5f03e616fc62c466b8f761ef44ee8a5713a90e560178427136d09de26387ec805f00bc4e988e312b2248413b89cf0f7a27541ca85d50bd217ac4e8800b13be19ac2ca8eb714de223c3148ac7086e1a4c04081b701da37d473c86650ade14cc22784348d271654524867b83822b62335c9d30afe274c13b89cf005e0e542ea89d10016277c31485eb0bd21ef44ea88e312b224841c387c70e82381453784370fc60ebc4218ddb149119763178f390cc10e56597802e84ef09dc0174327864e0e5213bcf6d13a500be4e989b713ba1eec3dc89cf13aa162401782771342299c36881191a220fbc108c6d10ca2238c4ac892108c2102c32e80d30cd61a9c34682111d8119ae202840b0ca204644718959124219ac75a8ee28cd70a9414f8319005a443a32ece01063a0c8477187b3054a3bfa230c6d11ae61aa480b8d69054a390213bc9db11ca275a017c9dd0f76274c4db802f207e27743dd89cf0f7227542c483ef134209dc2308307019a3c42230c95913ba1eec4e787b913aa16241f788e31a2209dc0ff8b4f12423bcc0b183150f6d09de4ee87b913aa1b243dd89cf11c62564490827714c21aa412884050ca211845354651860e033418e446193ba1ee475a89d484ef1ee44ea86c90f76273c471895912421ecc18e89d7019a089c77982511b1a1af437389cc805f) (ReplayFast.packedGroup 6 0x292a10ec097012605fc68a40bf94161dbc504408f80161a5429d8123081a102c1fd87230d121bec3c1836f1302242c4a487c107060e1477f808f14c226d403685111436200c2928a2d0b12162c3738a79133a173c02787dd0902132410e408f8f82002c34a853b0246103420587230d121bec3c1836f1302242c4a48383070a3bfc5a789b514c207dc18b831100da35b429e8a1b100616242c58a79133a173c3ee87690b8a172c76e808f026a316c1a180bf01ca317229ec7c10016260448585a90caa3d847a545118caa1c8c344800b1302242c2d483851ec2298418b8f4a871b0e3472e8ec0896f2afc51b44718dce2c7a22ec639105a3bc471d44559c1e095206bc0d7000e4062217c4950b650f263738ade8763467c5a587a8871f3efc57c8bf486d3165430f8bf1020e10aa1b0c99f1fbe26e21a6ca351f0228c2197c5e110490cb64de85db13750a76598829c863f263c06989f2861b14c431a80ed0ad50a562ed832684830b843d541b7860a08020cfc3af0c3503be30f85d50f920a942bf85310ad605a42158dfd0f6e16dc0c580b9169e0d347ed40bb8bc2322a018d0b30f8200c414a8cc301760cb40cf827b058e09041cf80bb0f82067c13d8031052a330c1968b33058e090458181b7033a39445378855217a1f0c7ca83db01de0812163c7fb052f308413b419f80624594599803122ca06dc566819f00f201ec217419f8062459472881b701762c0c53788550f8200c414a91650fca067c03f82cf058a0cbc79783de833f00c48b28acd036e117205dc7c100620a5405d8af704f502ee05d834b0f8215fc0db800b04de17543e48dfd054a0e2c30f853117e219842db856108e102ee3e08655217a02ec2ea830c81771f04018829504820c241d8832d1e3e2b343f381b719861e0c317842f00aa399c0cf80ba848327640cfc72b13a902ee49e8b2080631f0405d827b006212dc0cf8510836f1cfc3988a1e833f1ac422a86550db6160c5978e81097e067c1d681b7048216fc7c98a9d0f6a2d1c6ac8b3684832cbc25f86db1d023a2c1c38cc30f0620b42178883113a016c0cc8c9502d63c9c0fe83e10482323a0dbc4bf0a621784561842e833f2cbc25f87c116660d8456687e50ef610ba05dc03119861f04005826f033e0e741e483c707820d7c26a80bb01a210b427a87ed0ff62ffc19640bb8b0614c428880bb217a18d43e1856b03160f6a0cfc7c1001609bc66187ef0ff63f9419640bba17a2ccc3e184bf017503463728a428063330c1638465058e00c4661843919c900c666182c70dc600c40688cb306bd03460688cc30dc62e441df815a81a3061c3e084b70a2242f43e180d104f6002c1378aa71fc20cb2068d0bd097e1f0c3e0829715da0e9431d8b3301770f64171842e80630b1c0cf87c1096e144466186e30e4210b401880bb0a3e034461e8341045e0d7c3d287a90ff60bec13d82a7056206dc0a88368836f0e1c0db872b0453249c4ec41b7926a23dc4b690ef1c090346661859f0a3e1b8c39080d117fa0d7a068c1c9035e2f9c33f40bb896e1444196810506461f042bf8bff04de002c13d838f158e3a8c61c856f0ad200dc05d8561032e03dc2998843107629ec06b8e00806310b416387c1096e144411480d1065a16045ff88d704de002c13d838f1d4630e42b78569036e447401b80bb0f6214cc3a0873f0da200c403190830d51034611480d10c3a330c28f842d033e1f0437187210b0a1e943fd827b0fce15a41ce8531068209bc117864506bd0346661851f096e08a4216819f0f821b8c39087a50f521fec170827b01a20c7c2cc853d073a3f2a29ecabf07be09bc0d985fb0cfd03462c285290ada3a8c06880ed0c761a4c21783ad07be0f6408387c30a8d067e66186e30a7a10b421d84390a9608a407287c10b0a15b4298826f0ade002c30e827b033e0e3a2a5c0fd099e00fa0cfccc30a3e1b8c3e085290a620c7c13785990bf619fc0cf84cf228e2ab229ecce5198512de4728cc2836f287c398873312da23dc66187830f8230e40318b4f114206dc28684d711562ffc18641b792da24d450f87c10cbe19942ea81b704de002c13d8ef116a911861858bfa88ab160c1c7832d1872357422a8d9108c10cb61968a1088ab0e3c2c184bf223a1f8c2f58461010222ac3bc8ac315b210c447f8a1f0a6a15bc3a086cf104a15f422a884502161a8c0c780f688c310dc22ec6b1085f10bc50f874122b110be399872b229d0e3e314901d065b1cac50a41b58c7a06d218fc9fb0e5627da163c9eb0e56279a114c9970e56264a108c6e30a2a1e920d2c211034a0062108d147034a006a08ec2f90f5d044632f866109720472016cb4f04a207fc356400d8dce0032009c8e312b2248408889cd005a163410880130f722754367840b009215147698549019a0824114892112b2238c08889cd005a163410880130f722754367840b009215147698549019a08243e081ff0d5a1ce415289d713b611845ec89a111ca26da114cb4f1de63f52104c061097e12dc2018d731cc1012620586cf0b1a1ec43548b2303fa07fc0fb8d6d10322d3c25f84b90a96117406980488027277459789dd14aa0c7c191802d0a761efc2e7914513ba176c4e8820901a6262429f80cd0016277c2f68695042204444e6858d11c625644908013104a20a442288b7065a))) (q (ReplayFast.packedGroup 6 0x16403c807b00fa01540af813b229d056611c820702b2083415b871882b308e4103815912f2057e3a4871882b307bc36b8da282771b4409280a1013a2bec123401d8e321e9c00e82d305f5049609286c71d01049609286c7014202745858246824b1b7c4ae86c7085a160c04e80a308b5035e00289de80ff01fc2f085df105101fe3e487c507161cfc414400581ae04ec00289b5125e289403f8d830f7a280205ec4eb07e9000e0138829116e2d3c0f88d6d019a1edc0018dca80ff035c09d80051a2619541be830306362a6c4da81f106f224bc4a4802702b215ec62f87c9097e205474788a7024a17c406681e2800b08e474e80051d3a08e406b813b1536009c2bd837d0606286c5538c5f0f920a8c25f88150b0221443db80bd00fe001c0eb8d268277064c1be87c9215a057c0b2813a83270df43e4823906f6317c1be87c9097e2a6c013857b060616043db83a5017b0df43e48a9b2056412c0eb85b100ff2a6c62f82a306fa1f2425f857b004e20a4439882510be2054428830304022dec89380bd028601fc0c9861a83b7009c40a88250b02214440787b70a6e050a09dc37b000b0c0c2bd8a9b004e0df43e48c5f097e16043db82a3105221cc32a831b0a7e37a409d85b1000a24a41ac912682cb2a6c62f82a306fa1f2425f802702b215ec181892f074a412c18d837b1d1e059429f81da82772a6c62f82a306fa1f2425f80270af604ec19741e3804a17b472641db8b6237a20b2cc5f06061edc1d28705205505661be8c1502ca0df406b878318e6397c3e48c5f097e15ec2f08027105221cc1c685b110c2056439a83030f6e15847388dee82cb056429d837d01ae1f2462f84bf1cbe15ec54d802702ca08e4689837b0caa37a20b2ca9b18be1cd41be87c91cbe31cc0b2415983b6035c3c18c5f0e6a397c1be8c730f922a6c0ac8a011ce205960f1816521c60e340eb8f7b10dd078e0138c5f0e6a0df43e484bf1cbe31cc2bd8303102a20a42c0885110c221cc3db8201071a02f414e41599536009c1be8c730af60c0c0ac884b106a0e340f1831a853b075c89641e383320df43e48c5f060614fc06687b70286064c815904b0afa078a0edc37d01ae1e0c3e48c5f097e397c2bd83d30bc228044758929104a39c460a813b86fa1f242f08c5f097e15ec18186150275035e2bd837d0606002c14e8c5f0f9212fc5548a9b06360dec15188151052214441f887301ae0fe4639838d016219a40a183d303b63a7a334c07f0746186e6de902a87f3282c1e989fc81af0c0c2d1829d15520df43e4837b0af6317c25f8a9b0546018c45c88250caa14ec6f480d7128204941fc874281af0df43e4837b0af60c0c5548c5f097e2a6c151882910e631cc06b838d86fa0c0c1aa90e3059236f206bcc5f0b462a6c151837d0f920dec1818aa9097e15ec29d86551bd216c43db837d18be2a6c15187c906f60c0c55484bf0af6205441f882910e60c6c29d8c7301ae21842b086d714de21945d482ef1c5a0f841d0810d1aad076e1be8ea90f920dec62f84bf0af60c0c5548a9b054620a443988610a6216143db856103b6449c73e85ad1c26373209dc5810f6d04962bd837d18be1f242f0813b02490d6662f86fb0f7a00c209dc4bf0af60df4181813b0c2a1eda14ec61b06fa1f2462f84bf0b461fec3c1857b06062d5c3db8aa906360dec1c68e4103b6209474786fb0d1e1c14018835306b20e741cf80b1101e24e448e86dd053904ee34887330275186e1be87c918be12fc2d186550af60c0c30d8b5715520c6c1bd82a30a7e37a441289290c29186e29d85a30caa0df43e48c5f097e15ec1818b5715520dec15185311bd1185e2cd89928b47168c005837d0f821f2412587bd198104ee6b08705027518562d88d6b03ae438a2f3c091140d168e005857b06fa0c0c2d188ef140624bc6468c5f0f923adc5bd84bf0bca29bc414882510ee21cc41e831b1fa6035a09dc13b06b1168e2bd837d18be1f2475b8aa7097e178449888f3104a0fe61be830316ae39041fc458185463d0c2b0457d80fe050a2bdc0a1013e0df41f045618d3a350212fc25f165d152e005892c8a7b162453c854507de3b8a28dc3430c2d146678d835e8a031404310865e88e7272c5298a00879b38740bf85c484bf173c2af408f811e097c5128a1b14720e1c3de886d1401097e04790d3146d086621a8d49081d060e312861482331a347cd41158ee20862047c08f143641e428d8d7713be0dc4594899d0636033408a89df1b062d5c2c4853b04720dc451b89811216252434a86c90d7e07dc036905d021e173c2f18d7108e62d3c4328ef30d4a1c8408c8a2d04be0d0c0c1425f847231040c1c9cb04be0b0410b411998da0f32047c803146e286c4c0890b1292023c3dc8a250d921eec50085890d7e060c2a2810f03ee04620c1ca1b030628dc51286bf0b1229e43648981121625243658ee2830703542d18d78821f146408741818f6a0c147718544822b1ee4512408f946e173c3dc8a25130225243dd84731402179c0c087dd022a28cc82e8b9b011e060a0c0ca25146e26044a4836f1cae0604519905d1736060e2a18ea700d9060625087570c1241fa0a4c1830302052425480c68a4b17ec0aa86450b8d14461d8871885bb0d941e782dd0d7913261b283bf077a0d7a240c0970126194a076c0ed01d2) (q (ReplayFast.packedGroup 6 0x2f2037c7531fee040c0c281ab0b920e5a020c06f01be07145a88040817b00144e9400d8afe26a43b288d514761ef4508800d167a2852006c57f14821d7c0068075132229040278a3b0ae6246c66a8203017a12121e6ce6b142501be0458a12801b01d43ab89911482013c51d8573001a13b40378d01195901be2b98a41147626443ab8075001a13b43b288d50afe0f342548a13011601bc2abc005002513b63de84ed079a12b460d83f7040513b602784ed1a02155c2e247658f7628ea3abc5cf0ead1d7e3738a128eaf28ec59782698f76235212fc38706423b0406486a907f6097a133c267055e09a23a9c343193d169635881990a5215e45618b2f0af629541d685a480f71b8c03d8f728ea31dd40f3474d8e9a1fb2379c7ef0de61c5a3a6cb2d0fdd05fe04b809302fd1d1e0e48b5102551d0e448819c8c5718ac4cd4731824a22dc3a347258782470456e471b90c6079a19ac335018d106e21680a8878f0f1c20d471597fe2862388c1931d1918160dc86688b0b024481c45258b0a2652179c0310f8d05260188a5481f7180c82c406f8a4a055400580fb0292171c52685cf0c0a3b3414083bf00de0dbc3e482f2829303ec0d781ad15b6052470e40fb812a03ec0d78adb1c3a326c04a84ad0f7632c20a4c15506ce3b342509177029201da22cc5bd0b7211642eb81168e1b0e1c4a94705840e0672381c27d10a101fe0f780a280ab064c051403580aa01fa001c03500aa000a0edc03500aa076a2c0c0550b011bc602a8e8e8a7b00d402a853c821f015401a810e8303015401a8180809300d402a8048841300d402a8208852b00d402a829481db00d402a80ec805b01540164111806a0154088445d806a015422e455b80aa00d42ad45a580aa00d42d2464b80aa00d4325440380aa00d420143b780aa00d41db4327806a0154193425b80aa096a233c03500aa119a128c05504a1110e02a8442847f015401a823e8da7015401a8dca8927015401a84928777015401a83ba8767015401a83b283bf00d402a81de8d9b00d402a8ee2827b00d402a813c82c7015401a816287af01541eb417b80aa00d40bd469b806a3dfa041c03500aa020a12ec03504b905e602a803502f1007e02a8035003d087e02a8035043d021e01a80868137015404d468f806a2e0233bc0551ad119ae02a803521e119a601a80551589186e02a80350de1185602a8f608b1700d402a858a8be300d402a8c588b8300d402a88b48b2f00d45a0459580aa00d4864450f80aa00d4287457d80aa00d4590457b80aa00d47024561806a3bca2a5c03500aa3bc21dac055006a0ed22a0c0551751146e02a8035178913ae01a805515c9116e01a80551a15116601a8d6a884700d47ac4401806a3b9a036c03500aa01b21f5c0350a810e3602a80351d890df601a8db286f700d46b6437980aa35c21acc055006a350a199c03507d508d602a803504690cbe01a80551b290b5e02a8de885a700d402a8400856f00d471c429d80aa00d47054289806a204a13ec0351021091e01a8a7a840f00d440741ef806a29aa0f3c03500aa29220cec03500aa19da0c9c055006a20b20b2c03500aa205a0acc03500aa209a042c03500aa02120a3c0551029049602a882880c70154031411780aa2092089c05514dd028e02a8b4e80cf015401a80668143472c6b289aa813b1eac7c582fa81171b9c2e0407d994227f201dc9d1139e09f44e940399416176c4fe40378e42312201ac03900fa245401a8949001624b42988939011600dc01d856d0b0624943de809d1232089c1a186e7024e0ce203ec0351292002c496853100f900d601a891901161ef404ec9350da23a2a01ac939012224d405189250d9e24e401a8915068602847764035926a028c49286cf0fbe022c49c8035006e00ec04e85971262116c08984f9036615bc63d861d125a17ec3dd868311ca1ffa050c08b006a00dc01d858308b2116c050856f18f60fec27c89310c3a24b42cd85fb0cfe045c2af40a3879224e2050c037007615bc5f886290a96252204ec035006e16546b1407d8b0a39f203dc6e30f5a0b5c3f7407985120a040a88147093e01da037c093012a13241e740598bda343a02ac055024a25444b8822502ca25a40378159130225f42638f4480af0e746844055814225742c1809d00fa01ec03c805900aa028c02b8193229e1b3c4b88b0908b5064e09289511a5e25c2050c12512a23e3c4b8406f80de25541d5819c813f052c03b406f8142027c0c983df073a079c0928951013a027c19c8341068601ba0f3c12512a201f403d807900b2015402b8227103d078e19c851b0681064e2bc896102b21eec4be41658afe0592037c0e500dd0596694861f0c520cca092c07900f6015c03e805500b2049440f4159870e41aa0a9c5cf0fb9049602b807d00b201ec02a8079024a45640a9897d02b225e483d896d0dba1ef44b081650db62574672857b12b210b421d84390af238cc30e819310ae25920c9c0fb03ce133c0ab416580ae01f402c807b00aa01e4092915902b225e4050809d048e083c63541598142028c36b815882a7015c03e805900f6015403c87b902a6453a0acc7250f2d04ee01887c4824b04ec4bc812515f63a8209dc159024a08e409d815302ca25b20a9c2390d2a1b440a941658e921adc3de86bb148a108c1d8413b80ae) (ReplayFast.packedGroup 6 0x1edc3919127016a076a0a1ca0311de0034723827e822b0dc41ed83030636059c09e8e2d07b23dac5ab88ef06a62f0c0eb818901620afc4388143109e214442f814702b2080427d8114827b282c1a5813c85832cfc4f9427d8f2a1e4415184b9022508ee3c185e7025104f64e88005141a04f430e8a8703ab274418183710636283c293863d07b20f6c5e18167080202c46f5413d93a20014506830306e20c6c5ab88ef027a2bb45018a0f0ffa0f2c1708a09137a0d446128f95162e2df40ea80f302ce081413e8858827b274409e8005141a2bb41708a0e827b19541b889bd073e0c24477800d1b0a2d5c18d8c2507b2375c0ea823b058204f2170c7f70fde2a1c1e384ef073a1fdc2a68a03001a2744477830306e23cec5ab8f6b07b20b8427387ad0e421d6c3a586c7140a282434d8ccd08d6028a186c5a314190a9675b88ef1d820c643e487c71e0a1ed41808305097e282c4de82d7014619540f782a50d520f942b4861d1df23412152c6d1134e239450340598d9215e415287350b26016429d81cf061a20c41c4832c861b1b2428d830104c90a962f78f3d1f05099607a832b048b066c5dc41ab9586064c34980a2834f2cbc4ff41319a5e1b7c35d91c91cee06ac3dc81a7087204c406483c5183e1c3418d41318442031a062c04f04ca0314110835f01b61d1a01bc037026216644e283f1137e002c4de830f0a9e237c0b4c5d50b66122c0b44131801600dc4e28573054a153c09882450f6e0b1c60f42458016153c3fd86891382270c36e86bb085a09142b4413180160a942cd8987137200dc4e289bd0ae6271c3dd830d02610ab6619877303cd04c64e486d518e6002c4de8b250bc2177c46f81310cde0ab43fa8e5f1a2a0f14089835f09aa19a40f387731e510a962d38037138a15cc082830f0016153c4df89b9137a2fc45ff89c3085a10c4152899f067a271c37286ba867b357c46f86d50a1238240fa818b067a02e405b8d350b7a270424486c1083a02b219ec0f70136210c3b9912b02250a964dc800b137a357c5f882a513822f441f842a59372002c4de8bff086210b415280a9138d0a964dc86db0472237c1b085091c1207d43b9833d031601520b4c5d51892110407740378ae600dc2cd859d137e0c3c1f8800b0a9e26e437d89bd11be17546af865f09fa11e42ea8c490f920a940b486f100c6226c077868b085d11e62ea8bda806f270c23c89bf006e267c00589bd08f61b9c37b447b8b4e11e64e187bd08f21fe44e48037133e15444e389c1189611ec4db4479806e267c3a686e108f1154637287fb0e9911ee1638a57138d11e64e08479058e0a5c4e387f914ae272223cc9b7000a0fc63dd89c8806f00dc3de89c084ff0adc33240378f7600dc4e386d10d2a08e400589bd13922f842ea89bf0b3616644c389b9008e270c23d893e82630a5c1564037801626f42b9854f006e11142ce8599130e26fc1878bf108f203a43dd89bf11be27242ea8c490b661cfc1f880ee806f002c11c89bd04fe261c2cd89bf17fe270c21686c50262154438c8037139109fe2b981050b4e1fec12287fb0016153c4e185690fde0b1c3f6842d035e104c13f44e7a15e2a1a26dcac90999118e3a586f30fd9114e54387ef01a213d41e3432d865a1f1a071c3a901c60f6a196c7c10f86170c2298735140a042c4d386e117b22b7c196445393e617bc47785ed0e7a045c42f8735021616041008305168e14fc3db418d87b206341f0444f93e617bc2f688ef0f6e16043e343eb8e421d2c3ad8a0916d62812166c3b102bd042e177869905de114c36b8463154231c42278e3f1d922e9c08987c310aa0f840c681c30216227c1f584d9059a35fc285410b85de1b5c229844f174e1f0c1f0818d08c62a8471f811310aa31c40e1810501463b2413088c70ad215ac26b810b03260b345dd445387164542227c2d10dae118c1778aa118e2136c0408197031a066c1d483e10f860e246028223014620cc273844f08a615ba273c2ef0dae355a231c73b08c5136e16884db09ce064c72f80a289cf27cc27384e51d45136e36b85db0ed2136c0828c050e7a028c0c984e709ca098446385688ed331c447589f30bbe17843b484db180a1f0c39e84210ed7044c6e144db8f0e136c3e381930712028a3b4c2ef1c7e2e9c08987c310aa070c1f0475f86020c6c7b58b5f196a045c0578d308eaf0eac32c8af48857187c2154753800a275a343c48b0bb216ca327c51f0ffa167c34381b303961d843d587dd05c233a2271d17109c51726057832a866f0cdc47445758e322d2c3d545638c662b0c1cb85b71592050224ac495032913b62ba8e3311c22a0a266c0b102c20502261c7030281127e0a88366879b10342ec8ba0872f18e421b81e684d309a40e142899156064c85d426982b22162101c40f0d5107162858063114104c616c813082e721740f3412b8ac6285a06fc177034902f606680d500fd01be144864e801b28ec3dd800d0afe15cc51d87bd142207f4368825f11a901061c38318801b28ec3de800d0f76052446a400d947609a4006857f0ae6290451d89a90eae264402780410abe037c03b806f14261b9c24384cd09863e9c05e406f8abe037c03b80db093e0f32020c00d0afe15cc5208a3b13521d5c4c8841f082e01dc06f8041009e01bc0b9812a80df1f04037817382e6))))) (q (q (q (ReplayFast.packedGroup 6 0xc1ce85790a521e0c32a88ef04c60eb41d785270f72395c5028129095e1afc09e8e41044603b408e8f4b14f2060400f4223a13603543518492827b00ac00185790a5214ec477813c817f066404f8a0d0056000c1ce85790a521e0c29d805911de02fc3ee87f10e42283c13183ad075e1ee45028129027b073c0c9819d1d8607dc0fe813d01e902fe04f8a0d073a016405f4199813e28341ce805906de066405fc6110fe60e740018783141e149c1b28c970f7209b450480bf151e28120ccc0030056066443f83d106de027c506839d0af214a43c180590caa1f7439087f1141e0eb41d787b9140a04a4205840d039e1c443cb4199873a01640cc81d58fe2283a0ccc36f013e28342e787dd0e420f4401580030af23cf429487830caa23bc1d683af0f72281409481cf0f2e064c7a0811d0059027e1c387c9000600ac29d832c8007282c00189bd013e283c0a9c7fb084d027e04f802b0caa23bc2d2412f9f0a152204fc09f141904762a18fa30c2903b62a286a903fe185204fc003137a282c3fe854d141e00ac477809f075a0ebc3dc8a050a5215e42df8eb5033a064c42280ed020a03d406680f7040e10147558ba113c6173c32740f58af23d2c7d18549097610140518207060e35e2076c02b0af214ec477898f063e2ec476a8fa30976101405180ed16dd027e5058003137a1ff42a68a0f0fca1f9c04f877b058a28241ec874b06de1f74308919703a9027e07a802b1416000c4de85791e7e1ff42a68a0f0d621f9447787b9140a281c2be88e5134e027c7ce829c81eb282c00189bd0ffa15345078acd0d620674433802b0a521ee45028eb50435000e1808a0b0056195447780b513a2000c50687fd0f7228141638a0f075603d44f1858d07d6102c6bc8f6b0092088c0a9854481eb02d44e882c7141e0eac3dc8a050ffa0c04191802b00b223bc28f80f516be3dac2948cb70b3e19f42e786110fae156c08e8e03134d03d62bc802a80070e1c180802b0a762cbc3e385ef0bda20845ec853f0546000c227402b80b2195447780f5141e09fc5068387016a27440cc8a0b0ff600ac4de8bd906022cbc3e3812f0635066613f8a0d13e6295c17040f593e60b8407a89bd0caa23bc0cc8eb7140e295c1c38b2f14aa282c25f88e505ae3ec44d34199833227ca083c2ef1ae607f460486d8815f2d7c18083db0636038c08380af0386100c42a422396be0c041b78e5707b60c6c07184af020e059c3b540f593e603d40cc41a38a3e1fec03d41998f76283207ac8ef0cd5016630e805901ea283c11181a3140e098450286e30a3e12041858eb715ea1ac421b89bd033227cc2cc825319ca13d4262835f187a0d0419d86c303520cd406d8348833323bc2948579033206aa130c7bd13e6106c75141a3940e03d450789e30c3a016457a89bd0346098414bc8e5134d068e07a8a0f0c3a016411189e315ea26f447786550b4a27cc52a8aed13a21f8c21b86b10f821204185898f0b360a5c26a835f034606a40d682551f510a5e3c1819d02ca21144618e730efe10b437d80a90061098636d80f5141e187402c82230b062bd43f184370d621f9c3c18655008e37dc287819d02ca10b443388c30152355c3bf8a0507a22dea111c297044626f450680f5141e01643c1830b0c3a23bc3dc87bb140a27cc1308ea3177210b4072832b0682083c15589e3140e3924205838910fe426c2a48ed5134e375c0fe8f9d1ae6082480b85c0855701646728a06852f28342bc827f8f7627ca111c0f5061d04be0b784bf05460b5a07ac0590ff60c2c3f7405980b228241118a0f141602d44e881151782283202cc223141e0164263830b087e28344b1827e80b3088c5078a0b061601645028a57169a283202cc61d1416088c50784c7137a01643de89e30b061b5472482bd11de27cc7518bb9140e10b421880f501e647240ce86c5134e081c10782ef025d0166505839b141a295c50287bd044626f41cd8a0d11de282c507854113a218744f982610af23bac7518bb9131e10b4072859f052e19cc33a8059134e042c2a380c9055501662cf8059009e281437684848737088c507830b1699088e1118a0687133a8c5dc842d01ca1aec3628fb9041e01a44de422384462834505861d0f7627cc751842d07121b143dc820f044e28144d381fd08e9088e3ef8a0b0c3a2bb45cf86a10fce1ac43f18f2b13a2282413181590326281c42c830b0ece0a04505865511de0e6c32984f31caa46a438b82270d8e1abc39089a70df21114111439b8f8219544778c9b06de0e6c3e387c902ba10841eb81c287132bd44de43618f4e19cc3d443538992037e06f836c861f2c4c507430b8c3a0e74185830f07860c9219ec1c307b50cae36889a701a2281a192c0b513a1027e4d386c70db61b444f18a050a3e356a03cc287050201e41af849b094a027a187c4c71876283a185c7e7141d0b863de8a04856f05ac16b427f800a274211dc3a903cd076e3fa87670fde0a1c0ebc4c710090626192830b0651050e1928216827b269c18f83431882281a08ac7f9052d02d61a58005141a0454293839f141e26f421f813d069604542938a0f073e26f40a1839d18a602d20a1c6d70476269a05ac005141a1ee4501811507420e8c181837106362d5c09e88ef140a249c0fb81ff0286059c1ea82b70f2e094439b869d106a) (q (ReplayFast.packedGroup 6 0xe4115801b80320b1c11e401980720f0400580030682083c00c8c3d044e08bc00d82c71df23f741af91a908ca1b1c0a48a2307d228644d9918313de3a245ff844b0d51006e77c803900320f041a0822f044e416c0058003098e40a40228c491c1900661e083410016006400d83c10682042c119401b8072401c1e0833b0682002c04988d1067e038416c8ef906ca0db40bb83490f7e006c06d817f058e19b4337905b147e2874651855e82170f041a0822701bf00e43b1401983d60064323836c80731ef406f8add026a0f0401c83411d7e0b640d4800b00061f7c15c8ef90c3a131c4b785b681bf037c1e0836f00720d040d4810b044e3f62085c0df06de042c0d440df83520b1c1b787bd00163c5201cc3c1001600e406f8364807309341e0800b034a3be401c82c702fd00e600583c1049a069416c803906ce0dbc0528ef90c3a03940d487df02160d0c3de82b9118e15aa085c00b0f7a1f2408583f88073002c1e0824d034a3be40bf824d001604d41e081a51df218740d480030fbe0b1c3de8e45057216dc01c810b8216189a0d2d125051a01c40d2424d8782002c1378283049909be7fc8018849b08f42638ef8847b3be407281ad8c3a002c001800d17ed06a61e0800b000606a477c81ad00320a0c0f584c70682286446a8512835b0f040d68341047a3144892423d878206b41a0823d045e28aa11ec3c1035a234477c81a906be131c27a84ef047a0d940bb81d701521d74126423d9df2131c50c81a906be13bc27a83c1035a1874468800b192609340548e77146a27bc3de826e835b3be4072861d0f7a2ee44ff401986ca00641b641a9835206b477c41a987820d0477c8fdd035208f203cc71900f21c5a126c33b068208cc7dc824d0f522012137c24b17b5075e3f781d70fe909a60b288c2806700cc4f642638016000a130c1bf0c09091622c85d30b7108267a483df159a18e4134417382e609c20f8c5310259075607983328333212c051418183e2091a09eca1317be27e208ec6770e8a3cec0df88b7075e0eb459c8084816b1dcc882405983fa3bfc595831902da094200fc65f0ab23a0c0514003803e2834597801f141a04f4504811d140a295c50580b513a20e1c02c87df000620045018757137a29543908a0711ca3c6c8cb871705f615d43d386e316d104f600f813d1419019e1c38b2f0f8e17ac2f487330af6044c3c683ad00cd047600f811d1419007e00f80590fbe000c682818107560eb4501878d11de09fc5dc85290b7e3ad40c9819d01ea211406680d301ed065e286865f0ab217da0c0c00314062b1c02c416b816617220a8c3a50cb22bb2094c6d7049101763d88f0e80b3283c02e8a0d140e05ac02c89bd0602054434a81291416000c50188ef060209fc6bc86bf032e1b2c0c0837b04a1054600180bf02a21a2450441979af21b2435f86cb03021ec429786cd0d49060636585890f6e344429e868b0d3e02f42a4416b80ba007c506415b87823d4a0a8c7bb058102fe3fb846280bb000c5018a0f070e02fc29d813d00ba2cbc3e385eb0bd2000c501872114120e1c3e08a0f11de281c02c8717137a1224180818f0ebe038c151839d074e049408987f50fde079c460861d100a13f43c184310efa13a202ec0bf14121f0405a89d113c6295439087bd140a295c5058a070dc6119438b8f1b0d0a1aec1e2843919aa32c402e414d860e081a09ec6fb070e1f0408e826f0f8d04763de80bf8f82000c05f410f987a056a033c0670c5a079a04fc62f0aba1f8a033c0670fc50176626836706ca05441438966803305dc00c405980ba283459780590c3a000c006805d141a0e1c04f89d10782280c47785eb0bd2043c072856b0f6a14d429987ef06321b4c14b8804821f016430e8003001a0174087853b141a0e1c04f89d107820d0411389a70f7a28140fe8bbd1bae0a92087c003141a02fe1258b2e813f000c186805d80b2000c0bf805d013e0d0426286c4813f089c4d3820f00ba3d4c50586d705de090c0fe801e80bb0f0419240599df20c92024c58d00ba0e146bc80d506421ed418283070a92151c20583fd02d607bc1f0885b05de0802015c6bf0b1a102c0248ed30a92302c06682090c29000e04f8a0d0006007e3dc8a0480070164015801f000615e479f809f0a52195447786bf0c2a3ad42ad405980b226f4015801f000615e479f85290f0623bc03080bf140a04a4403840d1d6a269c0878ed30a92281c0668adf04121b9c4f140bf813e1ee450640598056007c00185791e7e027c506865516be304418080f31ed6016405f8205023a215205fc003013e283402c802b003e0c047b58b5f01e6381c2bc8f3f224202fc5078f4d03ce04763dc878311de28140948737080502fe01580030af201647a08e07013e283429487830fbe1ee450281290e6e2dcc0e783bb0f1d01660158003003e0c047b58c111c0e15e479f809f141a016432a88ef022621540e183df0cd23d347a28a0e803f007c0018783017e1ffc1ce80590fe903b60cb8244817f1ee400f87f9141e0ebc1d683ab0f8200ac00185790a5219544778a05017e1afc39b82230226185442181e7176229e40a640bf803e1fe450783af075a098c0158003073a15e4294878311de281409486bf039e04f40f38f3d07a2044c7a08796803f0e7402c81d5017e066404f8a0d0056) (ReplayFast.packedGroup 6 0x241f6845a8807053c1b343fd8922091a1c5c6611c320e2a1fccaf5137d0fde0d283750005008e1a1802287eb18cc8a641f1944a28cc0f889ca87e705cc54743f194360e944e943b389fa188433240e981d20eca1f5ca37074a276a1f2cea513e210c43188c7881f328844ed8a2f01f2271a1ebc7b50b750f464e98db717f10cb63198abf15da33f47b389da846308c419643cf8d12348c4ef43cb91ca28b213dc27b0d650f0e31281e684770e9c11d43a98d921ce439b88ff04c614ac2a4909b014603342b08fd483c7078c1b3439b882e39aa1c5c5f70713051c4534377835a01ca1bac14f066a2e240ab4335834e1c5a038c1ad00e20cd21b6c7770ea10d964568c850ea21f8a1a9c3530e2d0d5e38b919706a7069403b434f81b6031a06cc14f05fe061406c81a700050cfe049891b05b601ca19cc73b02250cd616d81ad065b07ac039432b835a1c5a193c14f00050c96298857f191210dc0da8f9f18661d0a18fcd3311d10c3e0e88072861b173c5c781d086170d8c0f142d582ae08ca090c7fd0a3e1eac3fe851f1f160bdc16a851f0ffa0d0419c8349024213da17ece1706bd025e04b85170f561e9415886e505f50abe04b80950dba39dc05480910f5210f417d82af0d6e1ef458d42e1886e117216dc1c703d201da153c2a705ea0f3a16ccd9904650b361af84cf233e0b320b9c2c902e50b0625782c10e250b360ab836c858309b472b8364857b12e425f809885571ca439380a285532b0c00d42a58a1a197a14bc0d31af22f3401080a30d460dec2a441b9837e06e402a428d977a09d2141c36f06ad09fe00b89fc84fb18fc4cd42779ed2075a01dc7f91f7600ec3f740b789ae14c421a8893109202dc07b42618a1216440fa82610ab206e40c98251170909c63db853104c5098628486651abe09820b4c53102d109be27f8c6a845b08b435e42678f2212e43ca40c586fe10ec28f825305f241b4062424d839607a433f40458f6201120ccc61f03310006182800082ff1b740bf4079954a01e2125c7f708a501c6038871c847b16a425540038b96000a119c5c70005055e0ab80028463128c001422f8c0e000a115c60b0005053e0a7800282ab0554001421d893a000a10cc6090005084e322800283d7190400141e98c02000a0e8c5ff0005071e2fe8002835f17ec00141ad894e000a0d4c4990005069e2548002834b128400140458f6601120ccc5d109d9064655783d680030004221417f8e920b320bec02704f905de75c840282eb00a4249405b947a45ca024c05b0091057e2958686817b009405e415387ca08620a2c6db1af504c601486cc824f042c098411b8dbe1062085c6e7024d03862cc834e81bf1b7c0e840bf8b360dd203fc5d11749010e00580428047013c373802280e71714001403f8b9a000a011c22708e2099c17e8c4080371e3421b8192801701cc01f80230036002c03f8002816f37242db407f942623ec5158a1d0baa0034298861f0f8a1f243a0873f0716028c07785b71b92158203acfe5137d01ce03a80730e2e02dc74986c51e362a9404986e504623be410786c70696122401f80230036002c001800d00fe241c50c8a2302fa27bc4d985310b6616f47ce81ad1abe175c0c88dc90332050205bc07300ea3c6c5528717007e002c23286e319ca1a1421c846d19aa32c424f407f804600340398075154a01e478d87170912006c005800301261b9474986c504623be456e8a550c3a0dbc3e485e10bbe1754660853117ee23cc4f287410b7a02dc7248eb500fd024e27186ba80eb01cc38b8719007e008c00d800b01260aa403a8cd50d761b9465280a58016000c1c38aa70b46274a049c0730e2e2adc74986c480e7008c005874f00e6024c2a98799028a084c35e407380e6024e3908a55007e28aa039c0230016000c10e80930d7610b4039846d0fea18740068c7880e7002c011821d0126051454886bb085a003453a8721007e000c8d7814b0e2a1f1412580dd018e039403940938dca1e6446887ed08fa1fbc0d784f31522071a01fc74b0fee008c3798a8680471fec01f80230fdd00fe3fd82c70795008e163800b00061fec0a98ec7007614c44eb89c30612006c50e8a2b11f60e741bb8023098e0d7c0c381a1007e1f1c59987410e7e1edc022c68b0d1a020a01fc5251566459a011c7fb02a63b1c011803b80161fb40d784c709fe0b6c362871f07ee11fa00dc01b0ff600ec86c82768077006c3fd87ee80371d2438b84890016000c3ef8783003602fc3de82b9049600fc01d87f4807f002c12587df0572003400183c1034e2c44193817d0b6500ee30e85b28037006c3de86e90076057c3a4800b0f721fd412590d903d2069c0ba86b680371d2438b801b16d212240af8fef0fee00fc00580031e0e002c0018a2b0baa284a01fc26d0016000c0be803f0baa16b487189d2807f187c20a403b8e921c5c244815f00161874279817f07ea07a435b87b90dd21ef400580030496354c01d85b30a562ae44ff401b81521b7427140198782006400d81d68033234400580190782025c1a98ef902fe19bc33682d9014a0a0c01c801b20b61efc070855f012600fc1a183f3216a0114281409380721efc468800b00320f0404b83531df205fc337866d05b203842af80a5012631dc39283491962109406f86e7233d038608d8454808b))) (q (ReplayFast.packedGroup 6 0x8020ddcaff0a5215e439187390e6e088c0bbc5bf0d421ac48ac413795fe14a42bc8a2f14421cbc3968eb50ab6088c074c0a30c2a18cc17040b58696111405a8a2d145203a450e40b5869604dc4858a33140228dc51282b90d1215e4364905d14c2073c0ff81f7016a34d42028579060e0534098819d01da3cfa09bc11f088a03a450f89f71b1615e42df81b1021632bc350819d073a207409b829120c104de22282390046264c361804d01a63852074c6c9026e005c2bc85290f221e3c0d882e71e8203a20a2c6c9173634d40ec83f2802f005c4fd4137960245ec091c6c90d7e14a43bb87750d961ac41b6819d032603d406a80cd02ed047e4818a2f13fa288481486890472294c59f89c7060e008c4cc8ed501a610140ba8fa3029a0c440368879037503a60e7871080c304dc10981eb0eb2096c1af8393029e2de2015c7b9005500b61848c8704ca0eea015c061146e03a43dd8123144a28044f8858d0daa242c32a82b903ba426c076802b079a1afc76a802d019a0f940a385610cd221645cc81c3062e0f82074c7bb0246289450089f10b1a1b5448586550572077484d802b079a1afc76a802d019a051c2b0885917320c5c1ed818b038500ae36a890b0caa1f0401540618f72018408f8145050a0eac1d683a5075e0e743dd909901d2072c14389d511c609cc4e642878f760a1a139c40b0a5209ca143c2cb050e26e2165d09905960a1e64482868597270446f8701081609ce795909b0326077e128808683971eec139414b84260d7a074d099073a1dd43f0836d03262b244318273059603a44ea88e3139a40fc0e540e9873a1bec143814b13ce0f340ef80e9176d052e2958abb0c26052c38b84891d2616f408c84cd1b49052e37d8a5d14c60d9c09a814b1e2e16f2165d099138226e446f87010397102c6d2909b1bae09440e54273939e26ec4fc828718f623a421680e516860cea030c7b900c21f920e2c0870cd21ce40b5c1c50f2904de3ac81a680c31eec0a2811f026e1dd4142909902d6018447b89e7157e0a1c35889d506da2bb408c842d0862213208cca1d162a3842030c145023e0a143dd81370d6205ac3dd87770eea1bec32a87c106da0b2c42e819321322c042948abf1e7e094401589cd02320974030840d04e615241ad86a485972afc143416b8f7642643ba86fb0caa0b2c358836d02d623dc4ea89e713820c245768431227d05ae84c87770eea0db40ce886702d627344dc830916fa309459f8f3f02f2120a0b5c193160205ac21589b685972afc3ac8ad1034d05ae58085291e7e3694128816b03970ccc5914137850a27dc0e589bb13f2278447587750df619543e08abf050e273c358836d0596096c0ae81370832097212dca5d06a504de43588630f661a2c1998497026e017c2828737081217cc260413784b6097409b83548597246c7498bad219d0a1e3ac81a7042607ac1af8287077a1d9a0e5c9f711d6426455f81cb139e0c246a684490d621edc079833306d9072e0e88759034e187410981eb05960d7c4c682871e36349453181cb01b1069e0e8830f034a069c72b807705aa053c17f411f828a047c4ed83eb159a2fe43f386fb0c7a0ee61348373858a2c9a08fc7bb028a047c1ce83af075a325c1b987b913da27f432a8a21081627f42c687c120863e4c43f8c892136056445385f5095e395c201807686e727f43dc89ed0df6288430c8268823f051408f84b703a21f9c514861d061e069c7498b9305a9047e3dd89c70f721bec3e089ed13fa2884205858d20863e4c79f887f023e1ecc1b987e4823f288414289ed12062e6408f8e831c5219da1b9c265190e09a6134877e828b19543dd83c7084a28cc4f58a2f13b241bc4fd8cfd0fca1a84566842f077216144d782ef1a9e0f7c7a483731e7245640ac84071e8221640a281c287732b3435086d50fce23fc4e28d4d06120ee40f384319e7e159c2bb825c885f23fc50f842b88162b3435086d50a521ac484d8549010a079c0c9825110e636345918dbd06b71ecc1ad8332884b1ee4212418b8c6a062c5dc4425878e1eec21291a109a21dbc65790ef16a64132212c285078e19543dd87c1146e27b44fe8a210b1a102c344842516e61cbc4fe8903065a410c804909b0c29005e00b89f70d1229840ff81f707e500ce4f689fd0b1a28bc510868900650f1e3dc83c6884f0c0430684611ac23dac04143c7869619543dd87c121324684217842b078e2a7c29580330f660f3431985bf072e3c8c6bc81128067109c3db803317320c546d2442b850a10ac3d98689155227ac51789fb009200aa217c285234223dc50f89e7144227dc6c58e230d6216fc350804901120152215d099084e00cc13f8b990816009c15190090a5212fc1118614884f0a1435381ff03ee10941f989eb164627ea1f9cb9f195e1dbc480819b07e5109608f89fc878f27ec7b389fc8217287c5128a2115fa270203dcf530826042c1e3851500f510862788fec829b0c140a642f19ed60bc21d0c3a11d3109c618182708787174c71543b38a12070489083b30785104e3fb87ef150e104c22f441d943a270c1808d35144d0f0e20e866502260f0a20ec5d71e11106639b8b82882f06fc2eb842a864b0024192439b834e0e6a20ac19d0012224421a43fd98f623a421680e501ee03447d0833a87db3ad41fe845a8013) (q (ReplayFast.packedGroup 6 0xf4134408182ea02044ea417582ea1a2411489ae82eb3bfc2968b3e82731eec4fb809d939e0dc449388e51349002604b809d157e0eb41d7839d0a560d2c3c188e501d223dc50f86331d462ee407285bf187a43fc0048c89033a44940a68135167e1c1c2de40e9875a0ebc29580e90af218cc56182690fc503a634480e90da207f477f872f0e5a1b2c3548405017a05d2074c689075a14ac46d8b3f0c660c1c2df83ed072d027604b834b0caa1eec3e089fb13ee2afc1d6868911d614c431988e5134a3bfc3f1872f0e5a2f3c37f877901d2116c09c85bc812f1ff43dd81d1038a23940d387dd0722395c04b82b50a3a09ac8b582fd013a1ae45748fe3043a134a0d3c1c503a21d843ec814f16f2077411940ff8e961ff48cb861101fd03ce3dc80f303c2069c5168021183e0a6c3f3861d157e1d2c3fe81d10fba0b6400941a783c2069c51642058e961ff40e883f71901069e0f08fd7004203cc3f3861d232e2afc0d341e1804203cc37d878303960a6c0ef8043144a34ec4ef41df97ca2b3460f86b104d20b1478f83d906e226da0e5c74b0ffa3c6c8cb86110fba395c28e84690dca15d2079c7b90f76062c0e581df03a20084079851f0ffa40140ea41df8c6646220eac67d0d06425c11941cb81e600840e581d50dc6147c3fe81d108ca09641af82130d021a0c0ecd08d046507563198cd0839703cc01086e30a3e1ff412c8f73004203cc28f86e300421ff412c87a5181e1f6464982dc838b07440b5c155042608ca079c7bb01e6401c23987bb01e646247eb89f90fca05ac4eb83f503630dc411a40f38f7603cc0c5ca01144a272c13c8a3281e703cc14d8cd10c3a18cc0e88013175608ca079c7bb01e602840b58f87075626e44e089bb133e102c831416b80421f9c30e8abf0ffa0744119814f0ec203fe3ee836f1cae0f6428e824081e71eec84c80f31f0e0eac4dc89c10e0226ec6d286cf08161a243548315167d03ce01086e50fce18740498abf061d02060e587e680d714ac3198ea30b7e1ac43f386a1082900ae015848f0c6201ac2de80f3098500ae1d3802b047501361808d7908c218342bc8b5f084e3dac07987270916057c2ec8f410e1e18c416982bf0f2500b63b98c33055a00ae0ce8247112203cc718856c80431ee4010804d0f76289451b86c9140215e415c80ff005600b40b58081039e1ce439b818b03763b244da81b1145906ee26b84d91d4506c651b890b004606ec4ce418b93be15e4485829b13963cfc1848045167d05ae07f804d144a008401689df0f7628dc5008579121600ac22286550316061c1d18f3f02d626d40458a2c82d71b2461f82ef02d5062e36485791216111432a8d8300c3071439b8086805b1eec500857905721bec0158c33005a277c51683c91a7500b64ef802d1395008602687bb144a28dc15c80ff0056062c01089cb145a1eec51b86c9140215e4485802b088a195403081b1079a07540e284d50c62073c0358ea30e42039426b8f1b1d920d7c4da83bf0d8507560c380ed0116448a010c7bb005603fc0268a37144a062c15c834b0f7628dc3648a010af2242c01584450caa018430683cd0362071431881cf00d63a8c39c825101e613742198045109607bc0a081f700420a2c2da41b180c21eec50085dd01aa3d2a0c5ca010af20ae461981b1139628b436486fb00c20f244da82ef01da0eec0fe8d9a81db03b40c583de83631bec030860d07760e9c1678d08809b06c401581d520ea1eec8ab84450caa41345fc86b10fc61f942bc89db11c618ec1d686c90326206444e81df00be142c76489a1009a34340ec41d5836200ac3dd81d513ee2874294857914421ddc3ba89d521de111432a86b106da064c0b2885311260784148878b079227041848b3f1c6215b479f8f71040a0f7a0f0c08510d215e447b81e11e7e09720f0ca1d0a5215e41008f410f2e301480a83c913820c2461287b703c2085a0eac1b103aa1eec4fc8b010d62453451482238c761ddc0c987e10af23cfc128812283ab06c43dd8b010d6203fc01582670eea1ddc1b6819303aa15e42948223024507564e790cf03aa0f244dd41d5861211247ca81d50f6d099e35886fb13b60fac1b9857c82d71ce4133816a84ff07f475a821b08e9080625e84bf174106c60d8820101fd06c60d8834b01fe00ac22287750eee09fc29480610c663a8c31c8415157d088e111825084ff1eec4fb89f900c218cc2988eb50c722bd404289bb10d2086c1e48265934a40c423a41b181fe1eec4fe9043036208066448060836315e461986b1036107760f5835e83631bec0308269075a12da09bc61b063503fe0d8802b0caa1eec3e080ff1466289415c83ce81ff03fc0e68a3f040204dc08f40ff83ba03fc4fd89d919fa0dc43f38633039708d45fc40ff81fe11140e540ff945e410c07f41cb8e46072a100c6c903bb362c83a41d997ca2fe4011898883971dbc3f18b710f1e136425a850b113a202c19688950cb506ee39b87390b1e119c14b87b51791005e1489029002e06ec50f89af06621afc77f81fd100e10143d9868d017a0c720ddc76f0f220bb480a86cb07e506c601586550f7602d40d88a33146e1c8c51241b18f821eec32a802b016a09fc2228137037615e450f8d8b0e521c9c0d885bf0d42453c0f381931e7a35e406a8841113a0c84182850b1d92) (ReplayFast.packedGroup 6 0x2e407b408997be38cc072842d067603441a4407d802e1e0c3dd84cb0b1232f457f86890fc610dc57a878d0ef21c045ef80338f6e344405c803301362c8c0e082890cc9007e03080210f7627ec3dd8009001a27dc57a89bb002e1e0c3e08aed0fc610dc3588ac7139e1de42a58159073a22744518847003e1f0436786d1032e269425782271cae078a00fc54b10ea1de44dd868911d61e0c3aa801f00fa376421680d1134a40c414e901700be111c0a9407d83822f541c5817102de0a32030c0210fc6002401083f91422285434487790ef600a600487bb001a0aec19180090f7627d400b87b70d621f9c5db8e33073a039405c842d0676026c0688fa0804318cc010402396e605d2010c629001228540048a110d121eec4fa8eaf001218f431d87bb0576284434489f511e61f040108b3f060a1f941ce83ad058205640ce8193114e053407a840501aa095a010c0090c7a18ec3dd82bb001a1a244fa88f30ef6152c3f0819d10a62cfc18280f51e7e034c189833c802f1ee400b401b837a0fba00bc7bb0012023c00b8a1311f627e42c4801b0042287200dca29002f1ee4004808f002e008c00d8061213e002403e808e802f008c00d8061002e0024401808f0f7602740444027805200940138fb4813b01f480e805b15da10b44ea81190eb21114035825b04560e4c0a78327201a1f7203ecaff00f902366f184db072d02260308009011e008c00d808915ee2702044caff0012023c3bb87750046162404487390e6e1e1c375836d03720de433340898d9200240478eb9024501f62c480208037008c004808f16aa1eec0e689f700c2008c00b8009011e1ddc3ba88eb001a18a457689cf15ee26ec03e89e10792269481886bf00361cdc3c381b90cc9006e60285071886006c441407d8eb218a43bb877511d62f6c0fa82610b9e06cc0e0825b131a0e4c06c406180120184047812b0fc5018601187bb13fa162448180170df6002404787c10256410c030808100fa0af47198cbd085a19dc36282a3053e083c1138243136102063638adf052101f64fe85891442240c6888e33186632f421686c50d76083c11389b10df211147ce8113111e10d47188a7e80c3359c3f340238f7200240478a170f7627d400b8a1100461f941f887e5073a325c1d786a10d9223cc0068c8904e616fc030815d04b5008e0048a170f76023c01187770eea28444fa88f3001a0aec358816503ce064c44988a100fa094484d840b080a10d41118e3280fb1b2403e89e5079226a40e98c0480fb23cc5918da5019a0cca011c009142e023c50887bb07f227d4479800d057606d411140178f721eec004808f002e28a451f903900463284513402397f2285450882bb0aaa02240a240178012005c04783d1210232840958aed13b5008636486bf0d421e3479886cb03ce0cbc1be83ee802f1ee401080170a560024047800d0696008c2e78a790a8e2afc06a83af0ac5005e3dc80210012023c3dd80230b9e08ac10c807705263ccc006808f002e15541008c2b01322bfc8558629081610140dd80a31a2e3a8a011c0210012200c04787bb00461f741b78e57095e3ccc006808f155e005c2aa8529215600cc51786bf02ed00ce314872f0552028a011c0210012023c3dd87211e66005e047807d0696005c11c8033088a02d401188d70b162664650899680670a1475c803280fb023c1a5800d1622042c2948033016a047c68890ab0d7e1b2465081cf138a30dc28d40338a5200340468285230a00cc68890ab0b0e18a410f40218012023c3dd89fb00fa27d2004c08100421ee451280f30012277c68383cb1369002601080090102072c5164081804203cc004809d0af2020204ec02101e6002407480ff0df61e0c04e8639024104be18183711b8e2d5a090d0ed13ae15f41b987e4813b1d2c3fe8013074a2bb430e8dff013903fe3dc8081040a14ac3a58f1b0ffa287475a83cd01fe04e4090839d0fba0dbc72b851d026a04bc2ba413581a63aa40b18320825f26541a1831e81d30084004874b03961c641368013004200243a586fb0ffa1e0c1d28aed17f22b3430e809d0c720ee204ec1d104661f7409a828281031ee43dd89f713f21eec0e5809c80131ee400480811459025e1838131025d02060048a2501e6008447289b50102341c4ef4081804203cc00487bb140215e447289b519de2894519809703fa14ac3448d35060a0c1c3aa86a9027204c2004c7b901d2020400483f481d31eec004808113f203a4222834b0af214ac80387b7153e0c141838abf0c6631ec2df83ad0f02116a0bac755014504e629585dd1e6903a680390990c7227e45138abf075a18cc07441218b9e184418685450526101405e4081810200240e8914d0c3a08cc712801281030744010800901e61ff43dd81a7038a1f7472b812102720dbc04089f882731bd4135412183a21ff40d387dd1cae14740e281d503d604841af40818a3a04e428e808082731bbc3d24081a00e4264040839d075e0eb409c861d144e03a63f188fb01d22cfa09cc23300e606a487e40e98ef21f844f4819d1c920532040c7e708ae0f6a01ec23713b1002601080f3007a00243c1808102722afc87783a501d104e61138abf073a18cc5dc80e5068102063dd8aef139d00f600488e50f0604e400983a506e20c0c0408bf9159a2c9c1ed82c51e72)))) (q (q (ReplayFast.packedGroup 6 0x28aa030c00513a9017600389ff11d62394029c66b1375013634980458b7e17c201ec0070f7d00ee5888294806700144e7402d800e0524511402b8c5a1de43f140298c52315c75140218b32121a00fc1fd1ae611ac621401b86ee08cc0aa835e802f158405140078f72001a009c1cf008a021a008c2010e620e0c648400f8a5611841808d610f6e2a7c09c800f0daa00b4026839f0055003e1808d61153e04e4295801103de003c15581ce80230c0429580cd14f20c6c2ec83830105003e10381ef033a0aac7964009828216f2003c0130f7628ec0088a1d002e004c008800f000e098c004800704c614ac0058c1d02b60402004c1390a5628fc01085d10702060c53c854500da2d5c00d80091e46007a004c52b0ba2151420283cd02722a7c0a68009109e22643108494803704e454f801a804314ac0148a16802f1eec4fc8011801e0c8c009800704c61eec1598011002e0084508401780221eec003800f0026098c00b87f70016092c468807b153e04e4050803d003625ea00bc2b30102098c00b80298d7e007e09c80331d6a025c3db40178646098c0108a1680231eec003800f0566004c4fb87bb000e005c4fe87f7001623444fd8011139d005e4fa8263003e083c1138264801f004c00387bb0f82003c51d800b1622098c3ef80290a5627d44dd89f7039a27f400b81bf0bae3cec6228660802f14dc29c852b0f6a1ec437d803b0a02005c2838d750cbe18940224017802e028c089806303de0e3411d88b9000207dc0758053031100ee00b85370a561ec42d585b10b5e3a0c1228117000207dc44383b3040500a6131803b005100562e885010a8a187c5ff8c0319d6005468c40538df61c843a287190a0209b40c9821503c9011664383ba807700ec03780338f660f347918eb50d1602f402e831c80532c444dd89f706021edc13189f5001627f41808f230c3e381c20b83c30089003e00387bb0fbe00a400780130ec9003e009800704c61f7c3dd82b90066003c209807d0075003e3dd800704c6004c3ef82b9006601843d9807d1ea62a1c1ce846d078a2cb42328e550dca16841078fe9068a014c0818e35233a0ca4007407d8f662c4409c806f0d1234dc1e68a2f138a07ec35f804480df066450840618f76001c3ef82b904c600ee3db8301004226fa019c9fb137604b44fb401783fe0e0c5ec4013800e10fc009800704c61f7c3dd80330016045460f88fb057228a43db8a1d0d1a1a2c4e189d706e20e7c00b8c248067004c00387df0f7600a615c841c8027004c0038115183e15e43dd800700761f7c15c80288027001c13180330a5600ec08a8395183e2d34763839d0ff2004c54385210c3a13fc3db8aa32169004e131852b183e0dc400988f7143e2704510804d0c86038c52987070e121a4437e864a80270dc4131852b183e018489a80130e460ea409b8bd880c30dc42958c1f0caa03e43648d3516220c6c4e280d50d7e02ba019c007022a307c3ef87bb05721eec003803b005327ec69a89f68043060c2e885450a8e187c5ff80a715060da4675844d016d007e60386c4802f0c241d0891f06aa04fc0374013945e03044e3400994f2005a003c0090f7628ec00480130f76001c3dc8a01143614ac2e88545070203340c1890b144a186c5ab8021002f14ac2a284051d6a1c0c00f4007800e1eec004801700261ee401986230fc610dc37d87830c7200a46c8826880531e0c37d802913ee23ac31185d70ba601843da85b10b5e3c8c1228113000219ec1cb40618c72188c3f184370df61e0c02dcac304d100ce4fa86390c661f8c21b86fb0f0602e2014c5d10a56188c011c65d09d5004e00b8007004600a4004801313be00cc5164013802e001c01180290012016c1d2801313ad016e563805a802700a4019801280b7016c0118009002e001c01489d30fce06c45fc405b80121eec653403391ca344a014c74b06ea00a410c83f6805311dc72b836706d60efc140835f00ee06b41158326804700a45168007002e0024021802320f100a600b80070df61e0c011829b03bd008e00380170e961c5c0d2833506ea3c6c55283571cae0d9c567822b05a900562f18014803f14ac00f40078f72001a010c61f1435006e01187550d121b2c1bd87b7060e04c42a48315202d001e0038a2d000e28cc00b80090f76008447289b519de280450d8589144a1a2415c87b700363ad4183875503fa04c480b40218f76001c0c5401f8a8e13346f14007800e002401087e30f7618e4576801f142227dc50f85d10b1214ac3bc808d0a8d007e00380090c72008400b87830f76007c4fd8a150a561744275401f801210dc3f180170f0611743bc889d003e057c0198029142500ce2e8858900fe0a92014c0090fc61de421b868915ea00a44df401f801218e421b87e30ef20564423868915ea1f9c1ce80170f7627e44dd800d0a622c1c1fe4007800e28740048021000e1eec00b8783200e27e48c48a13144e0c8c3f1877911f61e3421b8589197a04f42948032800f00240108061003e01f450f90eb002e1eec3f387e3086e1e341ce87790b1232f419188f70112016c5ef8105085a026c06880070ca226ac0fc832e80fb0084030801f00fa008400b8783016a1f8c21b878d017316fc13440b58b12005c3f387e3086e1e341ce877902b2211c04486890646041404ecbdf167e) (q (ReplayFast.packedGroup 6 0x6e0038009051e3a942228907144626cc8c186a105de18e40ce82490326079c40e88670096039c19980590f6a0c0413f4009800e006c51c8a370012286c00f89f1191a0084021827a8043001c51c8a251d6e1b3c48589b503fa3dd446e8117029a010200fc007003628dc51c8445003e001c00d80091436242c5128a37147200f429d89b519de07f475b8c8d1eea045c443802b1885007e02181488013001c004801b010628e200dc009003e006c5108021203a0092010c00714460e1c01e81af0f8e1c8401080308037001c00f8009009e28d4481838700ca285c3e485cf02a21d5c3e3857b13b6271c3908031073a089c1958f1b0682082c00d4065800e28d41c3803d001206bc00287c720e2276c390807680b70cac28c404f800e007c004803d0dca016c027880100ca05246f9807d0f4901960028065029202343908a750f8e08bc193814f06de4032046c39b04220d5c03c8aa5045e08cc06e820b018d019689b88e519a1013e372803d035e0194027814900ee29d4030c093064d013e01e81af02d61b9402785990a3e01840f5835f044a0bdc3d488e501862c748ae40658dca00f41c3806505e6239414d8ad1067d019602785990a3e239414d8ad100c306bc0ec867e80b7007c00388e500b61ac44e486030d123c742be405f800e2774872830306e22fe45768b27033e0b141db887505e1016e00388e500bd007e0038009007a007c5118a2114aa001c511805b00572004015405b800e288c0188721035e008603b8060803f001c004803d0a76007c1488a35120626c40fe838714aa1f243a0873f011a097c760831905860b5c08b85730d5205342ca8cea803f001c00480211002007c52a802b8e4200c438c8717003a1b8c5b486b50ae9007e0038009004228643c6800d204e1f8c21b801f0a061ec4344805a803f001c00480211002344c4ee800d204e007c4f784370fc628643c691831366241c04d802b04d2047425f8d90805710dc3f1878d00560a740468110803f001c50c8ac7073a26cc032803d0a76111404b87210a06007c3d882a91105025e37187a72346458a043c00719490086010808394aa00f40d78721006201dc2ab4021800e00f40d780651366460c65280210a063b0c35687b307d20dbc1fd8b2b00ee032453a855f029e061433882328043001c3588ca5007a06bc390809b00ee0fa4010805f9392180c1808fe715e900860038721230600f4010805e80ef0cac19a8f1b154a052c16a405f800e460c03289ef11ba241c01e83e914621aa439683fb00be166c2af80c9063a0c1c11f405f800e27bc8c189b3120e0d244cd827d071e033c107835905c90086003806500420fec354807f07d1008637185990a3e094c010855f00a208b406d4023836a2b0c8a74009804600245128a210c66009647290ea8013008c0048a37008623940f84009800e017c01180250dca00244008a550e4223943d284f900ed01f65b4871680ef32240068abf0fc204241fc40259d6e02ec4818a550af618e439f839d075a359c0898c4103ce0d0c31b87e309ca093c63d4009800a00f403e86cf0012239c47280768013295439588e50012009441088de80fb1954002803d0a76009c0bd800911ca01f403bc66b137100263728eb70176147c2cc825314aa00c439f88e5024a051c46088510c661f8c21b8cd121ee15743bf8531015a1384004405f8046001c51a80070a6218cc55f839d0c06089c0688341085a15c2011c00700be288c5128a55000e288451188f70e4200c437d80770d8e0284011851f010e020c25f8b2e810f1ea44d5829303f20bec5ab8f1b13a9020e05d86f08047001c31985311446284400685d5004501de0038a21144600c437d8721135623dc01e800513aa01e405d87190e2e0e1c597857b0b9e17542ef839d14221bc45f181f905d2020c12a8249064239642af810d0c2d017e003803d00be28e46778a55000e28e44da8eb712163dd405d811703fa0e1c12f8b2f1c820c642ea86a9029a286c1ff859913e1017e02f8a55000e017c01e853b120e01944d991830a061ab43d887b30d122cac761816d00ee3c8c08b888700fa310a03bc4bb0962025a02fc05f00621cfc03b82910da2028434b88db0e4203bc002857b135226841ce80830ecd01de39f8741000a02ec01381250226028c43d885510960e1c2bd8b2f0c720eb42ea81e70c6e1f8c270807704ea070c75481411bb901de0fe8bbd063213343da85bc80bf001c01e853b120e01944d99183194a0d2c31c805f0136021c03b81bf011a188c3318661086e1644144409b800e394404d860280bf017c25e84bf09661aa47da87b10d1a1a2c0ca85bb109e02c4103409b800e26cc032872105261cbc7288f9d041a28c41ce820f03da1b147d78fe280ef001c31c890700ee021c1c28e41177a0c6435480b302c2059c3da830507ae0f6c2db83e7075a18dc3824087800e18e44838677010e028a03bc007120e023403b40978c6616ca010c6e30a3e0082046c16f02e20c8203bc3890bf1013e2cc851f0dca013c062837f090e107c03b824d017e3e3426240898d920a8417586ad0f2e04a42288896810f152c64440838a3e1b8c1d8407f8a3e1b8c288407d8b0614c455f8c89036a3e4c168826880f7295c51440638a6614d403180a3111607bc207909480df002c09d406d800e) (ReplayFast.packedGroup 6 0x1d4c036401d803a007c014806f10ae27d2014c01d003e0e1c50d88f300de28ec4fa8b2f0f8e17bc2bd819f075a0aec2df81ab03262024429819103850076037804f00f201bc00086dd005201e4037804d005e000436e8a550e42007459785e5085223ac033404d80de0134027c04f00350136037800100f21b74026802980520092026c8e500ba2c442f28e5b0099013e0278b2e80f328b4509806f13f22f5c036403380660092037c7bd0001001e003827680cb001c38a4019800e006201cc0070071018e00381d680b3001c3014057800e4342027c007068d010e0038ebc8083001c5c6403d800e04ca01bc00721c900d600389068063001c3ff402f800e2002016c0071391009e003899a804b001c4ff4023800e28d200fc0071431006e0038a38802f001c4f74009800e26ca001c00713b900060018a1d000e000c004800104c628ac50985d517c201bc5144001800e000c000807b145500060038009000600f429d8783145628b447d8a13203e003461c8df11d6e10dc08b80a3110e005c3d887b50a661a3c0fb80010632006c3678597081e36443e186aa80371ed461c8eb71be2028c34781f706321ec409288c1086e018c52a8c6f013e1f0c2114017836a2d82004c0030012001c515807b000e28ac00586568013000c004807b0012000c5168003070e23ec32a803d0a7600145bd8eb714aa2cbc4eb8a270e421cfc00b82d702ba0d5a00bc00311f61e0c75b8a550e7e02ec0a38851006a230408b8113070e39045bd80050c6614c43db8307029a1f8c2ae8141072e12342de4009800e28ac001c0070012288c0018017070e007c0038a23070e002c00287c713aa1c84487801b1e363a4c0eb86c502320e7410782de803f001c0058a21144626ac00289d50f8e353c390839d1e36075a00bc02d0013005c52b80088037001c373808b078a09da004c0170f06000c01e801b0012007c011800713de10b41318e930a62160c38f8c790ada09b430e80e50fea0e7430789dd1df211b45488363211210f41a74023800e1b9c1e4827713920e744584009800e098c1f48008803f001c3629109041e089c0eb80571391006e00387831366460c7a88a31010e11d410786c50d7a1be421d846d03b5005e012801b002e000c01e801f0d8e008c1428a55000e098c39080310e2e3da4045917104ee1aec26381a10872038411e40238006008c00b401f8caa098c29d8005004e05ec00f8a2f13b60e1c52a8e410e4214c478d87b7098e0c04897401b8036009600b800304c6008c7f28a168047002c0a4401b8006006c14881a30141006e00b8003007a001400d8a54803f002c16389d88037001c3908031001626c44ed8f1b0e3207f403c825f031e075c1ae8add006d005e0038003146a002c1f48007146a002c131800984e2277400c802f1391000e0038009000628e452b8a24800700243c1803d0036000c00b8041003e23dc5088023203a00345aa8785187202043e28e5f0c9a17a40898364804728440028e5f191a2754798802513ce1424055802314a9010652b8f18802f007c020803d003606bc0018005002d0106003803d0012006c0018a570f06362c50f905b035e2e7c6578f2b0c3a18f4877834b00e61224385870f0d22397c0b940238e421cec011402594220e6c80e84370fce43dc1ce815706ce0dbc3e487c70bd21c84011d14f030e016a00fc00914ae000a00bc9d502d637cc02d4003800e00243c18a231eee000c50c8017003e27bc32480071e62241c3148ac71c1207d421b8f39032609441ea8796803f001c50c801f158d005e00380091446000c50c801b0f063ddc01e853b1366005c4f786491a8a001c2c88f31120e18a4704809903ea3ce40ac8193114e094472185f6802f001c004801b1446010401e839b0f063af48c189b3000628643148ac721ee03ec1ce8fe3041e11d2001c009003600f400b80231e56001c2228239035e288c02086fb0f063ddc35086b1010a21a4439802502d6016c390814300d2272411386c51d261c7c18580028083001c51187831462402c1a6880b173e32bc16484df0cb6066c38d4023800e005c01e801b035e002429d89ef1e56008c37d86a10d620214439802502d6022a012c00713ba43940974023800e288c3c18a3120160a644054017800e00f400d81af0caa002451187831eee241c29d89b323063af47a8816b1462016c39085031ae63b0c01187b10f6615cc2cd859916562b0c4cd89ef02da032c2048089002d008e00389b3144600f42818d730f660fec7de401b8012006c0128a5711ee28442ea862317b632243bb8775076a008a012c007003600243c1890714463ddc50c8c011d4a188c3bb80250082001c22283c913922c140114025800e286431189071a260094020c26113dd00960038a19088a008e55a86230a620c945ff401b804a002452b8009003600940158e5f0176279c29886330b0610dc011402b8e76335a012c007003627bc01280070a6218cc2c18abf0ad2180c2168bac804b001c00d89ef144600243c182851d4a195401e853b1366460c315810505de1afc3508639020e11d4104819d0e6e0eac43380010435006e004801b14ae0e1c47b8009004318cc05d8e5f0f8e3cac19c83968037006c0038abf003f0f24301401b80123a9400d80bb1cbe295c80a8b2f070e06342ef86a1229d))) (q (ReplayFast.packedGroup 5 0x397c557819f0d42007200fc06f04c60e1c00287c90b9e29543908033003e023c03b9090803f098c019802b1782397c1c387c914aa12fc3908aaf0b9e067c350801f008a27ec03b89f4806700ac72f83870f92295425f8aaf00520114019402b800a0e1c3e48a55097e2abc51b89fd17ae16fc2bd819f0bde17c41d6802a806f018c552842108d900be002896300c50036036806f001a0134131402190ae27f2006ca2d00da00840068e5f11f627e40f9804480572024151819307ba3f3a010c06d0a7601e432a802b070e003472f8b2f14aa2abc25f912900420ada015c0010d2a001411c8387165e29540cf8aaf097e15ec1d68a291cbe3cac0f3881f108231fc0db8c94804f187416a401f9cbe323479881e71cd2044a00ecea500560152006ca29000b0014006801d0ff6000436e874c801b01b43c1801d04c601bc017400b87a600ca002c01d0016098c000800518d602a4107842d00ca003413180a5007201d41808329073a1fd430e8c78800b007400580010f0601b41318695004e001401c8b11003e284a013c00d142a23fc2ea861f0a62312461c83990b6612cc3784005800a2bc44e989d9003f187c0b4401d803e01bc027801d00de007c0138059157d009e3c1803f0af200ea00ec06f006e007c00e88c711ca0d240278337157d0076013803700de000400f801d00a2013c0009099083631ea028c6dd15be147c2cf817f02363c4c07e83bf021d013e237801a809b215c4fc403f91d6014a01bc06d0002007c3de8783005f23ec4fc85790529007e000801f0dba0074013804d005e084c0aa807102aa084c04a80010a3e05ac0e381e905b61d7401f803700a201fc06f84ac806f1b748f8402f809a1b74017803703d20b6c3ae805f00ce0d7a01bc02f00c21b740f5804e805f1b7428f802f05b603c417a82f922c61194137402f8a3e00dc02880df005d00de01b8dc103d608c411082d4809b1b74026821302aa0174038c093007d01760e4815504261b7428f859f049a19fc3ae82db1d9a0efc02e87a8809b1b74026805f06be01840f482db0eba019e17a87a70cf21ea2030c6dd06be013c03086dd0eba468c1b0405f8dba145c0f5804f03d20b6c3ae80f1055e017615882a6809f024c039404d8a3e167c08d802f88ca00ba01bcf8d06bd00be36e826f0599009e014801d00021e0c2ab8035000600dc02f837115da2fe43588303164e0f6c17183b7080215f4429802f004e0d4460a8ea9030100be32a81050f7a070c6bc8024803f28b4037801f11f601b451389f9070e1a4c3e387330089007e00f801d00021d240388f1b06be01b459785cf02d500a606b801a803f) (q (ReplayFast.packedGroup 4 0x2c01180030d8e1b5c36a8009002e003c00d8127000d003e00580050046000c36b800900de0094000801f005a00545294003801601bc01280050046000c016830114a6381c6bc800f1e560eac7b88af700d205e400a400f801601bc0128005000600b41808d791c0e010402b8023006a000434a801b04c6003c0088012802b381c79586a100d2386c0ce4003801601bc01280050082015c01180010d2a007400d82630272005400f800905de03b40108019000500861b8830307422d5c1f08b290386214c42a8193186605f200fc09100190076191800b00de00940028041004600d4000800d0d623cac350819d02b2079c422886710b2024400482ef1aae00740248047003e044c10085051809007e358838303f20f84760809d038500760068001001601bc0208025000a007401186a10d623cac0ce8887103a0d2c34a801700d6012c36f803d1daa173c25d822d08220f8c0138cea803b003400280910085002e002806f003a008400f8387000200343e48a5517821c8401482630bb6002c4fd87171e3600da014c00514aa1c841c387c90b9e0074037801f0062023c0148a0108de272c848830100b6436c10981c90e2e1a042918682804300842b2401f803e01bc00e855708de00661e0802f00310076002801f00de00841c387c90bc2) (ReplayFast.packedGroup 0 0x680050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2311898 : (runProg 6 (evenMask 217) (s2311898,get4 s2311898 0) p2311898).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h32 h43 h51 h58 h59 h60 h61 h64 h90 h96 h107 h113 h119 h122 h125 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u28 := (R u60 (R u32 (R u26 Z1388 26) 32) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2311898 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3313 u96 96) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z868,Z4122,Z868,Z868⟩,Z1698,Z2359⟩,⟨⟨(R u7 Z296 7),Z3613,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1039,Z1848,Z2484⟩,⟨⟨(R Z525 u107 107),Z3930,(R Z525 u107 107),(R Z525 u107 107)⟩,(R u57 (R u26 Z1220 26) 57),Z2019,Z2704⟩,⟨⟨(R u70 Z676 70),Z4013,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1491,(R u43 Z2230 43),(R Z2832 u51 51)⟩⟩,⟨⟨⟨Z35,Z3372,Z35,Z35⟩,⟨Z928,Z4149,Z928,Z928⟩,Z1733,Z2384⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3696,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1074 6),Z1886,Z2557⟩,⟨⟨Z559,Z3951,Z559,Z559⟩,(R (R (R (R u26 Z1295 26) u28 28) u58 58) u154 154),Z2059,Z2753⟩,⟨⟨(R u71 Z720 71),Z4034,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1536 32),(R (R Z2270 u107 107) u124 124),Z2903⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3422,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z963,(R Z1797 u107 107),Z2410⟩,⟨⟨(R u65 Z396 65),Z3824,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1116 7),(R Z1926 u166 166),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z601 u5 5),Z3971,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1374 u89 89) u123 123),Z2126,Z2771⟩,⟨⟨(R u32 Z758 32),Z4070,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1573,Z2306,Z3158⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3495,(R u6 Z263 6),(R u6 Z263 6)⟩,Z998,Z1828,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R Z468 u90 90),Z3910,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1163,(R u7 Z1974 7),Z2677⟩,⟨⟨(R u6 Z638 6),Z3993,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1462,(R u43 Z2177 43),Z2793⟩,⟨⟨(R u1 Z808 1),Z4102,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),Z2339,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3318,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z895 u90 90),Z4135,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1705,Z2363⟩,⟨⟨(R u71 Z302 71),Z3637,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1048,Z1852,(R u57 Z2493 57)⟩,⟨⟨Z529,Z3936,Z529,Z529⟩,(R u57 Z1229 57),Z2028,Z2713⟩,⟨⟨(R u7 Z688 7),Z4018,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1496 32),(R u60 Z2235 60),Z2863⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3378,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z935,(R Z4154 u51 51),Z935,Z935⟩,Z1744,(R u43 Z2388 43)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3749,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1089 70),Z1895,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z574,Z3957,Z574,Z574⟩,(R (R (R Z1344 u28 28) u59 59) u155 155),(R u57 (R u43 Z2067 43) 57),Z2757⟩,⟨⟨(R u71 Z727 71),Z4040,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1540 32),Z2276,(R Z2908 u119 119)⟩⟩,⟨⟨⟨Z162,Z3430,Z162,Z162⟩,(R (R Z977 u28 28) u148 148),Z1801,Z2418⟩,⟨⟨Z421,Z3868,Z421,Z421⟩,(R u7 Z1124 7),(R u70 Z1941 70),(R u60 Z2658 60)⟩,⟨⟨Z610,Z3977,Z610,Z610⟩,(R (R (R Z1427 u90 90) u96 96) u124 124),(R (R Z2141 u58 58) u170 170),Z2780⟩,⟨⟨Z772,Z4075,Z772,Z772⟩,Z1579,(R Z2326 u125 125),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3505,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1002,Z1832,Z2462⟩,⟨⟨(R u43 Z478 43),Z3916,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u32 Z1174 32),(R Z1979 u167 167),Z2685⟩,⟨⟨(R u6 Z647 6),Z3999,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1478 u125 125),(R (R (R u43 Z2191 43) u59 59) u171 171),Z2802⟩,⟨⟨(R u65 Z824 65),(R Z4107 u51 51),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1649 1),Z2343,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3323,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z900,Z4140,Z900,Z900⟩,Z1716,Z2369⟩,⟨⟨(R u71 Z310 71),Z3645,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1056 u69 69),Z1869,(R u57 Z2506 57)⟩,⟨⟨(R (R Z551 u28 28) u140 140),Z3941,(R (R Z551 u28 28) u140 140),(R (R Z551 u28 28) u140 140)⟩,(R u26 Z1274 26),Z2038,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u7 Z697 7),Z4024,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1516,(R u60 Z2240 60),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3385,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z945,Z4160,Z945,Z945⟩,(R u43 Z1751 43),(R u43 Z2393 43)⟩,⟨⟨(R u1 Z373 1),Z3757,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1097 70),(R u6 Z1912 6),(R u122 Z2581 122)⟩,⟨⟨Z578,Z3963,Z578,Z578⟩,Z1353,(R u57 (R u43 Z2076 43) 57),Z2761⟩,⟨⟨Z735,Z4044,Z735,Z735⟩,Z1547,Z2283,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z188,Z3446,Z188,Z188⟩,Z984,Z1812,(R Z2433 u107 107)⟩,⟨⟨Z434,Z3900,Z434,Z434⟩,(R u7 Z1130 7),(R u70 Z1951 70),(R u60 Z2662 60)⟩,⟨⟨Z618,Z3981,Z618,Z618⟩,(R Z1449 u157 157),Z2156,Z2784⟩,⟨⟨(R Z790 u96 96),Z4081,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1589 32),Z2330,(R u122 Z3197 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3522,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1025 u5 5),Z1837,Z2468⟩,⟨⟨(R u43 Z487 43),Z3922,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1186,(R u71 Z1997 71),(R Z2694 u124 124)⟩,⟨⟨(R u6 Z653 6),(R Z4003 u51 51),(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 (R u26 Z1482 26) 32),(R (R (R u43 Z2196 43) u59 59) u171 171),Z2809⟩,⟨⟨(R u26 Z847 26),Z4112,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u1 Z1659 1),Z2351,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3351,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z923 u51 51),Z4145,(R Z923 u51 51),(R Z923 u51 51)⟩,Z1722,Z2380⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3665,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1067 6),Z1880,Z2545⟩,⟨⟨Z555,Z3945,Z555,Z555⟩,(R (R (R (R u26 Z1291 26) u28 28) u58 58) u154 154),Z2048,(R (R (R Z2748 u113 113) u119 119) u125 125)⟩,⟨⟨(R u7 Z704 7),Z4028,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1530 u90 90) u96 96),Z2260,Z2896⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3412,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z4167,Z951,Z951⟩,Z1775,Z2398⟩,⟨⟨(R u1 Z382 1),Z3817,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1103 70),(R u6 Z1921 6),Z2630⟩,⟨⟨Z587,(R Z3967 u51 51),Z587,Z587⟩,(R (R Z1370 u89 89) u123 123),(R u57 Z2083 57),Z2766⟩,⟨⟨(R u32 Z749 32),Z4065,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1553,(R (R Z2300 u61 61) u173 173),(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3472,(R u6 Z257 6),(R u6 Z257 6)⟩,Z993,(R Z1823 u164 164),Z2439⟩,⟨⟨Z448,Z3904,Z448,Z448⟩,(R u71 Z1148 71),(R u7 Z1967 7),Z2666⟩,⟨⟨(R Z627 u69 69),Z3987,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1453 u61 61) u157 157),Z2161,Z2788⟩,⟨⟨(R u1 Z800 1),Z4085,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),Z2334,(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3547,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1032,Z1842,Z2475⟩,⟨⟨Z501,Z3926,Z501,Z501⟩,Z1202,Z2011,(R Z2699 u124 124)⟩,⟨⟨(R u70 Z668 70),Z4007,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u26 Z1486 26),(R u60 (R u43 Z2226 43) 60),Z2820⟩,⟨⟨(R u26 Z856 26),(R Z4117 u51 51),(R u26 Z856 26),(R u26 Z856 26)⟩,(R (R Z1687 u105 105) u113 113),Z2355,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3315 u96 96) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z872,Z4132,Z872,Z872⟩,Z1699,Z2360⟩,⟨⟨(R u7 Z297 7),Z3632,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1041,Z1849,Z2485⟩,⟨⟨(R Z526 u107 107),Z3931,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u57 (R u26 Z1223 26) 57),Z2022,Z2706⟩,⟨⟨(R u70 Z679 70),Z4014,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 (R u26 Z1492 26) 32),(R u60 (R u43 Z2231 43) 60),Z2859⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3373,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z929,Z4151,Z929,Z929⟩,Z1741,Z2385⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3742,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1076 6),Z1889,Z2560⟩,⟨⟨Z560,Z3952,Z560,Z560⟩,Z1322,Z2060,Z2754⟩,⟨⟨(R u71 Z721 71),Z4036,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1537 32),(R (R Z2272 u107 107) u124 124),Z2905⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3424,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z973 u28 28) u148 148),(R Z1798 u107 107),Z2411⟩,⟨⟨(R u65 Z399 65),Z3825,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1118 7),(R u70 Z1935 70),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R Z602 u5 5),Z3972,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1409,Z2135,Z2776⟩,⟨⟨Z761,(R Z4071 u51 51),Z761,Z761⟩,Z1575,Z2317,Z3178⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3498,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z999,Z1829,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z472 u90 90),Z3911,(R Z472 u90 90),(R Z472 u90 90)⟩,(R u32 Z1168 32),(R u7 Z1976 7),Z2679⟩,⟨⟨(R u6 Z641 6),Z3994,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1468,(R u43 Z2183 43),Z2794⟩,⟨⟨(R u1 Z811 1),Z4104,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1640,Z2340,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3319,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z896 u90 90),Z4136,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1707,Z2365⟩,⟨⟨(R u71 Z303 71),Z3641,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1051 u69 69),Z1860,(R u57 Z2496 57)⟩,⟨⟨Z532,Z3937,Z532,Z532⟩,(R u57 Z1231 57),Z2033,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u7 Z691 7),Z4020,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1497 32),Z2236,Z2866⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3380,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z937,(R Z4156 u51 51),Z937,Z937⟩,Z1745,(R u43 Z2389 43)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3750,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1091 70),(R Z1900 u69 69),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z575,Z3958,Z575,Z575⟩,(R (R (R Z1345 u28 28) u59 59) u155 155),(R u57 Z2070 57),Z2758⟩,⟨⟨(R u71 Z729 71),Z4041,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1541 32),Z2277,(R Z2909 u119 119)⟩⟩,⟨⟨⟨Z163,Z3441,Z163,Z163⟩,Z981,Z1803,Z2422⟩,⟨⟨(R u26 Z424 26),Z3896,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u7 Z1126 7),(R u70 Z1944 70),Z2659⟩,⟨⟨Z612,Z3978,Z612,Z612⟩,Z1428,(R (R Z2143 u58 58) u170 170),Z2781⟩,⟨⟨Z778,Z4076,Z778,Z778⟩,(R Z1581 u96 96),(R (R Z2327 u105 105) u125 125),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3517,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1003,Z1833,Z2463⟩,⟨⟨Z480,Z3917,Z480,Z480⟩,Z1176,(R u71 Z1988 71),Z2686⟩,⟨⟨(R u6 Z648 6),Z4000,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R u43 Z2193 43) u59 59) u171 171),Z2804⟩,⟨⟨(R u65 Z830 65),Z4108,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1650 1),Z2345,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z903,(R Z4141 u51 51),Z903,Z903⟩,Z1718,Z2371⟩,⟨⟨(R u71 Z311 71),Z3651,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1057,(R Z1874 u5 5),(R Z2511 u51 51)⟩,⟨⟨(R (R Z552 u28 28) u140 140),Z3942,(R (R Z552 u28 28) u140 140),(R (R Z552 u28 28) u140 140)⟩,(R u26 Z1275 26),Z2042,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u7 Z700 7),Z4025,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1517,Z2241,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨Z88,Z3386,Z88,Z88⟩,⟨Z947,Z4161,Z947,Z947⟩,(R u43 Z1757 43),(R u43 Z2394 43)⟩,⟨⟨(R u1 Z376 1),Z3769,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1099 70),(R u6 Z1915 6),(R u122 Z2582 122)⟩,⟨⟨Z579,Z3964,Z579,Z579⟩,Z1354,(R u57 (R u43 Z2078 43) 57),Z2762⟩,⟨⟨Z739,Z4046,Z739,Z739⟩,Z1549,(R (R Z2297 u61 61) u173 173),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z190,Z3469,Z190,Z190⟩,Z986,Z1817,(R Z2434 u107 107)⟩,⟨⟨(R u26 Z437 26),Z3901,(R u26 Z437 26),(R u26 Z437 26)⟩,(R u71 Z1139 71),Z1952,Z2663⟩,⟨⟨Z619,Z3982,Z619,Z619⟩,(R (R Z1450 u61 61) u157 157),(R u122 Z2157 122),Z2785⟩,⟨⟨Z792,Z4082,Z792,Z792⟩,(R u32 Z1590 32),Z2331,Z3198⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3524,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1027 u5 5),Z1838,Z2469⟩,⟨⟨(R u43 Z490 43),Z3923,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1190,(R u71 Z1999 71),(R Z2695 u124 124)⟩,⟨⟨(R u70 Z661 70),(R Z4004 u51 51),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1483 32),Z2223,Z2810⟩,⟨⟨Z849,Z4114,Z849,Z849⟩,(R u65 Z1670 65),Z2352,(R (R Z3261 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3352,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z924 u51 51),Z4146,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1724,Z2381⟩,⟨⟨Z315,Z3670,Z315,Z315⟩,(R u6 Z1069 6),Z1881,Z2547⟩,⟨⟨Z556,Z3946,Z556,Z556⟩,(R (R (R (R u26 Z1292 26) u28 28) u58 58) u154 154),Z2049,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u7 Z706 7),Z4030,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1533 u90 90) u96 96),Z2262,Z2899⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3413,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z952,Z1778,(R u43 Z2399 43)⟩,⟨⟨(R u1 Z383 1),Z3818,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1105,(R u6 Z1923 6),(R (R (R Z2641 u113 113) u119 119) u123 123)⟩,⟨⟨Z590,(R Z3968 u51 51),Z590,Z590⟩,(R (R Z1371 u89 89) u123 123),Z2117,Z2767⟩,⟨⟨(R u32 Z751 32),Z4066,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1560,(R (R Z2301 u61 61) u173 173),(R u122 (R u121 Z2978 121) 122)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3488,(R u6 Z258 6),(R u6 Z258 6)⟩,Z994,(R Z1824 u164 164),Z2444⟩,⟨⟨Z451,Z3905,Z451,Z451⟩,(R u71 Z1150 71),(R u7 Z1968 7),(R u60 Z2667 60)⟩,⟨⟨(R Z628 u69 69),Z3988,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1454 u61 61) u157 157),(R u122 Z2162 122),Z2790⟩,⟨⟨(R u1 Z802 1),Z4086,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),Z2335,(R u122 Z3203 122)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3550,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1034,Z1843,Z2480⟩,⟨⟨Z503,(R Z3927 u51 51),Z503,Z503⟩,(R Z1210 u96 96),Z2014,Z2700⟩,⟨⟨(R u70 Z670 70),Z4008,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u26 Z1487 26),(R u43 Z2227 43),Z2821⟩,⟨⟨Z858,Z4118,Z858,Z858⟩,Z1693,Z2356,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3316 u96 96) u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z884,Z4133,Z884,Z884⟩,Z1701,Z2361⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3633,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1043,Z1850,Z2486⟩,⟨⟨Z527,Z3932,Z527,Z527⟩,(R u57 (R u26 Z1225 26) 57),Z2023,Z2707⟩,⟨⟨Z682,Z4015,Z682,Z682⟩,(R u32 (R u26 Z1493 26) 32),(R u60 (R u43 Z2233 43) 60),Z2860⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3375,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z931,Z4152,Z931,Z931⟩,Z1742,Z2386⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3743,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1077 6),Z1890,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z563,Z3955,Z563,Z563⟩,Z1334,Z2061,Z2755⟩,⟨⟨(R u71 Z723 71),Z4037,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1538 32),(R (R Z2273 u107 107) u124 124),(R Z2906 u119 119)⟩⟩,⟨⟨⟨Z141,Z3425,Z141,Z141⟩,(R (R Z975 u28 28) u148 148),Z1799,Z2412⟩,⟨⟨(R u65 Z405 65),Z3854,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1120 7),(R u70 Z1938 70),(R (R (R Z2646 u113 113) u119 119) u123 123)⟩,⟨⟨Z607,Z3975,Z607,Z607⟩,(R (R (R Z1423 u90 90) u96 96) u124 124),(R (R Z2138 u58 58) u170 170),Z2777⟩,⟨⟨Z766,Z4072,Z766,Z766⟩,Z1576,(R (R Z2323 u105 105) u125 125),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3500,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1000,Z1830,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z474,Z3912,Z474,Z474⟩,Z1170,(R u7 Z1977 7),Z2680⟩,⟨⟨(R u6 Z642 6),Z3997,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1476 u89 89) u125 125),(R u43 Z2185 43),Z2800⟩,⟨⟨(R Z814 u145 145),Z4105,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u1 Z1644 1),Z2341,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z897 u90 90),Z4138,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1710,Z2366⟩,⟨⟨(R u71 Z308 71),Z3642,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1053 u69 69),Z1863,(R u57 Z2497 57)⟩,⟨⟨Z538,Z3938,Z538,Z538⟩,(R u57 Z1234 57),Z2034,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u7 Z694 7),Z4021,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u26 Z1499 26),(R u60 Z2237 60),Z2869⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3382,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z939,(R Z4157 u51 51),Z939,Z939⟩,Z1746,Z2390⟩,⟨⟨Z368,Z3752,Z368,Z368⟩,(R u70 Z1093 70),(R Z1901 u69 69),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z576,Z3961,Z576,Z576⟩,(R (R (R Z1346 u28 28) u59 59) u155 155),(R u57 Z2072 57),Z2759⟩,⟨⟨(R u71 Z730 71),(R Z4042 u51 51),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1543 32),Z2280,(R Z2910 u119 119)⟩⟩,⟨⟨⟨Z164,Z3443,Z164,Z164⟩,Z982,Z1804,Z2424⟩,⟨⟨(R u26 Z431 26),Z3897,(R u26 Z431 26),(R u26 Z431 26)⟩,(R u7 Z1127 7),(R u70 Z1947 70),Z2660⟩,⟨⟨Z613,Z3979,Z613,Z613⟩,Z1434,Z2154,Z2782⟩,⟨⟨(R Z786 u96 96),Z4078,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1584 u96 96),(R (R Z2328 u105 105) u125 125),(R u122 Z3195 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3519,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1004,Z1834,Z2464⟩,⟨⟨(R u43 Z481 43),Z3918,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u32 Z1178 32),(R u71 Z1991 71),Z2689⟩,⟨⟨(R u6 Z650 6),Z4001,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R u43 Z2194 43) u59 59) u171 171),Z2805⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4109,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u1 Z1653 1),Z2346,(R (R (R Z3258 u119 119) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3327,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,Z4142,Z909,Z909⟩,Z1720,Z2377⟩,⟨⟨(R u71 Z312 71),Z3661,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1060 6),(R Z1875 u5 5),Z2541⟩,⟨⟨(R (R Z553 u28 28) u140 140),Z3943,(R (R Z553 u28 28) u140 140),(R (R Z553 u28 28) u140 140)⟩,(R u26 Z1277 26),Z2043,Z2736⟩,⟨⟨(R u7 Z701 7),(R Z4026 u51 51),(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1528 u90 90) u96 96),(R u60 Z2242 60),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3388,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z949,Z4163,Z949,Z949⟩,(R Z1769 u51 51),(R u43 Z2395 43)⟩,⟨⟨(R u1 Z377 1),Z3810,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1100 70),(R u6 Z1918 6),Z2583⟩,⟨⟨Z580,Z3965,Z580,Z580⟩,Z1356,(R u57 (R u43 Z2080 43) 57),Z2764⟩,⟨⟨(R u32 Z745 32),Z4047,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1550,(R Z2298 u173 173),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3470,(R u6 Z255 6),(R u6 Z255 6)⟩,Z987,(R Z1820 u164 164),Z2435⟩,⟨⟨(R u26 Z440 26),Z3902,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u71 Z1142 71),Z1958,(R u60 Z2664 60)⟩,⟨⟨Z622,Z3985,Z622,Z622⟩,(R (R Z1451 u61 61) u157 157),(R u122 Z2159 122),Z2786⟩,⟨⟨(R u1 Z795 1),Z4083,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1595 32),Z2332,Z3200⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3545,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1028 u5 5),Z1839,Z2471⟩,⟨⟨(R u43 Z493 43),Z3924,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1193,(R u71 Z2002 71),(R Z2697 u124 124)⟩,⟨⟨(R u70 Z664 70),Z4005,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1484 32),(R u43 Z2224 43),Z2814⟩,⟨⟨(R u26 Z850 26),Z4115,(R u26 Z850 26),(R u26 Z850 26)⟩,(R u65 Z1673 65),Z2353,(R (R (R Z3263 u119 119) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3353,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,(R Z4147 u51 51),Z925,Z925⟩,Z1727,Z2382⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3689,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1071 6),Z1883,Z2548⟩,⟨⟨Z557,Z3949,Z557,Z557⟩,(R (R (R (R u26 Z1293 26) u28 28) u58 58) u154 154),Z2051,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z714 71),Z4031,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1534,Z2264,Z2900⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3415,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z957,Z1784,(R u43 Z2401 43)⟩,⟨⟨(R u1 Z386 1),Z3820,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1110,(R u6 Z1924 6),(R (R (R Z2642 u113 113) u119 119) u123 123)⟩,⟨⟨Z596,Z3969,Z596,Z596⟩,(R (R Z1372 u89 89) u123 123),Z2122,Z2768⟩,⟨⟨Z752,Z4068,Z752,Z752⟩,Z1571,(R (R Z2302 u61 61) u173 173),(R u122 (R u121 Z2980 121) 122)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3489,(R u6 Z261 6),(R u6 Z261 6)⟩,Z995,(R Z1825 u164 164),Z2450⟩,⟨⟨Z454,Z3906,Z454,Z454⟩,(R u71 Z1153 71),(R u7 Z1971 7),Z2674⟩,⟨⟨Z633,Z3991,Z633,Z633⟩,Z1456,(R u122 Z2163 122),Z2791⟩,⟨⟨(R u1 Z804 1),Z4088,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2336,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3609,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1035,Z1846,Z2482⟩,⟨⟨Z506,(R Z3928 u51 51),Z506,Z506⟩,(R Z1213 u96 96),Z2016,Z2701⟩,⟨⟨(R u70 Z673 70),Z4011,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u26 Z1488 26),(R u43 Z2228 43),(R Z2828 u51 51)⟩,⟨⟨(R u26 Z860 26),Z4119,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1695,Z2357,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3317,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z892 u90 90),(R Z4134 u51 51),(R Z892 u90 90),(R Z892 u90 90)⟩,Z1704,Z2362⟩,⟨⟨(R u71 Z301 71),Z3635,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1045,Z1851,Z2487⟩,⟨⟨Z528,Z3935,Z528,Z528⟩,(R u57 (R u26 Z1226 26) 57),Z2025,Z2712⟩,⟨⟨Z686,Z4017,Z686,Z686⟩,(R u32 (R u26 Z1494 26) 32),Z2234,Z2862⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3376,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z933,(R Z4153 u51 51),Z933,Z933⟩,Z1743,(R u43 Z2387 43)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3746,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1086 70),Z1892,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z564,Z3956,Z564,Z564⟩,Z1339,Z2062,Z2756⟩,⟨⟨(R u71 Z726 71),Z4039,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1539 32),(R (R Z2274 u107 107) u124 124),(R Z2907 u119 119)⟩⟩,⟨⟨⟨Z161,Z3427,Z161,Z161⟩,(R (R Z976 u28 28) u148 148),Z1800,Z2416⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3866,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1122 7),(R u70 Z1940 70),Z2647⟩,⟨⟨Z609,Z3976,Z609,Z609⟩,(R (R (R Z1424 u90 90) u96 96) u124 124),(R (R Z2140 u58 58) u170 170),Z2778⟩,⟨⟨Z769,Z4073,Z769,Z769⟩,Z1578,(R (R Z2325 u105 105) u125 125),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3501,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1001,Z1831,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z477,Z3915,Z477,Z477⟩,(R u32 Z1172 32),(R u7 Z1978 7),Z2683⟩,⟨⟨(R u6 Z644 6),Z3998,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1477 u89 89) u125 125),(R u43 Z2188 43),Z2801⟩,⟨⟨(R u65 Z821 65),Z4106,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1647 1),Z2342,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z898,Z4139,Z898,Z898⟩,Z1715,Z2367⟩,⟨⟨(R u71 Z309 71),Z3644,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1055 u69 69),Z1866,(R u57 Z2505 57)⟩,⟨⟨(R (R Z550 u28 28) u140 140),Z3940,(R (R Z550 u28 28) u140 140),(R (R Z550 u28 28) u140 140)⟩,(R u57 Z1235 57),Z2035,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u7 Z695 7),Z4023,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u26 Z1500 26),(R u60 Z2239 60),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3384,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z942,Z4158,Z942,Z942⟩,(R u43 Z1748 43),Z2392⟩,⟨⟨(R u1 Z370 1),Z3756,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1095 70),Z1905,(R u122 Z2578 122)⟩,⟨⟨Z577,Z3962,Z577,Z577⟩,(R (R (R Z1347 u28 28) u59 59) u155 155),(R u57 Z2074 57),Z2760⟩,⟨⟨(R u71 Z732 71),Z4043,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1544 32),Z2281,Z2911⟩⟩,⟨⟨⟨Z187,Z3445,Z187,Z187⟩,Z983,Z1806,(R Z2430 u107 107)⟩,⟨⟨(R u26 Z433 26),Z3898,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u7 Z1129 7),(R u70 Z1949 70),(R u60 Z2661 60)⟩,⟨⟨Z616,Z3980,Z616,Z616⟩,Z1440,(R u122 Z2155 122),Z2783⟩,⟨⟨(R Z789 u96 96),Z4079,(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1585 u96 96),Z2329,(R u122 Z3196 122)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3521,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1022,Z1835,Z2467⟩,⟨⟨(R u43 Z484 43),Z3921,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u32 Z1181 32),(R u71 Z1993 71),Z2692⟩,⟨⟨(R u6 Z651 6),Z4002,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1481,(R (R (R u43 Z2195 43) u59 59) u171 171),Z2808⟩,⟨⟨Z845,Z4111,Z845,Z845⟩,(R u1 Z1656 1),Z2348,(R (R (R Z3259 u119 119) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3328,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z921 u51 51),Z4143,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1721,Z2379⟩,⟨⟨(R u71 Z313 71),Z3663,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1063 6),(R Z1878 u5 5),Z2542⟩,⟨⟨Z554,Z3944,Z554,Z554⟩,(R u26 Z1286 26),Z2045,(R (R (R Z2747 u113 113) u119 119) u125 125)⟩,⟨⟨(R u7 Z703 7),Z4027,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1529 u90 90) u96 96),(R u60 Z2243 60),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3390,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z950,Z4164,Z950,Z950⟩,Z1773,Z2396⟩,⟨⟨(R u1 Z379 1),Z3816,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1102 70),(R u6 Z1920 6),(R Z2590 u113 113)⟩,⟨⟨Z586,Z3966,Z586,Z586⟩,Z1365,(R u57 Z2081 57),Z2765⟩,⟨⟨Z746,Z4063,Z746,Z746⟩,Z1552,(R (R Z2299 u61 61) u173 173),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3471,(R u6 Z256 6),(R u6 Z256 6)⟩,Z992,(R Z1821 u164 164),Z2437⟩,⟨⟨Z443,Z3903,Z443,Z443⟩,(R u71 Z1144 71),(R u7 Z1965 7),(R u60 Z2665 60)⟩,⟨⟨Z625,Z3986,Z625,Z625⟩,(R (R Z1452 u61 61) u157 157),(R u122 Z2160 122),Z2787⟩,⟨⟨(R u1 Z798 1),(R Z4084 u51 51),(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1601 32),Z2333,(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3546,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1031,Z1841,Z2473⟩,⟨⟨Z495,Z3925,Z495,Z495⟩,Z1196,(R Z2005 u119 119),(R Z2698 u124 124)⟩,⟨⟨(R u70 Z667 70),Z4006,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1485 32),(R u43 Z2225 43),Z2815⟩,⟨⟨(R u26 Z854 26),Z4116,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u65 Z1679 65),Z2354,Z3292⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3355,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z926,Z4148,Z926,Z926⟩,Z1730,(R u43 Z2383 43)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3690,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1073 6),Z1884,Z2551⟩,⟨⟨Z558,Z3950,Z558,Z558⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),Z2054,(R (R (R Z2752 u113 113) u119 119) u125 125)⟩,⟨⟨(R u71 Z717 71),Z4033,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1535 32),Z2267,Z2902⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3417,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z958,(R Z1794 u107 107),Z2406⟩,⟨⟨(R Z391 u137 137),Z3823,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1113 7),(R u6 Z1925 6),(R (R Z2643 u113 113) u119 119)⟩,⟨⟨Z599,Z3970,Z599,Z599⟩,(R Z1373 u123 123),Z2124,Z2770⟩,⟨⟨(R u32 Z755 32),Z4069,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1572,Z2304,(R (R u122 (R Z2998 u90 90) 122) u124 124)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3491,(R u6 Z262 6),(R u6 Z262 6)⟩,Z996,Z1826,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z460,Z3909,Z460,Z460⟩,(R Z1158 u119 119),(R u7 Z1973 7),Z2676⟩,⟨⟨(R u6 Z635 6),Z3992,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1457,(R Z2165 u105 105),Z2792⟩,⟨⟨(R u1 Z806 1),Z4089,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),Z2337,Z3211⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3611,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1037,Z1847,Z2483⟩,⟨⟨(R Z522 u107 107),Z3929,(R Z522 u107 107),(R Z522 u107 107)⟩,(R Z1214 u96 96),Z2017,Z2703⟩,⟨⟨(R u70 Z674 70),Z4012,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1490,(R u60 (R u43 Z2229 43) 60),(R Z2829 u51 51)⟩,⟨⟨(R u26 Z863 26),Z4121,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1696,Z2358,(R (R Z3312 u96 96) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2311898 ok2311898)
