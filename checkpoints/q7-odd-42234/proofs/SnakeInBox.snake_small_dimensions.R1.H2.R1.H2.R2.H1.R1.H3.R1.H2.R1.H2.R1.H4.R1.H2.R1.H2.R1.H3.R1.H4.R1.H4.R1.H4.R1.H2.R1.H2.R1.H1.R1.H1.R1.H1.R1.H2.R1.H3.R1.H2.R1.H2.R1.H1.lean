import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2438095 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 69826438291503) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 12215001142) (lf 55528357437477) (lf 55528357437477)) (lf 96111964126363120197550110) (lf 6241869853)) (node (node (lf 1695889) (lf 140204310257855) (lf 1695889) (lf 1695889)) (node (lf 128105521160329) (lf 119859653066816) (lf 128105521160329) (lf 128105521160329)) (lf 5167947843) (lf 141302345490649)) (node (node (lf 18143619751945) (lf 3162407) (lf 18143619751945) (lf 18143619751945)) (lf 12819226795) (lf 8560262142083443753096) (lf 61029808136231)) (node (node (lf 2214846491) (lf 57349) (lf 2214846491) (lf 2214846491)) (lf 35737953443865) (lf 1712209) (lf 495455339819909162))) (node (node (node (lf 303109) (lf 7449944113) (lf 303109) (lf 303109)) (node (lf 30239321546787) (lf 15704662122) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866527) (lf 139103322218701)) (node (node (lf 1712273) (lf 3187075) (lf 1712273) (lf 1712273)) (node (lf 102815948431523) (lf 126458467762266) (lf 102815948431523) (lf 102815948431523)) (lf 1026932878649892996) (lf 1859683)) (node (node (lf 6789122479188201341064) (lf 3211577) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106114751783085) (lf 129207314800843) (lf 135805726941383)) (node (node (lf 12819095707) (lf 13422362629) (lf 12819095707) (lf 12819095707)) (lf 1531963) (lf 14698569923) (lf 1071985919098699946))) (node (node (node (lf 40134926082057) (lf 17114783975) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338443943) (lf 139648178307096) (lf 127005338443943) (lf 127005338443943)) (lf 292768064398032928) (lf 69825498701855)) (node (node (lf 1220629) (lf 3293453) (lf 1220629) (lf 1220629)) (node (lf 7315234859) (lf 138554169589866) (lf 7315234859) (lf 7315234859)) (lf 1035937878814244998) (lf 15504007363)) (node (node (lf 87421711769747) (lf 3211591) (lf 87421711769747) (lf 87421711769747)) (lf 12349374612) (lf 13758980293) (lf 7047274537)) (node (node (lf 87046201075363972919820304) (lf 139271) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 105015911211163) (lf 15034163352) (lf 68726792429645))) (node (node (node (lf 1286289) (lf 16980476124) (lf 1286289) (lf 1286289)) (node (lf 3837174995301750325284) (lf 123157516910646) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 6644342851) (lf 1008928926708908190)) (node (node (lf 2080563219) (lf 3277079) (lf 2080563219) (lf 2080563219)) (lf 3288719403) (lf 128106595147973) (lf 128108474425509)) (node (node (lf 6241361947) (lf 3342685) (lf 6241361947) (lf 6241361947)) (lf 101717107859607) (lf 6375989323) (lf 128108474212521)) (node (node (lf 2885984291) (lf 15033491552) (lf 2885984291) (lf 2885984291)) (lf 35738356244535) (lf 122610245066955) (lf 1957999)))) (node (node (node (node (lf 548899) (lf 131407411994799) (lf 548899) (lf 548899)) (node (lf 11342749859) (lf 12886089792) (lf 11342749859) (lf 11342749859)) (lf 106115691405487) (lf 8389402717)) (node (node (lf 1433759) (lf 1153061708849987774) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 128655746220096) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530505183301) (lf 141302345490593)) (node (node (lf 252219172996677640) (lf 3326247) (lf 252219172996677640) (lf 252219172996677640)) (lf 16040583343) (lf 58829979607107) (lf 495453140528185382)) (node (node (lf 2080595991) (lf 1089553) (lf 2080595991) (lf 2080595991)) (lf 11511056563710617518104) (lf 53331750395977) (lf 131407546245291))) (node (node (node (lf 1351813) (lf 7315529777) (lf 1351813) (lf 1351813)) (node (lf 56628540153895) (lf 17046839422) (lf 56628540153895) (lf 56628540153895)) (lf 9371810785588751483038) (lf 1135030266232520860)) (node (node (lf 3422724115) (lf 3260675) (lf 3422724115) (lf 3422724115)) (node (lf 129204361715875) (lf 125359358771296) (lf 129204361715875) (lf 129204361715875)) (lf 5302198343) (lf 6778806307)) (node (node (lf 7969822190145161576584) (lf 3277117) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 864788446912544912) (lf 1679437) (lf 9076870068535266394278)) (node (node (lf 14966841503) (lf 15033171973) (lf 14966841503) (lf 14966841503)) (lf 33539064487979) (lf 753732) (lf 7315742797))) (node (node (node (lf 110512261243017) (lf 2072701) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875298467) (lf 109962437656616) (lf 127005875298467) (lf 127005875298467)) (lf 141300197744817) (lf 69825364451407)) (node (node (lf 10182728842672787832836) (lf 3244303) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 4094009381) (lf 44535120453701) (lf 8634112179769926238370)) (node (node (lf 120407060603027) (lf 3195211) (lf 120407060603027) (lf 120407060603027)) (lf 34638307680295) (lf 14832771277) (lf 860261)) (node (node (lf 123705863954585) (lf 10201653272) (lf 123705863954585) (lf 123705863954585)) (lf 12550750362) (lf 52233044189259) (lf 130307900350669))) (node (node (node (lf 1679517) (lf 8523726910) (lf 1679517) (lf 1679517)) (node (lf 3837174995301750308872) (lf 138550679928886) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 441393450110713923) (lf 53332690051153)) (node (node (lf 87421443301523) (lf 3244315) (lf 87421443301523) (lf 87421443301523)) (lf 3154468903) (lf 128106595147913) (lf 130307766132901)) (node (node (lf 4093878293) (lf 3342687) (lf 4093878293) (lf 4093878293)) (lf 855785096552431766) (lf 7449862223) (lf 128108407095464)) (node (node (lf 6644097059) (lf 15436144742) (lf 6644097059) (lf 6644097059)) (lf 35738356211759) (lf 999920078253867210) (lf 7449960495)))) (node (node (node (node (lf 1597575) (lf 140203773452463) (lf 1597575) (lf 1597575)) (node (lf 15369281699) (lf 14630920282) (lf 15369281699) (lf 15369281699)) (lf 106115691372703) (lf 8389369933)) (node (node (lf 1187857) (lf 141304359002305) (lf 1187857) (lf 1187857)) (node (lf 58827831877675) (lf 123158724870216) (lf 58827831877675) (lf 58827831877675)) (lf 112713432342723) (lf 141302345441441)) (node (node (lf 88520954912905) (lf 3260715) (lf 88520954912905) (lf 88520954912905)) (lf 3288719401) (lf 113813212455107) (lf 135805726957799)) (node (node (lf 6375596055) (lf 11274616837) (lf 6375596055) (lf 6375596055)) (lf 106115288719529) (lf 101553310987325458780586000) (lf 131407411962059))) (node (node (node (lf 188423) (lf 60480119504944) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 105563317338136) (lf 56628540203047) (lf 56628540203047)) (lf 35738356260913) (lf 6510338139)) (node (node (lf 225194276496244755) (lf 3178761) (lf 225194276496244755) (lf 225194276496244755)) (node (lf 1053937981860438178) (lf 139653010145376) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6912794691) (lf 7181459523)) (node (node (lf 32437539397651) (lf 3277119) (lf 32437539397651) (lf 32437539397651)) (lf 3691405347) (lf 7315497035) (lf 9076870067985174806694)) (node (node (lf 53328528793625) (lf 15435874309) (lf 53328528793625) (lf 53328528793625)) (lf 34638576115739) (lf 6174572564) (lf 59930565189677))) (node (node (node (lf 237585) (lf 8389361724) (lf 237585) (lf 237585)) (node (lf 8486322021408760414342) (lf 126455112319016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1153027620231119024) (lf 105785658228184424664121374)) (node (node (lf 10537345173) (lf 3178773) (lf 10537345173) (lf 10537345173)) (lf 11879686315) (lf 44535120437257) (lf 59930430971973)) (node (node (lf 120409073901723) (lf 3178833) (lf 120409073901723) (lf 120409073901723)) (lf 279253966913945638) (lf 15906611405) (lf 7047258153)) (node (node (lf 123708011454621) (lf 12482723847) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311931) (lf 50583642390554) (lf 139104127590605))) (node (node (node (lf 385041) (lf 141304358953199) (lf 385041) (lf 385041)) (node (lf 128104984289447) (lf 119859250413626) (lf 128104984289447) (lf 128104984289447)) (lf 15235326147) (lf 53332622934096)) (node (node (lf 711652314142883974) (lf 3244321) (lf 711652314142883974) (lf 711652314142883974)) (lf 7449468967) (lf 128106595131529) (lf 1062977070778040484)) (node (node (lf 10805813403) (lf 3342701) (lf 10805813403) (lf 10805813403)) (lf 1107989974220062870) (lf 16040730831) (lf 59930565173323)) (node (node (lf 15235063971) (lf 16912539772) (lf 15235063971) (lf 15235063971)) (lf 69823350956063) (lf 999919527894007962) (lf 8523735119)))) (node (node (node (node (lf 873787397950718084) (lf 1144045712696787118) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15369347237) (lf 15302008932) (lf 15369347237) (lf 15369347237)) (lf 105015911309487) (lf 139103322218715)) (node (node (lf 663569) (lf 141304291885248) (lf 663569) (lf 663569)) (node (lf 10994736874783114616866) (lf 138551887888456) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 918844288368394372) (lf 9445746397716005191840)) (node (node (lf 119307280490633) (lf 3326257) (lf 119307280490633) (lf 119307280490633)) (lf 4362477613) (lf 129206375243971) (lf 135805324288167)) (node (node (lf 10805829783) (lf 12482723845) (lf 10805829783) (lf 10805829783)) (lf 12953526425) (lf 123709085556937) (lf 1071986469458690250))) (node (node (node (lf 1237127) (lf 2023651) (lf 1237127) (lf 1237127)) (node (lf 96218610196643) (lf 125354526933016) (lf 96218610196643) (lf 96218610196643)) (lf 35738221944865) (lf 6510338127)) (node (node (lf 10403111059) (lf 3178765) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 139653278580836) (lf 1417261) (lf 1417261)) (lf 127007083520195) (lf 15772459235)) (node (node (lf 50031738707987) (lf 3195205) (lf 50031738707987) (lf 50031738707987)) (lf 11289668611578869858322) (lf 6241755205) (lf 57731273498697)) (node (node (lf 53330676293661) (lf 16912449541) (lf 53330676293661) (lf 53330676293661)) (lf 279256166205636634) (lf 573462) (lf 7315693645))) (node (node (node (lf 368669) (lf 140754468831452) (lf 368669) (lf 368669)) (node (lf 26940786663461) (lf 102266795671606) (lf 26940786663461) (lf 26940786663461)) (lf 1153027619828400288) (lf 140202833862863)) (node (node (lf 1677910035) (lf 3326229) (lf 1677910035) (lf 1677910035)) (lf 15906250925) (lf 468418346611163144) (lf 468429893160960036)) (node (node (lf 1286173) (lf 3178845) (lf 1286173) (lf 1286173)) (lf 279253416822489110) (lf 5436465223) (lf 7047028777)) (node (node (lf 8265006124671624773776) (lf 13422362631) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723839311901) (lf 122610379350171) (lf 1067481769849749676))) (node (node (node (lf 647215) (lf 141304358887615) (lf 647215) (lf 647215)) (node (lf 101716168319113) (lf 128655343566906) (lf 101716168319113) (lf 101716168319113)) (lf 14161633475) (lf 53332488618016)) (node (node (lf 18143619768341) (lf 3195173) (lf 18143619768341) (lf 18143619768341)) (lf 11879702695) (lf 7969930299079227113608) (lf 1892455)) (node (node (lf 14832378013) (lf 3342703) (lf 14832378013) (lf 14832378013)) (lf 4362543159) (lf 14966972615) (lf 58830516477995)) (node (node (lf 1017906985415508131) (lf 10201735192) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 69823216705583) (lf 68725987057755) (lf 61030076833839))))) (node (node (node (node (node (lf 548869) (lf 110621361574202983892762670) (lf 548869) (lf 548869)) (node (lf 10773096719422698307588) (lf 12482723857) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 96114251527134608856825886) (lf 68725718605901)) (node (node (lf 1302663) (lf 140203773386943) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 123158187999296) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530505150531) (lf 123710025179297)) (node (node (lf 252219172996694036) (lf 3211559) (lf 252219172996694036) (lf 252219172996694036)) (lf 16040452267) (lf 1663051) (lf 495453140528414790)) (node (node (lf 2214846487) (lf 1105925) (lf 2214846487) (lf 2214846487)) (lf 4362543145) (lf 53331750412361) (lf 486447590205374506))) (node (node (node (lf 565253) (lf 7449747505) (lf 565253) (lf 565253)) (node (lf 56627600613411) (lf 16912449553) (lf 56627600613411) (lf 56627600613411)) (lf 140200551833775) (lf 139103322218653)) (node (node (lf 1204243) (lf 3195139) (lf 1204243) (lf 1204243)) (node (lf 129204227498147) (lf 128657491050586) (lf 129204227498147) (lf 129204227498147)) (lf 1630279) (lf 6913040483)) (node (node (lf 7969714099905612644488) (lf 3309881) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106114751783081) (lf 129207314768067) (lf 135805726941351)) (node (node (lf 14966579355) (lf 13422862408) (lf 14966579355) (lf 14966579355)) (lf 34638710399027) (lf 14698569875) (lf 1941613))) (node (node (node (lf 79790579942186610048679940) (lf 17114783927) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875314855) (lf 100066832859176) (lf 127005875314855) (lf 127005875314855)) (lf 292766964886405152) (lf 6376087631)) (node (node (lf 1677893651) (lf 3326221) (lf 1677893651) (lf 1677893651)) (node (lf 3288703013) (lf 139653681234026) (lf 3288703013) (lf 3288703013)) (lf 1035941177416278150) (lf 15504007331)) (node (node (lf 102815008792731) (lf 3227975) (lf 102815008792731) (lf 102815008792731)) (lf 1343636) (lf 14832738507) (lf 7047274569)) (node (node (lf 106113677910173) (lf 1187847) (lf 106113677910173) (lf 106113677910173)) (lf 12752216234) (lf 14564262040) (lf 68726792429613))) (node (node (node (lf 1417361) (lf 2089087) (lf 1417361) (lf 1417361)) (node (lf 3837138962656239321096) (lf 125356540198966) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 5033746499) (lf 1144037465621381278)) (node (node (lf 3691175955) (lf 3326231) (lf 3691175955) (lf 3691175955)) (lf 3288719399) (lf 119311039013063) (lf 130307497681093)) (node (node (lf 2214830101) (lf 3162463) (lf 2214830101) (lf 2214830101)) (lf 135802102669463) (lf 7449731147) (lf 128108541542600)) (node (node (lf 3422855203) (lf 15301640199) (lf 3422855203) (lf 3422855203)) (lf 35738356244527) (lf 122610245066907) (lf 7449960551)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203773485263) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 13422362641) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405471) (lf 6510321693)) (node (node (lf 1695903) (lf 1153061708313116862) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 138551351017536) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6778593349) (lf 141302345474265)) (node (node (lf 88520954929301) (lf 3162411) (lf 88520954929301) (lf 88520954929301)) (lf 8781505959783715651750) (lf 12175256455500821782594) (lf 495452590436827174)) (node (node (lf 4228112411) (lf 1187973) (lf 4228112411) (lf 4228112411)) (lf 12953526455) (lf 5436448841) (lf 130307900334283))) (node (node (node (lf 1613957) (lf 60480388137040) (lf 1613957) (lf 1613957)) (node (lf 30239724199971) (lf 92369177608216) (lf 30239724199971) (lf 30239724199971)) (lf 9371810785588483047582) (lf 1135028616763637916)) (node (node (lf 1812127763) (lf 3293443) (lf 1812127763) (lf 1812127763)) (node (lf 129205167055019) (lf 126458870415456) (lf 129205167055019) (lf 129205167055019)) (lf 56630151028807) (lf 7181492323)) (node (node (lf 7969822190145161560200) (lf 3309885) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 864788446912512144) (lf 5436448843) (lf 8781695141208057757862)) (node (node (lf 8191210140627843104918) (lf 15033475168) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064487963) (lf 753684) (lf 7315742765))) (node (node (node (lf 6198790635083801870468) (lf 68726792364093) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875364007) (lf 119858042454056) (lf 127005875364007) (lf 127005875364007)) (lf 141300197744801) (lf 69825364451359)) (node (node (lf 86321931657363) (lf 3260687) (lf 86321931657363) (lf 86321931657363)) (lf 7315234853) (lf 57729259987013) (lf 1876069)) (node (node (lf 120409073885339) (lf 3244363) (lf 120409073885339) (lf 120409073885339)) (lf 34638307680279) (lf 15906513101) (lf 7047258185)) (node (node (lf 123708011454623) (lf 11275395112) (lf 123708011454623) (lf 123708011454623)) (lf 104466155389082) (lf 51683221266506) (lf 130307900350637))) (node (node (node (lf 1679533) (lf 8523595838) (lf 1679533) (lf 1679533)) (node (lf 97318121824421) (lf 139650191573046) (lf 97318121824421) (lf 97318121824421)) (lf 13356277955) (lf 53332690051105)) (node (node (lf 100615582834835) (lf 3277083) (lf 100615582834835) (lf 100615582834835)) (lf 4228243499) (lf 128107132035269) (lf 128108474179749)) (node (node (lf 6241361941) (lf 3228003) (lf 6241361941) (lf 6241361941)) (lf 1107989974287311014) (lf 14027448523) (lf 1925227)) (node (node (lf 6644129827) (lf 15704342535) (lf 6644129827) (lf 6644129827)) (lf 35738356211743) (lf 999920078253867162) (lf 8523735143)))) (node (node (node (node (lf 1335443) (lf 1144045712696983758) (lf 1335443) (lf 1335443)) (node (lf 11611218085) (lf 15033171985) (lf 11611218085) (lf 11611218085)) (lf 140200686117047) (lf 8389369885)) (node (node (lf 139273) (lf 141304358772929) (lf 139273) (lf 139273)) (node (lf 58827831894059) (lf 125357748158536) (lf 58827831894059) (lf 58827831894059)) (lf 125907571876035) (lf 141302345375905)) (node (node (lf 101715631349909) (lf 3309867) (lf 101715631349909) (lf 101715631349909)) (lf 4362477615) (lf 120410416455883) (lf 131407277777095)) (node (node (lf 6375858207) (lf 11275378728) (lf 6375858207) (lf 6375858207)) (lf 106115288719513) (lf 114912858317001) (lf 131407411962027))) (node (node (node (lf 319495) (lf 59380607877168) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 109961363914776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356260897) (lf 53332690034767)) (node (node (lf 10134659219) (lf 3211529) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064430763) (lf 126459138850916) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6912860231) (lf 7181459491)) (node (node (lf 50031738724379) (lf 3309887) (lf 50031738724379) (lf 50031738724379)) (lf 3691405331) (lf 5436448837) (lf 1908841)) (node (node (lf 53330676293663) (lf 15436128358) (lf 53330676293663) (lf 53330676293663)) (lf 32439015923739) (lf 6375923735) (lf 68726792478797))) (node (node (node (lf 368657) (lf 68726725247036) (lf 368657) (lf 368657)) (node (lf 8486322024707362447494) (lf 128654135607336) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1153027620231119008) (lf 123710025195727)) (node (node (lf 702645114753925252) (lf 3195157) (lf 702645114753925252) (lf 702645114753925252)) (lf 11611234469) (lf 57729796874249) (lf 59930162274341)) (node (node (lf 120409073868947) (lf 3211601) (lf 120409073868947) (lf 120409073868947)) (lf 279253966913945622) (lf 8707854109071898132676) (lf 860233)) (node (node (lf 123708011454617) (lf 12483354682) (lf 123708011454617) (lf 123708011454617)) (lf 68723570860077) (lf 51683154018330) (lf 139104127590573))) (node (node (node (lf 647185) (lf 141304358953183) (lf 647185) (lf 647185)) (node (lf 128105521160359) (lf 123157785346106) (lf 128105521160359) (lf 128105521160359)) (lf 13624729795) (lf 53332622934048)) (node (node (lf 819742003801809030) (lf 3277089) (lf 819742003801809030) (lf 819742003801809030)) (lf 7449600047) (lf 128107668971721) (lf 1044961022799544484)) (node (node (lf 10537361557) (lf 3162479) (lf 10537361557) (lf 10537361557)) (lf 1515577) (lf 13893198023) (lf 59930565173291)) (node (node (lf 11476983971) (lf 17046683655) (lf 11476983971) (lf 11476983971)) (lf 34638576148527) (lf 1810525) (lf 8523735087)))) (node (node (node (node (lf 1089541) (lf 1144045712428351662) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 15435874321) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 105015911309471) (lf 123709890977949)) (node (node (lf 1187977) (lf 141304291655872) (lf 1187977) (lf 1187977)) (node (lf 10994736881380184383522) (lf 139651399532616) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 8412634141899923931268) (lf 9445746397716005126304)) (node (node (lf 119309428007061) (lf 3227955) (lf 119309428007061) (lf 119309428007061)) (lf 4362477609) (lf 129207314784459) (lf 128108608413863)) (node (node (lf 12819112095) (lf 12483338298) (lf 12819112095) (lf 12819112095)) (lf 12416524441) (lf 941365585509941392) (lf 1071986469458690218))) (node (node (node (lf 1368199) (lf 2023635) (lf 1368199) (lf 1368199)) (node (lf 100616656707747) (lf 126454038577176) (lf 100616656707747) (lf 100616656707747)) (lf 292768064666533936) (lf 8523620447)) (node (node (lf 14161207443) (lf 3195149) (lf 14161207443) (lf 14161207443)) (node (lf 3288703019) (lf 128658296356966) (lf 3288703019) (lf 3288703019)) (lf 127007486189767) (lf 15369789635)) (node (node (lf 10404224882845128286226) (lf 3227973) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416491669) (lf 7315497029) (lf 57731273498665)) (node (node (lf 53330676293657) (lf 16912523388) (lf 53330676293657) (lf 53330676293657)) (lf 279256166205571098) (lf 6308806678) (lf 7315693613))) (node (node (node (lf 630813) (lf 17181941996) (lf 630813) (lf 630813)) (node (lf 26940786663433) (lf 105565330604086) (lf 26940786663433) (lf 26940786663433)) (lf 1597507) (lf 140202833862815)) (node (node (lf 30238650343447) (lf 3162391) (lf 30238650343447) (lf 30238650343447)) (lf 15906218149) (lf 468418346611146760) (lf 486445941139210276)) (node (node (lf 2214830107) (lf 3195229) (lf 2214830107) (lf 2214830107)) (lf 105015777091751) (lf 6376005711) (lf 128108608659657)) (node (node (lf 8265006124671624741008) (lf 13422878792) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 11658630518499585654812) (lf 121510733439179) (lf 1135037413930401964))) (node (node (node (lf 9961593105864873607174) (lf 141304358756543) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160357) (lf 138550948364346) (lf 128105521160357) (lf 128105521160357)) (lf 8338874188302428700867) (lf 123710025212121)) (node (node (lf 13745439023113) (lf 3227941) (lf 13745439023113) (lf 13745439023113)) (lf 12819243183) (lf 8560226109437932765320) (lf 61029808365639)) (node (node (lf 14832345237) (lf 3252619) (lf 14832345237) (lf 14832345237)) (lf 31339772715033) (lf 16040714439) (lf 495455339820105802)) (node (node (lf 1351717) (lf 11274616849) (lf 1351717) (lf 1351717)) (lf 69823216705567) (lf 53332555816989) (lf 69826438324303))))) (node (node (node (node (node (lf 286739) (lf 140203773485287) (lf 286739) (lf 286739)) (node (lf 10773348923200854310916) (lf 12483436602) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 96114251522628260181950494) (lf 68725718605853)) (node (node (lf 1433735) (lf 1153061708850118878) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123428) (lf 125357211287616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6778560579) (lf 141302345490641)) (node (node (lf 252215324504653832) (lf 3227943) (lf 252215324504653832) (lf 252215324504653832)) (lf 12819226791) (lf 58829979623499) (lf 495453140528414758)) (node (node (lf 4228128799) (lf 1089543) (lf 4228128799) (lf 4228128799)) (lf 4362543129) (lf 5436465225) (lf 495454789460115498))) (node (node (node (lf 1122437) (lf 7315726417) (lf 1122437) (lf 1122437)) (node (lf 30239724216359) (lf 16912621692) (lf 30239724216359) (lf 30239724216359)) (lf 140200551833759) (lf 1135030266232520908)) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 129205167038635) (lf 138553095848026) (lf 129205167038635) (lf 129205167038635)) (lf 4899528771) (lf 7181475939)) (node (node (lf 7969822190145161576596) (lf 3178813) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106114751766697) (lf 981897982156300482) (lf 131407143297191)) (node (node (lf 12819095703) (lf 14630469637) (lf 12819095703) (lf 12819095703)) (lf 34638710399019) (lf 119860928987282) (lf 7315742821))) (node (node (node (lf 79791760533807327459983364) (lf 16577781943) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059360931) (lf 102265856147496) (lf 100617059360931) (lf 100617059360931)) (lf 106115691389089) (lf 8523604059)) (node (node (lf 1946329107) (lf 3162383) (lf 1946329107) (lf 1946329107)) (node (lf 4094042157) (lf 139654889193596) (lf 4094042157) (lf 4094042157)) (lf 1035941177349128326) (lf 15772442819)) (node (node (lf 120407194837147) (lf 3342663) (lf 120407194837147) (lf 120407194837147)) (lf 12349374612) (lf 15906480331) (lf 7047274537)) (node (node (lf 123705863954589) (lf 1105937) (lf 123705863954589) (lf 123705863954589)) (lf 12752216218) (lf 123159866572952) (lf 110016824868412175078228012))) (node (node (node (lf 1679505) (lf 69826438225983) (lf 1679505) (lf 1679505)) (node (lf 3837174991453258285064) (lf 126456051843126) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 6644359235) (lf 1144036915530023070)) (node (node (lf 3691241495) (lf 3162395) (lf 3691241495) (lf 3691241495)) (lf 4228259887) (lf 128107132035271) (lf 130307497681061)) (node (node (lf 4093911069) (lf 3211615) (lf 4093911069) (lf 4093911069)) (lf 105015642742935) (lf 6375989319) (lf 128108541542568)) (node (node (lf 2886000675) (lf 15301927012) (lf 2886000675) (lf 2886000675)) (lf 35738356244511) (lf 122610245001371) (lf 8523735147)))) (node (node (node (node (lf 1204359) (lf 140203773485231) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 13422960712) (lf 11611185315) (lf 11611185315)) (lf 140200686117051) (lf 68725987057741)) (node (node (lf 1695919) (lf 1148553160883421374) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 139650862661696) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6778626117) (lf 141302345474257)) (node (node (lf 119307280507029) (lf 3195179) (lf 119307280507029) (lf 119307280507029)) (lf 1450033) (lf 12175328513094859710530) (lf 128108608643271)) (node (node (lf 6375596059) (lf 10200743941) (lf 6375596059) (lf 6375596059)) (lf 12416639145) (lf 6510223437) (lf 130307900334251))) (node (node (node (lf 1105927) (lf 60480388137008) (lf 1105927) (lf 1105927)) (node (lf 56628003266595) (lf 100065759117336) (lf 56628003266595) (lf 56628003266595)) (lf 9371806279240076607646) (lf 1135030266232406172)) (node (node (lf 3422740499) (lf 3326211) (lf 3422740499) (lf 3422740499)) (node (lf 129205167022243) (lf 128657893703776) (lf 129205167022243) (lf 129205167022243)) (lf 6912811079) (lf 6913024067)) (node (node (lf 1269787) (lf 3162431) (lf 1269787) (lf 1269787)) (lf 864788446778294416) (lf 5167996997) (lf 9076843046387410583718)) (node (node (lf 1318945) (lf 15301640197) (lf 1318945) (lf 1318945)) (lf 33539064422427) (lf 557076) (lf 68726792478821))) (node (node (node (lf 7379382255801213173892) (lf 8389492828) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6715398561535624495238) (lf 123156577386536) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 141300197695649) (lf 8523604047)) (node (node (lf 10268876947) (lf 3293455) (lf 10268876947) (lf 10268876947)) (lf 7315365933) (lf 40136939708425) (lf 59930162520133)) (node (node (lf 102815008776339) (lf 3293515) (lf 102815008776339) (lf 102815008776339)) (lf 30239992635415) (lf 14832738501) (lf 7047258153)) (node (node (lf 106113677893785) (lf 12214255623) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026797) (lf 423388948615217178) (lf 139104127639757))) (node (node (node (lf 918828892453732484) (lf 69826371108926) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 92919941079177) (lf 105565599039546) (lf 92919941079177) (lf 92919941079177)) (lf 13624713411) (lf 53332689952801)) (node (node (lf 100615985504407) (lf 3178785) (lf 100615985504407) (lf 100615985504407)) (lf 7449468971) (lf 114912455598217) (lf 130307497435301)) (node (node (lf 6241624093) (lf 3309923) (lf 6241624093) (lf 6241624093)) (lf 1107989974287310998) (lf 14027448519) (lf 61030211084387)) (node (node (lf 11208532131) (lf 15704580202) (lf 11208532131) (lf 11208532131)) (lf 69823350956087) (lf 999920078253801626) (lf 7449927759)))) (node (node (node (node (lf 1597587) (lf 1144045712696983726) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 15033573472) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117039) (lf 105181121531399715726917660)) (node (node (lf 270353) (lf 141304224555201) (lf 270353) (lf 270353)) (node (lf 58827831861283) (lf 126457259802696) (lf 58827831861283) (lf 58827831861283)) (lf 125907840311491) (lf 9445746397716005191888)) (node (node (lf 119307817394325) (lf 3211569) (lf 119307817394325) (lf 119307817394325)) (lf 35737416605737) (lf 129206509478091) (lf 131407277777063)) (node (node (lf 3468267126628559306774) (lf 12214255621) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 101717107875993) (lf 123709085573325) (lf 131407411765419))) (node (node (node (lf 581639) (lf 811059) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 119856968712216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356228145) (lf 69825498701915)) (node (node (lf 10403094675) (lf 3227913) (lf 10403094675) (lf 10403094675)) (node (lf 1053944578930204834) (lf 128658162139236) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 98531217785703672605851654) (lf 106993846205060452603936802)) (node (node (lf 32437673615379) (lf 3350935) (lf 32437673615379) (lf 32437673615379)) (lf 3959840803) (lf 6241787981) (lf 7047274597)) (node (node (lf 35736342732825) (lf 15704342533) (lf 35736342732825) (lf 35736342732825)) (lf 2287666513556575436826) (lf 770118) (lf 68726792478765))) (node (node (node (lf 630801) (lf 68726725247036) (lf 630801) (lf 630801)) (node (lf 8486322024707295297670) (lf 138549740404776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1153027620231053472) (lf 140202833862875)) (node (node (lf 1237015) (lf 3227925) (lf 1237015) (lf 1237015)) (lf 15906218155) (lf 468418346611163204) (lf 486445941139456068)) (node (node (lf 837756402579759250) (lf 3244369) (lf 837756402579759250) (lf 837756402579759250)) (lf 252231819058266134) (lf 1695823) (lf 860201)) (node (node (lf 7084274890716363292816) (lf 12885426183) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570860061) (lf 122610379350227) (lf 1135037413930598604))) (node (node (node (lf 385055) (lf 141304358953151) (lf 385055) (lf 385055)) (node (lf 97318121808009) (lf 125356808634426) (lf 97318121808009) (lf 97318121808009)) (lf 14161600707) (lf 436900847076114464)) (node (node (lf 819742003734659206) (lf 3293473) (lf 819742003734659206) (lf 819742003734659206)) (lf 4058562945784431853606) (lf 128107132035209) (lf 1062975421309026468)) (node (node (lf 14832345243) (lf 3211631) (lf 14832345243) (lf 14832345243)) (lf 35737953558569) (lf 14966972619) (lf 61030076801099)) (node (node (lf 15235080355) (lf 17046757502) (lf 15235080355) (lf 15235080355)) (lf 34638576148511) (lf 6510321755) (lf 69826438324327)))) (node (node (node (node (lf 73733) (lf 7449976913) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 15436226662) (lf 1368103) (lf 1368103)) (lf 140200551866551) (lf 139103053766861)) (node (node (lf 1319057) (lf 141304157438144) (lf 1319057) (lf 1319057)) (node (lf 102816082665643) (lf 123159932829786) (lf 102816082665643) (lf 102816082665643)) (lf 1026930679425286276) (lf 9445746397715736690848)) (node (node (lf 119309428072601) (lf 3309875) (lf 119309428072601) (lf 119309428072601)) (lf 91880723694654925561987088) (lf 120410416439491) (lf 131407143526599)) (node (node (lf 14966595743) (lf 12885426181) (lf 14966595743) (lf 14966595743)) (lf 106115288604825) (lf 1008921229322190992) (lf 1071986469458493610))) (node (node (node (lf 1630343) (lf 1859795) (lf 1630343) (lf 1630343)) (node (lf 127004935774371) (lf 128653061865496) (lf 127004935774371) (lf 127004935774371)) (lf 292768064666533920) (lf 6510338079)) (node (node (lf 14161240211) (lf 3244301) (lf 14161240211) (lf 14161240211)) (node (lf 3020251173) (lf 138553901154406) (lf 3020251173) (lf 3020251173)) (lf 127007486173379) (lf 15369789603)) (node (node (lf 10404368998033204142098) (lf 3342661) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1507492) (lf 7315628109) (lf 860263)) (node (node (lf 87045020344130017658339344) (lf 17046683653) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 270248416591036442) (lf 123709622395033) (lf 8389501005))) (node (node (node (lf 630829) (lf 17181941980) (lf 630829) (lf 630829)) (node (lf 31339370061861) (lf 109963377180726) (lf 31339370061861) (lf 31339370061861)) (lf 4765294659) (lf 140202699612367)) (node (node (lf 2080579607) (lf 3211543) (lf 2080579607) (lf 2080579607)) (lf 1062946280693907620) (lf 114912455614661) (lf 130307766132963)) (node (node (lf 1946378261) (lf 3244381) (lf 1946378261) (lf 1946378261)) (lf 105015777091735) (lf 7449747535) (lf 128108608659625)) (node (node (lf 1335331) (lf 14630838362) (lf 1335331) (lf 1335331)) (lf 11658900734477227884572) (lf 121510733439131) (lf 9298226494919463764140))) (node (node (node (lf 1302673) (lf 140204310388959) (lf 1302673) (lf 1302673)) (node (lf 128104447385737) (lf 139650460008506) (lf 128104447385737) (lf 128104447385737)) (lf 1613893) (lf 141302345490653)) (node (node (lf 31337759301653) (lf 3309861) (lf 31337759301653) (lf 31337759301653)) (lf 16040468655) (lf 8560262138234951729288) (lf 61029808365607)) (node (node (lf 990879889489084564) (lf 3187075) (lf 990879889489084564) (lf 990879889489084564)) (lf 3825655849) (lf 16040845519) (lf 495455339820105770)) (node (node (lf 55528088969251) (lf 11275477032) (lf 55528088969251) (lf 55528088969251)) (lf 69823216672815) (lf 6241869901) (lf 69826438324271))))) (node (node (node (node (node (lf 548883) (lf 131407411994831) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 12885426193) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405495) (lf 6510321741)) (node (node (lf 1695879) (lf 1153061708850118846) (lf 1695879) (lf 1695879)) (node (lf 8560081976655523119240) (lf 126456722931776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5167980613) (lf 123710025113761)) (node (node (lf 252219172996694024) (lf 3309863) (lf 252219172996694024) (lf 252219172996694024)) (lf 16040452263) (lf 58829979639883) (lf 468430992672604198)) (node (node (lf 6375612447) (lf 1187845) (lf 6375612447) (lf 6375612447)) (lf 3825541145) (lf 6510223439) (lf 131407546245323))) (node (node (node (lf 1220741) (lf 7315726385) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 17046683665) (lf 56628003282983) (lf 56628003282983)) (lf 7084410014100092207262) (lf 1008927827197264028)) (node (node (lf 1812111379) (lf 3227907) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 139652607492186) (lf 102816082649251) (lf 102816082649251)) (lf 56629748359235) (lf 6778806339)) (node (node (lf 7969822186296669536392) (lf 3195197) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 797232803100295312) (lf 1053955576194228418) (lf 9076870068535266394310)) (node (node (lf 14966579351) (lf 14630821978) (lf 14966579351) (lf 14966579351)) (lf 34638710399003) (lf 6241689621) (lf 8389501035))) (node (node (node (lf 79791760605864921497911300) (lf 139654554501302) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338427555) (lf 105564391079976) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744825) (lf 6376087583)) (node (node (lf 1946361877) (lf 3211535) (lf 1946361877) (lf 1946361877)) (lf 7315267629) (lf 1646665) (lf 15772442787)) (node (node (lf 102814874558611) (lf 3162443) (lf 102814874558611) (lf 102814874558611)) (lf 1499191) (lf 14027432133) (lf 57731273269289)) (node (node (lf 106113677910169) (lf 1187975) (lf 106113677910169) (lf 106113677910169)) (lf 104466155389082) (lf 1794139) (lf 139104127639781))) (node (node (node (lf 1417373) (lf 8523726942) (lf 1417373) (lf 1417373)) (node (lf 3837174995301750325256) (lf 128655075131446) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 6644392003) (lf 1843297)) (node (node (lf 84022336846697872777953286) (lf 3195163) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7449485359) (lf 128107668906183) (lf 130307766132933)) (node (node (lf 6241394717) (lf 3318163) (lf 6241394717) (lf 6241394717)) (lf 135802505322647) (lf 7449731143) (lf 128108541313192)) (node (node (lf 3422871587) (lf 15435874311) (lf 3422871587) (lf 3422871587)) (lf 69823350956091) (lf 120410684874907) (lf 7449960527)))) (node (node (node (node (lf 1335431) (lf 140203773452495) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 14630469649) (lf 125905692565667) (lf 125905692565667)) (lf 106115691372719) (lf 68725987057693)) (node (node (lf 927837191354318982) (lf 141304359002337) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 119860189937736) (lf 1400875) (lf 1400875)) (lf 97926681079912863791333380) (lf 141302345474209)) (node (node (lf 119309428007063) (lf 3244331) (lf 119309428007063) (lf 119309428007063)) (lf 35737416622121) (lf 12175328519692063703115) (lf 128108608643239)) (node (node (lf 4228112407) (lf 10201636888) (lf 4228112407) (lf 4228112407)) (lf 12416639129) (lf 6510223433) (lf 130307900137643))) (node (node (node (lf 73735) (lf 60480387940400) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 102264782405656) (lf 56628540137507) (lf 56628540137507)) (lf 1581121) (lf 1826911)) (node (node (lf 3422773267) (lf 3350935) (lf 3422773267) (lf 3422773267)) (node (lf 837765199746654370) (lf 138553498501216) (lf 837765199746654370) (lf 837765199746654370)) (lf 5302181955) (lf 6913024035)) (node (node (lf 17044376608787) (lf 3211583) (lf 17044376608787) (lf 17044376608787)) (lf 3959873587) (lf 6241755211) (lf 9076870068535266164902)) (node (node (lf 35736342749209) (lf 15301910628) (lf 35736342749209) (lf 35736342749209)) (lf 34638576115755) (lf 6174572564) (lf 59930565189709))) (node (node (node (lf 7379454313395251101828) (lf 8389492796) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486285992611741450374) (lf 125355600674856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 869299194036617376) (lf 8523603999)) (node (node (lf 10537312403) (lf 3326223) (lf 10537312403) (lf 10537312403)) (lf 3984766962290204688420) (lf 44535120453641) (lf 55531981545509)) (node (node (lf 120407194820755) (lf 3342667) (lf 120407194820755) (lf 120407194820755)) (lf 34638307581975) (lf 15906480325) (lf 7047258185)) (node (node (lf 123705863938201) (lf 12214919222) (lf 123705863938201) (lf 123705863938201)) (lf 35738222026781) (lf 51683221266458) (lf 139104127639725))) (node (node (node (lf 253969) (lf 69826371108926) (lf 253969) (lf 253969)) (node (lf 128104447402149) (lf 109963645616186) (lf 128104447402149) (lf 128104447402149)) (lf 14161584323) (lf 53332555735073)) (node (node (lf 100615985488019) (lf 3211553) (lf 100615985488019) (lf 100615985488019)) (lf 4228243495) (lf 128107668906181) (lf 1062977070778040516)) (node (node (lf 3394471143134332141588) (lf 3342691) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 1107986675685179542) (lf 14966989007) (lf 61030211084363)) (node (node (lf 11476967587) (lf 16912449543) (lf 11476967587) (lf 11476967587)) (lf 69823350956079) (lf 990912328639266970) (lf 7449927727)))) (node (node (node (node (lf 1597603) (lf 1076488969238724782) (lf 1597603) (lf 1597603)) (node (lf 15369314469) (lf 15301640209) (lf 15369314469) (lf 15369314469)) (lf 140200686117023) (lf 123709890977997)) (node (node (lf 401425) (lf 141304291885280) (lf 401425) (lf 401425)) (node (lf 10994520702001000833058) (lf 128656283091016) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907840344261) (lf 8302034753247350751392)) (node (node (lf 101715094446217) (lf 3309873) (lf 101715094446217) (lf 101715094446217)) (lf 3288703017) (lf 120410282221763) (lf 135805324288199)) (node (node (lf 10805829787) (lf 12214902838) (lf 10805829787) (lf 10805829787)) (lf 12953526441) (lf 123709085573321) (lf 129207851638955))) (node (node (node (lf 1122439) (lf 802866) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 123155503644696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738222010417) (lf 53332690034719)) (node (node (lf 14161191059) (lf 3326217) (lf 14161191059) (lf 14161191059)) (node (lf 1053944579064422562) (lf 138553766936676) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 113812943986883) (lf 15504023779)) (node (node (lf 50031738740763) (lf 3178821) (lf 50031738740763) (lf 50031738740763)) (lf 3959840787) (lf 7315529805) (lf 7047274597)) (node (node (lf 53328528777241) (lf 15704563818) (lf 53328528777241) (lf 53328528777241)) (lf 279256166205636650) (lf 770070) (lf 8389501029))) (node (node (node (lf 368645) (lf 141304224653533) (lf 368645) (lf 368645)) (node (lf 1384489) (lf 139649252048936) (lf 1384489) (lf 1384489)) (lf 9445602264933327044768) (lf 123710025195679)) (node (node (lf 30238247673875) (lf 3277077) (lf 30238247673875) (lf 30238247673875)) (lf 11879686309) (lf 468414498119122952) (lf 486445941139456036)) (node (node (lf 981871590655615122) (lf 3342673) (lf 981871590655615122) (lf 981871590655615122)) (lf 279253966913847318) (lf 5436465227) (lf 7047028777)) (node (node (lf 8264866511433774596240) (lf 12886007872) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723839311917) (lf 122610379350219) (lf 1135037413930598572))) (node (node (node (lf 647199) (lf 141304358887647) (lf 647199) (lf 647199)) (node (lf 128104984289445) (lf 126456320278586) (lf 128104984289445) (lf 128104984289445)) (lf 15235342531) (lf 53332622835744)) (node (node (lf 1253401) (lf 3178789) (lf 1253401) (lf 1253401)) (lf 11879702699) (lf 8560262142083443769540) (lf 1062977070777794724)) (node (node (lf 10805813397) (lf 3285391) (lf 10805813397) (lf 10805813397)) (lf 35737953558553) (lf 16040714443) (lf 61030076801067)) (node (node (lf 15235113123) (lf 10200743953) (lf 15235113123) (lf 15235113123)) (lf 69823216705591) (lf 53332555817037) (lf 61030076833871)))) (node (node (node (node (lf 172037) (lf 7449976881) (lf 172037) (lf 172037)) (node (lf 25841275035683) (lf 15704342545) (lf 25841275035683) (lf 25841275035683)) (lf 140200551866543) (lf 139103053766813)) (node (node (lf 1450129) (lf 3162371) (lf 1450129) (lf 1450129)) (node (lf 129204361732267) (lf 125358956118106) (lf 129204361732267) (lf 129204361732267)) (lf 1026932878448541828) (lf 9445746396616225063072)) (node (node (lf 119309428007049) (lf 3178809) (lf 119309428007049) (lf 119309428007049)) (lf 97318524526761) (lf 129206509461699) (lf 131407143526567)) (node (node (lf 10671579287) (lf 12885991488) (lf 10671579287) (lf 10671579287)) (lf 864792845495894168) (lf 1008921229322158224) (lf 1062978719843958954))) (node (node (node (lf 1122313) (lf 16510632146) (lf 1122313) (lf 1122313)) (node (lf 100617059377319) (lf 138548666662936) (lf 100617059377319) (lf 100617059377319)) (lf 292768064666468384) (lf 69825498701903)) (node (node (lf 945840594210685075) (lf 3260685) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 4094009387) (lf 139653412798566) (lf 4094009387) (lf 4094009387)) (lf 927851487757353094) (lf 15772475619)) (node (node (lf 10404369013426501156891) (lf 3162439) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1507476) (lf 14027432139) (lf 7047274569)) (node (node (lf 87046200935750735069642768) (lf 17046741118) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 279255615845777434) (lf 15034163400) (lf 8389500973))) (node (node (node (lf 9887797121271134814212) (lf 140754468831452) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786647049) (lf 119858981978166) (lf 26940786647049) (lf 26940786647049)) (lf 5033730115) (lf 140202699612319)) (node (node (lf 3691192343) (lf 3227927) (lf 3691192343) (lf 3691192343)) (lf 1433647) (lf 119310502125765) (lf 128108474425541)) (node (node (lf 4093878299) (lf 3277149) (lf 4093878299) (lf 4093878299)) (lf 135802505339063) (lf 5302214727) (lf 128108608430249)) (node (node (lf 2617548835) (lf 15033171975) (lf 2617548835) (lf 2617548835)) (lf 1564735) (lf 121510733373595) (lf 1135037413527748780))) (node (node (node (lf 1433745) (lf 140204310388927) (lf 1433745) (lf 1433745)) (node (lf 128105521225897) (lf 109964048269376) (lf 128105521225897) (lf 128105521225897)) (lf 4899512387) (lf 123710025212065)) (node (node (lf 18143619768329) (lf 3326245) (lf 18143619768329) (lf 18143619768329)) (lf 11745452199) (lf 8560262142083443769480) (lf 56631493189671)) (node (node (lf 1302559) (lf 3219847) (lf 1302559) (lf 1302559)) (lf 3825655833) (lf 8781650092566125297862) (lf 4058770143806306730026)) (node (node (lf 55528357404707) (lf 12214255633) (lf 55528357404707) (lf 55528357404707)) (lf 69823216672799) (lf 8389369947) (lf 69826438291535))))))
set_option maxRecDepth 524288 in
private def p2438095 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x32461978352991f163c4154c8d8b1e20ca645c7f50e09322624486d49697037c63b45c583f60cf451085c513fa08040fe87510f5e1a940fd89c3130e0244040806500c2262c63f89f9191217cc1a18b4b01a6121400a80a3016e02d40058527113e228445c805f0c0217bc5084c898f5e16a42d5848518bd321e2d58c8581820d0a641cc7f0679320619b883698ff046c1a14c7d8be6218263dc7a310c131e63d6884e98ef0f841a947af8d4a1ebc24686d498e703041a04c5f9386261c04880c3018e2bf22e2c5c51896288262ec37306ae0fb462f4c4b8d4a1e943a486d48b8b317450e81fb1442027c04d85c51402090c1c68282961f002c48188a392fe228a2e2cc4b0b8a2872097c1b901c604bc31e83eb032917160fd847d0b8a037c4fc839b18e522964528485161d31d60dc8b09961201ea639c09f01360a343af85be8b8b28542e289f90b6e18ec3188a2914220e6c420809f0136271c4c58283051a08f43878b0d107d1716050809b01ee17143af84fb18e3128c2dc4c4b8da628743528c710ebe312a57dc05f15f62402638c47d0142026c2458a0d0b7a13ec4fc8c6f894631b606f85b898d70b24161844298d3037c1aa4c5d94421a943d287e30e6a095c0fd89c3130e027c04d80910daa1c14381882b105a08740ef845d09921564161828306e6080c1cd838d11ee23e44fc8a011142229462e889f1166002c02380c30209319e3c2877d0a62142a632c7f517f9318e0d983eb088131861bc84591411317e1cb8a0898bb270c4c3809101ae036c5714c5b8fc2316610e870498af1e945ab4c5583f61e8c5ab4c538c76219a628c7a51881313e3af8726989b22e402f4c4b98822832624c28b04862802623ca15188b18244264c438ebe0e1c4fe4c418e9e30c261fc869187b0f7c1e14b0391422c0a61dc4ad0b6930e63d6884c986f1e8c4264c358826115a619c7a7109930c624586d4928f25f44a34c2f88da150424f4c2d872230ae121828a9853152c2a386ee984f0e441b54c25984a18843e88858984b2e5442d47dd8aa201b431187dc9847153424c4c218a9a127a60fcc1f14921d345494c1f8eae1d2c5274c1b90b61f4c60d4c1d8d6e1bca60dcb0b10b930660208108982f06640d284549617187c5854c1588262222609c39d03a604a2608c4bb0e4d303e4c389831022203c0474c0d84720a22605c4bd0e6230263f08868980f1e8c3774c058fc2219a601c6310ce53006251873097ff0fdc5d34bfd87da21a25fdc6a117f308743944bf78d7e1c9a5fac21d06dd2fce3d1882e97e318ec5f7c3ed10d52fb610b828897d70c6c13448cf919e26c25f4c07b08022f9e46589771261249e4bf892697cb0f9c4354be38d561cf45784be18d7220fa5efc8db12fa23b25d9c55b1765258e4be896297bb0c8c2274bd3804600743a98bd297ab008c00f8bd4919f2de44d648af80f622bc4674bdb8b1e19da5ecc6310b9d2f5e0a985f097ab18242d84bd38b1e136a5e8c15307952f3e3ff8866979b210c2098b8a97971fac5e4c6a30e052f1e2568bc58d461c1a5e1c40706d92f061218728977f10741e24bbd901e22125ddc80110d12ee61218b80976f0c140474bb58c7e19dc5d9c55d10cd2ec6197835091cb25f44724baf8c5e21aa5d6c1a908552eae435856910d12ea64bf88e6974f18ec4354ba58a2211ea5d1c3df10d52e863f88866973f19144354b9d8716114a5cdc73d17331aac3824b9787a221425cac7d300d92e4e31788669723008c00f85ac971f10341e24b8d8c6a21aa5c5c38b06d92e261788868970f148c2f84b8587be2e0e1c6836897030e341b74b7f8fd621a25bcc6a316f12df63b08b7b8f6e26b25bcc02300421b625bbc5f910a12dd6255870296e70bbc434490592f624125b8c7c710b52dbe25985b50ad21c0a5b6c4a30b692dae010801d04d12da6464894392f6250a5b3c6ab106d2d963fa886896c7190c5b0c4b30b692d7e1c5845896bb224442d491191d625dc4884b5b8d5a20da5acc48b0db12d5e35186d696ab0b8414b4b538de61bc42a78498968715ec5a14b51902215ec0474b4f855a1e825a6c6a50f4a1df25a5c5ad0db22d260608b4783f60d0a5a2c6a50f5a1dea5a1c309011d2d063618018967f151416a806c967b08740fc4b3b854e0f2a59cc7e315552cde2a285ee966b16dc51b80df14c12cce14e83c6966316a4251847d08f52cbe3d286d4965b03940718ae296571e94594c7e310552c9e06085aa964b07ec37a4b23878a06a42f54b2182a617aa58fc40b07892c76251857e9637121436a4b1981be0d4a58bc22906a12c562a8879896272104588c6bf107d2c3e451800a961b168c2d08018961718740364b09918e2c1e02f88bb914a22ea582c7e30e092c0e44f800a96031b14291879e95ff1b14363801895fb002c02f889f15f725f445c4af98e921b5a579caf311892bde579890a95eb251c579c97d12a12bc6256870295df1f3c3e6806c95db148432e85e895d70fdc4344ae989162a42573c4b715cb147423d4ae3845e08c4570c00b15bf01ec451897f118d2b76463807a95b70cbc41b4ad988e211b43cc4ad7872a04a256ac2430e592b4e10b86f2959b2b2c566821715a3296c567c38314852b36565837d06f2085c5234acb86e60cf2564c7490e7a2aca563c027016a05cc0aa807d00d9) (ReplayFast.packedGroup 6 0x20141ef8cc301be31fc4fc87530b7a2832661c06300ca16e41ab84a3043a216c1a187d90dd21b943964c7f944211f406089c3013a026c048898701aa037c05289f90b7a0484506848b08fe286435b8c7f106e0d44359800b114e25ec464807b05c6089441689fd0f461d743774c7f80fe018c197883f140a330c63f83c904220ac2681c8b90e7a348c1ef888b0fc2340c2d98d25869e1c22681c9c30122261c2dc84ad096228342de89f901862b8c6814d23938602444c38d230b720d5c1a984b106662b8a691c9c30122261c2d980df13f216f4506847f165a1c1c41a83509a430d4c596835099b3232403d48e7895a16e2463ca11138602442f98cd91452172c2e7886710d616d42db82f30ace063c23180ab00f6231c4bf88e7129216ac2d4815d0a5a04ec286877587621dd441b467b870a0dfc504867b14013366650806100ca3364315868b06e6027404d85f31172280467c8a09070a27e42d585b7018203540904cd999421a2c26585f30b6a34842d585a908fa33642de8a0d0ea612b42648a1d108222143f08cf11055336606085b70b6a128c050809b13f2170c65d8cd901f213ec5008a09108622241ef84410686331c13d831b13f9348603080650c55347e359883695bf002c1128ade9a3b18c465d4d1b8fea219a68cc3f710d5345e0dd867898930e1c62489fc969f224460a4b0d813e02741ef83e108ae282257fc6310b6d1e5e03280610c5628945a0887910ea2c3441e84cb0be6271c4c58c3314422bfc0a985f10f2e0f22586ca250be6271c4c5883f0bb62c345a78d0a9a2b0194030862c9a2700540a98c96996313e45064b418be6028404d808100fe271c0318793107221041e18a1d0e7a2d0451082b10fc61aac00b81ef098a30cc512885717c616a4506847d0dea13e450c85c519612d063c983c5107221c41e18b410bbe1e6442b8a250f4634462f9884c9a1f0cfc1a18217073d2d062f9808100fe01f4032806300c2055c0098015056214943cc87a310ae21345124793899601fc03e806300c222341e183c51682055c66180130f2620fa5a0c5dd02a62d0441f4d0d88fa16a2685cc33144134263db86d49683020403f89c713162d0457f88169a0f085c50c47938f260ac2682c1fb0dad30b64fe8c2d1439340e1aa8d01906a1c1267fca1919fb1edc4264cfb87a2281267cc09f013a224461a4cf78fc633d6355870299e71b1c5a74cf18f46216a677c44107be1f844434ced842e1d9a219c4330ce533ae364883e99d311f427c4ce7842e0a32672c6c5107d338e3d186d496d32da403d4cdd8fd6219a666c2290e09332e2c786709953172c41b88670a061a843ba87e10f322882630c7eb0fca28745108b318d7e1e6245cc09f013a0dcc630467b813e02745af44cb8c5e020403e84cb1452198c332867b0bb2332c504886b11430f7c1f3889f878a2812265c06500c2132c31686550c55132e265862f0be6020403e89c71316337450a8661199a175c2ec88b91072170459885b70b560354060889f017e077400c489f81ee270c4c385b70b6a16a42d580a508ba002c44f88a111a2032462bc1630ce52cc659885b49173132c41f86a100fa020466e86610bb2333431785f3013e02744e3898b117222446718c570d761af400c85c11952046c08780be98af18bc66e8a1d1876283462b8891199a027c04e85c10eca0e7422c46c9802600543644ce3907e2c4c35b8ce19932286245cc8b9107d315e050809b18ae337e23b847109f5315e050809b0102271c032898b098a127c27d48b9942a16fc50480a10136271c4c585b70b6a16ac2d486710ce6035405284a3018211f422e8533037202fc27d8aff0e6628845a08a1d1172006435d8a190b8a315a45cca211386261c04881dd0d7a002c50c889f0b8a22845ab88b90f62017a5a0c9c713161b045a04cdd899618bc2f980a1013a026c33d85d50b6a16ac2d484a3018211f409184f913f2283465d84ad0916280450e8a191086336e35b883e99af04a44fc4ccb99ae175431785f3199627e466cc09f013a32ec5af8a00999b175431785f3010201f450a8663199a282466589f919762f345004ccb813a026c6654ccd813a026c6664cd78baa18bc2f9809d0136020403e806500c219f450a86630c5a22445048ccd999a33560dd867299a708a4668c31b04cd333e25184f88bab035431785b6899718bc2f9808100fa019403085d50c561994313888f0cf632fc04e809b099633364fc8ccb964e048a265c83b19920dcc31780a1013616a42d5847d01820d0c0fd8ccb0b6e16d406f80fb0946280427c8371071a283410e89fd09960992665c85b0c5e220c41e883b0142026c032898b0b6e16d406f84a314020d6c3988a1d095a283427c84ff0dce11bc24f4cc98b56331e060833e998b1a946284cc380fa018405e8156998301f44e380bb01e132fe06a85b6997b027404d807d138e048c095835d017603d265dc0df0b6d32e618d882c996f122c2d44cb58fca219a659c6a519631e9436b4caf8e9e2d62654c457081a104c6548a04995b11f42d64c49813e026c1b9837f1891326664c85c5144232ae3528af899532b6c5004ca784921cc2652c2490e59328e2fa85aa994301940308626993f186442e4c9d83762f6a64dc0f70b8132663d28a20992f149c2f84c958be616aa649c7f50e05)) (q (ReplayFast.packedGroup 6 0x8c247459181321642022c01d0089010e00e8042808f007402340c9803e0322015c02b18452d3e4218b4e984300ac610459f8142167a262c03d098912fe01e84be898300f426044c3807a130a24ec02b0939013e01b804e8b3b02842ce459b8142166a069c02701a50c9e04f83268657027c195432d813e0cb20eac09d03a9076e04e81da809700dc025404d806e01325aac2bb16a9075e04e81d6968700f45a140f1807203c2079c03901e5094e01d8252849b00ec12640f5807203d224cc02b09310ca604f832883b302740ec42518076094212ac03b04a9093e01d824e893f00ac24f449b8056126a250c02b0941086e014821a9b5702746d54d678a82359a617c02b185d385e06f8357043a31c43974e158412084c1584e13906a0cc410186d69c2301240944e0f8fca21a2706c5210bd1382e2c984f89c1314843cc4e078a421afc40387989c0b0f7c5d34e038a4215fa700c3971b5d37fe1fe88689bfb18ec65a4dfb809204aa6fcc7890de137de32288669beb1e3c2f74df382a20f126f8c7c90f3215043774def83460f126f6c7a3105937ae15283c2918b231403d4de98a2a1e626f3c2d50561379632c888a99eb12b467a4de385e60bc41a84de187fe377e320886a9bbb18ec33b48c180be259c4604ddb8c8a16d26ecc7a7109d2f9e5f3807a9147228c0054dd78be617a26eac5f9186522ee18e805f1176245249dc97b1275374e17282e306a1374615583c29b9f1f844164dcd8fd6314a6e5c953127325fc49c4dc9816e20fa6e3c04902413716416855d1065370e0f983c29b830ac41e14dbf900a22326dec7e1111936ee3f08b928d131a242274db9845e1abc3824db78fda1fbc03d8be7080536d62a287da95e72bcc03d4db3855a0f0a6d8c4930ddd36be10b833c9b5b17e467e4dab832e05c40eb4da9851e2d326d3c7b7109d36962fc884c9b47125c3774da181aa0da26cfc7a310651f5e3d1879a8fab1f5403587d69b3b02f4675493f92fa24fa6cdc6a30fd61c126ccc24306d5365e3a68cb89b2b0cbc1fb83b89b272bac4348d9187ce296a6c7c24906e1363603480670fb12f064228bc09b1712b42dd4d8981be16ea6c3c60f10a205943394d8587fe360e327886a994b1b0c4228ca49b031884311806c9aff17d431a8cd484f309ec13c85009afb18e433b8d7b8ab216d26bcc41101da0db26bbca7907a22a225a9cb5300561bca618c6a3186135d61978d7387c20d426b8c48b151d35be10586f0976f00ec5db4d6d884a22226b5c5eb0bda11e42934d698d461a9455d48c592fa23126b3c46d0a4d35964468885081a22726b1ccf9144a28646adc5f319f925ce4be897299f328646ad8749099619ec30c8a15143a028404d85f30b5233e423e848b13f2170450684f90a02128c38987170ebe16ac2dc85b513fa03e406f80fd0c7628045148b4f111a2824681c3df1aa133e650e867b0c322854050809d013617cc2d4847d0916121450685ab018233e431d8a291a0613e40918d618946358267cc0f71386261c2da85b70ce219cc052855902c612d467c89409a0719ec26588411a061afc402888510ae1e642ed883e9ab719ec30c8a151432132c4e18091130e17cc39b86a31ab6170407b8d630b5212142d5870316de1c1c2dc85b505e22cb4052863d11c301ec07388cb12ee23826b1c5f30cf6186450a84cb1ab617042df84a30b52026c050847d09f616ac06086f90eca357e1cd833e99f325fc46980c8917322441b988b919f228026adca191ab6357c5144d6181aa16e26afc6a30e6e1be44e180a10136024403e8061138e261c04085a908fa122c2428cb1141a13e45b787070b72131410e80d5165a00542d08473140217c442181551abb10741b84d5b8c7616a423e8cb10b6935663d18d57863620ca658c0a10136128c2568cb09aab1cd436a4d53900a22126a8c31b0881353e35587f51999353635c86ee992f005405c8c969a97085c37a4d4987be11526a3c7eb0fca287435f8a20961b0fdc58683e1145222445044d45904611026a1c48b09a9350635187b7186134fe1ce844e9a7b122c50c4d359a6a287269dc44f1a730f7c4344d2387be110244fc7e3144119ee26580a1013a018403285f3142219ec313862b0d3a348c42b889e9a6f28743fa8a2098c31f846304d358fd61c0a699c04104c9339e1cb8ce689af010426b4d3194122e5c5024d2f8dc220fa44fca290c8a227a696c4a3195318c42da489f9952173c435812d07be0ec444f4d2b895a34a62c784d49a47223c34e4ced8c62332a661c63510cd328635b82170eba1bca63fc3e710d123263778ced0de9231e4028a210b8a1d2c65945a58026005c2d2467b9422328434584cb00c201942f988c70c8a190c3238a290c5631fc5008843110a22245a783df083a282446483730cf60e0c4fc89fd0b7a28342d585a90182122c68383409193281450487e1138602444c385ab0b5211f46618a1d0e7a348c50c86a309161234242883719021c1450683350b7a002c4fc88a718be25ec1e688c908760b8c03d4d2380fe02045b8881699871f844028cc31a06286469189fd1a4f0c6c678882c9a47027c04d875d04860e341454d0394421e942e286a50dad330e39987490eaa28644fe8217183931fe50886451452191c32188b90b5616a40608d03143a210444288890fc2) (ReplayFast.packedGroup 6 0x64c31c8adc9e0f1a8c39d86d89e0b003c4b548db91b6039a781c0a50b6d3c065838f0115b9160e2c186769e0318fc7638bb30c1a393c33b47738ee60a6277fc0ab0b6d3bf611b82609df71ddc14c4ef98c9a2e8277bc64d179d3b1e31f8ec69ddf23147778adc9deb031c0844ef3918a2b7474b85ab0b5212342428c4d018a228a778c8c515ba3a5c2d580c701863bbe626848111453bb648e8adc9dd7159c2da48a59dd220dc36c833511493ba635486a711453b9e2d585390b593b963f28aac9dc71ae43784ee1918a2b7466c88a7189a3a5c2404edf83e60aba76ec8a7031223a409e4edb8be6343276cca8d07c229aa76bc63b0b6d3b5624585ac9da7024c04b82689da30b9c17882609d9f118441b4ecd918a2b746268e97091a16c2240c4810b513b2e2d486a11d9311f437a4ec7976619c2762c48b0db53b0e3f58a86922304f448882989d831f9455a4ebf8fca2a2275ec61f10b93aee416882b062238da75cc6c705461e6a75bc1b308793ad60ce84549d670044006803a9d6301041334eaf8efa14c43c24ead8d721f2c37a4eab8082136a754c7b90b1a20aa753ccb514413a9642e861f1cb93a8e3568ea18d5e2b8274fc7fd10d13a763f28aea9d371fac5554e99861a20c274bc60b0c0e2c1a74ac7eb15d5162630385889d270fec4354e918b1e1f944154e8f9436279c5844e8d8d6220da745c22704462b82744c8c5126d3a1e2fb85898b1219c2742c1fb0de13a0e18d843a9d0309a413381df046d39fe49f893693370c6c4cd4e7d8b1e2a5a73dc947189939e624780c911b224f273bc3f7162d39d61fb83529ce715ec25f4e718eaa39be18d8c8c9cdb1eac5834e6b862220c2734c3fb07f22c22733c8a911ad394e10083cd062a0a447294e6587ce2e9a731c13915f939862c784d89cbf026404a86769cbb2bbc42d4e5b955218c454f4a1194220044006800f12b53966247800b1279395e35186a5154220145514e459c8a04ea72ac8a711d1056e0c180ab02b604ea729c7b1059d394635186a91c952f7e0c18133027206f45ef80e69c9f06f4726c8ad11e5392e01a855f096a002c4a24e498c0e12342d44e47914e252a722cba915b9390e46980c89c8324742864e3f9c7e18ec3228a9c9c7f2ac43188aa69c7b0a7c3ce4e3b8ade15e427f4e3987c20f4421d4e378b1a161c5844e359c6a290c1c38a2c9c6b0dfc1be8a2a9c67299c3d68a629c630e1c02082689c5f2ac42fc8aa69c5b06740eb4e2b86060c1c0fc4e29848e1cc2713c08d0aea1e844cf82ae9c4b069c079459f8ade167a645c6ab191527b66c889ec9c470f9c1fb8a5a9b2321ac68c8d9096732ce456187ad1571388668c8e1f996a299a6c7cac3157e30963f1877a9797068c0aa4b399586279455c49f59ad227c63d686d493db29b45f78a5893d325f44b689e58d4a1b524f0c57d10362776044866293b71b1c41f49d7810e020c33149d3834e03c24e7c6c10e4d272e59c8aac809f026c02749c98f4e1edc55a49c7946a037c52f49c5864e0b64168879a937f256c2fc898293771ca439884e70ed126de0348154936700f401d8730935f1a8c41b49ab8f32267c3ef49a787c20dd421d49a38a4611ea4cfc79905aa1e824cdc1bb0702110a4cbc32f07c20dd458b499384022d5a4c7c8951849262e39a8bca8033267c00c4989932e27224c2c9bb138d260e4d589c492ff26fc4c1497d936e25fa4bdc9a312f925de4c7897a92df26cc4bb496d935e25ba4b5c99312d9259e4cd896a92b7269c4b3494d908a363a49ac4070789023e4c5895a806f26244a64025804a00da016c9850059006e00d8934809f0094027404b804a012a026c0250099011604980448087024c02140478126011a022c02f0089010e0178042808f00bc02340118022023a007c00f011d0036006808e8033275c00c49c9939e00624e3c9f1003127164f08018930727d400c497f93da00624bec9db003125ee4e4801892ef27a400c496f93ca00624b6c9cb003125ae4e9801892cf277400c495b938e00624a6c9c50031021604280188107020c00c403d807a006201dc03b003100de01b8018805b00b400c493593060062043c087003100e601c801880bf24d402f400b926a002a48cc935123123fe49a88fe91c724d44714909926a242245bc935116d236649a88d880f7259c03d48ab92ce22aa4a4c967129923d64b388f4917f25dc45f48ad92ee22b2454c977115123364bd88cc867325ec19c48a792f6229a47dc97b11f5237e4bd88de91ab25ec46a48b592f622d2496c97f12b524764bf8948921b25fc48648f992fe23e2469c97f11a5246e4be892c921725f4485490192fa240246dc97d11b51ad64b786b4919b25ac35a48cb92da1ad219cc91b0671230e48e833880f7233403d48bf919601ea02fc8c300bd22f645e805e915b22fc02f400b915a002a455c8ab001522a6454800a914f229c0054e1786fe385a70ec6a5106d36de3f58db698631ce46184b2d80622cb2571c03315c5325e2d18c969a831cfc6a04d138b46344a6f8c6b91be1386e3f18be29b371cd46cd4d99908a366270cc3931af1308e4228cda96a300f45a841bd812a06f20e0c095038106fe04a81be863b025c18e420580420812101c0210405039e01880e6846b00cc11a4233806608ca11bc033046d12d601a84b4891f))) (q (q (ReplayFast.packedGroup 6 0x32a287ec5b9043a43ee06a837097cf2f9c20250f981ba43e20cac13707ca065287cc6470b6d43de18a820104c1096e083825b088143d639d84ad0916135a0b7c133036a031c0b750f387b2181442850f18c9621aa84ac24f060e4252877c5ff0b5143b644b8452a1d7104407850e98b0213ea873c0d517e9439632285b6a1c70c4c7a550e181aa0f7c1b650df883a221a86ec3f1161130564218c14a1b718242d450d98bd2435e2be8798a1ab202c32e888ca1a706140c3886aa1a30bec19450cf88fe16b2866c41d1119432e1b890c9872603c2863c305049d43166b08370a1870e4c0e9844ea183067c07850bf87160d0285ec1cb0d2d42ee1c68340a173240c11950b785de42da57dcafb046542de171843aa16b0e341b54f1d8d723c72859c333106d42c623f8afca15f182442850ad890a16a2855c48d0daa42a629e85a8a14f17fc42850a58bfe16aa851c31b2143163c418509f883e0f0a84ec2c30875426e3188676a13318d45f7509785560f2a84ac2ff0f35424e4828234a1230fb4604508f8556107c1e5508d81ca0d4a845c64d095216d2844c3ed1631421e1f68b7e8b0718e42c150858f6e2152841c7e5169942061268730a0ff1eb44f4507d8b661c223fdc7fb118941ee5d98590a0f315cc398507787fe0d4c0c8886aa0eb029c09d5073891214d426a50718c6a21ac2e783df025a0f12494c8ad125141be3e086111099158e2b1906d88be142a835c6af106d41a641d8884a0cf03942db5065865e0d52831c60919f94186456892907b500a63508836804f009c0148342a0bf0bf4193505d8ebe25ea82dc62f1119377e1fd8ddea0b3374c4185057912a327a82ac44102ca10ea829c88f110941462f98cb6a09f156c6bd504d8a66412e29a85a8a093410c21e904782ce41160b185aaa08705b4820c1690b5540fe0728f4aa07b18c4338503b8fe218fc4335039890a2b8281bc1b90c1619ca81ac3131bc620b2819c0df020540c611f840f06d140be07180b0a05b2c1c0c88adca0570ff46f18868a0530aac3cd502787da0d42812c2211761408e36785aca043213480fc8370d9a16a280ec6d30b61406e2df8126a03306a40d183c6a02f1aac56d50158d4e1aa4581501386360982808c7eb1059403e18d89a6a01b12b467b500b8256049c0cc81d88adb13f42b68500a01312342428afca00f068421350058f860f5c42a50038f961f24036500184521ab41aa80e3114d1d1e3a387069fff12c42598ae09ffb18bc2da4ffb88d613126c4c6391b113fe60cb869685d30ba40f282969fef0f141e483011bcd3fd610b86f09fe70c6c3aa88309fe31d344f24fef87b206d42214fed86a63f4c1f588c49fd7213c42683d907ae14d47c74fe9883a0f0a7f3ca15001e00344c14fe58f86213a7f0c6a30e6a1fac7f087029fc700d47f24fe18fd6219c2b28fe3006a21a47f081930e6a1a8c3db8f9f105623144a886d50aca14cc31d85909fcb2c1c7eb4fe38fd61cd435187b71056132436a4fe185de366a7efc83706a60d4435680d701b62b8a7eec39906793f6e407888c9fb31b04361897c9faf15947eac19315b93f4e1a982ef06a93f4625285b89f9f1d8402484fc960b1aac5824fcd8dd21bac2a94fcb801e004401c4fc98132024c26d8a0a9f8f19244334fc58c8a2a927e1c1d308a53f060f082bd05313efe25a85b89f7b1d245274fbb8f6e20ca7dcc7b710553ede2c5882a9f6b180c3028e689f670c4c21d4fb19f2e2b72452c0d711493ebe2398573097d3eb6311885c9f571a6434f856f0b353ea64338cb50fd62aea797cf2f0f353e9e4a885909f4b21743118e5c9f4711f47d0c0c10b593e7e04c809710613e761fc8f9b8fe621a25cac7d117293e6624384d49f2f3ba441b4f959f2a027405084cb0d3d324e3558c929f2b0274050869c9f2700d401885b89f2322c40224f8f8b223e3602f89569f17072c22a4f89890e3e1e2fe85a88faf1f5c4194f859eee3dfc6268f838c1a3e063de884c9eff183c7bec3d510a13dee3df8f79862e20ca7bbc3d31eeb1efc4274f7385ce0bc41334f7187a6213a7b7c7b5109d3db619b83b89ed70e040dd84409ed31abc11187049ecf11b42a0849a9ecb12b426a4f63916a22f27b0c3e307ca2b827afc671030e19e27aec58d0a7620aa7adc1fb1d913b2e765883695b32b6424c4f598d62229a7abc4a50b693d5635b87669ea71a8c55f4f5185ca099a792cf25037d1dce0f587729e9f16444174f4d862e1efc4164f4b813238da7a4c127025205dc0ec4f4788ca12d27a2c7991e87215c2f4456d8ada16727a0c4a308f53cfe05383be9e7b2f2c2f74f299e5217a279dc58d0ce13ce62d1883e9e6f242c14c4f2d8bf63cb2726c6730ce2060c0de858d1c993cd62c78ccb02ce19da799c4a508d13cc62c587a910553cbe14783b69e5b04cc2e74f2b8a1a174a600c21d18013ca60d185ee9e4f06f4792c8bf11e53c8e33b85350ce53986125873097ef2acc55a884517ed276601a802f1cc22762790c22917613c7e3e388609e3b1f1c37a4f1b851e1e6a78cc099012a19e278bc3d3109e0b041db4e6b8fe639aa78ac3fb07f22b72789c7c3132539d61978e749e2321ac1fc83fb10a221343388ec707a614dc58449c18a1a253c02f89c100153c3e0c480ab02793c3602081069e17063c0c281069e13) (ReplayFast.packedGroup 6 0x45764488811082a221a8adca01001e00340088988a2b31aec35e8988a2af2144335843ca2ab21a45d590d305ce2b728a9ca8b14f635cc53451518046008436d514f908a1ca439384b9049200f28a6d0b30662229a4e9c0bb13a525de4fc800f002200344bb51258b1a181c892514b90760dac1b781a501e145263658cf910c1451e18c8b08a28b11742da4fcb9086276a013c0271f952e560138b94a007009c8014e5d804e3972752c0271d493ace0138eb2810b009c04249d7804e275a041c027010500e60138038810f009c043403b804e00ea01ec027007926ce01389b29b03009c6c047dd804e1f7260dc0271835263e013898e9617009c5854b3f804e2cfa036c02700d92bbe0138aeea2871d7c50e514182ea0f1a89fce1b12f944ee70e897ca26315042924c3f8f6e2d5a3bac027007600e43ba8891112a25fc4c1913b226230fa89ec2d3055d44ce0139132987f1dd44488895131225fc61f896717fe260a61fd13b0eea22444bf889513060cf419f80270106023c61f886102f6381401383c50786055c1698b0a987f2b1c61f87e512f944ee0138775112a260c448897f010a0e641c5844713122ffc4b3913b078621845638de6a277009c1e28083011e44d40ba815707862c2c1698342a26b05ec0694775804e02143ba9135072e0c9c16c885aa26b009c3ba8085011e217442d8ac705b21544193806d0fb205ec10b83448eeb217401387750be6023c89a8e5d10b62e542a887d905b640fe59383448eeb009c04791351cba25f481f838b1312216c5ca877512da25fc2068967226f0cbc70e5135804e40fc1ef808f005a00dc00d8067226a11641b9839707320e2c4b589771312217442d85f31b021dd4563898312fe25f420685ab12ce030c1978bb106a63a34112822101b603e445386730cf2156c66c503f88a211541cc903f226b05e442e503f804e020c0428087011e39740eb885b172a25b481f897f10ba19fc4458889225f210440b505d82ee11527eac55b1fa940fe4be87e50f4600b401b801b0d4a1d2465a8869032620ac5d986d70daa1dec5a6882d03c2117c175807b15ba244c4518c8116a91dd60138ac712fa023c3ba8b9512da1a943f28b4d10d230fc4b38ecd875e20da3bac5f3158e25f4311861f02ea260c4ad8ff70c6a259c2e785cb10d61dd44334ac7804e1e8c04787c70f9e2bbc563897f20ba44bc00c8d81161605ec4c1895b067e0d0c6bf821b073625da563c0270f8e023c57787cf0f4640fc42e8ecd003244dc563503f804e023c577817b067e0dcc563c0270f8e25b40478aef0f9a1f3c01e8025010e2b1c2f98d8102f6127c2ce833f0686086c13d85a909f6122c4bd4ac7804e1f1c4b68749011e2bbc0ac87cf0f4600b401b801b10ba3b344478019130644d44c48ac7105620b46cb8ea90b0e0c4c18c8c4d118240fc47e8e131fd944d6013803b0072210c5c0837106de25ac1ef838f06363dac4bb512f804e00ec01e897f226a262489787e10fd625bc89cc6bf108a1cc289bc373070a0cfc0688976a25f009c4bf87a30f8e1f3c0478aef10ba3b348978018a26b009c4bf87a30f8e1f3c0478aef10ba3b3400c8ac717f93b36448905c958f009c3e3896d011e2bbc3d18ecd12fe0fb45634ecd804e0de43f0885d0e92056401d803d005a00dc00d888f130644ac4b78b570fda07ec1a180c101a225dc0dd8c6b0fde040c06d8ecca2571afc893c8410e612b1e01387c7085e1f841a387cd0f9e00ec01e897f0fd625bc35f87310e5620ec5cf912b224e256c4bd89ed0ebe18bc10d85eb158e0d0a899c7e10fd626cc4b7503f8e920564016801b105620b418c903ea0bb25fc013808f1f4a260c01d803920ba26241c591319c0a0da282ec96d0e92023c7d2898320ba2ffc4b3505da0ba0e5c10d834302f605cc42e844707894176013896d0076009419f833d02f605cc0fd821b10ba0f1436d8b570892122c4b7905d05153e960138fa4a25f009c0478c7f12ce30fc3e387cf15de44bc4368b9f0c5e256c0a583c90f1e2c2c2f6512f804e00ec01c83df07da0f144c4817306d20d0c1c6821a987f009c0428de7187d44ae013897f003200ec01e8085010e44ac4b687c712fa206470d87e510d225bc1f686b70e6221144c4512b804e1d4c263897f003200ec01e802d006e1b2c895896707ce31fc7ce886b17562e7c3f087eb0fca18bc327895b12de25f403d86bf0e621cac483883b108a1da42f5898904ae04b4197837917620efc896c1e5046944ae013897f00321e8c047802d006e006c1d09127105620b42c5858506260c64894807b15ba244c583815915de25f43528b4d0dae07845aa51298c9e0fc44365127804e25fc00c8083007600f4042808f0fc21fac3f2896f12fa1afc3988aef108a262421583ed078a2e7c0a5895aa24b18ec3385123911e2162890cb6f223f12c488ec50f08d1446e2dc85650b6d44565ab89932229446606e85b7030e040a7d2c8951f49442636b820103fa4424419825f021204140b380d915f9442688c81670206042406c825f114e20b44aa9108a233017c45e8957114e164406c85590b71445e100911583fa2bf2889c391080e3662888c413221f0e441b450298d7e2024814510d900a221a885c31b088544262ae8590a20f182433c51058f86440e1eb884ea203191465a50ff895a)) (q (ReplayFast.packedGroup 6 0x373c1b988410876269c1ef8a050f2632f23cbc347144a34546e783471746461c4fe837301fa28a4050809d00fe01f40408f95063638e450287970d2e19548538a109a2b289468a8a149b9f461c4fe875501fa28a41a39187231e28544fe919f140a464c6e78a251a2b345404e809b00fe01f404086090b56030409180d501ea16dc57f80bb017218bc8d0c5eb1421373e07e8a29108232f442d84cb06361e8c6e78884a33f0d1c5d1837301fa28a48c3918f142a27f404e809b065e0f441f08353144a035409180c1192a32f28c9cba301fa28a4217918f142a27f43cb8cbd113946463d18c44997b028404d806510c20c6c3d18c8d141a13fc28084b9093e11f43768b419f420d0a3cbc8411ac61adc3cb883f1682215c65e833b0de1463e050809d1f2a223c51283d1140a463c3cb8696a31f3e5404e809b00fa018443d8655078a055c06680b90245461e1a3839b1745335e50a888f1f292e8e04e809b00fa46625b9c09f0136090c1ca828a81fb0b9450680fd1eae463c8cf8c9481fb1294399919101aa2dcc50e80fd0eba27f466b918705ca28348c98ba3233f461c500886300fe01f404086450c76463c5088a151f2a186444c919d8716331a8c9d19d094a1ccc8c880d516e6287407e875d13fa335c8c382e5141a2e8e8cf8905143a280442280d51386261c8c989f901b2010445391a31d020c6c5048ba31715467e1728a0d16e6287425280fd17421ccc8c880d50eba27f466b91871402270c04891a1233e464c4fc80dd008233648d1c311043e099a8d0c0d51386027404d809101b203844fc8cd902521fcc1c9886d07de28228cfd19101aa2dcc50e84a501fa1d744fe8cd71386261c45188dd233d335e04e809b19ad467e1728a0d16e6287425280fd1742461c3ae89fd0e6646444e18091233e03740208cd90fe60c4443682ef04cd467e50080d5013a026c4fc80e70252063c0c183931aa228228c3cb73143a129407e875d13fa464406a82e5141a270c04e809b0122261c06f80e501c627e40949187233e3d5c5d0918b15c1467e8c880d50136027406f89f9024603048cecc95231d461e1be9186a3170ff43f9886ca30f0cc4110902707322822845c3fd0fe60c4411282f49f2f038c1a58f9681fb2dcc50e84a50e6628646b1918f05ca28348c880d5013a026c245908b0b5216b4060816b024627e407e80df01ba03ec50084db0a6a21144e18091130e21ac43383df05e60dc45c58add043a090c5048b0721ee27f2252cb73143a129435f86b71442358c8c78cb4894b0b945068b73143a464406a9187231628646b1874f231e12928cbc39d0251129606a89c3013a026c0488987091616d42d485ad09461294060816b1e06048c4fc80df01f6280426d88450a6a1cb410e824313fa445c132518b85ca28345b98a1d2322270c048807f130e465c512918b231e21ac43383df031e1f84179919d0f46213c426816d0c22422c2da8add09462c1c395872707a60f5c4228a051412370c700824ca33b463c65a8a2100ca2b64377518ba32e28948c889c30122261c2f9884d10a20b348c5886b10ce063c17987f10f7a2b748218b06a317465c51291910be621343d185b32316466e23e86eea32f01fc03e8081232e1f1c5108cb50c8a18ec8c78a110c3228528cbc2e516e628748c886f103f61bbc23e80d5230e283404e809b00ca3fd44fe8759093216b423580c1024627e406f804114020994422821d0e59461e04e809b230d46468c88b73232d46660958129016603d28cbca1d00fe01f404085b721ca3b5c8c78a11142a17cc6b186190b521adc512919588fa301c426472f90721cba8c8cb73143a46443ae89fd0e660b9450689c3012201fc03e8987010216dc87285b922363b5c327918f142228542f986190b52289424384c910a221341669043160e39ac56e4105870e010408251919ac6463c2db518d908a20fa172d18d1ac6463c2db8b73143a46348c8875f13fa027404d80d505ca335e1b9838719ad0b9606a8d63231e028404e809b05ca27e40918fa108fa2db427c5193813602741c7812885cb035450e875f13fa1ccc6b1918f1432131c050809b00ca037c06e80d9140221148c984f9093e16d422d8a1d196a288435f89c30122261c433886b0fc21fc4398821d05c9464e422871b17460dc28c8d18d0142026c03284ff0a0211ac24f518f81420274317863b0d2e28528c6cb73143a028404d875b09fe1404251847d2317028404e85b50c5e18ec50a8697231317cc2d4518786e604a462489f896e733745b986f90142026c04087330e863fec5064b738c76285403e807f01021914508809d0c5e028434b8619144a17cc326864f138602444c385a908fa32c42d5884d10a205a429d82cd160e2b744008b730e1146162f48a109ff713fc7fd8500a307131423b84730f31460603d8907046545fe04f809d089d45f63e484950f3215ec23d517b880e45e40b983c4a2f30e2c19f517787a22962886c841221945d63d2877a85cb12d44a08945114622bc0fe82e504c1431e1b790c706d945ce00a80d2a2e30ab43cf516f915e25e28b6c63b10ce16d42b384b4a2d70b947cd5169909a21443de83d51899459e35e86f4a2cb168c2d08988a2c705c40ab4e45866a20da0c5c5d30b96062c0b08e44a2c309043944c898f8232228afc4171111) (q (ReplayFast.packedGroup 6 0x1f844028a1d0e7a1c1410e8371198220fa8e3c3df083a2c6450051c59386024477b8add17770fbc5dd51bf8eae2fae020838117d534d64fc810f144a171404889870b5616a4428884d018e11f429d82cd0f461edc02f8a19127a1bd437781fb042e1ccc4fe91bf145234d426385c301f934d63998a19141a123c3ad846108ba34d28dfc89314120e0418d8e3104d2123c07d845d0b71301e23e8c06a36f1edc71c510989161d3c6208ed5109e213436d86a70d5218441648c5ea05b0f44427495d87ae10ea36ec55b0ad220aa33dc7e518fd043e81691b7013a19ec050888f0dba18bc34b807d00fe020451486451422043c50c889514121e8c8df85bd13f20e144ae91c5106a44248448a00a38b25748db888f0dba28a403e807f01021914508810f14321e8c3a491c38dae47060fd833ca2131a8c50e88450b8a018419f883f0b46034a4aed1b7112a282404e867b0142223c36e862f0d2e28a403e807f01021914508810f14321e8c8df85bd13f20e143a4895d0dae2d5c41a8a1d2112280450c87490b8a0e3442289fd19720c6c3f08261043a26ea4aed1b7112a282404e867b0142223c36e862f0d2e199c514807d00fe02043228a11021e28643d191bf0b7a27e41c284c70e9221244e18091130e07ec64285ad0b56123424286cf221227f44ae838d140125764e1898707da412458c8615229a25728dfc749141a46f62458ed516921b6a8ddc5230bd146e615787a0a36f19ec42e51b58eba2b528d9c46f107d3186398872704e61da2450c48d0daa1b6c3548202821f027433d80a10dba18bc34b8895141228a46308a210fca34dc500902d0f46288403f807d00c621a463f83df114228140a983c3051e0ac43be8dc30d562874422810ea05b19ec4304d378fca2ff2630c67b1e3d1c363ae8ff4821f25341b5810f01e11b7644a8a091452171404080650dba286438683ed07ce28045028cb514421f1c43387e10fd631843cd8a1d055a211441f8ce188f214942d1808e8cf7186433d4c518f462e863aa8cb891bf2f044fe470d90d628a236ec89514121b745f78a008dbb03f444a8a09138602441a3886b07de0fc436e80f70b7a28345d085b7091633642d688df1e06039a36ec5c313f228241f383f107de0d1c4e18091130e131c2db85b501b2219c3f587f115ba22bc03d8ee9128a20dc25a80091185171636e8a190e1a28342e28a1d0d7e28843508c508e1b33842e28a1d00ca1b746a380a10136140438684f899c3171450e86bf0dba338267fc81f087d171636e8a190e6e1a844e18091130e2dbc2e28a0d16b2310424584ad18760b2c2d485ad0e061c1c2dc907302d60bc481645c581021be423b86dd143201946a38cff144a33e441e80a1013601fc03e84fb09f2171406a85b70c5e32643638d370d8a023c50891ad817217aa69bc5b70c5e33fc51286dd19f2028404e863121ca2854514888f0d3511de23b84c48b8b1b7467f8a2519f234dc63d85c4a30b03340904c5d858e10ea2e2c6dd14321cdc37c88390d421b545ab8485230a0dc450086dd1432171436386c5011e028c0fd86f90eca1a8436e8a190e6e2dbc67f8a2519f2028404f809d013602444c38283073627e42e08cbb01be18bc34d888f1452193c5718c5ca30b1b740fd8765013e026c03f807d05060e341cb842b19fe289436e8cf907361704891c88f10b934de37c807f03ea093c1378d1584e60cf2371c37104e60db236ec06501021ae435d852714421adc50e8cff144a20f4050809b00fe01f48d685f31a2a17a450886dd098a386c50684fb0dc621642fa918514291b768d685f30db934568d685f30dba1adc35d8081098a18bc8d685f3143a019435c85270d7a023c5108cff144a20f435080a1013a026c048807d130e34dc3f18d151452386c50684fb09fe1b8c89186610b8216d42f784b1096602d405c87050b6e048459691b1871e28028d7c89110b9461603280810d721aec2938a2119fe289441e807f00fa223c5148cb501fa18bc322868b230946b635b86bb0102131435c91ad1a6e287451080a1013640345068d0d09f546b635b8a1d0e661af435d808f01461ae451086cb19fe289435089c3130e1f8c38186dd0cf6186480684b1142a28342d487611eba123c4fe89371ed22c0a8d5c3eb234f06bc21e46dd99fe289436e88609a6f1adc39e8a1c99ff34dc67f86b9144217cc6194d3799fe34dc2f98a1d14321cdc2d4884d0da630fa69bc6b71ac5342e0a983c899ff34dc04e80a11a161a5c50a860919fd467e06090a49a1701f403f8081107a34dc032919f0d721aec29385e9142217fc35c8d0aa343180c426519fa34e467c36286c7011e286435f91a1143946a610d8342a34346845a38c3ea34334dc41e807f00fa020406080b5214a46828d3d19f14321a8451085c5234b1eb436b519f8e92286269bc6a1233e469469b8a19234e1afc51085c50f5a2be28d3d19f145234dc50c8fe1143934de514862f10ce1adc35c8d36a34b467c8d1c0fd1451467e67f919380fe01f404086090bfe285432a8a1099ff30cc51086b919fd463e2ff8c32a30f18bc31891849c7317fc4264dcf8c1230ca6a3c471093d34566a3886699af054c2f74cbd8c5e30ea4d3c0c102111e5e3f08805105a1e9c510479381fa28a43cb8cd7230e27f407e8a290f2e1d5418d83471746) (ReplayFast.packedGroup 6 0x13647f98042904f1efc18c882c8f27230c0878a2504b602741b085f30142464c34b85bd141a1d4c2ff88931412218c33389c3130e12b461d85b903222b5438187930d5e1ab42d684d5014a156c00588268f2712b43a985b901aa350450c86110c26270c048898708fe1e4c50080e31b722c0c616d1db18992b564e180911dd61fbc4b2479388fa210c3c989fd06360e0c56a8ba3871e0db256ac3df19f51e4e421839523b2171450283d1109e1a063d18d4a86c3230c12d88931412043c51285a908fa1a041b08c2d14390d863c98a0106c227f45b9875f0eba34f450643618f26280404e809b0eaa0c6c2d580c1024604ac619879701aa0d8451085b9094644aa3c9c09d013601fc03e83470f262e8c2d580c11866048c51080d501ea20142dc8013094644ac139824c8d03096c2d4847d1186224c50480f7021e28943338091130e1a042de8a0d1866121c2458a21143216ac5cb8ad5140a28744208805111a0f7c20e8a0106f2412465089fd063610ec22083d7117a22b446a88f318bf03240df81871e052b5612d847d15aa30b604e809b196216ac2dc80c101aa048a56ac8c30e7a224c504825b021e28944e1809d013602444c385bd141a12b4243847f0b6a16e42d580d503220294060812115aa2dbc3838e8b15c627f41ca8a0095ab270c04889870d5e21448ed8b0320863132461c25b021e289404e809b1f2a16f450688c3186616a4510847d091628642d580c115aa287425685b901aa04842e28c3717131bbc37a827b0ecd2b560878a250b8a01fc03e808110822014442862f0caa28442e5884d0a061e8c3cc48c3821e2894050809d0be6464c34d425b821e289412d88c314522b5431780a1013a1a6c2f98b89140227e42d48c2d0b7211742d580c71f2a02444c385c3098e2144426853b059a017c62f893d066240842474b89908622242098b88985b035406f8a01108630b256ac8c31452096c4fc810f144a028404e8cbb0b6e280406a884315aa1a6c2f98c2d91122f345c4c41d1a612b564618a29021e289403f807d010219548c98a110b9e04b45e68bbf1a61230e0878a2504b63e544fc80a1013a02444c385c31df247545c48a0923b6230c317869b0be62b544268851143a1ef41ec8b072389230e8ea84c70b8a270c048886b10ce32ec2db85b507ce0fbc3f087eb140203642518cd900f62874422872712861d6c25a8a1900121a9c4618836971327e40878a2523aa3be412d8f950b86131c33380a1013a2e24317869b0be62b544268851143a1ef416690430fd61cf48e74b89813e02744358cbb07be28041c5845695ab17142f98d63109a10e62d4875b180d0a6e2d0883e84b727e412d838506fe28246168a0084b7043c5128d350c2217fc30985f313f2199c4e180a1013a02444c384391402037c65d85b9223618bc34b85c3098e0a6c4258ad507ae017c62688bd12d23fb441a914d0962096c03a83e90ca22e241ab425b8122270c4c38c4d1fda0cc44608907160e3f8c56e8357035e096c11a4ad581be446c33389c3012228244498a2923aa2b541628bb919b222bc45f88b512ae23cc2c881c11066041c3aa804697731fcc6ff4ad5938602444c3805f160e255c56e85910fe645ac417429b81be446c2dc8cbb021e28943338091130e213c56a8a0905363f4c58c87bf1fc52b56048898715aa0b1c02f8b0712d22ee48d586509773270c04883ed22aa10f214dc32f0662037c88d810f144a270c0488987112628a43db87a70f7e475450c88c1160e38044898add13fa0a6c8454ad59386024421d83e907da0fac4b2c8af104f25a43284439821e289403e807f010234d42ff8a110c22184c2f980a1013a02444c38c2d1412330441a896522363be477580d514521954421869723b6170c02f88bd127a10e4413884f08761e9c1ef91c91441209e88d80d51dd6212c4178bb90ab616d221cc4c7108620d42e2831b13fa10e442787b7104e478450c91d309461d8456a4439886210e48ef51e18b8a1edc3d38827143228843818761143a20145e051df908610f41e88a0523bb0e348ecc41d06d925960878a2513f230b4504807d00fe020469a85ff1422184430985f301420274048898723b2195434b85c3098e476c58388b312ca03740d785b7020e064c6a88046a3b70f5c7ba4965908601f403f808114221954431810f144a199c2e289c30122254c4b28add0b22194418985b50946476c7f9883113fa1ccc39e8ad595aa28728edc8430fc20bcc4468cfb8876107467d51d9821e30b444c51d3906a270c4c387030e0a12c40f3848f114e02a42d64c2d821e289469a86110c2627e433389c30122261c4498a2901fa3be42e184c7185a474c3f991d515ba231458389510f7e41ec42791d7858a20ca8eac0dd0c9e16da8e9c10f144a199c433864f239e47463df884f058a20b28e7c9c30122261c02f8b0712ae2b7483d916b106147361c88d98985b027c04d87330e7a1d546164bb98966156450e8ff3177227f2775c5691dd53306087842f19822262590c5a31641472e4e1809107de0fc456e4cc1821e289403e807f010234d42ff8a110b8a01844218cc1140a0f4442787b7143220fc2d185a101a6023c8e3c2110685330669a807d00fe02040878a250bfe28444fc91c71086171441f85a30b4233040478dc306e147262e28843111a))))) (q (q (q (ReplayFast.packedGroup 6 0x28a48848849091221044e18091105620cc36e87e106260c6444683df087a05b46218a0117620d5c1ee80db1a79310e0878a150b1e06ec3a78385114a28a4884884110561f8441983131aae27f433c86cb0b8a018c03282430e62128c8a4907318861f62884ca250f6e44228efc0db020d12268ef8a0d0e9608742e288a5145221048f48729021e28548ef8a0d0df21b2c2c7876904ae122451087a5196620ac4198c4905860bc411a89031b1323e41014489a3be08742e288a5145221048f48731010212243d187991a0711cc25f4489914a28a43b591df141a043c50a858f043a171442091e90e62128c6818a010df220ac1788489036236248f54c498d5231228f5c9c3012245ba244c8a50df2043c50a91df141a340c500858f043a1714514884123d21cc4251837f09b21dac41582f123d613542448c43141202444c386770cf2040c31786dd02d622144468803112210344ba8a25140a3dc458351eb821e28544e1809101b603fc33b86dd22df45bc4014c43906628a43b588410df2043c50a8091130e06ec18c86770cf218bc36e888d10060f7c4ba8c43087947a64528a2923be28340878a150fc22014510858f23cf1e944154d039a06282410e88a5145221048f1c41323c30e2c1b54d03a3be28348f18041114a28a48f0810f142a087442081bb020e03546818370a3cb104c61351e393fa229451491e1021e285410e884117020e3406a836b082628240dd8cc7020547861b98387070a27f450484131b31477e10e91e114022dce5b9810f142a2294514884123be31c406a837107be104c50481bb08820c6c5c089fca3bf17144528a291082028404d91dea3c3037c4528a290b8a087442080a1013631c48efc731100a288464c8ce918953f9623e850099671d246594ef1900221a417791a29b930f4c7f248df85922c22452c10f142a22948318a24914b1b2c67c8861021e285404e88df1412027c8f1844f071628041cb89fd23c227e44e1809100c2261c4528dc9040207f41a180d3016a0f145028aeb1bbe3e743f88ef09b931d243d18b57143a22948f089f90b8a01841a180d323be3722452c8df14121e8c0878a15013a027c8f1844f06e61d241c58a01072e47844fc86cb13860244031898703f6086c36b81ef106a0f0c6f08a0515d60fdc7ce87f106a6229456e51e3a3c227e446f8a090d9633e42e2806122921e8c42e8447067a0cfc3a481fb01a61b5c05b86a3107e477c50e51e191be282404f809d0732113c1ef810f174e28528efc10f142a211450091d98c7632ea46fc8df143a464e3f59192a3a70b1c1668442a39f14f429b8678a393190464dc3f110d5310e0b68b0691bf043c50a8c4323261f84365863b01fa472464d8a0d021e285431d8c4323261f8446f88450b8a02444c39037224a16d425187270e621d7c10e89fd07060c6c87b8267160e472e4598044a39321142e284c70b6a128c3938731238b090c3b448df8b8a1ccc3a888dea357086c19e51a38d461c128c9c10f18a628528aac7ad0d4a470a8a3c1ed04353e563dd8c4c9a7b249c56e4d3599fe20fa698c7e51b2d33fe2d185a1011d310e6218a009893077c36b4c43821e2fc450a4b73988631223cbc16708791e4e3028603160d0d86009815484b70104668410f86c228a412d8797021e28943c98a090b7a283477c8b7319fe184c1cc8d31140234f47ca8d34a18721ac0c785b69f2b261c0488b07138639a47ce886b0c9e2b7269ecf771a6b2814203917e9a631d4c77c89c30122261c6c28bb915ba2c1c3df884f058a0b244198ec51432380419f89fd018216b4268837d04d133fe1b08a2919fe193432783611452096c5b987931412043c51289c3013e02444c3884d10a20b348218c4d118a2ee47ce8a01140a101c8614cff821e28941b08a2916e6270c04889871df22134428886710d616dc16690430fe6063c5844b73821e2894308884d021e2894308853b0b511e4e0878a2504b61e5c2de8a0d15aa230c3c94ad587b2184c428479386c228a40878a251df21e4c4e18091130e2b548ed8b07118a472c7cd4ad5821e289404889871859231e1eb884f058e110a461c611090e16a23cbc36123451e4e1b08a2907e221ac1b0864f14510d8612d80f7021e28942e280a1013a230c4498a0906c217cc30985ff0c22464c34b85bd141a1d4c3c98a1d10822b542db85b92236128c5b98193030e1e5c18d89fd19fe1cb4398875d118e286267fc21d0486280467dc37906ad1e5e4208797087e1104698888c96e72104431810f144a199c67d86510f2e258c44683df19fd2b563c98a1d1082230c0878a2504b60d848c986110c26224c50480f70cce02444c38ad50fc23bac44683df16e633ec8ed88ad11e606fc21f84411a630f441bc8a05083a280267fc10f144a199c048898711da31340df83d7087d33ee4e18091130e3306189914696e70f7c07281831402107450283d119fe213a56ac793143a2104461810f144a096c04e83610be602848c986970b7a28343a985ff0c22184c4498a0910c603dc33385c50122261c4138c4d117a22b44b188b511e62b542da84a309523304072818f0306280467d831b13fa2dcc3ae82431432231c3984cfb905a212c21f4cc19082043c5128667138602440df88c506261e5c416888d10960f7c21f4ad58ea606442d986510b0a) (ReplayFast.packedGroup 6 0x28642528a0d0b8a311c3d1919b0e661d843ad89fd143a132e18d822904c207ec5b98d0d0de90b960878a1505ca28942658843108a28a46e68a1c8997311c3d1810f142a18240308a190b8a466c2d488a51d910b960308a19094a28342e282e50e661d843ad89fd143a0c6c44f84cb114a0d0c658cfa30de9132e21788430995227e3d191f1113e20b2452c06114321294506875b143a1d844fe831b00fe1bac108824f19620e3c86388a5067d32c60878a1513f217047b58cb107be43ec2dc42e5821e28542528a0d0142027404d8d07108628a4172863b1dae17042da80d5071e128c8fe4d07821e28540308a19094a28342e280a1013647bc1c7838d13f217044fe81bb0a0213fc683847d094608442d485b50de219a43d187551aad47be2528a0d00c22864050809d013647bc8fd821119c216d42db84a301aa47f627d8fa3024147ee0308a190b8a1bcc7d18340a3df043c50a8061143227e469a81bb1a0d466e0308a19021e28542e28c470c121e8c7b2d19b0b5134d6108833c9a0f043c50a85c500fe01f40408ce10ce617d469a4ad9818216c2265c10f1136216a252c4a51452131c08791fa894b12946838a2115b228740878a150b1e132c23e87531ec92b6626584c700ca201456c4d07894a47f45128d0710c131d60d98c74894b1d4c0878a1523e228840308a1909961b9c2c784c7094a47ba8fec7a7188d47ce31a85f90ce1341e2f98d0d0997043c50a85c500c2286426586ef0b1e341c50e84c70ea61292748cdfd145112960878a1500c601948f887db0f46171403f807d010216fc2528a29108220ac3f08727094612fc2da847508e618bc31888851e862842683c4cb00c228642e286f30dde085c8f889fd14421d5c8064ce1821e285403f807d010218c48f98a108997043c39984c700c22864683875d1d221ba42658a2119c228a48fdc5bf01f933860308a190b8a02040328841100a1e6c3cc81ef19c22f828fcc4790a49132e4fe810f142a018450c85c500fe01f4040821109961eac3d487a7144a37f4514884123f218c469acd35142147e60878a150b1e270c048898719963cd433b85f3189a46bc50481b31fe61fa43f388c48997311c2658a249d231ccc683806114321d744fe85c500c6019437a87a323e228843ed84cb821e28542c7882b1aae3a443f08a09145246bc448884109962212683c73300c228642e28a1d1a0e403451086f523e3018450c87a30f8e47c2683c4c70ece018468351f7908610741b551f5908647ce2e28d34a3e3311c51251ef9c362872748c7571d2147ae5838fd4a3d3035476b51b187360d028a1c1bb20653f9631885ca9c6f0e5c19e4d61908220fa67cd0011179333e16482c504c1097e762825f09b5310e06a8afe914b028404d80d5021a122666785b880c3310c4528a2900c2280442185c5107e38dc3a486cb19f2043c50a807f00fa018c0408065067e218419e80c10f461f640fd85ab16ae17d450e8a11100a33fc124836f1ac21cc2030ce37114a28a47f28c4311222824365806300c212241ef83e1140a0f0c19e8b0d83de086a244c8a514523f94621889114120de43a4806113fa0c6c220810f142a38dc3658cf9067e218406087a31aae19bc2d54061914a28a47f28c43112228241bc8e370912087403083512382450a030cb0d140a38dc1ef8061067912265868a051c6e027c04d828303f6450c24483df00c307ec71b8749114a28a462186cb19f201fc03e806300c208241e183c5067e218415880b502ae1e8c67f8b57162628728a1cc430d9633e43a4883518f61b5a244c09b013e38dc14181fb051622945148fe51886224450483790e921b2c67c848913f202741a980d522860482586c8a514523f94621889114120de471b87490d9633e424489f9013e027404d8b0d065e0d441a9821d01aa0a2c141812103f6450e06088610f463b545ab9143141938de3a488a514523f94621889114121b2c67c848913f20dcc8d88a0523d2280419783e106a238dc1cd89fc9c6f28041b98a09021e28544e18091130e403c18d8225079a0f3c63188611c6e35628f4c489071e27e28d8c48913f246c41d083730e9222945148fe51886224450486cb19f212244fc810f142a270c048806300ca0e6c4fe886106361e8c3ec8833105a32343b5855d0b1a318c8f491eb118a08a445891ed808a099a8f4c8a514523f94621889114120c6c42487490122261c1f482250876415487b892992520f728c3cf4b106545fe206917ea2930ab43cd4fe59fca310a884c23b06d541ce1f08c909fcb1b2c67c885c99cb1a946204c998e6e2d5a623c10f188d12262448c43944a33f45b9c10f0c122852244c10f0912287439a86a301ee028404d8b7319ca310c64c4ce5891228743658cf90d46283463d8c4099331b5423e8d6296e712243658cf90946043c50a807f00fa020426285b508ea11cc8c3448981ee12245068c9919ca1c6c5b98c6f140133964528a291082339408780a10136358e2e084f89a7b07b419e4ce58d96019423e849f189611bc6728a209933122450688a51452210407b86cb0142026c69e8805144232647f28c4a9a7b043c2e280a10136019439384b90b82127c2804489a212122450488a514521b2c6b191ae891344242448c438f464522244c10f142a163c0dd874f070a19dc3178679114a)) (q (ReplayFast.packedGroup 6 0x306a4c7c061131d2c2e0308b0a96a301845a84b3f80c22cfa025c06100950136030804c968701845a1406d80c201b2577c06115dd49461669060a49f12ec395524d954a2e7c562524b80c201fc0068011001e00f439551a58d4a4692924c85b248f0b6c1a15245910e490e61f8370a4831d1c41a8354a47f29841148aaa82c30de40b0523d85b60d1291dc0d107320cfa780ced70c761824629884d0b5216ac3398d8710d6214429d80f905e60b3478052398c1230e291bc3e102c148d60308aef0f3548ce03085a100da2c2c28b85e89e0b01840088f0499c30184422836f0e5a3384394523182ea3f5a917c41f07860c0c4464def835237ba916ca29117948ae030800d00222b1a914c79f0f320c0c157522780c2003c006801112cd487e3cc921f0f3948961f0922386f23482910c0e70192234c46e521f8d8e487618082ae8e8f08a43a3521b8ae611cc2925219802e147c158521780c2146c036861b028a17aa098cb071146031409880b0a42b082c71552138112023425f9211802a03c2907c811111948363f58cc29faf067c7eb520b82ee07528ffc1a923fd48261ef8b9e9a871d3c6a152078eb61ca2902c3df175d480e0a583c8a4030a943cd51ff834217aa8fec3d1214d399e73380c8a3f7080c119890111ed47d6114822f040547c60c683bea3df0f5c8f4c3190875466e1ec879710a9464e62688bd118a23ec70990348d3b074c34e4f3785d2242c626416187a20cbc5cb902d1eee2ec41dc83b70a7a05843d38c4d216e079479b518589ee13ec8bfc0490b8145f63048b96a2eb28a41a88353106e02940f48b02a0eb17442e5818d20e945c61fb832f06b145360748082815f02bc09d513d83663d2a895c23d0511445e125872893e31a944f850c1895a1ce45e450898a86149a818c1a5084d3ffe2f885e902ea05527f8c0670c593f663db8a749faf02e40aa4d298e96122c6944fd580c200340134d558d463552793c6090bfe2a72789ceb30be217a40ba8edf8a9218b2759c56b0a7e1672753cc2f0be217a40ba854d0c593a4611f836a9d1f108c7284e8b90162212728c80d110d393618488169c9701840078011001a2612718c4c51c5313f427f8547093d389e3d187991391341e20a809e99ff0bec1454ce1834a2d0a623c049051930fe183807f80c201fa608c7a51fe128363628a0c93eb0ddc84448158ed627d2409c735187d1cbe030817300d91cae397872a8c53204c04688148c4b18940348628976f397c7264a29906a4532512c74b191d28860109116943b1d146664a19806a3ffa50ac0331d152836288917c941302547934a0593623a3a500c6a522e9264e39d899293fb118c72549f988ce39424e1c57d1c4d261e3ac8e3091731cec78948a581323f5244fc0351fad1dce3618e288b8b1b1c8b844a5900a44aa172c39120610b061608772821f0bfc76f40fd83de44f2050c6bf1fb1027e030800f001a00444b7409d80c2003c00680110031026e608808e812302e4860408f80c20034008800f136502060308bb680ff003c759407d9dae2b12032c47d0ded018e35684b10e050186048808113fa01841c18a0880c3018450c80630422027a031c065012202044fe837d14020dcc2528a0d00c2286403f808f0926018c3ad824f00fa28a4209884306d501f60308a19094a28343ad8a1d00fa3372031c0611432171403186ee80cb024404089fd070e27e41be8a0106e6027404d80eb2309018e048810f142a018c03291f114421f6c45c8e90813f2b2c048408181220dcc2528a0d00c2286404f809b042e1d84146407d8122129450680611432043c50a807f00fa020431d86311452284445c8a25188e1e8c050876113fa0df444f8a00814302440308a190b8a3fd437889fd04220df48fa8a00812322943f082e5141202840878a1500c228642528a0d01fa1d6c50e87e3144217148f8879b0fde1fb43b089fd138602444c3889f140208a4502839913f232ec06f863d0b720d5466c84b10df64532502c061143201fc031917f1a6a0aba452c2e51412028439980611432129450680fd0eb628743b089fd138602444c38f69113e28041148ccd0e1220d480084b306aa0d440c780df19b227e41f9839922fe281244fc09f013a0e2c209844e81fb018450c84a5141a1d6c50e9193145102861728a09094a28340308a19021e028451480fd114a124c44f85c1011e0e6410891fa914b043c50a863b00c228642e286ef23e23a9a050c2e51412018450c84a5141a043c2e280a1013e027404d806300ca229428086ef23e21f6c44885c107321162452c2e514123b6c8d7919b1449227e1728a09021e285404e809b01fa17041cc80cd23d20482265c3f717610b961728a01021e28540308a19094a28342e288a5113e28946238bf10f4628a44208a1d23361ccc3b084cb13f9227e4528d07113e11f42d485ad0be603041a1806114321bb4430489f821e28540308a190b8a1bbc37991f1042e28844fe8dfd06361d54514889f10822872452c8a5144a341c0308a19094a28342e280a1013633fc37984fb0422128c67085b499ff043c50a80611432171403f807d010211f42d485ad0bea0304508883f238e33fa683c2e51402018450c84a5141a171439987610eb627f450e831b0452098444f81fb0dea2dce23e8c7d0b5122961728a0100c2) (ReplayFast.packedGroup 6 0x127c034815526ba10b424e84e100d60f7c23e85ed0bde194c2be883d1076487c653886126914d7632e85eca6b718bc9acc86b26a54d5e55a8ab315264d562568c92a6a72ce456253519ad221a436c934f956a1fd4559534da68a2b129a5cac50c762aba99fc63b15554cb638484ad152d4ca612981f89ad335a455a86ab15654c8699f86eb26520f7c23e93210af215d4329857d0b8a21849a486bd265a20ec2f1873103e60f229a1ca69197628fa996c83f0bde1c641e081f8a6434cfc99483df08fa218499684ef09c213ac3ad93430a424c849a4d349158a2b046fe8aaea6934d149a3c869174e272a9a2d0db15614d0e2e286290afd4cb637586bd2652005c24c932d0a8217142f6862907821c540fc53218d2a1a5c2259320a6833ea459c533f88fa30bc2e2933f0ca62184995533f88fa4ca46178017093a127c27785c50a8e218499586950d2e112c44c533d958232cc55b533b8c762aa299cc847107d4cde3048aa8a6630cf41a1839b01a54cae99290db1552312c556532990c24ca437586bd0cba10740469331177a4cac3b0825303f20f042f685eb0aee41a2995c6eb0d7a005c24c87670a824cac2f6533595322af470d8ac0a66729fc5438e1b15114cc637586bd0cba103420e808d10f2227499684ef09d61d6c3b084970d2e094c0fc82a100da05dc1a1532d8dd61af400b84990a82151c2f6857f0782130438d81f8a65319749948bbd0eca1d8c27584ef0d2a4cb2997c60915054cb61048c2f1d4e17b441e932b87820cf413981f8977b21045de53298cba005c43c8c2f093e12742a384e10afd4c965608c4b156d4c864308898a2eb195c0cd8696a26744cc3f587e5014225ba7efcb930bd13a8e7ef883707fa3a8a634c011001a05d49928c69078a259a634cc690be60034008807f1faa4c945cb836907160062634c17b0be60034008915b22ea4c844b3832f172e006419f8399072e25dc4b58b1907ee4b1c420809f045231a2992c17b264a0d7c19f532582f645d4008800d22b64c841ef8967084e10b41978841013e0cfc58b83971e0945d6008800d22b605ec99081750be60564016803700360f141ef9325258e103404e85a90b56214442683d70a7622f462688d522ea001c22e932798da0322992c06702ea0f241588069078a0f7c2f9800d002220e442688690f461f843cc8525264a186c4c15325829638141e2532395c60d42990c373067d4c7e3e082cd16114c767f0896ca637067c05c80f4a6332af42ff8aa0a62f1cdc8d151bb8b4246ea98ac3f307ea2b72989c21726230e5c1a2498f912a3eb44c7530f836219cc0c88106a61b089c3fc8704a58f003c963530b8f6e1b5a984c49109f614fc23d5307a51201b2895c20922554c1609c89fca607373c53353018d6e1c9c398875d04994bfe35b875d04162d4a97ec2170eba2d4a603c82b180e135297dc21306894be64998404a5ef058c504513da27a110297ac5f318f54bce398872b0d6e1da2978c7b72059398e35b875d0e5104ce0998e62a5df0e0c74152ed860a0932975d02d14b14ba661784faa5cf1adc92c52e5884a196c44652e38b1e3fca970c75514994b7e472813aa5bb08fc1b852db8846109400852c9872a4b2296cc75f249d414e32c9052a5af0c8c14152d5884a03bc1b8524f901e493a964c42501da0da2962d2c525914b4e61f872ca36b1adc8da52d187224a1a967cce123994b360608104a5971e946cb52c9835215f418492c7801a00444bf52c58afa06a4184800ea587427418a82689deb06d477a52c187aa22ea95fc41101020e2c2078fd506dd4af60618a20a57720244038fd4a57323ec45e52b78a4648a295ac38d1b314ace3d38cb8a56317d466a52af871a4a1a6f2c24b00fe203c6f252ad8f4e20b2955c3cf1e954aa622d850ca54f1d5452852a585160a2416b8328a547202c44652a1871a3a4294fc06902ee166c34b529d867a034c033821a9a670e1c699529b85ae0c9a94cc21106814a5e125842306d54a5640788111fa94a4e44e8884a037013c80d529184320cf2947c04f024e048434885bea51b2afc52b8ca11571485e32b9216a5170e740e9812483ef1e743cc81f7055d1fee3fe87fa9f3341347cc528981a20cfa943c243108a0dba219c63b0c1221442198ba6a50b17fc2e852838bd617a40a5851b00d94a0641e87a1133e043a93fc5a10b4625ba93ec38d067949ee93d8a3106f228b293dc38506fe296a93cca3d070a2a2293bd14b047600ea93ac243108a4792939c75510550eee1df83bb066a0cdc1ea83d315f949c619e885b24df217416d85510fb13dae18d8f6a9ce71ca4739872ca4db084437a4fb587521df23c9cf9d0f263ed47e3c7f11f8d3ed61fd8f771f6a23148b447939f3a3ddc4358bab0c96231456e879322d149ae02584f8a4d310ec189831b103e08cc14c8705106a0eda0b0c3e102c1499e1e88dd8a4cb0aa4007526387ce2e32930c7310e521d6c25f525f9022221a92ec3c90342055a92dc8f3037d49663ad809aa4af14145844fdb907619647ed4c5d859a317284ec2c9213949564438889060615f40065253878248727d2cab70ea22952030c0611f49009e0308026972b01845ca500380c2400a72ec0611cb93a960308ea4801f0184007400d80c20032008c061002136060308d808fbb01843ee4c1b80c2))) (q (q (ReplayFast.packedGroup 6 0x27c69a9935913e238ce53d83f714d127c671983f713e1507e27784eb0d2927c64f88a749c6738cc53149f193e229e2719ca671c662792a0ecc21283730bc2f4541994ea0f9c5424f679ece126c2a685e8a82f3f5c371541594f60f9c545541394f20f9c5445411871e274a83fc65d0cbe41faa07c00d02a950362f99404a79f29ec52a8a6915160df41f093cea81701fc7ea8370a8134cdc2d4540787c22a12a02d3cd10a230e46bb54038fd61f9455d54018ca615fa5ebcbd7010d4ffe18082fb05b94ff63d38a88a7f70a943cf4d099572342456253b183524ec29e8c6c727a1380e32e880b1c054fe66b4921ea7ef4e1c15293f58f361e7c290881aa7e70f042f853f18f4e299a9f7c7e319714fb601282829e7b168479e53eb86fa2c5a9f4c843107d3cf600a85231e794f9e30d806ca7cb0d0c19e838f01a54f8e1a18fdd01a54f860bd8342a793022c9e453df81be28ba9eec1f901094f6e4488c1a8d3b224c34e53d9871e0d029ebcc3312f94f5653d8aaf14d22ffc56253d39fb221329e8c0bf01054f3e53d8a69157a3c8452a53cd94ea2e5c54253cb99fa2aa29e4c08d085941fe7258011001e003483f53c78d421cc46b453b1811606846b385f090b33b6c42c4f3d9e7a17c29bbd1751099487e8ba884d165d3cf60ba81a102a926de5bf809e90b32d044db885907be30bc79e921f11063024962521f8f321e7441e83c10bdd3cf62f485ed107a0f043cf49b790b226dc36f93871e7a11f490f81a913864ddc4308e4aa6ef06a400680110c5e0f7c9e180112761487e42c89b70dbe4e1c79e847d2376487c27784eb0ec24f147068f1f26ed38362d18e0d00194f160d080830b4617aa9bbc3df130a021c4b3896b0b5218247f386970d2a06b4225801907a24dda90fd3b9278e12624dbc8591e7a26da6a3ca6306fe28e24dbcc2f26fe4f144db93a10bd2270c2be8d4700d6487a4dbcc2f136e00442f7849f107a4f1e0359228a78b0c2471e921e90b32d0442c53c390d625fa5a0c6eb16814f06006857519af168c66b4b4188fa2d029dfcac31536386c55f4d4f958229a455e8d4f14a94ef65628ac31b9e2ac29ddc819011d4ee62a0846d09314ede3f58a76a76b17ac9d9d36506854e065558aad14c24e0452653b18caa436c7f353af958232d456253ada72a20fa9d5c0cf017d4ea63d38a78a74f1e9c56153a5997628ba1aec12306ba04aa9cec08d084d4e6e6b3846d010d4e4e0468662a71f02e4078535b95821fd455e49d794f2312c53a485990c2275c42c8f3d271e30bc1ef847d0e664d6c59085e90b4225f4625896ca71f30bc9bf847d0e664e8c008800d1c9641fe4be907f12d94e061148b0493af21646178f3d07be11f420f93950bd218bc9c04859985e4dfc79e847d271e4e4c42c842d0852275c4db93a10bd218bc9cd4859985e4dfc9d189b710b217b29c9cc2f26fe4e0c1ef847d0e664e74216842913ae26dc9d0935b0bd1275e9c68c2f0bde17b441d85a10b46127401c89d7007613bc9c9836ea73b30bc9d1847d136e4e729d1c65d0bd24e862d085a3010d4e769ae85ef0bda004400680811c9620f441d888312fa25b43988814936f004400689b7093d4e3e6178f3d272a4e3c2f4939d10b321ec42c538f985e3cf49ca85ef0bd24e3c9cec62f27394e7e0fd8282a73b11f49cdc3df27014e4e2239392a6cb02d49b2538f860a0c2432a888108fa1ccc9c793999ad24e5e59789c90daa3114554538f81124e3c9c187310ebe1b046a3808500d602d48d453958b42168c0425393888a1a7a597cab7165e2b029c8c9c9109d4e3e24e84a1002a26da9c6c4eb0a8e12829c1c4e108d61272905c31b150945d64e49383156d3cf690580171e7a45d435e86eb26a24e340078151035217b46b3851b055a12643cd875b10354e361829389854e07e29a8c41f0842003a8bacf3d2416005c23e8c2f093a13849a89174a7071e9456053518352003c20f886126a14e06435937d9572312c56153518e660f7c2e2935aa2eb17141ef85ed0bd205441e0883d1076003c0408309083e07e43b981fb26a13cf600b801322ea20f436f849f185e01a479e85e8a2eb482c9c084eb09de11f49c186eb0eb61d849be8d67270e003c8ba81a9270e003c0d083df0bd64e24430934d271721ac43487eb267d4e269c3800f26ea105c12981f90f2a41a4430889ca70f0c24180879aa707482c9c084e1002e11f424f8c2f26fe01a49be8013001e05541848799270617bc41d877303f60f7c9a8c7331ad24d429c2d02d15194d4636c935115714e0e00981550bda003c18488810ee608243b25381802e127424c86bd0dd615049bed37d26ff06a40d085eca6fb003c040937b860207e29bac4250846003a9b2c17302a94d2610481f8a64320fc0fc884304a5482e990808d0116005c9a486bd0dd64d9428985210aee15ac2ba849909de1d6c3b0920b085a4da4214520ba6ea1a5434b8893084e0cf41a1838f24154de67d08126a6ef0e0c21e537590c24dac1298427002607e4159806702aa17ac834844706794dce5608a5514d22af49b8c7e326df1aac50e536da47e29329b5c84308264a4a9b2d3212692022c0469365085a10a4375936987160cf29b3d3610bd94d969a486eb2642022c0099363a6ba4d860aa935f82e60d0a9a4d321011a022c6178013002e) (ReplayFast.packedGroup 6 0x335c32a85e90bda1a5c34a883d10760544449888d03aa0e6c013947f04124e549d18816804f380ca0d802726f14e269c4800ea9d3219c96352b39082335c32a8fdb0bda36fc446920f02a21f840078f051c960274959897ca9cf171404394e58f32506c40d54e38dd61d8424b834307860f140a5872f27ca0a94150896b12fa25bc9b88988a9c3150461786eb07860f141a181530e5e0a94150939aa9bf526c07849dd811a2772a6ec085010e020c92a54db84960daaa6cc9e1218d535e5448a671576265c52954d594fa2afc52b8a8d132e29aaa69ca8707c22992a3ad47514f530166028abca9a3417c22b54cf8fd631faa66c3931c5a3052a65d4c7266953260768fd4a7674ecc2f854c790a22134a62c7a71aed530e041946ea983210c41f85a327c952fe7408041037d52f65f28ec310cd52ee06f8e74a97329bc1f38a7ea96f059c22154af8bda52bc0aa54b590ce1c3c3fa8abd21b62aaa387c70f158152c6433886b2962504aa59c07f1faa0da2a58c7f52945126e5a0849aa8c727b431794629c43388465a8a78a95f168c2f4548f944e26f453e948f158952b65618abf14ae4dc453554678b46519aa55c0b900713b6676c8a7ca95329e46458a76a94f20ec79454a594f6182453954a394ee0f9c54354a1a80651c45759485a90a29e2a4dc1a72935527e1f68a6ca93b29f45628a8d274e40b2a4dc19f0bd952666299380a86750cc63f8c5314e5525e7a68b08a87b50f44345495a1da09fc22a50d98a424362190c29f06420b7273bc32f06fa39daa49d39310cd1b7e36f9338a21f00e401d910ea1af148486b54918c7629caa47ca8d02c229aaa46c5210ca617a2a45c5eb2913175405f50c9907650948649466a17b195c85e54879516436c541548594de386c53b5483997628eaa40ccbb1479519e41d837100fe519c01d547f9f4246c2a3ec831058e20aaa3dca8722162942a3cc3bd07720bac14c4d2b955e2af46958a98a8ef12b43845475a1b629caa39c00d02925154036547194ba299470d8a66a8df003c9138e4b013a456c00d803702c151b643b8454a8d70ee41de83e107e60fd414a899d13aa2b82a34ca5d18762992a33c83b048a0dc2a32ccbf06e1518e9d985eca8c32ab45828aaaa8a338ac9ca54419cbe284aa0eca73142626a4541923714c14eee2288455073a36aa9d2c6d90daa1eec95cd2b90405482e2d6816b0b51465e9058a4e9ff3023c3b989b29f1b038c50c4d919ea636447b3ca6b197629027a9d3a514b12786059803889d70e7c19f44e1a8824df224dc49b1842218224dc85908fa126c270883d0b46308424f849d271a30bc034806b0a5213bc27887990f3e506c91481f309d6278432b93ba93c3022c07e85a3107627843b2881b0cbe22242f6889d032e067c988919701a530163048aaa93c31f84263883b0e6620144f09411286a17b24f0d34d10ce3a9c4348e331f3e1edc67e915110561b6c427866920f605b41648f8c89d70554932857d0bd913862708c2113c2195c7b385eb09de13ac7fc49e1893613844f08c2110b21ccca0e8653180a1d9492a9451107218bc23e8c2f0bde4e3c7a95451a4aa30bca0dc79906061e7a602cc0509353a9e53a8aeb14c5278661086552835138624d8c051d4e13844f04f539ea634249c9c7eb263b29dc68c8a64a4ab003492a4f5390ce342655c8f531a114956725809f001e4c7496349e19842127c617806900d617bc7948bcb002627849c944e189365144602876309c23a9c2758e0310b2495271ec80d1c79517e11c81f8a81f0034725809f001e25b43db8d54a4ab197c610849f185e01a403585ef285e2f2ca078013101a48a43ce883924aa2274a2ec397067d516e55e8aaf1b9a2b12a2cce3316fd515e044881aa8ab203414f879aa8a7053c0415451893630143b2521fa43e36fe4208dbea43f1afc703910d0cbe21dc25288410f360bfc0474c058d7e381c610849f185e01ac3cf8f2924ca48a224dc47d0e66126c2d18c21093e12749c68c2f270601a42778c050ebe35a49cb93bb0c5e195490f53bb8bda1a5c0cb8154980b168c41d883d0e661d94a28862f20fe195432b865327764e543b98c0526f941fe8ba907ea8a345d42f68155032e1a5c83f544fa8164e3e11f836b06e20e549c7544d902209043985443911a510c2f4544ba2ea11f461785e90caa41fe2d49325266e2794387d0db1559126e23e87330e1e126c83f544984260cf2a23c8990d36065c0ea54459fc2298a9fcc33f04f60d0a83fd07f08fa1ccc24e8c2f0ebe17a43179341a6824c9290fcfa926f9126e2f9854d09361d7c9fc507fa2ea11f43998c21093a30bc3af85e91ad2195490f8b2f0daa4cda387c85920fe1c3aa21c5771acd1c3e3b2847d0e66308424f8c2f00d217a42f7862f1fae1c3c4f854419c42275a83fc76510821da4270847d0e66308424f8c2f00d617a4a17907f10221dcc8d4543f94da50f61f68a58a877219c575863b14c14e4e3ce9393055d50e636392650f3550de36382a30f3d50b60a2814f285a01b2a1ac19f029e0dc40f98082a8672a34a18cc53150550be2f494210bdd50b675c8082a8572af461d8a98a8530f84534541190760dc4a08836aa84f2ab4a098ba6a84b0db41b58039048a3f52a11ca7d15b629aaa10c1a326c91c3e422883f0e1e0dc29acc24b06e1)) (q (ReplayFast.packedGroup 6 0x179c3f58d390789450635c90ed27ee2f848a0928329ce021c041808527ce146c634862ca803435ca0051418d7243b49fb94e7130a146c29082ad03f2083c3cd928300da206c9c39140a7ef054ca8a8b210be24fdc9c3851b0a4201b4a81800ca1db148c23d87990af6539279bc5c5055a07e4290879b060e206a24fc49f158a3cdc35d86bd12fe2afc56186ab274e30cc6c785f30a06335a79bc3a1004e1ccc37a821714ae2b0c55f87e30d564e9c4de8a27186637646c7877d1e9a1c140b6852f1e6d127e87694032a1e1d8424f550f90d20f7ca8a9510a1db543c01386f5280634e4876552582a653ba876c211042e500c876883b0b42168c93f896b12fa00e401d86ab06e228748b250ed8422545410c90ed0bd617a40a5806d0a2e02146e050ed8be64f9c41f8fa92696211c42690ed0f4e2a242198aac893f127c69c9514893f1af435d849eaa4754643bd55218b42547e2f585e90296145c036551d99ee2b02a8dc7a718661e04a8cc5f32a2f140c2f4551582a60f12a89c5430c59544635e86bb10721a84a76896f007625ac1b88a1d22b1543e3178fa8aa1b4d2c433550ba7ce5422573cae7010d542634d84f30d31541e1cc9306aa070694a815505839e03440be550382f602faa80c2a529ff4f9c94154fda70e37429f3c61727cd53ee3da8afca9f308641a154f7920a3a02876c407071645ec1e283c3067a0cfc876815304320844069810b05620bfc1b454f58a3a021aa79c51d00213fc60358ff0a9e34f849f254ef878a0f2418082b09edf0f5c7b754ed8d761af401c54eb84321bd2a71c5a1002205442f84e239c463b62a4aca7914fa29dc5368c6514b1521e2ee83c4a8eb021440b532d97324cb2a36c34305a60f0aa14d42914f5518e3558706a81f2a2c55e8ac118ca29a2388c711281d51361e88a7ca89729bc5248a9514ba265c53f540794e62e5c54153bb90ce2b12013cedb004d4d0e2be8818a4cf194c32b8010a4bf182453049f18c122ab218fc3c305ee1142013c02708da168418f85e890b345ac16291ea8feb0e3419f431f90c20c7c013847108da168442c87331e5250244f8865d0caa00443fa889d1796512c23e8493290e1c3ca3a92671a552f2e420925e8feb16842368f290cba004432a8017002a17bc5e58067056a05c431787330fea512c238846b08fa124c3b393430e1d1fd63fa832328d94d0e42088110e620be4125844f07324d0c619860916694d4e626934d99022c0a85fd40714e927c6013846d0b4217bc18f8471281250bc794862f10b211f4399934d13e24c948ba9353109e21ac6bb89e5283127c600a8bcb02e2019c317801708fa27c410d937d217e38824f8c73313e2225ca4a49f18c5e194c0088323089e0e444f84e61908a39829a6c017002a11b42d085ef1796019c15a81711e5218bc23e86eb09264d349dd949d1e52308ca3153bba85e4eec611834507323d9a9ddcc231c414d363148767269a00443fa862f29624efa3fac323089e09cc185431f90c20c7a388c86710d61fd45a0431f804e11b423894090b421ccc18f86550e22512a9a0c76920ff2104a26471188e211f42498d610e661c4218fc02708da11c4a0485a10bde052c794862f10b211f418f9341277641fc2488769256a1b7c9be507f8e6611f49a0907f002221649de806ca7771ccc23e814b268241fc0088859277a01b4248876906464eec1cb8688a77b0a741e146898d1211429ddc89727754d0631784710b42005442c86eb092a463403693e307860a740088653277a1b7e65a940e863f009c2368471281218bc23e87332682009c2368471281218a42d085ef02963ca442c847d092612543b3934d00da004418f829d061608fc36f54e1a08624a2a5aca8517de298aa4bccbb146151fe5598c3b1525513e54b8c3b15752b46568941f86f20df4523540f95122fbc53354098b423ca486c941b00215006a7285e507894e3652887f514a541fe329907ea707210ca27534d8c5e194ca5a934ca6f3299c1f68a88a65705441e552b3a58e456c5f7809ca43f15e42be8730a27f1b0c9c48247001d442e15081f8a1173d6466c4c118fca2b125a0ca8707da2992388c70f1a5616a486d8c051c362a42196c32d12f644fc93f432d907a0cb224eca892216294a24dc2ad0795009e24d8859004e3084015875b078a054ca714027804e13bc24e86eb1906170a278c83b0bd1127e4bd913f12dd0cb600782392711009e5a0849b10b2538466b886108fa009c19685c526550cb64b6898520c6260a013cb41093a009c3af849f00d601a424d8861271a2164a708cd70e664de4278908b065a0f0c388808505611c461e18cd703de4f8a196c75f08fa0cb444c941f0ca61c444b5897d182225b2388c6c3001e091c153830b07961c442f1883ea1171954a25869511264aca278c49b10b253849bc849d0ebe127c294938319ae218423e87331c0e487c35f85c512fe1e643cf803b12d600b400d8037130a1f84388828f09e2482c4c48ef921163614a4b5399a8122ada013c0271682126c430885929c2335c23e8733280217149cc5401810a021c041940e89e350941b8838f29bd009e24d885929c24de45a0849d09e2127c034886127064e3466b847d0e661d9401394dd0b8a45d4314940124aa0a9c11c830b061a4d4ca01882ca6f3054432b85ec804f) (q (ReplayFast.packedGroup 6 0x1b9ca47849f2802127c55f8ac30fc62a343998a57063637b4a4a449f8dce0cb424f948f8f8e1ae44c0449fa91e0cb424f8d4f87160cf43748d38893f500c24f832d2962549c31794a328261aaca4a87a3172a1ba430f834302e6353c2f65495a9520cb2a47c49f292a085c71b948ea953218460d86191135525624f832d1836523c44a940326de500c5758a671bfa2982a47d40321d94fd652192ef14b543b66c994949a9f140c3bd449f865a127c5ca814b0f8e549c1ef83c493031bd41b1c21916163c7a196cd4f20fa353c1b18ac5065a29f455f89f3137a289c52b948f29521f843f787ed13020dcc1c5838f151a29041e8831b109e3fbc21d91db0f7a0f9458449818d721b9c9c990ed13024fd43cd8219042248741b489e1067d52a652b8a7d157e27cc4de8a270e6652a41b9838b071e2a3452083d1063632e47f7843b10621ef41f183e51eee313458388c5114a2d82a54c6b90dce4e4c876898104320844914897f0a3601b4067833ea91f2b1453e948b957e2b0c9d394598fc63764355877d07522d9a6a7c363065a523c700832d06c629f4535832f158a2afc4f989bd144e295c1be8b1707ea0fcc7bb8d4f0fda23149e1d1690c2618446264d4f957e08a41be8a7d065e1ccc1aa8b1707e60fd44de8a271b723e3438443639a9e0d8c83ec21724f90d8e83e8d4f065a0d8c3b3507b81d600e24c0c6f5068220e435d86bd29b10d8e26386e720f60d8c55e87eb10d2219c1ef941526960e2c9c986b921da4fd437a836b06d20864108883b13c200e405c93e729150d8e35c86e706c61f844c090ed0dea1e6c3cc8219042203f428d806d27860214a5e80cf22f14f0e35c86f504321f843cc851b00da0844876862f10ca4e2c3f593e724fe54bc4b749818f461ba481693691d850d8e35c86e70e6621a463f886707be0fe41fd89810f4643b437a8219042248a428d852100da54dc0a485a306c541ee39994032a4e0fe41fd907b1372288c55e8a5527862b0283dcfa907f60fe4a0184c70e663e7c4c087a728b22aea4c0cf771f3e213c426882b0dba0f5429a866920f625444a988c513022c1aa2ccf7707f60fe43de87a713d626d477b88c51cd2184c8b453c39ed2324c50c833716cd41f66a7832d20fa1d84a9e507d865a29ec6a78767148a131c53b87eb1406266437387330b8e21a4433862f20fa314c77b8a7327861e8c374882b26d23fac53653c38d7243b437a8219042248a49f389670a36168ca97806ca0fb29dc3f58a03295229e411386ab0f4e324c619877b113e1b74231852f123a142a6a7c32d0dce1ccca2c87611a9e41f29c9c6e906793c5e06883449a9f353c78b8abd1d2a29a278bd3c3272615a44328f170fd6299278bc7e1065e3c5ca9d87a3200621340ac87eb0fe629441be861120ee2812a9dc32f0d7243b437a879b0f320864108828f01fa146c1df9395010a01b409680cf017e0cfc06a83731ce94f0e575886910ce290c4e6899513fe29941fc8f4d1ed24f0c427884d10561b741ea85351cd14f0e53289ff132a273435c87a30f7a43b437a8219042248a44c4851b014601b40ac88bd1fc6229c3568702a0fb29dc5228a5919ae1fac50e883520f9353ea018d4f27864dbaa50d3f106fa1e9c52953c3a8063ea4a938aeb14ce27344ca89ff14ca4fc43558dd90dba4f0a9b7ca77148a29e49b78a58a8b30cb437387330ece5284a9d953f28b22af2a9fc2170d721bd43d1902d1b5e0e5c7618d92aa5b0b147f153f5a12a54b412293f4a0fb29dc5228a590fd608a4433907d06a92c963d18b24aa7b095c3998a6f14ee1fac50189d1068e21a44338193095a2bc432687090d5e0bbc8c0553b94de29dc52c87eb10d234962568d2511cd54e606a88e686c720fc06780bf06c60cfaa9bc083003202141c594b2aa6b49fc41f5533a2ca20faa97c1490bd554b60f99094a9333364a23c6af20013d461138f5090df193c43753c387a60f541d28eaf1cd14d5652993551491335e522837d14b11b9e3738026865b127c374832d2006052c9f083c916821e3c3178cd70bde16841e483c5055a4f0a5a0c5ed0f1e0f22314c86b10ce1fac5a0432d893e1ba4196862900d215142a88cd727c918a63ed8343067a019c16a838f2a590cb624f86e90e660cb43b08629288e1f6c03485450aa2335c9f1544780ce0b5468593e28c5318a43ed80690a8a15442a594ad2a6252b4a0185ed288e5262314c2d507860f7ca9394ac865b127c37487671c0254bc3ed85450aa2152c9df8629065a54c631786deaa5f019c94882d506860e6ca96cd0b01a554ae1b8836b0726537a260c2d50785119e3c0877d08ce1aac2858a1b1cf50cb666b85ed0bd205442d084c10afe0cb2a94ca99191e2abaa93d40310d1503ea078ac4a88f226434a85bd288d543e54c95038c122a429e0d3c1164153d6a7a93a2a9cf12b454c54018ec24efa8a0c41b0832003a24fc49f22821b849fbc86106864d1e2f98b26a283127c0138d390de93cde1ef93469a73218410c8b0a893f009c24f86b91e6e34e4876897f0b464fdc86b9401270e06a496350ed8b4243b279bc6b90b8a0ab479b851b0a421e6c107806d1036052c9c3849a9a73127c35c80270dea085c10c8211212a34e487691410c5e435ca7285d70bca53f46f783c527824f0e1ef93c29a7316842d1927f29ce) (ReplayFast.packedGroup 6 0x8741ef941914c60f14430838d02962a1468d8b6518ca18bc1ef941914c60f0c1b58b3f09e156e62cc84f896832d0454288952b72225430c885e9683186455987eb18fe29d4ae28aef02962e4c5a055c58c322182ae1c949122d56e675e8aee9a430de41f58d20967b0a3c59e4d0b854a342aa1ecb0b10ae0c9422851d585fe07cc12a50ed82a6021a6c9cd93287a29b2684cea5113656d4adc4b6984e20cb43b287331a120e5c5b48d6921d9470e1cb90edab76470a5b4c2711a12415c1968765072e1d8c263873321da56ec43087a323821b5c5ab86a71436279c555933f147640ec433916d23aa1fcc5b44df5829637d4ab255bb872e512458550ed809256b47528b0b10ae084c192959306424da410382549a1309c4196876521da226c684885ca1db09c430c832d0eca1cccadd90ecaa2f545c50050eda80635a443087a31b1a1b5c0fd927d21da5706998801302a63fdaaddc32d0e661d943b182712b761864adc88610f4656f46c881fb04122d5ca51927f10d618bc8dd85eb02922b1a6c8d27d1b2218bcadfd1bb10c20cf41a18273019e05cc56385ed0d8e1e3c0fc55bd8c3201a443080670296554cab28b4106020ab43298657245556ee399839b2b6a56e46b48619238721843d191c2ab731864adbcaef10c156d62de839b01a2073c6fd55ad90c2357caa2c0d115dd342675294031616084c42d927d05aa549c61e90ec84e309c4562832d15722afc40987331a121edc35189f3137a289caa2842f2aef213429c9180aa8b09c4562832d15722afc40986a30f6e26f4513876504ae1ccc546953d2a3d55062c8882aaa3f213c56a883707ae22f40f188fb04054606427884d0592184c830959f189909c619682712302543655987eb24ef4cec4335181865a09c48c0950d157946067f095a890db337455e4271865a460455987eb10ce460419687650ec621b455987eb0e6609c455987eb156e28e443483df072e193c326862f2a8249dca8f8a751f3a3ddcaa2551f872e45eca8f95152aed55063f5886907be285c4d68a631d4e037c6dc8bb9078a16e450c812d066647ae06180b084e30e5c39981d30b7a01240958129018203542d685b908fa128c43495ad07be09c42275181865a1d9443691810ec62af43db91eb0e662134427886710d605b43f987f12a8228ec4d889e7143641bc2db818f01b2281456e8ee92afd55061cb81d30b7a012465f8128a3d72af433384c70e66193450d89e70c9e26c43db884d109e47ac3f988c512a241bcaa091d78b22475aad9c5f32b63160434b51eb82da20b44158869058a45ac29a91eaa303460466e52d784724b5a8c0cfe10fd6288c4f789b90d460cb43b282571316366c2b2864f096256bc8c0496180be258430a52778b42168c93b55ad8b7a56b28c0c869106e0bbc0f39180ab5f42cc57155ad872e074c024812b09f203442c08599106201b41869592ab570ab40fc52038c1a2132436d203065a21b43b2550d8fd65432436c86d2b532acc55e8b85980a33f2436c73310da26b450b89e3156e2aa454293370fd62134413886910ce1ef41f7955090db3f8455787eb1b36087403e934b01aa18a45c2886cab471b1c0fc52038cce0cb43b184c70e66480c3178cdd2b45480e333832d0ec6131c39992032b472acc55e8a8719fa18443db89b113ce286c77c9105109e3fac41588330fe610c4aa0886aa4070cb439995a324063f84a67ca8b299e29eaad3c177067d56965178a31172e28fa901c32d0e66480cad1cab7150a1fac77c882710ce21a41f79544a4071a8c19687330eca568c590920322ea549c36b83df03f60f140a59330a4072c848dd94dd04120ab49019330ab4717cc9f395a18b56084c642551f842608249f3951f16425372890c6a3106e0cd419b953d0c2631344a3959f16062054890559f890a20dcacec337066a2c0aacdc0c127b13ad60d48eb4ab330c041e246838d06074c935559780223f9aacac01301a5564e1cb8213050556466858984ab1f242c174558d89163f22ac5c90d123a56261748c66ab0f2d242d855859616176415283c8ab0706ec0645581852e142c3c1557f8f861b5c164884eaafb063c6c5557b8132024c25684d8aaf3159c2ae8d42aaef034c1a25571a7ce55c2abac1cf00d955ce0bd93e104f60cfa95bc0170d8a4adaab8c6950d36073c2e14207840e0a8c16e556f8d8a148c4cf556d94ee2e5c543556b94de2e5c53f55698c12260aab3d5650a361e7aab2d20300d9558e1528b0aa1bb0fbc86e55618ffe12cc381555f849e0da2aaec349106d556e31d8a12aab3025404b8440aaaf003478255558ab21c0a7bec6131ef9554e1e283c3029655224d1c6c51345441e04c8095220e284aaa8c63f0c822b74583860f07b22142aa7c53d0da9553603681d12a15552e203917b07865526152806c8f2f0f643cb8850aa8f00d4019870692bb2c2c9414315862a2572aa2c9e3142e26b4aa08f818c223e02671c73308fa338c0135543960e24a475b8adc961b0b4c58650dd95aa4372aa0c64f15ba2c1ca9fc61320862142a9ec48d0f821b52a9dcc7f14e953660dc8678a963158483654ad832e52a60b881d4a92b0cdc50c548f987254645a2540181aa2e2a6f6d2bf06d9353e1c38a3c893f0e0c1c28a2a865b0cb4373948f1bda380424f832d1bda353ca564ded865a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12149d25383a5ca108c7254969825e2df44498b1d0eca1ccc671896922ea35a46718257272e531c28185f30bd217b48c0883b0b424f34726881701124e0a9e6d2e52b862232671cab3150e4bc453b4969825e2df44498b1d0eca581443c8871101a199c12b88630e66171c8c08ce3135a285c53a8a85279a3ddc56a86110be6017c8dd89692a2e05fc37180d52c3b16dcb0dd11b0ca1338e40687e10e661a8c8d18ce30e06087425189a32a2e0dac37192d504f600e436381f90f2a0a8c9f3949aac0b04bc5be88930eca095c3999605108646068c09619935a285c53a8a8502c2298ab02c12f16fa224c58e876504ae1cccb025617833606940945605911a46044d68a1714ea2a149e681610be6298c8dd92e52b87108ca8b51818d462de467e95472b861edc4098d55205a14e45039180ab8733f43518a031fb2204c427951f1aa9545e913809d2c2240b26c8ccfd27992df63b282570e66171c44e842f16fa35a48ba8d91157a2adc53d8ac10fc62d0499287af0ef61df4415882d0aae41b414895c3063936465be8b1d0eca04bca478d91102e1f84a8b883d272a0824a285517a2ea21342f993372a2e5752a47d1751ad220ec42195eb170a213499b87e3291d2df644e8b1d0eca04bc39996050fc2203443c887116fa26e44f78a23157a2adc53d8aaf1c961a8c8d18ea902fe1c0c10e8c2714d20cbc6dc8231096612c456e8b2d2c2b04c43dd86d72aef0b0c41653d38d4657b25bec7632c0a1f8444e842f0eca1ccc5c293d316fa4cdc7cf86a316f21edc40995472aee35525bec4c70e662df442853d3a94a4f4ab09c00d001e58449ccd56910992df61ea83d3109a2df43db8a1727321ef445e893b091e118422e8702ac23003400787b712d9583e1649060ac0b227458e812f2c0a2af455b94170d462234b06c8432bd9581644e8b1d0eca364441c883b2ae617ac2f4851b28ba1cbc1cb9448970b2e1455955e595b6298aab9cb152ae618b258ac51b162936463b2812f0e6636444465417882a105c725539f864a113a6c8c89d082a105c22484470022003404f807f001e25b401286a3273e4c2a58ec76504ae1ccc2e385552c0a35a48ba8b1d0fc2364455e8ab7158257b49928b05169a2d048558a01068e41b40f28233281b24244a74d918e661d94b028d91025e2c743f0889322ea35a412b94c7109e35dc41b877d075229d450195e4963b04bc3b18d910b2e224cb0291751ad21ccc58e940d282e582e2cb808b0afe4d74a5784e702e21a5a58ecabd156e2b043f18a0119ee140c58e54178a064e5c4278a8707a229da9cbc84f184a35da6c8d60522ea35a43b2812f0e66171c44e93970046582ca0b95ed109a213ca5283d31b21505e4218391111a44242bb93a10be24e8c0ba9416ac1735a444e917510f24dac22395eb2bda21348aa9336ac0b022c097880b0a425814b0489ab0fbe20f4576960b11263fc2b05c12f0a42202c04596052c1226ac41c888d0fbe0b6c046876524fa109ab04c0690aa252bab03c37306dd5816290812f1016023404587990f3a20f407e93b2ac071084a8a8082ac03027c80b915aaa273014ab64dab88aa11441cc8dab0bd617c40bc9512abff2af4ae4ca7b15821aacae455cf950e29dc53283d12b9d57f60c88964abef2d9cafb55fb8a2601b2afcc5430be157deaf58a5314ce20d458b55f5907a1b849da55f383424d9215bc6bd056d57c635c93872bdf1e6c07e86f49e370f4481683b70f463c6aaf6d5c914f557ae53c8adb14cd57a619a9352abcf30544458a690fc23332af2cc790f5a469440a91512a3d55ee50d957b1415547e29c82c902da547c83055e390862e02af0c5b30e0d577e007801112d9491642192448ac730e440a8c790f5a4694011853902da0b241e18c4d051e251c3be85630f055776aac8a06abb712b447395d98e0e575e1a68836abab27c456050cd90864332ae9ca851552298c8a18a38aba335dc53395cf865e0ee2ae6c423110d50162128e4aa4735014a52933713e21eb481692391505572e5448aad147a450c53355c995b629a2ae3c6550c36074434d55c582ea17c42908e4b18d3003c63455c1883e36cc0424e8f90863a3a929c00d0022494aadecc3b157950263628523281155ae0068d8ea4a7391c4c251c39532543cab55121873604ac13e83449ebf105c32f888a934716844d14e4792ce2e5c00c4d919f264cdc6028609294a284c8904d8f930a259c00c9569172d362652d8a6d1e42291a684c87b24a617c25dbcd8912292d063f791a305c620b2278cbb70b6d0cb63f7881d1ebe2b72138c2a51a162c044bf412f825e13c41968ab9157e1a8c13887650e66470a097c4f116822ac41968abf04e21d9412b8733151a226c7528ac30fc62ae43d289f3137a289c659937d0f5e20b44158b05090a0c4c18c858703be080c47b88fd12022c0c46288c1025e08ca5a0c2710c322d04632c89510b92d0619684f104e21d943998b412b8a2afc55c86a30b8e319453e8ab915861e9455f86a313e626f49be848d090a32cc41b8d8f03c60cdc5b78e470a1531966c68ab915861e9457c81fb2b812da60fd8cb2968309c4196876309e2571457787a30c322ae455f86a30eca3424ade8af903f6364259fc183037d13c6196876504e22da4a868ab30e662d0455a861920ae2a145828b6518ca) (ReplayFast.packedGroup 6 0x210c5c291e11139325e044941d192e20ec2d085a3272a2224935889d2192548a64bc6cb192e16a4428884d004614ec16693e926de0f547cf8c33117a24ec55d95eb0d5a123aa0ec6a1107220f4a8880b906e257aca918c32992f17cc60295d50bd21e9ca5040b98172325c2f885430bd536ae756876709864e643f089690dce04bc39985710af6305c6d589b914462af453d8aaf14aa2b049b98cf717321aac9868f691086087441b833714320e3c31e8cbf06dd36ae2bb808d01161f843738fe71b564e8493594a5180a57546ec86ab16ce1e9c7da526b909a1e8c9364dab8bd217cc7f894c7064e20fc438887f1b553f9e41e86e127653ab626189690dce1d8499a950f298e1a041cb9516982f170493544c392d2130c3b09399025e203440587e10e66305c4dc89ef14462af453d8e4b14aa05fc7b48ead108621c443f8a69279e579c197837d04522c5c800870907e612cc66c4eada7321f8460b8abd12d2130c3b08a550e663da4097880b101a392c0bf8a7b144626e43738fe714d20cbc1be8229162e0d5438483f31f19305e4b484c30ec24e64097880d10161ae43f086e70e66507441d884310e23ab4af786f501fa4a6c580879f0a36084410c808300da053c06780bf01d2305c275541d92d2130c3b09399025e203440586b90fc21b9c3998ead2bde1bd407e8b01107e168ca024fe78d721094444889d17c216842d18e19098a020c2e0804b09f23acc2ce87c90a921bd40f6952a9d5b489c04f8fd50022003c0068fe71b1e006cab48f05006e00b47bf8bcd109a3d347b4915b0f7a0cbc1be8cf914391b8e10c8eac898704bc4b487670e66095c9cc880d1016130ca0e8abd1c962a6453488e7084a210c06a86e289871b9c097880b101a1d9c26189a30d7257146a595ef8f46400c3c3884d028a17cc2f655c5801e0034ab48680ab7b085475654a18a0630929ccd399025e2df453494a114aa0df455e822914f60cbc5578a2313de26e458b83f507e60d5407188370d5a1abc4518a191e1216d2a50d399025e2df453489690e66095c3b0941d95322af42568aaf0b1e288c4f789b90b72039406f80e31a561364ade847f008618e457188b10e0e1abc5815399825e2df44b48733283a1d849cc936f2702548c8578f7f0b522134a6583d3004614eca5093f1074630cc55d8a1f13d6294caf594471179548e3049380a9974dbc42694a127e20cbcafb8c3315754dbe9b78a770fc629e29ccc12f12d22df4a6586b90dce548c9cc888d107657142f985e90bd646ec28d95ef01124d94a3986e9068557bea8586e926be400aae2c6b9109a1e8c3cc879b2a16146c291829f05520224a39806d010a033c19f80bf073203ca9ccc417082a57c4008800f001a1e8c9cc552392d204bc373889d20d2222caf887a30dd221342f985eb2be60d0aa65c6b90116023429087a10f320a3c3d1900329960f7c446883b2b8a2bb2a65c84d0be6529492f85ed065e04b41df541d825e25a43b3941d2a1e532ca8786e70d0220e4a8b8885088e2232a87d50f180a386caea55178dc20cf2340c681109950764b486e7025e1d9c700941caa171ae4af75473a87251cc04253ed910a223420b84150892111caf88081001e003437493eca83b2df444e888b2be21e8c5668c45283950161088082984b1aac612536b940641828c0c84d0f4653aa683c521133d338e80195f096fb210c9b5888c856f3ab437a82b705b925a609787330eca095c4b48b7d157a2adc3518ce3215650145c295ec99c72adc351960d11092df6097876312d22df43b28d072c0a1f8412b87332a2e338c8c088891076548c40695c30396542c1928454aa4735a48ba95eb2a4621328c0c309082e570a671d18119c5570e913809f0022570aa8bc843182a222418492db084a545ab02c08b101615dc8ba884d0be654249ae93cd82e252ba683c12f12d21d9412b87331116221442193cd2c0a338c7af8d06ac0b46047af84150022489cae1c00f001a456c4b69573865e26ba9e6c12f12d222144218839111641a43b18b7d0116023421393cd22ea21342f98445aa1217ac222948fa6ca0cfa9e6caed0c2e42d25bec9690eca095c097873316fa26e44f78a23157a2adc53d8aaf0d464f343f08ea923461c0ca028b8514d20cbc6dc8231096612c459685b70c7a5036b0a8adca80b2adc35187e12346171c2aa880b22ea2b0499295ed168231243bd83470466503483653cd8d46222c9b595ec970b210c444830928092df64b4876504ae04bc3998b7d107220ec421948f170a55cc3f0887f101620349e695c32c0a17cc99b91bb0bd617a440991a3029e1e540fd821d03f2020ab02c5ab1b56030413b8342aae704bc4b48b7d1076523c41c8765111655cc8dd8aed0bd617a40d093650a36584c9c392470fbd42d629089aa96fb25a43b28257025e1ccc444888506122df440590b5279a105cae1c0112c254f368c08b84a16b4b6c212961296fb2e148ba9239109a3054a5295d5202e497a58ec4b1165925a64b48abd156e1a8c0978b7d11262a2c53d8a2313de26e458e876504ae1ccc8558b6f216a210c534837907c24f3491250b5957a1a8c4498a8b14f6288c4f789b904ae570c3f088790e061c14258821d244a42d45345225865e4892ae1c6a3144627bc4dc888d07be4e0c534832f06f2488c9e6d0490012)) (q (ReplayFast.packedGroup 6 0x20f4585861f0bb61f3c3cf80fd26614d261408273230217a48c1c78710c1460613985f32b422c2a488c43b087a0b840c08910a0031c14559428184e604bc1408f8b91223a92140c273050216842d1876310c22bbc56382092b7d3c8628d87989e0b14e4aa74763907a2c2c2ed899e850304bc13987630502210c261888d15da108c21280811f15362604e83e122b5358e53a89af14ed33e624295e885030a042f591bb15da17a44308aef0f161e3c0a28149158e003c11c934885033a940978b0b0c3a187c42b8213004e3ae467c808b0b3a460c4d1808306860cf406682811ac533e61098681111a20e4a2a8d07001a4cc2340d3ff084d130e5858445842649f2139c12f0e66130c33382730d021d9c2638445137227bc5118abd14f6295456093730fc61aac8648a8b07060c6c7f9882d19ee4c3429b87ab0ab216444a88953118a2c1c1f2905492d3294c7f98a88888b25a4261868104e61b9c09784451fce36244498cf9107a20ec8c088892652393267cc12f0d021d9c22284c312d209cc6c4889321923c147f387e10dce1ccc7bb8f9f1e42222441c91810bd217aca8485030aee05c40e981551c6a00540518b910a4e14a4800936f157627ac52995eb14ce3da4309883519f14dbe7bb8dd90f4e546c0b6877b184a0a5462686b113ce2c0a800cf9f1eee532c4288c3307460f5455d89eb14a657ac53388bd1ed24002790c3df1c9a532c2bb8dd69b133c143f087331e424dbc6c494d7255a376421883a316ce2a1a9b7c5a30b4220ec7f394c70be64ca4726942528ce4d861c780f0a653168c2bb93a10bda08449b04f219e0a4e5c7f39328888b25a426186810ece09cc0978f05088a20ec834888d11260f7c7908d89a9ae1e9c8168a87159a3622790c88d07be3c149728423298e17cc79087a7205a2a1c04e8c250a06582a790cd771e411116097896909861a043b386e726de224c44588851ebe20e422291818be646049f3536f825e130c13986811e0a4dbc4219397a98e17cc2f4850329ae1e9c8168c25150d4dbe09784c304e61a04782888d07be4dbca6385f30bd217ac281812d2b9e574435587a7272d4dbe0978969098609cc9729329a7d2531c2f995f49e43294c9778a889e0b1ccc9b78a77148a29e486487e30f4e1b8665c8a6c8d0325a43b082730dce1b847f38681107220ec79093348d0325a41398761266a09cc3708fe712d21b9c782883d0b46085c340926ba6c251442f68577102d3c1613986e11fce3c1441f515f8af615dc23d80869fcf022c04488169e0b09cc4b486e10d76130c7f385771e0943264498c148dc325a43b08273266a25a43b082730dce1b8441c9485042e1bd43d1833d072e213c1e893329e43085c34093b48dc325a413984c30dce04bc442888d0dc23c8486481a122be16842d1808304161bd4935937f0a8a35aa935c61b2661457e0d089690dce1a042f550c992d2130c09788930dc23c84040915f21920c049ca820b03f1457e3708f21107d1a062f98680a19302042138f8b9faa2e02790c969098609cc41e86bb0d7a3c840d093c50be2185c2934f218d763f9c782c5270c2e57d2370c12f12d21b9c261889304e6022c04684270dc23c149d0820b04761bd40fc82d505653c16045808d27d2109a370c9690dc249f2706c89322bd09ce09784c312d21ae413987671c1a1b9c864880d1e0a392c75686f525363c84421887110fe3e2c9e74f2192d2130c864812f0d7209cc3b38e0d101a3c147258ead0dce1bd407e8b01107e168c10889849e0b04bc864880d0fc2130c4b486b904e61d9c70686e70e663c8441d88431e0a3ab4a758c969e0b0044913809f001a003c8ad8f05006e006c1be832f04522b6c58b86af07e60fd43848f8d06a93c8609790c9101a130c4b486b904e61d9c70686e71e4249ac2d085a3010649b4756d0030f0e186c756526b8dc6325a790cc3f244e027c0068f0524d6224c60a888922b60f7c1be8f20a4d7004400692271faa51bc04e837107a20f7c97750c9825e130c4b486b904e61d9c70686e7265243249cc883b108649ac9e787c90f96224caa65399910a22349c18893279d4ca635c86e70112542c37490030f96186c0a28c97237617b441d85a30f1e4b949948082a19304bc26189690d7209cc3b38e0d0dce432441d926b0dd2400c30d93b4a4d71ae437a87990f36542c28d852305a651cc9f385eaa19304bc26189690d7209cc3b38e0d0dce221444688932be2338c04087a30dd2186c8dd883f0b464d842f6878f03f2259c81680189c1b202c2908d0727ce582a704c5f1286e514a6d5c80b1c11325e9f392170bd109ce09784c312d21ae437395bd27ce46ec64b8dab1076168c139880d1c1a020c10586f520061e1c756c1450bd9383661f8fd51c022e04a3742739b56168c41d812f098625a435c86e72b7a4f9c8dd8c9727da2234af886e91c1a4dfc041878f03f209cc9c94e0d8d72020493e842706024f726d5c12f098625a435c86e72b7a1d849f391bb192e17a42f5851b242e4d942cd806d2ae205240b888930d2e170c6d58e0d101a1e1c61f88791faa51bc5c483689c1b2234af886e9236136ae35c884328de0214105926528bd325e373808b011a202c290950b1c1a17b437493608987130c9cc87e112d21b9c09787331d5a1d9c2638dab1c9a205c1838c9726e6) (ReplayFast.packedGroup 6 0x1b9c37a5645961617aa71ec28d05120be412a45d78bae2c2c42b8e3cab0740dcac18672ac870864a835641865e29826cacf0f1b2936c606680d112d62e546d8563f88464a82b1ec7350f4a4fbab1dcb2d16094cbe816932f109958e650087af0a1558de55c87c7158558d666e8ac4ac671f1c77180fd0f35394620a8e50ac630034008800f12f5550e2a5859ca85b50b40a29002a22b15a42ad882e8e771cec88a51699eee45a2692c7431a4953363d28d309a671d6469953d18d8a4f42653c845194d4c8e1a980e501c64c8a934cc5d24d1464e8a891929e23397c78854c1aab2550a88ad15122293aee7cf8ebaa8d70cbca354feb81323faa6dac6bb1b6950ce03394c09e0310cc780532981164ca26facdf500d94e0e43194329c27210c9c14687a2a2384a235c68b08d51a0e3438682a7330e2c9cc4b418e6a2d029b5c99926d50c7e204831ea71f02249c7444d889a5332a1ac1a1286949560089254a53f05ec94f524184524902b09c7371de158463579612ab8f0044b084ead8cae3ab26cecd9d1835564e2088c2695cf4e845735537810e54da9e8c83d27a1519e2d09466a5ff005c97f530d8d564c32985c749261548ae007922aa07b17d481e54db9126571a706c65b1c1952c61929592a8eb1be4a3a5451908a536a79ecf3d23754b5642192d4a5cb210c9724ca78d86329a94bc843252d481e35b9206a3cb210c8f252158d7a4852907c841241d388e1d08e22a58b14b4a585219907a51428dac8452369458e0469218a0db14b4836515d90824572898c8832589065e0cb916288db11b4898562f960e313456e9613160558b61ce8c46ac573d742474ef38f76001478185a70c7a0cb477983e3062658a6418866d0881589e16182cb18d619b44194eb787ca3adab12c095012e110ab11c6f70de62e5441e86bb0d7a187ca97897c9dc71f1c77156219086442411d84232549587e31e9615836619cab09c7ef045a1c12b06c7ef216e1c12b05c7ed15b9581623485b50c72143aa8bc8432a2d1fe63fc8231173157de2129226abeb1ae43e383630de157ce6b48836abe320f42d08b52a1d3128c8745483a9062992af5c5450fb157a65418a8914fe579e3d28a24abbf239409e4db58dde36d423d55d19a6a085c146828906460952ae7c5450ddd571637f8358ab7f14e44b055bd8b2220c2a54c69b295217b2addc21116a555c6a0d80fd0f3d30869ce888c88d71a34235850096970cbc1bb8b4a88d713fc2358c20aa9f2abc5548aab1fc22ac28a5c5a30b42452c9d9833caa9b02d40b980d2a01b00542d1900d0be154ae0688b94aa470b6c19e551b9dae2ab2a8bc88510162e12a88c8a3122a0c72a87c00d12d954261828254a9d71fac56254cb8fd62ae2a2bc08b28ad52be2a887dea9431af441f4ea79d4e2ae2a3ad4030fc62b0aa37c56b0a7e166aa2fc48b153534ae54c848b1a5550de0c18672a84b0034aef4c7383f631caa0ecab51bfa2aa2278ccbb09e14ece0f6803aa7334afca12536f811601a430b8513295d49ae7f38f5ea46317a491885f08eff037c1bd835485031ea4626427f9616176c3e7943684e746eca2985ea841f04bc139828122461dfc373827f107a49ac7f3936f041e2c2c994821128a2205a107c7d3041e1bd2935c27f107a09cc097828122461dfc37390691b3a49ac3b38861172a1ba43e88d2f068617b46b580d11d6615cc60b526b907a41a46ce883b111a168c2d093db283a085c9ce86f50fa234bc6b54d9d9616215ca75427f84e604bc891877f04fe3672370c6e1148909fe09782730502448c3bf86e704fe3f9c585861d0fa6086437a86bb276640362bb852684ff09cc09791230efe09fc6cec5eb1a5f21845ca86e926bd2cf658c8a3c8d032ab40dd8a3c865729dc537900d14f10ade10b90ba84ff09cc09791230efe4f6c3738b0b0fa609fc15b82190dea20e435d86bd2a2e22341a1839f0d02033404142b796161f4c9ed8843276a0cac69782b684ff2c2c3e986e7042a1bd441c888d27fe0adc13f95168eff1d941408273025e1ccc3bf883b167a224475e888511123f9cadd8e4d0aee52ba59ec5a3107a367459e8fe726de0824935536f8b4616849d09474967b168c2d0883b107a35a444683df283a4dbc9cc8837065e299453191650fc62c145a6820916794dbe53a8a7914da29649ee8c4b06f242749b7541d9076507401c803b170150761c6918184120cf26cecb0b0c3e084c998477f85021ccc6ce91810efe17a26cec2811b3a3f9c3b2812f108650742f585e90aee39349c78816a83b1d942618272a7db32cc54253dd996629d26cec28104e604bc39991810bd617a46ce877f8a061dfa4c0ca8906f2299a3bfc77f1ad24e6441b832f14ca2604531477f9ad229d453b8a790f4a312c65987e326de0af43bf5181a3021d929b7c0231ad229d44e88a77140629cc53c8a590f4a12143f18db916822c145b78ef3165a18f42db4d9d90864dbc6ce8155278b3634430539d81164e729dac843084622329cccd692bd54e5e2598cf6a6df210c9a4c4251119352e04580150a3a05542f849818fc62802140c27305021d943e386b90dce2602140c27305021b9c3e386b91a950a06139812f0502448e30c9122850304bc140880d101609cc9a485a10b464dbc9cb8083041256fc9985397801e48ac430536f8b46))) (q (q (ReplayFast.packedGroup 6 0x107c9de429d853a427a10ac2150ec25af437b86bd0d760b54ac85789884237cabc3ccbb14d1450e1bf9142af0b1adc6b0578390c25df43ec578183623d2abbfc42306e15de64209778aefb491c430577b8a7214cc33857798ebe0904b8986c30e515dde56086a5156d5dd625c847a96572af45958ab6aee73584bb8c6c10d860212bb7c75f05095db63f18b05105a0b0c8fa576b882a20344454bc795322f1c55b5769829e17c2bb3c6b92d795d5653b975514c95d964628f849abb3574421915aaec729dc04f97551d1e2992032c21900c95d8655d8c3915655d7e39b874315255d76abd8d691362279c54a8abb15562acc2c787a519963cd48f388330cee3c143f3975b83663302bacc84306e15d5e1cd8daeaeab26c450d8a8702c22af2ba9c417011d4d0642093412dc15d4635b96df1ace1bbcb4296c0ae9f1d4c549574d90822234ba684230486492c2b9872aae9b21042138c2129e55d2e3a48ab6ae93295465c8a8aa103210404581a1084a42242f880170d8211cc8405529909a54a2ba3c8411022483cba2c885082a2272b9aca4f06fa298aa79c8411022090439497350e5541e65308d7515052d16420865d0cbe023a572c6c115ca00424d9d4f30a0621044d99715047a203c83c49b3908253d44be89b30fc22d12b85c8410d825c2a5a2d425168a392a69fc1c71a7d5d0e1208e62ae832a4c5548e71149d5cfe5568ccb152d5cf65498ccb15515cee25c84f6ae730904395573786860b4c1e44c21901e3082b9ac6c1097d5cce3608086a6b3108c9ac573188462f2ab97c09106e125be35086ab1e7225bab96c65d0cbe0042b95c00d00220092b94c3df1b7936266c4922699ff4e74213808119fd5c9e32e8bbcae4b10545e5516190124582b91c80721695c8625f96e0ae3f01ac24c571dadbe11ccb70529da53a0cfab8dc7a30dde45d2b8cc8090f415c5e01e803b010a5bb439586bf1031327664e8a88ae2b005c00784bf10221dcab89c811010a12e44e75711ab4e0762b87c41f241d5c36b76970b2de2483c008570b901e12f43934bd185fe2f42b84ca8b07da29a2b83c5790afa1c9ab82cac31572331454d57039972555ab80ca571b2e2ae2b75d1a52dd55bfe3f28a96adfb3b0455c4d1382a6344c59056fb8a42201c67956f7adee17b2b7cc5770ae6329ab7bcb0b2deb0a841e455f9897a11ea689d5f91a253a0e5468e8314ad5bce2d085a32dd95bc6b70808116861ca2b77c7e514015bb601d803d0e595b9655696e515692b9625e8ae4add73b1454b56e9811a022c2d094f30bd14b4e9698ff89dcb3b945584f599616187c57782a51eb15b9eaa987cd10c128965308a5d144a298ab72cd29152d5b8e55c933b0b695b863968c3f0e4d5b7e2bb85730e4d5b76394857b0e594e6e35b92ff2d2e4e8459085eb0bd2052c290939b2d81573e6b5814b172a21826b5c5ed1ad61504ae756dbaaa65b66035861725055b5eb5f8a3eadab1aac3be56d38e8232e2b68c6bb0d7a0212a4bd49714b55b3e35d86bd010d35be6b796cd95ce124c04356cb851e0c2aa90d3e72a415b261e5829d96420a9c14e952101095b1e53a8a7714fa3f8453d56c583a205f2b61c6b9054a400c3cf56c1ad7a1bbc2a2806cad7f28ec7f08a38ac9f593c54356bd8de60b6c377544594d6511453256bba9c60544a8a849b0105538e044808b29c55ae62068888ad6f55341a156b58f6e2ae2b59c06900ce1f7ab58c3070f415abe4da89eb143e2c22b56c9ad13c6285c58456ab8aa21f6ab54c81315715a9e11f828aaa27544c55e56a594e62a0c530899714991ce655e8ab70d461ce2accd59907911eb6428884f2baa1eb499b47398e722d62b51c05f127a123ab50c4ff09fa151c2ce549f86a639d4a4f569f98f62d5ab4ecaa915223314556569b94de428c52250898be242242f5447189fa11c47144c9d955a2a5c64e8a3c9d23106474855e9abd22a12b4cca630f4a299ab4bc61f16162e5410a86f08943153c2505695807200ec1b74f599eb24feab49ce1516195a4660285aaad1f14849d085eead1b12145144d019a020d42b45c50b258a2d82b44ca890d0212729f7c74127dd5a1e0dd8a40ac07570400793512c052cde3ef94af166d5a1603480670fb55a0e35c82112b555a06036814b29dd59fe19e833f04320344036567d8f925592b3dc861172a1f443e9814b2aca0f147fb82a7085606a40458d6aacf31ae4b2456779a72428637a80270de13d662ef83c68e7f1cfc85041eb8c7218f466c88af129e41b43c0877b03d63d62b3ad5c121aa580c04f56738be611043378bf310c159c68a284b49abb01fc7ea8d5d22b534263d093a11a1159be18d8a56acdb0fa41898440acd7163c6608830acd32c0c49b962aaccf1e8c3d38aad0d7257046d596592b2d59961f48a18acc7197c2108888acc3182c0dbc1b70ce55366a6c8b06acbf12b469446c98d923ce2b2ecd5710561f8c529565b862620b2b2cc4212c05595ea879603284a5706ae08153211d580e0a8849b2c05543e20f935108420044a8756038112197ca719602acab107c210809ca9c7148ca7155c1901a0aacae086c50a461e82b29cff1295d594643583df1b650a6e362829aa88b51145344f8d81ca3e32b27cfe115094656304919521b559360718b031f09592e69a8e3cac931f1c1b19647abea) (ReplayFast.packedGroup 6 0x113422a4c1fa702307c41b8337065e0cd48d78a65143217cca1b51a9912210548d78397287a216a60fca7709622de2599c891082a2ccc42e4bd1890a1d3451091a4804f009c5e8856322ba2044420865f0cba18bc2db8f930b6a510406a84a32e72307c39596e104961a8435b95ed22ea4e4442690432baa529499b93592f71307e8ae8841082a1ccc3ad9175183e4e4442690432baa5294bdc9336983f5ddc5c595ec97a3158c8ae842f0cbe19743178c1e804f158c8ae881110821054217865f0cba18bc2da84a30ee6307c013971317a21caa013c62f0b6a128c3ad87d5004e1dcc1e281532351307e2da84a310825dccbaf87332dc253cc35b8c1eaee75754b9f575fa8823e4c2db85b510225d7c6e785b509463e4c2db82df15323cd4662858f09522adc33b86b703063984bc38a08aebf128c5c8881110820b7cb4e8a91155e1adcbb98c33118612a46ec8e610e622934309925f043a0df40728ccf1611583eb078cb2ada32ab45448a7922fa2b02b44c18301f22822b25c609206e587c46283d7189953ee5418a73155e501c997833515aa1844a7d55cd90865732602cc052ec158febaf8a950e9e2acaa33c4a31ff946a69ca9771010a1cc423d82ff0bca0f2a57dc2c91251158e2b191a90c5e2bec399873d0ea61d5454a8a51188e210cb1f4c47842e520c1cd80492c952bee2b186cb23520b7c32f865d0c5e2bec4da89eb143e2ab45448abb0b6e16d461d903701aa12cc2588b3b14ce210c211946727d20db41b892dd0d425b441b9838f043a294c0519689147a1a0466780dd1e4658ba59dccbb01ca038c56e88d3127203242d6977b091d2bee2b191a905be18bc5c885b70b6a3e4ca20963b16761aac5558a8714ca03946238afaac7716dc06a82df1086108c1b6837125ba0dcc1c7821d160a51845438a3b14a240dc66a81bb01ba0c6c13086071afa51ec1648a04967746a431785b701aa51042da8b910ac61b2c16f865f0cba58ec263975d14c2299452d903722b2296420f8b3b10e6306c6e797aea2b312c43f18f93172220dc19b833516062864468893701ba0324b1585ac96772cec41f951522b15d762da85b717222c74623c4c715562a1ca4190372d16161c3f38ff31062294418682170ec20e6c623568b8b6e038c0728cbb1f2616d456e8cd911a6250c06484b5228a16b2b1dcf930b6a16dc99997a328e2039457d8b1d96de2c745824afba06e2a542c484a92eb61eac50245638c5e46a456494411ad20b7c32e8afb172216d42db8f93094603542b18aad15122aec55a903716de3924a278a671086108c1b692a1071e1d942e0804b2d41513e25880e501c658bc50c87bb03fe1b5a2b1d1a9159218bc2db80d50b6a2e44a208d690ac62acc5b784b1160a2cb410e8a6310865dfa2b1d1a9159218bc2db80d50b6a128c5c882df15f651046b485c70f5e1e946598c4b03f611f4242856319d6210c211836d25ba0e3c3b285c1009613f2675cf9316f220dc19b832f066a002c532894f2d1630925bcca7719d629622b1d1a91ad22b2432f865d0b8e107c2b1944f16662de4439885ca89f035455e97af19d72dbcb1d4b79883e2cec32e83c516660d0c675833d10c2052c069811b022e550c27c4afba88235a4b4e933328fe5d74a278b790b6a16dc81b87af16de12c43d287e3160a32e44168c49165a0c6457d57738eba53ca8d4d77323524d663998811108219743a987550e924d64bd894f314914d664088841149e29d412087290d4220dc1978a6308464ad28d4d7731022210416f862f2f6e51044da8aad151229e481b85b50b6e128c06a877326b24e544c08a67246e0cbc1f0948101ca2b041a8821d0e621a84bb886b7019a2ad405f8e490bb25e0c03597bd152e5ce48d457bd96b212a484e96aeaf6f5dcc317944110820b7c32f865d172216d42db8f93094603549ac97b714b629b419780e501c620dc35086a50d621accb708a8511461d6c56e84a914fd5edebb9862f108220442da84a30ee64e54a20865f0cba336c9a0575b8b1e12a4646975b0ced41e683c8a72a68316dc06a93590b6a128c7c98b9110222104bd990372f6a5edc9a097392f72293c53183832f794d664209358af7b0cbc85f883706a25eee10e93c6af7321043528cb318961ebc41b8485066e0cbc510935914854d064208a9326821a946598c4b0f5e5dc441b848501460cbc5108a5d1492092c5c057b789460b7c263858f09524d0433b86a12ee206cc0dd883701460cbc47057b585be29d49ee87a5198a312c3d78a6f090a5ce45228a211aae08040708f4aaf6721045548a730d4a20dc197935914c15ec635b9207048e4eb2bb9c41f16760f140a99772af5f22749228a68af5b03545559461096612c410e8b2d2eb22982b65c82d0efa0c34b654af5989612143d78aab13962dbcb1c91e715ea1642bd5c7e71fe55ce63af9738af53128c39557a7890a2882bd2c73d0ea62a52599cb0b0bb22cca59dc5e316764e52bd1caab18762a42bd0c089011a21046df86bf2de15e7e22a811308a15e7685d804aaf37090c927579980920a1abcbc40d2aa55e563db8a54af272adc5e48abcaf23210c79c578f811614847ff5745ae8a223296ec42325b95e365608c2515795e2e3ad86b72d7956462b9847321114ef61ce8e1082ab01a428b808302a9459e1089166a13f)) (q (ReplayFast.packedGroup 6 0x181c06485aaa78f55646608b07079a10ea9d6ca750e9239247748b072c4e1eec36b5261811a210440883050cba108c1ef86f905be0224bb880850e625bc40ee971509461ccc26397790b7200c45c8926114b227fc53193f515ba39249a0d043079a2c1a930c03106f2038c06f90492ab201ec56e8cd9120e22d40229261176208d49618e971ddd4986aac8a75148a39249618b06a2fb0054360917d0e6144564b78027241e108c182915d10225c3c420808d222a005432e8089011a49844ff8a630e9216d425184a52682299a930c81110822e442da94410946129439593c70e6616d425185b7206e3e4c56d97b514f14456907830510222104bb88b6d0e6125be013920f08460c0418283df10222104442970f011a2984539832f06f20d4c06a80e512de128c2da9115002a168c32e97b3155a491635f879b246a215ca975115804e5c3c907830512de284c4ef83011022210437c82df0112023443197712de21ccc8be865d097e5eccbbc8aad149a1e6c18d87a3222a45bc416517d8b4211cc7ff496f902221042528731155a1adcbd9465d8d6e498201ac4a5278e20da013c65f0cba009c007972d001a565c317803512de392cab48e8922b63574421922722fa4912744c09f001e003401b801b005a3a249ccc73d199616a48a2977b0b5616dc2da8cbb1e0619cc07284b302c628249cc96111cb13a2604f800f001a00f401b801b005a00942d590db0b6e30ec2da8f03206e19c4b0f847d228a5decb1884b30b0213ec39993991cb2123cb088e8892df009c32e865f2b2e00d404f93ad001e5cb4006803d004a3f5403f862f187658c44b7809d27b6104c88894b30eca0e4c2e096a092df18bc32e865f013e16d461d85b7275a0d1c6ae92271086003c006972d206e50dca12896f2cf225f24b7c09f0e7a003c00680371faa01fc4b79159261a4f5aa1bc65d0cbe4eb4421800f2e5a00347ea807f286e25f4752887b06e150de7ea807f2c7a4f5e5c09556a75b197432f915b0cba197c007972d001a1134b96865f0cba0034007873d006e006c31785b701c616d425984b101ca2b8c582897d005a40dc9129227273250943e3958510c14e6607184b309620394571873d0d463924a2793598fde468a01ac0270cba197cacb800f2e5a003401e807f094a00d47259569168b003400793d6806b5cb432f865d001a210401a8b45248b4e6404e4b458cbe19747ea8b4510ee220c9224b45ae5a197c32e800d001e01fc01e84a512fa0d1c6ae9227108200dc00d802d1faa18bc5a286a10d6e0dc41b7942507be0dcc6598c4b106e12342428337066a40dc84e8afc98af4f6c70e9424806b197c32e972d001a003c01a844d8eea0272122c75f09f500d632f865d22b618bc1bc85b701ca40dcb96800d001e01fc01e84a512fa210401b802d006a1f8443b8c1b284a1d243d287af23ce365c41685870632464a01ad15b0b6e038c007924b26021ccca128cb3198a1ebc6259631228a1d7c5109556804f18bc01a8027048a16da013c0272b82113401a8f8b0c5e315c7c6c42f05be21cc7bac6091b0e16ac2da85b71f2619c433985592d1121ce5118abd137229ec4398a68967716d4258873d16de16dca278b3a98af009cae0844d05be18bc55589a9142629845398873865e13c641b86af0b6a3e342db424581aa2f320edc6091b0e3ddc27840358c5e009cae0844d03b6197432f82df113a3a3cbb185b5006a51042db8c3b096612c41228a8314da296c545832f0c123dfc8108b3a848b2e44a208245244a175e534925f172d09165c88a7314f6529481b90db2c3e19c4bbd8f4b2c963dd20edc027089a091435c8ac90d8e1b1404286a1107a21cc2118e8f0bae18bc41c865f0b6e03541b6838f03b621845778149019e05f2439c62f28820b7c4398a8313aa267452d8a87150a16d462b85b690e73ff401a862f05be009cae094411d7a028c32f8b910b6e4bdc06a90371d4a175c43984b309624894a34935906e60e0c93d9711148603346e35359a6b206cc1f280dd088228b418d95ad148521ce3179483019a02fc0a495b6848b009c22682450e6657d45644245804e11341228872a6b32b744708cd50376181c74b8cc1079a110a835c7c72c8d21ce31780272b82510416f8ebd1ffa21cc4ce8a5b150e16dc19780e301ca41ac50c48739ffa00d431782df004e5704a208ebd101a197c32e8b9125ee4d6425984b1244a3a94439953313b649942f087a0a6b318bc81b8b91006a0b7c5328ea52c92175c55988611c921e8cbad968b0b0e159c41552f7806a2aac53084b30962489275ec99914ee29642da85b701c6039450c86af066220da3b9c5c1009638a2122ce8f0bae108c42188610ee63ce414d8245158d1dcea0893e88ac70f347a5444d804e1afc420880d0c5e16d425187732759009e0138563082a0b7c317844d085e3af44f58aad157657542d585b70b6a19cc07c84b303064bda75ed1a90e7a3af28d4c5b70b6a51045994ebd9556373c55e4b3381aa2e44bd68dcf157a1aac5828b1d043a5d6258ecabd163a29a2226c563004e18bc16f93db159216dc06a844d288216d47c98b911ad22ccc5568abb156a299c62bcb6f1c92513c3058c570b552cce2b1802701aa113459993db1ad22b2416f862f183f46a460f444d9122105432f865d2b9a30fc17e83691d7a) (q (ReplayFast.packedGroup 6 0x171c5648b912b523e4c0f5880d276a2cbc95b860920c629d4b0c8a1714c645a47c68acf0c72231295bca7319d72aa4ab98a60965f56a49e98ab683d756a46b49175106e07ac9c8884d2baa529499b87e307522d320f5cd69106e45d47c98b9105be2b045118aaf14f62cbc95b87e3066e07ac6755473811a5b242f4814b1ace5b02a2acb912086313416682c90dad2cce01a95c10e7e2ccc8acc73d24e1301639e8aaa9667171c01380350e7e570420f8c050d960b7c938915926f62cccaea8ac1109a21447ba87bd0f7e410ca21c63d287318e4b574b33a4e21aac5b787e31c3633dc0318b32a6f72abcb338aad13965b5414783c2a2b300d4013841f085e4562599cf9317223e7cac28b330b6d49c65558abd1b9e2aea602c2df159230141959271085e4adc560906315694ade3f18b051b9e2bd455b5271883e456644e8ebd911633fe18183c2981b57545609085156930166028abc967716e41a6c34d0e0d2b3e31e90668e7f00d40139746853b0de45674295a4725ddcaf6403585be009c01a8295053a083c59d86cb27b61cfc5438a6d1506281c4ea899d15121cf435587e31c3620dc197806316de296cac2963a967700d414e802715923e4c5c8820f052a0b7c044808d0b8e30343b5880d1f164ed45438a6d1506281c5428a5b0d46597c724832f16de29fc08f83df27d6291c59d863d115e253c60f835306e633fc93d4c1f8c7a1a8c2d980e30e0e3af45714b3b9f262e4459d860b273130360138d69181a2a2455d841511222d3c4458a6724e21f8450e839714a530366b48f9317220b7c0138c0d22b22dbc3f18e1b19ee2c147cf806315ea561454285b7169e307a8acca8714ee2d3c532832f2be530365418a73169e2ede56d8a6095eb32cc3d281df105a09641618bb706390cae6b48aa9155a331457a4295806a009c14e820f052a0cac39fc089011a203435c87c71be250e4a2a92b728e64e54b22432b806a0a7414a8c0d0d96009c107842f05be0234afa873d06562de48ac81fb042e086410894d714a62c2c9ca8843276a108c1c1831b04d220fc2f487e128861cfc01f84771d6613ec54b5159811a009cb11847d1ace16a42f985e9107a20ec9ca9219111a0c149bd4b799f262e4439e86ab0fc6386c67b8b6f00c63e7cac285b7206e4562195c0351f262e4439e86cb05be280c1958a79098e1aac3f18b6f00c656142db963b16f157d653b8abb13ce286c4d882df0112023497b8a6510864ed42118c3f01714bde1bc83e1065e35cc1a9883701c6039435886b31146240c56e82350b0e5eaa606c027041e57d4555873d14e6284c4d48089011a2ab4a308cf7043a4bdc421842301734d841b885a301710a562e3886305be00d414e8ac9004e0a5440693b524863034b23c099012a025c41992f50cf130362e382df006a0a74013820f15920a5440693b510c6490c3b5963d1f262e442178089011a303431e8639115e33644a78d632c0a298c724965f14ba047c1ef95fd06e60e0c93d8a4319ff012467f411f9e8a3acc6178523098a445427b85c10232047c19f56058c720f8491280072879358e5c88a7514b21a8c7248d63216646161988a2914323af62429604981b171c43182df006a009c40693b524863e4c5c8820f0b6e16d481b8ebd094612c4259922514c651a43518e49181a2b746608b070f761b544c9883308fa290c2c09184981b587c06e80e10be628b4b4f81fb1442290c1cd8049181a38f2b1ecf93143629dc5598a651c920de41f0832f169635cc1a98a3b043a0394071943d0b6a57f42c384a90ace3fcc4188a9514a20c34024839b051557f65c8944f15b9490e7c98b911556284c5398aa925ee1a8c2da85b916de57f214ac0351ad20a745648f93085e0b7c044808d004e171cb1e8b6f052a287c5568a79156a3924b2f92430c7a2b74b238843276a1b2461f842326c30dac9b08370ac8f2e44217898114ce0f84a795243943e3e4c5c882df011202342db9037167603545338843276a108c9214295806a0a745648d690b8e009c217963d16de3e4c5c882df19ee1f8c5828f9f043a591c675863d00f622bc47e8907129e0a5453a93dd0f4a31246cb976d046533ae3f18f9f19ee12c45828d69172210bc2db963b12de5a6453186d50f5e33aab23c02714e62aa497b8cb30f4a309442193b508460dc40fd8503243248c2b1ecf9317220b7c50d8abb155629dc5598c4b0f4a57cc197833714ca4ed4b1d87e103d5561631e88af15ba24f4b1585a90cd251f474b552f99723fcc3d58f4aa92b3cc4b3552e99966589c101429d804e0a72930c06324490a563f18cf700c6319c41b829529293d16445888d107220ec7a251159d664ba214ec29d213e2c2a4b7c4b109662cb42db403585be022404680271082483cb87881122ba108c182917d0cba25bc5428a83140e27544ce8a6d14b60cbc01a84a30b6a16e431e863901c63ec201ac841006925be4208811004e483c18280892e1e45f44b79261222949162d19244a9e73924a2752618c7218f4046884110220c1432e842307be457416f85c724c2028c2d1943d14b227344ca89ff14c62b74724944f06e649ec0668b1306822da4533544fa0924f1aa1ec6390c7a0de45c88f932092556445f8add118a23ac09e93ad065e0ed45a5943718990ed61e6843b05760ed2a1bc8bf11ae) (ReplayFast.packedGroup 6 0x89484087e12a5d4206420865d0b424202a95c17f14f227444cc86b710820f7c1f4888d0fc235ac522875519723fccb4d87a30f561d6c3778f4b08fa482a6b5c6b70eba5a5c7fa8d6b028a2e529cdc3bf035a04b40d55081908200d4013888d1cc6420285fc6390b69278e0ec80271082308401a90bf02fe278c4f58a1f155a29e45448a67156a26041f0832f0e9239241a88b3d20920874871969f152e158c024875f22770e6c952456395120f844f589b514a625a497782250ac5438e19783e11bc63bacafe49e393c6296c542913714d9278e4f1837306f2298c76ed1c11965278e01a80271082308485f817f0df2171c87187e1227629d450b89e314c62aa44d6830f1db944ee3a486a50f4a32cc62591e71f3e3e4c5db882d1b2e161c161831319b222bc47d894f040641b40f08780a1c700d40138841184242fc37c85c7111a0f7caac90e314ea278c5318aa9135a3b76824832f06a60d4497b883701c60a4c11586b11dba0efa871c3df02fe1a947c98bb719b732cc84e87490f4a45443d795592092336c58387e91dd62b725dbcbb714e542fe8ad800d0022003c9139425065e44ea66dc7a523ce438c4164bd794f20f84533430fa17e298a0ecc027006a07641a390cd083a203c6f98d5c83b3009c420803519b610840ec8c1b0d6e21e404792e7061e20fc2d093a104222d4c1a1833d0dce0e7ca9586f4944b1d4c3aa8a48925706ec519430f8eba4e6a0ecccdb084200d40ec830f101e0034122430f9256336c21081d9144a00d41ef83a110923ef41878a1714c62ad44d68a85149e0de48248cb925de2cce3d487ab12510c3e1ef83a110923e7c599855509762f5c4da89eb155a2a2452989811d5241246cb87bb061d2f5e65991e7189607ec2c0847d06860cf460b8117023613e2187d4c112520c3c21d4ae7a0925302495ccdb084207645128fbd006a0f7c26383a10df221245739425142e278c5318ab515522a1452791970aaa2b3c1bc87e925de4154220968b00f619b449588330f560f72573ccdb084207645128fbd006a0f7c1d0884110922ccc25d8ae7136a287c5568a8914a6260482492ef1c9224a43dd909d199e5eec36b4ae7897615541d088490b8e1fa435287a51966312c3d7915103f611f42428acb06860cf4060839f1906033408b84f915ce16040ee8833012e0b0c2d58bd70c16017c460894f12265602965c2970f052f5e541904912c12cce21083df074259549a8800d2b2e0044aab829d0036412401b897d25de392457d8cb295cf5ccc5734a25908200d4013875f2496026cb8584bb2b9e20f48bf8bd683b3336c210803503b21f8440785dd801a59220ecc0270bba2894af48cdb08420f7c420803506f25a740ec924b2e16574cac880870d865b7439393b309460d0cb7280c10b562ccc8cb9672966734a49658a4883b316fc01a876903b20f24b49834316660cf24ecc48b195e2d242d645ddaa22009cae5803519b61084925970b07be210442495d32b22021c4ec86c3150a5b7c6b097412dee177463d55918026168c0a9824d0be2564439549d9ad3a2764b8585550742210404386c32dba1c9c10e93b309462b2c69496e51c9229fc4d08a490fd2412487b94c0aba75c2c42095cf010e54940a98213067a5cdc5658b338736030459955cf8d8608f4b6e55cb8b7e336c21080350ed207641e4969306860cf4060837307362cceb4e95cb2ba62ccc6628a5d228628ca0ecc14b02a60764998827b04fa0cfc8cc954ca90f121c5844cdb9082009c446880f19b620f4b4497130eb6521cae75713ad12336c2d18841004e5c544464fbd8eaa3ef2b44c841004e223440787e1006a5c4c4208027111a203c66d85a30fc25a22b4fcf9f17a634a4254966a99b7210466d969f1082009c446880f1a265c5601a8df3048b203c3f0809d16a2004400794252e5625f43d28c4b1b2e1d24415847d2aae1604122569f9082009c446880f0fc200d4b4f97139be65b2635b809d2b2e0044b1897210b1e1d747f99556ad3f009c6899689806a37ccb244a25ad322892574cae915515926acb8011001e58c4a1295e712f947d68fa8350ac7729cc53d8dcf14f145fe6178eb3222a45fc27b4f438f163d0aafaca7314c20f8454155118e925d3a599ca7f198a2a1239fca6f198a29d20f5d01714b5076e78783b4806b171c01380350e7e2ccc0f5820f2bea076c40693b52c761ae416f8863232a3e4c5c8873d142629cc5308f7702c20cbc27888370d5a1abca8896492c970df41bf8a4d2eae28daa88cf930fda156c259911b10621c2407182292a215926197932307ea2592b1dc6cb05be288c4dc89ef155e29a456788730c722b7472695eca8870df41bf8a552eae28faa1cc5b90e020d52726c6390e7a1ab435788a301c6239c2dc86fb2b09076e01380350e7e2ccc10781eb2bea1b2c16f808d2c761f8472691a90e7a076c4218889113a10bc7da8aad0e1e29e47bf8f751eba3ddca214fb58d56373c3d38b671bb23ed453941db97225924556870f2baa29e45338f7f159e3d745cb8f772872076ab24cdcf2c8b2d9cb208a72a3532b0451189b913de2abc70d873d235218e40319584ac7757d49da974510725724b11d19514e62ab480b8a60abeb2aac55e92710d724652a6bcdaf14a14f4e19790209f1b0de454241eb8e7e009c599803505be))))) (q (q (q (ReplayFast.packedGroup 6 0x2b345c88f931a0a25ac5438a072666296c3f186ab19ea018c5828b6f04625614bae496b959a2e4468286cb074221244318b510fc61aac67a806316de3e7c66d8be7209225ac03a960d1666158a4b5d0491f3e561462b81b312d5315e7918441063253025a8cacd172234141d08849006a286c5328c57159e15547368b512092158c3d487ab1252330421d4b5187be2d441e281590372410c0a9947b042e4cc2736cacf14362e441d08849004e1f843f48add19b2234c49388b5120a394c1ef90490cd239b49778f6b07ba0b349618e71008939b65288235042e0cc419e8b19073628ea334d049159e0d441ab83331452037c06485ab0b5a17cc303914518f6330433488329ca70f14446814b10722e54b3b4d9d8be634346ce4d059556284c53089cb27025184355806316de42cc10b8ae306860cf4060839b223228da1a4c1d91f260d245438a5b150a1f8c582823115e90d266b48e530aaa0d241bc8acb2d32341453143499722171c1958d690692386c3f18b0519b65a645318af916825b4c4168c49063247ea66dc7e31f3e2c140318cf7159e4dc46dc823112de2b7466d958486932e442e3832b1092286c5328ab3159e32cc1a481fb07be0fa41a183c515ba03040b981530b564cc474b820114a1394e5c885c7065635a4424803518ae5e243f18cf7160a2dbc8ad94251f3e25bc1bc8ccd1b7208c41a48f0919b723e49744c57af12027a5f3cf9f14ca386c0318b0505de56142db818f17cd2d467cf8b91159e0fa44b5cadd0ac61ea473645639f3e2e44416882b209a33021a4d049074232cc3d78cdb213a01d4a6042818462468a0ecc035004e21040ec8891169e22245de840d082e456c913800f001a00441978c5712f9076614081d906922a0c544856312d5278e31e85b7030619da4b5ca6d140e275454287490d4a32cc0fd883718961ebc19b927d090a291c510860b0b56030406393d914610d261a4856385021adcbc881d9004e00d461185a10ac64e840418ec88ac71adc124821103f250cc159449d908246d4121843925922d4221cc2431cc50d261408035004e0d241c28383087210942b1849d14a5158e1b9849d1dba293a24ed2af13c63f5221cc3731082223440794b3256a0db40768a2a86930a040ec8027108200d42e384390692109444687e112d612742b18aad256a294c7b58a3d1ad703b45d14563aab23e4c0bf85631ad61d2462591e714022d342c3906d05263bb26b5c425256a35ac52785871fe5158e7c98aa90e9233e224ecf931082109444687e102fe0f8c2b189b5155a2ad495a8a5312d2365c3dd8f4b0372410c24e45639f26210444687e121024ad47de8f9f07c62e447298a4f1fe63aec85185630b0e3d2c41b90370d625612840caa91ca71a947668b4c92d729e453a87490f4a4ad437044398502076401388410df21554407888d07be556421c896b13c63ef47c98d6b14a626d455a831b25de3dac8248e4908820f3451e88bd189a06cc1c788b5118a0cf40fd82691da259ac0224d6b9f7a3e4c8248cf9149e465c9778f6b08820f3451c81b3071e0cfc06085ab0c0e59cc3f496ac99f341245c895590d4a32cc62587af106e427467c49e3a55e130c93e96e90412021c9d091ac92d755644ef8aad2d3a2aa482485830e921a946598c4b0f5e293441b8485066e28822c1c24325b110e6aac8a731332274453c8a7513ae4f74724904919b63314242909d00be18f44a284b50b690d2603f800d1faa565c008800f244e50945c88f93170200dc4be896b0d4a32cc62593611c920c6c72981fd090a0f7c82a93528503009c01a81d9108230844f18ec9050235ac5684281804e00d40ec88411842278c764817f069210e44ea899d15062a245038a5b065e20dc35886b30b062ec41a9821d01c642044538b030fc235ac5238755044a3aec66c82810b0e18e430586708b072a2419788370d661ac4503899d13aa05fc365884107be0fcc44687e11ad6291c3aa8bb7126e3aec140860b2416410c2d5962b02ba03140b1858328d53aee3d5831710590a061408eba976f231458180e3223510e61a48027006a07644208c2113c63b240bf86b708720cbc41f8a61139a26545338d6b22ca290c10885631ed628b41a180c101a216ac5ca8c7c8ac70c6c3aa83df07c60e8c44684430fc206e4a9744398692009c01a81d9108230844f18ec902fe1adca95856314c227344ca8a67209220dc6b58a4327ea1d5418d83cd176e428c65c9673087229725dbc7e90eda461a2b1c1d913c6009c01a884118423b241a4952b0df235cc1a9821d00662e4484087e1183635ac43c8bb706a603546b980332ab205fc824856325ee0a4c9cd966c976f556455692e1176e293482480e30d621acc8078cb9114e0f343d488bcaa5705fc3658027108230841ef95f507c20f8c44689cd132a27fc53387e1106e1ac46b58a430eaa428c65c8ff30f56161c7a59585206d0d260ec834914d93b2635b8841001a003c047970d0fc21d6cb64434993c61adc36581d9004e2104610803514e62744501922714b254ac41f8d6b0b42168c522896704220d247b58a2f0686030406885ad172a3b221a4c31b0eaa0cc41a483e9069609842db96271e12560647c8204aa5700d40ec802710823084913817f14b229e44e8899914e6278ca95904906a208746b58a450eaa) (ReplayFast.packedGroup 6 0x2b0455e86ab13de26e4511834716fa205c3f1873d0aaa2e6403183a8981b07641228035004e311c6064583908622342128bc10b064a1c41e974d2461311e421889d177a222496d8425168a1824acb4c0d83b20914013889d16fa2ef45c24b51848a210c0ec8027083a2bd644e888895cf0de48248acf16f22b744698b91106e42cc1988a19264d278ea878df3284925ee0a595fa8feb39248028485115a22f446b8a2906a62c6407180c88bbb1adc420883f16a60844b79424583b2009c2e3824522b21774b1d820f2eaa2d44ae4870f9722287c544816114cd17760ec8245113a171c2ee92711f262e443fa8a1f155a57545608a8914ce26043878b792c3e11f44bd83df209247bc4e587ef19b25abc2408a292445272e0318f5d245a488a4bdc035004e5454444888b107220ec40b857722be17a47f896ab24d91fd65c887e319ee386c14a84b3155e2a0cb3386c99fd620aa2eed1751ad20cac9388f9316de0a54aea8ac11512303455a961f07b20f5ca9e8b412d5d0a566e78be714d109160ec889d006a009c37c8841110a22243f083df048a109c0bf82950e661d4c3aa85dd136a287c5608a8914ce058453c45dd869217746e78a8a8bbb0d2401a85dd2386373c5348a5516960de41978a3f1ae6012410e913a8bbb373c53d43499352284c1a44295ada22e447cf83491f260a543658dcf14f62a2c53495ed25ee0de419786b10d6601e4189966d209240d47e988310cde52543d480e31cb216a21a4caaf14e629840b08a82848b076444e8027108222143f08bbd006a598c764800d048a17720ecc03503b2009c1a48b4f27b635a4448926b15921b843648555085e171c3fa897b136a287c5568a6714f20cbc56789cb07be4fac529885b10ba17cc58585ab05b6030498849cb8aaa2224445883b0fc215dc7ff80630e0a028c571497b9ad2551c3f18b0516662f9cb4c8a6316822bd23facaab19b629da370c891081a216c2608b0b10b91b268ad809f2b2e003c00680112a8e2f9c4be44c3a0aa44f21a4c1d9004e311c1078349068e00d42e387f50e7a25ec2aa89cb1f262e442618a89140e29b435587e31c36018c41b8337066a229c0058b03129624f4b1c8c672c560a442d4920b0c0e3132261c1d90692311c3fa85c7068e009c01a820f12f615544e58f9310861b8450f8a790986395462b888d07be278c364907d14a631ecb6949e386e60e0c93c8d3514a653d410b80cd06811b263f7873d1a0231ec2c6907d2cb9130e1a4802703b20d1c623820f0fea00d44bd85550b8e272c3708a790e7a3e4c04588431ad22ad4364965f1c922a5c4f183df09861c1410e8ae706e60e0c93c8a5318b701249524ae78e7a018c7248a1f172241245738cc12bfa1104b3982270d0216ac52980c11abd2b9e7248b910c7a3adcb0f85b728aa4bd40708c491605130e50f85550fde34041b9838324f2294c02484c32c4253d24f1c843111a316c9b046e18b8e0d1c2aa89cb17221cf47c980271086212435587e3160a3e7c4b580630752278c62b907d111a291437083df07064c343d48ae693c729d49ee87a503f649f437043a9906e0cdc19a8f61066e0cd4451800b1206253c63382930752278a62bce531616187c30e821927ca0d0c05a900c93971cf44d489df14e62ab44e58a830d5620dc19b8335160a018c451800b1206253c633829307520ebc4f1d2ef046525ee4218817111a10949ba92db001a5cac01e897d1c3625ecb509695071e17023fac027006a2aac5438c570fea1d54564907d14a11fd62aa8abb14ee279c50d89b1041e210c2e38cdb0fea34146a2896b1caa394c44683df20922c1c456894111ae278c63d856293c718f44f185b70b6a163c07080dd096a0324736c45d0b59395660d85f31616215c032c0650b51394e2bb93290bd135163f087e9111a0f7c6804d0586e60e0ca6b4d019a0257f23fac6070b1a1ea42d58d5701821fd45284d01836635144f14cdb9576279c50d89b1156657cc6258cc5066e0cd424288a30016229c4a0894f096a58e42da87e90c7a336262bc843102e4d2404f4c47806a0d24421841d03b2009c8668fe707860f140a5815326c24f940f9866985a60ac21a4c1d9069226d44f58a1f155a2a24533898115761cf45678b790cd229e419783e124c22d2c9128de32092438c003943696f312cc85f466995761cf45448aad0b8e19a46dc806316f208c41f48d0096f32b3c55d8a1f13d626d456e8cd9123a228c5148b79216613c43658e4c8cd32ab45678abb0e7a2a2450f89eb136a009c2e387e10fde2b7466c88d3123a2de472983df0cd21c0437e95d70b712de655d8a1f13d626d46b48ab5106e42cc72491848693076401385c70692083c5a8cb510e7a30144d88a1b13ce29dc5438a6529a60cbc1bc88370d621acc97b807505263f4c82483bf01c6395409e4b519f262e445998b510fc61aac0318b6f17ce296c52c8837066e0cd4453894b2c72319c1498b7897cf1f8c7cf86ab16de018c5828e1b17222b3c1188b2d15ba16dc47c95850f4a5db46594b5197223e4c50d8a77150e299497b94d3065e0de45678bb100f21fa4189966d044a4124af988310cda2944a4a8c4715292cceb228aaa92d70c643d5882c869307641a48ac90e7a1d546028a8714ca294410b8343067a03041cd914314750d260ec83490d96)) (q (ReplayFast.packedGroup 6 0xde41188350876b2e4450d8aab150e29dc53294d315660de48248e4921c604f435384850b5211a4b3984af198104f6197835301c622a462b88eb027a0ed235ac2730be6187c91a80fd190d18f66c4915b244e00340079597013e0274197801b005a00dc1bc873d20922d2c6b9835316f22b3c11880e324c250dc8714295829e00d4013829509370d1c421841d21aa5aec6ae4295829e009c24d86b5107220ec43f82950a424fcc3d042958936108420683df052a009c01a814f03b2392c8ad800d0022003cacb809f2caa55a4744801b005a00dc1bc863d0c7216ac39e85a9209247bc4e587ef15ba2b9c3fa8e4c8d6b0a540a780270d6a202c6b246b58936108420683df052a009c01a814f03b2392c8ad800d0022003cacb809f2caa006c01680372ad20de4744863921b641246b287e10e7a47bc4e5449b829e1ad441c883b0936202c5768b152aa5126e35a883b10720a540139515029e5aec01a81d91c96456c008800f2b2e027c262801b005a55a401b8e890dc21f8478985a908fa16ac060849b0d96257404e95530f92380419f86ef0ece0e6460b495d8e7a36e403185ab0b520de4413895d20920314692966892bb1cf40318f5d0c7218f4b3589cb07d25612370d6bb1c9620ec41c83c3054a4a0c6348b150c591ad614a80272a2a053cb5d803503b259d486a888d1112392c8ad8011001e565c3f0801b005a55a444e873d0b5211f42d58f5d00c636e4060849b0d961ae4aa9833f0f920e645c48977098e030c72c449b9c96418cb2b4295829e00d401382950d6a0d1c20e90d51bd6554c6ae8b0b0a3605442f64295829e0a5424d8c1b0d7221e47ac96e68937053c14a880b0fc2009c01a81d91592126c2108b51013d126e013803503b225745a894e302a2126c04185a30dc12d460318b912b2e456c0068011001e50945bc8acf006e1a8cad791a292bb027ca718151093649fc04186e19a16257214ac027029e1ad414a86b90f8e1e6cab18f1e8d6b20ec752895d10ea37aa14ac0272f12053c01a8f93111a221435a86e10a4233cc9d082948dc30f7c5c886e110920e8401a809d2a1e565c8ad9351001a00447248b7906f22b3c01b9049198210ec915892910c20ae458546b5af12076404f852119e649fc14ad3a312ba215c152879c83b321046df88050d7e1084442808f0a425bec6838d08829f053c0ec8035004e1ad414a8843082622343f088171fce15dc5a892711a02009c2098843111a1f846138fb52baa34168ce85aa984f1b2c0138413108622343f08ac1173646a439e821d261a309c52a4d019a0208741b58371072648c42d180f096a3053c14a86b5004e104c421888d1fce0764a8a8b51043a1f846809271004e545401a888d102e5b3c10e87e10e7a4cb46e196cc97372e6c5604d019ad22b24382927096a3104c42190cb23ed0a5635a8027052a083c0ec8b32968b58b40f68254966757fcb1d832b168a373c5338abb065e00a4b11432b96662ab214ac1d9029e1ad414a840d2a2a00d41958b45078a0f0c0a593e3042208641584b458c1245d42d485ab1b9e5d8442a8b7914ce2ad40b48acf1682204c24682c92d5d0cae2e38aab180a4dec195429593de2abc5608abd0e7a0a5235ac1d9006a053c35a802716fa203c5a88b450c1230345be880f0fc2104c420838b256a35ac1b585c12296012c38a872518465a848ba8fbd2a512d1601a802708262104acb838b171635ac0cf914b0bd6308c2f993ca8d6b07645a88b451a02341435a930306fa0dfc6e78a532eae28f235ac6b70c1233f437c85ab003e465486d8dcf109a42bc3ae875b1f263c645338a790f7a1efc1ea8a532e7e2a5c1978b0700be18e423f88370d6a4c548124d05a2ea3112680c9a913be284c5398a61155a0cbc70e8aa92c96336e3d3832f106e213c35886b307aa0f4c619861118ae0fd48464b4596a2009c42081d9006a359440797892b2e00443048b44981b00445a24b51804e053c42081d9006a2abc5608b5108262df43f0880f1c960e2c95a8d6b06d617048a5804b0e2a1c94b508c231532579c55b4b5183b2009c0a78ac1155e00d45348b5114f60cbc5cc8c0d0be6181c3058cdb0fc2203c725944302fe0cbc4f789b9144620dc35886b318ae0a443d587810a063ca42f685a10b462614108833d06860e64aa64cdb981a17cc0ec8027029e2d445348a7b065e2e6435b8841006a223444283df082e505c223844b25ce5ba42df8cdb06fa4bf452a4cdb94d20cbc5d88b19043a28fc731804f233130360ec8027029e2d445348a7b065e2e645608aaf006a30343f0880f1c9605fca21832f13de26e451188370b561ac435985a908fa328452a87551d763d7462b904302ba03140b183b9114635f498a4c57917a31344538bb701c63f4a606ca691082223444283df082e111c22592e70b7e16a423e8ca114aa013c1be9199163228fa5ccd777106d2d460138841006a359440797891c951c2e421842525b60034b4a4245884a35aa0a7cb9916a2009c606820f03b20914a8992391f26053ca6385f31ca62df20a7cb91108600d4013814f2baa1824a528b670d56284cacb8337084a53ec44684b10fc243f4385414fa47200d40139407232a20f435d86bd2112363c0a792529733091401385c7006a07646068b5114f62e645454c47a7d21bcc10893a09733) (ReplayFast.packedGroup 6 0x38c1ac427f908236fc402975283b7053c11686b9023e0a5401385c704fe083ca8981db232a0d220edcaaf151629ec534837903b509fe0a7811f004e21044029292845b047c14a814f006a009c13f8843053a176c209888d0fc22b24ad48f93041e018c5c884af0c7a2de435a860921b63dfc78c8851109a0f4cae3853b160e017c626817f15ba24f4116848f2a722e2a116c6a3234608b49a646b59592392c55b97931a56468c251821d076a564c70c87728c7b2e445098aaf1552565c351817f1eee33f4a9e883716de184c19b962e895f12bc53945db804e00d40a7827f0baf210c08f829515ea3cf49ba84252ad509fe13f811f006a0a5456495a91f262e4495b8b79095e175cae1860921b621447bf817f1e3221341e9853b160e2b7467e8a63065a584419793150462018cb2683588baf0a5408f8b2e89d30cbc6dc81310f7655dc5ab42818fde0a02257ca7b20c629d20edcb910bae3e4c5bc8acf065e0f846b9955920920d4c118822f15ba038c5d481db1dc109fe08f814f006a009c4208dbf100a1afc0478885082e2272139c1f30499047e0138035029e0a5408f880b1f1614847a2939d108622140458273107a3d0c2f8879d26ca03f41a142738a42202c0458d070f425e4458580fd26c5047e0a78295023e12bc13988791d4909ce0a78027023e0a542578843111213a435a8273108609fc3c3863d0bb63f2a31ed791010509fe31e85f10bda168c13f80828d6b210c01a940a84e720f436387911e8609cc7048b0a8bb7176c430463d828a50d4577879e89d3168436293e8895f009c01a829d041e210c4468f3d26ea1094262800d013e12bc31e9597001a5cac4b691152cbe58c2257cfff107a1e844cf921c853b210c6df88050d7e1094047411f829e59e40a78f8b029e009c08f8805159200d414a8f93041e1f843b588630b8e0a7452d8a6113fe299452c915b14c62de486091a302fe1a8c52e821d0e06128c25783e3168258441718227148613a41b98c5b24f513a63dd8e490d46018c5bc8b9129e64124b39962f274a3bcc2d544af804e053c1da8a6114c639240bf89ff17223e4c56e8cd9118a2414a2a84e9070612ba274ca43046645fc0ee808322ca5da2257c31b1b2e110c3dd81b9160d0ed68dd8edb13450a765c884af159e0a7419783b5140e2a1c5428b791b72018c8d18231165a1a8c724940c876b2e44257829d065e2b3c1bc83e11ae65564824895d15663924b1e807904560ed45c885630a1e1eec73d429d959e280c53b8a6d14ea2de403191a30dc22b8c1999222823f0a540a78035004e047c79e84e9041e131414e863d8d7258ca14ec295004e083c0a78f8b006a109c803863d02fe0f7c5648f930d6a296c53089ff14ca29645318b792cbe392452e917f222a0a74521803f2bfa0c6c11382668d6b053c0138ac9052a083c7c58035084e401c31e83df10c6171c25786b5150e2a14536965f065e29fc9f5917f148d1ad62e38863052a053c0138f8b159212bc01a8427200e40c443a8b911f26083c31e850302fe0f7c3b583792092556435a895d0fea1d8a43ac83d27a24d1c8ff47f590ea3a923b1c035084e05fc2e383b503ba54d2257c4af15551ad65648a7314ee29d45bc965f1c923304537917f222a291401f822904cd13a614a814f006a1afc27487c72c661b9ca8544e9829e1afc4208027023e3e2c01a8295084e066c8188f3d07be13a452d8a6114c6392435a87290e4e128c2da86390fea1d8c14e47f593fe26544e6817f2092330422081bb15ce28b235ac14f004e0a5408f83df1f1600d42138f3d2062066c2748a6314b2298452d817f0fea12fc35a875f05391fd6013814f1f1600d414a8427200e18f461786bf1d663cf425287f5029e129435f88410ed22b9c60b47f590821d8e11e95328d6b412472489ff132a273425184bf0b6a16e43af8639148653cc6608f6b11ba1104073866b014a16aa274c6bf108205fc7c586b515062a145368763176213a45fc4763a4f6507c41f87632b5913a61978a07133a27545d88353163208740718a310e62128c25f84e709d216d43af81230c72291c0608221044a40e42d646b58d7e21041bc86b50e52385c10e8bb116a11ad61bc955920921afc4208f8b1092171c39986b50fea0cbc6b98353043a038c39884a30b6a50f46e98de32c511fd61bc86bf108205fc2e387f5094a08741ab80df16a328bc573c83f0b461d8c9d988612a8a0d0a3fac37914ea392439995591f2641245c884a3097e16d42dc8d290ebe18e406f80e3148a3304a1e93ad044a22cc8f646b586f22e4453990791696087451b8731097e139c274875f02462934060900f0b5616b41e695be8c7b4dfc3b185f0823f053c0138f8b052a00d42e38dbf111a3d1410788391076140c291863d02fe1ad40ee96331f260ed43fa8a6114c6597c08f8a5c8feb171c14a814f004e3e2c6df888d1e8a140c01a85230c7a05fc41c883b0d6a0774107963315923e4c1da8863095e1fd4542965f023e29fa3fac5c710c60a540a780271f1636fc7a2820f111a20e429180350c7a05fc41d86b503ba58cc56485031f260ed4257876b06f21fd44ae89cb87c255624aec37916f22e443708bb124c208c438096050b691fd66df820f14ea597c08f8a6e8dc30f841f48add19b224746b144af94e62a0cafa9243065e))) (q (q (ReplayFast.packedGroup 6 0x243a48cd3e70bd225ec2f5490f8c7a009c32a83a9081a49ac444888b2a2a392c41c883b0aee17a42f993e710eb16a423e83c30542457a31ec0270caa171c4209727110a22247258b85282e108443a4215804e224c447821507532b0455e87e30e7a1aac4f789b914462a2c2e38703096612c4382863d14f649841d4463d95822af43f186ab0e7a1c1410e8a8b12d61c0c4f789b9004e19542e383a10b0629a4421841d219a54547f393608b071aac38284b1096620dc514890f1296562210ac0b9042a009c4478893151619542e388750b061f8443c880f1c964ad452a875519721e8c8ba86b727d216842d18083042242822c1c5c7004e195443a8a7b10822b044f78a8b25ca223472583df11ba5ddcba58ab719f20dcc1c18a550c7a160a46ec02725ca1adc9f485a327425be410894f126c521d653d8841158227bc4dc8a23151629a46108379065e0f84725883702fe1ac43598b4b18ee4124071813d160623440648ee6842b02e410a8027111e195420e887521990856013888f0172085443c8875901e37cc72545dd863608947928440842b02e4013888f1082195444684211c960f7c5348ac1042a385cb858a3f10ea1b0c04d85dd1532331455b4875ae16021c0a980cd2e6e5492439c83717f60d4210ac0b9004e223c4208655111a1084725855511262a2c534837907be41241d08ac11372288c3998215106a18f452a831b25de11040d68773156e4cf43d78afa8ee71ccc42080270caa1adc41f86e72742084419e83430dea0e7c06087a3190616acad98d568c7b1d743af9175156e310454c4215958227bc4dc8a23106e2e641a983510d621acc3ae80e501c62b7c52a40b9804e195405c82151086108c444434d8d562d9c1978a6f0e8612b41a688e6842b085431e8849004e195405c85db05be199c3b1841511161f843b989b513d6287c53c8a6715760cbc39e84f1106e3ddc35a86af12160d2414c83f523e11dce05c80270caa199c2ed8215109218f43b18415111220ec3b987f58f4e009c32a8c332a3230923b9c9b11436279c53b8a65065e336c70e837306fa535c559463d8172009c32a841f1d79085601386550172176c10a84492bfe02345c293b48bb7210440888848893448c01342158172009c32a841f2e1e2224445883b108611249b982571582009c32a970f157a1aac53489ef0fc20b7c33393350e7a386c38184b3042a45d431e8ab7267a2cac416842f0f5e0b0c2c8831d1232255a10ac0270caa02346899215010a548424982148893327c01340b98892009c32a93b5060e108c4218089011a02e2224c449004e223c44986670bb61d8eaff97550ec6296c52c93f120591d8e5c88763143e29e40b08a888ec71aac5b38e1b065e1e9c39e87e30ec629b22edc5db10e2009c32a922e8c7b2e446b48a2315822af45458ab716565e4c662806316de0de43d78b1d0b2225444aa8a291fd9176e2ed841f0cbe107c01386552a2a18f484f952104220212370c8370d5a1abc62b80771a41176e2ed80270cce224c4478449083e54548ba8d6915922e443708a85156a2acc70d87e30ec72dbc36446e19ad2107c36b81fb0c7a197e17f83c28c7b107c0138655111a20e4044808d2712021484f95208bb7009c4478449083e1954446883b10722b0455e9373266a1cf4582821d0bb61d84a3985f327ce16a423e82148bb72af456087e30e7a1aac8ba96ca89d320ac9cb8fea8893009c44788930112023432a88412e1e204490793b507be0c148be865d045b45d41168a6925d6296a116c22d052a0ccc1978331133227445018a7914da29d49ee83790f2e33f48ed89d70c225e9c95c4295a72209fe13f83d11aee3874542427f94f2387453a422d94f60cbc5cc41db9086197c6b641558d7e36fc14e84250a42381cb049722829f00348448fff001a0554293411fad4a2aaa01ac39b0509009e14a814f006a009c08f81db1016175c86a8885045a104c44e422d804e053c14a811f03b608b440580350bae221486a84470a4209fc35c8d070f4234d490e427f829e0a5408f81db004e08b413f80351016175c86a8885088e112427495a9256e182466444e9804e083c01a880b0bae43541ef85210aaa1dac2e38abd14f629a419793eb14aa13a455b86b91a0e1e8407e810f050913a65578a69157a2b3c39e8a7b065e27bc4dc8a231c920a0443988af15ba253c60f85b906b212c438084e88baf148441c883b1a0e1e84bc78013055d09fe013814f052a047c0ed822d0a42202c04588411b7e1afc70397271a0e1e84b048447021e42d49c98728845b202c9ce889d1115076e0a78035045a076c421827f0826502c5f0838b1ad6452a13fc027006a053c2eb81db829e0a5408f822d03b618f401380350d7209fc10785db0dc21ae413f820f23291b864d489df142629cc5309597180a0cbc0bf88370d5a1abc35a83490fde2eda35acf77278518f601380350d7209fc10785db0d9629a47259417288618f43f08df10d6918f65578b790e7a29ec534832f1372288c031863d26451ad610785db155e2de439e817f14f629a419789ef1372288c36587ef287221cc56e80d501be16cc7268a3f0e0e071c59681ab08b650b231ec73d00c62abc5bc8a6914f627bc4dc8a2307e63494ac288728bb71ae4555919515790d261978db900c62edc581823107e6) (ReplayFast.packedGroup 6 0x2224445883b0aee2caa1d4c7a7140e267454387e3186637647c096d502da0afc830411d8b8e009c32a97890032047414a41d590861074444411d885e5e240138655186617cc9e094f5023a41a444585eb0bd2052c1e0856b0a26559434d8695041a320c0ea411d804e19542bb857129521a6c34a811d022a0cfa14ac817089210344454019af12009c32a88412e4e22144448d5d0022003400787e1181e0f7c2068037005a00643d38c0d06f2466c30891db117a18f4a8786b72de21ccc3ae970284ff009c44982150172195433388630b8e0ea413f89b5143e29e45448d7702c2299c4219391052a2aec56a8f810d6a3ddc583896312a61b242aa897b0b2241f452989692e524bba364c81725ca1276008800d001e25f214ac02711262a246bb939114f226d450f816114ce0a5493c8383093a294a14aca79136a009c4498a89143e05846bb8849109e476c8ba87b70f7a2b5435a88bd120223ec35b86f914ce009c4498a89184641f4bc885a114a625f43aa831b25de07741f182051df909fe10a83a9004e224c3648a6d0f4e09fca2c8a8684ff02e410a83a90d922bec0138893052a2d4404e8215004e224c4ce89d514da281ca638dd90d6a17cc58e827e96a3210421292b51ad62cbe523838714610a564208373004e224c53688490caa296c197941f052a1d7435b97511a6a5bcc595cdd718652bee01388930f4e26744ea8a6d140e199c4278cdb07a60f5452d94c71f021ad42f98b0712a62cac57d8a870d561cf43f18e1b16de550257dc02711262bec58e809c96571e9c427899d13aa29b413fc27f150a0cdc19a8c4b090a2c0a57dc8930f4e2754503817f25ca10943f092b5148e1d543b992ad13c70c4446246c9817208541d48afb0aaa1e9c01388930cce213c1e8899913a2280ca6389e30be629d458e8a770fc61b2258ec08b004e195442086b718424fa4bc893a104225be49b14245a44e28bc1228a5895f7009c44984678cce1e9c424884f23b60f641e8899913a2280c913817f1f0222f462688d508ce1f9c88d87730eaa1d245228a75042e2bec93e876295f703549578ca114b211f406f80e315cf03242d647738dba35ec41544678f4e330446287e9255a20bc3a98fea8753009c44982150caa0ea43b9846715762a2439e8ae706e626041c191f7108610748668a53043a08eca8a87e123464e840438adf15692b9e013873d11262a2450f89eb136a155442486550cce218c2e38ad523b63e046268b070dc2258c4a98a67083a4334a8a87e10d921e8c8ba96cf12f62a5c2c889690ec235ba4bdcc3b12f6239a364cad50e7a1b242b18c3b0322239a370cad5117a1b84514883509622cea233c2150ee60ea42aa80271126171c2338a87140e26743d386ab0e7a1f8c38184b11866376461296d50c26184428582bf1cf52b7e35d883e936716d42dc897b83221942233c0270cce08541d485550ee6119c1b9837912f610748fb9515186617cc6e194f492f71e9c53289950e7a25ea233c2150f4e0ea42aa87730b8e476c42783d9172230cc30889b30fc221e41e1828f08cd26ce0138667042a0ea42aa877317221e9c32a90cd136651c453284c70e7a1f8c36449b3804e08541d485550ee630cc30887a7109e0f648ed865513660f7c1f483eb111a281441d87f4936702e41d4808b042a30cc2f993c129ea07743d3884f004e1954b7486670aaa1dcc3088f9317220f648ed83a11092171caac89e3117a24144d996cf15be131c7f58ae70e661cf43aa8a5104224cc4b428ff495cf20ac4198d570fc61fa4660823501ca0d5a56fc21116a60cf4373876717125a1499849b397222acc56487e30b0633da4bdc7e31c361b223b9c3a9101e009c32a8841111a0f7c86685550116224c10a80b90cce1dcc4da89eb143e299c5448981209226cc2f989e90d6e4b9c4bd88c3152d27a642493769367203c0138655108222341ef90490aaa022c33393c129ea02840ee890f01be038c4bd86110902399c2d5497ba3de2c1c477897a8ee7085401387730be64f9c42485ab01822134a7c91748ee7009c32a83a9101e4334449821510921dcc56880b901164f04a7a86c3101e009c32a8841111a573c11e82090eba1d7c0fc89b307824d723b9c3a91f2602e410a8b9101164f04a7a86c3101e009c32a8841111a0f7c86683a111261e9c6ec8c33208618443b98a0714b6243c06f8a3113d24b9c53f875320c208441628343067a320c41981132b6127a6503960f15091dce61986111bb2410c5c886c3101e009c32a8841111a0f7c866855501160e84449866723b6556458388ef12f6278c53192e729420844af892ff06860cf4521839f02261dca4f1cc331bb21e9c3528749196633144f2951f13bf3fac6ab497baab2243c07280df198225760df8440921f16e460083568c7b1d244f2968d1c390ea60138893042a02e42e383a92f1211261d0800d0022003c6ae809d013e006c016897d0d561cf43f1870323b6160a1d4c21501725e24420802711260034008800f1aba02744be87a723b60ea43f0887907860a3c6f382b105a62d343be89e30d4242821d4cc0d0c220044006800f006e006c30988bd11f625f43d38347007a00b403f87310e564c043508733284a20dc85989e917a21a1a10ac0b9042a112431e80270caa243caff90c90751243e05c82150892)) (q (ReplayFast.packedGroup 6 0x2f846d58d07188e168c37693e726c511a639e8027111e27bc4dc8a230caa0d349b78521101615540458ab7216a20f47ff85e9014617cc9f3868d0b520ae4701848d090a128cb1785b9032216d21dac34d10160234013865511ba05521a6c5211016009c32a8cf3274253fc2f8956f21d909fe00c827f004e19541d4888f069a0a741078893076a2a2c5368a0713aa2674543809d0e7a4b943f086b500c6567401392e51086195441b86a3150a57bc23443b5804e195400c827f0752223c1a6829d041e210c2e38245076a143c39e82ed106a0cd4364837307061b8497284250fc231641b546e19faa01fc9eb46c99f260f441a3876b205a3ddc7c08ad52c4a1cf4b068b9116de22f44608c4d120a244c46283e524d10bb67c980270ed6199c43185c70d920e0c1e88837205a2b5435086a30f460bb450b8ff513f51b267c983d1004e1dac33388630b8e2b54b1282ed9eee2e4417686b48a1f009c32a83a9053a083c421809f205a1e8c3db8ab308d31ae423443b5804e1954447834d07520a741078843157a392c97286c9004e4b943f08425111e1cf44f78a231086195438287030a1e0874251822725aa0ed452a8985071a4422364c6a10d462adc75684688a1f009c97287e1084a05fc421866710c6171c5b7870512ca0874a32446997c216842d194050de10d668268295105509161d4829d10860d1c333899913a2280c53d8a77244e1cf41ac817f25ca1f844138245209211a441a8f8116de2bc45838cc112a656f2122c385048911a639e8063104e4124913817f140627444cc88631f0220dc62686af12c62c0cb0e80d904890ea640693b486b3280c4cc886307be22343f0880d244e05fc39e88271f022b546268b071236258c4a9840500f20c4c4bd95bc853b36fc211829c869b009c32a95c1093509fe00c827f004e224c44781d90caa083c2e382e18ed6199c431813d05c2296c52c8a65139a26544ff83d10e7a40b47bb86b51f022b543d187b7128e298c35c82ed106a0cdc19a8b6f1606143c25886ef08fa11a2176c9631216239441b86ad0d5e2c0ca3c8f0f1dfe04d4b0d42e185c229b450389d5133a2a1c19788371eee1ad47c086ad0d5e2c0c07185b90262446c1a642e185da0cbc17042ed86f20b841e883e11eee35cc63b8797076e0ee40f280ab12210b864cc89d11406085453b413d94d22af45458a23137227bc53d873d07c20de4197904922a60d4c118822f01ca038c50c85b512ca3bac36e8063027a0a5629d90a884ff00640138893111e076432a8dbf1e7a0f7c35f866704fe0a5452d8a5907a240b49fa87a30f6e1c345314295804e199c00c8893111e076432a8dbf07be3cf413f86bf100a210437c876b10c6171c14a8a6d07520dcc93d941f06fa0bb417087a30f6e1c3454242ed8d7e36fc42087330ea65e84b788a7f2062066c2de8e1085c30cbc4ce8a070d6a3ddc7c0884f11ca25cc1ea8b07122a0bb4416831d05c60b841ac42ed865e3bac40182ed05e20d661df8f0f06b10ea6197899d13aa281c41b86b51762243c10e80e30cba40545424295804e19546df83df0d7e2014420866706f20a541978333066226644e88a0323b61e5c7c0890f160e313445e80e501be23bc58188d5037e032422085ad063611f42428a45194229d214ac379004e19546df8f3d07be1afc40288410cce243c1a88b1901ca087478d8f932ab2129432e8fd923361ca425184bf0e6616d43af86dd0bba291213fc6bf100a21045348a8b144627bc53d8379065e2d2c8a98c772092087407284a50e52128c25f85b50ebe29542ee8eeb0ab63fca0ecc0270caa57040ec96032cb2392c008800d013e02748ad8037003600b410a422da09a164210ad1db075102e63d387af17a2279200cc019004e195413f80b92e4e155410a829514f22aec11690c914ce0cbc50f89eb136a20dc35a8f771f021ab43578b0301c616e4098834d8dfe4c541ac4295804e195411690c904fe02e4b93821500320a541a68a5927e251621a6c21504fe006405c822d2e4e0a543558027106e0d3419787f50b2e1f8c50e85a32742536c522863d84124cc214ac0270caa432410789b11436279c53b8a65065e336c70e837306fa0dfc5598a51147634d498995d1274203340688d4b004908b600c80270caa09fc05c9727042a199c1168843110a0a542f994c6852b15c42bb808b004e19549ae93cd0d3508b642487628173085400c827f0172009c116849d14f2076c3878e0d225e3d7a116c019045a02e413f8295004e119c31e883b0d9249ac0f546c9804e1954008800f029d18f60f58e0d2c02489a0f5ca6d03d62a1a116c0b904fe0a541168467804e195486481db013908b601380b91082195413f8889042a221400c822d1c1a489c008800d001e303c8ad832f006e00b40a78cdb1c3a20f41be94252de21d74aab422d87be212404e8a6d140e27544ce8a5b045a336c35b8373283e1d746508d352de64ec2224c83b11110a5605c82150032009c2178466803309fcbc480b9004e195400c849d08922a2420688891116545441c883b0aee0a542f485f310e9112600c827f01725e2424e9727004e19540ea8a67042a476c55d8a1f13d626d41d4c73d06f23e043704295804e195448c411da7c619a41e140198172085413f8019004e1954bc483a10b8e0a5408e83a9081a) (q (ReplayFast.packedGroup 6 0xc8c1458081089d175e1ce80491bf613fc27e81cd0a8e162697d806c8b0738fc2da450f81ea126e104823b051111ae1ce833e88d30064330888a88cf3c9c9bb442788fa4d121ddc1c71b8d0ed635b875b0ddd07662d48ca90ce211f487441b1815205a457e413d83b204f431780190362263c9d741b18c5e00649d7813d03b218bc00c83b503621d5439e8733084e119c1dd8e0114a10eee31784691c4232d41dd44698d6e0dcc1bf8d351b5e28ac6d8833e88cf380451244278032380452b41b18c5e00640d883b59c3e29aa0d8c62f03620ed43178e21196a380454b8a5306fa3ea41ddc62f0776546c1a5886a876b18bc0d8801913e62b0c5588a9b076a0064317875b1caa3d9c430839925122e521ddc62f00321adc3ad89dd268616d4251872b043a37bc1a8866307be370c1e281532d990ed65f38abe8363306c00c84c70362388465a973f0be621845ca87d30fa2052cb4083c5088e34d20d8c4c728822b0c5588ccb0b1e16242f9860b0cee21843d187d30fa220ac41994750fce1fa455f82e1061a27cc4de80f7036201344628c4d062e295c3ae8ce685c3541c520420f830a060c1a941d98c5e00649d7820f03b218bc7d48ac900322afc4f98a6b15862f9c558420fa0ae04f20ecc13d00321be4317944103b2388465a8aad14ce2ad48c59481073237bc19f8663018215542d685ab0916182cb4541d995862ae46598f6703f63f720aad13714f904f60aa8019027a503c317801903b21cf43888abe83b30bb431787110cae194c33380190b8e2afc4de89f314d62b0c54686ab28ea1c0c0ec83a112d6160a0aac13d159235a4317801902aa1c443178019157e26f45138a6b28ea1c0c4b79316827b18bc00c813d0dbe2b1209ec13d041e0b821a6c5570ef50b86170875505da194c32b86f90c5e388400c89bd13e629ac76c8ac3151a29f49638379065e20dc16f86b30d620d441a9823501c62c3a176c0191136306a170c62f0032306c44d86670ca6195c71081d9803218bc4de89f3144e29ac76c8ac3151a29f49638379065e32ec41b82df20920d4c07180e503b1083e09e80191836226c33e967a83b31acc3588bb7114e23b466c81bf0fce1dcc8e983b4827b18bc00c93af0c5e00640aa8749003218bc0aa813d0c5e00640ed862f1c4200644f98a6b1db22a3453e837919f104f6317801902aa04f430c86570ca618bc00c81d90c5e32d4317801926fa04d4963847d196607ec89f8f67272a0d0c43080cd1fee5dc44bf85e52ee904f609e820e848b5bf4753420f803218bc0aa80190c5e076c3178e210d4a0064a1141db9c422b0a0ecc6df158504f600c889b10b604f442e415595725bf4433413d8032176458582d520320f1c4ee842a826b517c55c40278d723fd200cc019004e19540aa8135011a202c1a685d7110904d600c81551d4a009c32a827f027a09140ec820f0ed6171c0ed82e105da20e441d976b0776109c3f0887f026a009c32a8c9703965dac13f845508a60c9416b82d105b20d0c1cc932116022784aa681aa826b0044006800f013e456c01b801b005a1cf419788371eee1ad47c086ad0d5e242c581834900ea0fd409a444984321bc2213c1db0776009c32a85c704fe07641078ea5027a0914170976b11163d7c1ef8f3d001a003c04f915b006e006c016832f106e1ad435686af1606038cae285b88777009c32a85c704fe07641078ea5027a0914170976b05da20ec0ed899913a2280c53b8a590e7a489c0bf841703963d7c64b87e10572018c6dc953f076a0dcc66b832508ad0ed61ac8c4d18ae0ccc58142ed8b8e009c32a827f03b2083c752813d048a0b840ed876b110a22247288e0d0fc20f7c79e9227001a003c04f915b006e006c016873d065e20dc35686af1eee1ad47c0890b06922c0c03a8135826a0a641dd42459d1e119a0edc0270caa09fc09e81d9041e3a94a8b8abd14f62a2c53494171112222c41d87e1101a392c0bf81cb192e076c1b9845283b70ae439e8db900c60cbc4f789b914460d6462b920b08fa5d9c22a8ab7064a1a8c6668a54827b3a940ec813d085e009c32a827f041e171c17088431d1e076c1228889001e027c1768835066a1c2c1b986c8827b10bc013865504fe199c43185c72a2e04f20eccea5004e1954ae0849b03b25e5c20684492db109fe4208d5282ab006413f834d004e155444788930cce218c2e383b5084e29b4503899d02aa2a1c35a896312f629fc2cb8e03094626ca213c01904fe0ed4213902d172e1e8c2f98dab107a2bb2213c4690e7a006413f834d004e1954449888f076a0554107834d004e224c046808b0caa202c2eb90d5084e4dbc290888f0a1e3f6485a8a7516ae20f46a081fb0bd217c4537936508d64f64bce4469803209fc1a680270caa224c44783b502aa083c046808b1016175c86a842726de148428790b5156620f46eb8cfc82ab02341a6808b004e195440585d721aa109c35f81551a0e4f9c58e43b5869a009c32a888f11260234045880b0bae435421383b5041e11a4013888f11262a2c046834d0116195440585d721aa109c9b7852106e60e1451f850f216a20f47ff92310bd20334347868b024911a6013888f112602341a6808b0caa202c2eb90d5084e2a2c1da8abd041e0f7c824850f156e1a8c234450f869a009c32a808d1016175c290808b0d72) (ReplayFast.packedGroup 6 0x31cc2d641db821e5ac20ecc1a70b0504be45789450b6e16d447080070969045635b8bc1236a10445a140f58972124c27d40e980da2e546d1403b873a00ec066833e807707dc32a81db00da03d41ce80490ebe44ac3b1803b0b7a0454650870f01d212e40ec41158ebe125c248808703b103a60fb865503b601b407a839d00921d7c8958763007616f40748ca10e1e07640978115077507664c1808303b2492c00c87e118a64b1a08ac03b022a19540ed806d009203d43af85bd194244540fb839d0ec61b04097977510761cb412a826b089e116420b889684ab0e7419e41f78caa076c03680f5073a01243af912b08e211ac06687750972124427d41db81ea1d7c33e40f58caa00ec2de80e9073a012407a82550ec213bc27381db0b1201b40668115042652c431e87f524fa54220edc39d067e143c1ce80cd022a18f43ba81f706460b94227830506120c042048415050638fc0fd81db0d8a48d20fbc0cd0c7a1dd408a850f073a138c216833d0a1e12dc71f808b103601ac0fd8277089e102c0ed8aef0a3207da0edc1db19662acca658ea6885b033431e811500d60e740ab8c8304ee113c060839d04ee1164448842d29de3254ad644e3a7ca09dc137844f1702104441c883b174a004212ac0f50caa00ec074839d00920954192832300da11ac06681150c7a1dd4238849119be04bc27d8475190609ac25b933908220da225bc891082e114a12ac39d067e1954b16821300da08241ce8049051600ec06681152766176412a812e88e315242a5886086cf03343ba40f581ea030423541d9930a25b44df8cfc825f124400884b70e1503d601d85bd073a012407a84a3025e1a3c0ec80192a9e16ac2da8609269504be01d80f509c6137c27384a30b7a0e7402480cd022a0d9c0978471041200f425b801103b2006444b84530352102c2088f3d16650956135859304a911c62de839d00920a2410e81d915920064b488bc52dc504be10b8d350de6337c01e40f5aeae00ec23581150caa175c07a808d0b7a03a4024866108e204bc5e6889716bd1956074839d01a207346e345d7873a36bc0248089007616f43308471025e164e2088d3e88e3198418681d915920064aa796910b5a11f42d584fb0c121604a758830825f0e740248b45051503d601d85bd01d20e7402480f5019a0034347858906460b94330800d0b060a2c0408c3f05fe076488a9515166658243ce40f580920e7407a812f0032143c1b3807f17da49521b3c049073a1762097c03b0b7a1954024839d007616f40ec821727ca574207ac049073a0d9c01d85bd022a1a3c2c481d90b7a160c02480190a1e495488a94dd272a12442f4854909f500ee074839d0092049c60980c1025e00ec07a859308e2143cb50459381ea00ec07493bd038e01241ce875f2eae1d8c0088e2888e31954b5040f581d201241ce8127019a175c9de81c700760d9c09780c101ea304c01e84b908ea11cc238865501d24ef4024839d024e033460980f5025e175c01d81c706ce00f425c847508e611c400882e5018257440ec44718a1e17a476f8ffa80771b24024839d01d2049c06080f50cc6143c01d832500da164c656850080771b240748049073a049c28780cd01ea0a2cb1681ed0076085c10993a1096e11c4984806c8d9303d4024875f097613fc2c9806d0cfb084c192962c8cc704bc0748049073a049c0608c132eae07622ebc12f01d201241ce81270182304c2eb8e3b0ec21d7c330c50f03b1175e07493bd038e0124609858286cf082496b800e825f03a49de81c700920e7409380cd01ea304c31e8775025e19842eb806d04260c94b1693e50ebe0d9c2c14661896e160e33080190cc504be024839d01d2049c06680f50c7a1dd49de81c70cfa12e425b801105ca160c00c9233025e084c71e458381d201241ce8127019a03d431e8775277a071c25b80110946304c36484150b051b26024839d01d2049c06680f50c7a1dd460993bd038e12dc00883232f3e224471f8b6c8cfb01241ce80e9024e033407a863d0eea304c2eb806d042652c419293692c5a1d7c12a82ff05ba012412a808d2a8633a47d045d7892213e42c995430a9221821b3c08d0ade095427c94b1092201b2085c5510c4d03d61ce80d1039a37ea074c0f50d920e7402480e901d6175c068810b0c7a4f944f0821304ee01b4227849106ce4afc25b8e0a8cab1d840ec45d7a2f203a6364839d009203a48cc810b067d143e00c812e81d303d4364839d01d2071c6fd80d1034a113c13b933083b3076423bc67d0b5507665578aa91e4e33f207ac5d70d920e7402480f5011603b4ae881d9002e38c20ecc6c9073a03d40e38dfb01a2175c07680492ba2022c7fd819f034a278432a8e3d09fa084c23b847300da16642a4854b29360f14ab8886108ce076207ac39d067e175c364839d00920334068810b0a1e278432a84fd096e3f5407a83232d4d19564f0849100da0c9432a45d78d920e74024875f22561d8c4138fd50976175c27f84fd019a27842b8849308e22f0407a48278ebe0e74024912b0d9203a40d281c7010637ec25c80d109fe13f42a387f5a73e01b23b1c24106460a2a388c26b0e591c3e25d870b8b2613ea364c39d021a0cfa0eccaaf154a17d431881d88d1f0adc3b095d08cfb3c9c2fa8aa48cab1764145844f06ca09522ecc08d0112))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x14c44c28b831b121b8642186e097070044007800d165a0f14563815702ea2182238c47110b514c64db92c711be3f5403f85312bc63622298c8df013a26dc963801907be35741f483eb0a622cb6007800d078a055c0338dc08a63237c04e89b7258e0064508800f0022003401e8037003600b403f84a5013e2d8c4628b2d07ae0f641e28c4d025a180c2e8853110992cb6006800f0022237c04e89b7258e00645088037003621443028603185926de46f809d0022003c0068fd500fe2cb44db4b0f8c8a062c2da84630a1926de5c1849d136e2c3cacb88df10c6003c008800d10d221ac31791330fd620ec04f884508562e7c5f694c297f32c6406f8333066228642dc4b839c1e237c04e8011001e00347ea807f165b0f7c1f68b83131126de43188df013a3f54008800f00fe00345fc8989136e0f7c1f3896706e2211404f881b0fd6219c322895b165a2c5424e49b7801e00340088bf9131200f403f8c091c1e127489c89b697f3237c5fc809f210e02725fcc8df10c60d1c215809d07da2c3cacb8bf90ebe58c45fd8c011c1e1272600c011001e00343998863068e10ac04e83ed06f200f401b801b005a1afc7fc883b1df22e7c4ad8c010fe6303c95995530c9e259c56e8e750b663e64a274c0f8f9a3c82600c09d0022003c0068c7f10ce259c3178b4329fd2fee848809c97f30274431800f0022003401e807f0e565c5c3f08819107631fc43389670c5e19145f6cdeb29fe256a58ecc090e552c3e46f809d0c76314c008800f001a3f5403f8bef10d626241ef8371108a1fac04f4af39c9618ec04e8011001e00345f78b1d1311237e46f959715e64b1c31d8011001e0034700896d11be565c57992c70eea392c5f68b0f22b52fb646f959715e64b1c008800f001a38148874be79d8e28243394bd18eea261246fc8df15e64b1a5c2c8410d42003c008800d007a01fc252872d093a1d74352896c9703003c008800d007a01fc39987490e7a509404f86b710821cb257dcb630e7a30ec25688e70c8e2bea579c00f001a004400c8a111faa01fc888915b006e009400d802d0eea0e5c7258af305121ccc5c0809f16c62e143b09631187612b44738647176f2bec5ccc6ad2bb12e16725800f001a00448db896c9703003c00680110032284412b803d006e006c03f84a50eba1274606939112da38740b6860319660cc416492b895e7003c008800d007a01fc0fd821712da204c659809f094a127246fc011001e003446f8ba51309237e46f84c710c6199c0078011001a00f403f8849170253743af872b0fc2219c327864d0022003c006896d006e00b43a495c719fa20ac41685350b2245ac5794b8191be2e045c28b991dee027a5c0c76110c6003c008800d007a01fc24e8b81061a20643f2872b255a1cf404f4b9991be2e1404f8761098e218c3338011001e003401b801b17020c34192881b0e7a1fac7c088311be220b42c8806d0f7e254c0ac8b06970b1ae446f8761001e0044006803d00fe2e648da8b450e5a256c8ad87e1107621a44338aeb07be18bcb6d896691bf58c45c28b99174a392c5db864f0c9a38047ea8011001e003446f92af1311237eae3884f0022003c006896d19fa05b44618011001e00344b6874f006e006c01695c71772213c46f8ec4976f0034007801112b600f401b801b005a01fc433886b196a1f8417983df093a1cac88787330eba456c4b695c71a32361477c8cfd109e259c56e816d2aa614a458382c91d892e96008800f001a1dd25ccc645001e0044006803d006e006c016807f1df22e7c43390e507be063c3f082f3221e1cac56e915b0eba3e5c4b64b85ac62027c008800f001a3bdc2568743006e006c01687eb19ba239c03188690c9e2bec1ef910f13112e06008800f001a009403f839705152de61aa835706660cc4b324b5f88260da25a8d37109392d163ad872a82b719c43398add0b1a2ea448e815b0a1a17325a1c067054a48d2599c7cb24012cb6006800f002200dc01683ed07e20fbc4c48845013e1cf435588670c9a25ac38280632b162b7258ac019258e20ec41c83df07860a94596806d0a362c547ef4b2d87be052c1e24b2b963a456c6f0800d001e004401b801b005a3c0258ec4330022003c0068e052a6d2c3e333800d001e004401b801b005a55a44358de107fa361c62288511d8e4c7a57ec843110a221c32c8e1295f7038c59687090e0e1fbc75045478a8e153434d4aed8c122b124f5d15314f60cbc53449d58f563de24e8c0c70b5526fe552825519f926ce2a693e10c4d0b861c382e09307141c3fb877a92ff283c00c8a2692fb001c05392850b9e25ee2b0850c92d318ec3188a6b0032297a48cc64519b92456562863515491a063408a888feb2a2c3fa8a68921f38bc56248dd867e02cc94e487f8aea076243ac83d0b42168cb76823d1ce5209e92f8a688feb2b149a58bee8e1f5134546470b95d216a2364ca5b22ee29a2347ced91c4650fa33ed0a50cc716b4330ca9909162ada32aca5f07da2a022ecc5ff1515175e14882ce8b27388c5d844ef82824eaa255c22909561fb438444e7847e4792271c84d10a214c40af9250896f512403644a78f723e52238c85d0f9e3602235c21900d910b625384ab15c106de2fd81b687772d5c4168c490586096495c42e5953e17d455442559e4e2a942fa8aae83ef) (ReplayFast.packedGroup 6 0x19144ad8967093a028489c8ff9085620ecb6d4967801a01fc00780111faa009404f8b51011d249e30888df8f66213208ecf81160d023e46f809d004a027c0078011001a0474434886b0fc218bc31d8b9f2b2e256c493849d12ce02840474967907220eca7f950100ce1e6c16d93e2924f383c08ec8df002211347258863001e00341ef811d0fc2219c317892710762cac1e195971bee256ca808818924f1134725811d0fc2219c006800f00220f7ca9b915b07fe0ff446f83a110c6009404f822b2aae00f401b801b005a01fc40c86bf0e5a1ccc7a6864d15ba249ca9f83db160e1ef4427411d801a003c00883df2a6e237c1d0844d1c96009404f803d006e006c03f872b0e66047404793010d42028435f896d07860ac463c8c39057205b47829060823b003c008800d07be54dc8ad809d11be1134725883910762cac1e283c32b2e259c596814b0239259e006822b054a259c508815721ca01a406f950712ed259e15294ff029617943cc9003161a4f8a46fc011001e00344b3814f07be0fdc46f414f802200340078967089a392c012809f0456555c01e8037003600b44348bab10d61f8431786450c9e256c0a78ff9108a456c1be832f1bc6164e46286b4829f009404f8011001e20f435f814e889b0044007800d089a003403f800f00223f54012809f162a003c008800d004a027c5d286bf00fe3f544cb822b2aae0e0c2178863007a00dc01687e12272456c2158b9f20921fc44ad8c0f2566554c31d864f12ce164c5a585dc974b003403f800f00223f54012809f093a2d463f28b1590d2265e1ef83ed131224ce4228370804b08acaab8011001e003401b802d1faa01fc37c8745004a4b1c474809d126626244cb83df07ce0fc41f7896706e22d446fb895b174a18ec32688af12ae206c7f996d3162a14dc24e8cf50b212e965a8802529d12d4601287eb258d265e0128b7f258d24ce115955711d202741c18745004a4b1c11483ed06ae409c41a95e117dd23a62178025258e08acaab8011001e003447489671cee2624a9b83df16fd23a601292c716fe003c008800d085e0f7c46f8025258e23a44338801001e00440068037003616dc1a584f091d3003c008800d0456555c01292c7006e006c016886511d226dc0c983a1085e0044007800d006e00b420089330c9a01ea474c025258e0f7c0078011001a10bc1fe88dfaa6e26223ffcbcf0ffe159438448538456555c7ea8011001e01fc006838311be0272012c011001e0034474896d004a392c4098011001e0034474896d0d46006450880251c9620dc115955711721d1401b801b005a07f42ff90a52a7a16a424286d30362214a012c011001e003411595570eea027401287a324564fbc24e4025804a4fda3ced5970b3b223c42d40258022003c00688e912da08acaab8775013a1a8c00c87450df200f401281fb161a086c78386d700d611f4292885b0eca223c3d295970b3a127427d879d2c621f8485148e98032284411595570e8a0044007800d17da26144748d5d06fa08a44cb95970bea16ac0608775068602740fd9012932f23a46ae800f002200345f689850456555c447847116a123a60078011001a2fb44c28ba5013a265cacb888f0456555c4748bfa932f08acaab800f002200345f68985132e26245d2809d10861be47ea807f06e2431c1ef838f1ed625da4cbc011001a003c4b38bed130a08acaab8997065e027441b88910d562fee5b8849c97db08acaab800f0022003400c8a11006e006c0168fd500fe17fc85290a7109a16a40b482cd0a762c1c5fd89671c8e2fb446f915b04522ec41d39315250a15842e74bfb801e00440068019142208acaab8745214e42940b485ff109a0b3400d80370b5214ec626894711ca22f449d86cb005a0e846ae907508be28a42478b67095614320adc7ef02b52fb6008800d001e3f545e68e46970b0df41148bb107e60fd41978b6329322b6a4dbc22906fa1d14382883506aa0d440c786ad0e123da469280df01c628645818f911ea123a63a287e31a4d237e1b9837d16be26223b8c8410dc31d7435b872c86530b64194422b936e4b1c0078011001a0064508822b0bfe26142fa95970a63223c240c5f310b908ae4db92c704ae0044007800d090208ac2d580c11abe32ec4bb422b936e4b1c12b8011001e003411584818dc22622115c00f002200344db92c70032284429888df013a00dc00d83790b5616a4115896720e60cbc5d88191014a20dc5c28461013e190c571422b91be02741bc85ab0a620e84240843d0876058c0c38319136e4b1c00c8a110b52237c04e83790a620044007800d006e006c01687710456313445e88e5118a41d46e9845f14511dc64db92c70032190c50844818742237c04e83790b5603040078011001a1dc44c28481136e4b1c00c8a1111be02741bc85ab02d21dc42988011001e003401b801b005a2fb4321822a890326dc963853111be027415c82c50882357c4bb81bb2b2e223c6c0885c845716a4240852d0ba241d4053818d11d22ea44538add145208ac1a84bed8b5605a401b801b12511dc64db92c70032284446f809d0022003c0068037003600b485285a915aa391c5cb884d10a23574166853b189a22f4472894720ea117c2b08a290a1a1dc441b4b838fa61f1c6e0453187be26dc963801911be095c008800f001a)) (q (ReplayFast.packedGroup 6 0x51740668277021a5174060803b010e02cc80184a10d7e1e8c23a847302220b6ca5781970f420904794942f05562b92120c1fb0a0209aa0cbc6bf0e4220fa088c10d097a11cc23a945d010e02cc801803b072e04443f0880510121c4c392800d05120a140e38119064a1f7ca57854b1e52065c31786971c7d04461cb810d097a11cc23a801728ba030404380b3200600ec35f824113561e844cf855106ce0444191863d0019090608684bd04820034239847528ba030404380b3200600ec35f89ab0aa218f679486630a0316b4852863c821b5174066803b010e02cc80184a10d7e0e5c08688070a010436a2e80cd0076021c059900309421afc1cb810d0a03140419e463d9ae22a7a280c2db041209bc3ef80831076151423d410da8ba033401d80870166400c25086bf072e1e8c3f08787100a2024006810d107611ec13bc33d0412020a086c397067a071c066803b0d7e0e5c0fd820901060a6c13b844f07be0434135427784ee1c42277c40b078513864038809001909be393826f0e610d9e90e830104fb102c006426b95322adcba58ec4821b21a40864197a776219c086cba5154d02ce034806701a24c4c3ef4087810e02cc3e687cf2a0d02ce1cb833f04d6215c44a8891072e021c13a803b01a203345ca863d01060d9c0868197107621d423a8e3f0e5a09046f3803d0165065e5ca8849067a0b6caf581971fee09f409e85e884fb00f40ab80892d25065ea17827c821b021c1cb827504d6224444a80d1172a033431e810d01060d9c01d84e10b420cf471f8277089e065c1e280b289c3021c01d80d1172a1284066863d01060e5c13a833d107e0b6c38b95eb08f504462278111050509f671f80b2821b0d9c1cb844b067a00ec1cb827d021a16fc094410d872e04340d2919886cf4abc42292b524fa021441f80d507be07ec9d08e3f181221ac4cb42e584ee1162135c26b0eba0e5c937833c84eb1b043618367067d09ae043827505b6085c13587d884eb0e5c1a280d110ba15440368325051a044422c4087872e021c13a82e486171ca4b6e881885cb0e5c19f8087226a217213ac33f067a033c16d806d04d7154442e40d394820dfc53540b389c2388409a4087810e4abc95a9179016643aa043c891112a0e5c043833f01825534069408784d6021c1cb833d0eba0b6c1048275056b168c2d0808284eb215c42482750bd257ac291878f0f0e49145634275962204f2135c891010e1d7c026875d10ae22541cb883b0e320cfc38b833d29620304aa6820901a617bc2f58545185e57ac4ee85751c4a01b44d1826a810f215c44a8891072e021c41d8845067e380419e80c12a9a0b6c10480d30bde17ac2a295eb13ba15d4712806d0a4609ae00684ef158d034e71f8f6710d60f7c1e28f5307ee16ac52f85f514c1021e1cb833f010e2bbc0bb80cf0d7e22544488397067a20fc10496f3158e38fc23a872d048609ac22783df10d63d9a043c087072e36bca9187d8810f01ac043808d0f9a573c15887d10a9615142a78069112a170442b8891072e1e8c19f833d2a9a034c7fb80b325a2300417282750a01021e3e887cd0a9615142a7806b00d222542e0889110ae0e5c3d180850ec6140427b833f067a5534069820904da09d405b8c0d1fee20fc2f782b50e3a38fc18583df10d6021a606c1fb001a38541e48f291c7e38841228cb315851d8e1cb804d22561d8c15882e5867e0cf4aa680d303f60f2405b883f285e1a8471f95110dae0b94b9e4c09953e32cc5514085908a4afc95a408381060212043ca411c2e29aa042c087010a0032600c08b2792113c228889503ad2fee0d0844e979f2f3c5584bed909a2b125e8cb4b14f92f3e5628aed10992e9609a90ee970337a40064b519a222b12596c5ff154d21be78a886f15b92cae3a88add160e1f044268b158a6a355a579c8932e4928461688326932f2bfc558498986620ccc4538509031526160f6824c92ef2c143f181e5169925b654680191501259e73688a292b7108c212979b0019214e06d83eb06a51e7643382f310d51dd61cc8452893b003432c8e8a889b216c7d68b948457207c221414f884a0032050d39d110e15f4444409f811a10aa04ec48b146501fe8d986ee807b49741e14037961a0cf2016c85b10ba2dc45ca87d302ea4f8410894ee804b39cc23a872c80372e543748f1680232a4c3d28a96801b00340078011007a08acaab8025013e023c963884117020284a1286b71ff24b4c3f0875b2c62006c4c2802d013a32e485187a30f3900b60078011001a2f4400dc0a1284a009404f8011011e4b1c420800d001e00f435b92d30eb658c47fc87e117020064508807f094a12741159557006e006c0168fd50f4e3034939884f02da14d42c28f4d255a32e45838311013a2b7432385b701ca03744c4897707262d7a050c08f258e003c00680110032284401e8025013e01fc252849d029e0284725414f8456555c0078011001a00f4012809f00fe023c96384a5093a1e943528b8110a61b5c1008c4b108200dc00d802d0eea027418d8d971aae1f843f387e90a664bcc263814f20aa130c7c7414f801e0044006803d004a027c03f808f258e129442080191faa0f7c1b88b2d1b1102862ff8c38811f218c012809f001e0044006803d1faa01fc226808f085e265c58a886b029e1f84579862f2b2e) (ReplayFast.packedGroup 6 0xd6656294eb10d10aa68b08e2283b7337431f8f9d0e41033e9f38c20801f033c00c800f0f8e0d7c80181590f961f240ed8a77157a2afc4d88a1b13ce3be415441db8f460d647c981da86b30dcc00c8a7d158a40b454682e11b5e295a0edc73d06e61e8c3f581db105a21a4a67830d07be074422741db8fd61cf40ac87a3109e076c4cc8a031f023374415882d10b221a20edc7a3109a1fac39e8f7703b614d441541db8fd61cf40ac87a317223e7c583882b1f3a219c4528868819f1e8c3e3900302b200641af800f019e199c2e38b9103b629f4562897f157e3e047bb86b50e7a2c1c4b1895309ba1b7432881910b72239c1ac44dd8b6a30ec25983598e0255020edcb9100663be40ed8a77157a286c154cf9d1f023ddc12341db9df22e44019873d0fd62dfc66e8f9f06b220ac416819305de231466c8951189a24142c883171a4a12b469382328293052404140cf819e003c3e38abd06be29dc80181591f023ddc4d88a1b13ce006455f8f9d03b61fc4123ca051cd2360a0edc9b11436279c00c8abf10ce21a43268e68819f00643e3835f200605643d181db0f461f1c80181590b8e00641af82470f964f9c33387c90552137481680cf151913763f584dd10d1033e1c595071a6a0cfc8a580cf19f250ba26ec0190f461f1c33382a92006056426e46e79a6a327c19f44dd87f21fac39e8867105602647c08f770e122e447f142a9958a27bc51194eb0e7a20ac43386dd0e1221a47ce83fb118a41342568fa6848f076c1238ac514d238cc5d84247848e27cc4bf89bd14d61cf4197835107ea0fcc35a88c50fda20ac2ac8708848f1fac39e882d10ce025c8b58f811eee1c244348aeb132a3f8a0edc999140629ec53e873d0fd6219c416916b109e3e04384952d10d1003e35c81db055214843c784dd001e091c26fc21103f1137615487870a42076c00b87cb27ce006480187c90f8e1ae40e28657242e20ec32e81ed0dce2d4c60e872709ba137c34b46e78eb6166c34d86971132541c2e142a983b6004c3e593e706be1ae415486e70f4203f408787110116194c9b34711802e003ca53865c8dcf076c4038ead001d0aa6154971883b71f2c9f3835f0d721c4404191bb0a46499c31781db10122db44d186e70e551c463e5900302924f9c2d185eb019e52221afd00302961f2c6fa86630f1e0d7c2f887110b46020a1afc7cb1bea1e24801814b0f92198cacc80191bde00349d0835f2d1e15e45f08e012a964f844c286e90e56211a6fac6b92cfa559a1afc6b900324e8486b8be10f92400caa98df502f60cfc1af809e9c5f124cb9d4e2983a616f434b4e23801a201c04d42f990860dac17c8d009c3f021c42d4e15a35e154442d4e138b6a16a43398671228a06f42ac88ed127f24fc25a4e118be656da705c83906de07d48634e0985f64a6a701c79d1ee937ee1be89b724821d1c0728835288e3bac6f18cd89be705940b6867298ab31540fc4de983525bc26ebc1b90ced25a64b48a609ba72a345588a571cde2a6a182c41d03aa221c2be881706063fa2129c30504a5371e18894871d5536c63f9947c9b57140cab84da3ac9e2a2a6c7d6d7148136263df90109af7202c406800c9af32aa43d28aac9ae715d43cc4d718a0e495a6b7c6bf06023984681971881431afc886880504fe06a42c180a1138615e46534d6d9af200326b2c6c12e39358e54083e714e102fe05f80829863221c0d48884882f105c22a40ef94ee30c4537403981de00e26aed3411eda228a01ec343079202d40b9803c9293158414b8913129201ec32592c49aa7222420b800c8ec715443b14d4b9122210c5a78e191a8b31a44434d3f889e34fc16883c29a7f0c9c695c2f7078534064218c151c1a3402694c1d30b7a1a7a693c6af106e079c383467b948a19ec5294d21952e52e47074d1787c60f941e692aa9a271afc8c64d0b8f8e1ae478e906b136534261cd8f169a0f19ccbc0867090bf225442f410b90ba042c42d4d018cb2003267cc523010524ae00b86bd2b7503ae4958a7e80ff03aca76807f010533d635b82170e1a3c5c5ca4ce98b4a5282673c85b10ba2e5437493e099bf223c2264cdb81a20e3c19f49b393662182656c019111e189a652c3ed173d327e0678082992f1f4c2244c2f8cb230ba63bd54d067d31a62be858298b711ac19e4c5988a6116417d8326988f005c23c9228985f196c0064c2d802e1b0c7394c27802e004c9d987150de1308690b8f288af7004c652914f0af6206260fc19b03320dc260bc7350fda55544154c138d461aa411a411da3de2b5408e409f8116027a607c79b0aee1e7a2a2c79b0f4215142924c0d843a3342600c5b50b7218c44e34b8787222f0a590c419212d2c468518a8c95cb022c0468428958f17d455343bb8e6a1eec1dd442b95322a4c7f08a9483430f241e181a1085527766c6885a932f108420f800c91d32ac454688758b1e345a3b1c3c5098205d403647218c825d9238ed1bb1642020a38cd6351579075ead381d68e2f42942d488c3018e030c85847118b422e1a331c2ad079118f640083f910d114065308d1914e5128620b841511d10d9e36182471c561ca2191ca410fca28f2142c85b0d1a218213bc00d049a487a120c6b70eb60902135c2db04350906b8396e0832f1d2454f41118d7e023440391b8821b45444d640b3872e))) (q (q (ReplayFast.packedGroup 6 0x57dc4444df5908612726deceeb0ee524ce12189329b0715a417388c48e971d2c3dd82011d8906064cc85f50b5621440b485a9109a14ec50182cd189a23942e780a7027606043394d5d8b9e172c4be813b00ee1432693c41307221142692cb07117a2b745148fd299f3184c4e84cef95aa249c62690dd0ff621a2610c3f11b0530763f983ef10d1190632090d30ce504563ae81152399305e8219250893b223c24e8e8f185e22225fcc90704692fae3a48a62976f1b0436189e097331f8cb6a4b798f021e0c3f487e721152db68a2848e9663086424b950695fb13242d448758b1e2aba2eec87514990dd61ba85dc95cf551cb1743bb80ba0eea26ec84909b92b5e41a944693df1a8c60b41b1803e06c2138c01904e125de39a897690ab182442a49cd8e92479a4d1c01929c9260e355898291c305341e242818e6a0a020abc8051661051e00c8e568107051c04141418282020a0a6c14d0105032e0658082819b0334041415382a6020a05ec0bd010502de05b8082816b02d404140bb8176020a051c0a30105005600a81568027004c0ab40f1802603c238cc71914a9236e52a8d3315310e061c0901290b32954545871997d62a6237dc5ff14951766a6385d907a217fc53845d98bb22a02295c5f52c29056e2fe85330b51048e0ad87c7024628fc0078aa5157a1cf451189b920061e8c48c8ac516c614ac534837f1976037c31786470b721bec54588930e321f843f7888b07be2fe238cc1d10e7a288c4f789b90f4620ac4db858114aa1a6c0bd93128df728fc06f8a2313de26e40ac8b790e02158a295c7c7157a003c552900312322b14421815b0e7a288c4f789b902b21e8c5b1852b0b6e16e4317864721922a2c2b187e10fde433456e86fb14f514ae3e38123147e036406e800f154a2af45b1900302b21e8c29583df249a104c20e8a8b14f60e1439e8a2313de26e42b187ef15ba4f1c37d805d0bfa349c777452b8f8e048c51f80d901ba03540078aa5157a2d8c0ad86670e7a288c4f789b90f4624645628719105620b4031885915ba228c3578af10e0616cc295485985be0c4c61790c9151514ae45789570a551c6655e8b630cce288c4f787e10fde36f457e88af0c5e30bc449895718762a2c295803325ba2952295c5910a5614d42e5415b8f8e048c51f800f154a2af439e8a2313de26e480181590f462abc48a815b113a2a2c2d1838519aa17dc38c8b6315fe32ec06e8a691982210c677882c82b71f1c0078915155e048c51f8aa50e322bfc65d80d5179a29a2091c7c7157a003c091891510b2056c2178aaf144627bc4dc82552731056e42c87c70246003c48a8aaf154a2af439e8a2313de26e480181590f461dac5458ca916c62bfc56784b1244a2abc5528ca909622d8c51189ef04aa056c2b148598f8e048c0078915155e03dc55286cb14d2216454582550b52332cbbd9145091e11dc57f8f032c3e236c49b48598f8e048c007885891a702340448583075121661c98aaf154a1c6457f8843082603541b641238f8e003c5528abd20061f243d1812311a621642de88e114d224645628939912624e2470cabd153212b439e8a2313de26e45cc8afa90b303540e7885911c20e6409248e18e7a05ec48c8ac5112634a42c0859710661284186905c90b3073c470928b02f6216444989191589238654c84ad144627bc4dc8a55009e04a41c98dfb14d1234e3e388e10b7a234a49cce8f1a01238680181cf0f8e003c55288d3073224642db8ac50c5e224c34e85970942114a469c8e71531048e0e781590f462a2c33380f7157a1cf451189ef0d962d8c48c8ac5024629a44d185b7187650ac2da80d50b7a12c449c8a552e9200cc3f7904d0b2223844a980e111a524e60248ad691a724e4469848f15cd23862db8add11c224e478185ad0b5617f424749a394d2210c5b1873d144627bc4dc862f0c8e158c3f087ef1b7a433456e83df14f61bec2dc8d2711c2001c09c80a51aba17f42d546fb89621bec41b8335066e228a091cabd0e7a2d8c51189ef13720de44c685630fde336445a8123134616e43808b7893472d8c2d98bb682470de455e873d01ee288c4dc85b7187650ac2da80d5008a16f4251896f19a229540248fcf1f46048a4c6c64720cd24565528631155d1c6648a8718930b219ca5e93b690b307447d54711ae122b122d1caaf151606ec51f45a1a90651a42db8c3b01be28ca24ece8f084a1272019c7411aad00c622c8e0908a5003e1af801920061ae4018800f184621142d185a101060844124936927c20cf40fc838f0f1e1e24a6f865d15ca0dc2007c00f0f8e0064a2d800f0f8e0d7c3d1884d0066137699794a48067400c00780310f4600643e3884d112e0e2c01995a727160f7c229429b95da2ac2018c0310a1e137400c87c7001e0d7c3d186b9108e0a6c10886f308fa4d14426938b294a0fdc413429b8d723ce414d8082806313743d18031109a00ce007801915621f1c5764031801e0d7c3d18031188a29ca018c00f0e2221641bf837d06f2003c1fb8f9d1a322eac4c2898d13461c84018803322e1268e5418a37016629324c6ca0713ee02cc4fd4985933a263405989908e23003c388885994c227fc4e6899520763e746ef97648e231e8c007832f07ee2bac83b8e751756378c0188c451352284c2c944dd80321f1c007835f27a9) (ReplayFast.packedGroup 6 0x131c0058aa716922ae45b88ac3158e3d7c42e862702b23d846868abf1572175c3d183b49ec31cf435594750b5220dc3818335066e1174b3445d7957226f44f98abf251a1adc3ad875506361bcc0fd8cb91aae14ac3f48f4b079a175a7afcac31572131c4de89f30a521f4424b83b5157e3b8439e86ab0e0616a441b845d066a0cdc72c4b499d0629f40058aa7151a2ac44de89f30bea16a424285ab05da2d2441a8337269a234471f95828a5718dc2954b4980162ac455385f50b56131c41b8aa7156226f471f8ca91e0627e42e542ed8d523912005ce8314fa2a3444d8ab1144e26f44f985c705da3a9455c8ac326fa2d240058e1c9eb3161c3f389cc801712143a487a50d4a1b5c19a83370b56002c305894f20120af44b587830fce41b25a4c7a50e921a945a486d69ea338fc6654edb85260bd2741c89b1d062b0c7528ab109023b6c55c87490b563d7c0608f59154e2a3451389f31ea202a406180a7106e407c52085cf0d460cfc1c7839b0c6e18cc5359701206a45ba7afc1591cb93d665468373070a0cfc52080d102153d467528ab91562217472485ab01823d4442d810b02ea198c1d08849144e26f44948343078a0b1413583df0882357cb434f518b5603042d48a27137a27cc1a1885b021607ec3d1817515f20f1435483df23d2402276dce831586226c5b84e8391363a0c0168ab89d071dac36589dd10b621742a8806d05b6491c16a833d007a0f0c1e4837307be312caa68edb07363a0a76dc3a11db53d1635288c1117a244c453845f14021e0c3f482969e8722b445e88eb114e117c83a4f3d921e21445624f39908a5144a64836c9e5705940b481089e5327740854f218bfe2a8a19dc6b90676327c80186f088db1ae477187c72ae21bbc23684970926023407e8f209e4b2f6c5584f218f361e7c2bb85249e370f0c20d84190019199604680890cc92b866478ab081bb037406c8ae09e2f5ea42dc4f13811a02242c1970e92b7256c95a4f0d8d6e3fd23bfc77f14d53c265e1809112693c1e3f28aa283ef07dc36c419581ba0652780cab30fc62ad277ecd1d14b93b86a3a8abe93cf2af43f18ac0848f00647738ac92d8e4bc467e8f770f6e3b84086884f288a0f5477e8abf150e1fc47ce838b048e14e48e086da848f006455f89e71436091a77ec0191fc2204c5468ef383f64da2773d4eb15793b861978de3003233f47bb87b7021a213c1ea8ee11436279c55f8e750fe241dc5028add1e0a038c7744ee1865e3f8440987ed0d4627cc5138f05160e22f498a88fb23e93a9e56496c7288a3a9c7cf8aeb137a2b1455f923719fa3ddc3db86a305023c14416884f199a4b0276fca6115623b9457548e991d22a6a76ecc9f017d2c8e59195990bd617bc2ba800c964705445914edb909200642468a27137a32cc16494e098571d7c6154ed988260e4c7e14ec980620cf274fc3ef1d3d25b6318863b12d93af6321864719b13ade28685ca9d5b1d7c5e04ea1820a439c69940f98c622bfc07c86729d1f1eec57c4e8b8c5e36fa744d083158139ee3f7960a945717fc52f4747895a31b43a38a2a9cef221c442841f185d39be44295cd185d39b68298c312b9a0032733c1cb08a51c5e2ff87169cc7212c2d447078e0e0bc43814e5baafa21aa72bc6310bf2214416685b71be619cc78c88370b9e060c0568c4d07564b7a729c0df1e1939461ef940121c939360208e809c97106c4704e478fc237da68fc3311a3d38f632790c29c77396ca3f440f881e10440064e3195fe2aba70bcc2f1115310e6218bcc9c1345ec1c5840717860f14680cd01033e004a680d4ab033e005261ac8931869105e0e5841698eb19c4339853718e9326e3f6881d29b20cb25b0cb0f1dfe001c7954b5599c20daa58bd0d303812bde3ae850e8c97192c64d49d786f229b41a3837f19ae00ec51749838b2220ca4bbc5ff1b21220688684130141205e0d280f08eeb1d5c6ab473f818616b239ac7410dff2c5c41a8ccc8303060453d467fa1fe29ba2edc8350dfe0d52250c831099233da077c5db01de223c20a873f094229645ce867f10b9128639f862f0bb603bc8ae888f0032263c20a8735094228ba39aca7716c21cd239fc5db131e03bc8ae888f003210548648a59094228bc9ef911b0e6912860e9877481df176c4478d01185e296439f84a114f229dc3f18555131e29d43d280190e6a28bc07785bd218229ba077c98f14ea1a742cb80ee8e6b29c453a8a770e6a29e43f18999140657cc1998b0500c632ec3238ae28943223c39f8a77185e128440b888a8e7f30bc4208bbd1c1a489a2edc5db0e7e131c00c8a710cce337c4c18a7914ea1a943d28749185e29b44478999140621047048885111229643f083df06f2365c41589d715f214cc41b833112d6412495c45db8e7e006453884c7111e199c44085db14ee337c4bb48818112023453c873f098e0064538888f0cce38c45228cdf14ea1e943528af707be220c211888101020bec52c8af912ee07ec53b875f1c2e5e645174af7803229c45e5898394ee25de53c87e314ea1e943a489d7105625dc2998983169a20b42c88af716a938c639f84c7111e199c66f8a6d06360e0c3aa8a791332280c53a89d70f4a1a9457c8d9704021f8c3f38d5714ee14cc2c88bcb12a60f7c82a8b068e7f29e466f873e9c132104b988c2f177a)) (q (ReplayFast.packedGroup 6 0x9c453e884904f6199c18e8a6b09820a342f58b370c5e0b6c7ee8f66851b0cbc3a485c7137a27cc51382b503ba33f441b86130c221a9c35a896316060a3407185b7223602c40c68650898309c453e831d14d60cbc0078ab90e921e8c4de89f3144e04b426082b503ba33f441b86130c221a9c35a8b03051a40ba260c27114fa0c74535832f001e212413d89bd144e523426087df019e01a428d960926ca00347eb862f05be3d9c278839903a62afc0598af6898309c418e884904f60b6c16a84c1072e0e64520834314ae29f4535832f285e4d94291878b28a607e410e877e89830b6491e936503962fea18ec84904f609c41c584c1063a548c1c580cf291d13061c5800f157209c4424883d10760ad48a58e19067a07ec16d81ed10261f7c1b58abf0a36582490f840e863b0e2c007948d0bd62cdc20782d90d1109c6138831d0d8a1b1c3c6815307910c7618e83c1855610241e1431d84e2212426082b5063a1d8caa9871d0a3617bc13d926702a50c7626082b504e21e8c424840b258e148418e87a107822d44591431d8a42102c15a8271109244c413d85f129fe0c740a944c184e2003c55c82ad098233cc3f084d5258e5bec55f86a30786101c5358a1d14ae2c7e1048e3689ab102c99544c18a4209f46d9427184e21b1c6d985c509aa102c29092c684e3212413d8271056a2c7c9f3815316450c76291956f0982102489892c70bd2201c18e4b1f8d8a148ca0493fb27cd2c466aa8abe95ef048409285bd009d2b8601c800c95b3224c420880513f3221c4428415185d245e4218e6e921f5c1c6f4446988aa0c9c82f808d011211a2315c095013237722afc06b00ce18aa296c4610b9616d429689f90abe23fe2478e7f09690c7600c806515722afc351831d003218643edcac5003218ce0328d5b1571019600c87db0a1e019472a8ac480cb0064424806527ce18cc55840658be630dc2f9806491d311f456c4825986e3d923edc6b71b3a006413d86b70be600649f3861904322b1461b90a08edf40a4006476d94d60df452b466b95b20d0a319c0190cce09ea307c151163d161e2c386330ce1175e3a4827b050e2ac42f986070c162b1c43087a304b21a8c35386a5157e2b0c04395b70f9e1f3452b923b05c2175c307828d851a169c36d460f94d629047b3866b2065175e1c5914b1a25159e09a85a8890706dc06c8ae6863b09ec12c82870f4621842f98d050f4621842f987bb0e922ac44de89f314d60c7433886731052120cb30837f1a0e159c52b83971991159e112826704c2040480e431d8f4621842f9831d09072904213c39919910c7653587a310c217cc5588acf14d61ee43dd8ab1144e26f44f9837f0b5616a431c80df018e1214692425995622be40fd82590c160a1c18e89d114810c761cc903e84b31d2457c81fb0daa0a1c2178ab1144e26f44f9842700ba14e424185331d525dec33c88330dba061c1738a0919b201ec48b831d03fa0e1c12c88a726d229ac19980d706a9109e1438af903f6109c1008e3714ad109e3a486d5090a2be40fd8a27137a22f441b89bd13e628a419e838b14d50a360fd8a2713e603041a283970732295c95e8a4084f72b14146827b15722b145e793a70f7e1ef43d18ab1144e26f44f9829b0bae183c213875b085a2afc5538f3d214a18dc2d48169117a2c1c49d8e7b0acd109e35c87a3084d183e35c8733084d175e5588bcf05362b1413d87bf0f7a1e8c51389bd0ce219cc412881d035a175c5209661117a24ec9a28567898e2ae423e962b076a118422e85668baf0a1c5e78ac5274e09ec55c86b90f46225c01d8399268a11f401886f48acf1c0c55f44d58812506c28d955285cb41d42d4845f0a1909ee5588a9b0b1e1d4c1438897179e2b149d3827b08fa136c3df87bd085e289c4de82e51096332c33c818702ca22b447981bd020216c2172cac50536214213dcac50f7e1ef43d1829b15622a6c2c78ab90d722b142178a27137a332c33c81ad030e21440b288ad11e606f43a98a27137a27cc37786f503f609ec52b8041130e13642b28dc684f709ec17244a18dde5af43ed428780160a1c5e7428d853633f2143c28700162b149d38ac50f6e2ae435c87bf0f7a1e8c54d828d085a109e21386ee885b1d6c287428d85362b145468a27137a2a9c42885a907a20f6462688bd214a239449d907508be123a143c00b158a2ac42168ab9050e1e8c9d386b9051a42844878f50851b2b143df87a70f7a2ac43a9858f151a289c4de89f303f6085c52b838306362c4413082f10536332c33c8c9b030e15a48b74287885a2ae43a984c71ba65d5c2168ab91562002c3a984c71ba6085c5628da5154e2bdc646830d151a289c4de89f3009a2904143828d037623a410e838d1e4a183c3068a6b0dba33040c8819319f510b6558800b0ea62b1426386cb151a163c3db8ae11ce232341898319026a1edc3a98c4b09aa1b546aa86db0ace1aa4401820311fe25e2005c89b15623a0c0058a9b085a1b2c09a937d0bae3a94553442d94fa2a3451389bd13e62ae45b88c1b15862a9c5a4876d28ea1aac3a985f50bae1c0c66588370c6e0cd419b84a1062610b23b6caa70b1e289c4de89f3251a39c43d487ab1fe61db43b78ac70bae20dc2e8847f066a04ca5a4cc1b154e11f42ebc5f50b51002e7418a7d151a226c55889bd13e6) (q (ReplayFast.packedGroup 6 0xa6e029805500de01c40398051144e07cc4478019022228148d780611b02216cb5782db05aa4da401e89ff202e280a0f9ca27142607cc503829f235d07ce037807100a601cc0288055022228143a2809701260e0c13381f3070601bc038805300e6014402a8111140a1d1476981fb0706024c04a8343067a03041c7829a84c7099c0f9c22913fd041e0498095020d0446029807300aa01c4028806f02225abc0f981fb04c632ccb56426384c6282c3ac81f303f63b4c2248a27108207cc35b805300e60154038805100de0444b57837306fa0e0c1c389ff140e27dc10c8211179a4a5c2098e192a0e41ec0068511092a5c2c25e847b06423f6c6a58a228893098c505875900a601cc02a807100a201bc08896af0fca3e7a17ec6ef05c317fc686426383e60bf40fd875b0d6e1d54131884513fe0df41704263812e024c396821d04c50bf60f981fb00a601cc02a807100a201bc08896af012e026425d875510621f945138841012e024c769826306e60df41c1821d13fe281c207836a854718ac5094247812e02643aa82fc83e7091c5118343067a0304049809506e60a8c0848a0713ee55641c789ff214a07ca190c09701321ccc17ec7a710650a8e049809506e60e6414d424795960d0c060805300e60154038805100de0444b5780970126025412396ad0ea21a94133810913ee0cf41cc838f140e27fcaae9558848f1adc0608093012a04244fb80d1172a1bd4378847d0e661d6c7e441f387da25fa088c097012604443aa8247107621044228a2713fe0df476981fb05fa099c10e872b09461afc049809909b2376c5058a0f097612e41a182a303e6556c2da42a38126025406080cd053704244fb41f383f20a8c0f942478536288c08883210eaa1afc04b8093220e2b6451384490946376c507883f056a0bf4394821d0492091c13344498d7e0bf43934363812e02647dd410781be041a190c1110d7e281c1c18321142e0b8604b80990eaa0b840fd8d9f0de10c8614d8a23012e02643a88fba85fb1f847cf42e18eaa3b4a14dc29b142e1afc08887c716e61bba16ecee306c61f1c377957108da4ee214dc74d012e026414d8cf110650a6e14d8a07112a284c3a69646853f17cc78c429b8e9a044435f8257012e024c04c842f070620cc7cf8ed304ce1e8c3f0885b03f608743cc879b10c21ca4395854310762104422833d08e6486c2b9834311360e7c26a80cc848f0df44ff4111853e0b741b9829b02221afc12b8383070e0df450389f713fe45e491d833d15de3864586824704e21c4c91a429f9446014c02a806f00e201cc02881112d5a1edc14f42dd8e663b4c0fd834301821ccc769811100a60154037807100e60144b56829f0da616b214fc733012e0264419429b80a60154037807100e6014408896ad0e66025c04c884513fe0df44198ed30f461edc0fd93f714450a369a3886082231ccc3ad8a0b022221144ff837d051904463ad8a0b0e660a341c3811113ed0a3635f80970126026476984db03f611f46cf86f4822304441b9838306fa281c4ff93931c3209c4123833e84e31afc39892bb06dd091e35f87150492092c066800d0a3e1e62088c75b14161ccc251809301321362067c83f08ea12fc2b9899f0221003e00786b915721d2435f8abf0d42033c12b827114fa26f4513953d0f6e070e4278b5707aa0f4c17692b8828b1d2455c4065a0f602fa007c0cf001e0194a0482711092051415a81c3042655c428d806d193e05242f5817d0c5e06b40e88ab1053619ca0e1c065001e051415a90d9019e0e5ca04884904f61394963941b0a360d141908c9f00d9051658f80cf801e0194a0482711092295c13d80cf0a1e051412387990f36146c290828d1d7207bc22482e126d2070c55c428d856a0a7a123d409109209ec350883d0d721b1ca468ab909ca4b1c123942f193e146c036832103f64c2a123c33f22f20dcc0e1c2471d4d05160678abf04e2295c424827b00ca003c3f09457028a206c61f828d03861a843c88a1d285e45e453541c3819e09c40078065109209eca2b814510360bf418194091346146c27882dd1c56070a278c271019e003c032884904f6515c0a289a30a36206c1818c3f0a1e2afca0481fb09e2178455c831d038517860fd80cf10262afa278c4df2d510a36181883d056a486426f81fb2d510516290948d0ca617b441e93652ae20d0a067c00f00ca50241388a7d14ae212413d86bf1c0e0514404800d02fe0a3427880cf09ca08340fc8723107d13c63f08755137a27cc51382b50d6a13043db8ab9184e137a260c82d0ee6278a146c84904f6003c70381451012003432b86bf04e229f433380650f2a03f42f494a726fe526c5c590a114d62ae43db828c828b003c70386bf109209ec03294090f321e6c28d84c1028a20ec26a829f89ca4b1c14f81c289cb514c32b85ea89ab3ae40f9c0cf24c9051635f87990a361e6c703883f056a178475c926503de07cc0368145214226ec398929f09ca42f2260c27114fa295c35f800f0f360194424827b08922c3419e9369073229ac520832f0efe087406f8f1688931e6428d879b28121bc418e81ef038701b464f81492d8905160368145038605f218ec6b9089101960328ab90be609c453e89bd13e6289c42688510f821f0c1ea8c4d0b521b34acf400f8f4634440078ab90f46) (ReplayFast.packedGroup 6 0x39044a0406f9b660f0c15283c5025a3e4c2d485ab01820d0c19f806f0b8202641cf8097042e09e4385409986e20e3484a40978b820e7c10b82791c76122c04e8efd151d01be060833f06e607ec011809301ee01bc6af821b0d962e24263848f126e24f445b8045012e02647b48265160608a40528aff14bd02665ec8a4a812f2a0c526936d19a102560a195b681271ccc3778ac880e70ab4152814d0286146403640718112022c78d81a080df0dc41b68395212901564b485b480a701ac08740518f6e2aa200ec027003a3d8c023402f804e00740178b08804f014c02a806f00e201cc02880932d5a1d24029805500de01c4039805101265ab404b8099064220cc3f087a30f4a1edc50f8a230222286c0138a27053e281c0308362804f009c10e810913fe045404b80951082049c1ef84411762281c2068a02824f221c44783628223014c02a806f00e201cc02880932d5a0c843f08027043a042437c8d9b144e47543cd88390d8e54244438891111e091a049c11113f6085c08a8093012a5d5c4fb89a70685041e39e8b28804b20f40124027804e01cc038806f00aa0144029810703e65ab2083c0271416041c0498099024e1d4c26c4127822227ec25184ad0dc2286a013c363012e01cc038806f00aa014404c8053024e1f84151808b0112009cb578819105e1e8c3d3859d1445009e09387e10642285c0138a1b012e02645f982fc86431d247cf42fd8d7e044438689fa8547049c08889fb004e286c3af81070546287c35f88091c450a8e09382a3140e1f8404b8099139a285c41787a7131e288a151c11113f6009c50d875f05fa003492782a285fb2044151c29f144d049e08889fb004e286c3af8107012e01cc038806f00aa014404c8053240e1ca4b5686bf0e925abc3d28832804f049c0838026853f04244ff811507da5562013ca07022227ec04b80990e7a091c14f802714450a7e39e810913fe025c04c82a307c20fb45018a27111e20c43f08e76848f1cf4503810913fe025c04c82a307be0fb451388310fc222343179440824f041c04b80950132049c501873d10621f843f58a2712fe1034443888d1122224c3178a23142617e433a4127824e288c08889fb012e026439e8027906220cc3f187a30f6e287c50b8761004d049e04b8099048e289c448885b0f460c82083c07300e201bc02a805100a6041c0938a0514060a7c503810913fe0cbc08889fb106e1a8c202429f821227fc08a89ca848f04244ff83f7065e04545758bb10dfa20da093c10913fe041c5018841144e0fdc08a95dd020e280c08889fb021227fc4208a2707ee2ffc5098e0f143e01842244107822227ec08383df0546281c204840b081a003451382471416049c50d875f09762c72123c3df0546281c2068a270812102c0068109108e2e7c507809701321d4c4198e0f0f46381c50f4127812e026414f4107824e0d8c1518a07020e091c4fb42a3822a556214fc7eb0e7a20c2131c08300d9049e039807100de01540288053024e289c4bf8841140a11b414f859d1446098c1518a0a84c701cc038806f00aa014402982fd04c65ab217ec839022227ec3b082fc88db1e8c04b809906431cf44194107821227fc08a8106824f025404c81270642284a093c10913fe0fb4503811113f6049c224ca2304c610167008a16873b0e747e14127912a216c3b1885c821304444fd838d0212049c1b143218cee40f419043639426397c31883218c7625fa084c9f7022227ec1c6811501260254663810885471d0cabd429f9426025404c909a822b04545098095013219dc14f863112fd0a7e08a82a28537085c9b442638e920d8a08ac11513fe0dfc1bc89f7140e091e08889fb0076091c5138a0b0ea6025c04c8263142e263c51188330f4e287c56c957a84c7025c04c83631066288c3d28061143d091e08889fb0076282c3a9807300e201bc02a805100a6091c3f287eb143e286c03080b30d7e288c38683632d59091e08889fb0076282c3a98f9e822b025c04c826313ee0e145038247022a20c2123c11113f61f8414d8a27022a091a14dc8930826139c70b426386e6049a123c7e1022227ec04980990fca1fac50f8a1b0486211435f87311782128c3af84d91415045608889fb0e921cf450b81151435049e08889fb012e01cc038806f00aa014404c8053048e20ec09382630b7a36bcb56829b0e661d7c502850f06c620cc5078a230f4a246450f849d144d0a6e024849b019a11bc23a84fc84c704444fd81f31b5e285a123c1270182091c2d585f300a60154037807100e6014408889fb20fa5ab404b809910660d8c3d188611445091e39e87491436308c50b4127822227ec039807100de01540288053056e5ab40f9812727b107ce505874f2b19049e10982090b7a0124ada812700da035483d859909221222088c1f300de01c4029807300a201540888a050e8a1fac7cf42239086478a0f9c1f3144625fc5138223140e091c50985f91e31091e449824706fa0e1c4ff8ed913ed091e037807100a601cc0288055022228143a280970126091c50f893904c5088e0f98a2300de01c4029807300a201540888a050e8a025c049809501320e0c7698d5704ce589422087b7044608a41e88205080a246c47b41f3944e01bc038805300e6014402a8111140a1d1404c81f3111e0a6c5038d5910b5))))) (q (q (q (ReplayFast.packedGroup 6 0x74c2de800f05460d8c03585290b320444714862f0cca0c9c1cc842f027a0e84092844f06420f7c4358b2c824b009c7c98aa5158a49346c2879d1f8e44047768b6082230a8c1b185990a52003c2de81d30cce049c08c803b073210bc26385f30a9a04f41d0812509ee128c19081108893009c5c88c16824b0e8421784c708920c847e28867024a1d6c7734321909a0c844284449804e26f45628bed182e214220ac01724510d8e2de800f03a6199c093803b098e0e64b3f8125154e2b148db8ab8824b3e4c0138d8517223be40928a4b154a2a7c0cb8f812a7e2ee43db88c512a23134133c5911ef104967c98b911b0a1914872811501aa2adc8cf8124827b099c09e80d5024a03045c88ef906c629c48528a7a86c73e4c0138d85065e346481585931f89099e01389bd154e2b1453e85ff214e3e042d48f7719fa0cbc1ea8ecf2d4504f673a90e514e1003e2de81d3027a112482b8667024e046401d84c704ce0d8c00685970d2e10540078d850fb510560e9813d0b7a099c263803b0232049c333844920ae0d8c00685970d2e17cc1cc967f164e0d140928b0d26360f221b1c17f0c1e003e7c98027001e29ec53e8999148a2ee477c8f810eaa22bc56e89570b2254fc24e400f804e3e4c2e38399065e003c73a902b07ee132c24d8aea801f009c7c9832f137a2b1400793a715863e0441b8f77109a213c74686b302da315a133c5bd03a604f482b812702320e640449199007e0e640e985bd08921054333803b098e099c562800f0c6629f45618e29065e44dc27a84ed106e2ae435084a084cf009c7c98399082a0b7c2e3826706c60cbc73a84cb07ee2bac83b849b81aa2eac09288bf00f603444758913106e01b40f482b91df6057e1db83bf02be3c3a1b1c0271f260b7c2178a7b148a361477c8f810eaa22bc4ab859106c621a45bf8e0f0fc229dc53c86bf0936113c9c387a3109a213c419816d062e4daa24dc30d05ee1f5a1b1c3df10ca3a64227413d824e18bc3298657001a0d8c09e8061158a34641e08a7a86c70e643298657001a16f40e99199007e18bc093811900760d8c133cd1910d60f7c20a844f148a0c342db8755069e099a20ac409074f0f0c17b844e86c7009c7c988490732195c31785bd03a600ec52b800f274e2b0c2da85b70eaa213c42684a301aa038c0b69371024a02e455f80c1157216b4216824108fa5e2c69a883b1b6a0332190c02717223e0460b4127804e049c00c8a6b074e29a41cc849b02320d8c428884d0076290c4ca842f0f7a305c0138f9310a20f5442682cd132a16ac77c8f811c7a03047348b07068a21a456e81fb1da1049e52f84d5004e10541d38a6906c621444ca842f0c5e0c842e585cf14d6049c27144d59f26009c52f84150b7a0e9c534839906c6214442681d3132a00ec21784d50abe136434e8a6b0f7a1e4c9288169214913663468c5889ab0d8c20a83a714d20e64714859919fa59fc5314363874e29a451584150be60e9c534849b0076290c00c8a6b0c2618447c98027132a03dc26383630c9a193c3178e290b0239ac56e849d9ef62c1a24dc03b0eaa290a20aca6107320e9c534803b104e101452f849d035a10521d3c399074e297c19f80c119460a8c53044899122042c42d81cd05b10e9e01d849a823300ec217811906fa0e9c53089690912297c00c8a6b1c06126c534449d80320e6424d88971d91126e1cc833f067a03440fd845914c62c346598a672b6e2bbc5808b0b041a0332244c11906fa0e9c530839908db17d46644459972a34e220ac9690ce5101666390a4874f3e4c01383a702320df43aa82a314d20bf45358399132a00ec2178405082a297c326864f08b238a42c085971cd622fc46289310d6a335c200860f1c1e003453384091b661c7222cc5f327ce33f49488a628893166430b8696882b101408c837d05fa1914535440582320df417e8a6b01ee131c1b143a782320df417e8a6b01ee131c3178363804e3e4c66e8ef90f3a38f409742fd8b7a0a8c0e9803b07320064449832105fa1a62190c8930732074c617841508a50b6622c82d918b10bf62af8c588547074c01d8399112a3b2208cc03b073204645278363074e295419f833d247603040fd820d00da0a8c58595b706410a8e01d82fd0546152c2a88a4d112a34a21d3c1190076293c67e8f93004e293c1d3801914ae21245218991098e184c30886092f2a3ef44278ef91c7a2ee44578add12ae475c583436387320d8c19f43a78df633f21b1c0cd018200ec08c8a4f07320cf40fd8b0d04d60bf458083219966294a17eca4b054642942d58a4d14aa17cc42f42a39946292a08cc03b07320cf419f82110432030406880cd2a0e0464528873d0546143c3748a4b214a16ac63e8a548547124c35d80e90dde5b0452a9003214a294c5258cf7056a3d0208cc4930d761d6c25c8c2909ee046427d429f8d761f2428c957084f31d4c64742479122387a0f9c8931db1049e1d3886a822b009c2db80e31df221ac3ce834b1f6104465628fc50b6904265728429061235ba04cc243256a0e349578ce1176e0cfa04bca7b214e29c204aca3918da298a037c42107860a941e2814300da14a46d9814d0d8a116c039819f025a37bc6df80190ed62bbc3cc885b0fc2223c4488871012a17cc2a4854d00de2aac5508ced0b0e18c465484b50b9a) (ReplayFast.packedGroup 6 0x1b1c3cf45c9878629c2001c73d00061fac36e8866800732d439e8a2116fe064c27a894f0a1e1fac61296d5109e21340b682bf0a5e172426e80030a1528863f5882d05c6322a50fc6bb0d7a033250dc7e1280610e64228438943302341c8840f17b9285e5888ab8942b2ae498b8abe94271fbcb2d4a11855a568a3d9c7b50f66136211bc237120a13f2507c2111fb9282e0dc81b32bbe1362385c83506fa24543858de309f9282611490b3106e282419884b10d3a157c1f48f731166070c0224a09abb216e2503c54d09f9280e5508c3b151d27fe2a484d893f7122c5ac86d5059622ea4fbd0c1153d0dee27b84d88387037c1bd8356822b3e4c08a4027804e070a260cf93004e1302241c027090527ce0138e4e93c7009c7c98f4493973e4c0138f42936f3e4c0138ebc81bb3e4c01380dc934f3e4c0138c7493473e4c0138e7a83b73e4c01381da9323009c7c98b789313009c7c98d7092ff009c7c98dc692df009c7c98d8292db3e4c0138be892cf3e4c0138cee92933e4c01389488777009c1dd49659f26259a4b0c0271f2626224a0c027268124de7c98d16894f009c25349299f26341a08ec027023921be0138f9310dd1c867c980270e41246e7c9802716551c5e7c980270e2d24567c98027136d23160138f9315f506c67c98027036123060138f9322dd22fe0138f93161d04be7c98027025d22f67c98027201122ee01392b8916f009c4b743499f26009c1a448af9f26009c62b48ad9f264f1a455cf93004e25921bac0271f260dd2261cf93098522a60138f932eb5158e7c985628d6b009c35a4215804e3e4c10a48a79f26009ca4a40b99f26009c05c48a5804e4c8a451c02715cd227e7c98e5890e3009c45d485f9f26009c660481b9f264d32196cf93004e0cb240cc02712c1205e01390608ff7009c7c992248fb73e4c01390dc8faf009c7c995508f87009c7c9931482673e4c01381328f2b3e4c80a47939f26009c3fd47919f26009c7514161804e05823c6c0271f261e4a3c5c027246d04c67c9802702611dfe01392508ee7009c7c991928e77009c494418b9f26009c0c5472b9f2628a2391c02722d11c767c9802714411c4e7c988a48e1b009c7c9873a8e173e4c56b46fd804e3e4c7f646fb804e227a370c0271f091a760138a188d1b009c7f14689804e3a5a33acf931dd119967c980271e2918ce0138f931cd118ae7c98a088c1f3e4c0138eee8bc33e4c7a545d79f263c422e6cf931155164e7c988a88abf3e4c451454d9f26229a2a4cf931605143e7c9802715b913f67c9802719b113de0138f93118913d67c98027115d13c67c98027117d01ee7c9802700f513b601388ac89cb009c460405f804e017a271c027117913760138b0689b3009c62644d5804e2852244cf93004e36da229c02715c5109e5288fe1149d0d8e4b68a8286bf13744264321a26e296a17bc36f102e0daa154c0271f2612b46fd42a3a63a2afa12ccabf15721a8c12c427580322244794413d8ebe1afc1544127a2e6278204bc1f1019a1aec10d401b87321222007c03b0732003c00c801b0546122200dc127001e00ec1cc80f7098e006c04b4119819a0cfa04bc01904aa10bc04b8119027a2e3c206812d0786049422781ad0ce6173c54e412585ee284208cc019122a006412a842f0641025e013825507420cbc04b8119122a21347bb83d50f7a2e4409241198742025c1978255023221347bb83d51722009c3de812580be24f4213409784aa025c42889150233009c7c98255154a29544dc8363155d006e01d839903a616f4449801918b200c416c84530abe4ffc6178698801f0494007812702320e64263801b04ea0d7c66495d509b23a340138f932056361441b8ef917221acc35588af19b2251426a88a689b3575477c834b09b22aba1a5c63b174e0d2c2db44d9804e3e4c19983311b0a03dc5c886131c1e0ff41a588c515ba16e446880c912cd10b60138f9306660cc441a89b713fa1e121afc4a11992331c77c8d851722131c2d6847d0a72136419794a50c1e1394271842d06be3532272c2df07fa1e7400688690c5e14843f08cf30e39138e0138f9306660cc466c8add1452259c24296e289b3009c7c98ef91b0a2e4481588371d9e23144578add126e25142478ee90d4613560718fbe894317cc664449b82c6384a213c5a920423b3c29d848e830318ec0c0427584ea0b442f9842688b3251425a42d1a47656da13acf93024a003c093801b073209d44da951b155a039431d8fdd067e034422c8115156909d60138f930076003c093801b098e109c2f988610f46383c1ff87e51bfa29349708ef9098220ac4a885350b21006e13d827500362b0a13ac399199217cc2eb8f1f1571006e01d8a5707324dc455f8275084e17cc2eb88611572006c64b87d12a0d06067c9879d1b0e2f9a09eca71030229ca092c00f024e00ec263849b01ee10bc09e812505a20b5c01e449d818209542d5449b801e049c01d80f7085e131c09e8125064e102469541259c7e0e6407b842f024a04f47ee833f0182034424d8c9510c22e544358b0d1879126e5588ac7164d04f60138f931c7e04f44de8a5715622a9c5638a7d06c73cb45678b851c2504f67c980271a3221ac433879d0a0229c41ff87f10fca22bc892894f16c1049644b827b10d604461ef8450801f049c08c803b098e)) (q (ReplayFast.packedGroup 6 0x1d2483787b7134a3b14985884f151e38ec1bf8379146a003c5404e3b8d5220d43a48dbd1c7637a416288331c9e20b2720c74920de1edc4d2837d1b7a33f42dd86090c262a047208af91d8a213c41a86a91c760b146f48f4d1066393e6f18ad69c830df41a389a503fa08042718e3b18821b5454784850b4e003c39588af223228d271dc8350d4e37a44574e2b9c5616ec67e4e2b8f6e1d248168a711c5641bc4d28a4b220613644268f271c462a9c60e8c211df213da71bc7491c561edc8378257134a36f447e900507ae35ba47ec3790e9213943b988fd0d0e37a2715c61320864212711c863108610741c68e9106d63664617821d1c0e22343f091a31b5e37ea70fc019134a058452f83d10032218c6ec902d25e22a8c3d18dfb042e1ae470bc6f51f460ada405c3d10b7621421fac019134a218c56c89391c0e297c1978e011b064fac1fa8adb122a1fb43854417881a224c70083c30556049470b841710160032709c8630d561f8c50e8e011b0533fe00c8a71081a224cb5c888719fe30ba703cabf00322a826fdca9f00322ae26f4c0e506a637760c985b69ba716b490580c892633be427b8f8109b1100e20184f112612b4e3ad86b700322104569821719d2124c41f80b70685371e5648e1f1f7936de3cf879b28ae15dc61f4db580f64be2148c837066e0a426cfceeb1b3b1fa42874d8b979630ba6c4c5f9199535162f086788baf361c338884d10a2175c29b877e982b210c6a28c14965f2ea463e449f893e2cba6c1ca4b0032295a000c00700022caa6b8c5ff134a184426e4d6f909e34fe2dd8a4b134a21243d187a70f6e34fc7908a9f26321ae410b86f508fa35bc10a8a5e9adf3e8415b4d3f8f6e2a7c3d185bb14962dae3ae8f0c9203207c4d181858876061422145bb870618243aa831b16d62c5448085bb087647bc220884b09ba32e46ab88ef12a615742c88d3f1ab7060c6acc1870b6d16ee1c1831b12021d5458a8b6b0c1216ec7a68ff31972137442588ef088606140df8d5912a61c4c2ad82ef1a2216426acc38306361d5448085bb1972212c2218185162a2dac7a684dd11de18240df84d91fe616d42db855901fe13dc1778cd092030f64a5b45bb85e61d541c18b1506362dac3048d5900ee063c0c2819307d6110c42583d71aae277c26c89011ab6133c2dd4d5b87060c6c3aa8d8b1d012c563de8b149ab30bcc77584f723b613626a5c3830eaa0c6c21d884b1972355c2ae8535088241548f785ff134a277c26e84e311de235469f81af041e0ccc39580c9219d34fe18d8755037e34e41788d109a7320742ae884f1a5713dc1eb84d89a5323bc692c1bf0885345e3df8ccf109d34461c38eb09a0f074c1c784071a7d340e50f834099df14142fe85ca91bf1cdc62e909d16ad183630688de99b35b7c6814cc18d861b0408c4253863236220e4c0a506a504a687090e481db072407681288277191477c8c3d0b9e2ea409d425184a2094c6d945938192164c46b45af8046007c2d74c9b8a1a41d2646d54d0cc52cae595848e98fb029c0ae813a85ff0bfc1274c7586321a1a62bc3d50c6531562fa8cb6852320dc3bd877d066a1424282829113fd31362468f86987b192c3ce850e985308ec5084c1b84aa32da5fdcbfb037d305e27a895697f713c44794bf98b22017c4ab4bf383f621625f6c2b7218d2fa600c86bf100a1ca439384bb09721514139c2ff04e507b60f6824e97cf005c25e884126012f76486850e979f152447b4bc1a42227825ccc4f70f652e262e68bf894131fe434e48a596b62292442c83d218212b43f08bc50f36087462a4087810e21821c8c39104864b3a39ac39505af41ec1b7428b8f4a2e62144c28905ae0a2a01bc7eb0e69002e54f800b150200dc4df866d83a6130e1cc8ec8806f0e64764923b03a6042a005ca4b153e002c54e803709862a9c54e8751134a217442d84711b021e8c55182db05aa32e46ab8cc50f5e1f9c01e87e10b2229c448b89531282403c52f44c394962a7ca6680a188e22a8a01bca4b153e1d444d28aa50f6e32e46ab855d237a3faa005ca9f0cce26fc5258a9f00162a8c3338383063610bc3a889a501420a1c60e91c9207613dc01b844120aa21ac33684a7106500de21783df0caa0f9c2e4838f006d02866788a4b07060c6c3a889a51ce232e4050884110862a8452f86a318c62822050c85d0be6292c3a885a9090a32e43f0831b10661634333842f110a30c4443862f07be042c66d903702ea297c0508aa127d60ccc38640a18d7e02845ac866304ed002e3338383063610bc3a889a50ed61e946e793ef196620cc65c8aa5154208043f08f070fd2002c42084c3110d2e163f8850e96f30f6426e4b618fc2416a5acc08d0112160a5a8c27713b716944ed4b4982f60cfa59bc4fd120a08ca596c94309f9216642c8a3e9657017c49e4b239646202c0a7457f829e21e443d857e9653251c26c4b23a8ae10a258fc7a51509130e1ef84c2963b43e424148a7837206cc4534b1184d60d0a587c20921752c2e1cd92fa96131074b978bbe960f1afc40387a096071b04bba4b01923a143a235c46b26d1053e211814e95f715344db4ae78dea3d5437b4ae399522aba56ec6b92ae21bd256bc4f71f4d2b1e5548cd5147128ae68e8a629453217c2208a27926e110a070c0e10a91288e9778a4e9443) (ReplayFast.packedGroup 6 0xf0c2da85b709460354398821d04e609841b681fb09d30e3cb5b83c488170de41c18a5f256a292a014c03d150218bc65a8aa31a2600a2182d1db0fb500a65f78a5e801718bc1ef840b007a2a04579862f134a21ec211841f14be29c4197800b149613a454f8305151e3d5c3fd8aa10b6a128c014907e8ff743043f687fa89d300f45408cdf1c3e2a92182c03d150229c419781ff154a2d2c51a95b51cba3874551400b807a2a0412b880b154a337c5a5800b1469098e01e8a8106e6009c1c18385154a292c51a833d03f6085c1098d812b5a3022047c57d04c60c240d4808f2261098e3f0862f007a2a0433389a51b762a9c617887d102220345508aa30e7a098c55287a71c3613a2131c73d0d5600f454089a519be2a7c1318a71060a297c98b88b70e05098e3d28d9714961cf435589a52542297c38189cd0ab212c43fd407385560a94039800d0a2a458c131450b8efa1e04358852f0ac22ca42854409908639b213ec40904f92bce6179205154d102e4358aa687eb297c65d8a3487b70f7c2068bb114e10d5ea9f893084cf1a9c58d403d87ea2a9c7098a5f1b0a199c01e83f5154e2bcc7098a5f085e105c67f8e6f07b60f7c5388409081600341338a3503a60e64435862f10d21f845dc89a52a7e24c43df884d109e17cc16282c9106638ec2c08a9f0d2e59fc6418df10a2a3f32133c027082e3e045d58bb9134a361427b807b09fa2c6406f953f12a2241c395833106ae24c411a8fd10f7e099a1edc3f5154e00f401384171c26297c5dc842f0cce29c41e2931b1df2361427b892512a239fc426884f02da0f6c02e82c5059220cc71d8591153e38045258269130e134451a85ad0732074c0608af69cff00f41fa8aa71df2384c52f8bb91b0a13dc4d287bf0f7a54fc26c4e6f934a2a8c78387a71bb230cc956882b02da0b1429a88169c272bcc550884519fe38245384cff807a0fd45538cff10d6193c1fa8aa7007a33fc5d589a51891105e20b819699ff26941fd8ef918912bce01e83f5154e26947f08b7f0fd62a7c433819315e6297c67f8a711c1b19346244cff9c0245e46838c39aa9a24d2579c3f5154e00f43f58fe1153e2694700891514950fd661c8a9f07ea2a8c72a8a5f15e633fc4208e1315412bce1fa8aa31cfe1aac55089f99082224c5798e0d1cde27e273fce5515b6297a737c80f00193956449838b0826350617c8450882f1d546a043f598722a7c1fa841714e130e601e842f18722a8c49c8ad914be2a8440987b71caa213a61cc749134a376462586a5234a30e40b682c91e0a136470e8817090a0cd440d403d954a018444a8aa3131e2a7c73793691cfe2a9c8d7885b1b020b5401e8a71226e297a73fcaa500c22a8c4c78a9f0f4a1a943f289cd18965bbc3be8e0f196a2ecc299845f0a160bac48e87129cdf2a944c787dd912a018442d8c6505b61f7272fc849134a2a7412a85d69c9f38f46244d398716103c22781d7033202246f68369108a07b2013c02714be0dfc51a83791502003c54787531c9e34e454f4e4f804e297c1bc8a8106fa35067008a4a804f0dcc0138a9f1a820e1c6d78a4a9b4f3ddc26e4c499f3a08be27b86b4804f31241178a711a820e1c52586cb134a1d243db8cfd0c22184c7bb802715420bb495a8845117610446048ec5027a2a3a6a0cc49045e29c44d589a5146a07cc5538c799f3a1ad477c8e3d09ed31265408383149641f47158a9e845f26ac1b98c49045e36bc54f422f935631241d089a5045e28d41c2837f1502297c8898aa10d461cdca9e87b719fa204c42786130592205a117c9ab189231e452f822f151e1d3c69cc7b71c9e3b1263ccc791c562a0263cc9ab189200ec8898a8f1a822a82624ca4b070e0e0c1be8a351502341c52f49ab953a0dcc424833f018211da117c37906fe2a0401d8a3483ff0de44d287490f6e24244d5822f066235545ab8db903fe0d441f589a3189235bc8424c4987b210c426e8533106526ae4848fe11355246e1f5850e92131d243db89a502c229c45508909105a31247dc8cfd0a6a246a624c379085e212462483311cf6409c1ef8431154e31e45518d391b7d242677589089a730f0c88682ab162b30bc44e49ab8e922a9c3db88490d9633f448d85291e0a14d435086a30d4a051c4158aa1154624246b089ab0aaa47e248dc9a50e921edc42783d706f233f40b6891b206a13744818b1516ae369c11a835108620fac4168d391065369e3a487b71b2e355c2ae890892371d243db883519fa213c36b816d1cbd24263a489a502c20de41a3842f0f6e369c1ec83d71cde242460e86551cf6246c41a8e5f0dad246e1bc835120ee246c84984fc9cf7312419883509cdf1edc61991a513ca1a943f4853909b2242c4a3906d0f06078414b490999fa1d241bc8da707ae0f643db8909106a0cc436b8f05162b16ec45d49098f6e40d440188c112ea25e41f584dd12120d4458a8e69989208d272fc2c90f6e1d244d2883503c60ccc45e86d490a740d442988c09beb05a440b4305911e210c6fa8e77060a22244088c2e9cb31abc2a646cf890a1b3c39588369cab2a041648e4f151e0d1c4d2800f146a33e483784d9102e0cbc41b86cf0e7e1e52727c7b703f62694461884f09163b5462082c90b52482c06086a90d4e22ec38e83450b76030c5408399146938ee3098609068e))) (q (q (ReplayFast.packedGroup 6 0x41ec6388ca6833f002c54e8f6b149610e493e81fb181103d60058a9d108226943f0880f1022053c00692b51ad6292c51a8ff31ed624dc4cd403f90825c3c20e90cd101e003401f8371033e2efa01fd0cd2e1e203c006841d1b7e2a8c3f08841043a090c124871514960f144708755033e0db41b98b8b150232e401f87a5153d00fe3aa800b153a3fcc66892e30b0200fc07a8a8e827f434c2204107854a360206dc1fb04262be46c08c7a807b06bc06d81028017002c552803d03fe2a7a01ec00b154a041c02e803d15021d243dc848d0b5216b42f985350182355c41587af0daa1b6c5258eeb154620d435481fb040656dc93e834511ee342452f8373138e1bf2083c00b154a00f45408557153e041c1c18385149628d42ec813f0d4a56b4551413f807a2a042ab8197020e0e0c525837914be098c3d18a9f0dae07ec93e410784c61e8c01e8a810aae065c54f800b020e199c4d290491016292c342813f0dae07ec84e8819207d04fe01e8a810aae065c4058a4b0ee2098c3d18dbd020e412454f800b154a199c4d288350d521a9c42e888f154e307461084f109fa143c42f88eb11e61534456813f0881202e01e8a810aae065c13187a31b7a041c8248a9f00162a9433389a5063632e46ab84410f1620d435286a90d4e2a8c238888f154e1fcc61084f109fa143c47588f30a9a22b409fc1bf0186036409f80b08f171b5c620909d17f11a1601e8a810aae065c13187a31b7a041c8248a9f134a095c1c6839b14be28d458c88fd106a4274747426384c600f45408557032e2a7c0058aa5020e199c4d290490d0a17cc6c085a90b560ae424284dd09c623bc46a877114960c6c2208c5f0186040438e82688ee317cc2d580c100162a946c0821306851a160058861154917662f98d810b7716ac0608b0a8aaf002c55281ff99be2a9c0838e0f154600a678f85f31b0216a423e86e28017155c013803d1502002c52f802910c607fc54f81070cce16ec525831b1a9630cc2d58aa301820d0c0fd8261043a08a41128aa110822c4c252880508ea128c32e85b90b6a15540c888aa8b77269401e8a810016297c01481ff153e041c6d7839b138e33ec2dc821d094608543b88aa08aaf00a401e8a8103fe2a7c3aa873d0ea6292c5508ad3151d002e014800b0e661d5439e875314962a844ad8a8e8053041c013803d150247bc5538c21183a00a2005c55700161a1453890cd1af610746df83a91086388c4ed8d6b049e2c222abc03d150221240838aa31c1e30cc6ec8aa70b7617647118a4a820f00f45408557154a041c54f81ff9c5607fc52f4107820e00f42ab8899154a0f7c005878b0e661d5439e8a4b154236fc4208aa31bb217647868ce9078648bc6f3478b8d9600f454081070ff6155c44c8aa50016199c342878b14e201e41f4831305e60bbc52f8831255a20b4866904d154634fc40285a91542018c3848afd091e372c2c847fb831e37723c5c78b0aae2a94083803d11321a144318a8104c6199c4d28d3f0c2236f428784f7115636d44768cbb0c26217c6b883d71a491e2e2ab8aa5186e155c5528107007a22643428a8104c616a423e8c3315461ae400583df1b7e2a8443186f503f6085c1088a4b212a0c6c130822914be36d442190fb2235196e82688328aaf00f4083888f154e358c54083f107de19541ef83c50aae21843d1865b15424ad4525875519723c1c6d987c72b6e09ac9af465b8f4600f454086670e7a1fac6de882b09ee158c826895102b216445ca89f68aaf17cc6c085ab018251b2083c263020e2a9442e8107154a17cc6c085ab01824922266cad71065041e01e8a8107be002c4d2810707b20f5c1e8843114e213342f985bb1a7e18446b88a4b12a6155c3f08eeb11161f6c55345578016199c417882d0b02065c3a98695042e2a3c2c885bd24fa271c88d44cd87be16a461985ab154603046d983c5078601cc426847d134a1e8c3db87bd153e137427186b912761bbc37a87990e664fe40fd87e114960984418826905de1c4c2688b6c820f214401e8d6f150102867b78966811f1fac77c84ad15e21c243578b368053269456a8930801702840148aa7185e002c04784cd1542196c4478aa50d0a29c46e88aa5007a2a0433389a515461e9c0838e1b184a155c7f54685807a2a0470f880b1495196eae68aa6899b002c0508029154e30bc1258843048318bca3240a180522a9c617803d1502002c3178a5f01422a3c61d8aa104822a7c4848aa5111e2f2a120c03d150218bc0478029154e30bc52f80a1151e0de43a982df197616d42db8a03094612a407280e310821adcba184fd0e62292c46a821d19a213346e940a1807a2a0452f837900522a9c32d8c2f0016023c31789a501422a943c58a7103fe2a7c3fd883b197639dc51a86850b6a128c43e824114962a849b88dd115451fee0148a5f01422a944d2803d15020de4553808f0f1629c43178cbb0b6a28d425187fb1cee1a1443e8a4b0b7639046198a9f17c22a8a43ec5bd007a2a0471b8049153e1d8427f47fb954a269401e8a8100522a9c4208215154102860148aa7185e002c31789a5111e337c5e58197154216d445b8b05014100a60148aa10c5e3372014c08f0c5e00a441e883b0ff616d425187270e6209bc68a47fb907620f401e8a810016102c047862f14961d5418d8be514e2) (ReplayFast.packedGroup 6 0x1b4423285a888971e8c005844b106a407c232c5f310c20952225c44b00162a7400d8a81036203dc55389a51c9220dc2328a5f21660cc423483e90f76119c0dc90370c16482c33c84850abe1c4a234ce49087a31740dc846789c622f446a8dd288cb0e3c01f8aa11086002c54e8e4900362a044d28b6f08ca119c1ef836d06d6035410e85b716c24c5a233c43b18ba412426c84f7216e0b9c98b446583661fec21e444b86e6332400589ab25ea2a920f8c1f705da119a0d8caa700362a040d88aa503e20de41c18a5f149600fc93e8d5f154207ec060842d8e6e0d2c5ab41f183622a940058a9d0d962a9c00d8a81134a10b42f9860b0c0e21843d1819708962a3c23283cd059207c4aa28c0888cb1b2c5538aa50be6065c43087a300162a74303860b134a1cec26c82ed121623944d284650daa119e242881a88cb006c54088350d461a94550803f14be0f8483990350532057a225cc411d8a39c435482c9117510b60058a9d2082392400d8a81036203dc55389a50b52122c2428a8f085a1cec27184d911aa16ac06482ed014a206c83986a314be00fc550442d80362a0455383cd059a2c9c0f8ca7105721b2c1a18d5f161a451c525821b0b92264c0f893511542203c25d91268363002c79385a901ee002c54e801b150221341eb89a507b21f0427188d5109212140d88005019211da0d8c84d0f8240840d885aa882f20dc201c5db0b710ff62068dbe87eb44b40af432d912245744208bbd1aa50b5e177896c848f1fb419640f5906a176c06b8790803703d452f800b153a2b3c00d82d71542091c552802701ea297c0058a9d134a09542d580c106860cfc0fd8399072e28d45258cf9045209841328311062e04046a243db86860cfc1cb821a80371be412380f514be10bc00582550806002c1238255154a009c07a8a5f00362a8c54e83fd043a0f6c6df862f07ea332c0078a8e87fb03d4123800b153a11dc060884100362a8c40286bf094a1ca425185b50b72300431780d5001e0e646df827f0b7e406c225912081eb091c07a803f154e002c54e8aa5085e269412a8e3f0bad03d61238aa5085e002c07a8247154a2a840058a9d179a210c70480d514e23dfc7bb8aa500162a744d2825521b63e042dc88e719fa1174595424787fa091c553800b153a38fc66e8aa1108a16dc06a8e0517150ff600d8aa3048e2a9c1fe82d100162a744e38ed687fb17cc217824714be0ff437c8403954e002c54e8e3f0b56361465d8ccb093619ca1feca5f048e2a9c00d8aa3134a2a8416b87eb0806292c1be8229262e2a7c37f8f1f199a36e438483fd0be611942ed8cdd0b561bec205c0a50abd100e2018e01153d100ea2e80c1072e2a8416b86a3067a07ec36b834b8f46325443042478016006c55191af1122042c2f98b7110b6371c0ac817b153e1e8c8bc85a914be1234242824715422d5c35181fb21660d1438683971495091e44886bf100a4574420824704fe30c45a8401b882e006a07acaa71c7e397a00dc00b0ed6006c07a8467154903d600d800b0ed62a746fe8275154d006e00d8a5f01ea2a9c111821d007e2c1455040f5801637f454e401b80162a741a58aa5080629c41978bff00162a9c8d788911c2a216c31387d302f605e49898ec908d2006c1b983df01e9100e1a58aa500162a7401688911bfa2a9a1a5ce0100162a74013860d134a347c1a58a71065e3a34205434b868e0d2c547800f138e28d4525800b004e2a745678c011976446c71f840d07860a3c13984031d1a2d9c7e98b2d0969100e2518a8f134a0ccc21687e1168a2824550434b9496002c3b58a9d1a3e100c41a834b065e155c5538a710422086420683c3093a0ac43a38f131541100e0058a9d159e009c3068347085e2694746840b093a28d460089c719762c642548fd30c76100a24ec84900160e6424e833e88172b3c7bf840b115d155e1a38fdd068628d44e392cc88171ed47b842d78e7a2a82131c2930a15090606a894c833f002c5d38a9c833b002c7328a9c81eb2c6451a403f833a2a040cf8a71083a002c420803f01ea18bc54e82550b6e335406a8ba31469067e00580f5154a155c0cec841007e18bc2098cbf171503d6005803f01ea2a042098891182a06745ce40f581ea067c01f8841048103d60058a9d01ea00fc31789a50486292c131838f146a06ec16b831b1ed6289c33b42d780162a74131838f146a06ec1218a4b043a03d4424803f0c5e26943aa831b07023c8c2218c6b1be61cea131c19f108200fc3178cbf06d9067e00580f5007e21041ef841d029e220c43d85791102329c0cf8a35071e07fc10e824314961d5418d91c104c107fe420826305ad03d6420803f00160dcc07a8a4b048607fc5408385081628d40a788830af2098c653873483ff104c4488b5f034e305207ac00b07060e1c5408a350826224470c8c14807f002c0ff8243149600fc4d58383154a2d3c540403f83fe090c525821d007e29c442085d9169e2a043aa831b01ea2234130835b238117660058aa5007e29c454e85d9082636fc6e78aa28bb3002c5528557950214d612a8b9683ff07fc1118a8083ff00fc538800b108203d4446842304c6053c0ff86bf094a2df439484bb0ae6055c3d087c701fa49f43b4426390821b0496d84bd0e6107fe01f8a71108203d444683df033e28d41c7836f01aa)) (q (ReplayFast.packedGroup 6 0x8c44f40a5871e02923c8c75f12b50e463af839085bb1ae416e4025907600923b8c38b1bd91d1e3ad8e2e8e53211488b4589872e1622390c6bf22c11af635f9718863b1f2c18e4409911e102226fc6bd09bd0a2602482888bd317a400545ed8bda002a38fc36318750a263af82888be317c40054289848630ac14490d11b311c6e39e8704831b01b464f83da815f172c2e8818d015d1bfe77f85ce8d83327c0be465f95562af42fc956c8a8b33643934473a05a36945394301957a29a4ab98ab684ff20dc0d4c6a70d5222ba040c0190d7e09fc0d48c2f01020c04252971908e615122eacb6311490ac6318940683eb107442181f50562197c1b842b183ea023478d83030baa43320fac41d078a006420e81f505620f0c0f7935f1a010ac615883c283eb1bfc421841d06e21c6c41f81f5078a093c360871f016a45e4334471b908610741b8871b1b86093a38dc41d129a0f1405e871b1b8113ee2cc84fa8e371074421836d00ce0e3c8b9946c8e1b00644288dd91e411bfe42191dc8d0b1aec23786f485630f1415880671a01095600c800b04aa173a33bc843002e10849f48d6b08de1bd410b9095161101ce3cd80730f3119a64438b15111919568868b151b7d178642190de8bb30e1452045c98b5216ac06388bc8afb1e8c5468577957e295c9f78ac28ad3090c42286b716a9155e31f87208a6b04cc2e944b78032002a24ec795094d126e82a84411756192c5fd447783de19a2234cbdd052d112e39584e2887f347451840eb8ce219cc2c780ea85cf273c17396e087c317d454143dd81c619d2173c57d0ae21a5a167cced15250aee23a871b01760dc2146c5090a0a27fa0ced4fd0f3e1e6c0d085771e35042e3f4965a805f37a428740279da2230200dc6c72291002e00d8a8100162a740858a3503760e1401389a5239206741f7802f154a2ed446381c989ee07246c38f2309b100be0ce83df005e29c41e285c90036009c32a810b10c6002c63b838d2a9a0d0c586889b005906760058a9d00362a0401391c9021628d4017886b10d20a340ce8aa4851b006c540800b153a06ec1c28027134a455c1eb844105ce07263eb819fa39e480a0cec01b1502002c54e81bb070a2124220843d12de0b1449283dd02da208c33c414781520722085c01b0216009c32a819e8217042c552801b1502009c00584331539042e005801b004e218c66d889b0215029666d84b6807f0e3c66d8c5a805f006c540819d004f002c00d8a81005e2a9429a802f154e009c421800b153a006c5408a71083a00fc51a825519aa18bc57a403f804e1194553402794be00bc5528027028e2a7c005801b1502269412a8ad510a221341eb803f01820cfc1a18217073e03dc2d4853b09b2138c46a80c90152029488d86fc807f002c23b8a9c805f051c54f802f007e29c20cbc6bd0d6e20e450f907b071e2fb201fcaa7007e28d4bab8a4b0eaa006c540831b0706002c54e89a5032e297c1f08c631aea41cc8079055044a088407183cd0bc23fcc4198c7b0be63bac3074197871e336c19f8b95051900fe00d8a81007e292c10b927d1696297a01fc01b1502002c54e81bb134a3dac4cd83df07c224dc52f86771fe6210c5b0402f828e2a7c553801b150200bc421803f177e1194550954d146a1cf415b8343149607ec1c0821d161100be5538147153e00b4005801b07422a0452f8acd032e28d4bab8a4b06361d5415d81fb042208640178261043a08a455088411e2616d42519301094a21e415885c885770d0c0688a1f172a26cc37a402f80362a040058a9d0636318c3aa89a503f609840d88225045218e428784f711620114738858f25c60aec46086890f5219e40dc802e85770c64631875513aa3fccb13856904c208a446041b18eaa09a20cbc00b0036051c54f8a81153a2b341d08849134a03dc0dd81b1032e0b1422083df078a553468741b180362a040058a9d037603dc566843d13360f7c52583c5042e5ada0cbc1970c16181c39d4197837619e42c682ba828f051c00589be828f1b2c0cb884900162a7400d8a81036228d40dd8385134a051c3d187b923a621842f986791052110c22089370577410439d414780162a7400d8a81036228d40dd8385134a051c0fd8c6b0686030408190230daa123424288370b56078c056860b0e3a22ea0a3c01b150206c451a83850d962a9c5ab8ec50dae30246598aa1151e20d40a3803f1082297c15d8a4b0ebe04f4439806f07c229c215dccb91aae157442941b180162a7455381b108961d2442a8aa5057610fc234839b1496002c54e801b1502269418d8cb91aae4bbc221818505e60f7c0dc85c90bc20a3c10082ce88d31b2c19f833d018203440fd8c091c2216aa232c843071e107466d8bbf1a020db221fc01b15020dcc1bc833d14be07ec01f8b5715410aee0d8844b00162a743a4801b15022a9c4d282bb14be00fc55086a31aaa2d5c4f78a13091a12140fd93d9018211941c185ab05da20dc30588bb066e0c642af88330a1e19bc3fd843e88cb26940058a9d00362a040d8844b0e920aec52f8aa7007e2a845ab81fb27b203046aa8485091a284c4f786a3071e119419a83370b5607c42af860b09b2143c18c818488cb2a9c01f89af15410aee1bc832f07c241cc21e843b07720edc73d81b901560aec48887af1415112e00587a30896) (q (ReplayFast.packedGroup 6 0x2c720d9c7a322ea16746bc838f015b2b246b48843096e2bfc06a8b9106de0db410e814f083a15540568f01200102b66548aff0c621e943dd87b9106e2aec53c80ad09620bb479689c10a6906ae3d2868081fb1e945568a3d1ed6294a075cb1f1511020610f8204805700ac04080fd1086053c4079053084a108c20984b701d626d45448aad03564b9c31888a9152d06ae20e8a791086053c4079053155a104c54489b507be12dc55a87490f761ee43188f2d15fe32a426e80d5094622cc9578ca714a60e0c7b588a9147a01141c78c0d03fd03ae07e802b1086053c4079053096e1e9407592af0872035457f8aa881d7020407e802b1086053c40790530df212dc07581ab01fa00ac421814f101e414c21184250d6e4b9c2df87a3082612dc0d9903d0c6232a42fa85810b96128c281857e8367013c1ef8a83149a2a441c1831b088206b443085f30b5216ac23e80c10dea0d740fd8987146d06ae67880fc805703f4015812b911e1bfa015c02b01fa020437c84b701d709d407585f51af103ae1a385a90b56030419f838f1af218c407c85b7195233b4601903d228a28c40d980e680574ad407e87a3108612dc6118cdf0b4a216c448802b007e0e3c6b5945106da5c4494a907b00fe223497384790d0a167c02785bf1f9a4d1c095402b81fa1e8c0158b73076900ae07e87a310b6224466f8c23096e169435b92b50102210c015873301d60aec44692f30c5e274c10e836d06e632740d58a7f15224ac451941ab972206ac5418a4d04b628da0d5cccb17b616d41f081b30952229a075c8430f4603f461186b7096e1694015885b1122337c95a8811101e003438a837101aa00e434281fb10c217cc5c885ab0356031c1638a910c6203aa163c2c70bba291a163cd33130e46fc17182c715060d8c49441ab95fe28da015c6ef08de00ac43040fd81021e8c42181f501fa06ac37f8889110e4ad48ba880f18d2308c35b81d91ad650445e6804b043a1c5439286f10b8207ecb50887e83575cc40fa87a3108612dc209814f084a203c5de8579122e45d45b586b725ce487c2f7804f0b7e0d6c1b28f4881fb02043d180fd035645d41c7842510f2108c0a78413108612dc6118b6b25ce16940ff8365251e02dc23c84bd0d0a15fc10c889d0b2a4c1a0d5c87903561094211841303ea1e8c42184b722ea308c97385ef16d611d4251869110f639cc5458a3f14aa2a6439987191eb6135a349c2f701760dba348c47506b6092405b833e8bdf1cc410e824306b60cf40fd887b0e590dae1c78cc081fb020407e81ab8d6e45d207ec08106d6092412587a3096e45d461181ab185e21dc44e80fd0bde2f3405d81d913a65c2c342856f1f9a590a0d5c36b049245d4611821d256a07d43d18843111a203c38a8725187e5c6c3788d6b08de07ec0258039017a2f340d5889d0d221a4c27f887f8e5a5314386472d91b628fa1b5c843096e0dac2d2883e86d7210c1b5838f06e203548f092b50f4621fc52a85b70c5e22342dc9295094645d401c872d18461d54342875b17e521fe42191e103ea12dc43dc5ff298d020642186bf100a02041258423218a3982040c7a3100a1afc0408053083a0a7603983c480a71afc402879b02ae210c25b887b01fa20fc23c887f029e0a742928053282121fe35f88050f36055c421857525461454b7c921d10c2019c65640fd913a2df443f8bcc81031e8c35f88050f36055c42189f901024b946178655001a43342b980fd0e620d6c19e495b8f6e238e5118a8491b30f444258cfd15091c8642087210ca91bfe4208d8b1111038647b88fb09ee26dc2db914501c102064028841111e414c040910c849b09cc126879b0f42005c3e685750a49039e2ac84b5128a238c37f80e6914f1eac3d481b9114e13746ce48a98ea6332c2f9858f1bae12dc7438ca918f622a23c1c4b5019223644a243b3906a1e0c1d985d08fef1aac3fb8b74926f1d0caed46f78ec21bda492c3d709b924467818e78921317d4053c6b30d6216ac2d48cef0b9e029c3eb452d9e0614b2385c0e50e151b0e42286c304922d5247ec82d0a6e20c2470c64f1cb51d5e18b8756917b0cbc4b046778d7219da02bc05900ad0be61c582f8917720d459d48a58c76380a440c843161106560d7819490f721044404073803601ca001c7a700051aee407887a832f1aec0cb462791223852312c0672d85171e2e386268027171c00940158b8e00522f7c5c70c4916962e385a48a4b171c292400b8bde002a2f5c5eb0015054e0a9800a82930524005451d8a3a002a30fc61f0015177e2ef800a8bcb179400545e38bc6002a0a5c14b001505460a8800a8bcf179c00545178a2e002a30ec61d0015195e32b800a8ca7194c005461b8c36002a30cc6190015185e30b800a8a43148400545138a26002a291c5230015146e28d800a856b0ad400541a9906a06a244fc01f13951d5e3ab897e877717fc6ae405780ae0eea2bdc6c30af51d362ff897c81731d3405c47ad90921eb2441c5c7183521f61e98c56832b191c0ca430986122c8a232c3a1292509c6422827087270e4c6b64019803211923acc7591a210dde1c38c18807b0ddc01e487b811a2f9a42ac84117d1214e3ac8eaa80e313bc03840dd97220372417c83d188d20a63618c268e830e6c67a44ab8e8212aa405c0231179008601088ba8faf) (ReplayFast.packedGroup 6 0x3a341ba8b5e93a3192431983038c022742159c01105661d4c69042b380221cfc3f28d21153a364c7988a3326661adc3f28ef914da267470783df1b264ad46118a47056a3aec00b824909be0904319830302b22e541594a338fca219c70781931e620f9c4b58c1d1646266477c850f09ba308c0ac920b056a2e5423e91668fb30ad441f4241908a005c1248ca70cba128c57282410b711cfe00897051a42383c66294188ae7482c40c444d90c236043118070831302ac0c4899086b716447f942a1972a052c1e2414398460ad430c8b95029604161e291410ca65be42f6401180220d6c15093bf02e2218454d81051f122b0c70d8a8d137a113433387a310ae2e54085815902862b345358dbd131a347c278850f09fa217c47984dd120a20cc2b988350d62157c07185b906aa133c26482350e7e06c40df8c6a8ae72a34085883703ba15ca0a1cc230b4a050a2b9c9bd14d636f44c684758e5613f20eec47f0a123cca082ca9b15862a342bc82e70f461f4c5ca94ef0216077497f91c71b0603040688dbd0b5a0414520435b8e662894bd2892b0e82085c5b596b71fed0a8600882a12806549c1ef83c51bee0b9e59d85788543004417382a0820b11fc06e810485cf29c461185a5028605c66c08c95043232120a1cc23108a1adc4308b951fee020c0a1817119b634bc23a85c305cd0a8630c85790fa62e540a594ef078a087c97f91c707be0cf4068886b10d22dcc1cf862f0fc24a7c65385730bd90046a88835b1ad24efc9ab801103f60cf41a180c1192a21849e282a1071e152a008d5110dae32bc0084469996a383c3f286dd032611a22cdca5d198a299a1adc35b0be6360430c85a9026a3254060920928d90d6e43093c505420d6c1c7836b0b360cfc8c68a810b4a02da1adc845278a21840ff854b067e0d0cbbe838d06b628ca2cdc38f06d60cf48c682b50d8608243b4454bab2a55347fb42a190c21e8ca888b6d054220d43528ac315122a5c9bc8a671daa26041a990352092258458c80e31c850a86a888b6d10c21e8c36a86d7026a07ec538833d06862dcca9893c510c22dd408986970a96166c2b587d9011a135c15081a096eb45ccaca85ef856a17ba5b9c11b0b852db65428ab5157234dc5314b619216136233fc67f14ed232e1f18fb28bab298455595f50ba917362e688ca96bf038c5c445fb837217ec6014007800e118c0c54b5185de2852269c4d309a22792595cb2b15052d3e5418bef14c12d3636285190f310e561ca82889677052c5ca4b378c8a2612442c2ad1b663c6c1ef8af5173e2a6c55c8885157d11a62348b4c965b2aa45398a61226e2ab2595cab107ce29ca594d14501cd2a8e41b81e300410ec61d885d28f631ec455148bf81b222fa591d3bf07ce5212505c43b087a06bc5054b1f9f8e2a6c58ec4a90c8616d221fca5b087e2a0a52fca5f15192c5668e8a2e961701bc6bd8b42961314943d04af5adf22c1a579caad15062aac9f78a4c95e30f7c1e1868e86a3114c1a8407185425bd4038801295a703841014aa7825a2f620aac15514d513ae1a1821309d52a9654990ff15652a8e10086d6954329cc7728c7e953f2f9475f8866953b2e7c8809412951f500c6fb4a81802e3fdc00a80891bce01c228ec51d10ed29c632286de94bf29ac5e88a40949736a41e14a3582ae20142a24a338ed230b410d4a2791362172511c3630b6d287e546838314ad08ee11d82f69423092417b4a0b836a217a4d3c9a70c6e143a48dc3e9123522de31888b6940714842f449f799462aba4edd57101fa0d124eac725205209f400681510789274e29186c50f31273e28d94e4939b272c60783c693971b140a983c883471c9428d9229001617a40d18916878f0a949fd827d0bbe0f1a4e3c52104f927063038f5d0b61151e2a38498901b0aac406879a937f2ee4433871310d1082e105823d14211716a0d85c5001a0ad432b85e88c4b148431285c5110d26ce3f98b8493572ee46f08b8510cd1c9635f88070e4926964be879892ff2ee426e896092fb146c03649619df2361428749298daa1b6c35482c90041245e00692650d7905f60e6861f0197052c331817d056a032c291800a91b7193c62448a9856a17aa453c21d168920464089742911320ec2f448878bae0ad443fc52110ef194c2f4472d8a3617a2392c5210f311c6639e90108e2b052c00546ff8b6a16dc09784fd01c623544a196711ba51a46892863b0ea6163c79a8bdb17223be42db818313e636c431546819be60b34271460b8b2215344aa42b388ee0accb8f86f489af186426b45ef82a617aa2eece451035175e30b861b00d9167e00a80b48aff12542a945798c32218229ac62f0bd5135e15a85e88907125c24986e708d511a6175846884db187c1364423867e0cf4aa6821e86cb1eac3d484d886bb18d42eb42e3ab2a471a163c5030bd10aee0ba8013041a09b630e806c84b7005400980cc843f0f24acc8476840b022423b807083ff0f0c1e2954d067e0d0c1c68b0c83671e4c43441ab8c16274207ec5e92842002a075c38f0b5616dc06080d527b20dbc090826d03d902b60158d690f4612dc56491750b3a35e45ae80eb0c6206cc056838d15fe32a45c881ff0f4a1eec3dc80fd03562aec51e818f1afa12c424141ff99522bfc3188ac91ad23c0455a8ab31472018c3d587a90966)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x378c6f488c0810303140088bdd142e020409a8ab915361d4c54689bd0b5a32dc90587fb018217cc159888507d22c7c5de4bdd95722a6c5e5cabf13b31a8c4ec4a1781020e8409a8ab915361d4c54689bd109216b465b920b218203042f98abf0566285c442c88514d5285e626875306f22c7c4c6885f0ac610ec3dd873a856722fc1594081826a2ae454d876b2af2020417ac2f3137a482c3fd88c109ee129c6aa4081826a2ae454d82f515362ae465b85f3026a16b4060875301021f84159888590c2344c1a1833f110a0e341354081951a0204535464992e6200a040cab9196e482c04082f5957e285c256881d1a8502061bc95790fc20e843a989bd0ed6212437c82b3189a263442f88c10876378c178808105a743dc39d42b38d7e2d0c5ce89a50cae194c0f7c14b2b320032062c011018a29fc15981ef05ea1a3c16987c717b90b4e35c87c70fc23b0c3cc82d30f350bd600880c514fe1924159c99d0cce212454282b305ea29b41fd8bcb1f3a122c3a98ef90b5237dc437920b09ee24b430a84a71f6d2f2e1fd899d10ca26cc205cf570b6e3b54176840a85eb2a1415982f517960d1c1d087f10fe61fec4b642f585660bd45e5c8670c5e37dc8608b9d150d0bd652d83ff133a219408a42b389161d4c4ce876b1df22e7c76a920b10d221ac71e8ec30fe626cc31784f7121a2e7425382f514d905c60b88860818b004415987c7018a0f9c324868f17962f766fb857897971ae43e387e10fd61e643cd8a7705a74ee47d788450e623c74169810e8c9313446fb86b90fc22d0c6c08f1e85670314008951107da0fbc1f383f107be0acc3248a7513322efc53746498c9229746fb86190e7f07fc66d95b68c931cfc6f58d810c9237dc45f8ab3011e31ec65c48bf9012201c4fd8b848c93122c32488670c5e2e744678bbe8e7f36cc45f8a5d1bee1cfc6f586c509ae221c0a986571642003245fcbcb1bd63be46fb84f70e7e135c65e88be8c932e4462688672416192427b8bd190be129c4164bcb94c626545dfc48b1df2482c5dec4f7152b129c2b149fb8cae0032159d5110fc21fac3f88865136613dc5d4891d177a22fc1598a75133227ec53748bf8d421afc4678ab3152a122c620920b094d0ace1ef876b0e7e0acc54985d3989a04bc45f85b6856736cc7c48bbf0f32140c7d785d3056631f476a4bbf8ed62bbc1e2812d01064aa42e94bbd94c629744ca89fb89163b549058f03094e27ea062c011018a07be43487c70d721f843cd879927723c741698d8103de21ac3178b9f0d721f1c4e989a5056a05242f540c5818a21a25d7c56310be1eec5d1cbf910612e7630c86bf170a2d0c26b4b859012201c006815116eb460c2f64b23989a2504456843d0c0241122bfc4a7039f164442f8832818b00443f887eb0fc254440e780c5135a2a4c55986bf108a2e7c39f8619184229d44d98be50c5e0acc2518faf0b7217a494080d52c0e15fa159cab30ed62fdc8e29138818b0044a888c21039e1fcc3f887eb0fc21dac3338849136613f449688b516460acc1c1838500862dd424584db103a162c0868c411daa16a433a80c5173e18525baca951492042695a92af034a04225b9c48b196e136c905858b0c290ace48684f717222e7c82484a716e629bc17688ad00ba123414c85ad05661b525b9c92d11f232dc6208ec50c2a1aa484e858b16bf355c1014b2396460e0c1c28b9f0c321cfc35f8a3b2b5a2942591c4f717222e7c824873f094e1a8435f8c411529073e3f8876b0cce073c61089b3164626b453a8a9314c60cbc5f283790afe527a591c7f30fe226cc27e8905164629bc52e832f16960de46ba883720920dd46094b2396460de452c899508712c8e27b8b91143610e452c41cf8fd61f845918ab314c61afc5cf8b430c32135c4d2862f1976073c51c4b2398421fcc3f887eb0fc22c8c54a8b9f0d7e2d0c5d784d696472c8c1b98b3b867e030476a4b2389ee2e448248ed5094e03045a38ec49467482c30a4a1b9722412476a84a7028e27ee33a8c40934b2bbc4d2473f9686135c32b8653001a0aac20c83c2839f073c06544d78c32135c28d852300da17bc2cac14b0cc5161605286212b59135e67984d689a31f1c2bc4081906a0cc478289fa8023199c008808115862a2454b8a79282621a460e8bab09a2161450d8a5307060c6c977844120aa0f3486996af09e2121c82688f310a606fa2c2cbab151230743a9886b136a26045338e75065e41dc287857fa09216cc7cc88ac89a32a244da8ab50873122c5d58c1d0ea6308490585ad00f6143c27b84a712260bd67628c411f820ace41a8f3f0ce902061598a9b00221cfc3a98a7d151a26f436593bf0df210e44b58f310afe0d1c83e8a1f14ae0c6c7f9858501021fec1f184fd0a1e241426e8e8109a2482a040cff30b0a1d4c65c87a306363cc44b5866720921374271844111de23ec2bc8ae50a1e06fc14982f5010246fa2bfca7d151a26f43478a6b06f20cbc68f8de92092144674688ae88731adc37c875314fa2a3433387e11dd61fa45198347108a10e41208a1f14ae0c6c59183df0ff613f44828e8100822904422838f007e3ce41b686210fa2165483d85110afd2c8e18d89bd25de11043ec8f891282367c572c647030616da519ca7d151a26f43478a5f14d603dc1bc832f1a3e41246ba8de920e6) (ReplayFast.packedGroup 6 0x11363fd8ae508810ec63a489bd07622afc35187ef086b26f441b90b3066222ec34e898d022d0ec61d0876b10921be4012898d189a230418983e91bc610ec82a88350e760b24747435b8d7e21143af824316a90a16189966d20aa2cfa133c8f92092129c456805d1141046e14280b500220ec408d899d150a29b43a48ef905da37dc43388691b263e7471e862f07be13dc1338a870d462f24640869c84cf18641338809100e00344228d131ad60ad44a6809116e9046e08d941910d1046e08d8ac9098e2e443338c7f184221a460e8ef914ee0fb4287807b09ee1a8c47c890712a21c6c41b853d0922016c1ad411b898e199c63f8c2110ce21a44cc864d07de1d2427b88b112a22a5402d85911fe620c45228047086a3bd408d43b1850a02d400883b129962acc35f8ab30fe61fc453a9419150a1f842638667184226cc27b84f511da25142268fbd10423ab45318379065e20dc7a385b9209227d459f8440889b01ec4838ab3150a26b4226894125de293c7568a6306f24124456444d95662a1414a904d1066355c8cb8ead14c60cbc442883703d208d21d8c7e1050a02d400884c7089a29b476187eb0fe21fcc1768e3d136613dc27a8945076218641338a5b09ae2b4493d95b52b6d0ec63228b9f1bb63d1c25a883708c60ec2133cd130e92267430c95b702b20ad42538cdb194e28c425185b904ce037226bc99d065e39d41eec3dd106d113614280b5002211345648b91098e199c61089850c8a193430c87eb0fe626cc47c854f07060e141bc853d14a228ec532815924160294577847d09ad153e4d988f90c9a1fcc43290490a7911363a48c210df202d43b58011098e153c3228be50f3a1fc4226454f9842004405a89b311f21fcc3f886191722131c333853d02b256da29ec4f712a2129c0e7848d209a1b6c36a86a903dd13ee3dd84eb91fa2e8a1a6c50f09ee1374253848d1aa90a1605a834d150a0a144ce83a11d861fc43f980250c8a2e7c71e811512d9135e2cc84b38a36154a248c1e704650d361a682850169116627a800708b111364d9891d0c962e7c32283ed0ba50d363f580b5022e11c41a68ab30c8a1afc062885710d60f7c1f6873f14c50d3605a81170022131c333834d10c236049048dea869b1e8c57781590fe61fc432584f70e920434083848d0bfa561c36d42859bee045e30c8579022e56dc3c4814b0791045e30c85792b6e1f3c0a584d72b3237bc329800c816b02d400884c70cce045c4de8a8d15862ae453e87a50e921a946598e1d066a4df43d78485103623dc4a881ef0b221f9c1a641ef9066355c18c8202822f02d4008828503de045c22641efa8062b246b4899d03de2a1c41b8a6d0e060fec19a833707f21a7208bd403022e31fc53c41179592131c33387a5022d0a1605a82850f462a742bc444d889a2ad2234c485140d0a1605a80110cce0a143a48a852dfa54ea142c285136a2a2455a8a79282621ac77c82ed0c9e3e742878469130249e41c1839514a511a647c9049115a0174246904d16be1b6a142c285089b50647074285898e045a08dcd9318fe0e5451741178fca219c625882b0ab614cc2c889512dde2a744a392c4819f1fec82440b5816a2b246b480cf10c215e42f98d810b5e0ae45478a8d15862ae47708abf0b521e946cb8cb30e0638740f184b316822b4a067c0b51b1a033c5618ab90afa32cc0fd811386860cf41cd854a819f1e8c05a8ac91ad20e8400880cf15122a14543883727da1c640f182c308d1033e26394031b1a1e8c5648667019e0f7c1f883ef07860b540368529105636f456b40cfa8062b24333882b105a44a45d5904d06262b5a05ac011019e21842bc885b050a17cc6c0868b089a02d45618ab9196607ec64340b5ab422e7c1ef83c3078a51b4586954d016a0cf425c81171a1a13e2067cd8d00e21e8c00880cf151a2b0c55c8749196607ec1a1833d13ca152c089811b022e11f41cd8a571aae160434b946709f1033e0678ebf15122a140f7819d87be292a067cd8d00e21e8c00880cf033a0f7c1f683c3161a0cf4274937914c634c452140719b0218649238071150203342a541ef9d7e21a20cec7a30022131c33380cf1f7a2e440ce8e0f17562e7c55a8a531b2e0e0c18d8d570fc241242208581209a06b43c586a1108a463415a8249194e26ec2518ffd0d2d06767de8b9115a236f47078b6d2092299c5298d971b0a355c3f9904d09ee041e4a8857e819f36343af8099019e152c1a184eb043e082403695eb14e2054c2a782b51605033e3af839b1abe012419e912b043e0b6c066872f0972124427d40c590c2041c0ce40258d7e18645ce88bf0cae194c5a181ef134900460088029004902062c5853d106500960628a9b15722f2c04080cf018a0044546868f026a2ae454d876b0b5a0304012882f2af20bd2067c0c515722a6c0678bca910b0de46ba40cf818a02040088a7d026a2ae454d8a8d137a16b406080cf110a29ac012882f94fa0bb46268cb70be616b4060875324161afc4de8d132efa16944178d97105a3b1418c8020905f1e8c3dd84a7105e48a427180a30a0615343ca8f32910b0de41978b4b028e20dc6e9879511a1033e54d8ab9026a16b406086bf0df229f43b587e12af20acc5358845004a344c2d280cf0e4e4fe43b440259a260ad41248b0f0ed20092159c379065e)) (q (ReplayFast.packedGroup 6 0x1c0c32783370962135438d40e9870619ea062c3730eb61adc2b4849f192e00fc03480e8813700940628029016200941b9907d067e0cf424f80d1043e08441028119002a0b9a014c0b1004a0044263866703ce26f4546802914fa026c0a08abf0e7a13445b1907d14ae03fe18d803305a61134b69805d9fe623f42758c5d0b220f8c60b40338fde2d8c39e831b05a6113427b88ed12a200cc02e83cd039e110c16581bf04d20e0407f87010b7100ce26c8297052a00ca0a0c28509a1026e0f3802914fa2a344de80b1068e004426386671586026c7708abf0d561cf45828b6716de018c4b58335066e099c2af8313063642e204dc1e7158600a454689bd0162009400884c70cce1d6c35b907d192e295c6c080e90eaa056404d87e11fe63aec82782968137211435b875b0e521c9c120809b097207140a086c08053079c54680b1004a00440148143137a131c3338ac302e23b8455f873d160a2d8c0fb41718eb61adc61185a505ae1f8404c817118a2295a16bc8450e521c9c04d84b91c95050e4de84c70cce13440a18ac31dc22afc355873d160a2dbc0fbc96b03ee099a14bd04d17f1099e47e883109d6164482489510ff60bbc27b41f7863641f452b41e78162009400881e703ee099c59b82858d721f1c3ad8845076a3b8c24b84932ae25b7c2924267804a13440f341f7804a03140f3c0b1004a00440fb81e71d7e2a245368ef92202383c332891d04ce2a1c355873d16ce018c13fc3af18cd079e0fb8a9d004a02c40fb80111df2308460e850f121a247413394032a4e31fca0994a30d561cf45b380630e3625ac63381e7052d099e42286b70eb61f6411ac21106ce15ea0fbc0b1004a08d4544910103ed08d61d08011098e02d401280b103ef050c30c952707be0a844304143828615e2058c025159a02c206dc599092e12ca058c025002202c406d81f705ba1d6c3b094d483ef036c347802501622e7c26840db804a02c4062c6b90f8e031205ac64519ba16d477c8c2110d6307422c40b1804a02d45468ebf151244040588d92816b009400884c70cce02d434780db137a2b0c5358a7d065e2d9c41b8e8d1a3e41248398d75169637a4071811b0a9a157c2a488f112060d941428117974208d206dca9d1b261a3ca0187e50fe21fcc3ad86b7136a299c53c8c971b0a0cbc07489b3106e05645d4890d115a41cc6ba815f00ba07a414c40b5804a02d44de8ac314d6036c7708abf0d561cf467b87f91b7202c44c690b30d39036e05a8a6b1586036c4c68d1f022d046e3f48eeb1b3e13f42af894301c63d1c2dc41178df2009436580110cce05c43d18b95022e2e8452b928d2eae11f47d08d0e822f05643f087e91dd6367c27b88ed022e0f7c57883c502e6471c6878d5f010609cc25c8b44822f045c07b8741037e354452b411794d626f45208d0f1632037c060833312ca16e206dc0b1004902d60128a71016318641738579078a56647fb87d1175a027c00b85270bd901de0c982d6804b02d4008811b151a2ae43a4802506e6287c1c28379148229ac2de83950092029455f86210b321f3435181f708fa154c27c851901b50096012811b15721d2454680b50162045c03b8dbd22361eec3dc80d504ce413c7f98a57255e2afc3518b6e84cf29f454689bd0d1e29ac824832f04fd045e05a811b157200940588a7d0e922a344de8011098e199c08b82f502fe0f9482483b114ae10d455f86a300c6237c1c6826703ed10d6422813c87631d246cb831b09f50bd63a489bd098e199c067920b20920b4c23e83df07c60c6c27e8a57116a4ad40238abf1dea2f2452084a30b7a029402495b8822f29f43a48a8d137a1a3c5359049065e37a4067cbaf0f72158a058ca7d0e922a344de876b0022131c3338eeb019e02c455f87ef022e295c18d82d305660f946ad844085a70f3c8238442856713dc1a6805d020d045e3338a7d01622afc4de811707ca412446f86a30e920e340fb848504cf1234113c5dd09b1045e12b866701622afc3f787491dd61f844de876b098e268c27e84f7116a099c02382f508fa123408381591dea2bbc52085bd014a01243108599169a154c27c80db8a2a1312058c7491dd61f844de876b10921be435f8ead14ae0c6c05888c110060f940c2897512e641244a084a70cb502c63a4831b137a0f8c1788f731da2412422090f703f607f419e8343071e030452085ad0b5603fc242848d1016206409983370161033e53e8a8d137a1a3c5359049065e0acc6f48de311be0d32012c11b151a02d40128a1f070a0de4520858514d500961d0811b15721d2454689bd016a00442638667022e0ec45358025157e28543518b6f00ae036c52b831b044e13ac06782d281b71a8c06d8a6a85a736d4824834c804b1d2454689bd0022131c3338025108a0b4c6268435175e15543218dbd223616d43d180d50ab240a47f9800d14ae106c499443582fe113409e966e8763004405a811b151a2ae408b874907622afc351828108690ec63a48a8d137a004426386670d7e00944c68c4d05a62ebc6de87a301890b4e35f815915de031208bc3a10e9226f426386671dd60ec453582d3157e1a8c3f7811701b6313452b831b089a13dc6da9049020d036e06d927c85a71f841d08749137a1dac42486f90d7e00947568c4d14ae0c6c22688c105e60bc482482d325dd) (ReplayFast.packedGroup 6 0x12140608343067e07ec1b98291159205c44b48a650b0e40dc78186a31d1e228a0b8c5a9090a2e4416d8171195240f445b881d262d05c665b85870f7618c4654893f02e10b6e564852b0dae326441a90350bf6161c4608562852300440378d7b096e210435f81ff1a5a3182101c01f0022029c25b8189196e26a45308a910e9216ac0608343131a07fc55586a305022dbc41b82db09f907fe008806f096e210435f8b13027a2c2c2d2821a8313029c008801f0ed612dc43185f30bea0f8430085fd10c226a453087a30159044e859880a815b1d244c68dbd0ac6217c41980a91182276415940a986f20fa46f188350f15029e00f8011022606e425b80ad015226b45428aa9156a29d42fa85a9025620dc16784c70c62029a095c5f50b0e0cdc1d983350a0a14243eb854d0ea60a42054c0ad096e218c0548a89155a29e43a485f50a560bb46518587031203041a181fb0406326452988c107063b42054c4b7172202b43528837188202a454183e114da04ac3f183b305da0cdc4fe8ca8815312dc3528837172202b41a380a905da0cdc0ff85f50a560ecc28485070abe143c14987e90ef907fe25b82ed015a1a946208b91189a312c0c484850fce0bca054ca730e9232ac7ac8ca30522078c05483388373004420e801903fd044e00f8011096e044c4d68a8515522ad453185f506f216ac68f852b0b0e0c241878a7503722ec40a3832f16ce3a3416a855f0a920f342878365051a1fa41498780861312dc2fa82f58b5603041a18aa7043d044e00f8011096e1d245c8811307420bb459685f50b0e0bd45448a6713022f5c295832f1646407c81a850e85eb1d242fa85a9090a161c3d28e1d065e0cdc52d854d0521044e00884b7003e1d245c88c4d02262a245568a67130229e4651852b0bea03042d485870686121410f812d0ba214344a7894b09ea0b6c80f90348227004425b801f0e922e4465987a51896044c5968a591eb21b3c5368291821614ac27e4113803e004425b8c4b090a32cc0fd86a5189a0d0c0608ca30b5629842f9860121664f14430871d0226293200fc011111e11c400f412b933a0a4441b82ed00b2180465583370b9216ac0fd959b1461007e008859d0f46223c33384b713ba004c077801f08121f8417a89ad156a04ac6b48ac915660a4441b877b105633dc02d920b066e0cd428484c90fad04ae204812b101e053a17ac7e1096e0bb46268b910e9220ac0c48a891c3a33146258a01066e1214283860a83131d2441684b7172231345d083190312294c10181fb004242ec3008b2684071d2457c8ec51ad21e4454b4189996638746258203066e12145e7401f8022223c4ee801301de16743d184b7003e26b45428ab514c60c3c1bc832f16ce347c746888520e60b541e783cd10ba17cc64a8147051a17441d6818885ab0cbc465900f077204e45c4401f8022223c4ee801301de007c1908a88803f004425b888f13ba004c077859d0f46199c17a82d5196e16ac00f82ed0b5231342e78749090a057409c81370266152418c8dc5020d0bd600884b7111e277400980ef0b3a1e8c33382d505ea260465981fb15950bd665b85ab003e0bb42d48c4d090a1d2436e82f314ce2f5c1979073028e40d40c88a0685e71d2417686a51966177447b82e792a207be2c881ee85ab14c400840138b3a223c25b885d1b020b5492383c307921084009859e838b07142f5861f00d906e60dc83cf08790b6e856872a85af34cc064422d975208b2165c61d10c10a16136886084d320dc45d90b31a3e2822120c6a50f6108b62d58c7d0b9d089e36182b4838b187439640e987e20fbc1a64011838a03a4008889b050e089c5418a87241a079a113c0e90022226c143822d10ba17cc7638226845b004444d80e903ce07141438e9b1bed0716074801111362dc40088287045a50c41168011050e1fcc3f887e1048221141a381c501d21afc37c889b06c616d425191390e4e090c3b484c710ba079c2f98e3d194603e40974241845a296c1168011050e2a144ce83631b0a0452116c22d038a03a4008889b050e330c0f3422d838a03a4008889b050e1fc4113c85d03ce17cc8e492630c6a328c2e78b2f187907de344867883cf217430f8e5c83bb3d1c58d41c581d2004444d8b7100220a1c54180e9155207144348b2b10d20f7c6f588670c5e0fc460e874913521afc6fb8bbf1df2033c0ac89a500da18745c241c580222a0c074889b050e07143f987f10fc22aa43a489a90d7e1be461084f509ee25144ab81dd094e482c245848515d212d475685b5149a0e0c2a741dd8e921afc0ee8a911d5a29341168d5683bb120465b41c580220a1c5548a8314c22d3c3a4837907da1fcc3f889a91c7a153c4b084f7143505c681b84d90287181c79d40e9802203a40a08287154237f4a1340e98022226c01680111136216c0748d8d0aa203a42f9806d05b6321a0a0c2871d7e50c2074c011144d03163fd8db505e62d42058c48708fe089a04dc7f70d5612b40ee8c3b28c6191c26a4093890a202c2a681330c0226dc2e7402982a2195c2f5402586f229aa008c011004a02c404d80290126050435c87c706e641f424f803f00d218842cc849722ce154c84a851920f60da41848ce28127031483e849f032e00fc3e884970126287c5c8940301d22a245368a87148e1aac77b8cdd106e))) (q (q (ReplayFast.packedGroup 6 0x2bbc03682a5064a081c4e641b980222184adb87150a421e3c13e83c283130184710816f12d22ffca4841839c4218d40b741718cea1b520b7cedf14e50576261801080c300444c78060829f380400840d7865e04e406b91ea828f0bbc3ac41438eaa291209bc92d106a0cdc855855f090a28cc2d4412b996a5bbc31782c680e341dc5758e7507ba26ca030c011029e051c0088061001e04dc30c80710256050c5618a6b226e2ae20a3c011028e053e3ee9368828f004403081370be6186403885670287191471040718c460044030889500e2216a09bcc65002104ae53e8a5927be439208bc637041e19ca073cb5b1cb220da037c5f50b0e16a43188ca919da45140a188fe80ab378c4604013911e27740094053873e108a00fc8430cb230bc0a792a08023004425b801f19be0154421806f0f8e1ae45b88be10b4a234c02980a7212a039c16e81170dd6342a08bc84317c21ae456e86e308f20abc05d879b10f20dc2075cb9115062aac5268a7316c60e0c07f405d80ba158a073c0191101029e15b82170d0a02da029c80500a6055c86685751bde160a051c601079e05ba037c011003e0154051834719be12dc03785f50b56029c0f88a6c814f004425b8055068e01bc2fa85ab013714ac3188aff0bf603e4781922080df2e44008801f00aa028c0378cdf096e2ab45558a7316c62d9c19b907d149a1d1404d8aab149a1d145418383155a2bcc3f1831b160a1eac13340a38022210c66f841d00323fa421184e908ee2d64917406f80aa0d1c008801f19be12dc37c802b00de41f405185f501ce0d8c2db86730306029a073c52b014f17d42d485ab0c6232a457f903d01f2451457e80e681472a0c5568a73149a0e0c5c892e106362e846ab8dbd02161134169815b1b3e13d403d84f71282255c48388ed088652fc2c8406f8022337c20e80191e263fa4211847709d1015600884b7003e01543e3808319be01bc5c880a30bea16a423e8add0a063f92051ca8314c229cc1bc832f0ba901be00884b7003e01543e38cdf0d720e84430880d161601bc68585f31af6003410885ab0f32147c28a80a30182140c0368d0f02b203dc06488d111ca41d2041c6b9108220140ab8b6b0f3609cc25292071f5d015602a8117010607ac5444083822e03ac02a8011096e020c00f8cdf0d9616a45c880a714ce29644b48a650d562d9c0959037228a17741b240a78a562e4409b80a714f232a445b8884814f2e4439e80a6822f03ac041801105ea12da075c055002212dc00f8cdf13522ab45308aab131a30140534055802212dc041801f19be1b2c08b80eb00aa2a2452d8a6d06c6332c4848ada80ab004400f8cdf022e020c25b86f90b5214ac09b896900aa33546658671165216da09bc5ab0b5218c42c38ced228a0b3a075c011096e03ac0608ca2822f004400f8cdf150629841bc8aad13521be425b80830b5603040758a732bea41e4824811681d71adc66f8f131ac20d0c8e3821f08ee02f407583c2822f0cbc7468d1f106e0b541e68117027204dc09983ad051a1ea44c841178ba21de41df4083803e00442f98cdf096e0f842fa8a61155a26a42fe898d0106301455580a78d5609a2041c01119be29841bc8aad13521be40418a732bea029c83c40838d6e004466f84b710c23c4c6b087d3172a1694a778b83010603ae35d8996814f004425b832f1d1a0de468f883705aa0f344a088610266240c3d183bf05261ddc08b401f8022029c0a3801f01d612dc55485f5150a210c46981710c62300c0f78ac681d7057400884b70312029c0a3801f0b5606e4421834711a605c456480eb035a07c61b18a230ce6173c07c8bde835b0bb42c385a9090a16ac5c88c4d196e14ac0f886a3103620dc19b855f134617ec5e840eb8b5618c460180f9035a03ac51741f18c6232a457f903d01f2039a0f7c1ad01d505760c480a7028e007c65b8749002212dc0dc8a7305da2a0c2d484850b562e44626876b02e22aac3518b6f106e206c19b854d129614342e585d10c8e05740834189803e004405384b70bea1d240a381b914e60bb44d485fd0c020f840b88aab0d4627645b78837066e06141b9838503e2119c47b8951094e07bc74741858d461d240c28d550db21eec14b802100663fca0c2c4851016152418c83cd030a041a0b8c01111a606e425b88050d7e344c02985a50f9e2bbc15787a108f202ec64f92af1621051e00f8011014e1dac25b81ff02e226b45428aa914c60c3c53a85f506f20cbc6518837028e16a45d8852b0b0e0a4476781e90b9905c60ff801f0022029c25b8189196e05c45418a5b14da0cbc2d48ca3106e1a8c4ce83630a5905c600884b704062e442d485ab090a05c452c82ed12d2335481b8f030b2505c600884b704061dac43183790a5616a45c882db0df205c42c3828105e71b3c27e42db8b5212142d58cb70b0e0b3e68e8ca915fe17ec0718782840726a45308a732bea0de419785a90b5620dc24684850d461aa4442814705aa1e541e783cd09b107fe00f8011096e07fc554820314c50a4641a846106a1080e2fa85a9150a328c16784c70c6234742fd9145028624420ffc01f04062a0c00880a7096e328c06081890b0e0d0c65b8a7f14b610fc1b181ff01ee19cc5678a8702c60a043154203803e004405384b703121dac4318203189a2e442d485ab0a56) (ReplayFast.packedGroup 6 0x29f4567832f1976037c58c8e49035618e42dc8fd309fa1a344a182011e8e3a3a0ecc061005a063c52b8ab1002204d454d97050b1e214c520918905a1063e016801100c2060c0ec8087810e063c43041d980220e5ca24826c831f1e8c12c4183802200b45358061156217d42d48135001e347452040a59b7a0154416402d80c20044052802d030645e49b4803f0182084410c87d1019a063c1658df719463b920c7c7d11e3e2d34723826c830702940168061031e060c0cec011073259fc3e882ca830700441cc8183141e3f74b3f821f067e0814034859e831f00b40088399014a128478f402d805a02940308011053645e49b4838b2a9a084410c818f056a09b4611800b0bd615d40ec8b59081e557a0c7c02d002245e4aa68935014a4da410c821101820e2c14d8061031e328c4d48aad146e3b9452692e114e616ac43385fd1d762744707418f8f8e1ae478f92291692150c2e3402d814a01840c7819d040e083c008802d0846111c0f74207955a05bc70783df03df0f14150954d10c251b4136418f80c2029478f818f03cf09b410c8d0a831f029478f85f30d721f1c0c78635171a219c66e8ccb07be1f8414e82dd03ce4c743ad8a5c831f029478f85f30f8e01840c78e351722298451b8a4d25c22ee47e385a90b5611f406180c71e3a07ec0f783b515223e244c38d3308fe0c5c11089fe83df298491f8aab1d3609845bf8db9062e0ffc30741b98372187c103419d9bee3b943f283231a3a299a0c7c14f014905f677c80dd88161992052c061014a5074008817d01ba03dc052936903f645e4060834700c2063c263803b161a0a146598aad14f218ec77c8cdd025f1e746ef812e81bb0294030941d014a05f4008936903f601840ce806102fa00449b481fb014a03741c5884519662ab431d886b07be47841b6824911b903760528061283a05f40089369041202940fd917900c203740ceccb3155a373455d40dd908a4ad4957808504860f7c5db8c0b13c102960be801126d2018405280dd033a0a4ca86419d80c2029406e817d00224da48bc8209033a5432052c17d00224da48bc806119b62bbcadb80a5161a07bc1068a210a86541a0f7cb0d019a086c362806b0f3e171c29141c5852203c62078f38814b00440be8cdb2b6e2bbc9b49179014a082430e80cd1c8e2d3206ec74902fa00441c5936922f201840f781c505260aec4678f9d1bbe40ec9c5850f07be0374aa682cf1a7a565417b83690c3e20ec07881a70bd50b3e586826b11ba382c6db8368857700449b481fb22f20304030842d15550a4e1c58291081e34e4a28929a85231afc5868c0f15ea09aa0e2c1ef0e9200440be917901824da42228209033a0a444678f9d1bbe40ec27e850f1286037415a954d038a18bc66e840b0b6a16b422e916c852300448bc9369041206742228061155633743178645056a55340e241ef82fa00449b481fb22f2030403081ef161a0a14148842d14ed0a460be801126d22c34142806114e645e4060838b108a344c6518a1105690a16008822d880e0f0a0f7c01126d207ec8bc8445041206740f78a7314ee1fac6618c990f460a120f7c011080e0a420ced2b5255e10445e04189874a383a06ecf9d2076377c27b8749198618d43f580dd147505f60c48a6302fa29d403081dc831306740be8188833b07bc008819d001e1d240be80f7207608b44ca8a5914ba3e746ef848b0b1e143c27b84db1162010c3a586890b5108b6008800f05a217cc5ff8cb714dd07be008819d001e05f40308a61152207ac1be8a4d0526414404341eb94c229cc19789a903dd079e31a8d1903cd06de3158bda82fb05f40db80612dfa49da0dbc17d033a004400783991fba0cfc0fd80c1031f32cc76a8a9682fb063c53181eb149e26b40ce81b702fa081c55987eb122906de03081b683d7063c531806103d606de55483a103cd063e0c7819d00c206dc008923b05a23f745778b0d078613bc1e483df04fa0aec5c689cb181d081e57780110d7e2184392861d078e01b20bec17d002106de008800f05a24144548418f80c207ac00883a1085e3f1c0db8a610c6a2e343ce896d031e2bfa0dbc1eb074206dc0f3c635045906de008819d00c2003c54890512b5906760ce8061036e298c53a81dda67634620dbc061040e3ef40ce81e7132a29645308a2d1f3a377c81d84f709fa143c4a189690b6a598466e840b22da129c0ee40dd836e2bfc25382ed01b203748a28170845b17d46f0822d1355079e1038e3500c206740f38ba707ee28bca488cba83cf28dca5d8a72833b079c1678a63033a299a167c1e700c250740f38061033a2ab48ec8a3c858f17d4838419d9c1e1f940ce41e7858e191400881e70372187c30e806d054a37ac1e4844718ed0b1eb28886b07be0a4600883c51bd655341ed428d997628da103c207051a0622103c291051a018432281f112d250ec74a87e1040e4cfa157ce95099639d419783f707e90a4e5308a731d2a2aaa148c06100220e5c146829103e250ec23287e1040d0a462368500851b00441cb8423067e55341e283df173e07aa134c5230be1099e50185eb02a20032107c63b1c41081e00883970d7e021c30f94491349080e53a8c4114dd07fe2808d19199629720f8d4911ea507be5548a6100e229ca0f5c1eb037306e4adb8595056907ae008861f0c3a)) (q (ReplayFast.packedGroup 6 0x165c714417987f643c20a3c5a10082051c795885102ce05ac1bb41479df2010429c817909ba26cc287886922d6051a0bcc64f02f114466f485108b4754fc0ae45a18f7e0c5c42782c9130d167e86991de8b3b1f2c2eb45398f7a162c426853910a50eee4bd83ba8b2b378c82c4593a076143c7c184dc86f73f1c106837a86ab08a448a88370fda1c2c1aa458d96b62312200c7230b9e04e42a4408f8e7a238431e808e85df143c18884ea80f31fac4338193125e1004177947700f1083e39e87eb1772083a2c2c02910fe00322c1c64f1d2515fe4218be103e914f63fc87f70a79083e26e8871041d15f653a8dad14e515ee13d84d1075a219a2bcc54314e515d61d683668adb524461d8a6e8ad32aec4da8a67152e0aa452945678cfe29ca2b0c4af173d156e1928b9e80ef29fc03b8a888ab315649aa40778e861aacab0807687030b3c150838117c60c222acc7431491144668f85108aa31f8448a454f892a11ea2a1c8a504ed14f66d285f9022e2e6203bcb651a3601dc6454531801a12f4138452d8f2637fc27b4011802227da292c01110d9147e00896c68a33004432f4515802250a2284c01115c50c06008830083eb00440fa425580220952283c0110cd1141600886548a03004471844ff8022220a27dc0112d6513be008885889d30044a73427b802209ea26dc0111d11135e0088c1089a3004477344c98022279a261c0111b1d0d660088358897f004443a44b58022168a259c0110fe912be0088710894300446d1442b802210aa240c0110cf911e6008866088ef0044364447180222bb2236c011104d1196008951c88c300445cd445d80225dda22cc011178d115e008978c888f004425744458022594a21fc011267910f60088738886b0044ba4442d80225d42210c0112e951026008944487eb0044b8d43e180225a121eec011295d0f1e00894ea877f0044aa743b9802256921d9c0112ba90ec600894ce875f00445be43ad80224d2a1c0c01126b50d9e008942a86c7004499a435180224c921a6c01129490d2e0089174867300449e7433580225272196c0111c650c960089414864700447d2407d802201f2190c01113d50c4e00889b8861f004444c430980222b0217bc011112d0bd60088a6885bb004454542db80222272168c011147d0b3e0088abc8597004455742bb80222b12150c01115310a76008862c853700443ef429380222ada148c0110fa90a160088a5484ef004453d400b938e002a13ace571b4909b620e8843271e423a132c3371c7a1a7427a850f1bb6253c88e855e84b300445578d1d147d093600888410ebe04f421087208437004455b8ac1264a3a24b778cb51c1e0bac2b092c503262c02107c9bf106108363de91a0840f191465d42058e4a1dba0b2c1650efd07be28789b317663ee20f3c7db09ba55845d987ff12061abc7f9823283bb344c15a8db3055a2bd48a0407980f245ac27541d99df20a5c735815c83972ee44278d851df2057427b82c512a2260a08ac011155e2b146f089b9269604520dcc9f30cf106760088a7b222629a20c7cc9319162d94177869c82f33c2c43541759bd206a20aece3d1261053e494884e81f71c944e984bf194e0ad468940ef8bd2148c2f74087a20a0186610804b9df2259a016c1dd14c5004e0e5841108ad0046008802d112246bc5ae85f30f46021c02589f9131e1f7423880131b0235a49b480ef057219b47de8837021a0cbc19b833514c61724516404b81f60044016806104ea021c44891af0c4e12dc2e3817902ba17040258175171e05ec8bc8b5d19ce4f84376856d065618c42d040fb805a00448d78b5d0c4e12dc2e3806104ea03ec0bd91c722f2019c043889122ba0cb442083271d6a09da030c087002200b444891af0c4e12dc2e3817902ba012c0bd917916ba17cc3e380610eca053a0c1caa51551053e2e085a908fa15b42d0863115d103ee37293e0810f0044016862716ba0e5c043952300d9021e008802d235e0e5c5a4406190820044196915d112212dc40286bf1862093490f800c805b0044030802d1562021c365814f14ae1d5407d917926d20304108821919460ad41368f1f10c2308c2d68ac31dc22e5455f8cf708ba386c75d89c11ed2056400087d681f70184016814f14ae021c53580fb03062afc9b88ac303ce3c7a0c1c0fb010e067404386b701f600b40a78a5714d60df40308ab1137a29040258acf0b8232ec06f81ab0c5e18e42dc84a302022a6c3ad8c972d4213fc136808b011a3acc2b8888925cd04063aa858f0082214c3ab847d10662c940d840fb805a053c52b8a6b06fa01843aa80870d962ac400885f5194616a423e8183157e08a49b88ac32c6e1ae478e86ef03f61d9c1328261001e0c5c52081ab01f6030c080835520ca19e4198858d113d060e55886cb0df201ba0a7c14f010f0044030802d15622ae40c1917926d203040fd8ca319662b0c043818f069609620c7c38b038a0a4a043c011088a09b40434183805a2ae43a4806114d6063c52b837d03062afc12c86a304521e8c50e8861103e17cc13081fb0da619aa0c1c061005a2ae4535818f14ae0df43a48ab1002207640078a4103062b0c9be8cb30f5e09042428ab903fa26f456781ab115e0ccc38e4183805a00440ec800f1482131c37c818300c22ae4535818f14ae0df455889bd0372) (q (ReplayFast.packedGroup 6 0x172451d40958bfe33f451c8a630582025406f85da82670e3411d40ab9592023c25b820d119e29dc53a8fd90d4633f4427860502cd026e04784b7013602ac189827705960b4409982dd096a17d429581ab0b0e19e40ad8a2881f317d407c801082730874264846082670b2c25b811f076d02ae04784b7026602ac04d85f9077203e42d541338156026c04784b715562a0c53989a9146e08345cb83d10c0a3ddc465813906561362055c09b011e12dc0558b9102662aac5398a3715223ddc2ff8cf90b5202c43578716848f0cbc2c640ab8156026c04784b71c722e441238aab14e628dc7bb86b50f7a1e9c67c90a5128e138c060874d22f259040734247898e1b2c21784b70bf22ddc16684011efe047c6ea86e10b0e1ef44a384dd09c624ec0c1873d048e018c3188eb68307299419785a91d9e123a099c08f023e023c25b85f9013636945bb82cd06922e443de863119522f6472b85cb2906118c35781328157023c25b857d013603ac0558ceb155502ae07584b70afa2b2446785f91efe36945bb82cd15fe18c45ec80ab290619c41d5853701ce138a075cbcd01aa03ac5558619155103ae57f84b68137023c075818304ea0b7416584b72eae0ce42fa8011068e026a13ac0eb0306023c0d6c29305ba0b3c39e82cb04ee12dc2fa8301068e06b20c1c0eb059e1cf4165827701ee023c25b842f0bea00442c3818305ea003c19782a1022e12fc33c859502c618aa0c1c2cb023f310c25b40eb811e0fe40c183af04ea5e943b3892b06be1e8c075944b023e2f4c18686b9063a48a43778541082903ae25b851901d6159c8fe871e84eb0ebc0c183f9011e12dc26383b106be03ac08f85f916ee08345c882b117b209d43408eff0d5a3962075c35f0f4612dc1c781970e7a03ac25b85f9298e0ac42e58dab0679139e33c863713e510064cc8f810bf901fe25b8e390f460e6469a884300fe2f321d7c399011e101425b418387f2023c25b8977072638e43db8182872712dc00788430446386471c87a31392234c6bd8393049e0ebc3638d7287f3023c25b839b07f225dc10b8d0306be1e8c17086f487f30e6c04784b707f2085c6818e390f461bd423e808f21de12da1fcc3f9011e12dc20084e688e711cc54944e7830611cc2738dad1555139e35190ff126e2982239cdad152110061cd84b71086104c5e68e1909ce442483d800d1c72272495186c513850fe604784b700765d5c4bb43bd89fe0a821dbcd1d05e90ec60478519096d0cae5b184f6861b023c25b851907620caca038851172e3dfc23b8d77061a29fa195c5f906550ec65368a5914f229cc53784730ff218343da85f916ee1fdc5bc89a68693296458a8a72861b0cbc29e42c1abca29d2132c9c91c7212da0b3ca752afe205a047c08f02ce0b3c1d882ba82cf023c0b3826514fa47f45464167811e099455f89bd14fa2a3413d83d10cce1cf45cb902d1eee232c3de816700c6184c35a88e51216177416088350d5e0edc1de85490ff63c3c77f911b115509960478265136229dc54394a31eee1e5c13fcef902ba01d46244265811e2e4430e8a6d1776174a0e8d4ad0d3504e61f291a681b724c4278925b118d023e09c82bb011e2464167408f82720aec13b82cf04ca134439e886716fe18bc1ef832d07ee0fe41c583ad1df221bc031891d04fe0c2431c80db08d64da415081d119b6113c0fd808f05a20c344c3427f8d5609fc5b340db81b611ac9b491790c3605cc10888a88273181c55f89bd14fa0d241068f7729161dac2ff86b51efa251c27184ad14d60cbc5ad883701ce1abc09c840112f64a12256c5ff1a090d263038a7d137a2afc39e8f77095a29ac1978f7d1f021ad426e8de913460d22256c60714fa2afc7bb873d04f6199c4de82651efa3e0435a84dd12c6196c26384ad1876239c9df81910d72268c328904f20fa1d9c603465b8c0e099413d8abf0e7a29f47be89bd1eee3e04271893b0cce196c31c93a71dc220ac32fcdbd052d196e365846b26d245e410880c1193e16b422d848e8c73185c03486388c0f181c32ccb9118f1195632a852301f9195629a8fa88c8f148c4ed46398d72126428d8361200653921b0c08b0ca60d842f64635aa4e3ddc7be862d9df218ca313cb911c19188e10b86f683b73ea499f800303b62ab2310c38b00ce569c83e8c58893301ac35c90030a3648a220ad3b9082a126230fce390892429a303c6071c7a54fc7c0842f0a86266453b8b7f08d224c426e8bb900f1181e39e8a7688d31fac8e842658c0e0a4c16786a3057609dc189818f906e0bb439b86a32ac20cdc71e90ab0c7a063c234826486af29646c2835685474cfc15146078c0e2acc55c8a75135a187677b8e4e8c0f181c30e89b118f22afa30ec6070d461cdc467957f05da20dca9e8f7d066e13644058b6f08ce251c2ee88150b92447a30ccef31025183e7be815c8c170f7c207886b0c5e280a303ca77133229f435187372afe584c2d145fda14e37d485245c98bfe429417680c30b910d762fc835c8bf70ad42c245ef95aa175660e815c8ba72b548ed815c82c326f4535816114f908ae60e837a82cf08ac480816709b917460c9831300be137434689710a1e33dc3e286dc8b9b2ee460e8a5a8b8f051c7f784ea8b8b1e9c55645c18c2e1ae43e4851b0c4a171206dc6170f92036a29cc65306ef) (ReplayFast.packedGroup 6 0x25da043c013010e004c000802d1f7a023c086819502ab004c426884f02da0d7c33384c7028640b41e981d9148d050e0098a6d23b61752047c001005a004c7ec88d90f6e256ca0c8ab8805b0e341ad4013811e0004009875b1c0200b442a84b71c721adc1fa847d1cc61c3204dc9c91c71023e0008013005a003c25b89f90afa2e447bb820d011e21346d2860514c22cd451b84dd065e0612047c0510f6e28ac51c402d896e00ac71c40138026039c0164013805a1e8c21784c70002026c1488e010286003c427884d172205b40098667011e29f452b8ac314d60f4c3aa8dbd0c220cbc26e8de91b3e0bba0a1c2910eb6062204dc02d0f4610bc000809b0eb6380480187cb0f920564a83884f109a2e440c480130cce023c53e8a57148229ac1e9875502a9023e5c8808f18f2050a047cb91109a131c63c8a590c22072a009c27b069a023c0094189871603ce1138c22813700b43d1842f01e6003c427884d172205b404d866705fa0f4c63c8ab9148229ac3a481559b7a184406f832f09ba37a47e9850e81e700b427d80010d7e1e8c422838b072221342f9808b056209ac15a834522e603f44f085210ee1022e1c581c5067900b6000802d011617fc4f480b98b5211f41da408b805a098c21780010172055435b875b076a1bc424b84930432084403682b5193e052405f8e2501e6022c6b385f082ab2e44122809b0cce0bf463c8155158502e6000838b04d20004016838b1722131c4e489e9272205b404c8fbd01460f4c13a866703122ae452b8ac301720cdc70e418987a605b40c481a38fca32d470783a50a1506260ec8a5281331d7c04c402f93d24e44223933713e20624841402d84c610bc0008247005a2e440448667005e0b841da402f97220bf43c6802e83333f6471c408984f60d743c68a72805f26f453e8ab9148229ac67e820d01be0cbc65d85b90c0a3f4c1a98f770d1900b612380010d7e098c016875b1c020ed4378831d092e124c108806d056a052464f80bf1c4a03cc0d281990bd6022430d929b05ee1152016c2631722091c26381a31f7a00b433382fd18f22ae45208a6b0f6e41bc7bb8dbd19f20a5c19784dd0b2a00ba0d1c263048e10bc04d818d872e0b04000818d2892175a0c6c6bf031a01ac0d1418d872e0cf432382090426063217ec4c714fa3f6452c8a751f0254fc3a481ca8583460415a409b888e026c009402d84f600b4426884f02da07c45c880131eee3e742c194bb0b262982016cfd90f6e00b2123c00104c60e2c5c88039048e09a624183b4834f09ec71c835d00a100e61c588450e4a103c3b891e128a20244124800d056a00e40d382688563211450842638002003c1cc884506d6386407882630582272471c82b085831d6c1da8b310de10ac60078001073203c401d8fbd13924e4442685f3014604341e9853904eb09ec7ce85a284c70234000884509c24b9c5c88725048f38e47ec87b70f1a2ae2043c9c9109e35dc42680870e1d06569c28a7c810f213c0b68b91010e0f4c2c189310f3a1ff4131408794da021c53a41858c861f0c58c40ff8402205a073c7a31c71028e53c8a4514ea1d448aa405d80ba29aa04dc08f15622ae4535847127a5023ea5d805d914a2982019cc45146d004e5208a3717fe28b2000c08f096e026c00082cf0e7a004c1688033054213a44ec836306ce31b4149862f05ea048c35c90c9108620fc2d280a70ece3a1427740338002004c168808f096e0b3c13b83130136199c26380ff05ba06545a58b6305ea028c0738293006641f414240338e7a0c6c019805c827312c434e84d526b103fe16882cf012a0ac417a4095859e088c49c813880270004167873d04ee0c4c04784b7012a0a8447380d506c603fc09186b9002612dc421838f27d2169405390c681ff0b3c180845910860e3c5fa40958002023c04d82cf04ee025416e873d0626199c25b84c716c6039c149975701fe0a12073cb630d4631341768837066e061402c83cf2416232c0494095862612dc17e81f30542004e12382f4800300040098095011e12dc2ff85a9298e213423e86b90f462322064d0a70bfe21341668a6d15aa16ac057c4ed00be235c4a7874d0191004e0008095011e12dc0098b910bfe16ac2d490a71f02531c1dc956d109a031c061847d0f460b3427684e315ba23ac0738503250a0eac0574013898e000404a808f096e03dcbab8b9104ea004c2ff91fd2ada291c52d832f06a909d625b8183871e1012009c00114ee26645368a59148a1cf456a8f8119a608a468b84dd2395000604a809b011e12dc0008e550bfe429461985a9109a030423e87a326261d9c6a6856880030ebc04a86cb0136023c25b84c700260b0435c8b9104ea3ddc2ff85ab1f02429c7be884d0b52030402f84e30f4600041a1893d2ae2060c28180e707564a1213ac42f04e90b06047809b012a0ebc00984b7058208347bb85ff0b5e3df461984e3147a2aec533832f01ae039a160c08f096e463c53c42b181be100c56d401391260e2c2098223179a188417c833d08d630d4009821703da125c908808d060e1314341888a84eb1004055c5ff0f7e213204ac08f096e25dc564809b011e12dc217809501562b2404d808f096e07cc46785ff19fa16a45318a9308fe231455940ab885e2b2404d808f096e0bf404ace550156233c7bb80951566))))) (q (q (q (ReplayFast.packedGroup 6 0x40400080e70d6e21141c592910bae45e40c0833d2a9a34d437482b51a260f8421691730bda27844878b8a800b10bc0b080050bfe429c42682cd08021e9c00980e700022dac7be85ff109a429c16685af0f7a1c8c3c6894709c6295c54d8a6b11aa16a419790a51d9611fc058874d03f604860d1854c800b058400980e700022dac512842f000a213c426816d024205d40b389bd136a3a744ca41678026039c0008b6b144a0584002884d109e05b4090842f02ea0f4c0b38ac314d618440b7c32f0a21059e00980e700022dac5128005109a213c0b68121085e05d41e9827e824300140b0801301ce00045b58a250df21dac5c8812102ce295c53586b5065e36f46f4824482cf0014427812107a62e440c6884c8243004c073800116d6289411781670732474419e87e10422274c08c400582c200149d393a927e238846c28626800b1dac3de87bf0242212c0b783d51722004c0b080e700022dac36586f909c6235413f8a57153629ac19785a90b5620dc765847f119a07ec00281a383d20b5a0b7c42f089104860b0801301ce00045b5804f0202199c21788510be62e440b38c7914ae2a6c5358f7d065e37a427688f3038204847298a4082430e640e9816f2532048415a80d5263614d42db416f818203442d6847d22ce1b8c24c806c82cf2e440b08a7d14b22ee41ab41618026039c0008b6b144a04042178845071612b401c816f109e21340b685f322f20cf406081fb02ea0f4c0c08b9102ce05840c8c16d034506061c5833d04220ad410c86b701e20884a8381190dd6144cafc417594fa29e449387e523a24daa0b7d3a727521e9c3df8f9d136a183a080c42f0002039c35b801302de12dc2ff8e3910a21e8c01582cd16d610041ea80830b8a1ef49f8832f022e05d45c88dd50b0e2a5c0808a5282eb37544da8e7d037105be009842f01ce09ec17b808902de1e8c427884d069a540c1e987531f3a06041d990030c4211b468c8aeb099639d41fb832f0dba064427e89b3120a2ea448682af02ea057a0c0c7e5196a383c64786dd07f626a4624416f885e022413d80e7000206040b7884d069a11b474e83b3039a52ec019416f830209ec5c881d702de38849d48ddf0c7e31220ebc1d71722060413d800101ce1adc0cd87bd0f7e212c0f880131f3a0f540ff855709ba258453041d7830210bc044827b01ce00040e6816f27522ffc9f841cd87322dac17b81d700ce073462c41d78e4a0e645b58c5b00d6126428d8c59038e245a0cdc851069a11b457583f7065e1f8479741818026039c0008b6b144a10bc04482f704f6188401c846b0a520604426884f13e20d34a8187e5196a383c64786dd135221f20c0c2f70c4211ac035838b108a2dac0c08d3522f231648b981d7033627845c54089972202220c0c0f704f610bc01c85c5275242bc6ef884b0301091602a84c0844f224c113422f80262e4453e8a6f148a051c51740fd90a237d42d840e781fa12dc073809a844f0e2c20982231cce379207ec0e7002607ac07380132a225c1421780fd1392043463c422187161b0c15a8845198203c4b6f88768407095c0c28aeb10d2080c1ef92b4830b54444e48ec1030a5bfa101c59b048907ae4e4884f1aee07ac1e88a7f19ca2a120f5ca750d4a080a0d4c1351671059e54b8a3d1d42294a07ec9c9021a27a4427816d14f229d43528f0502cd039e07e80e712ed05d6110829881cf03f400086bf002606a43b481751082039c51a4175802603f40ba8198838b2dec08641a98026000407e86f904ae050c0ba8ad908e617fc71c8cb700de01420bacb910f1a2e920b0ca9b14ae3a8452040fd896e03f40b08b9102ea29f45368a75220a17ba0bac175151a4bc455c4175972236440ba884f1eee06367ce816d02b905d646c87b72832238a0b0c4b7002603f4000825702122e440a18c7902ab058454641439fb2063207ec4b70026544400081430f460434427884d02da17cc0d4876901fa055463c83d3157204d45358f8102e903f635f884507161b0c15a826b068a03f43c38544835312dc009951102861e8c426884f02da043412b818d18f22ae409a8f8112510636426884f02da54445378a75030b3e042458928828712dc0099511000200e45c8814302aa31e455c813514d63ddc7c087b71efa05d636a832f02e901c6197807082ab004c5c88a7d14de3f6452c8a75040629146c28f812a7e1d2c0d44143896e10bc0008039031a09ec223805d17fe07aa05cd54d0b11021e23d94670bd100e61c580390e4a03c2009c0010026021c05c84b710f6043e42084b70eb61adc402831d1be2481c393810f097612e458440b9802602e419a8b91298e184c0a18a9f1df2236a0a4c7a307ea1bc424b8493043208440a4806c8173000404381550bfe21343d180b882ab0004043875b063a004c047868f030a2e440e282270f46400c0ac8143205a291c546875502a9089e00080870eb61adc1da86f1092e124c108806d056a327c0a48159017e050c06a8c90838b11dc9fa4143828629f20c2c0130002021c047868f16d65d5c3d1900302b2213c23b8b9114be2eac0a18bb90b0608ba047c75b0d6e211468982b5049208449038df909bd021e043808f096d021e0098087030a1edcb0c418580262e44043835f109e199c23b82fd065e40b454280711519021e043808f8026) (ReplayFast.packedGroup 6 0xf7c15c94d1111501661508753096e0c4c37c834720fa00ac02c828505ba10d418d8e711aae3bac2c5804101ee0e3c94b82d3089a01d4184810b1b3e13dc4a088ed1a4901d618d88630df21dac28288c107be110445688ef00e901061508eeb050a0b7418d875305a213bc87c80410eb2077c7b98236814b004c25b800500e21b2c13b831300021be4263810f061201bc05282f5065e263468f88371d1a046c06b82d1001e5d5c16e82850a2a0c6c7f987551d76412482784ea81af0cbc58c8cbb01ae0fcc57d40a5896e1b2c37c806f062641f40158059050a0b743aa831b089a355c0858dbd05a6056c27b8951039d015617a84b710c61be43b5808315b21e8c16582790bea045c2c3805480e3004c25b800504ee0c4c00086f9052601c417a832f0842029441b82ed08ba1a9c07382dd06421454839821d05aa038c25283cf0f2a153425184a7206a26dc2da40e7884212dc150883708ba10bc56c82cb0a1212fc68e86311e6a2b3c2548595036d02960028293084209dc000801300e20bd4197886306261be441b845d0d4a039c14280fb05ba145483992ef0636039407183cf093a029207dc2f5096e003c56c825881cf201441b86a110821d7c627887309460f7c74585b480e30a4c43183130df20d1c015807105421d3c6de80e700b20b7407d8285086a4bbc18d87751ce20f3c1e684410b1613b402f84e511e625e448380751006134c740407580ea0bc43ac81be81f721041c68243256a4abc21280d5252a16e4251873122722edc21f81fb0681039e149807105421d3c0158dbd068e218c37c83df0ff64ad4142805905ba10d41f1831b0eea230427e84d329ed01c60158347052612dc43183130df2131c3c8828506460bb402c82dd086a0c6c6ab855d00e210ec2209055079a0a5c3188ca90cde173c98285ca80e3157418d83e507c601ec27a84fd1182241c4ab88b50d4a312c74088370a6601141d1899b0b21016625b8bcd044e005e06a85008027001413b82bb00260cb45cf82f505763be47ce85831c1e132c73a84f100f623ac48980588027039c002807105420aec13b80010df20d1c83e82850026005c16e832506361d4c7ce8bab02f22e3403d89071c9a126a00bc845026e0aea009c00501ce000403882bb04ee004c16e8325061e31fc5f28e0f0fc20eb418480fb0b3a005a009c0e7000a01c41508753057600041c58ef900260f7c707830900724e4c0c4401384ee0aec2c1838b20fa0a14422831317164784a288249056a344c18484d71bfa3aec7988cb50596004c317815908d63f5c30b85ed0a2e144c57040e7800a0aec13b8f9d01ce0bd4196832f1d3a132c73a9077175613c403d88eb12262e7c02cc32f02be079414c82bf00b23652073c005057609dc03882a11f3a039c7e381790a1e0a4c18986450815039e000800500e20a843a982bb052609dc189821b0ed6023c16e83250871023e1c580390f463b146398ed480e3001415d827700e2023c0738560811f0484038c005000201c415d8277011e0bd419680e705ba1d6c7ce8e0f18fe2eac18487e1063a37c40368d8517fe05644d9807b1752241c2658b4b06ea0aba073c2f5001e52ec168408f800201c43ad80050576023c1848e0f03120c92038c005057601c407380710243001409082ba826f39445cf407d85260c2422e84db1d9a383a038c00505260aec13b831300fa01c417a407d800a0a4c15d821b04ee3e742108313000200b4142807d05ba0c945f2831b25de2eac2209055030e143c27b8941094e12348258d5680fb0a4c15d821b108a1afc7ce8421098e1be41c58ef90b060bb427a850f128a01f406a836f17161dc412483df100e1484435899f110e0eb203ec31300fa16e409b8f47106d04860008845173e43942ad83df28010406165829305760c4c1d6817d174d039e1968b9e8193045417a40b1875a21aa009c4d90c6606ca002c0e70026000400284b71c721e8c0158083016100160028121214e1c3c00080e7024217fc42680050f462dac3de94c70ed6429c16685af0f1a040406441218002004c0738005061e0554090884d109e06542f9816d02ce35dc69087e51c1e1d4c95691d1086245ac4ce815c82cf1adc00b8d9313da1f8431781670f3217b42f4900302e6471c15a41678a3651bc9dc869b0d2a1b8caba85c2802f2114689816f056a400c00b8249238e336c26f81770b861e2434f86990ade19720aac00101ce00143d18b6b02aa531c19a93a910964ff41f392ef0cf50556000801301ce1e8c002830f02ce05bc0aa8d930f7e2e443f985a282df211468980fb056a1384414801722ce195c60f854682cf039c00087a30026001435b828702ce1a3c0cd884b174e501a0b3c0fb0fc24e0a090c00506bd0406002878d14da291460e831b1fde192c1bd40058202039c0098001000a12dc56c8e39016312dc3d1802b0f7a4ea49f88b6b065e17fc42882cd07aa1e9c54b89b514a61c8c27190a51d96251c46a88370b521d340fd847f0241001600287a3109a17fc5c8800501621e8c4268167109e05d41e9816d030206445358f8102dd06065618a67177205720bac0050f4610bc0098a6f14f2213c3a98c3302da05d20b3c00501621e8c080866701ce004c3e587c917223804a838a25045e31e45358a410d6a0cbc65d8dbd1bd205864b186508163)) (q (ReplayFast.packedGroup 6 0x2e44010827705ba0a4c15082bb10d2135c21c402180020dcc6d78013021207aa009c00106e6004c010802f00e234d404580671c6a04c45c8878d056a344c0908f770f4e37640c88c3280cf00bc0008013011602241b980211a6a38d4098807117223ddc7be8f810f1a019c31c862d2a4d019e15a846b00ce186c8bc872f0caa327a045c001145e0e1c52240898002004c017813100e210bc002857917aa3dfc7bb8ddf1f3a164a017c013000200bc66b876d0cb2056a042c9611485018e524837d14b900be010801300020dcc02c8069005e09dc15d8063108a03c470c808503a6022409b808a810b0dcc07885550df20aec07b842f05960eb4348879d0b061bfa031c02f0576008402c857b0a4a191431c8085070100be010805900d2004c0008373005e21140788e1900c6074c04484ad0117185c32985130bd902269b28fd715ed018e0008373005e03c42aa827b085e15e45c88e4e805f008402c8013005e022455f89bd14fa295c39e86b500c612b431c4063937a2afc7708ac31ed2018c355881a8113008402c802f016200041b98405010b166431c861728062e4c714405988d6019ca83402f8042065c217827b05ee1884235806b172200bc2bc81db20061e344e7402f80260234193802e80731cf4953402f85ee09ec000837302224e2a010c01300020dcc017803900e204c471a80a5004221148db82b1056a028c67e85f300b2103c3b89451012201f603a85ea80b32e442aa8e4e8073004c217800101ee00e466b876d02b602141be899518f100e6000837300260164660802f1f7a03c4046807d05762ae43db8e3919fa01d401c85f306ee06a203ec05900020dcc0788555005e330437c80f701120c4c13b829300fa3e742c180390c8a037437f40398072148404e84fb07ba0d84443408980b200041b980f10aaa2e44044808b03310226017801317220164000837301e2155404487690d860ad472780a380020dcc68980a2811302340e985bd0b2e022204ec8070a42267a045c1791891022603a86970be627a442687a30071016601786670026000428f8fbd1722016415d8abf14ae2ae47be89d910261a8c45c87b704ba2dbc03dc2971065016603d829302360b3a017c013085e000413d8059026238d40028021011200bc8c8803880b3111c13d8013085e00041b980f702ce0d1c02186f901e2155402c82cb075a04040974059800210bc223801302ce010c13d808b005d010e0b7827a804304c4b5f8387084d004e217800104ae004c33380210086034c0ac80591c02351c04e87b719fa1d24263884f0c2618441e9810d1f3a21c426e882d1066254c3f88590813b0564a888d470f6e33f442786130c2224a4245815f0139010e01080130cce095c21780f700763804a88808f04ee0aec17a832d05260a844358ef90c8a193c5758bb9136613f449688b500862dca047c0012a22050c0428ab9153604d4a9f87b71186053a042cb911eee3e747c08f7d09ca1374491896107110086010907d256a0f7c04c9511010a0aec149847905420d445cf808e810b008483e817d0132090c02694b12a22021495a884500020dcc11d921d030206a45d28521160d06060be800106e600844228013013241f495a841125a2484412186931722095c0a183df010a21ac317878d00aa27a49c88613040505f601080850aaa41f41a38257085e000407b803b0712247c490818104ee05f415d41819722050c0be8a9b2a7e230c6d3417d9f3a160c27b405980b20002010ce01004105de5648ab31f02122c3db814e82eb10ac54d40b9a0fa0082058c529095a18e45c893bf0c6a5212010c2570a3e2b244678021059e0aec08d829280432b24a9f807b157e2ae440986a320de55fc176802080f72b244678c7880ab21fc290861b0c2e02e42f840139c02004c21780b104f6111c02e8b9107ee34645d588da8027004c13d800106e641f495a92d107be035402a886b05620eb499d8b9f056a383c67e951b0be6182a02ac01304f602142aa92b507be0d1c12b842f000203dc1c4892310d652447ce858300f5004e13d800100aa05d4009863b292505d683e817384f610bc0b7c3bf0c762294292405584f610bc01d805502de01749c582a307ee15b20b7c2cf065a0d6202ad07d007609ec1df80550ae9059e01a876d02b62ffc02e415f86fe2972058c2bb065a02c20adc28506fa0bd20acc2f506fe0b420aac3bd0525037606e886a82630a141c382d08243353c529411b8d46063a08bc2dd06f20bd2012c0251519043e51c8385150903ee2ec8a8c81cf0b741c1828481cb291c2198a4c81c7229454140d7961a0d12052ca4f070e28e203ac65313f501c652b838714810166517837f14b1015612b8347085e000407b803b071258fc48f8921124623d446785431bbe3dfc0de8bb5033e13dc26e863d1b922aca01aca4d06fa2982009ca6106fe28da002ca4d070e28da000c00504ee0c4c0008013096e01c405282a100b20bd458e805505ba0c8428a8b4b20e6087416880e5006a0a1418d900f044a41541e684f706ea13642fb8cec806b21043ae8b6b042e2044194803480ab12dc1508b1d00b20bd419786cb06261be402a88371f12263403783090d661ac416580d711260b441cc81d31b5e0a1403a8d9f0a1e1f0c18882251db501d6197855f01c616dc1a981310c5e) (ReplayFast.packedGroup 6 0x139440b894f12260fb45f78bfd258a39ec3fe92ca802b106c6b540138c22213c0b689292dd6122c24285a720460b2452e844b106d00461cd87332c7e3664121836b19c1003e1048c28800b00041cc80052cfe283cbab833f00d2033400784b7171e103400a83c3038e0494227400f8732001419f80c12eae59fc035833d012e283c06680170576003c00881d300264404184401787320cfc06090a5001d004e0348001067a400ca7e8b4d25361f8469d400f87320004002833f141e0334b3f82b5001e074c30b80290a3a09f41d3800c801f0e640008005067e283c066967f0a2e5d5c035833d012e125415a847b04f60bdc62c831f038e4a6c0068451097a283479b40058002005c009800506260a1414982bb00620084683800f05ea0a8423c8f8924161d2c4bf40318002005c009800505260a147de80211a0e003c1508479196e0a843a58667062615cc3dc858b04be0202010c001002e004c002829305ee00840644013873212dc5c7840d07862c340928345089e03440e3825a800b005c000842f000a341c0078031002e00047de842f074207147c0801310a22134820877e8027005c000842f00263e0455c8fbd038a0e84309803527223b0401bd1d1102d00d62178001002e001468386130be6004c531800f15722ee47c08a4f06fa2a4c7de81c503a60e641d080cb006a213c40b82b91e9a01b43f0851b19e646aa01ac7a30f7e2754559803709560ffcb564013802e3ef400080051a0e003c0e280351f7a10bc00986131186122c217800107421edc4278ec501fe24a201ac6671f7a2a6c4d08a5d19fa1edc7c086130395001600b8fbd000210bc1d082f70042003c002804d00b200d4028405980020e844d68aa9266e31142c788511f02059433c40519f7a10bc00083a1118601444ea87a3109e0434622884d1d8a05b440b8201149901467de83bf119e1824009404d9526540c67e403b902e213a010c399080e1144092822c802f000401d802105260a8400b84b7081a01440264017800200ec01082a108f20a4c189951107320e8415d8351002e3e24240920b01820d140fd843d1d8a06743dd897e802f00ec1508293002e0b3c26890c0804310bc0108035096d0146449839c806b17fc00083a11c7233f43de87bf135a17f2010c03b085e0084018c5ff00020e8467e85a9135a2a4c243802b815617f2010c03b2a22000412b842f074200840d489c913d24e4408686130c22205c0c291d0804300ec000802103a6544412b842f002e05d44678bdd2a7e230c0bb88e701aa00ac2048469041d00aeaa5861714322e1c41d8584804300eca888001085e0e840028173002e2e440d3401781662752009c851109a0b3400083a10f82122c07e4005939227a43d6810d266e540c0b689f10d4a55fc6448816800300040028013093e49ec83e80210026001400082dd070a0b42009c001006200141b98013002e12dc07385ff10a238e401587a7043208449838119053e35da018c017000a000410b803124fa045a018c017042e00ae00984b700020dcc8cf8344802f001400984b70002005c4bb80e6802f001400984b70002005c08b91b72c31005e0388017002612dc00f866701ee00140008373098e1e4402485bd159203b4010831304ee0b7414982cf0d4631341768b6f005635545ab8b41090a03842ee82e680571a8c41b8337096e31341a587bb0752119c006920b0b2e11f404984f909461c1a010c005002625dc25b4017800a004c25b801712ee055200bc005002612dc3c8897703590016009800106e6008400b8e35044600ac0028893044e34d412783072b9900160008021002e0014009811f1c6900ae00980210002005c71a841306e600ac4498d40805700040108017014a004c09884b71b5a001200bc021002612dc000801700a2008400984b700020dcc015800f0bfe00d444981d30b5211f416c803115cd00d600080210056003c0318013096e17fc66b80f7085e00d42d48d890b1e38e44288f89004618dc3df83d5037100ae0288021002612dc02c8e3900561d9c03f405980a201640cb8013108638645e6800106e6125c0449297252a4962044c0210072004c0f9805100b212dc111821d032e00041b98e390f461bd48b38119053e047ca3040518042004c25b800100a2005e0ad8bcd03e6005a028c021002612dc000805103e617fc67e973480a303dc2178089001e0142044c013096e03dc010842f00a238e401583928043004c25b800106e60084044840502b10226700808880a3004c25b84470bfe38e467e87bd0f7e01444d68a930b1e36247be84e6811300ec038c013096e00041b98cc70901013662a82ca804300041b98daf002649d4010802f979a035425b80950a0100860099275082603ac44982f91a4d004e00080130042287c07386590042004c0008a6d07062912010c013000200bc93d907d0002004c017927b06e6019c12192b5255e069421482fb00e201341418021242607ec138843e80e30004009802f24f6019c95a92af034a10a417d8243021e0dcc1ad976f16d249e2033c0fb09420e14261402f80020dcc6d78001002600bc08b80f704ae01c4b0c80670f6e213c23b8379011d01c65f587491f19019e0008013022e0094347961910d61edc4278477038a1b7472789d6805f004c0008373017236bc1ca92b507be))) (q (q (ReplayFast.packedGroup 6 0x13f427b8905094e482c23c86cd072a20dc26882cf0922468a008c0810021009632294b4803f40a42708b808023007c02780050002004401287331f7a289435b8051172201243d1884d109e17cc03090030eaa291c5218d83006a294a024c6ef0de2125c10c85d700c201b2012c011009e12dc333800501ee01345688b9100962134427816d1f0200945468d8314d60f5c5d0831b09da137477588f3123611040df8b3f1ab10096000804f000a00440268ad1009621342f9884f00c22e447c0816d0092018c60e83d709ba02145d0831b0fe200944d940638742291c40b82b91e9a01b42e08ebe80c3052ca82404b809e0014008804d17222b4400084b7003e199c07b87a30f7a1efc0258a8d1b064e9c56a831b040a13b40bf815111e60f140df8d228097001402687bf172254fc2e6815c8093013c0028011009a2e4425b801f0df2199c0308049109a213c7c08dfb151a360c535861307ae365c6ab804b09b23bac054876b0c9101860028b91096e5ad43db87bf0bde2a12026c01f071e0224000801f108a00541c78011009e12dc3338005011601246fd8a8d1b0626f418d88331b7a2cec7f5404980222e444278ef920863e0471e808d000a38f47c0884f20863be4027866700020e845428a47102e1d2c18b8f4d10661fcc56b40258fb604fa008c04f096e007c0028001073636bc00880250e6654442de804922560ad4026884d0be61d246fd8b6d296a18bc077404d81160544b0b83c4804b00441cd8daf04ae12dc002804d00c237ec546802514d626f442686110c26213c8ed8dbd1252138c3b984850e5637a2030cb91109e3be48218f811c7a02340028e3d1f02213c8218ef9009e199c00083a1150a296c40b892917720b1424584cc809b00441cd8daf096e0014b5a87b70f7e26b45428a6306f20fb43cb85d48023007c000839b1b5e095c02784b7000a0a2400892b507be106420d808b109e21342f9816d009a06a40c28868809b003c2fd401f80f6001425b801f1722019400f800500ee2e44031806b009a476c7618f4c803f007c027838f032e00fc30b833d067e084406682b5092a145c043401f80f601dc035801f009e199c00284b7172201c46fd8a8d1c0e360c4ec806080ef01ac00f8e392eae001425b8077172201c454682151c0d01ee035801f1c7101de25b804f04ae01ac00f8667000a2e44427904300ee01c46fd8a8d1c0e27644f783d7086e01ea046cc1d1a5501de002806b096e3e0400f884f208600041d08dbd00e237ec5468e07018a1a8c40988df154501c6035801f000a213c821808d2c9d01ae0358ac8803f2e4400f85ff00ed007e002801f172212dc3df804d00cb2a34703821514d501365c880050c5254fc32785cd1261007e00f803f0a5201343d387bf0bfe21445c88070809b000400f803f011e1e8c0278005096e170430b830f274e01342de84970b32459c2a98695056a145c2f280cd00c9023e00f87a300ff0e6c10b8d03196246c200fc7a300020d2c00f807f011e0e3c8fb841d10860db46b58d7b00364254362907a811f007c00280f715a207143db87bf232e2a145318ab3149e0aa4669822906aa011413083312b0222ca03fc08f000a12dcb5a8b912c9e2b5461087bf183a24c200fc005003e01fc25b85ff0b5e1edc5428a63042a2aca03fc01f009e199c00280f708125ad45c8964f07da0de43cb886b1f0236144348c5d09b213b44b788f312b9007e027800106961e8c03f808f083a210c136801f25460054006408fad6a19143db8cdd156501fe1cd804f000201fc2f985bb0bad01fe00782b50b0a03bc7488b210556179441c879e80d75d5c01c40598c9608aa027c04f1c72013c2ff807e809f01ac426806b000a12dc143804f00b22144166808e80d7024c027925f000a12dc143884f17222ee4622806b1505024e027925f000a12dc14387bf011f2e445dc85a280d70f5c2d1404f8306013c1c7806b0113308c69a82b480d700040278845002a001404482db00d60a1c7de81c50116213c426816d188a2a0c046cc1d07ae0572045c7a3040a0d2a044c04f06d621141c78005000236bc95a92af1d22090c1ef841d08360a1c006886b10d24cec3f087e519fa1cc44f884bd001e41ea027c04f010317fc71c807f972201de42887bd0f4e1efc038c0f70b5605a40574063948e290c10a8a50809f013c00284b7050e016407183ed2715013e00282db000201ac1438063188a013c6fb881d23e5018e002800105b601ac143806320fa00e49c58b9115063a6c1f78069a3a2168a027cc45000a0e3c00082db00d6018c01f907d00e201a424a8497009e16fc3b3900b12560332038c00500020b6c035828727160f7c031907d007e1e8c8b3807108660502038c2b5032e0e3c84a89cf06d2283483d406b883a210c0ea85e11ad631a2031c005050e0efc219964e80c327bc4ef4059800a296c4ca8a6108da19048ed8c1d15aa164a028c38f01e501360028b910cce03dc0008347007e1704028804d10d24e3456a8383062a018471e805880c320040ae404d97220fc402c85590706013202ccabb1df20282026c3f107de2e4456a804c80a300041d08077150d013677c80da80972ae45618b390d4a090468f8112806b0f5c6c2804a80630184533402194b62a2400bc6a5109a05b400083a122a22794782957f00be) (ReplayFast.packedGroup 6 0x5b4086861107ae138c47d84d9000a00c41f68bab002228e455a859f0a59004600280170d0e2cf2003c007096e026c0118006801f37ac6d983da800f003c00083a1000e27246b48011272221340b688cf2afe3c1426e88170aee549c1f883ef03dd001e00d800509861dac0078027093e007c46790f9000e295c55c8abf2d6a0c6c45c8ba1041a268c7f784dc800f43e400083a1173e43943228ddb1df20fbc06c8c3d000e062c48e850d00b6180c09d4027803600142618001001e0e8421780270812233c10390f914ae2afc48a82290912070a00dc0050986003c467953f0036127c00f80350cce00ec52b8ab9157e5ad445c90f50cbe355a01dc0050986003ca9f88cf007629448ed814703b100eea9f8bbb007e44140ae401b801e54fc4678001074210bc00d8a5715722afcb5a88b920de00ea00dc42f008600041e0801b0be6161415a8db30cc60f7c2f388690fc233ca01fcef7149e532c18d82530b8d00d600f800509860efc14381bb2392231c5da8c1d0391009e1168b0d26d1003e0078265001e008e25b876b003317fc00083a1002a21442d483d907ae008c852884d0a76017c276894f11d641d422f83ba801f095c00c800f139235a4008801f2722213457c83d907ae1844551400f8032095c00288cf0986019ca9f801b0bfe1844007840901be16e488d801f004e213c1eb84e309b223ec37e872b0d0e12c45594027800a130cb5a884b07da282a00fc4a11519006ea9f88cf00020e8442688512d6a0a543bf82cd1df21f6c7cd815c801f000400782b5071a17cc30480ef077e18bc2c285b7083208fc6d040098012326a00cc42f003200041e08005072e10bc00a82c10086161403a85d700aa09f46f540158bfe005442640199ad2272400083a1109a184c30888cf109e205cabf82bf15662ae455a934f2da900562ff8001074221442d482cd004614ec2fe401195662ae40018ab4800b004400284210eaa007a002c011000a0b7400a811705ea006400d8027194a0aec01a82cf2eae0a1421a8d570aba263401f83091182020c8018ed101a22d1a01fc0110002005400c8005004e0b7417a8ca5057600d416788412f0a006cbab84350fc20a146ab85810b4a1b2c03782cb007e0a844c6904d022e0c6c022855d062603dc0858d9f09ee137447681bf088611046358ccf03620d3c26785b8807f5d5c90385bd04e64bb43a380bd079500d600880270036005417a8005022e0b7418980f7142600fc1428435055200d201fd7570031009e00c8011004e007ebab8284803700643658011002a0bd4002811705ba0c4c07b800107421e8c00f82850636009c00d803f059e020c4c6829500de0c243d580450e76137469440458c02410c2d58163088500fe00887a3003e0a14013801505ea001408b82dd062603dc15489150fde00d63f68cd3008a22c44c684f6803700443d1801f050a009c00a801a804f001400882dd0636005408b80f7096e12bc15d8bab0095007e03f80198022005417a8005022e0b7418980f705260064142831b006a10d46ab855d0096218c25b8049059e21040268c4d131a00fc00f876b0402009a026c4b710c61f841ef83e907d6223446084fd0c5e1a9445e88368093004400a8005022e0064142803505ba355c21a855d05260bd4189822916ae01244d78bc503fa0fac199813880970bd416e82bb095e30746108bf120aa2fec220404993263554299801e806b004400c8285000a005408b829305ea0b7418980010f460d2c3dc87bb003e0f7c25783e907d600d416786a3045233345e287ed096211d44d74035a052141200fc00500220b7418d831300020e8497790550e7500660028011002a0a4c17a82dd0626000400c8035003e329416782bb189a26346de803f0ed60934150847918aa482c056403f85260c4c184843f06a2042c179403580320e6c0028011002a00043d1834b0036007c16786bf049a20140ab884109023ebc060826f0689007e00c8011002a0a4c17a83130d460a0441b83310666263434e88ba8037004417a8005022e0b7407b82bb095e307484c8869103e126a00cc257000a004400a811705260bd416e80f7000212dc15d84af183a086c5bf886917560b3c3f0801918422fc427e84f111f6241447990491cd206fc8138c750881006635f87a30116274c00d8073229a0ad406680be802b00440028001006a012401f8197009610d400c84d109ae211418480150f92007a025d75700930e3c0088001009200441498035068e001416e80f7096e0aec77c821b183a308427e84f1116a24144af804b01ce0a1421a831b1aae0f1c8268e81008a39c465b8ed502d61852025c38f0002095c007804b108a090c00a8e910a621cd2025c035068e004426882cf234632640ef8232806b0e3c0088001006a012600c82bb0c8a14944358845025100d60088035007e0e3c00282dd096e0aec0248285183a3be461084f512ae022400884b7057614a400282dd000213442928ff3075a18ec2e08591098e0d8a024c7a3006a065c10b8e16806b004400282dd062600041d08293006a006415d8fc7183a192c27b84a70c0232dc05a403580220a4c00282dd062603dc25b82bb006a039c142831b183a3be461084fd09ee22d4253920b09161b4c02281b0806b004425b82bb05260d1c00282dd0626095c77c8c21183a)) (q (ReplayFast.packedGroup 6 0x21344278b052daa30948e8816d05d214bc5b040358006001c0028001006a26f455f8a4114d6211c5f080df001e105c2dc911b21f220d4198833309621a7422987ef0e3500d600180070002211c5f0800f006a191431440358002001c001884717c2003c10683a1085e187a007c2b52d060ab412882391c020682001cb91001e54fc00193bf274e09ec77084c7105636f433391d1052d000e5c895271df23e0400d83050005003e5c8800700020e843b5800f006a2afc13d8a8d15aa3e048ed84d909ba23944a3803d0bfe42945b182e4807b001452080070002170483e8a57063600cc1ef84190836110400681af0c4a268c3d184c0806b001c0078347006a2a1c56a8ef91f02308460e91db140900d65c8803515aa2eec7c084690fd6079c5bf4035972200041d08ec310d2314ca9f8f8108d2137403c4033878a0f0c0a59548801f38040074003950e000c544402f89ee143c3d9884d109e18444924029800a00f4011c0c11a1d006e0008005187245e2008c53b0efd003e00083c1000a4da41c58407126a07b40488368800f0044002800705a2000400783850262056416e9113005d003e00884b7000e0a4c00282d1189a0c4c00083a10606003c18481f5069610fc1a88cc51c3a0bd40f184850d9e0ccc4f185490e3a255416188b1008e20b441987e70fd2164427e85f5261d003e00780110002008c00d8555132e00866e885048037001c008800505a212dc1498c4d001e000401182dd0042006c333876b0df20c0c43183130742217c01487bb105a02b446082f505be1074282402985ba0c4c26c873b09ee282c16f83df0a09008e5c789f907fa04b43178254801f001c008800505a20b3c00782dd096e0a4c18183130036199c0108b6313b2033c3f782b2804312dc00290f905a1006e002800705a2004425b80f90595003e1498001081a0f0c147828b000a00045c7954d081a003c1844011800e0a4c00083a10576004416e802106123a7c21f84d706a2136cb778cb512d6006a010c007000a0b4400882dd05760a4c1898c1d0042199c011864b1f8e313427b850f0052131c18181068047001c00282d10526004416e83850046008433382bb183a0c4c00c828506363be461084f712b200c42538d57209a185465b8106806306d4821844280331afc00082bb003200fc434886b056a1f8431780ef0bae0a944cf85df0791008e16e82bb06260b3c29284d10d46262c6cd956106b2015c07481b5018e16cc0814021800e0aec00282d100220b7460e8001070a0a4c18982cb096a35fc8e4903b09ee008401181dd095d008e60e903b2392143c43484410632208c0fb40218626134475481ab17a1004600382bb052600041d08011061210fc1a884db2dde32d470782eb057a006e0f089488023008c000800705760014168801b004e00840084029800e00141688293062611e4240920b0186129c0b840218002444c01040278d7e0f0400e89d50b0a1d8c2eb809d04f9006e003800100460aec14983a105ee0b2c163801d13aa111400d81150339008e217800705260b3c35182bb00020e8429284d106b21c0c0c985651b363bc4aae896c80330f7c95a84ae8023081c17a4007800e12dc04d8023000f00644f485ff000a001c00c89e9002200040148053085e0044003801913d24e44014816d038a00041d08611102e0b141648031234a009c5614029800217cc002884500260c3c014883d056a092401981050122178ca56894d006a1a648a08571137500ce13d83b302820394a66941c8053000400988450be600140198029007602440218075049610641b84043a95a0c3c2f480350d3251bc29f856b09e63594293403bab3201f201ac30f03a100ce2f9827b076604ac99b4021800a000449a822d0716553406b40198ed600640088005000e00040108035073e00ec4268033056a323419f40338be6000400280430c5e00cc2c282ab2b32179435e4043800200142f582670bd25534814851b247a0a6a01dc0110042001401a839f000e00043d1808b205205440d08def0cc60a9415a80ef067e17c40bd897c806b00040ee8006804300040038013003e007615a82ad0cc636cc2f38b0704f9004e0008005108a0e2c78440118086026c002800700864e444f4816d006a00ec5b689c924f6095c30889290b4e00445208a6b151a44646de83d70ee500464f481c51392004c2638611272205b4002927b004e008400e801080871dac00c8001000e00fc35f800500760ad4021884d0be603bc3178def09c200cc2c282ab2b3217943d0403388da32ec01940438002001c01f82b5006a00ec3d1808b205205440d08def078a0a9407785f1034a175c28d85231dba0a7201fc6bf041208f4ad5403b800a00041c68845255e4ad40998091083648444f0803b043e0d1201dc24300022114002838d255e4ad420d92110d263a4400680910d7e00b413884e1243e3ebc7138e390be100d600381c500020e84217839722260054160801f13924e444f4816d0c12184440b82c5059200c476291a514ce072c5614031956a5bf49564027a7220b244f486110c1205b44e481c51d8a46940e58a66803f000400283c113aa1e8c42685f30c12099c2c2862f051a11b200dc6bf000200141e089d504ce13ec3178def18d238b443589c51a91005e1338bad078900464e4884f13d2) (q (ReplayFast.packedGroup 6 0x1adc399919525c100360048fbd00050026003800500020024006821716d63284bc2846f001e0d0a006c009096e000ca8885ff13d2001c4208001049a04f46f783fc8013001c0018733000a000400686b71c0241f410b8b6b19421e8c1a180c1109a17ccaa6801316a611bc8528008802700340008217000e2dac6508343000a0046249800f801e0f842a5400f8002085c00383431b5e000c399820b0675003600380032a22003c00680990e922db2006c00f072e0032007c0032a22001c000803f005a2fac0078145002238e42ff85a90da20092008c005000e00b4000803f056a00f4008862f01de17cc30b85d7109a00cc15282130f464ffc0d0401197de525a007c001074210bc00790a50bfe2e44853884d0b5205a4008400f800e0ad400f400d800200142114009ab320f145d685ea800f000c00780030072002425b8007042e0032004c0030012003e39e82ce8013001c0018039042e0024006c5ff190d002600380030072085cbd28009000a0004009800f002a17cc30d83430a96003200ac001042e000c3998005068641f4aa69599078a00ec03a809f107a17b46b386f2801f001c000907d001e211c5f04013800e000c01c82172f4a30143048c450f460d0c006c8e90c45002600180071c0200e2003cac9000700140008007000612dc00988412f0a002418982d1002a0b741c28019061207d417a85a521f232ec06f862f0c8616e4b8784a326020c0c3f0880f12d6158c4cb800d0f520d941e2814d09c61bf422d872a80330014003801300120b4400a800300025e1442084b7100a00842d2841d083e0bd46379300802b00240018001002612dc5c789f9025a0b2c2fa8bd88013000c003800100265e1400284b7002a07d400485a51a1e014caa68ff716d5005600180070002004cbc284b7000a16940048021083a265c35d80b71a1d004e00184b7000e001400083a1002a0c4c16882cf00320b741818013061207d426486ab160a0bd4014896b0462262422b87852b1e0d92009c015059e0014168801905ba0e1400184b70626001c000812321f22d8c00982f501be16e42ed8417096242cc19884530abe268c3824013896e15fc2d280128033005416783130002000c0038b8f1c02006c14282f526e20c2435c81230aa201ca00ac009000612dc0038005002a467c6874015800612dc0038005000215fc2d2907d11020bfc7f440138afe210c20e86b9101a029c84a850706e235ec33b80ba8013000c25b842f0029000e00380050002000c18982d10576002435b801305ea2ee401182dd095e00a44348e0f17561f8418484fd166612cc2b089f500321704395839f00da116c3734023800a000c168801305ea0aec103800100060014168801305ea001c00486b70576037c65d85b9075a128c01383091c1e0f7c1e2954d0296471ca36806d056a054c28b854e80270024002800305a20aec189800720fa002c142813105ba307418d80130612135c7078cb51fe625ac47e871300621372009c2dd000a41f409883470df200041d08035016a37dc26380408013001400182d105760c4c00382cf00120bd40ac84d106b212bc1ff8e01050a08a450e87ff01ea1c22004c003059e001416882bb000e1b2c00083a100360b745dd84d10a4a0d641ef80090612119423086ab12d6159437d890d123a0ba475787850ba2118c1818c6680130aec00083ad1232170401940038006001c002800924f641f424f4009800a380400d8e34800700240018013231e2b0a009cb910086083400083a10026376461987e502da00da009c00500020e840238a3c801700040028845071645ec8bc8d35024e2f0a001c009000a001c5c8800b000629045618a8d15aa4e9c0858dbd005e06bc3fd91190882030418d8d0f056e295a001c00b000e00245c88003007a1b7c3338013184219340508a6726f22ee408e89608007002c0018009000e0c3c00086b7000a211461182b50422092488581f9054e0c2c3ad85c30046175c03a86950d3251bca5685ec804700240058b9102822b542198aad18423be474f802e8027001452d8a8914623be4a9f8d850a5a23b458b80232065002e0018007000200240028b91074210bc7008013001629045618a5714d6037ca9f85b9094637647c088171e9a168468b87e1114e2a6a005c0030002001c0098e01085e00245c883a10016199c7c0953f005637643f28036805754fc7c08005172228f45338a531772051c0ae87bf0395002e0048b9100ba2ee44528ee500d10026002800700062e4400083a10ed60114520800b00562a3487985ff214e38e485285a907ae1e8c14a80c308fa136444f83b511ca251c58f8008808f08348538e3906061dfa005c007000601140028a41172200040058035151a0a1c5358f6723b600a43338ad51f02037c26c911b02c1011600380030056005c00083a1041a187c021cb9121e6476c02c4017800a000401a8017073e34d494882b5007a17042eb806d029600ea01ecb9101c630742e94017806a085c5b5820b20060ad40a593e12b32005a01acc23056a0924b41402b800600045c883a1085e002c00ec20d0055002e0008007003a27543d187c920062134019814b0be6002a001c007000a00040018035007a549c7d483df108e19141e2814b05c60ad456f8152807b00d400083a1137a2afc9d38ac31dc2) (ReplayFast.packedGroup 3 0x200140018733000e002421087550ea61adc14282a11fea085c65080110685002600380030e66003435b800b096e0022005c5ff1049002600280090016001c0068001002a005c029800d001600240038015002e000c5128733108a308c11a82b4801710bc00083a1172200740038001001e009c00980151f02002a00ac00900061d546c1400b80120034003800b109e10bc00083a12a7e2e4440b82c50d6e000c3999195144a131c77c8e3d0eaa294c521852d0fca25447a740138002000c0048a25000e003435b87330f46052410f86f0801f00240018007001a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438095 : (runProg 6 (evenMask 217) (s2438095,get4 s2438095 0) p2438095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h43 h56 h58 h59 h60 h61 h64 h89 h90 h94 h106 h107 h120 h122 h125 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u44 := (R u60 (R u43 (R u42 Z2226 42) 43) 60)
  have u57 := Z2912
  have u121 := Z2913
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
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438095 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2824,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z858,Z3986,Z858,Z858⟩,Z1555,(R u42 Z2336 42)⟩,⟨⟨(R u71 Z303 71),Z3256,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z997,Z4093,Z997,Z997⟩,(R u42 Z1698 42),Z2467⟩,⟨⟨Z538,Z3498,Z538,Z538⟩,(R u71 Z1150 71),Z1851,Z2613⟩,⟨⟨(R u7 Z688 7),Z3895,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1392,Z2011,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u56 Z2866 56),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z900,Z4006,Z900,Z900⟩,Z1576,Z2369⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3318,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1035,Z4134,Z1035,Z1035⟩,(R Z1745 u106 106),Z2488⟩,⟨⟨Z574,Z3582,Z574,Z574⟩,Z1191,Z1892,Z2637⟩,⟨⟨(R u71 Z726 71),Z3915,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1428,(R u121 Z2107 121),(R Z2752 u125 125)⟩⟩,⟨⟨⟨Z161,(R u121 Z3036 121),Z161,Z161⟩,⟨Z931,Z4031,Z931,Z931⟩,(R (R Z1612 u64 64) u160 160),Z2392⟩,⟨⟨Z421,Z3378,Z421,Z421⟩,⟨(R u6 Z1067 6),Z4160,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1796 u107 107),(R u121 Z2528 121)⟩,⟨⟨Z607,Z3644,Z607,Z607⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u70 Z1938 70),(R u56 Z2654 56)⟩,⟨⟨Z763,Z3939,Z763,Z763⟩,Z1468,(R (R (R Z2272 u106 106) u107 107) u124 124),Z2770⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3209 u94 94) u122 122) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z973 u148 148),Z4069,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u1 Z1650 1),(R Z2430 u107 107)⟩,⟨⟨(R u43 Z487 43),Z3427,(R u43 Z487 43),(R u43 Z487 43)⟩,(R u7 Z1113 7),Z1828,Z2571⟩,⟨⟨(R u6 Z642 6),Z3749,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1356,(R u7 Z1973 7),Z2689⟩,⟨⟨(R u1 Z798 1),Z3964,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1535,Z2313,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2845,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 Z873 90),Z3990,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1562,(R u42 Z2341 42)⟩,⟨⟨(R u71 Z311 71),(R Z3260 u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,Z4097,Z1001,Z1001⟩,Z1705,Z2471⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3506,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u71 Z1156 71),Z1869,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z697 7),Z3901,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1396 u26 26),Z2022,Z2730⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u56 Z2875 56),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z907,Z4014,Z907,Z907⟩,Z1584,(R Z2378 u106 106)⟩,⟨⟨(R u1 Z376 1),Z3323,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1043,Z4140,Z1043,Z1043⟩,(R u43 Z1751 43),(R u57 Z2497 57)⟩,⟨⟨Z578,Z3602,Z578,Z578⟩,(R Z1213 u120 120),Z1905,Z2642⟩,⟨⟨(R u71 Z732 71),Z3923,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1433,(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),(R u56 Z2756 56)⟩⟩,⟨⟨⟨Z187,Z3158,Z187,Z187⟩,⟨Z939,Z4036,Z939,Z939⟩,Z1622,Z2396⟩,⟨⟨(R Z442 u26 26),Z3385,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u6 Z1074 6),Z1800,Z2537⟩,⟨⟨Z613,Z3663,Z613,Z613⟩,Z1333,(R u70 Z1946 70),(R u60 (R u56 Z2658 56) 60)⟩,⟨⟨Z772,Z3944,Z772,Z772⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),Z2278,Z2785⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z977 u148 148),Z4075,(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R Z1661 u41 41) u161 161),Z2437⟩,⟨⟨Z501,Z3445,Z501,Z501⟩,(R u7 Z1122 7),Z1835,Z2580⟩,⟨⟨(R u6 Z650 6),Z3757,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1369 u89 89),(R u7 Z1978 7),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u1 Z808 1),Z3968,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1539,(R Z2323 u125 125),(R u56 Z2810 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2850,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z880 90),Z3998,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1566,(R u42 Z2346 42)⟩,⟨⟨Z315,Z3294,Z315,Z315⟩,⟨Z1013,Z4105,Z1013,Z1013⟩,Z1720,Z2480⟩,⟨⟨Z564,Z3522,Z564,Z564⟩,(R u56 Z1170 56),Z1879,Z2625⟩,⟨⟨(R u7 Z704 7),Z3905,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1406,Z2033,Z2738⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R u56 Z2884 56) u64 64) u184 184),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z916,Z4019,Z916,Z916⟩,Z1589,(R u43 Z2383 43)⟩,⟨⟨(R (R Z391 u41 41) u137 137),Z3351,(R (R Z391 u41 41) u137 137),(R (R Z391 u41 41) u137 137)⟩,⟨(R Z1053 u69 69),Z4146,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u43 Z1760 43),(R u57 Z2505 57)⟩,⟨⟨Z586,Z3610,Z586,Z586⟩,(R u57 Z1231 57),(R u6 Z1915 6),Z2646⟩,⟨⟨Z746,Z3927,Z746,Z746⟩,Z1440,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z2760⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z948,Z4042,Z948,Z948⟩,(R Z1635 u94 94),Z2406⟩,⟨⟨(R u90 Z459 90),Z3412,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u70 Z1086 70),Z1812,Z2553⟩,⟨⟨Z622,Z3689,Z622,Z622⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1951 70),(R u60 Z2662 60)⟩,⟨⟨Z781,Z3951,Z781,Z781⟩,Z1485,(R (R (R Z2301 u41 41) u61 61) u173 173),Z2796⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3242,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z984,Z4081,Z984,Z984⟩,(R u65 Z1676 65),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z522 u107 107),Z3471,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u7 Z1129 7),Z1841,(R Z2589 u122 122)⟩,⟨⟨(R u70 Z661 70),Z3817,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1374 u89 89),(R u71 Z1994 71),Z2706⟩,⟨⟨(R u65 Z828 65),Z3976,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1544,(R Z2328 u125 125),(R u56 Z2814 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2856 u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u90 Z889 90),Z4002,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1571,Z2358⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3312 u120 120) u124 124),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1027 u5 5),Z4111,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1741 u106 106),Z2484⟩,⟨⟨Z568,Z3551,Z568,Z568⟩,(R u56 Z1178 56),Z1884,Z2629⟩,⟨⟨(R u71 Z717 71),Z3911,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u90 Z1413 90),Z2048,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z2936 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z925,Z4025,Z925,Z925⟩,Z1601,(R u43 Z2387 43)⟩,⟨⟨(R u65 Z405 65),Z3372,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z4152,Z1057,Z1057⟩,Z1775,(R u121 Z2519 121)⟩,⟨⟨Z599,Z3633,Z599,Z599⟩,(R Z1237 u26 26),(R u6 Z1923 6),Z2650⟩,⟨⟨Z755,Z3935,Z755,Z755⟩,(R (R Z1451 u61 61) u157 157),(R (R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59) u171 171),(R u56 Z2765 56)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3205 u122 122) u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z952,Z4063,Z952,Z952⟩,(R Z1639 u94 94),Z2416⟩,⟨⟨(R u43 Z478 43),Z3420,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u70 Z1099 70),(R (R Z1824 u44 44) u164 164),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z633,Z3742,Z633,Z633⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1965 7),(R u60 Z2667 60)⟩,⟨⟨Z789,Z3955,Z789,Z789⟩,Z1497,Z2306,(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3246,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z991,Z4085,Z991,Z991⟩,(R u65 Z1684 65),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z528,Z3489,Z528,Z528⟩,(R u71 Z1142 71),Z1847,Z2594⟩,⟨⟨(R u70 Z674 70),Z3825,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u60 Z1382 60),(R u71 Z2002 71),Z2719⟩,⟨⟨(R Z840 u89 89),Z3980,(R Z840 u89 89),(R Z840 u89 89)⟩,Z1549,Z2332,Z2819⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2832,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z866 u26 26),Z3987,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1558,Z2337⟩,⟨⟨(R u71 Z308 71),Z3257,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,Z4094,Z998,Z998⟩,Z1699,Z2468⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3500,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u71 Z1152 71),Z1852,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 Z691 7),Z3896,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u60 Z1393 60),Z2016,(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u56 Z2869 56),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z902,Z4011,Z902,Z902⟩,Z1578,Z2371⟩,⟨⟨Z368,Z3319,Z368,Z368⟩,⟨Z1037,Z4135,Z1037,Z1037⟩,Z1746,(R u57 Z2490 57)⟩,⟨⟨Z575,Z3586,Z575,Z575⟩,Z1194,Z1895,Z2638⟩,⟨⟨(R u71 Z727 71),Z3916,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1429,(R u121 Z2109 121),Z2753⟩⟩,⟨⟨⟨Z162,(R u121 Z3038 121),Z162,Z162⟩,⟨Z933,Z4033,Z933,Z933⟩,(R (R Z1613 u64 64) u160 160),(R u43 Z2393 43)⟩,⟨⟨(R u42 Z425 42),Z3380,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u6 Z1069 6),Z4161,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1797 u107 107),(R u121 Z2529 121)⟩,⟨⟨Z609,Z3645,Z609,Z609⟩,(R (R (R u90 (R Z1320 u89 89) 90) u94 94) u122 122),(R u70 Z1940 70),(R u60 Z2655 60)⟩,⟨⟨Z768,Z3940,Z768,Z768⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),(R (R (R Z2273 u106 106) u107 107) u124 124),Z2771⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3211,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z974 u148 148),Z4070,(R Z974 u148 148),(R Z974 u148 148)⟩,(R u1 Z1653 1),(R Z2433 u107 107)⟩,⟨⟨(R u43 Z490 43),Z3430,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u7 Z1116 7),Z1830,Z2573⟩,⟨⟨(R u6 Z644 6),Z3750,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1358,(R u7 Z1974 7),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u1 Z800 1),Z3965,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1536,Z2315,(R u56 Z2807 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2846,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z3991,Z875,Z875⟩,Z1563,(R u42 Z2342 42)⟩,⟨⟨(R u71 Z312 71),(R Z3261 u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,Z4100,Z1002,Z1002⟩,(R u42 Z1707 42),Z2473⟩,⟨⟨Z554,Z3517,Z554,Z554⟩,Z1158,(R Z1874 u5 5),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z700 7),Z3902,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u90 Z1402 90),(R u56 Z2023 56),Z2732⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R u56 Z2880 56) u64 64) u184 184),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z909,Z4015,Z909,Z909⟩,Z1585,(R Z2380 u106 106)⟩,⟨⟨(R u1 Z379 1),Z3325,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1045,Z4141,Z1045,Z1045⟩,Z1752,(R u57 Z2499 57)⟩,⟨⟨Z579,Z3603,Z579,Z579⟩,(R Z1214 u120 120),(R u6 Z1909 6),Z2643⟩,⟨⟨Z735,Z3924,Z735,Z735⟩,Z1434,(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),(R u56 Z2757 56)⟩⟩,⟨⟨⟨Z188,Z3178,Z188,Z188⟩,⟨Z942,Z4039,Z942,Z942⟩,Z1623,Z2398⟩,⟨⟨Z448,Z3386,Z448,Z448⟩,(R u6 Z1076 6),Z1802,Z2541⟩,⟨⟨Z616,Z3665,Z616,Z616⟩,Z1334,(R u70 Z1947 70),(R u56 Z2659 56)⟩,⟨⟨Z775,Z3946,Z775,Z775⟩,(R (R Z1480 u89 89) u125 125),(R (R (R Z2297 u41 41) u61 61) u173 173),Z2786⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z978,Z4076,Z978,Z978⟩,(R u65 Z1670 65),Z2439⟩,⟨⟨Z503,Z3446,Z503,Z503⟩,(R u7 Z1124 7),Z1837,Z2583⟩,⟨⟨(R u6 Z651 6),Z3769,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1370 u89 89),(R u71 Z1988 71),Z2700⟩,⟨⟨(R u1 Z811 1),Z3969,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1540,(R Z2325 u125 125),(R u56 Z2811 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2853 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z882 90),Z3999,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1567,(R u42 Z2348 42)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3300,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1019,Z4106,Z1019,Z1019⟩,Z1722,Z2481⟩,⟨⟨Z565,Z3524,Z565,Z565⟩,(R u56 Z1172 56),Z1880,Z2626⟩,⟨⟨(R u7 Z706 7),Z3906,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1407,Z2038,Z2739⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R u56 Z2885 56) u64 64) u184 184),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z919,Z4020,Z919,Z919⟩,Z1590,Z2384⟩,⟨⟨(R u65 Z396 65),Z3352,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1054 u69 69),Z4147,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u43 Z1763 43),(R u57 Z2506 57)⟩,⟨⟨Z590,Z3611,Z590,Z590⟩,(R u57 Z1232 57),(R u6 Z1918 6),Z2647⟩,⟨⟨Z749,Z3928,Z749,Z749⟩,Z1445,(R u43 Z2188 43),Z2761⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z949,Z4043,Z949,Z949⟩,(R Z1636 u94 94),Z2410⟩,⟨⟨(R Z469 u106 106),Z3413,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u70 Z1089 70),Z1818,Z2560⟩,⟨⟨Z625,Z3690,Z625,Z625⟩,(R (R Z1345 u59 59) u155 155),Z1952,(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨Z784,Z3952,Z784,Z784⟩,Z1490,(R (R (R Z2302 u41 41) u61 61) u173 173),Z2797⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3243,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z986,Z4082,Z986,Z986⟩,(R u65 Z1679 65),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z525 u107 107),Z3472,(R Z525 u107 107),(R Z525 u107 107)⟩,(R u7 Z1130 7),Z1842,(R Z2591 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3818,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1375,(R u71 Z1997 71),Z2707⟩,⟨⟨(R u65 Z830 65),Z3977,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1545,Z2329,(R u56 Z2815 56)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z2857 u120 120),Z35,Z35⟩,⟨Z894,Z4003,Z894,Z894⟩,Z1572,Z2359⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3315 u120 120) u124 124),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1029 u5 5),Z4112,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1742,Z2485⟩,⟨⟨Z569,Z3557,Z569,Z569⟩,(R u56 Z1181 56),Z1886,Z2630⟩,⟨⟨(R u71 Z720 71),Z3912,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u90 Z1415 90),(R Z2060 u120 120),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z2937 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z926,Z4026,Z926,Z926⟩,(R (R Z1609 u64 64) u160 160),(R u43 Z2388 43)⟩,⟨⟨(R u65 Z409 65),Z3373,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1060 6),Z4153,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1778,(R u121 Z2522 121)⟩,⟨⟨(R Z601 u5 5),Z3635,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u90 Z1309 90),(R u6 Z1924 6),Z2651⟩,⟨⟨Z758,Z3936,Z758,Z758⟩,(R (R Z1452 u61 61) u157 157),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),(R u56 Z2766 56)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3206 u94 94) u122 122) u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z957,Z4064,Z957,Z957⟩,Z1640,Z2418⟩,⟨⟨Z480,Z3422,Z480,Z480⟩,(R u70 Z1102 70),(R (R Z1825 u44 44) u164 164),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u6 Z635 6),Z3743,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1353,(R u7 Z1967 7),Z2676⟩,⟨⟨Z790,Z3956,Z790,Z790⟩,(R Z1502 u26 26),Z2307,(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3247,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z992,Z4088,Z992,Z992⟩,Z1687,Z2462⟩,⟨⟨Z529,Z3491,Z529,Z529⟩,(R u71 Z1144 71),Z1848,Z2606⟩,⟨⟨(R u70 Z677 70),Z3854,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1383,(R u71 Z2003 71),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z845,Z3981,Z845,Z845⟩,Z1550,Z2333,Z2820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2843,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z870 u26 26),Z3988,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1560,Z2339⟩,⟨⟨(R u71 Z309 71),(R Z3258 u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z999,Z4095,Z999,Z999⟩,(R u42 Z1701 42),Z2469⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3501,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u71 Z1153 71),Z1860,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z694 7),Z3897,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u60 Z1394 60),(R u56 Z2017 56),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u56 Z2871 56),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z903,Z4012,Z903,Z903⟩,Z1579,(R Z2376 u106 106)⟩,⟨⟨(R u1 Z370 1),Z3320,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1039,Z4138,Z1039,Z1039⟩,(R u43 Z1748 43),(R u57 Z2493 57)⟩,⟨⟨Z576,Z3598,Z576,Z576⟩,Z1200,(R Z1900 u69 69),Z2639⟩,⟨⟨(R u71 Z729 71),Z3921,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1430,(R (R Z2112 u106 106) u107 107),(R u56 Z2754 56)⟩⟩,⟨⟨⟨Z163,(R u121 Z3040 121),Z163,Z163⟩,⟨Z935,Z4034,Z935,Z935⟩,Z1619,(R u43 Z2394 43)⟩,⟨⟨(R u42 Z428 42),Z3382,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u6 Z1071 6),Z4167,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1798 u107 107),(R u121 Z2531 121)⟩,⟨⟨Z610,Z3651,Z610,Z610⟩,(R (R (R u90 Z1321 90) u94 94) u122 122),(R u70 Z1941 70),(R u60 Z2656 60)⟩,⟨⟨Z769,Z3941,Z769,Z769⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),(R (R Z2274 u107 107) u124 124),Z2778⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3231,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z975 u148 148),Z4071,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u1 Z1656 1),(R Z2434 u107 107)⟩,⟨⟨(R u43 Z493 43),Z3441,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u7 Z1118 7),Z1831,Z2574⟩,⟨⟨(R u6 Z647 6),Z3752,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1365,(R u7 Z1976 7),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u1 Z804 1),Z3966,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1537,Z2317,(R u56 Z2808 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z876 90),Z3992,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1564,Z2343⟩,⟨⟨(R u71 Z313 71),(R Z3263 u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,Z4101,Z1003,Z1003⟩,(R u42 Z1710 42),Z2475⟩,⟨⟨Z557,Z3519,Z557,Z557⟩,Z1163,(R Z1875 u5 5),Z2623⟩,⟨⟨(R u7 Z701 7),Z3903,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u90 Z1403 90),(R u56 Z2025 56),Z2733⟩⟩,⟨⟨⟨Z88,(R (R (R u56 Z2881 56) u64 64) u184 184),Z88,Z88⟩,⟨Z911,Z4017,Z911,Z911⟩,Z1586,(R Z2381 u106 106)⟩,⟨⟨(R u1 Z382 1),Z3327,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1048,Z4142,Z1048,Z1048⟩,(R u43 Z1754 43),(R u57 Z2502 57)⟩,⟨⟨Z580,Z3606,Z580,Z580⟩,(R Z1215 u120 120),(R u6 Z1912 6),Z2644⟩,⟨⟨Z739,Z3925,Z739,Z739⟩,Z1436,(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),Z2758⟩⟩,⟨⟨⟨Z189,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z189,Z189⟩,⟨Z945,Z4040,Z945,Z945⟩,Z1632,(R u43 Z2399 43)⟩,⟨⟨(R u90 Z450 90),Z3388,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u6 Z1077 6),Z1803,Z2547⟩,⟨⟨Z618,Z3668,Z618,Z618⟩,Z1336,(R u70 Z1949 70),(R u56 Z2660 56)⟩,⟨⟨Z777,Z3949,Z777,Z777⟩,Z1483,(R (R Z2298 u41 41) u173 173),Z2787⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z980,Z4077,Z980,Z980⟩,(R u65 Z1673 65),Z2444⟩,⟨⟨Z506,Z3469,Z506,Z506⟩,(R u7 Z1126 7),Z1838,Z2586⟩,⟨⟨(R u6 Z653 6),Z3773,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1371 u89 89),(R u71 Z1991 71),Z2701⟩,⟨⟨(R u65 Z821 65),Z3970,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1541,(R Z2326 u125 125),(R u56 Z2812 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2854 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z4000,Z884,Z884⟩,Z1569,Z2353⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3306,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1022,Z4107,Z1022,Z1022⟩,Z1725,Z2482⟩,⟨⟨Z566,Z3546,Z566,Z566⟩,Z1174,Z1881,Z2627⟩,⟨⟨(R Z709 u143 143),Z3909,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1409,Z2039,Z2742⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z921,Z4023,Z921,Z921⟩,Z1592,Z2385⟩,⟨⟨(R u65 Z399 65),Z3353,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1055 u69 69),Z4148,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1769,Z2511⟩,⟨⟨Z592,Z3613,Z592,Z592⟩,(R u57 Z1234 57),(R u6 Z1920 6),(R u56 Z2648 56)⟩,⟨⟨Z751,Z3929,Z751,Z751⟩,(R Z1449 u157 157),(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171),Z2762⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z950,Z4046,Z950,Z950⟩,(R Z1637 u94 94),Z2411⟩,⟨⟨Z474,Z3415,Z474,Z474⟩,(R u70 Z1093 70),(R (R Z1820 u44 44) u164 164),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z627 u69 69),Z3691,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1346 u59 59) u155 155),Z1958,(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨Z786,Z3953,Z786,Z786⟩,Z1491,Z2303,(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3244,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z989,Z4083,Z989,Z989⟩,(R u65 Z1681 65),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z526 u107 107),Z3473,(R Z526 u107 107),(R Z526 u107 107)⟩,(R Z1132 u151 151),Z1844,(R Z2592 u122 122)⟩,⟨⟨(R u70 Z668 70),Z3820,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1380,(R u71 Z1999 71),Z2712⟩,⟨⟨(R u65 Z834 65),Z3978,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1546,(R u42 Z2330 42),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u56 Z2862 56),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z4004,Z898,Z898⟩,Z1573,Z2363⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3316 u120 120) u124 124),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1032,Z4132,Z1032,Z1032⟩,(R Z1743 u106 106),Z2486⟩,⟨⟨Z572,Z3560,Z572,Z572⟩,Z1184,Z1889,Z2632⟩,⟨⟨(R u71 Z721 71),Z3913,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1418,(R Z2061 u120 120),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z2942 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z928,Z4027,Z928,Z928⟩,(R (R Z1610 u64 64) u160 160),(R u43 Z2389 43)⟩,⟨⟨(R u65 Z412 65),Z3375,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1063 6),Z4156,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1784,(R u121 Z2523 121)⟩,⟨⟨(R Z602 u5 5),Z3641,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R (R u90 (R Z1317 u89 89) 90) u94 94) u122 122),(R u6 Z1925 6),(R u60 (R u56 Z2652 56) 60)⟩,⟨⟨Z760,Z3937,Z760,Z760⟩,(R (R Z1453 u61 61) u157 157),Z2267,(R u56 Z2767 56)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3207 u94 94) u122 122) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z962,Z4065,Z962,Z962⟩,(R u1 Z1644 1),Z2422⟩,⟨⟨(R u43 Z481 43),Z3424,(R u43 Z481 43),(R u43 Z481 43)⟩,(R Z1105 u94 94),Z1826,Z2568⟩,⟨⟨(R u6 Z638 6),Z3745,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1354,(R u7 Z1968 7),Z2677⟩,⟨⟨Z792,Z3962,Z792,Z792⟩,(R Z1506 u26 26),Z2309,Z2804⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3254,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z993,Z4089,Z993,Z993⟩,Z1693,Z2464⟩,⟨⟨Z530,Z3495,Z530,Z530⟩,(R u71 Z1146 71),Z1849,Z2607⟩,⟨⟨(R Z682 u94 94),Z3866,(R Z682 u94 94),(R Z682 u94 94)⟩,(R u60 Z1384 60),(R u71 Z2004 71),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z849,Z3982,Z849,Z849⟩,Z1552,(R u42 Z2334 42),Z2821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2844,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z872,Z3989,Z872,Z872⟩,Z1561,(R u42 Z2340 42)⟩,⟨⟨(R u71 Z310 71),(R Z3259 u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1000,Z4096,Z1000,Z1000⟩,(R u42 Z1704 42),Z2470⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3505,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u71 Z1155 71),Z1866,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z695 7),Z3900,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u60 Z1395 60),(R u56 Z2019 56),Z2729⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u56 Z2872 56),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,Z4013,Z905,Z905⟩,Z1581,(R Z2377 u106 106)⟩,⟨⟨(R u1 Z373 1),Z3321,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1041,Z4139,Z1041,Z1041⟩,Z1749,(R u57 Z2496 57)⟩,⟨⟨Z577,Z3599,Z577,Z577⟩,(R Z1212 u120 120),(R Z1901 u69 69),Z2641⟩,⟨⟨(R u71 Z730 71),Z3922,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1431,(R u42 Z2135 42),(R u56 Z2755 56)⟩⟩,⟨⟨⟨Z164,(R (R Z3050 u107 107) u124 124),Z164,Z164⟩,⟨Z937,Z4035,Z937,Z937⟩,Z1620,(R u43 Z2395 43)⟩,⟨⟨(R u42 Z434 42),Z3384,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u6 Z1073 6),Z1799,(R u121 Z2532 121)⟩,⟨⟨Z612,Z3661,Z612,Z612⟩,Z1322,(R u70 Z1944 70),Z2657⟩,⟨⟨Z771,Z3942,Z771,Z771⟩,(R (R Z1478 u94 94) u125 125),Z2276,Z2784⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z976 u148 148),Z4072,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u1 Z1659 1),Z2435⟩,⟨⟨Z495,Z3443,Z495,Z495⟩,(R u7 Z1120 7),Z1833,Z2579⟩,⟨⟨(R u6 Z648 6),Z3756,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1367,(R u7 Z1977 7),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u1 Z806 1),Z3967,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1538,Z2320,(R u56 Z2809 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2849,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z3997,Z878,Z878⟩,Z1565,Z2345⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3293,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z4104,Z1004,Z1004⟩,Z1716,Z2477⟩,⟨⟨Z563,Z3521,Z563,Z563⟩,Z1168,(R Z1876 u5 5),Z2624⟩,⟨⟨(R u7 Z703 7),Z3904,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u90 Z1404 90),(R u56 Z2028 56),Z2736⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R u56 Z2883 56) u64 64) u184 184),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z913,Z4018,Z913,Z913⟩,Z1587,Z2382⟩,⟨⟨(R u1 Z385 1),Z3328,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1051 u69 69),Z4145,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u43 Z1757 43),(R u57 Z2503 57)⟩,⟨⟨Z581,Z3608,Z581,Z581⟩,(R u57 Z1229 57),(R u6 Z1914 6),Z2645⟩,⟨⟨Z745,Z3926,Z745,Z745⟩,Z1439,(R (R (R u42 (R Z2142 u41 41) 42) u58 58) u170 170),Z2759⟩⟩,⟨⟨⟨Z190,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z190,Z190⟩,⟨Z947,Z4041,Z947,Z947⟩,(R Z1634 u94 94),(R u43 Z2401 43)⟩,⟨⟨(R u90 Z453 90),Z3390,(R u90 Z453 90),(R u90 Z453 90)⟩,(R Z1079 u150 150),Z1806,Z2551⟩,⟨⟨Z619,Z3670,Z619,Z619⟩,Z1339,(R u70 Z1950 70),(R u60 Z2661 60)⟩,⟨⟨Z778,Z3950,Z778,Z778⟩,Z1484,(R (R (R Z2299 u41 41) u61 61) u173 173),Z2788⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z981,Z4078,Z981,Z981⟩,(R u65 Z1675 65),Z2450⟩,⟨⟨Z512,Z3470,Z512,Z512⟩,(R u7 Z1127 7),Z1839,(R Z2588 u122 122)⟩,⟨⟨(R Z656 u142 142),Z3774,(R Z656 u142 142),(R Z656 u142 142)⟩,(R Z1372 u89 89),(R u71 Z1993 71),Z2703⟩,⟨⟨(R u65 Z824 65),Z3975,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1543,(R Z2327 u125 125),(R u56 Z2813 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2855 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u90 Z886 90),Z4001,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1570,Z2357⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3311 u120 120) u124 124),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1025 u5 5),Z4108,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1731,Z2483⟩,⟨⟨Z567,Z3550,Z567,Z567⟩,(R u56 Z1176 56),Z1883,Z2628⟩,⟨⟨(R u71 Z714 71),Z3910,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u90 Z1412 90),Z2042,Z2745⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z924,Z4024,Z924,Z924⟩,Z1598,Z2386⟩,⟨⟨(R u65 Z403 65),Z3359,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1056 u69 69),Z4151,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1773,(R u121 Z2516 121)⟩,⟨⟨Z596,Z3632,Z596,Z596⟩,(R u57 Z1235 57),(R u6 Z1921 6),(R u60 Z2649 60)⟩,⟨⟨Z752,Z3930,Z752,Z752⟩,(R (R Z1450 u61 61) u157 157),(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59) u171 171),(R u56 Z2764 56)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3198,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z951,Z4047,Z951,Z951⟩,Z1638,Z2412⟩,⟨⟨Z477,Z3417,Z477,Z477⟩,(R u70 Z1095 70),(R (R Z1823 u44 44) u164 164),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z628 u69 69),Z3696,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1962 7),(R u56 Z2666 56)⟩,⟨⟨Z787,Z3954,Z787,Z787⟩,Z1496,Z2304,(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3245,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z990,Z4084,Z990,Z990⟩,(R u65 Z1682 65),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z527,Z3488,Z527,Z527⟩,(R u71 Z1139 71),Z1846,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3823,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1381,(R u71 Z2000 71),Z2713⟩,⟨⟨(R u65 Z837 65),Z3979,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1547,Z2331,Z2818⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u56 Z2863 56),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z899,Z4005,Z899,Z899⟩,Z1575,Z2365⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3317,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1034,Z4133,Z1034,Z1034⟩,(R Z1744 u106 106),Z2487⟩,⟨⟨Z573,Z3581,Z573,Z573⟩,Z1190,Z1890,Z2633⟩,⟨⟨(R u71 Z723 71),Z3914,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1426 u124 124),(R Z2062 u120 120),(R Z2751 u125 125)⟩⟩,⟨⟨⟨Z141,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),Z141,Z141⟩,⟨Z929,Z4030,Z929,Z929⟩,(R (R Z1611 u64 64) u160 160),Z2390⟩,⟨⟨(R Z417 u89 89),Z3376,(R Z417 u89 89),(R Z417 u89 89)⟩,⟨(R u6 Z1065 6),Z4157,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1794 u107 107),(R u121 Z2525 121)⟩,⟨⟨(R Z604 u5 5),Z3642,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R (R u90 (R Z1318 u89 89) 90) u94 94) u122 122),(R u70 Z1935 70),(R u56 Z2653 56)⟩,⟨⟨Z761,Z3938,Z761,Z761⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2270 u106 106) u107 107) u124 124),(R u56 Z2768 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3208 u94 94) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z963,Z4068,Z963,Z963⟩,(R u1 Z1647 1),Z2424⟩,⟨⟨(R u43 Z484 43),Z3425,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1110,Z1827,Z2570⟩,⟨⟨(R u6 Z641 6),Z3746,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1355,(R u7 Z1971 7),Z2683⟩,⟨⟨(R u1 Z795 1),Z3963,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1534,Z2311,(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3255,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z995,Z4090,Z995,Z995⟩,(R u42 Z1695 42),Z2465⟩,⟨⟨Z532,Z3496,Z532,Z532⟩,(R u71 Z1148 71),Z1850,Z2610⟩,⟨⟨Z686,Z3868,Z686,Z686⟩,(R u60 Z1385 60),Z2005,(R Z2723 u181 181)⟩,⟨⟨Z852,Z3985,Z852,Z852⟩,Z1553,(R u42 Z2335 42),Z2823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438095 ok2438095)
