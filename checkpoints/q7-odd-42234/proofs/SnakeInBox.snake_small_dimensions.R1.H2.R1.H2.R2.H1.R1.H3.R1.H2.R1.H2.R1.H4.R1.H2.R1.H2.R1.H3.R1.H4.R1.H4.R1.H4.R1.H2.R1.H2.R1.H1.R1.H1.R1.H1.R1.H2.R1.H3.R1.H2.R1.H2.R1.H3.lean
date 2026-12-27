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
private def s2388270 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 126456722931776) (lf 286739) (lf 286739)) (lf 4094009381) (lf 7449731143) (lf 60480388137040)) (node (lf 1695919) (lf 3825655833) (lf 6510321741) (lf 3293455)) (node (lf 14631026843) (lf 292768064666533920) (lf 9445746397716005191840) (lf 1105925)) (node (lf 2617548835) (lf 468418346611163204) (lf 7181262891) (lf 12885426193))) (node (node (node (lf 73735) (lf 139652607492186) (lf 73735) (lf 73735)) (lf 4228259887) (lf 6510223439) (lf 140754468700348)) (node (lf 1677893651) (lf 32989308600346) (lf 1008927827197264028) (lf 3277089)) (node (lf 10805813397) (lf 9445602264933595545760) (lf 486445941139210276) (lf 13422862408)) (node (lf 30239724216359) (lf 7969930299079227113608) (lf 8389501029) (lf 17046683665))) (node (node (lf 7379454313395251101828) (lf 16040583343) (lf 6174572564) (lf 1153061708313116862)) (node (lf 10604437638) (lf 139101174472861) (lf 6376087583) (lf 3277117)) (node (lf 6375858207) (lf 4899512387) (lf 130857454854342) (lf 1105937)) (node (lf 3837174995301750308872) (lf 129207314800843) (lf 1067481769849749676) (lf 105564391079976))) (node (node (lf 918828892453732484) (lf 1548453) (lf 122610245001371) (lf 3293443)) (node (lf 7969714099905612644488) (lf 69823216705583) (lf 1144037465621381278) (lf 3342673)) (node (lf 35736342732825) (lf 4899528771) (lf 860201) (lf 15435874311)) (node (lf 1400875) (lf 14832738507) (lf 110621361574202983892762670) (lf 15704342582)))) (node (node (node (node (lf 1597575) (lf 119860189937736) (lf 1597575) (lf 1597575)) (lf 11611234469) (lf 14966989007) (lf 59380607877168)) (node (lf 270353) (lf 3825541145) (lf 68725987057693) (lf 3227925)) (node (lf 4093878299) (lf 106115691421881) (lf 843877) (lf 1089553)) (node (lf 352291) (lf 119310502125765) (lf 130857723322538) (lf 14630469649))) (node (node (node (lf 1122439) (lf 138553498501216) (lf 1122439) (lf 1122439)) (lf 4228243495) (lf 6510223433) (lf 8523726942)) (node (lf 10537345173) (lf 35738222026781) (lf 1826911) (lf 3227941)) (node (lf 14832607389) (lf 1597507) (lf 129757943210180) (lf 15033475168)) (node (lf 56628540137507) (lf 8560262142083443753096) (lf 8389500973) (lf 10201022488))) (node (node (lf 368669) (lf 4362477615) (lf 573462) (lf 141304358772929)) (node (lf 18143619768329) (lf 35738356244535) (lf 8523603999) (lf 3195205)) (node (lf 14966595743) (lf 6778593349) (lf 130857387475110) (lf 442375)) (node (lf 128105521160359) (lf 1679437) (lf 7449960551) (lf 125355600674856))) (node (node (lf 385055) (lf 103366442385556) (lf 120960977551514) (lf 3211529)) (node (lf 7969822190145161560200) (lf 96111964126363120197550110) (lf 53332689952801) (lf 3162463)) (node (lf 87045020344130017658339344) (lf 6912860231) (lf 128108608659625) (lf 16912449543)) (node (lf 10994736874783114616866) (lf 15906513101) (lf 140203773485263) (lf 13422362682)))) (node (node (node (node (lf 172037) (lf 128656283091016) (lf 172037) (lf 172037)) (lf 15906250925) (lf 16040714443) (lf 8389492796)) (node (lf 1319057) (lf 12416524441) (lf 123709890977997) (lf 3326231)) (node (lf 6241394717) (lf 141300197744825) (lf 876647) (lf 11274616837)) (node (lf 10773096719422698307588) (lf 128106595147913) (lf 1941613) (lf 15301640209))) (node (node (node (lf 1122313) (lf 138553766936676) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 123709085556937) (lf 69826371108926)) (node (lf 1677910035) (lf 68723839311917) (lf 53332690034719) (lf 3227943)) (node (lf 2214846487) (lf 5033746499) (lf 1892455) (lf 15436128358)) (node (lf 88859811120685952352403462) (lf 12175256455500821782594) (lf 130307900350669) (lf 123155503644696))) (node (node (lf 1417361) (lf 91880723694654925561987088) (lf 15034163352) (lf 141304291655872)) (node (lf 252219172996677640) (lf 35738356211759) (lf 123710025195679) (lf 3211591)) (node (lf 12819095703) (lf 125907571876035) (lf 7047274537) (lf 12885426183)) (node (lf 128105521160357) (lf 5436448837) (lf 8523735143) (lf 139649252048936))) (node (node (lf 1302673) (lf 30790016876566) (lf 53332555817037) (lf 3244301)) (node (lf 32437673615379) (lf 139650863194286) (lf 53332622835744) (lf 3309923)) (node (lf 106113677910169) (lf 127007486189767) (lf 128108541542568) (lf 10200743953)) (node (lf 1417261) (lf 8707854109071898132676) (lf 1076488969238724782) (lf 15435874362)))) (node (node (node (node (lf 1220741) (lf 125358956118106) (lf 1220741) (lf 1220741)) (lf 8707709976289488486564) (lf 8781650092566125297862) (lf 141304224653501)) (node (lf 1812111379) (lf 33539064422427) (lf 139103053766813) (lf 3277083)) (node (lf 10805813403) (lf 141300197728433) (lf 876579) (lf 475141)) (node (lf 15369347237) (lf 128106595131529) (lf 7315742765) (lf 15704342545))) (node (node (node (lf 79791760605864921497911300) (lf 139653412798566) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819226795) (lf 753732) (lf 140203773386943)) (node (lf 3691175955) (lf 12953559213) (lf 69825498701903) (lf 3260715)) (node (lf 4228112411) (lf 13624713411) (lf 495453140528185382) (lf 16912523388)) (node (lf 1384489) (lf 120410282221763) (lf 139104127590605) (lf 138548666662936))) (node (node (lf 1679493) (lf 797232803100295312) (lf 51683221266458) (lf 3195139)) (node (lf 101715631349909) (lf 69823350956063) (lf 140202699612319) (lf 3195211)) (node (lf 1318945) (lf 1026930679425286276) (lf 7047258185) (lf 15033171975)) (node (lf 8560081976655523119240) (lf 7315497029) (lf 8523735087) (lf 14630469686))) (node (node (lf 1433735) (lf 35737953558569) (lf 8389369947) (lf 3162383)) (node (lf 10404368998033204142098) (lf 1581121) (lf 141302345474265) (lf 3342703)) (node (lf 123705863938201) (lf 1035941177349128326) (lf 7449976939) (lf 442385)) (node (lf 7315234859) (lf 7449747535) (lf 7449976881) (lf 109964048269376))))) (node (node (node (node (node (lf 548883) (lf 128655746220096) (lf 548883) (lf 548883)) (lf 7315234853) (lf 7449862223) (lf 60480388137008)) (node (lf 927837191354318982) (lf 35737953443865) (lf 8389402717) (lf 3326223)) (node (lf 1286173) (lf 292768064666468384) (lf 9445746397716005126304) (lf 1089543)) (node (lf 2885984291) (lf 468414498119122952) (lf 495455339819909162) (lf 12886089792))) (node (node (node (lf 188423) (lf 125359358771296) (lf 188423) (lf 188423)) (lf 7449485359) (lf 53331750395977) (lf 139104060407996)) (node (lf 1946329107) (lf 34088820228122) (lf 1135030266232520860) (lf 3326241)) (node (lf 14832378013) (lf 9445602264933595480224) (lf 130307766132933) (lf 14630469637)) (node (lf 56628003282983) (lf 8560226109437932765320) (lf 7315693645) (lf 17046839422))) (node (node (lf 237585) (lf 8781505959783715651750) (lf 6375923735) (lf 140203706269886)) (node (lf 1253401) (lf 16980091053) (lf 69825364451407) (lf 3211583)) (node (lf 10805829787) (lf 5167947843) (lf 130857454854310) (lf 1187975)) (node (lf 97318121824421) (lf 129207314768067) (lf 1135037413930401964) (lf 109962437656616))) (node (node (lf 253969) (lf 1548437) (lf 122060556427466) (lf 3326211)) (node (lf 7969822190145161576596) (lf 69823216705567) (lf 1843297) (lf 3178845)) (node (lf 53328528777241) (lf 5302198343) (lf 7047028777) (lf 15436144742)) (node (lf 58827831877675) (lf 15906480331) (lf 140203773485287) (lf 16912449590)))) (node (node (node (node (lf 13020217476) (lf 123158724870216) (lf 13020217476) (lf 13020217476)) (lf 12684992683) (lf 16040730831) (lf 2072701)) (node (lf 401425) (lf 11511056563710617518104) (lf 8389369933) (lf 3277077)) (node (lf 6241361947) (lf 106115691421857) (lf 876645) (lf 1187973)) (node (lf 1351717) (lf 128106595147973) (lf 1071986469458493610) (lf 14630920282))) (node (node (node (lf 1237127) (lf 139653010145376) (lf 1237127) (lf 1237127)) (lf 7449468967) (lf 101553310987325458780586000) (lf 8523726910)) (node (lf 85772108734596) (lf 68723839311931) (lf 6510338139) (lf 3326245)) (node (lf 8117414157133615939732) (lf 4765294659) (lf 129757943210148) (lf 15301640197)) (node (lf 56628540203047) (lf 1663051) (lf 68726792429645) (lf 105563317338136))) (node (node (lf 630829) (lf 3288703017) (lf 6308806678) (lf 141304224555201)) (node (lf 18143619751945) (lf 35738356244527) (lf 105785658228184424664121374) (lf 3227973)) (node (lf 10671579287) (lf 6778626117) (lf 1908841) (lf 1105974)) (node (lf 128104447402121) (lf 5167996997) (lf 8523735147) (lf 126455112319016))) (node (node (lf 647199) (lf 34638307581975) (lf 122060489179290) (lf 3227913)) (node (lf 1269787) (lf 140200686117039) (lf 53332555735073) (lf 3318163)) (node (lf 87046200935750735069642768) (lf 98531217785703672605851654) (lf 128108608430249) (lf 16912539772)) (node (lf 129204361732267) (lf 14832738501) (lf 140203773485231) (lf 14630469690)))) (node (node (node (node (lf 303109) (lf 138551887888456) (lf 303109) (lf 303109)) (lf 12684992677) (lf 14966972615) (lf 8389361724)) (node (lf 1450129) (lf 106115288604825) (lf 139103322218715) (lf 3162395)) (node (lf 4093878293) (lf 141300197744817) (lf 843843) (lf 11275378728)) (node (lf 11611218085) (lf 128107132035269) (lf 7315742821) (lf 15302008932))) (node (node (node (lf 40134926082057) (lf 139653278580836) (lf 40134926082057) (lf 40134926082057)) (lf 12819243183) (lf 941365585509941392) (lf 141304358887647)) (node (lf 30238650343447) (lf 68723839311901) (lf 6510338127) (lf 3309863)) (node (lf 4228128799) (lf 581699) (lf 7449927719) (lf 15704342533)) (node (lf 127005338443943) (lf 12175328513094859710530) (lf 130307900350637) (lf 125354526933016))) (node (node (lf 1679505) (lf 106114751783085) (lf 14564262040) (lf 141304157438144)) (node (lf 119307280507029) (lf 35738356211743) (lf 140202833862863) (lf 3227975)) (node (lf 14966579351) (lf 125907840311491) (lf 7047274569) (lf 12886007872)) (node (lf 128104447385737) (lf 6241787981) (lf 7449927759) (lf 475190))) (node (node (lf 1433745) (lf 279253966913847318) (lf 68725987057755) (lf 3260685)) (node (lf 50031738740763) (lf 139650863194270) (lf 53332488618016) (lf 3342691)) (node (lf 123705863954585) (lf 127007486173379) (lf 128108541313192) (lf 10201735192)) (node (lf 3288703019) (lf 1695823) (lf 1144045712696787118) (lf 15704342586)))) (node (node (node (node (lf 1351813) (lf 126458467762266) (lf 1351813) (lf 1351813)) (lf 1433647) (lf 1712209) (lf 141304224522429)) (node (lf 1812127763) (lf 279256166205571098) (lf 139103322218701) (lf 3178785)) (node (lf 10537361557) (lf 141300197728417) (lf 13060772241828668260386) (lf 1089594)) (node (lf 1026915284316102788) (lf 128107668971721) (lf 68726792478821) (lf 15704662122))) (node (node (node (lf 110512261243017) (lf 138554169589866) (lf 110512261243017) (lf 110512261243017)) (lf 16040452267) (lf 753684) (lf 140754603065566)) (node (lf 3691241495) (lf 12953559197) (lf 69825498701855) (lf 3309867)) (node (lf 6375596059) (lf 13624729795) (lf 131407277777095) (lf 17046683653)) (node (lf 3837174995301750325284) (lf 129207314784459) (lf 139104127590573) (lf 139648178307096))) (node (node (lf 1417373) (lf 864788446912544912) (lf 50583642390554) (lf 3219847)) (node (lf 119307817394325) (lf 34638576148527) (lf 1144037465621479630) (lf 3342667)) (node (lf 35736342749209) (lf 1026932878448541828) (lf 7047258185) (lf 15033491552)) (node (lf 8560118005452542083208) (lf 7315628109) (lf 69826438324327) (lf 15033172022))) (node (node (lf 1695879) (lf 35737953558553) (lf 6241869853) (lf 3211535)) (node (lf 10404369013426501156891) (lf 35738356260913) (lf 141302345474257) (lf 3252619)) (node (lf 123708011454621) (lf 1646665) (lf 7315742763) (lf 1187894)) (node (lf 3288703013) (lf 5302214727) (lf 7449944113) (lf 119859653066816))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138551351017536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315365933) (lf 14027448523) (lf 60480387940400)) (node (lf 1187857) (lf 4362543145) (lf 6510321693) (lf 3178773)) (node (lf 2214830107) (lf 292768064398032928) (lf 9445746397715736690848) (lf 1106053)) (node (lf 2886000675) (lf 468418346611163144) (lf 131407546245323) (lf 13422362641))) (node (node (node (lf 319495) (lf 126458870415456) (lf 319495) (lf 319495)) (lf 4228243499) (lf 5436448841) (lf 2089087)) (node (lf 1946361877) (lf 1548349) (lf 1135028616763637916) (lf 3178789)) (node (lf 12684861589) (lf 9445602264933327044768) (lf 130307766132901) (lf 14630821978)) (node (lf 56628540153895) (lf 8560262138234951729288) (lf 7315693613) (lf 92369177608216))) (node (node (lf 368657) (lf 1450033) (lf 770118) (lf 141304359002337)) (node (lf 18143619768341) (lf 16980091037) (lf 69825364451359) (lf 3350935)) (node (lf 10805829783) (lf 6778560579) (lf 1071984270166769830) (lf 10201653272)) (node (lf 128104447402149) (lf 981897982156300482) (lf 1135037413527748780) (lf 119858042454056))) (node (node (lf 385041) (lf 1351829) (lf 122060556427418) (lf 3350935)) (node (lf 7969822186296669536392) (lf 69823216672815) (lf 53332690051153) (lf 3195229)) (node (lf 53330676293661) (lf 6912811079) (lf 7047028777) (lf 15704342535)) (node (lf 58827831894059) (lf 14027432133) (lf 131407411994831) (lf 17046683702)))) (node (node (node (node (lf 1089541) (lf 125357748158536) (lf 1089541) (lf 1089541)) (lf 15906218155) (lf 13893198023) (lf 68726792364093)) (node (lf 663569) (lf 12953526441) (lf 8389369885) (lf 3326229)) (node (lf 2214830101) (lf 141300197744829) (lf 827459) (lf 10200743941)) (node (lf 55528088969251) (lf 128107132035271) (lf 129758144315562) (lf 15033171985))) (node (node (node (lf 1368199) (lf 126459138850916) (lf 1368199) (lf 1368199)) (lf 7449600047) (lf 114912858317001) (lf 8523595838)) (node (lf 1237015) (lf 68723570860077) (lf 53332690034767) (lf 3162407)) (node (lf 1302559) (lf 5033730115) (lf 127558718357668) (lf 15301910628)) (node (lf 88858040197222780681601030) (lf 58829979623499) (lf 68726792429613) (lf 109961363914776))) (node (node (lf 9887797121271134814212) (lf 4362477613) (lf 123709622395033) (lf 141304291885280)) (node (lf 252219172996694036) (lf 35738356244511) (lf 123710025195727) (lf 3342661)) (node (lf 12819095707) (lf 97926681079912863791333380) (lf 860263) (lf 475143)) (node (lf 97318121808009) (lf 6241755211) (lf 7449960527) (lf 128654135607336))) (node (node (lf 647215) (lf 34088619008038) (lf 1810525) (lf 3178765)) (node (lf 32437539397651) (lf 140200686117023) (lf 53332622934096) (lf 3342687)) (node (lf 87046201075363972919820304) (lf 113812943986883) (lf 128108474212521) (lf 17046683655)) (node (lf 11678351531) (lf 15906480325) (lf 140203773452495) (lf 15033172026)))) (node (node (node (node (lf 565253) (lf 139651399532616) (lf 565253) (lf 565253)) (lf 15906218149) (lf 16040714439) (lf 68726725247036)) (node (lf 1712273) (lf 34638710399019) (lf 123709890977949) (lf 3195163)) (node (lf 6241361941) (lf 141300197744801) (lf 843811) (lf 442373)) (node (lf 125905692598437) (lf 114912455598217) (lf 8389501035) (lf 15435874321))) (node (node (node (lf 79790579942186610048679940) (lf 128658296356966) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040468655) (lf 1008921229322190992) (lf 141304358887615)) (node (lf 2080579607) (lf 11658630518499585654812) (lf 8523620447) (lf 3162411)) (node (lf 6375612447) (lf 614467) (lf 6912794663) (lf 15704563818)) (node (lf 95668787273862) (lf 120410416455883) (lf 139104127639757) (lf 126454038577176))) (node (node (lf 1286277) (lf 106114751783081) (lf 1794139) (lf 3162371)) (node (lf 119307817394327) (lf 69823350956087) (lf 140202833862815) (lf 3342663)) (node (lf 14966841503) (lf 125907840344261) (lf 7047274537) (lf 13422878792)) (node (lf 6789194545579406164104) (lf 7315529805) (lf 7449927727) (lf 12885426230))) (node (node (lf 1695889) (lf 34088551759894) (lf 53332555816989) (lf 3293453)) (node (lf 50031738707987) (lf 1144019871287591070) (lf 123710025212121) (lf 3162479)) (node (lf 123708011454623) (lf 927851487757353094) (lf 128108407095464) (lf 11274616849)) (node (lf 3020251173) (lf 5436465223) (lf 1144045712428351662) (lf 16912449594)))) (node (node (node (node (lf 1613957) (lf 128657491050586) (lf 1613957) (lf 1613957)) (lf 3288719403) (lf 53331750412361) (lf 140754468831452)) (node (lf 14295127719955) (lf 34088887476266) (lf 139103322218653) (lf 3211553)) (node (lf 12684861595) (lf 7121298999747529801888) (lf 1876069) (lf 12885426181)) (node (lf 1368103) (lf 128107132035209) (lf 68726792478797) (lf 16912449553))) (node (node (node (lf 6198790635083801870468) (lf 139653681234026) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819226791) (lf 557076) (lf 140754603065534)) (node (lf 84022336846697872777953286) (lf 16980123837) (lf 6376087631) (lf 3211569)) (node (lf 4228112407) (lf 111063963566275) (lf 131407277777063) (lf 17046741118)) (node (lf 3837174991453258285064) (lf 120410416439491) (lf 1135037413930598604) (lf 11274731560))) (node (node (lf 1679517) (lf 1548473) (lf 51683154018330) (lf 3227907)) (node (lf 119307280490633) (lf 34638576148511) (lf 1008928926708908190) (lf 3178833)) (node (lf 53328528793625) (lf 1026932878649892996) (lf 7047258153) (lf 15301640199)) (node (lf 8560118009301034123400) (lf 14027432139) (lf 69826438291535) (lf 15301640246))) (node (node (lf 1433759) (lf 4362543159) (lf 68725718605901) (lf 3244303)) (node (lf 120407194837147) (lf 35738356260897) (lf 9445746397716005191888) (lf 3187075)) (node (lf 123708011454617) (lf 44535120453701) (lf 7449960523) (lf 475153)) (node (lf 4094042157) (lf 6375989323) (lf 7315726417) (lf 123158187999296))))) (node (node (node (node (node (lf 1597573) (lf 139650862661696) (lf 1597573) (lf 1597573)) (lf 3984766962290204688420) (lf 14027448519) (lf 60480119504944)) (node (lf 139273) (lf 4362543129) (lf 68725987057741) (lf 3195157)) (node (lf 1946378261) (lf 292766964886405152) (lf 9445746396616225063072) (lf 1187845)) (node (lf 319523) (lf 468418346611146760) (lf 130857723322570) (lf 13422960712))) (node (node (node (lf 581639) (lf 128657893703776) (lf 581639) (lf 581639)) (lf 7449468971) (lf 6510223437) (lf 69826438225983)) (node (lf 10182728842672787832836) (lf 35738222026797) (lf 1135030266232406172) (lf 3195173)) (node (lf 14832345237) (lf 9445602263833815416992) (lf 128108474179749) (lf 15033171973)) (node (lf 30239724199971) (lf 8560262142083443769480) (lf 8389501005) (lf 10200989720))) (node (node (lf 630801) (lf 3288719401) (lf 770070) (lf 141304359002305)) (node (lf 13745439023113) (lf 1564735) (lf 8523604047) (lf 3178821)) (node (lf 12819112095) (lf 5167980613) (lf 127558852591782) (lf 11275395112)) (node (lf 128104984289447) (lf 1053955576194228418) (lf 1957999) (lf 123156577386536))) (node (node (lf 647185) (lf 12684927125) (lf 999920078253801626) (lf 3178761)) (node (lf 7969822190145161576584) (lf 69823216672799) (lf 53332690051105) (lf 3342685)) (node (lf 53330676293657) (lf 6912794691) (lf 128108608659657) (lf 15704580202)) (node (lf 58827831861283) (lf 14832771277) (lf 131407411994799) (lf 12885426234)))) (node (node (node (node (lf 73733) (lf 126457259802696) (lf 73733) (lf 73733)) (lf 11879686309) (lf 14966972619) (lf 8389492828)) (node (lf 1187977) (lf 12953526425) (lf 105181121531399715726917660) (lf 3277079)) (node (lf 4093911069) (lf 106115691389089) (lf 827427) (lf 10201636888)) (node (lf 55528357437477) (lf 128107668906183) (lf 130857655943338) (lf 15033573472))) (node (node (node (lf 1630343) (lf 128658162139236) (lf 1630343) (lf 1630343)) (lf 11879702699) (lf 123709085573321) (lf 69826371108926)) (node (lf 30238247673875) (lf 68723570860061) (lf 69825498701915) (lf 3211559)) (node (lf 2214846491) (lf 565315) (lf 129757741613220) (lf 15435874309)) (node (lf 88859811084653856798556166) (lf 58829979607107) (lf 139104127639781) (lf 119856968712216))) (node (node (lf 1286289) (lf 4362477609) (lf 15034163400) (lf 141304291885248)) (node (lf 252219172996694024) (lf 69823350956091) (lf 140202833862875) (lf 3162439)) (node (lf 14966579355) (lf 112713432342723) (lf 7047274569) (lf 1105978)) (node (lf 128104984289445) (lf 7315497035) (lf 7449960495) (lf 138549740404776))) (node (node (lf 9961593105864873607174) (lf 34088619008022) (lf 6510321755) (lf 3195149)) (node (lf 50031738724379) (lf 105565935485086) (lf 53332622934048) (lf 3228003)) (node (lf 106113677910173) (lf 127007083520195) (lf 128108541542600) (lf 17046757502)) (node (lf 15704883371) (lf 15906611405) (lf 140203773452463) (lf 15301640250)))) (node (node (node (node (lf 1122437) (lf 123159932829786) (lf 1122437) (lf 1122437)) (lf 15906349229) (lf 16040845519) (lf 141304224653533)) (node (lf 1543675923) (lf 34638710399003) (lf 139103053766861) (lf 3244315)) (node (lf 6241624093) (lf 106115557105825) (lf 876611) (lf 1089590)) (node (lf 15369314469) (lf 128107668906181) (lf 7315742797) (lf 15436226662))) (node (node (node (lf 79791760533807327459983364) (lf 138553901154406) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11745452199) (lf 6241689621) (lf 141304358756543)) (node (lf 3691192343) (lf 11658900734477227884572) (lf 6510338079) (lf 3195179)) (node (lf 2080595991) (lf 13356277955) (lf 61029808136231) (lf 16912449541)) (node (lf 126455515504774) (lf 129206509478091) (lf 139104127639725) (lf 128653061865496))) (node (node (lf 1417349) (lf 106114751766697) (lf 51683221266506) (lf 3187075)) (node (lf 88520954912905) (lf 69823350956079) (lf 140202699612367) (lf 3162443)) (node (lf 8191210140627843104918) (lf 918844288368394372) (lf 860261) (lf 14630838362)) (node (lf 8560118009301034123428) (lf 6241755205) (lf 8523735119) (lf 13422362678))) (node (node (lf 1302663) (lf 1515577) (lf 6241869901) (lf 3326221)) (node (lf 10404224882845128286226) (lf 139650795946142) (lf 141302345490649) (lf 3285391)) (node (lf 106113677893785) (lf 1035941177416278150) (lf 1925227) (lf 11275477032)) (node (lf 4094009387) (lf 6376005711) (lf 7449976913) (lf 17046683706)))) (node (node (node (node (lf 1105927) (lf 138553095848026) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 5436465225) (lf 140754468831420)) (node (lf 1220629) (lf 34088887476250) (lf 1135030266232520908) (lf 3244321)) (node (lf 14832345243) (lf 9445602264933595545776) (lf 7315693637) (lf 12885991488)) (node (lf 30239321546787) (lf 8560262142083443769540) (lf 68726792478765) (lf 16912621692))) (node (node (node (lf 7379382255801213173892) (lf 139654889193596) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452263) (lf 6174572564) (lf 140754602934462)) (node (lf 10201784454) (lf 139101174472877) (lf 8523604059) (lf 3309881)) (node (lf 6375596055) (lf 1613893) (lf 131407143297191) (lf 1187847)) (node (lf 3837174995301750325256) (lf 129206509461699) (lf 1135037413930598572) (lf 11274764328))) (node (node (lf 1679533) (lf 1515685) (lf 122610379350219) (lf 3260675)) (node (lf 6789122479188201341064) (lf 69823216705591) (lf 1144037465621479582) (lf 3211601)) (node (lf 53330676293663) (lf 1630279) (lf 860233) (lf 15301927012)) (node (lf 8560118009301034107016) (lf 13758980293) (lf 69826438291503) (lf 15435874358))) (node (node (lf 1695903) (lf 3825655849) (lf 68725718605853) (lf 3260687)) (node (lf 10604478619) (lf 292768064666533936) (lf 8302034753247350751392) (lf 3219847)) (node (lf 8265006124671624773776) (lf 44535120453641) (lf 7449960491) (lf 1187898)) (node (lf 7315267629) (lf 6375989319) (lf 7315529777) (lf 125357211287616))))))
set_option maxRecDepth 524288 in
private def p2388270 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1274030499f896613c44cec3f50889153e21485c90a9e1654300499b8fe60aac401487990f2266600e852c932f0af41774995859209b24c9c349101122d601688b49323142428588348cf31bf433c498f86720f1a4c6c6d10f3e1e4c4c4c46d12991bd637e86f48da31e4c4c4830909260254047846d08721b4419f83490ee611443c383a113170d7c2248987816e1dea368c7970612124c3c7846d08720d241a2843b0da212d44c587a2930b0d7c4c246d181861cfc3838445088e13b4277809707ea04341b589870da1262e27a807300a2240c2f1863b0c2e25ea4c4c5090f251a3e03780bd0cfe1bdc34749878dfe1a1c0534985815a11224c1c5911303093c3044957812a023c1af836512ad25fe06484f28e871c2c3a1800a92fb178c31d497b83da16224bcc1970a5d256e16f895b05921e8c3238782809f01c402780fe92ef171c300497585260c724b5c31d058e18aa49bc5c90f350c2627a80950122013c029846d0f160c2425084a50a0a25ac30b893692e700cc0de4945851a251249bc7a3097e24da4b8c4ab088925be1b2896d88520e024b5c6450a09259e255894092c712bc314491f832e15a4296487f859e18aa33ec529129214ba27cc5e312050c2648f84f909ea013c029846d061212943bd878b097e1e8c26084bd10fe10ec21c89630f2e18ec31f85c70bc60b1c13780b70cfa1dcc2af844d0f0d19f63cd833f0e7e021438380b7012e1dcc226878706920d043c9826d0a32001432e86fb0cfa01bc10f81a10c061ddc2c885690a51258e43f854d12c60b1c32085c712ce110c4b4c26b0a71259e39f80850e0e11241b283670f0e11343b980a1109a09c24b1c26f0e7e021438380b70ee611343c3834112c52596137896390de09b233dc67d00dd15f61b2844886131e2c39f808508da0c243d184570c5218b42228447045a100409e833100de19ec37f86d908720f2c2be83b292c321fc3bd4309923e13e427a8091011e11b42228447015a258421d8439013e0cfc49f844d01be1e1c1a4855f06ca0df43c987970c7618fc2e386070c02164430f8529061215a43c1824f0eed258602780530949257e255893092bb0b7c316495b8126024416382c9064a1e0a4acc4ab088d255e1d0878692ab11b43074953867e10e24a8c46d0c25253e0cb8792921b2434137494d8b42183a4a5c2c70c06171c31e4949832e15ca17ec2fd09dd251e19f83a0928b065c0ef4885910a01ba4a1c5d10c51250621484ec926f115c31483ab0afa171c2c3879a90ff024c048827710fd21c63c188c70ef513d6038807509ea137422f84a908da1d0c385800b10e2111227ac4a908da024404784f5126e10ec04f80e1127f1dcc498877a927b059c277493b834a24e612781be926f02b449ac4a9088d24ce0568446926302dc223492f849e180a496c349087124ae2e586289253171c31d4927867e10f2492c2a50c45248e140877a924311bc21d491f80a6013c250491d8926188248dc46d087522ee1a488ba923310a430049178852182248ac0b71221244e2c8862292230b24137490f8e7e1c1c04280a1014a2172486c0b70ee5242e00286af0cb31bfc32c490982ca2186430806e920f0d7c2244905816e1122481c50b0f3524062ed88cc91ff057c169830490ff09f443f878291fb12d431448fb8ad61502336c66d009923e63c786578906183a32ac6570ca923de1b2844491eb166c30748f38b22183a478c5950c1d1b5e37e86d691df0ce41ef835a91370b0444d48eb91d623b624d85b90c3923ae450861d0c3e127444d48e990e60f121f5c3eb06ad239e1f5835a91cb23942dc85bb10c60184160862091cb187430f82bf10c5238e01980d090c7126443148e1852605f407348df86e2150246ec3510a59236e2e3862a91b3164429448d78b8e18a246ac19d0a91234e25584ee91a30d7c2a448cf85be22b2466c2d50c55232e2c88604919312d4463c2d50c5923160cb81da8d071a0c39748c3859e18b2459c3f711651ba637e86e891830054007855f11751a0e284872a8ccb01bc3328682917f10a427848bd8956116245dc429070d17762ee8628917317b431d48b78bbe18aa45ac23d010522ce1fc86288d271bf434948b1895218b2457c62d080618aa34ac6ff0d2922b625a862c91570b1c31648a9857a1882453c5d70c51229625f862c91470aac30948a18b76018244fc015002210f244ec4af0c59226e15f80609133191430f48978ba218aa44ac56d11271684395489188e6184a447c2290c551ac637d86b0911b191c30e488b8b5e187a444c35f0889221e009800f0381221633e86d38df61b4a441c4bd06d21112440c5670a8d21fe15e832690fb191c15e861e8d731a6437b86b890f70fac030487387c221ca43cc52d0a560fb41ab4877882a09040414875888e1ec405b87da90e70f8c30e487188720d7c19f833c90df02ec05c884c90db1724300486b813e10ea434c18b0a5d219e05b826e90cb06941364863892e0182430c67b0cdf013432dc65b0cdd195632a800490bf0f0c2c6485d800a013432a86fd0cd9216e33c86fd0db921662db85b500c1215e1e0885589ae118a429c2df0c5521461a4880a909f0ef419e484d835206ac425c00500de196437f867a909319ec03748478672161a422c1970a59210e3ea82850f7921062ab854d1059) (q (ReplayFast.packedGroup 6 0x1a8253fc5af0c4529f62d7852e94f707842c44a79811a02242794a77855a18440fc829c942717645094a7585c60b844244a738c5a0b8417186130c1e13b445982ad07aa2182538c167060129be09b809b01f129b601980ce94d704f409980ce94d30504259884894cf025c223441d883a13c22bdc57b03d1299604d844694c715fc0f44a61898e229a2eec4c70bb922ce25c88b2868719e41a1884894bf188430f85bb10c5297633c8849144e10ec05280a1068719b41a1865894b710042224a598a1e143432c4a5788760f5c21e4a558b96209a529c679109219ec32e866d144e0d0a34bc65d026e1a5c07c4a5188da254a527c80705921f92526c4b5088d292e1a4843c9493021c04581c08447088c11581ba86870d0c21c4a4788720cfc29748b3916613b2522c3490a41290e2e888008d7303e435c81e89483172c4174a3f8b96200a51ec6030c02091c4fa4a3b82920c8a51cc009005928de01981be946b16cc2974a3380660e1a518c92b0f350bce310861d05e61192505c2c1092e12645054a2f90b2187a516c515109528ae2e58852945309143034a27890a12043374a258ba2214a211c4810845288e171862c944310a42e58600943f1e543b088608847108c27641b1849e0bfa0c0c1c1037e06040d84a1d8d9e1b1a50dc4291021286616f8864942f0b7c1374a158ac2093c48b4a13848e181a508c2e305c22182507c0f510b92836046808909e1282e42c889b0c3d2826284850b0fe2178c3f94a07895620623c5c78b00121b92502c34d000a1b324fdc9fb01ed27fe284850f13fd0b0630e862105822162501c1691403198c35049ff804e0fec1b580050da927f6240834b087127ee34a884893f327e425a84bf102d27e641584ab1041162e0f5858a93ef102420983a693eb109c21088608f4b1e943de82890f4d1e96140827f0f4927ce1448033038127c64158473104127be040840f13db163c10681ec90df26b443749eb859e0b7c3ea49ad8c5a25744d649e992ba279e49587e09333053c07f48eb907a142c419486f8fce231c3e9476f8dfa1dae28586f08ecf006c4cc4763882e17d426fc07d09c1136e26f807f09b51d7e0cd8268807f023c01f475b8b2a168441747578f5e02dc3ec47558dca11cc380475380ba03fa3a7c01b003209a23a5c02f005a15223a3c587041a17123a2c2c904f20bfa3a0c3c3067908362c3820d0b1d1ce6164827910c91c9632588ea80171c7c005470b8e2e1d1a382c7390e891c0639487408dff1cf438046fd8e6a1bfa37dc7210df91bde38786fa8de71cc437b46f18e5a1bca377c7130de11bae38d86ee8dcb1c9437540838e16020a362c7090dc900a600b8028803f1c0c00f4041801a1b1201fc017008100f600b803c8073005c01f400f810e003a01ac087006900860438038801f00840074035804200d201cc0210071020e382808280130024041400b8ea6002a3a3c74b00151d163b5800a8e831d6c00547018ede002a37fc76700151bf63aa800a8df71d1400546f78ec6002a379c75f00151bc63a3800a8ddf1d3c00546eb8eae002a372c741001501e603c800a80ef01dc005402f805e002a016c02d001500a6014800a803f007c00546c58e02002a03dc07b001500ae015800a809b1b1402640058d8a0012351c6c50d451aae36286aa8d231b14348468d8d8a1a32037c6eb00dd198637586608ce71bdc33946638dee198a32fc6f70cbd19fe37d867e8cbb1bec32e46a98df61aa2344c6fb0d1119ae37d866a8db31bfc37246b78dfe1b6235ac6ff0d6d1a9e37f86a68d0f1bfc34346ad8dfa1ad2340c6fd0d59146e379851a8cff1bbc28d46778de2146a037c68100dd19ce33f806e809b19dc02646718ce20132331c6730099001633180048cc31984002465f8cbe001232ec65d00092136011886e885700944264169811205a20b6c08902d905ae044816a84a3022c12841918026064205ec023017906be01281ae835b00940d641b1804a06c21b5c02706d50d3600a834c806f0234215400f801e00da01ac00f006900e60078038814f004405343eb803a0faa473c01d11cd0de6017837886eb00bc1ba4377805e0dda1acc01d06b101060148040886b025421a4433812a10ca055c019015509660498258807b00a401e403f805200fa43bc02f10ed02fe01580be836b00b40da40c1805603021abc01d06ad096e049825a82ff02440bf41b7805a06da1adc01d06b50d7600e835c8337006c0cd498f87be263a477c01d11dd279601d80e693c7172c31549e185ca18aa4efc4b51255277601d80e893b712fc31449d98b62161c1ef85288cf319e403749d7845a08ac13649d585ce274e25d862c93a312d42784675809a1bac33a49cf897e11124e6c5910a5d272e2ca86108cb3196400249c988da118a4e3c47311e1196e128804d0cb61af2365c6fb0d952716110821f04d91b2637f86c8938700ec06f49b98b4226e24e0c60307f2182246bc8d70a8526fe23684ee937b178c321485b90b601ba4ddc473129926e61528610936f11cc30749b586aa14a24d9c5910c1116fe2c885888b7b16f402f85be8d9f1bf436749b185be0a7a4d7c8530c5626b616787d49357017402d85c085e7118c10b811d10e60182178c2f300fa0bc24d4c3650895269e2448613021e13ba4d2c2e71347132431649a18936) (ReplayFast.packedGroup 6 0x15c0a1c0bb1531015e0a48007137e059418082a90dd501560ce8057002e006c10d81a10356096c38987310ad6076200cc149137e1c5c3b3840f08da006430482ff0b22249200cc055081e11b427182f9000e11bc3728143137e1c24006825d144e0524136819d04de02b43818019002e006c12289c5049e1c4c0ec871b09e2057c0b388490e1e0384222844f06d215ac398471b881e11b44df8709001a0974513814904de1c5c3b38703027e139c424830108060a944898600881f26fc12e814904de02b400c801709e613b40ac813502ce059438780df081e093c1488712881f26fc3b387090e060074006801b0c0e18244eb84030b222124297866f0b461cb212ec149137e093459b82fe8293001c0a4873d0e2e01641638b3f0c7d05260038b308107175c25c862880b312a402c873d0c5a001c59a8059937e1c5c0038057003a006c04185910a5e1cb42c986fd0292187402c85870b1a17ac0f64059800e016458c414996560a94587871f137e001c38b80550032005c02c86450c661ca40a48587081e0f1438d84d9059209740608a7101be1c3a595c717000e016430f86230c66161c58cc40f08be0f12587c87d0e2d26fe38b800704ee2cbc00582bd0e9d020e3b387090e0600345878083058e18e413789bf0e3e2c6458986030c120c1417f83f90262043c59b867915321a6c05b816a963318e44df871f002e006c163826d033a0914127871303aa2cac13749bf8e2e0af458c874e81072c3c00384a90e2e1d9c31e85c70c06180412289c501061ca459c8b3300160af459e862102b226fa599c9c5049a2cca59ecb3d0e2d2ce638b8007167205640b2800b167b0af41914083882e12a400389350e121c0c00684d5010617bc22384450de602ec28a8b02961f12a438b86470c8a1c7c3948b0f1677059459cc48509dd2c3e00387170c8e1c7c587824d166e2cec17f4b37800e0a9c3754b0f800e1d9c38b86470e3e2c4c322872909522ccc276846f161e1b92599c7090e0600342108427153219b405d8af6962709244eb8602961f1c5c322872909521d9c3848703001a136426b80830436111c22280bb13ea18042768401144e212238bc0070e0a1c5c37540cd816e033238bcb3316261ca4587800700aa183c308846d0556002c23c87170dca2cdc39e8649099e18fc23282ed01fd2cce58782770c220a943a74b13961e195a49ac0070e16001c49a827704fa002c3a782a5057a1c145878610926b02e45898729126a2ccc1374935800e09bc1638935166b2cc439e4935926a18fa589cb3504de0b1c22384a9096a2c4a3b3c54b0aae1d9a599c00716661cf43248b3c966b09bc599873d166a001c2418b38967f191c59ec71f16770b243754b35800e09bc599873d166a2ce638286470e3e0b2438d4b35961e183a599cb330e3e2cbc16a80b904dd2cce5998729000e192c3828b0f0c1e184423682a5166a11e43728b39095202e42234b3988ca03ac05c809c966f2c3c307848b0c22045c3848703001a0b7c53b895d159a22bc137866f027e2122587c01d00362c3a599c62509c6193432882bd166609dc3a74b3581421c3c147874e9667001c05c826f16630b7c3754b2f800e09f43854b2d85ca275c3154b2b8522001c594c0b70ded2c9e254886e964b0b541364b19800e18f41638717051e2c6437b4b23833e09b228fc51f08711d9e3b3872c9643097430f4b1f889e039258ec4a708c52c6e0a880de963302dc140826e962f14342878654962b093c0dd4745849e1d12589c63f0e79101e1d2840707512c461a5834510b92c3e2c885a102ff14bc396414382fe050c0a48464961b05642774b0b8bca27b2584c235064905260a4817e960f16cc2d88060960b0694289827101721972581c36706d2212a580c2c3058a018243dc61f0c3a0b0c162887a95ff12a42224afd866e0de257dc1970a552be612785610c0d05861598161060d2bde1378af105a619e255fc6110c1e0acc15883d3157d2bd6013866f07fe2bce0a0884895e309bc114827095df15b401d83a495db00240154aeb811a021c1c387848987130c3144ae9897e207a0c1c18303ea07a2573c36b08912b962ab87c895c716843044ae1884a180256fc47d08fe284256ec24905fd2b6e52c884895b30cec206837495af12743104ad58a02141c2048432958f18a449585d110692a2e545858885830b0424e8ac695a70cfc568c09f08792b3e046808b0c0d2b361708acb8bb218aa450c5b911412b261a38380958b2b14048809509ea141a563c2c1145e0afc4d04ac5812202542824ac3804e008c2244ac18cce003a55fc037009a1b8255ec347157711dc21c45bf8b7e182255ccaad156619b455bc487156b169c3074ab389122ac61578612955f16a41258608955b0ab4555c5a90c212aa61568610954f0d941c04aa589da04d42794aa3884e0f643004aa1908e0d5a54fc5170cb90d861b08444953b142441c4a81844206fa2bdca8102d506260c4857a9537092c2d48602953302344fa433386660daa54bc61708c5101e2038434952b02641514a85950a118a105c20b0b112a4e21384ec95231ab40f44a8988ea2a22500c4ef09da04c40b4842714012a3e2148941022213c2546c4250b2e1802545c1e105392a260778458950f0ecc22e48d1833a2342542c14f08d12a0e0b48a818ce6))) (q (q (ReplayFast.packedGroup 6 0x1dcc073862f164a0d8445382e510952c961be80ad011e024405b877301c2027c48d8b6a8c5f09fc59242e585ca17643174b25833e2c94147878296df1e4c5b4878716de0df25b3cb690f0e0df45b3879316df02b4048808f06922dba5b3c88f0f2e2d9c5b586290b8e2dce222835f0a812d9e5b9879f06fa1cfc042870708da183c309820516ce18b4314813d045a175c2d38849081e19ba5b3cb730f3e0df4236860f0b22110c5b38b75867e14a25b9c07300e201d45b985af0f3624ac25f84b516d61e2c249878e96e70df4294833f015a02440478b6f887a027c07089870ee50df61be8b6e96e303040734b6f80e601c403a844714e229345b5878b0f1e11b44c6849308721e7c5b6c33f11b2183a1bec88f0f2e2db42b487770a962da43c3873f010a01cc038870700ea111c5388449166a29342648b6b0f161e3c236849308721e7c1a3837d0c26183c102840f0cde284c4244b6d931a2dac2234b6996d226345b5844716d202b44c68b6b012a024404789870ee60384568833f11120e825b5c095012212a425a84ff0f1d2da64478797012a023c2b383a707520d7c19f8b67812a024422284a9096a1e3c27f895788da10e2447c943111e14c404a808f00ea152c2a98afd0f0d223e25a878f00e201cc03a84bf0f160244254809509fe124c3cf846d098e132439f80850e0e10e419f89570876183c309811307b2081433788490bbe223c29c4afd874e2bf41d44b6586f20cec2c34b6385561f4a5b0c5110fe52d7e33286f8959712d4314844508020daa110c22115952d7630786130b4e0abc33649fb84820bdc03f85f288bb0fbc09480608273117422b8139021627ea5adc859058a18825acc1b30a852d5e176863e96ab191c5a9c5ef05d618f25a8c77b00121c2a5a7c8050fea26543f14b4d802a004c2904b4b85be214c13685c711a9109e21384811671249628e86d1050e059c492830096930934430487b86561112003c00710f52c060038b0095db001c57648a1800e2282583c007160d28be0038a2e85e7001c1794a5f800e297a505c007141528e60038a3880f3001c03c4077800e01da015c007005501ee003807a805b001c016402f800e00ba3a5c0070e95268600389a091cb001c4724725800e1c9244dc0071135218e003886280c3001c0304859800e21625a3c56b0f2d2d161ef83c49687047407f4b41841207b2394c0070e5102ce059864b0e02191c37f870b119e1baa37bc127015502ce00382bd00f202cc37b828d04b2084430f46f7800e02cc15e80790e8622a430f814304220fbc12c80610b82049c0cb82688167001c15e87431682001c5a182c7057a1d0c00f86c50082016c5a2832704ee0a3414786ef0dee1c2c454861f08da26840a187010dfa10ec050826d04de145c0d0819f0166031432e84ef09e60fdc33d4b45857a2d125a1c2bd06462d0c5a2c1230c412d0e00382bd0e862d06517861f11421dba59fc12106452bce1fb8af28dcb142c37e4143800e1d0c42c82c50b5e1bc42c886eb0e161b9431081430dfe0b7c31587298b8e17443a586f28287001c38586eb0aae01dc03c86450c8e1c0400582ef059209f4589826d04de050c2e3874b0c861bcc25487288287155c081801f00821804301824d02851b9600385af0de21d0c2db807900f6185c4d088630e021b9447489ed0b8e258c37f85090bc61bca160c00705812cf60c281ae967312d42764b378c8a187259ac44907fe111a160c64b058121760c7818d10b92cce2f1863c8b5b16b41588610966312fc4954b2f86ca25c2595c2c70c7d2ca61188324964311e421c4b1988360e8a538c4bf088d274e2418438938b0a943a749bf88c6105c2c349358bd2135c321491d826604d431648db82ea13fa44cc229043e0bfa3b3c34110b91d3e24186128e7b0f6c21c473588f2184a396c47908751ca629b84448e43093c21486068e2f0b5446d4713817609ba0a2c0e9028a0302384c2d510cd1c0e16a8896883b12cc20e46c1836a15222d5c4430a710ad6173826f027e18b212ec09901ed08d617380b304dd076633186c082ff16ac245860e829302ec22340598906253202ac6630d820ad200ec23504b1003617189d2800f001c006870a8037271430340198c962472006c717000e003400582bd137e0524137874f051e2ca2006c9bf0292003438f825c802f0c1408782fe801b001c3b389bf00aa1c8402c814904de006439480bb04da067438b87090e06007400b801b02fe18043048a71048a093c424871303b20034396852f0ad216bc37985c90e69003649a8703001a29620bfc01d003616442d1817e84bb1d9c4df80550e4201640a4826f00321ca405d825d04da067438b87090e06005c006801b0cda19e444c8245049e1c4c0ea8a710c02164458c873d0c8a2c8258cc0590e5229c40a4862a94e31c5c2e385d70e7a191431d489980aa00643948149137e1c5c3b386070c120bfc2eb8591054a226439e47218492275c3034055937e0be40a4826d0e2e1d9c00e801b14e20924589805505fe164439082a50a5e188c3968b0f88da24b2538c9bf029209bc05d825d0e121c0c006871f0e6219b433c891387ee2672398c3d107a610e238fc40f06021c6e088870f821a10ea207c11700af044c21d401984ba0be400389bf029209bc1368703001a006421486fb00aa) (ReplayFast.packedGroup 6 0x1cc03885090f2e265c599453d800a23e227cc79f129a11f600284830f1d059e5c081670f0e13e42b5847d1316152403981b488fb14f429d847c89f3059c3c3818d0f46030c28e84f9000a025404780530a820dbc228835b0751059e48181670f0606343d1851d131a2dba0b3c18d0f46240c002878f0852059c27884a9120e16442c9879b0bc6190c1638924920f00143c7842902ce156c14384f1095206343d189070c02171c32182c704da1dea481c79f0b42240a5afc33b06e929765af85e0920f241c3bd447d831a11f43d14907816e06343d1819d120e11f627c8548846b0804430418d800a1e3c0c680590f3d063623e87830a3a1b4415e8623012211f43c182bd01262e4418e82770ef60a343bb8b950ee62e5c0c7818d000a1e3c39f80850e0e08d43bf8853159a175c52e4b978b22024423e8783057a024c5c8831d04ee155c3bd8a450a121e1c3cb87430efe0dbc5a54b9588fa1e0c15e809301220a3c18e8b91858e0014456878e971f07fc102830696f312ec592c2d90c5924fe334800e91931694336447d8ef60014464878e86fb0444180436188fe11f4337430983da17d42c44005800a1e8c184879f06c20df4246893f0ef52b16316813d088d24fe530873f010a1c1c4d289e1109219bc556877e86fb00143d1837d098e132400287a306c20c243cf873f010a1c1c3078613040a103c336867913c21dea1bec3090f3e00143d183610e7e02143838a610c1e184c314862d088e081420785d9027a21821b0c3090f3e122c30783090f3e122c1ec843886570acc24686128043122c1a38438800b008406183090f3e0254048832b0c921e0c49f846d091a11e42458b2509fe11343c3855f000a1e5c562844708922cd41af837d028204d41b0824f0eee2de42a385490ad213e43c94b79833a1dec13e827286fb1894184879f09c62de4265837d0dd2190c1638b90958b0cac184879f004224fc592848b091a19243c180c309c602143838ac50b8e296c32182c7171e2de45c586630d4205ac1b0c36106052e4e2b4877697230c243cf84e3010a1c1c34d866d02d60ac41814b798e7e02143838b4984922d22562c0050f2e0cac184879f0042024449f846d012a2c9427f844d0f0e157c23c848b091a19243c186250186138c04287070dda19b433886630dd219ac3508ac5088a0d8c5bc8b8f81761dea5bcc3090f3e138c39f808502d619e4124837d0c06190c30682c706052b162af813f0886132c20f838515f200d2376c5a9049a180a002c32b06121e7c0108091127e11b404a8b2509fe11343c3855f08f219243c1862509c61cfc383836511ee112409f8ac50a2a144c21e8381012e0fdc00286ec958b0d94224848b091a1cfc042870706821dec05c85150caa2e2c33649878b2225e249fc32b0c921e0c184879f11461dfa491c0a702d604d4533432b80420c243cf8091011e2b142268787065623c421c879b067e0d243c9843b013e248c3cb8365089202b406f88f30a5214bc0e8857292470c243cf807300e201d42f1863b0952133c3c584570c1e0eac2c8858686570c243cf8095012211b4592850280430c243cf8021127e12a404a80910a0611b43b98439130e1124195843b014a2b14042870708a60dec309860f07b2081402686cd129a0d3246cc4390ace2362010c77312460c243cf8b790916123423687730e7e025404880850e0e1dec05b8931166a12a427f845306f62e3c306802105622bdc3364021816e2cd4271873f010a1e0c32487a3016a2e440fe89e10cf61994339866b0dc21a8401b816d0c12033c2b0802093c317644f04b918e7e0214383804d0cde1b8442480370bb208843024b8f816e112449883090f3e0214383861115e2219c2d48af4971b1994376c6ed09952e2e1588aaa971307f430440b5816a13242234b878b5218440fe860294b7100c52d48b785ae22da5bcc77306121e7c0428707087610e4309860f014a0cfc1ec82050b22168402687930d9a14bc294818b032e152c3bb8b790f462e141bd845305c92e16197834c96f319243c18283049e27cc0e0834d018e0cac22448d9867e2362487c5a1111d240e1a4855b1496184430785210a1a143c2458201121d013e0278464919b0aac308487187ee100c300430990e20c243228b7909521e8c038807300ea12fc3c588cd0f26240c3a18b7f8786118a4a5c09f04d121c604a80910612140c4a586210f4612a415e887092c31764424494b861218845c2894b0f26240c599807300e2265a4a5cb7f170a0c2404a80910a0616445628b87089a1e1c4b0855f054a024c04782bd0f06252c12787770ad2065c14881de9297252c17f4b87895224fa5c2cb7f0f2e2e043c985af170714443cd4b818a121e5a5bfc3090c39233632587830f462dfc3cd877b0b9623325bfc3090f061e8c2d78a7f054a1dec13e82d505fe093c3bb88cd0ba21e5c5bec56915f52de632587830f462de416a877a8613124c1844b7b8ac224ba5bcc62d0f452dde0ff82fe8bf316442fc8623054a0bfa5b7c6471151056e0ad830096d7027c3964b6988fa183a592c07300e201d424184790f1e133c3c548a788f223c2447c4790c1d18be24188f086fb171c2f186030b2a1e6a1b0c2ab0efd0b963bd888f0f2e2d9c5b785690eee0df40568b690f0e1cfc048808f010a1c1c05b80bb0172)) (q (ReplayFast.packedGroup 6 0x2282517c005160d28860028a2e85e700141794a1f800a297a505c005141500260028008934300144d048e5800a2392392c0050e49226e002889a90c70014431403d800a00f201cc005007121de002887680c300140304859800a2162500c20500a927fe40f88a5107d27d60028709001200bc2a249f38fb60694412410b84fa042a4f7c217042a09a23afc0a9051e1d7a4cbc48311e92636164810a9317001403088630772118a4c1c00500121bba4bdc5470a8208fc0da49778b1a161c11d81ec92db001400486ea92c30b2413e896492b708e40f6494f800a125c24c8b01145d252e0028b5b0c3924de00283bb00c2125407e846481db19bc32c80a301da0272494c5ef0c8524960a580fe91f3055447c490d8ace150a484c2c7116123e60a6846491bf0aac39a48b58562093417f461585660df430a48998cda2c4c33c43db82fa1412085c2ab11462334556826d053e0a741ed810b0b2a19b444c81851521097624188a28277116c22b813b04b9223616f827490db0f841e3485d82a20bba3d1c46b08c6047c07f479f8b421fba3cdc559069225b23cbc00515d91e4e2418479102d1e3e1f384a68f0f10141ee84348f0717ac31e477f848217c23bdc00500121c123bbc3a5074e0f941ad4773846607723a1c03b03bd1cfe11f8709800a28e2383c27b0e11128e002811b00c1127e24f805d094514f65068a0089eb004c42e447d804e2c0a19ac0891505097e3978a1e83f30cd44ff4189882e27ba0b3c56513e502560468af28127178c2a4409183f20622047c23703d9021600280090de501ce0028009001501c646f8053800a00243a54051800a22d2027ca4d107d0016002804f000a09dc038878702ce1e4c049808f032e15b40ef404f8eee09fc3bd4005809e171c00281670f2601c43c385670f2e17243cd894b0b1201cc02881ec809f00142a581670f2601c43c385670f2e15b43bb873f010a1c1c28a877b034a14e4582836904e209b409e867b05b61dfa002c0710f0e059c3c9804f0f4613d4002878f096a059c3c98529129628c2027c04f0f06059c3c980710f0e001404a80930122023c028805304be0ea4294894b0b860af43238451051e0c9a12fc04f0f0629445b7825f0f3d0b9616f826c809f11f43cf82e5000a1e3c0b3879300e21e1c04a808f0a7a14a429683a30b22252c0cb835f0f361ddc22289df049e1584254804f0f46180c30b89288a7b059c3c980710f0e13d61a8874285cb1dec0b3879300e21e1c2a5856d0ace1ddc3cb824f034a06ec172818b0a5e0cfc21c846d0c460a943a2877e88fb1dec0b3879300e21e1c29e859104be152c2b685670eee1e5c12781a50376062c23e8a4685cb16444a589370c05097e0b38793000a1e3c29e84830b222dd421c4075813e1102038c0710f460dec00282e480e301c412f879b09ea1e5c002878f085201d419f855f154d13d603a837b00a6178c550425f80e21dcc3cf825f09ea188a12fc0710abe21b42cb8599000a1e3c0b3879304be1e0c21482a50a221e5c4468b7d0eed2236002878f0e7e0214383824f15f20a1418385cf0b9a057c484486d800a1e3c214888d10da1e5a446c07506f6014c1ab8337000a1e3c12f87830852059c3c9888d13022e4a446c55f000a1e3c21485110f2e25dc2a040718abe00143c7894b0f36059c3c980750a4610a41bd807111f11dce2ca853c84bf00143c7825f0f3e01d419f89d284bf097c3d180050f1e10a444687730f3e14f42d385a9096a24923b9c1670f260af453f8772911b00143c7846d16711dce002878f13be1e6a12fc1670f2600143c78075067e157c4ab888d0a46097c2e3842907020d7c4a5879b0b9215043cb44f588da254c03a425f800a1e3c2c8891880eb00143c781670f26097c294842909ea1e5c1bd855f00e300143c7805100a6252c2e1859100e601c403a844f16ce1e8c30085c70a820d7c1ba8445067612a4255863b152e1e2a27ac25f02ce1e4c294894b1705013e002878f00e601c403a84a90956013c3c5425f800a152c1bd81670f26253c2b487730a4a097c3cd84f50f460b9622782e489eb01cc02885e312f5097e3bb8091011e01c427a85950f3e1dec13f826504be1dfc06080df12b6243227ac53d09ea1e7a3b9c54b129e059c3c985690eee0144029852f0b22252c3cd85c309eb00143c784290c0226043b985c70f061e8c5b7864709ea18ea4a7c1670f261e5c4a785110f3614bc4a5c1670f2616442d7894a929f0dec2b98167129d252e29e879e924b00143c780830e7e021438389a709e218a4337891d12c123e628887968ee7158c51046d18cde2bca27cc4ab08ad0ade5828670831b08040fe81ba82cf1dec0c687a311f213e4323878302ce0b243bf4167831a1e8c47c84f90c8e1e0c13e855702ce1ddc12782ff054a0c14002878f056e147436880510ebe188c04f8591130213ac21d41678efe06343d188f909f2191c3c1827d056e059c3b980930122023c4ad826d04de067405681dd01be027c5258509168e1e1a15bc557031a1e8c47c84f90c8e1e0c28e86d102ce1dcc13b877f0ef60b2413682b705221dda15bc77b04ee1e0c002878f0e7e02143838745049e068415282a7055223fc31189f5130507660ec82b6920f2a6430449039296110247cc4f9031a1e8c28e86d10c3a014402985c10c42) (ReplayFast.packedGroup 6 0x11a426b898e87bf153c311861d18e618cc1ef858698e7153c311846307bf0f7c5184c7192621ed2637c7b70a221ed2636c355146107fe30381ff0c010896150829f044a07a22a7c0770a9d25be414883712de204a635c3650a7131a64e987ec98cf136403f898f08c531963ef85110fc1318e4b6877b00e62d4402086c502153166319832283cf0a7c15082c905b60b740f3871d0ea2212a602c7d711ee1f7a5f7c0ff00ba04641ab8397072613fa59fc511104904960928b3e8a9f301419f8bef0a9d215e506878c8a9f215c17886430bd6153c3bd4c0586b63164178833f180a239a5f7c4d717de1c1262cc56717ee31641ab46a98d520642630c43d022a10e262fc0b908f931761dd8a30935b2fb44d68c5b8fca24c43dd4bed97da1f4a62cc05d01fe11a262bc2bd0ca1315624188248477161c11d858c98a71fbc42987dc98a31744627c7f112ba1f7a54eca9d106531365d380848b1717ac2c54c4b9856225a624c07d0be9311e2f581eb0b1131162f781b30a91239e32188e708c523be19f88ef08c6133c21c8bad176a142c621c9d3104d310628487dc91cf10444c7435b91ce0d6c4778c3f80ba30f62348a8501fd30ee3f38c3985aa1f4a61bc62910a612d43ed4c3591fa1ff2379c463185a11a2377c6f300161bbc37587390e1530ce41b88f7102530c616487e2985f209c60d88ac985b053c5e64c2991d630a45e14c2b8fea0b7c3f14c29984a0b7c5ed4c27872e0e4c27e4c2598421f72611c50b0fe5308628587e0983f1fbc16787fe983b176c43f4c1b8fe60b3c4014bfb8fea1f3c3f1880504fe0b245fd4c19976a10e260bc2c90ffd30565f8861311ea266a609c5d10b9620d211cc239046608623a9c1550ea530460a88796981f16543f04c0d80520752605c0ab04d1302613f886485eb0f0c17a4c07892a0182602c4d717662fbe03c8bee979701fc5e54c03954e2b5a472c64711c90f6e32483da980323c437e4bff8fea20a43f188cf107d2ff63cf860e97f71f8c41b88650f9d2fc63f788a30ffd2f2e04082f68edf00243b74bc78a9226423a9c07f029a263c23542f194a20bc217ac2f508d50c365eb860e85eb047c0a680fe85e30bc43a98bd1067e2f2c0aa818900122f3c1aa830d0ef618745e382f4861b055400484a9058e0c345f7c00917e12f2e1788753058e0cfc5bf8bcf072e0e4c2b683550dde2f2c53f8bc7054a06c40054bcb858e1c1437586ef0872120c38084ff09fa056418a800b05562f2a5e7cbf717de0d5a2a7cb7f067e118c2328bf701fe0e5c1c9811909fe153a3a9c75305e10bd631b82f491631f7414087b28ea723bc5e788b10ea60624231475391de1d4a5f7c05f12ed22c61208586861f22c437f430d8c5a1bfa178c2f1061a0c3a5f3c83d06b3144441c430f86b20bc45f78be117ce0bdc040898f047a09042938bfb17fe0e5c1c98355154e13841878bfc97ff149c2b9828d17fa2a9c1a9807897fb09a45e6846897f7159c5ee854896c32d843f84bf98be6014a5fbc3df06720d5a5f7c2f105d62fba5fac82517e714444134bf1899e153a5f7cbe7067e2f8426b84cf00121dec2a7c9d30e010bc62a782f097cb20ec495883e97bf16543f946398b2a20f22a7cbe506b218e45f384d700a22f7c2a484cf131e18dc30e84a908d203ac5e68999023a149c16382ef00f20d44134857305222ecc2a78beb17db24c43d44beb853e266c1558be98a2220025f3c07f131e2f3a5f2c46508c605344c78be381020bba5f0c463131e0ce403d4bdf87162f7619b837497b71fcc42ac50b0fdd0d661ac88ef179e0bdc47788550ea711a4004875306b50c3e188830e86b308f4120899106b21522187c30f0a0d2f663ad861086b30e2c19b835897af1d6c418859310752f56285883c97a718b431585d117792f4612082390b112f3e0aa814d08cd2f3608d80fe97970a141804bc99462188a5e3c89b0c450c36311830d0c392f1626b8466978718b44754bc1977220fa5dfc83f096a20a25dec4b5104926464c8882f0a2220b25ddc7e312621ee25dcc9d310552ede25a8822976b120c4114bb3906e2ec6288883a8a9f1f5c3f087df0a9e1f6a5d7c4830ff92eb641d850b10612eae215826c975308144304ba78a121bc25d2c14b01812e8e41b847910352e8616d82dd10912b5e0cb828d04d11c963258ad70e492e7e1a783a307ba0cf25cec62f0fc12e6e2a085490ad206d25ccc1970ad221e25cbc19304d12e5608683348bf311b42fc4b938b422332507c5690a8503be0778a0e83630a140d84b91847a06d25c1c8ef07452e062b087c696ef1cfc2a34b7580121bfa5b3c0a109e91aa6354867096b70f0c4bb4b478b2a180a107c1dd03b6083c12d4b1f8f26184a4b9c28912e52c1e10782589607194c31d4b01807e2c7a579c8390fa2247c419493789a224da576c29302fa038a564c73115910bf625a84830c260bf44564adf88f2116a553c2bb05720182143c2870f5609f43d34287850e0a043ea4aa18ac218021b0cacd06c22a84261c5d709852a861718aad15be19e45ae4361959a2ab431688af098a19e4424836116b9042e164810a952f0aac4e5489d859e2272548c5490a86159c1ba4a838bde18f252fc56700e111761028b76800b001422e4a39800a2d6a160c0050581001e00280069463001458048a1800a)))) (q (q (ReplayFast.packedGroup 6 0x32e641688370ddb1a8c4a644898a96142439587910eba20c441187ff176a174430786ed0c5618a42d382d70911326e27184a30ade0dec2a58c9b105a20dc400894d0916168439787610f2a29842d68611157e180430485d905f632643164c9b8946152c2848c9a87bf20141ef87f48f571ea43d588a30f71326e41887ff0ba2298437686290c560b5c64d4a3b82aa28ea65bc0090e0132d6146819303a92bae1a48aea996704f44d44cb1811a021c1b28384995b301c6564caf82f20182656c4fd0a0605e42294cab852605f41934ca987860832653c7f111462002652c7e911461fe2651c4830e0132865188620993f02240458304956312345584489897212ec424866f09120acc309437d85660df43094c9d87760fc264dc75d0f221cac64c8ab589162ad264cc4c9109219bc64ac48d081e184a642c87f0fdd236e0b284f28947128c29188db0b5e314246dc8db107a236c1ac4c5d990a325246dc5230946236c2d7852f18ba0af464ac19910c629fa62ec5af18ba321610985af14620eec4bb4901920214444078919104924064138a1b0c01236e251852311b625e445085b909322404601811b18fe119262ec623143e124c32848db8946148c62e88a1058a287c480864b11b531b613b8c390f492406609890098bb304c62e8623054a0af46424c678f7a06c43ea4c5d982e218a480c9af12013146297819910c625dc62e8a7e983b12d460e45ab8a2220f2251c4a30a46319c2d58be7032e14bc2d88a2f0dfe300c1e181270de516ae25187f70fca20fc41c876d0e761e843e8827f10ca0b7416d8aad0b56174c33c8a7796ba1234245866c8b5720e40d2827f0fee152c138886505b60b7439d87a10a2a317c29c411f88d6047c51744a38a46152c251856d14ee16aa61cc0a904d129de61c8a77106e28943f14a77992a3144201862714ee17443ef4a778b8e29dc6368591145e183c08185d10bb21f2c13f848b056a097a636cc6d0a5e162403c8b40992b214c31586290f7a1d2438a877915363254308860f0c0221c415783d3142132562c88c6d0e1516ae64985aa9897303c13f85950f99128e291854b0ae630e464a84a3189620da251c197146a14bc2d885910c1e23342368c9918a2128c5214c998c5226bc251c4a90946300a64bc1fd15e916ae3f887bf0fa617440d286290b5609c2434c59110d132563f487f10fa61744315896986ca25a42be4b058cf62a0628a8b048347068c5404631899218c2251c4a308c9324e3df827f0fa5148e29181c8992318b431485d118e9323e4098c8d8906202a636c3c3067a161c20a8c6c98b3140c1cd8500980f12446034c31877a002260bc1990a5d27ae4f58a4e92031fcc3fb87f10fce24043e94a9798621fd2528c2ab0fed23be3f688a30ff91b8e314883e839329440e4454f882e17ca17ec4cd09a20022178c4830fb5090e241882683930bf419c81c908c507be11081fd0da1072617e8339039211a45428b430c45072617e833905e2152c54283090486135c26780090392194c54188ef067e0d442a78c430dc62a5c4b741c986722a1426b8009099e11a44cc805b03de04645a184a9039223bc19b833f06a215cc60b8c428393072412a8c58982f17bc2a48231063a0a3c5dd88f1090621d2293cc170fdd090e17e83390612090c2934be18a16307a293c4a91851090e19c8469150a2d0c254852704862f8450c42438de627a4134828f18b5072612a831d0392090a645cc450ae9321e4958c869087210c644c27d04fe1f02643c803118e1f82184ca85061208ec0044c738826105c2a44bf980f201ec03b8bf8953f2a7c33d4c19983220c2636c587047617d226fc08109bd31a603c807b18af01dc6264c558f9624bc4004bcf90061f8441a87390f992c9e3fb88390fa2201c39c87e48dcf200416487de8dc731a43fa46a398aa20da1efc5d110fd0bf652882fc86b7184c307859513350bf61ef82fd0c3a188c62b835b179e0f7c17e861d0c4631b4305864b0ad20a9419f854b17ee0d5c1e484550a62138c3518b2708c51a8e3fb87d1102a201c142824f0872318424786e30dce06c43a283070d021a8c16682cb030200cc0b54bcf87be2f3c6394c85935e1efc3f387d305aa06c25e7c35b05fa188c6368bce990702dc50b4c1d904a1fb460e87fc99031fa416787f898f704441834c43988620ea2edc6290c5a306c2ed8c7485fb01dc17e83df18f60d6a5f0c86f09522f8263dcc7b06ae01745fb86ff13d212a463e4c7f895227a64f4892b0fe5319e3d0873b0fee319c41f4c7d81fe119a63dc56718e5293e52787f698f31fd424187ec98eb1fc4167880098e72f9c61ccc1318ca214c5b049bf82a626fa5f7c2d50fcd28663fb883f100e18e446649bf8296119a46dcc1311fa2fd217ec35b18ea0bf21c9cc390c550bf65e782fd06130f044df42fd87be0bf403b84e1061107ae0f5825304310c3e13f8a1886130f7c23280ff00b601e418442fd85fa0e4c1cb83df11b60c3c5f74c2798a218a2187c6ff0dd61c2c16f830e97df2fbc23242fd87be0cfc17e83df06b615b45fd864f184e12a443787a118e531de25a87ec98eb159c5e74c7390de1cec3fb8c67900e042c3f24bc18782133423148db89a2236a17ecbc117a6153c16787f505fa1fb22a7c80513a61ff21efc54f0c460f7c6338b4308ca) (q (ReplayFast.packedGroup 6 0x1ae20f6c119016a07b44b7c647141521965e483bb0b0d07b60f681188eff17c437682c90a4e142440046ed98821f7a30dc07305922d422f8c7ef0adf14243f841ed83da2dfc23183bb02862f220f6c94f016a218c30b861b039207b403f8b650e8201da0f6c1930c8608e41774119823207b45d943778f9a2be440141ed816a0ddc2b781ed023217c4324863f058e1dfc62c8411139117c62f88b608adf02d40f6856f0c9218ea2f8cbcf0b2a23345f4456f816a04645b08643058e0d6c236846501d62faa1bbc119176615bc29181190dda1bbc2b681970a5e10542f8837710c9105620a8411067a01ea377c07f00fa17c2376c119176602d431d86430dda05342b785230ddd1bb62b7856d03da02d432486ed0a4604641778377032e14bc432c079067a0ee42e1805b01fe1bbe232846d130d1bb605a81ed0c920ade03f8be2823b19245ab4119816a1bb42f581ed0ade04642b982b70a461bbc51a811c8ddf02144c1800916a2318c13f88650c922caa376c0b503da15bc08c85230c76190c32486ed092a2dfc37742b78bd20f0444a8c0719810476603893708c5046605a81ed0ade148c534856d180e2dfc5e0846308ca0eec49b8bcd086601846568119023a192427f8453056e17ac63142b78c863294292899683db0adc0f685c70ade152c4b7857306f62ecc28e8bc50872184c307801507b208145b082af159e23c433886cb106a144c1a6496f856e15bc2918bb3178a261a15bc1ed0b8e0adc41b856f12de15b43e7854b0a2a02d42f485eb0ef604b43fa879d0e6e1f8c13f81a510ca09c429c82db18bd0ade2b7896f0ada07b405a85eb0bd2171c291854b056e312c2978b4110be01da15bc96d010a002438080411946260c362801f1566183c54d851516a2169c13f82b68413082442f4a35833228d24b7c56f0ae6152c0dc81ed183225bc3f14c198a4602d42f4857306ee1d0460c4c4b8b2228bc2c2860f01fa11b42334c199946261a08fc3c316fe047c5ad4a69832a28d20f6c1ed0fc630643e7827f106e06943fa88290f3a1da439b886505ba0b6c13880b90a26145432c847d14d2111260cc1ed0fc615bc2a581b90ada25be409883706ca20a421487690e6e112405b80b912de0e141a080350cce145432a41ed8ade07b42b68c1916c22fd4658874f156610e430782ad002a0f646258c0f11e220d43cc87650f9a2a043384cb189062fd262cc60f189632c44788834983302d42b78c590a46330c32182ed05d6329400485911831330e58180b498b30f042c7858703c2164462c82c70c853166307846d18f2119c606c0eb054507b62b7857303da2f142918986978b335c3514987930e183a0f6c56f0a4602d40f683770e8215cc581863b0c860bb41898311194a01442928c0c83db02041e0889503da163a02ac77d00a922561e0820c8ddb28bc652456f999602d42b788950dda33445e28c590c7e09046614c5999a6336a5e2c07f0bd210445eb860f08da31645e2811918f9334605a88950c751bb66658895016a18fc31d824119ba17a437682ed00123342376ccd30dd933763768bd70c1e335e2888242912b332c05a88950c92335c66dc82d10022e4c3f84cd9966a132a66bc0b5112a19246694cd5828e05440734cd38a122ff639587910fde1ffc08587dc97e325345f84895999615bc2b886ed17fa22542848bb4912b0dec44a861297fb31e45fe4cd1999a3066651860e912b0abc156860f112a16843c88c190b4e333e33886cb170933362d086f0999720dc664c50910611bb6376882c998f0bac176877a998b095c18e4cc385da31360048c4c998310bc03f8419178a31f41c7811909fd32fe02e83ef18f932f6288808499771a8c6534cb18a221f3443287e0994b2f442c48b410a5d29ee15588cd053a164453d4c9d8f2a32c43c24c1580121bc2121c2431075265e14882688b37305463c8bb50486166c46689970ff9323e149832480170024005430987860c22005c00b0e092a961488aa501c930764098c8f1949302e14880e9154b074c134400b8dd6228c005453d8a7a111a4d7c5d50bee2a944244965929e23aa499c64b1151128e2848832816b128c05a8a9c910b04c40b540b5894602d4499461984fa0b4c4b24489846e06da1c9c5d103d726bc1c987e6816b128c4c884890c320af400c84a30ae215bc1bd81eb0a1214343ca8761104a2ef43da80830c522b2c05a85d911092b1e15e82690de60f0c05949ad851a0af443184990326302a0f5c28d057a00ec0f5862310b202a40bb812b174a270a0f5c94f057a218c30b819304ae32d40f581b68c33122430c8651129e30bc60e8ac68c33128c4c884a30ae215bc2448c9d0926186402e8bc9135a12a45bf8142993b326c4c88619892621640e486190c45326e2268291015205e44ee46198926252c5188619086232724a7c94f1295122624484a31539326601b86008913128c2448c99105a17445db86289933128c24485091971122624484a3126720b42e88c528da3028404e4489894615c424485090ade1b44314862d0bb2175c49987b50e5e1d843ca8447027a02c456d4933851a05f4226803b1266039a368c83709c60dec2a584c70f2a1d84264872f0b42183c30886d10bb219e436e817f19322e2601b8b888da3045c30186010c5607f411083d30da1122664d84a30912) (ReplayFast.packedGroup 6 0xd7c44f85ef0436336c40588290a4a23c40108363139615243e3848d05e2067413f80bb031a218212ec82710061fcc12e883a91ab04c406283348d93120c59d8c570cf20ac4336446191aa118425486c90a9615342af8561101e1f2c3a1c19718960a4401d82308d93235428e8461043612a43a187650f32209c4018835088e111447b8b3b06d20d9c3f08687926202ec05c88490d0e1b24053843d07a20d323a1c8d508c2086c254889f088e111456188570a22209440087df01762c341bd88251002312c59d8b590842173457c86070f9609140cb856d05221d0a5acc447017202ec4988ac3088a212433d86870da6029c1b5887b08792c3659d880f08460d8c688859904bd235623089908a4b15a4689446188c2152c26c84d70abe15842ab85251a6a344c3e145258bde2d643e444618bde12a423088030fe611141af885f0fc20b2446a826c88c312a442b821b09b2135c44f8445088e2b0c1af84610faa02ec05c850b0a2e146439f87ff0cb2159c42483630ff1118625485ef088a0d7c561889f10ae136426b8bc71a6a1cfc62285490a4606740288a830e96194c19e897908c20ee45e48a310b222284292810318da322c58684811a1234444ca87d69a2310a41b189171a4213c2684c7e9142a1efa645cd110fd92f1e222835f0bde322c684850b0f921f74142852704da06745e34d358ace1cfc1b7802e9a67173457c4d098ad63422698c54d0abe203a586c43b013e2c340954d2f80fa020443b89bc81b30c8c06c831e9a5b16843e74d179a2e190a695c56719cd34a614989e49a4f01741dc807701fd349649887e287a30f5c1e884ec9a470dbc19e4ab98cf22ae268fc7f11a3e1f7a47ac83511ea20b2690c15f1691347e39787951002042c41b4d1d85da014a645cc8b0e7d33a6206898f0a52335c6744d1b8abe203268cc55710611b0603f814d10c611ac19d86c09a2f18ec17586529a2b1f2413f87dc9a2717bc5ac4d118fb626543fe4d0f87c6188a427c84f001125d60b889749a1b06cc5074d0b904e25044084d098366151248ac5ed1229341e26b84d90011186e30d896c8ee70adc17780510ee5341626b88b89a07179c5ac4d0186ea1cfa67fc40d06761cfa67ec5910a522f5a67dc5e70b1d33e66798cf910ee24a40044cf98bda0dcc2a044138826105c2a04cf7877211a2520ca41106533d61b9833c90ef1cfc02888770a8533ce016802f0a8d213e1b9884e99e3202c4ef88109863020403f8c3108c533be2a38541047e17ca5bbcb770e9525ee1b7897a94ab29544154ced90662edc222473f8a8e1cfc2a0440d882210342a04ceb8aa224ba674cce70a520f8c0304ce78a5a08542944ce5847e163a671c7330eca1e644304ce18e561d743c88860997732ec41b4cdf8fda1ff43ed87390f8d337602686cd069910d61d383a507ca10d25f7c26f142e2fba66dc8230a16209a436c7e90e421efa431c46b10da11920cac49910c622840ca852a86bb0fb41ae46a38d4610ea66bc05d00b6170a0e4c52f039214aa669c46d05fe0c1415284eb1196188a668c2d104920c12666c4291692181a0b1c48502c613ba46dc8db0cdd330e1b2879a96db120c5b689d2998302e432a8ab8996b065c118458b8b5e317462885230a5d08c60ef81db046206da22fc45f10c6185c2c549b194de26c25d7c8cd175e183a658c8330b5e20f23c1c2eb0f051bee00486fa96bb0fa421a4173889a05cc2804973955a2d724b4c55312d123b62b289728ebf0aec3af47258c961c94476889a975709bc05d80b9175522665a6889894e728345394a3d959e28f255fc08d157d32b638c8054994b0694138475f80b61d7a63ec0091999047626a811c98e3095c65a44338a6210ca17ac2f516fd0bce26782f2968b0ce45a24005842e0012631c2930e85317e551834c98b316bc2954c57896e31560af84ee98a7174c4244be38b5e14a45f1852a98a316bc62e852a96330d7c58c4c4b98e21f7a624c3e30b81306634980f8982f065c0ef81db04aa06da606c1970a5a0d4437f4beb8b66047a5f1cbf7047708ec5a0858c922b0adc321427b84f624525e2c8230a1220925b2c11b01551bbe50f86ef14612d5e05589ee968708f40db4b2b8ba220fa504c5d11065261e03f8c4892030fbc2e248f998a620ca219cc130b9220f2202c40507ba10ca3bfc349102914f6498853c876b01fc02e8491076a31f2377c5b9092e1872109c2130a5d07b62cb866c8233046405a81ed0efe23942a588f90b8e1bbc480898708ca2d0c311859116c22f3c2888c54920302d408c81ed05e61dfc29188f90b8e152c2b681970a5e164448048f9823202d40f6877f130e282423280eb11ca152c32182c711f22d0c311859116c22f3c15185110f9620042bf892e941302d44c3811908ca07b4179877f0c8615b4291854b016a2394075844f032e2e9416388f9179a2d0c2978aa50b220a1c5b08a09132e1f82504c2a30afe24024cbc8670f6d261e08c877f0a4625e643185bb182d217e401827d0fc11dfe0f68990877b01fc1de80ff08d507b608c81ed0ae216bc2918c5083db04640f685230b5e25e2179c4930c8a0bca0f6c119016a25bc0f681190efe118c1dd858517911dfe05a81ed0bd617a408c88630b6e261c3bf8c570786217c23581e11819261e50487ee8d730bfc180821d025e))) (q (q (ReplayFast.packedGroup 6 0x24543ae886d025a265c1bb87db0e921c543f0871f032a1ef46338561049e0a9c3cd8721125e334c46c87d68f37173c2bc890686ef1d740138367122a21b416889970a622654137819d004a227c36085c70dde065431a8a1f04de02b44ca8025193e04b438f83770bf207943cd8cd0943f327c4138b810f8e1c7c05c85170a321d14497865d054e165c3384997825a147401382c711aa0b2416586430e921c543bc87e10b8e145c0ca87bd0ac21c844978af90b32108454c84e516750b4616887e690db014c67c85c70ace3102168c367004e24544b6812d0fa61fcc3a687190fda1d74168871f04da06740ca87bf0ac2068436085c717290b4609687f30e9a1c6416382d10c86171c0ca87bf0ac224bc57c886d0b2216642b3852915320cfc63041958ad2065457d846501fa22823cdc2a302b203ac0ab46c186ce009c3218a0f0d811dbe25984448ebb009c48a83670ede04b43ae87650f32209c3f988030fc220bc42f82c90aae27f413689970e3e067450f879b10220ddc01d856b041f0a44107437790060b243b287330f9a0ddc0d881a11619287e16489d714b6287a3aec75d1887142c3ff475d8eba09f428587dc8ebb14c422a850b0fde1e443ae87dd10461cac29386978e3e09bc13685f9017207940d385170d2e0a8a372c6e518292b963f982c90fc1149e29387dc90c3157c2b087c2868f0d1c43048c18ac22b923cdcacf11821e6c1b18ccc988301cc65b80090df63404214856915f2260a428c85110452aae3f687f50c5e1fca46ac7ed0fb60b243fe47738aae346a22fca6f05350d9e013836708be17ac68b445f804e0d9c555811911aa2f3c10d8d170b8e31042a6889f0a22209c62182430fe61f8455984b71546228c556877308bd3106684883a97e72db45f94bcf904a2db441b4b6184fa1ffa46acaab06ce086c44f8cb915862584651848300b21fbc5fe87910fba25cc46a84b7096619e24b0ccc9197123962a688248ee712cc67144b7896e05222cdc59b17590d9e555836712c223943b9898f90021444401496195560d9c4c8896f09b3200428487fe86cf0d9c26c87738b5e311c5ad807889b32aac1b384d9004e046417c877312c214444c78197179d263e04080270a5a0cfc4c789c9087125865558b608ee71fc441a87610f2a1cbc10d87df0bf309f4164899504de02e405d85170a3219643578849035e108469944d9804e04646288bf486cf2aac4208bc506ce0234044808b159e1de43be860909e609f416485f886cf115410d8aab004e04644208c570bd62f146838ac3113e0be403e8367096e12cc62084d90fba27f466187d70c860b1c50f8277050a0a1c3de803b0ee5136625982c912c2000c26c4c418a121fba1b3c21b15562b0c44f84451a260d9c1b489611881341e56187950fe220b43ef89fd04fa0b2413d899504de1ed40ce80bb017213642228a1f08420d8c2008af90c0e203c3e5824500760a440ee4a1f913e287c4244ca38a12208a62bcaab1321139625b866510921b3462f843909ca07fc5134b95925e2be42cc8a9897072a346664b598a2625823c3c78717052bfe1b38369109a111a555c5ef004e24a411e807d018a01e250fc71f0c65136625984b704fa227c561871f193e19cc42486790d3203e426c829b04f6287c336429b854e0bfc0f9829a943f19cc3458481014e10ea319cc9f169219bc15382fe89b329643f744d7881e0a9c33740c5818a1522230c8890a91031619d87a2804f136426b80271a0e32dc2548461018a1dec65180850082007c1e8c941087221ec1e8843b14ce142428a8a04818b009c26b84d908c2021426b84d916a2135c26c8d07018a341c26c84d70d8a0104254844506d20d9c00f896112d9118601384d709b2341c0178709012611843bd8ca31801118668384d909ae1c2401780930dfa2d444b6853d08c201ca29ec8e50a163052230cd0709b2135c384802f01261bf4164850b00a6151c60a86330ad2287c4c182a5036103160598072804f0314230802712de12a429e88d585f2086c34386c98906269c21d8445088e2b0c27684ef07ea2352343c79d106e1cdc5e387e28a7b118410d84a9104a1c9c3c68bc70fb5117e24189a7155a14f2013c4a908c2117c10d8d1f088a009c42b844711ee0da41b386c90ffa1f9c3ea880509062acc4a686868d93227c42b86c912c221963f182f111451b2644f87ed0fea31e459d89d318ae13b41e88a990d922aaa22fc0c508c2117c2a58c511081117e23084a910ae086c57f845f0e3a1f545ca880088bf2bfc01384a90436031442b8d13113e348422f836906ce25842c58c4088bf12a459d889f004e17ac10d87df129e162c22f882d10ca27f42c88d1116b2108420086009a43009c41287db06d20d9c4b04d138e321fc43e98bc7888a2e5622380b90176145423e4b0d854e2a62230c0c50bd612a4222835f012608dc2c783c30e9503165868461043612a45e382f91a121d944138835048610ec223844509de03141b481311729342628888250c5e20da5e3c461161a2ed64728990961b2c3423084d909ae12a4222835f0e7e2d542b38bd7175a183c121850b17692c362308b5505f2136426b84a9088a0d7c5e38b0d0a961cfa5e3c2431a152c3642b8ac3088e1114586862f088a2b0c223821b10262a3c214836309e204c46928334961b) (ReplayFast.packedGroup 6 0x2fa4179825d0c0a009c324860b099e1f5464483670ad233a44e488f08c0b009c324871d0ea21f9c3c083110fa917be123867884bb031417985ef07e61654013864909c6184415587190e9a18143f885c904b9181601384cf122917be01386490af7138c2ca860b0c222e2c15982ab0e321d343be896d025a2ad4338866d0d1215ec2e68b350b1615842ab87bf0fde0f1c48f87d3067e02dc05c80a70879162e438899d0c0115ee2ca8b490cf2173c5a386050abe2afa12ec32b0a9a09740f388f7027e15f21e0c32b078114f6305830c89cb2afc4c042738892234413942f3818a14f41798bb3004e133c22a8d050c7e331c272453d804e19145d980c5004e191432484cf08aa13963fa883b0ed21cdc3ce88050fc6245413e82c90ef604b428b851904f6244438f80b901f2195434280a714ad117e12781a10af60c12062c0c5004e133c22f84e50c160f1c175863e89cb009c26780c508be0bcc5d9445f8bde18ea179c2f3004d031606280270c8a19241e3cbb31a3e0f1c3ea87d3181e23321e3c89f0a221e643f9810b10050f0628985150bf201ac30c40c5804e1914324807d0102133c2f78929047a03145488377975a0d9e5ec8bdb0556310c4cd429b82e2323a0d3c8630f46349c1e3419599be2092051c29103ad009e05180270bd224d41e0889512b6163a013c0a3032a069c14d845f004e0d9c1bb8119179e13941bb811916d9139639387590f1a1fb43ed8cb7025a107426ccaad14ed117e013836706ee1dec663802702322f3c3f1851d0c86171c22f8c090f9e2bec5f5807688bf153428988290a7a1f8c3fa87690e6e1e7416d896909ca1a1a20ec5150a261e6c32a81ab05b602e413a4377937a178c68e429b834e0654013845506ee046465d829b16da107214dc829100a1fd43f1827d05350dde0518195004e178c581405980b21fb20d3c1a7032a0d9c65c8ac3113e328c29e805906ee313424189d30c262acc0968a790c1e0ab41ec866f109225343ee8515174206ac2898cc104e90dde0ca896080b31fd402c87ee8537227c4328ac30a7a12dc1648995193e1c7c13781ab0352212405c869508be294a0d3c19501460d9c01389bd0bc6014c31d82ed0ca50656051858b014625bc051802706ee178c4208ac30232115437684d9178a17c425b827d0592265464f829b1a0e069c0ca43778146009c1bb896f06ce0bbc17a80768a37150c0ce826c86ef009c321429b8a7a227c5ac4195913e1e5441288010fe21f7c373882d04fa1c7c4fe850d01f309bc05c865f0bf21a6407c829a8147028c0138119032a2ecc5fa83770c5e2fcc41a4377890618bc47a8509105d028e0ca80a30d2e1b0428d8b9d004e09fc31783770f99146e241894d0a6210ec0088b6d13a618bc307874f0ad2159c5618a790fc21fcc2d385a9055e1f3468588110cde013425983410a362e8459146c197ae195a34bc0270e4e1d643c687ed0fb6209c2858823062209fc3e383778ad2247c57d8ce919ae0fb458e43118b2a184428b8519055e0ab4478848b0bf20b74389420f80123002051c195004e083c41d882906ce1f8c3fa8bad014611b424084850622171c2f6877b198e0ddc13f87cf11ce247a1bbc12d0ed21cdc3ce85170a3217e40f185990b060eac5424311814611b40ca8027041e1f8c5d683670c8618ec16382ed198e0c4418a8a5f1862113c1bb827f17321f3a1bbc7e304da219c0ce87b9141e00fc5b840a3832a009c10787e30fea2eb441d882906ce0ddc2e385ed0ef6331c09680a304fe1f3c2b4891f15f6335c1f684a711cd028e3b487370f3a10ec28b851908720cfc48f87cf0ac2236455185f9081e041c051810d053e19644cf8ba08bf319c4336865d0f3602e457843778fc6190c31d82c705da0c4418a8a5f089e10e419f891f0f9e00fc13f8b7110ce1ee2107c195004e11541078aab0232347c1bb8bb10b37227c3cc880302161f8212ecabf0c01083e0ca865306ce009c298863b0c7e171c16382ef025a09742a5855f0ac2083c3998799107613ae40187e102161fca107c41d041e18bc402420f883a0d9c2758c1d0c5e1f8c3e7827b04fa1ee44ca803b033a083a275c62f0fe91076393878d0839097612e889f159e1074561859b0a3a18bc3fa88050fc617e413e85170a3201b41248cd10e3e2c4c578860709d62e0c2cb80b9140a10e220ec8290fda1f6c08587fc832b06545da8195083a1ccc3b28799104e200c3f088350a7a2d643f9453d86d21dba20ec195004e115408c837786ee1534472872f0f2a1d843f888010fbe1b9c13e869686ef2cfc288889f15861e543f888010fbe17e4373827d096e09b403685cf049233440d0871f1322181c27487cb17061d0c40742d1849a166430141ed88da254c4bc41e7959e227c30186010e622d220cac367004e0654323863f11720bb4004853d0df906560138367122a1d7443681e7032a210a0f3c02706ce24543ae886d025a0b441bb87510e3a1ff440187810faa145c28c81e704da09bc0ce80b90d82197432a85c7032a1f042b081a111b219ec0f684210966121427641e79006146428b87810e3a1d44096851d058e0b6c32185c7032a1f042b0879b0d8e23640f6848518c2103c21d8c5f020e028c086841d03cd23662cc824b0c0507b60f68a3c8f3719e432a80b916690dde168802706ce)) (q (ReplayFast.packedGroup 6 0x238406c82eb05e5036601d82930056039405988e11a5205c41b6800904aa0af406c864713f2222210cc03b052600ac07280d501660af4470837900c2064c638825718c615ac0db8237043200ec0db808116ba251c5684379869e0e842168b5d07ce188a0a9c081081206dc1d08c71069e01820a8c3ef0941035614980a902ee2772060c56d078100ae01580c0809f009c05a402b874a15b406a804f052600ec03f817113ba027c054802b07160e341bc833b12360544069815309fe26fc1f883c110b22642015c15101a6027c2b6802b069e0e8421883e707d20f744df83c1057a188a1e0c3b706ef0ddc21d43b79052208c1dac79312990e960278293018205c44ee80d500760e6e132823081ab03042b582930076013c0a8817100ee27741b780a9074e0e941f280d3954e3314030404f8076013c2b580c100fe034c06a8aa686eb06cc12a81dc81ab01dc1b78b9e81a7034c027856b052600ec06a8269061a1e5c0a88077063a0dbc0e1854686270dc413ac42d0745089e6018355123d013e0278293089a034c06a803b077a0ed41e0864704d2009c13a831d039e089c3c98ac3087232e44a680151032208c25583d0844f20a440f846f0956089a13ac027077a0f04323849f04d2064c31b863505d60bb41898797174a0dd4095839b071e018420c83b704e90f0619082ed01810ed60278027089a02b415282bd163e20a44ac881e809f00ec14980d3077a113405683b504d20a9415e804e877b15b460b404f978a1d3c02743b5832e11340568bc5149a2a721bbc79308de207a1bac30d062306dc0ee430d810201f412a81dd00a20c7217acaa7172e0182179c9f908890bbe01384dd0c8109d65d982738f260c3212ec33f177109462b38528844f10e44b884ed067e2c62112c40b082e1412104c49b14610576517852f033225dc1f0806081e308245ad40ed81da03c4254802702ba1c945f2415d8952009c5f280f101da05742af85610a9631fc0138815181a1f420aec4a9004e05744f387e482bb31fc254815d004e20f440a8359004e12a42b384df0a9e2dca0aec02713d20af41bd8857107a20ac4a08429084611b424284f10c46164445086010c1210cc2e685cf107205743dd8225015209fc56b87d082bb09143b6873b0186057401c86790cda092c3e88569128908963b682f9066a087e099813104dd03c607884a90bb6009c5f340f18952009c0788c87107d03c607680f10ac206ac26684d10a6212a44f480270e761db43f28a4f107a201c5ba827d0436146428b826d04de06bc05c890a8357009c32886ee828f15a439f40f18952009c377865109c6133426889e9004e12a439d876d0f421f94527883d100e2dd413e893104361c7c13780b90176146428b879b0cba1a6c33d816b0b9a162c5c780f081db009c25480ed0952009c28581468353290447c414793d220f2076c833148218a2062c77f1065009e0628027099e051c07685e90c7503b6062814701d903e60cc852a81e3069c2fc40ed88aa009c267897d129e03b407c85770c7e1e0c08e82c705ea25b40428b510d8a010400f85130a2a2ab426c86ad083a195403480f103d20a8a07cc027099e03e44a78805198e18fa07cc94f05f2009c267897d01f1051e0628147004e1924040807f05de24d20d3c731043a18020a3c0c5028e009c324864501f31154076c57709c6189407c80ed0faa1f4c3ef87490e2a1de41558aad09b20cac37486ad0d26144c28a8655044a29bc53280f119b103b60d487e70f021d4438e8801155a136455a85130a2a195405c844901da2cd40d341a984fa06a415582c9155a2654488837d053a0a7c0c2809b0d7106a638c874d0efa04643f840f98fc620dc402879d0e6e1da43fa854d059209f438f8b4f04de06ac0d480bb017211f42228b8d10e2144c07c821d87b21cf20a3c0c5004e192432284cf137a0bd416384e304ba051c3ea87d30556233463385910b422df43ee4147804e138c06286490c8a133c4de82c705ea09742f185310aee189422a82f30fce09cc13b8287191209fc0a3821d0b2216845be87fe828f26f42a5855f1a5e21dc3fc885d028e11344f2421d8e3a1e0426c8aad156a184434986f5055e19bc35e82270c06094410f821d04e9089e52d85e1044e08ac13ac2a314de09d2139c71d0ea21e0426c826d04e6067405c8a91162e1ffa179c27d004e133c4de82f5058e178c271827304da219c05d819d14f62b0c64f809315221e7c30a854306be0dd42a584450ad621c422f87be84bb178c3f188050f3a1da43fa827d04f62d3c488871f033a02ec049854306be0dd4222856b0f9e117c52d83f715f104665c583c0818b09740628d0507e60bcc08c87f3106a1f843cc87650e6613645568ab50a26145432a80b9089203b40d3c535174209d208cc2f304ba03140d38d050a22009c2678119076a1cbc3ca87610fe21f7c188850b04ee09fc140882d0f961ed46018c1701520ef401441a784ba031468282f30c160f1a062c2f3018a009c0d383670fe604742cd41a7834e0314275802717d2047465e41a789d6009c06284cf04ba18fc1798377023a00240d343778c1601cc3f387810ea21c743ea8377062232243a9891e89d70314179802705f215ea1e0c27d156a0f0212ec0270c920bcc12e87330f3213aa1b3c0090df90976013864904ba) (ReplayFast.packedGroup 6 0x252c59b862106ce28c42dc876a8017002438580090dd6014c5ba80270f1600a4039827d07360e343628041003e10e4005845908ae0e24197826d07560f2c04281870a1214440778c1506ce07c42d7897687370024385800900a62dd4013878b071a00a403986c5008209f421d84390dd62444136813f012e0e241978085097a10aa1c6c0290c3504e625f8139088a0cc41d941dd80121ca4315405380121c2c0148053010a1c0c03940538052014c38b80728053002437581dd196e00a45ba88cf16a10e2e42c8622816702cc38241dd83ba00a45ba4389801200bc38480930712151a1bcc009005e1c242a5854d0a8e021211ac8830a9a23dc1b2857d09820de2014c009004e1e2c3848b510d8a00a4020801f01660a3411a81db0a960e2c0428883071a15b437d88f706ca15f426083978a260de21c6c77b0012243c378438b801200bc3848093071315a43724235801200bc38481970de21424285808501260d9a0eec00903ba0e2c38241dd846a0dec2718009005e1c240ee8c690ad615142e386290992131c00486f10d8a007c2ab8c7d129a180430183d3006e088442d41dd846a07741c4838d0bba02120eec56d0c4a0024017870906ce077412285f30b9615145a3854d01090e3611a8389010a15b41bd862509c60024362804103ba091412b85f50a9a174455a860713b2180c01b80610b521b7c081866e871308d4004802f0e12220211ac009005e1c2437d838907161dec1c684c9098e08d41c7c5690a8d08d6004870b18fa184400486f1129a045c01080090de2156c3628041003e31f44f08611046a29121c6c0090c52171c3a5438b801202ca1c4c6fb010a00242ee83650aa61b14020801f128615f428984c906f21c2a0eec00900521c2414681dc86f302e442685390baa28b21b6c483107d0c6e052843a862f207c06d894c862709fc3f243118f12009c3d0430d8006026456f845907fa0eca185c4b509561f9401387d885e712fc4a142f193e220fa149c2f10fc509d6528880684cf214421c423d8faa2d8c3f14231949e27ac61d4207887a078e4098349106106de3ec82d50ff5064e0f1820682a7183c30983cf021228020a3c7db095e1f62072c5a31191036e3c9881f08de20a206ac08f19c9030633286d5088e1114347800306d502d603088a1136900ae0608153016a01840158293007615ac1ba80d5089a051c48f831301b60dbc07241478ad60d541a7807b01c9036e0608153016a01840158293007615ac1ba80d5089a247c18980db01cb1c0403b823d13ea009c2e388fd16e9036e06a803b005615ac226891f0f0e348a060c153016a0184015803b0ad60394059836f069e0e8a05ac02b0ad60e32015c15301aa0a4c01d80c100560e5c1c780b505ea018406d8c711686034a05ac2bd01660cf41f08d0e805703040a98293007602d412b825500c20e6c01540d98c8e0bb4190402b80560a4c01d89c302e2051c05940b58182054c06a844d00560a4c01d81dd18c6064c03081b7138603640b8823100f2137c5cf835f016a0bca0dbc2930076077406082bd01aa036c18681b681cb0af41f383e90c45030601582930182027c4e1815900760ef406a844d01ca013c1db8267103e11bc46942678f2613bc50384ab047f142440d423d8e0a1bc43aa894c81cb00ac14980c1013e270c0b8815305ea00ec1de80e503ba09546348147869e051c00440e580560a4c060809f138605c40a982f5007600b41a780e500a2051e1b6827481cb0354226802b0526030404f89c302e203940e181470462193418f423181aa113406c8081047e08f410c8642828f030404f80e5038600ac14989c302e200ec1de80d5089a0c2c18d80d9010208fc10c8641178a1bb465c8059119e128a072c02b0526270c134831718c5030606a80c107120e3c1af8845089a0f0401386a30a1233b2060c153028e030404080d5089a0a4c01d83bd01c9054e0158293015205dc4e14147852600ec1de803b00fa035422680e5846203641188245078221040138bc50d4610f419f843b0746120c20d8b2b0c0d0366149803b0621030601d829301b2030402780e50e12231462640e5805600ec14980df04aa0c341338c628183035422680c100760a4c06a844d06f1036601d829301aa113406d83bd05ea0f0422682190076013c3c38c69069e118c1f383a281ab00ac149803b01ca238404f80d9071603540a38153009e10d20a3c0d5071600ac694817100760a4c2b5814706ea00243bb4153818210d206ac02b00760a4c07281530716036404f80d511c200bc1b7833b07420304015803b0526039447080d501b2054c1c5802f06de0cec1d0809f06f10e8602784630f1e2bf21c5c3a100760a4c01580e5013e03541c5804f074a095c030842d124e0ea21d2c3a100760a4c02780d503ba318c016819306da2e7c03043a181aa00ec2b58371074e10b4030838d8326095c631438b81b200ac01d829301ca027c47080c106f3305c1e0415381b200ac01d829301ca027c470815313ee15b42b58231809e0f020a9c02b1a5205c401d88e1043103660158d2902e200ec06a88e1057a02cc06c823106f201840c9825718c615ac0a9821884630db410cc4dd004e138206cc03b05260354059821906de036405ac027131602d40c9823081b300ac01d80b31a5205c41b6800906be))))) (q (q (q (ReplayFast.packedGroup 6 0x72e1908327046609620e3c4d50011071649b8a848387142428781ae836716242c783e30789066e222844909561d5a0b8c721100d05be2378820829b26ac30f414b89762ae20a2c72d0872008405280a10ecd050e2ef82e10c5504ae3ed895d0fd9014e17682eb00a5048600481b518e503762b380dc820308540cd40dd88261cfa06cc557103101de0168aa707c6001402880bf145e164461e807681af2d343954077954e0f24152802b037201dc00887730c221e743b488131062207c0f187f5148a3184286850f0d5207d40fd829d0542180c30480f301ea08b420f884a80ef0a940158611040d00b603c80d904ca00b41b9833b01b2014405f8a2f00560a3403b85c70bc6179c29d853f0012076c0eb817101ba095c2e2890107d22a1408084a909fe27e203bc28d005a0dcc19d80d9013e014405f8a2f005604843a3858f041a0fbc4ad80d704aa01dc0044121805a0dcc0d980090676036404f8051017e28bc015874707de01de5428207087a1cb4090402d8056014405f8a2f06ba01dc2f28549005a0efc19e407781b2027c0158051017e28bc1ae859100ee15042a481b3005a050c0048741058e0bb4103843d074211e4090c993103101de0158051017e28bc1ae85850bce002419e807681b30a3413480d902e2048409585e50bce0022090c0d902e205f41468051017e0bd41f189ef02420dcc03c4121851a00240908255063e193410c89bc81b30a3402880bf05ea0f8c1348a2f13de240406c81cf038607342a3898501bd04ae2a081c50a9104864ad8cfb00110366146831d00560b1c61e895b0b1e171c2f1810101b2207c25f883e81b318ac06c41018dc618a406cc357104102fe02e805b057602a456b85c480a30a3415e80bf00a221642db8177015209a403c80d90c8e185c0958121063a256c0a682f702020f0c67d412184aa073c0e683a50296037a06cc327064209540e781cd16360e92028c28d017e00ac15e80d90c8e192c30b805104d22b5c4d5835d0242074c22781451549014606c86170c96191c05f802b01520144450835d024301e4090833b187a0e8a090c541082a33ba028c0bf0056036432580a911420d74323807900a201fc040884f0745014613282bd017e0a3406c86470c96185c05488a100a2050c090800904aa035e18e80d703a9048615e80bf051a0364323864b0c2e02a44508051028605c466281210745050e0d981c712ea0022028c079015200ac14682c713f62f2c22781430a92072c66a805082870cec61e89f91785036605f814301b1055e0e7832682870af40138b6f07de050c0938ad71355050e03084a104ae32aa06cc0bf057a0a3406c8569135622a41f782f500c2095c193831f01ae05c45e5805118e1036605f80d9042a065c0a185c081b30af41468269015222a41f7806104ae077c06b8326817f02fc15e828d02ae27bc1348ad7115201e41f789ad13420bd40918327064226ac12a81cf058e0e9406c89f9073d055e05f86f71151050e1f788a882371eec14087e4817f191c05f864b057a0a340a1811b13f209a40e28c5b0c52171c230411b813e046a0a1c0bf0c2e192c32382bd0c160a340a1826916ca119456380ec828715a410a81c50243185c305812108c631241e181428243137c0768c73001201e41e18a84823727e462d862d17da0b7c21d87d908de1f6a05fc6170c96191c15e828d06ea216468180bf04d2050c1d2816f0256053407e831d13f2070c46b8c5a817f0dd468188590c8e185c325828d023604841328143017e2b1c26d89f918b60e944558156874b002467f8b0a873f18b462d437586ea192c323828d073e247c5fc83a506a22f7467743a580fe103420987a313f227a462d439f93562d5c2e043758c8e0fb41f185b506ea33d45fc43758b7216d41f483e307da192c22886470c2e0dd41cf836f17f10dd6146803906ea002454283a393f230a203dc50b103901e603b807b00f200221d0c60f13fd0d9e1b3882a86f309ec3fb4367907e0db43074357818a2c8215bc88f1041084e53a86311091083e1e9898083bb19245a940b3900e009c3fd4085852200ec2b68197196a14b41a88cf280e718a4116862c8083188424e8a20805f0adc31e84170c7d002e1a487ac80130024017800b1306014c04281dd16ea0de41d08c150e962ddc2e385670df6007c382804100e624bc3908591196e2cdc32289a10936187c1ab821280830024059801f874230540298085001207745ba802f16ee159c37d874b0b8e0de4013878b0e12024c1b3800b13061b14020801f0b2a083c5508611022e0f4c20f8a9b168e19bc12388490982111c05d870a874300240178053010a1c240ee8b750126142c1b3439b89160e362ce860e83bb002437581dd05be1c2a187c67909b1014e0298b750016260c00486eb061e1c2a1c4c645166e082430f405380122e9c004870b004e002437580530e0a002c4c1873900e6191c28888e906ce16bc44582bf12ed014e00589830012009c3c586c50082007c23c872d0e6a183c21c8113040a0f6433786eb00a62d440d2826d052e2e8456f83fd08b1096e13f81a504da0b6c16e88831609068e0d2827f0aaa09c4136813d0a2614e428a8969016e02e423e86551582068a029c27f0e1500a6108825a8017014c5ba8009004e1e2c00584790e0a11bc65b864508da) (q (ReplayFast.packedGroup 6 0x20e441981930b2209420c9c8330e761db441c8af30ace1584127852d031624bc4c080530b9e2a64153819286ab20f441985b906aa09441ac40538962014a230c1ab10562084237843b06f62084415873b13f225c453381f908ad06ae32881ab12c9117e4fc894088670bc4309883e885b043c08980d0829b05340a8442388f22072208cc590b5e08ec2948b4506aa0d440408b41082110664bd8078882f0cfc53e44158d3e05aa208c5890b1a10441e24413923220aa207c8370b9220ea204c7db1056295442940b3895612d405943f3897a130433d43f1895226f21f7c5d518a50f9e23c87d8864b0904608417582ea0c8419282b904b1051623c814487cb183421c43e1996618b21eec0b714d908ce119800887a3132456243cf8ba617dc46d89ae800704e45328003150d0f1e2628b24878309f43f38281192600ac3d443bf806e18221dec47917e10ede08f8268825f04bc3fa43b38a6a09c21d4c7f302ba21521d2ca5b0b15063e2ac85a5031e2912097c71908de10ec30981130872183c1ec877d040a19b43498459013203dc09784ee8747123418d42d985b2268a16bc5d905ae18aa1cbc4bb123a13ba1b4c40f14010bf635981ae85e7155c3ee42e18b06173c2e68a9e83c719240f14283885220a213cc27908bd035630580d482f3178c2c3412585062c52070c4790f89014e2378c548077014c2d7803b0f72008c40f88370a9a28bc2c882f3107e220c3f18281126202dc25484c1089203844028649024a171c32082c710cd04960bd854d0f3a1da439b85910c02068c20d87cf0a0600140938ad681c31ee405b8769020609c429b81e680a716bc011830b177600ee2d78837004600ec18588290ed21cdc06d83d0807716bc011881f106e28bc2d8859100760384029844d0fc620dc409879d0ed21cdc289823480a702b40bc82e100a60a3c07140538a9a049c179883f0c92078c20d842f0c12014c122812485c30b84576812705fa1924179883e85c31e743b487370f9e0b843f140e18b5e0da422680e086d328bc0bc85af0046207c070828f05e6111c41f84a90c920f6c280842f000a014c19040e18afa204a01dc1790206164440287e3106e1534441879d0ed21cdc13e814903ce175433d866b00760384224853704e103864418443072d00ee13e88370a9a030c3ce8737088e23dc6198445015a003c226835f15fe24e43e7803b15de2b4c070414989820522185c81f095620a217ec17b15a90b766258c05088e23dc05b87ac848f223c3e241ef8aa2260208fc32706160c8206acbaf18f100961b6882a8047008c06a80270b6601e41e1811f0ec6137c4f6402383de1644011860f01aa009c41585af06d9008e06a85910046195c3f6402381aa091c16e828104fe09f406a82df0b221844566895d115e0a9417e83690746052c011802511190e8e3fe87b1005a1f1a1b4c7810ee200b43ba42fd8e3a1c340168710848f035412382dd8fb61de43a4871501062b340068ab8848f164406a82df10a60ad450b88af13ae008c32b87270f1a0c3a0f7c0270b5e03545ff41c5907e2cac31540719a0601c20d3cc07038903560d3802701aa013c2d78a2f020616cc2d881ef0fe220dc41c872f0f2a1d8453082fc83df301c2c88247158607ba123c0270fee20fc466880706261f440cb8c03181a14b45fb86f283df153413b85910ba207bc301862b07be0914163817b048d07be2e8854d0206164430882dd0e321df455a89430c02180c0f7862a85bb164430785d10a9a2ab416e83d30c010b762e8854d0206164444f8acf0cde18045668629012a18aa0d3c5910b5e28bc081802701aa0b742718455113e069c3fb883f062220e455a8aad09b2153433786e90dbe0da443884cb027e11242be83a286d3111447b8369074714dc64c41a7913e009453081a70fe220dc3ca82fd959a2ad455683a2834f298444f80250a9a174444b8943159e069c3008603028208a433c867b0dba19b43588037049625a428a81ac85bb0b7406a85af106e1fc45178103156a2ab439787950ec2009c41c8acd05fa175c1d1c25f1422268a17ec72f0f2a1d8401388390c5218ac2638a1085bb16442d78a2f0206115401382fd05ba20fc3f18c2b04d90b761d1876d06221cec3f2854d04da0b7416d84d90cf2174c30083f50a710e8e2e8854d0c0618a40458221156a2ab429c862b10a61c5457a42fd8e321df43fa87f70a9a174431486030442184455a8539192e18aa06ac5b3180e01e45bf83c305fa12a406a85e711121d042918544874305f422684fe80e300242f28070873f0fbc190831f024608440304375857a014430f435d96de0fbc30f4347888a10e427784ed10f605a41fa869b06771b3c1b5430b84662c1a17bc0730d910b8613f81a3194a02ec5408a5b13ae19ea162c56900a22bea12ac10f022e13ba123c2bb0639086618587da842b091c1a38a3283ff17640ff420d8bd217ac004402f966625f40aa802f0431081e16787ea83f718f40aa863a83eb18fc176800883c705f4226850683bf204464089e2839b016c2d781cd14f9076e1488c3882a318840a8861e829b0b140a6415d83b60b0c16288a102b9076e32281d682bb268459b4129804e191425040078b5e252c4458007025205720ebc61f0c4216ec4d041cf8b7603e20e3c4d3038d07364bb833900f1) (ReplayFast.packedGroup 6 0x2263238374810f0a5c31640778086111c05c8a6100e62b6a033c7f50e6a1faa032c7b3120a1f72031c2190889011e296833710f101162d0882280870114023806300ca019c021808719c2155c022804700c601940338043010e3384045808d07f618242e385930b421e643ce80770f420cb43c082c103d901de178819d0ef201dc04480cf858e09b2044c63d0c8a07b2043c2f100ce0194031804700860114043808904be15340678799159e171c2448588819f018c032804500ce010c02380890a22097a044c0cf0eea2df4043c59106261e0406787750116023430480870abe0bba043c077019e1dd4045808701120234304855f0a9a1e143ca80d1013e089a178c31100ce019403180470086011419182f119c10c8e1888785010e0234191855f07090c8e067877506be0d941c7879486230c8c2e383fb0f220c443ca808b011a232c1e743fb8aae2b3a1e7c0cf16fa1dd2191c0cf0eea0c443ca856b0a850c461888322865b1de403b82d5193d0c8e3c083138ef20c8c164877c86231df4188879d019e1dd4045808d0a9a18242c885a10f2215b457d431186260c44196889a8627191c18987a0865b21cc045808d0a9a182456785910b8e17242c387988623022c046832d0f42191c30f859106210f2e2b6819711ba01e2196c77905be01dc429853304d90c4e045808d06250c8e03b8c9e862717442a686068623153430441ed8f1a283425584b5062101de03b878d0112023427881ed09560c420f6c1ed00ef1de4140827d0ee21e040678775005601dc3d087850abe022c04683130f221c943ce86090b2a1e6412e8c9c8627022c04683230c121e742c982c10f3101de067877500561e142af806700ca018c0238043008a0c4c2e585d10f321e5416080770f3a2df41918ce08627033c3ba802b0f0a157c56742f18f0a156c57542ef8ee200ac3c240cf85de018c032804500ce010c02380cf04be15540458087037e06943bc40cf8ef21df4177808b0112033c1e58780819f033c147832d0ef21df40228067008e0194021806305e2338c189879d057a0f3c16382df0f422dbc323839f0c3d0c4e178804500ce011c032804300c60c4c67143cf8116023415e83cf1366187a1e7c64713c61e821e5c2c90609033e3b8877905de021c04480ce865b06e42a5856506590d9e294835988f2254a0f6c1ed0f190c4e045808d0ac2165430442f183720bc42b08087011a0c4c1af8385065b10643c2431386261502191c08b011a2b8a067c0b7019d0c4e2e38ace8613316462e85af0a5208ec2088bf685e30bbc3bc82f10a9606e40458087037e06742ba80790efa0dbc0498b4b0f410bc62b387850a960bbc0458087011a29241c3818b067e26cc29742ef84fe1de20a7c14f02c60c2403c41a78c06162c2f7414f8b2225540a78469078601e20a7c7e50046182c012873b0f422f040a785c5034e01741dd8cbf179a002449284a90436316c5e3828f02fa20e403b82ee829f016c07f814f16fe1bfa177c0df01c6113401f401f8c921e0c00f425d8c92178c0fc401f8c9207e408e85e9003d07e631e863b05d6071a00ec32304b20074040807d05dd07b6044808d13a1074602f805b094907261978457088a0f2c0fc83fb02e30d3450e836a82d320fc013816382c626244194075867e01d20b1c1ed004e00942368027180e124c0cc883f11e607220abc7e504fe1f42087c421095a13b2066c5570a3a009409d882b08da120424282bd0c461644284850d0a1620e441e805107161f443af8313019a043c21b8520819b1f943dd8c5b09ce0332087c18b0f421db404f8269051a0a3c3e88b670f75009641f8171021e20cc41f83670b52169c2c8882b0f421cec3b6802502ae058c0e88567035620e441084330e5a12c421c81130ce219bc36583ef02d107462c8825c82c7152c12e415790560d9c012883f021e16a42d387a10e7613b427785fd0bee05640ab87bb02c619c43658bb902d30dec1978c5e82af04ec1b3883f021e20cc2c8864d00560a3c5dc833f0a5214bc0d5811f054a10ca087c82b102a10a42af813b0c9a0d9c41f8157067e0e1c2d485a705f21e8439d81d10c1a25042798135021e198c3508169019611020e8c83f004a184a0abc83f0b52169c2c88025105620542148833107e0be43d0873b128213cc0ac81350c260a9408786630d4205a42af87a10e761db4294852f0316055c3e8803302ce0e141ff821482af07440ab41938a52339c2e1413b832604ec1b34171804a253209dc171032620fc2d088330b52169c2c88815027606ac12ec25d0a5106ae2b3804e8277009441f88070f421cec410861308720aac159866d0ce21cb434986cb02760cb41a64171832620ac0d5883306b216440b881c905e2117a0b8c83f0b5216542d3882b0abe10a440387a10e761db40c581970fa20a141278171037608ac012894109e60f3c09a840314b90d660c9883f06ab201c46687f6835720ac0c9855f107e0dec28e8807085216842098a15122e092412680c50b42157c28583810a121484200850f0bc2064435586f8832719444158193102a0d5428e80c511d606ac4a7882086ab201c4198007107a0d54288842915e628542bc8af886ab1bbc410833f035711bc21c41938fee201c328882b035620842308833000e20f40b7835519421284081851112a6))) (q (q (ReplayFast.packedGroup 6 0xe561804312ba18b4314807302561fac17385d70b96199421386db0005006603e801881a3010c44f83688117183c045861280fb192c0aa4019889a00640be8087009e0dec14780d100fa02b4071809f113e298406e87eb0e5a1fd206ecac3008626944ae8b2d061e2ba2068c0430e76208441f87f708f21cd455a8439155a25341578cce80fb285c53887ea803311340be80d101ce2a9c00c84e3010e013c015837b00fa0384004842f09fe03744d2816881c304b406ecac3008603743fa87f70e321efc4f08a61156a158433288490dc200dc64a81d681bb010c5618455051e037450b8b2d05be0b94084885281bb010c561873b107e053c31c883d156a2ab430786110a2e146408b85f880fb11340be80d101ce2a9c00c8087009e0a3c03e8b71006205f422680e709c600ac1bd80dd107e053c0b1883d0742142c1ce8395032620ca06ec04315860a3c553821b08aa03740708a1705ca0b7c42982b5021302b445780e30ce601bc05486990d7601840c381f114c603b614e82a3021229ba070c0431586086c17c87f50f7e26945308ab50ac21994370803701c218ac4f185c70fe603b418e8bd10b22183c3088609022e092c65640ed848a08bc2df40e1858e189c514831c81bb257406e862c81a3021c25480d101da0b0441f895d0fe9034614784d1089a05f45b880310952021c027802b01a22574314862d0b8e03741528aa70c221e7c4f481ab13b10376163831d0f7e0914223856104d606fa068c4d10952053c41e844506be1444285883901ba20ca045c043113e2ad41b440878086021c01387e5028e1f8c1478173009e0384309860f00561ef438a82f90b4e0da40218ac30c260abc3078205054a1c5421d8a61156a0f4404f8a110cde09a431588490316088a043c7d903da010c06881470fc60384309871505f212a4045845708b21f94043815283db2b0c02187d901a211340a387e3051e038430982a50c1e05f438a802b05f207b40e8821107b61f942d383611402044c396421189f6072a0f6cac300860344226817d028e1f8c38a85010c921f941b087d281c3051c3f183e701a211b40a387e302e600ac3de80270fca12342458ac300861c54061837b01c2131c26484a90742106c509884903af2abc33740d18fb6051c3f1871506f601e43e9832901a105ce01585610f79055615e802b051e05f4119414782e600ac0aa81470fb5055615e864b0582075c0aa8990828f1f643e982bd051e030c17c84e308de051c3f281758c8e054430f8177044d051e56184e30fb2051c00688b309de01cc544833482e7010c56182bd004e00643f287db00f2094c3e940e78862124427f40e180862b0c4a18a6100e60f44060408b8c920a3c0be81c705d60c841528aa7086225440f1404f811609fc01580790652324c38a837b02e6013c06887da809f11340be802b192605cc045827f01c20a3c073804f0832159c3ee85a103da1f940ba85c71372180c122896a82eb00ac20c85670fba01e41b78549036a08dc2c48c2082ab01e41b7802b083205f414781550a9206d45c88b2882ab11340be828f044a05541208b0882ab11340be802b051e2d440ba815519aa0e7428241ed8c9204740fc8b53044a2d42027c6ed1586010c073817d00f21c54015828f06a214bc2948261023e013c32487d906c21f92073c44d02fa182c03c802b051e039c55382b904c2098c1a783e3042203a419e86ed072214b2073c17d0c1601e4015828f044e19243f280e704221bb412387d903da301c1dc8c3e848f2b0c021871506c1084603c84190ace17141a783e31a45039e147802b02fa089c324844d00f2084418e82c717962e441238351066e1bb42a48419064a0e6407342478fca182c12388970fbd091e1b78d2b1a4615242c285bc82e7022c13f802b051e1f8c15e81730fb605f4123417380862b0c271808b04fe1f8c0158c9300f205cc3f28253801a094c2988083159a199436a87e506520dec565425389c61f7c129804f028e309a129c5090a221f7418487e081c3152c2aa84190fbd0346021848308722534559860f0c260f641028cdc8117010c015808b0f8e01e419487bf0f7a1c441bd80e10fa2009c3e2846f02e61f3c21c80d115662ab455a8cdc82e7009c14782bd0c8e05446368177023d038601588cf0f7d022e03c802b051e05f4226808b054a2a9c15d82bd04c61f3c07189250e6a1f142488cf6811700ac3de817302fa0a3c070808b048f192c119c61f044f0c9c10881ca811700ac3e2817d051e022c3e881e30c9207440e5408b81161efa070c079005600643e780e103da017424883b91879038607087c883db0d440f640e18a3a03844a6417382fa00ac3df8079051e10c42178aa7044e1d7c03082330fa205cc4298a2b0b8e32a43e64173886200ac113875f00c22a9c217817d051e1f1412383270642094c10880090c3e05540e88172848f2b0c021802b051e05f42178431154e08cc3e887bf0e22192c1b087ce8467192408e832704660c82113c28f02fa113412384310e4a01e41a881ed0056089c3e7424780f20d44297852904ca0e7407442278b22091a0f6c1ab0a52008c0c940e19586010c3e480d1004e1f4430587bd0e220dec246848b090634b4460861114c20f444f0866510921b845c4866e81a303844a6408d8abe2462045c2df1149) (ReplayFast.packedGroup 6 0x93c443820f045a025417f88b5060a183406a892f13021a7436f83f9006e08ac0988135088d0256142824f045a158410788870906060454d8af9125e0354306869d060e04cc0b582b10dbe02541fb8229056e00da158c285049e15841168181125e18341838133041e221c54d80d50d3a120c0b580cd15f2111422383f5019204041148938845b0acc63d4181845a1584142820f049e221c241833900d604f4099814105a60c1c30682b113021394066868103020dfc2254181850a093c2b089a90301083e2d3820e867308b452d810117160332115c24f0ac205ac19c822b056d0ce62fb83f90c22040415880cc831b16a40c68610856f0a2451b4039832e2bec296859107da01e4601835101560ce419b8b6500721bdc60b846900f6150466b85c70bc60adc3f187f510a620fa15bc2b7111e013e02787d8870b0eb423b845686eb121c1c64373881a2d7a1b4c09704dd054e05381530d150d8600a8011087d03de04c810701ed0d3e237892c869b0d2c55d4347878e01cc096434381e21b8211bc037009a1b820d9c0270bc6150c2a0837106de06cc0dac23703690c5e1b98b9a85fb0ce429442e182aa0bf214dc2ed05350906289824080f70af40288622805f206401787fb00f6207c18b817d0b420a3c30882a5023e09a404f8a4b040f000c404407b851e0af4011875f02fa0542017c7c5103200bc103807b054a06c43f582c90fb101ee40b804100f5081e40c881f17261faa017c81909c60c5c3e288190a1620742718285049e0be42ae8723005e04ec16b8b79010604041038305002e18b427480e50c1100be3e28285049e1c8c01785910b46169430f82a5146206c418388730fd60b2c166816502f205a406a881b05c22be2017c7c50aba24bc2e384e305f218f416387d9005e302440d433d8bae04b2104c94b041228820d6c1090d6206b219ac6d302110cb636b80cc864f164c3ff429185222e5a192c25b02590c8e0a682ee864325c4414431d847614ba189c95f0fb90c460d887c882bf05940af8c190199074613f81a303a2275c084430f829a0422185c1470199069e08080cc80ef2b0c03b40439586010c0d342f18086280a177cac300860fca170cac300860fba15cc04315860b8210ac0431586085214bc04309ad039602180e48427010c561821282972b0c021814a828b2b0c021814483472b0c02181a2846b010c561823484f3010c5618a5c8273010c561813881832b0c02180c084d72b0c0218b1084cb010c354426380862bfa130cac30086107212fcac3008617e212dcac30c65094e56180431719091e0218ac304f1079e56181e6848b010c26c411980862b0c08c424180862eaa11ccac3140908ce021865a845f2b0c0218b48844b010c5618ba081df2b0c02180ee84472b0c58b410b8086042a10dc04315860d82108c043131907b60218a0083c7010c561889883b3010c0ec41e1808625ca0ebcac3008613d204acac3012907465618a80837f010c5618af68357010c57a41938086289a0bacac314b105ce561833482df2b0c021834282d32b0c54c4163958629ca0aacac30cc1054e561865e829f2b0c32c414d958619720a3cac30ca904b656180431091042656180430cf504060218ac30cf103c656180430cc903ae56180430ce501be561804300dd038e021866281c3010c33a404d8086013206ec0430ce10356021866e819b010c33640b3808610aa045c0b30ff9021e06a860e80fb313c41c4071804e0af4323814c80cf15ac038404f90a61faa011c2bd0465006615e828f02e9000e015828f0006009c00c82bd00fa05d200cc087000600ac061837b0032009c17c802301c2009c185802701b60be404540238086036c02780230616183c55682af0b4e227c0334023809e036c011860f155a0abc44f80430b4e019e02686cd0259013e06d80670c260c2c011c0431586036c40f87cf0e6e0374414401980862b0c013802b051e0dec0be844d0c9200641528aa70862019c1ed81e3095211b4309881f0f9e1cdc12d8459087203d40e44019804e072c08f82270642074411c81c70a01000e0018019010e013c015828f06f6033407180230212090c28b804315862cb44d28a61113e146428886650cf61b540a3865c80470dec01182a5154e0eec084846d18f20b7c4ae829f095203ac233402386f604240a7809f04d201e407880230201053e1bd843d07ae010c5618a61134a227c596832f0cf2199442486c70daa0d3452c8509028f02e4573412f821a0d1a084cac300860ad4596810910521c9c5308ab50c26183c64a8ba8825b10e44a6832f07b20d32084c04315862cb415a88b30cf21b1c59c889f087212d4197873100ee0d32071c04f010e006400180cd00560dec0718a0b01ce11b430b80431586115415a8b2d02120b7c4298a17115e171c33985890d320784076410980862b0c3f68a61087212d4332887b088a250c36a836a81cf0af41c58a7f0ebd038e0018019010e03340718827119e1fca071c0190006033401589e90a1614445db8bbd03561062066c02b004a0334071883c819b0af414780cd10d609a403c8c5d020203c2066c46d019a29fc41940e38a2220e4015850b083206ac41940e18fd604bc3f640038032021c01580c305f20dec0218ac313f2000c39d87d1105620840b787f701bb2a2425b825b068d)) (q (ReplayFast.packedGroup 6 0x36c45187ea8083010440c802f102e003c3fd87230fd602241528a3107921f6413e82c912220a7414f830105fe07cc04d815e8113208403c87d90112003c3fd87d904fa1d5c4884089805e02243e2819703b622840a886230a5e0d4c0944089805e205c00787fb059209f41948723049e1584604881b132a1d1447f8017033a06840cf82a702d22be42e3890d0a9220241af8ac904bd015e2b081c08083003c3fd80410f5e1f6413d87ea80831fac020802f102e003c3fd87d904fa0b24488830105fe0a7c14e850f02ca026c0f9850b0d71010600787fb0566010400787fb00ae022428e881f054a11b406c86230b2200bc40b8481090a1c8c0ec80cd0a1e1ab4349800f0ff6142c3ec82c912222c4c0f480ec80af00bc40b805713fa003c3fd804101861c8c04681d901ba1a2421d80a7012e24443ec408d801e1fec044c2a70fd501d61d9844880e31644046404f967a03b200cc64716aa22e40fa400f8e46013c40f80750fd62ab401788171566006440e80710082206404485a701aa19a42c887d9019601e406d89c5001e14bc295833f06a211042b9809f15ad003e2c8881b005e205c0c5823b032e0bf43e28573034a06ec0de837b04e217fc4bf800e811300bc0894041805e0102038c531009e1f6417c802f01b60224017804f01b6207c03a87d90032207440b8071033a033c4de84a9071e25041034071809e207c017881706ee027c00c881d0bc62714049854306be1114224819b095202b4001828f137a25f42278b01062a302a027c07105f21f64027853101f601ec236808881f7006440e8071104203ec073802f102e1d5c52640fb88da0be403887d9009e14c4044c821005e205c4fc843b134a24c44a0812f09dd013e0388821103617440274071803220743238007103208fc32385e316aa02244be801d83f6048200cc02f0aee006400e8273103d007600c802f0aee205c4ef8071104100663ec802f102e03ec40f87eb119e0af4017882116de191c1ae861f094216ec093812315ae008c00e801904ee0b1c0eb40fb805e205c03a83750e4614643f58517096e2acc12f859f1551032e2a6881a813b00bc456881680831684089402f8232207c04e881902ba208402083c9146200bc4f181c71039027608c881f00820f24518804b03ba1fec2ab85a3069610e421e846d07a6027c4c086010a1614843e28a5b103a143c0c58191071609a435281db0fb209dc3ab81be808307743fd82b303ba1fec11580d900821f1414880cb0b220e94017871f1032046440f84e30e46142c287850d103a28e4322882105ae0b640758109025a08bc34c86a1029a096c04e8304808307743fd822b01b2032c2c883a5005e1c7c40c8119103e138c391824f036224bc18282a50a16143c286881d0082191441085d905b203ac084812d0d321a840a6825b013b05ac05080b101f602720ebc8670f5d032e16981dd0ff608ac06c88190232207c01784e30e461c7c161846d134210e421d81f1068a035406e869d0d120a443e2824f060a248c05080cb03ae0702148c119103e07743fd82910fb21d5c48887ea858707743fd802f0e3e046440f8723166e20843f588af159a0b64192429188da268421d82c3013e0a42115c1dd0ff60acc08c881f02ba208401781dd0ff61c8c45789e30e3e207416c822f05fe084615281c794fe11b44d08439067e28d209ec13d045500be108881f005e077432781c70fd508460ee802f0c8a0842169c1dd0ff60ace13e87d8805f0b1c017863f03ba08460db8820823307743fd811905561faa08cc61303ba04643fd41ad8ba229841b285390a2a06b20e3c1dd05a61fea017c1dd0ff61f6413e8723005e207c10887ea805f0acc41081c7005e19140ae8a83047e2062159c1dd0ff612a446187ea805f12a41638391072a12a431b87d90fd600bc3e282b31032142440d844506be3112159c1dd0ff60574169881e805f07743fd81b90566207c0ae827b005e1eba196c5830a2e0f341fe832d07610e560e3890910410e463168820871f1f6449887ae856332540f641dd8fd60e3c0ee8821056218b426481dd10420e3c15888af0e460e32158c72305c629841c641f9898e0e320eec2b1103a144440d811d8c9207e40ee811d0bda0022158c391056220621c8c50b103a097411f438f903e0b0440e87250a16206204ac3d1071901d63ec82810f5e09f43fd80031012157c03a8095103101d63ec827d0ff601d414087af02fa000c13f87c504ee182c0cb838f1036247c2b48b7d008e02fc51783ed0a822a9c03080d304ae27ec3248caa871f1f6413e87fb0fd601d451288210562144440e438d959a0dfe080824486732b341228a6107a2040204ac5a1012a291203ac0750f8a09fc3ec40758c16036c1da8819032e1f6413e87fb0c26183c152859115ae01d429741138cae205a02ac11300a902562d0818b0e460084308834914960a94100843918c2027c287850d04ca075c134809501421fec14787ae85a7009c391810b0fb10ace15580950c250ac6013815d003e207a116c0bb04de08ae0a08446841f10f463080a683db29840808ab5019900e614680388303296c2e7812c82c711cc4a04135934e13b4307861302c60f540f641338d2a03da08cc6110e46182c0998ba302321f62099c5a11032164404a8b7d0f89025614284830ac2) (ReplayFast.packedGroup 6 0xe942d285a3100e1cec11887e50e3e04620c1c1c3016220cc0c1809706f6138c2ab88070e7608c43f2871f045a0f342d181e6830715dc52d818284270aa438d83068307201c3f28509030504c609e8131060903c61248cd1002e2212058c1eb012e02c450485d90bae1fbc60f87ff06f6138c16c8335020203c434d86d5042617ec3ee827d0666112438f8707110a0c12109c06f0d661ffc39582130fba09f438f825a84271ffc10e873113021f741078187035d02c62e381c3012e0dec05887e70ba2175c2ec83d1066a03c436a82c903f61f541178843050e326c10942c98666273a117c71d0112285a058c0970162210444f837b09c60b6464885d1032209f43ef4191866a1a9c26385d90c4e1c7c0c840b18aae0b6429881c30aee025c1bd822f097e230c03985d7016108be16c809703860cd435385d90bae07ec44f85c706f6138c0c881030425064608086dd01ca0642109c859064a017c5e4419187760d2c39885210a1e0642108c2b3079102c619a86b7078e229425f82d50161070e0e188ea832318244c0824d0321070e10882c9113e298416b82d90202084c0e1882e8427164c0728c1b10be1c7a108c2110aae1ffc5208c8484230ebc3998803105e1fcc60d862d14c2143c2648acd025a217c353871f04b6012c1a58731074214820e1cc1f13c5030636e83c2812f08c406088150abe0b440e1821110720d94564857d11ee04fc403873b09c6084c19f843d087231841c08383012e031c236841f14fe08bc28982a50a2a0c0c0a684148427030416881c3042216bc53e89490a510846118880717c615a43e882110361070e11881c2841f09f44ca41c381821fdc0628833100e1cec21e87e504fa09ec1b4820f04461a120c1c27d13ae08b413c40c185a203043fc818304620f4a0c1c71d09c6182c3ff81830fce0b8c0e18acd0692157c530843913b6084c63081010db2123c0728ae083870b8c38e862702ea0cd20c1c3490abe1c742bb8a611496318431583d10bb20cd408086b501ca060c3f340c18462070a058c34d018202c422341759496299c0ba41c385a2070c1e9c62b0b8e22942d783cf86ba01e20e1c1c30c550f360f3822f0b4a0f2611b8606878b0d3414b825b060211ec38743c381ca0eee01b822f0c11070e168877303850ec61a4892d070e3184212848e874326040c841c38bae15dc27182d9066a070c39587ef101a1f74461827d07622fba0e1c5d90bae0cd408486b107421fa43eb827b04fa265438f824703850e861dd827d0fa61c541d043bb913e0ed41d087d2876b227c525836902e90c9642c832485a30b4441e88110fe6306c457880305ae157c316873310be1f8450b82b5025a0ec638f84431592096a1d0c349115e0b5c2af82d918c210f4037812d0202039435d8183948a060c54a817485a30ec440a855f100e2f9c1d082d1151a0ed21dcc1fb0c450ed6403873b04621f9413e8519045a1c7c12fc51704bd0e8629884e314b6173c1d04131898204c422343a18fee201c39d823106f21f94061827d0a321c7c4ca822d1222145c12383a08763172c0f543af97c2278a09bc09b026e0ae21d6c2cb15b9044e3ed882511aa044a0aac1550ced0e8605c82e0873f059423a88d2827304e43fe439d8ffa231c3ed42cf8b8e07aa09cc82b059e1fb205ec87b017902c6058813887330d8c25e844486f30de4403439592be1ea2120c2410b1d02ce059826c87232034597882c871f1fb452a887e8717230c51f8628870b22945988c1a86f31f941bc87ba825305e42f1812886ef201c14287d084c712ac1314375924220a2169c23b05a609a21b9c1f10b190dae03c852f05a60d445fb400f801e26640af435d83e6161a1a9c0dd067b1454289814c866b176419e432993c2275419e8628864b0c942c3432792d218aa192c1f100c10c6e53089a50259004e290850f0402004a18bc4c90719085e12b8217195507fe21384b50abe10a454788bf113e2984223813105e207fc0b9431593b601cc1e88acb14b60cd212ac255040a0372188c4a9047d0bf611c82fc861b16642cb80cc826b12bc09a42fd8456018217bc61f0c3a08ac44d42f5890a0c6a169c15f185a003a164c32710050b0e23c835a856f0c443ff414b855618344a687fe817b0fd41b586d50d22052c05e41b786d6029c34686d4813311bc28c8517087610e41c28459013206da0e4ca670391074605d81d08567180c1ea8606852313241f041dd84960772144c4b505ed09ce02d8b56838f17b40e3426b9a1a2e6a0cdc6470335099622a84a0848311541e2400f88d2003a11fc465001d08e624c800e81fb03f4007422b892e003a10ac4d1001d081e24a800e83f7124c00741f58922003a0f9c3c3001d07c61dd800e83bb158c10a41db88f20c320ecc565056d075e14488e2838f020418b41bf8aca28ca069c28d01a5004e0098264836f005411c419b857a0d72002c005073d05a614682f481f316cc07c415f88c6003a0a8c46b001d052e5328458825f209441b8473194d04a61b9854082331434287825e8227220c12040fb895623ba013c0270c26272c21140db887210ec052826a81b3201c521862a819f12e40a540cb804e003a04ec22301c9023623787fc811302e40ba4041875e0eb4185402f845a04b2007c00f005e06dc04e402f8082207c017800f0ff6)))) (q (q (ReplayFast.packedGroup 6 0x1ac09981b901ce11b4467892d0fd104ce2ab808313aa2784096810102121a5433386b1009e00d4098c8bb0fd1049600380510006022c3ed880b01e209fc3e380f5161e01ea078c72701e101ae257895d00d5044e0b988be80d712bc0354051811601443ee87ef016b2edc4ae40518116014438a87d30fb62b340068083021204b43698219088a250c0ba833280d711bc4ea806b0651014602887a5011602d445682df0f5231dc49840b58f62320c3f64051819202d404584bf01e6086461b8a250b8e01445de404f944a0b9450b82df009d03d63ed87ed144a209205ac08b01ea02d40798c37184e171c02840b586f602d207ac007011603d417c8cdb19e2309425a893103fd03d604580f501e630dc2e385d100a22ef46134051800e01441e740f5800e022c07a846d00f6309c2578bc481eb03d413384af020f04ac4ae89410fad03d63f687ef069e1fa2079cc7717d903c641187db01121fb2064c08b017b27a40598219119e31da05ac9db114a1744313812b016a1f742868314816b25741ca40b388121fb2011c007051e008a045c0070e4a022a057c0f5015e1b4204cc22903b10236162800681130ad44298a1701120cd2045c0070582022c0fd88eb097e27a2045c933000d018e258821f09dd0106237810f087212ac4b8896710f603240b8401193ae09e2003c0070196004402085af00a6057444f806308de10e419f831d075613e2031c7fd0fb609f408940538bc605e45be8589036a024c4868ad8808301044c780530082001c065808d18ca227c05985110fe625c4131820e80a70104003801102ba2fd2020c00701960234008815d0a3a010402988030116250404c4053800e00440ae8041011a032c298843900a602cc10c8063127a250427680bd088d02ce21d84390956043c4b3887b02610106003801102ba1ff43ed827d104e1c9c29880cb011a1fb446a8c8b0e3e145c28c80c1054e02cc07a80f301de0a640208597057102ce22d858105450236008800708da0574065808d08de209c23b8b3f000e05743ed827d104e1c9c29887ed11aa322c00380cb0a2e09f428c80c1054a0a9c14b862301de1abc2c882a303ca15fc0c040118022001c05a8577019603c439587ff10461f74293846f04fa24841b4843904da014c08780b3065e061c0aa40f18022001c05a80cb020e24b407887fd08722484284871d01160722078c0070196049444f843908760d14078850f043224f459d8a6702a503c600380cb024a15dc312827d026614c4078413388720d1421d892d021e04c64af897112b20e7c05c81b6824b1c9c3ed87ed11aa09f421c843b06960d14284850f041e0da4060822305520a9c06641078022001c05a8577019611b4046846f08f611dc39387db0fda23542ab827d0a12143c286820f01820a94153862301de03342c882a30d5a2c4c0f440b3865e02ca078c439068a227c0838509125a043c2d284ab12e20cec07841079082014c2848b13073e043c13c81e6816b004400380cb020e1cac3ff8823105e1f74237827d08761464029810f0a4e1fbc05a826d06d2144428b80c1029e051c153812d061a01042e781e50b05041e00880070196155c44f8c2319b611bc087850b10061f8442f8ae500a60f1428f8b13025900460038645002203de104849d12950046003864507520e242c880cb00221cac3ff882f0fba149c13e85110a32145c107891101820a9415482a70c4211b448d83690082116c14c813681830eb43a2829f01ea0b82008c0110a16200a008c00701960ea41c4859109c603dc092892d087600442878439069a11642ab8345020e03d407980ef028e09344e080c0824b001c065864507121644236847b08ee188415281250aae142c3f08ae505fe05241d2824d03c503de00383a90712164425480f7024a10ec008850f08720d142ab88710a161f84572891106d22c4c09f830e81ef001c322838908da328431083e9054a140c0ac80f7024b142c42f40f78602142c57240b582ca0aa4180407791da029a035c695087603dc22c4007816a01ac3288007024a1f54092806b02761ffc38e808b134a01da092c133024a02d403586510276258c0984133824a02d403586510276175c4a5813108da2de444e84af1242116409983468263252c11c822b14622882092c0b500d61944003806b0276049409c862a824b01ac09d88230ffa1f6c1ce855704fa0b542ec872707a206441da831a81e32cec06680c989022a4a05ac06b016a04ec1c789df185d02d609d8a3f1869012e127804b042604c46758af90566084422e803705960d0a025c5d51106153412782130262040434d86dd016a012c15383bb060e080c0b581c1024a032429b8448816b033404b821d03dd025e398823680d701ac04b80b5050e021442140b580d6025c05a80f10612159c2b68b2681e308c403580b503d6171c45285af0b0e0ee40f88a30816b02d44038a3f03d502d6035809706f6138c11880b50e7620f43f287f70a22145c28c871f1222265413d822d017202c40a6814f028e1a7c357830d01e206065bd81ae816b0e140f582311826172c2eb85d90ace1ccc3f087f3039e269405a833502061a5435a825b12222654076804b030e07a2058c5cf14b60604084814f0da602e4199844880d702c4403806b030709f43f2406b816220cc2ab818300d6) (q (ReplayFast.packedGroup 6 0x202a09ec06b019600ac04283bc8267257c074412f80d604bc065411591060402048c7d3072a1fb2035c06b012202f409980aa812301ac04881150fee237c403409180d6045441c873b0fee201c01282ab09c6228c46683ad0a26123412286930d5a024428a829d0542051c09e8a6f14ca2cd4129411580d6045439787f1100231d4556837d00d3298400c806907190456035889f036e1f9c45b811482b70b340ad406b80d6070605580bd0246225a035c06b0fee1cec41c87e5048a08b4130406b80d606fe44f8338837b07cc1694199913e07e202fc05f145e07c44bb417997ee25da045caa700c2022c0cc836b04d101ae0df83d1192a2ad417c81790e321fc444b81bd03da03544f0806a837f15343f841bd8ba22e1a0dac1b502dd06ee3e989a5056101f65de807c836b06d441688330fde1cac0dbc5dd012906d62b785090e5e0ce441c40558e6a015439640db88f21cb428780a101b504d62398134835b0cac0b3c2d7003104561958b8b0031042e39d87e502161fda088c1f302bd02662ca88268067192412b829b19560834105402382ce00cc011842d0c26044408a81d68047298401981ad0046035419a812d0c56088404c40238992008a0c0c22d030106be64a801882cf16a412586110402059a0d6c5a7084a183c1eb81be8037275c00d4083810604b455b80d4834f130c03681a6834706940d185d303a209c20a1c513046905062a68291028606b2035c5d10c52050436182e9045231ac035419b8992288a0c9cb2f011906463f789bb0fd9062663b88f70fd1060628c825e82f30a240394005800a0dd2097c005025d05d60028a9682e30014190416f800a332a012c005004905ae002840e82cb00140e2415d800a0a0a05fc005017d0566002823c82ab00141b64153800a0a4a0a8c005175901660028058829f001468c413b800a33f209cc0050f5504de0028242826700141ef4131800a2efa095c00518f1049e0028bfa824b001450c4123800a30aa090c005169d0416002873681ff001432740f7800a20ea07ac0050c9903a600287e281cf001440240c7800a1ee205ec005106d02d600288288157001441f408d800a204a045c005094d0206002883080ff00143e74073800a1fd2038c0051052257c3dc406d8b4e2da2035c06d0442084201ec9e10c2226945308019020207f436e83be80630bc4279402394d618b200ec22d023100661e881ec8013004c3084007816a1f72002c0070062191c002811d0e4a03dc4c84005800a001c018819b16de191c06582650246008c004801918ca2fd44af8c6e803300c40038b6f0336032c13282bd00b600143238b550032096451d81208013001400380310c8e2dbc0cd80cb04ca048c011803d10fa11b42d7801d0ae20022028c391104500262288439067e101c16e84ab10a100160038031033621f45b7864701960a34002826500c2085c1394005800e00c45b7864710fa0a3400282eb05da002415e812715ae26ac0c4820d0c750076003801916aa191c2f1801c80630144018806b000e0af403880731072144441e8a7f06120bf42b98a3506a201e2039c071011600c40358007057a01cc001803f089e01ec450862308da0bf40cc8a4680f70a3c0bb80a901d101ce035805100621f443f2827f011620ac39d87bb007a12dc2288931016e0bd4259844906be015c40a8567086a0e9c03f80810816297a02bc561085200cc0df81dd067e1824434805680e3014401887d10fca09fc045856100d61474415800708de248421c833f00e220e40d28511107a32c453e8529031615cc0de80030f76031c1384071905614742988040806301440358007057a022c41583cb011a2b5c1468839013e248401885aa80d7014454e8051000e01c400187bb06f614c404587e500d61f4413f882b096e24c405b84b308922bc408486d3066501c6045805100d61f444158007018a20544758429037e1eec4ab80e680d70144003806b00e201ec54e4071800e11b411c822b02d2027c22080ab00060312035c00700a21f94045882b08de10e4062800312be1eea018c5af000e0bdc0458051105620545f184290ad200c40358a7f08da0bf411c894114d212a45fb83eb108e05444c380fe80bb0e94008860280a3022c05e805d000e0a3c15e80c300a2022c17c8a7f08da01c417e8a3503320cfc481407180e212bc1cb807309de1164082810f02e501c625f812a8063152c01881d3082e0e1a035c00711360afc18c837303e2023c11d81d480bb022c05e808b00a216bc02e807906ba171c61b80f280bb014400382bd14fe11b402e84af12862504184806b189e159c3eb405d80a2001c15e8a7f08da16bc045805d0f4a227c3ed87b10f8e2e044f084c3087210ec19f80a1014a29f40c5807104a2202c55e816711da0d04125819f061501c63ed89f3104a06ec44b851504960b9c0b7405d80a2022c00382bd011a2b5c1e58125182602ac02e8127179203d403880c8824b001c15e8ad7032e073405540c9901e1f5c51287e880a301443ee87ef011602d2028c0c9000e01440018557018604940418137024a001c0288003010604cc2ab80c304fe27544f081010cce00d446781308267049400380510006155c0618083026604de38a87d30fae2b340068349085204b408083870cce00d40c78193087104ce00380030186) (ReplayFast.packedGroup 6 0x3617c802f004a003c025800d0c1e04ac0a98a2b026e01446418064801b009444f8043016627a45ef800d09720e32021c05b113e009402185a70b5218340798007159a0abc08380cf01aa0c6c3ed405b85f200bc012800f009601440598bdf119e303a028c28f16fa03d40128043054a014402d817703950146147805f0115010e309812b02a6214c16f85c7151500be44f8074802300440214023800e227c3fb87e90f7e008c3d4400f805e032c0078050805f003c003877311d62f6c3ad80d70671003e007802f077901b60cf81e8805f003c025800700da15d40178091025100be003800f005e020a047c89301ad01b6003804b001e14c40dc801d005e09740a38479111e24b40208044805f227c10d8356801f032c007802f113e01b43fb87e70fde16b40d6406d80da201c5c9883280db227c5f8806d0c222ab4044cacd022e0062036c14b0b42307c15b402f8196001c00781b9113e007419c80278216201a00ec79f005d003e06580070ee6003c2c880d70c22183c08b806d004e0ce415688330fca2ad400e406d8196001c3b9800f0b22183c308811701ae06e401783391066031455a8012805f183c30881170ee61fa43f78ab50692004a007c0cb113e003c013833910661f945568ab515620072013c007113e1fdc3f487d30fde1efc4d28ab5192a063c08c400f81960be4013800f08da07d4103886b02d1003e146807903e606f415d800e804f009402c806b119e03c2003c04b000e00bc01380cb058600f606585670bc603e44ec890d0a82023c1b8836f0481009e003803d024a227c1ad848d004e0e2c5308316807b012c0178567007a1062013c0270fed00f6003804b005e08c45be80850b2228bc081861102b2227c1bc88af004e27840cd837e805f00f401780ca807b001c01e85a117f900f6003889f010e18442718159007a23343ff8089100d00be00383bc804f001c3f38b8b02cd001e017804b000e159c1e581b30196223c09d833f07ca009a028c75b111d00be02580070006032c08e8191113e2ab4036802f0c1e26dc23f87db10ea1ec406a809a805f01142d083130f65001e025802f000e164417c80030c22183c44f811700a2138c01e82ad067220cc3dd87e50aae0e9424580b701aa08b4578812c800f001c00182f9009600bc44f81a900a2138c01e833917a9019e2e5892b13c60a54196400780060be40258007113e01d4271806706b20942033c89f007a086c03340838f3e223a03ac025026a086c3f640678e761fdc41987bb0fca253403680b71262112423f8af104de2ab40d540078096001c017c56707961062003c003113e0dec03388c1000e138c01e833910661eec3f285a102fe2ab41d283a3012e035400d802e80cf012c00182f900a201e4033835d042a171c03a898911f100f61bd87f70f3e1f4c3f78ab5192a155c01e4075847e057c5b280fd03e205a2028c05900ea0142003c025000e183c308811701e6227c0288aad159a066c64180830fb5001e3cf85a1000d026e25e822510cd02462c8888e80d701ac3f2407580ea20ac4198155129901d6641806b85121f6a032c6570f6101463dd87b1119e1e9a025c0650096031c05e807501d1012e03280bd020a01ac065809100ca01ac02880bd00e6026c073854d020a138c065837b110614240408085009601fa04dc1050196000c048c08d028603a2032c09100ca01ac06584790872183c19f85910cf9013639a84790c1e08143f3832b0876038c026868b0db6076c0534091812201ac065809b113e11e421d8735156a04e4653860f014a0284102835281370dec048806500d6032c0618085113e026c23c88df194e1f040d187d4813702443f887190fce1f4c3df854d06562ad449d81a5031a035449f409180a201ac00f806b0122032c04d806d155a11e41b08ab111e203743db88350fc202bc19e409b80d6032c45387f280eb02dc03a409180d60144324806501960a3c0be847908761cd404f82a515ae0eda032c06b01960ef4032806b01961a0c23c894d08721f744068341046a20b2032c06b0196000c2f88683155a019441680db0f69019623c894d0f661f7403280b70765014603580510122031c05a81330195024603580cb0122026c028806b019620943fe87ed0e4e1ec403688a3055611fc55683ad02b60454066409b80a201ac065809b113e03bc41287ed0f62202c55685150289026e04d805100d6032c447889f01f620943f687b1155a09142d3859507461cb436b80dd03b60cf207dc37b0a3a0be406584731122081402a8ab30b4e03743658b85087103be03580cb012311cc02889b711220814048889f0b4e12ac4b888bd08ae312c198851501dd026e0358051178a032c0c8868308e62acc4db8891040a256425588bd0136312c27683d506a5014603580cb00a202f405a80fb021a064c0428126821b01440b740fb80a202f42a680b5018601ac06582f908de001408780e900060234031815d09e6006c086817280a3014409e806b019604bc043819508e62244036889f01f622f412a8a6506790146028813d00d6032c0018573111e16441b341c389e612c417840558e322ad402a405180d6032c1de800300a104f603580cb027a065c44785910a5e0cfc0358b21019504f609e806b036f01440654147828e2032028c0510a1226ec41241479376))) (q (q (ReplayFast.packedGroup 6 0x241bb8019037e002400380010fce0a143df4009800e000414380070002006c0068009032e02142b48047059e09aa004c001000e008c06181b900262ff400785a10c22056413e800880270bcc2ab8b60801f00040038023003608c45fe862d0b4218440ac808f10e202541e0400d8002001c00d823101b209f41c987de80171f0c13f87d6800f001c00087a5000e0be400080c31926055c014802504fe1c5419c400785f200040dc800709c6003c00e811b004e005c00688b1001616844a6855706f61844246848b055a035c566823301aa180c30486df0bae00da005c0270ee622c42d0894d0c2212342458013069200bc005401d801e001c27181b905f2030c015817d003a1dcc0048073015603a40918081011a18b453084bf0992214c4f0833502121b64335803507610076015856916fa247c0cb8047005a02fc1f6826b13f6034a004c0010ee600740128833102a031464a85a100420022012c89f155a2b3455a8ab101c2035435f831b0515003e00781c0802f005c000400f836a0f2c0dc889f001e20e43fb87e5102a15f412280bb04c1003e44f800f004a00e43ef4025801e03245128140801f1fc43e987e90ba20c9a003c00104ee03d40078007079615a45be891f032e21e4006802d017e0fb419b8061154e09ac12b89fb063d001e17c8007004a0164035889f00730b7c4ae88af062d003e01280010072003c25a8c268073009417c802b007201ac5e9807d05be062201cc0bd02460592017c2810fad001e0558123000d00a603f827f01d1009e0748281018d008e073827d01d1006e0c188068033039c142807e802f1ea414087d280231f1c13f87da801f1f6c14087b0801b15a401c4001800201cc082804b001a032c0078011011a03a41cc801901ce04840ba827b1222067406380bb003601fc12787450342005c1538101048e03342388966803715a45be81970a4a00a40514019819614742988041023a02d2008c00d01960004007851d00e60414025853106f600f407b804101d2052428c8517016200440638003010a039c03f8175049e2be42b088d90e3e244c108401190ce24c405782db0645003e00680cb000201cc082804b0a620204074814f001e143c0a8850d0022039c09081751222067406080b901260aa4111814d06be039458982ef088900460a780cb011a054417c825d016a05c40ae895f09562a3c25b83630036044a007c0010102053c039804b001a03a431281050a620544285800f00fe00440738175122206c412780bb01720aa404e805c802303a4065800304ba01c2007c5e30ad623ec28d835f058e0fc4222400d800201cc0558123114a03a40558a61159a066c4f182e5142e03ac03786990d7603b40c281e903ee01244d84007826218b2000c00f000e012c00080cb111e164402980108003000400c873504ea012c007801908f2183c000859116fa169c1ad85770e6a08141b0821b001a013200cc007001e000407f80270046183c308835508da045c017899b03be172c4f1855f168e2e1c17d82210e3a0062017c86f0952057c0f8840517ee140c27e8a35195e114a013c001004e07ac2d4889f0bb206ba011c001010d0036000821b0fce1efc16b824f02c20f1c0d34001801a003c003804b0002032c12e888f0023032c2c885a717be2df423c8613040a0abc2ca88110e661f340f080dd0e5a291c36b8689002210e2000c0010b22183c23c889f0002164430780230c2200bc1568117007e010c3f28ab5030100fe41e87e113c20062017c0010b220be400387e90fe618442af88f1022e00ba011c0010b220034271800f000e012c517889f005a00fc027886100460ce43f287bb048a24c41d2822d0dd2132a027c17b040e0aec147807b044e01e427b8110805b28bc15d8569005a00e2000c2f9000211e439a860f040a01542ca8007001e012c5be8ab108f2183c39a820506c2169c0f0821b0dae03743e888150d1210e43968a4700230d040ed818b00b60532000c007001e012c5be886105f20004308860f022e0044017804f0e761ccc5158714809f001c007804b16fa2184000860f0c22045c00882f9005e0ab4027883d0fca122c0c0404f800e003c0258b7d10c200043078611022e004417c802f055a01a2008c001000e003c0258b7d10c214c42bb889f009e01443e887e5048a0e94116801080a30004308804f055a227c044860e809f001c007804b16fa21840278b870b8e0f3a000c0010c722f7c60789e9134a0662000c5770b4e16a4028860d00ae0abc44f8007001e012c5be851d0a62037434480690fa2205421c843b148e0d0433f818b0002016e0c3807680af0be40684051800e003c0258b7d007e003427182f90c2611b444f804f06721f4440a87e5156208b407186a102da01441ee87ba80a30a3c0be805101be02b45d28311088d014604f80a9087a0cfc51a805f00c1013e44f87f70fa627840dd4043822e019a017c7f70fe60e6c2e58b871959003617c804b001e001c00680cb08f2223c3098591040a2df402a82af00a602642d38c0f00c600bc44f89c7021e204402b87cc805f271c3998a1b0061003600382f9004a00bc00685910c22183c0958c8d055a157c566804302a6257442982e5142e0b7c438813f02120cd435886950d6a013c03680ec8087172c49589e3123221c417187270719) (ReplayFast.packedGroup 3 0x9c23c8009032e10e419f89cd0c1d002600080051162001c065890f004d001600380cb00560024007800d011a001408e8197005602f428880f7007614bc0198178800b065c05a800508de027c21c8c03148e0cfc2c885b11232247c0b5400f832e00ac2a58d31108a14ac0238879017e0fb40e38aa700c21cfc12b82ed12e9003600380cb08f2002430982a516d62b5a004c02b000e032c0068081011a002428480bd04ba0542006c02b01860be4003800d023a001c065805908f2223c4a685a70b520114395880d0852058c55881c2801b00ac00380cb001a11e400f853c801b06dc0034009869e02d2003c001000e)) (q (ReplayFast.packedGroup 2 0x8a001c001000a1e9400280010052002400280070196000413b8479000619240be84390c260cfc1528227023e14ba001c001000a000c0058007019611e464980c305f2004421c81630852223c3098abd002a12c42d482af0061002600280010052001400380cb000211e44a68d14800b001c0658001000a) (ReplayFast.packedGroup 1 0x200140018842800b000c0008023000a065c00380cb08f2000413b8613054a2dac13440058006001c0658001077a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2388270 : (runProg 6 (evenMask 217) (s2388270,get4 s2388270 0) p2388270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  intro h42 h43 h56 h58 h59 h60 h61 h64 h89 h90 h106 h107 h120 h122 h125 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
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
  have u25 := (R u89 Z1216 89)
  have u26 := (R u90 Z1269 90)
  have u44 := (R u60 (R u43 (R u42 Z2226 42) 43) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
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
  have u91 := (R u121 (R u90 (R u89 Z1246 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1249 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1251 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1252 89) 90) 121)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have u49 := (R (R (R (R (R u57 (R (R Z2929 u25 25) u41 41) 57) u58 58) u59 59) u61 61) u185 185)
  have good : Claims4 f s2388270 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4096,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1074 6),(R u7 Z1977 7),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R u71 Z313 71),(R u60 Z1385 60),(R u42 Z2340 42),Z3388⟩,⟨(R (R (R Z632 u69 69) u73 73) u93 93),(R (R Z1610 u64 64) u160 160),Z2484,Z3896⟩,⟨(R u1 Z795 1),(R (R Z1820 u44 44) u164 164),(R u49 Z2719 49),Z3989⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4139,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1118 7),(R u56 Z2019 56),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u42 Z425 42),(R (R (R Z1453 u25 25) u61 61) u157 157),(R Z2377 u106 106),Z3472⟩,⟨(R u70 Z670 70),Z1636,(R (R Z2567 u58 58) u178 178),Z3916⟩,⟨Z903,Z1847,(R u56 Z2764 56),Z4013⟩⟩,⟨⟨Z190,(R u71 Z1156 71),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R Z3261 u125 125)⟩,⟨(R (R (R Z526 u73 73) u91 91) u107 107),Z1523,(R u43 Z2395 43),Z3602⟩,⟨(R u7 Z706 7),(R u42 Z1695 42),(R (R Z2641 u113 113) u123 123),Z3941⟩,⟨(R Z977 u148 148),Z1892,(R Z2802 u120 120),Z4035⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u90 (R u89 Z1300 89) 90),Z2317,Z3325⟩,⟨Z575,Z1549,(R Z2433 u107 107),Z3696⟩,⟨Z751,(R u43 Z1748 43),(R u60 (R u56 Z2665 56) 60),Z3967⟩,⟨Z1004,(R u70 Z1940 70),Z2832,(R Z4072 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4104,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1089 70),(R u71 Z1993 71),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R u7 (R u6 Z317 6) 7),(R u60 Z1395 60),Z2345,Z3415⟩,⟨(R u6 Z641 6),Z1614,(R u57 (R u49 Z2490 49) 57),Z3901⟩,⟨(R u49 (R u1 Z811 1) 49),Z1827,(R (R Z2748 u113 113) u125 125),Z3997⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4145,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1127 7),(R u56 Z2028 56),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u90 Z459 90),Z1484,Z2382,Z3491⟩,⟨(R u70 Z679 70),Z1640,(R (R Z2588 u113 113) u122 122),Z3924⟩,⟨Z913,Z1851,(R u56 Z2768 56),(R Z4018 u93 93)⟩⟩,⟨⟨(R u6 Z261 6),(R u56 Z1172 56),(R (R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59) u171 171),Z3300⟩,⟨Z532,Z1535,(R u43 Z2401 43),Z3633⟩,⟨(R u71 Z721 71),(R u42 Z1707 42),(R (R Z2646 u113 113) u123 123),(R Z3949 u91 91)⟩,⟨Z986,Z1905,(R u56 Z2807 56),Z4041⟩⟩,⟨⟨(R u7 Z295 7),(R (R u90 Z1321 90) u122 122),(R (R Z2327 u105 105) u125 125),Z3352⟩,⟨Z579,Z1555,Z2444,Z3750⟩,⟨Z760,(R u43 Z1763 43),Z2677,Z3975⟩,⟨(R Z1027 u5 5),(R u70 Z1947 70),Z2846,(R Z4078 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4108,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1099 70),(R u71 Z2000 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 (R u70 Z343 70) 71),(R u90 Z1415 90),Z2357,Z3430⟩,⟨(R u6 Z648 6),Z1620,(R u57 (R u49 Z2499 49) 57),Z3905⟩,⟨(R Z866 u26 26),Z1835,Z2753,Z4001⟩⟩,⟨⟨⟨Z141,Z4151,Z141,Z141⟩,(R u71 Z1142 71),Z2048,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R u43 Z478 43),Z1496,Z2386,Z3501⟩,⟨(R u7 Z691 7),(R u1 Z1653 1),Z2594,Z3928⟩,⟨Z924,(R Z1874 u5 5),Z2785,Z4024⟩⟩,⟨⟨(R u70 Z272 70),Z1184,(R (R (R Z2272 u106 106) u107 107) u124 124),(R (R Z3315 u120 120) u124 124)⟩,⟨(R (R Z553 u44 44) u140 140),Z1539,Z2412,Z3644⟩,⟨(R u71 Z729 71),Z1722,(R u56 Z2654 56),Z3953⟩,⟨Z992,(R u6 Z1918 6),(R u56 Z2811 56),Z4047⟩⟩,⟨⟨(R u71 Z301 71),(R (R (R Z1346 u25 25) u59 59) u155 155),Z2331,Z3375⟩,⟨Z592,(R (R Z1582 u91 91) u93 93),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3773⟩,⟨Z771,Z1778,(R (R Z2695 u120 120) u124 124),Z3979⟩,⟨Z1057,Z1952,(R Z2855 u120 120),(R Z4084 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4133,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1105,Z2005,Z3199⟩,⟨(R u1 Z373 1),Z1436,Z2365,Z3446⟩,⟨(R u70 Z661 70),Z1628,(R u57 (R u49 Z2506 49) 57),(R Z3911 u93 93)⟩,⟨(R u90 Z889 90),Z1841,(R u56 Z2757 56),Z4005⟩⟩,⟨⟨⟨Z164,Z4157,Z164,Z164⟩,(R u71 Z1150 71),(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),Z3257⟩,⟨(R u43 Z490 43),(R u90 Z1518 90),Z2390,Z3522⟩,⟨(R u7 Z700 7),(R u65 Z1673 65),(R (R Z2619 u59 59) u179 179),Z3936⟩,⟨Z951,Z1883,Z2796,Z4030⟩⟩,⟨⟨(R u70 Z276 70),(R Z1212 u120 120),(R (R (R Z2299 u41 41) u61 61) u173 173),Z3319⟩,⟨Z565,Z1544,Z2424,Z3663⟩,⟨Z739,(R Z1743 u106 106),(R u56 Z2659 56),Z3963⟩,⟨Z1000,(R u6 Z1924 6),(R u56 Z2815 56),(R Z4068 u91 91)⟩⟩,⟨⟨(R u71 Z309 71),Z1380,(R u42 Z2335 42),Z3382⟩,⟨(R Z602 u5 5),Z1587,Z2473,Z3825⟩,⟨Z778,(R Z1798 u107 107),(R u49 Z2701 49),(R Z3985 u91 91)⟩,⟨(R u6 Z1067 6),(R u7 Z1968 7),(R u56 Z2863 56),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4097,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1076 6),(R u7 Z1978 7),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R u71 (R Z314 u69 69) 71),Z1392,(R u42 Z2341 42),Z3390⟩,⟨Z633,(R (R Z1611 u64 64) u160 160),Z2485,Z3897⟩,⟨(R u1 Z798 1),(R (R Z1823 u44 44) u164 164),(R (R Z2724 u61 61) u181 181),Z3990⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4140,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1120 7),Z2022,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u42 Z428 42),(R (R (R Z1454 u25 25) u61 61) u157 157),(R Z2378 u106 106),Z3475⟩,⟨(R u70 Z674 70),Z1637,Z2579,Z3921⟩,⟨Z905,Z1848,(R u56 Z2765 56),Z4014⟩⟩,⟨⟨(R u6 Z255 6),Z1158,(R u43 Z2188 43),(R (R Z3263 u123 123) u125 125)⟩,⟨Z527,(R u90 Z1525 90),Z2396,Z3608⟩,⟨(R u71 Z714 71),(R u42 Z1698 42),(R (R Z2642 u113 113) u123 123),Z3942⟩,⟨Z978,Z1895,(R Z2803 u120 120),Z4036⟩⟩,⟨⟨(R u7 Z285 7),(R u90 (R u89 Z1301 89) 90),(R (R Z2323 u105 105) u125 125),Z3327⟩,⟨Z576,Z1550,Z2435,Z3742⟩,⟨Z752,(R u43 Z1751 43),(R u56 Z2666 56),Z3968⟩,⟨Z1013,(R u70 Z1941 70),Z2843,(R Z4075 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z4105,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,(R u70 Z1091 70),(R u71 Z1994 71),Z3158⟩,⟨(R u7 (R u6 Z318 6) 7),(R Z1396 u26 26),(R u42 Z2346 42),Z3417⟩,⟨(R u6 Z642 6),Z1616,(R u57 (R u49 Z2493 49) 57),Z3902⟩,⟨Z845,Z1828,(R Z2750 u125 125),Z3998⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4146,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1129 7),Z2033,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R (R Z469 u73 73) u106 106),Z1485,(R u43 Z2383 43),Z3496⟩,⟨Z682,(R u1 Z1644 1),(R (R Z2589 u113 113) u122 122),Z3925⟩,⟨Z916,Z1852,Z2770,Z4019⟩⟩,⟨⟨(R u6 Z263 6),(R u56 Z1176 56),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3306⟩,⟨Z538,Z1536,Z2406,Z3635⟩,⟨(R u71 Z723 71),(R u42 Z1710 42),Z2647,(R Z3950 u91 91)⟩,⟨Z987,(R u6 Z1912 6),(R u56 Z2808 56),Z4042⟩⟩,⟨⟨(R u7 Z296 7),Z1339,(R (R Z2328 u105 105) u125 125),Z3353⟩,⟨Z580,Z1569,Z2450,Z3756⟩,⟨Z761,Z1769,Z2683,Z3976⟩,⟨Z1034,(R u70 Z1949 70),Z2847,(R Z4081 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4111,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1100 70),(R u71 Z2002 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 (R u70 Z344 70) 71),Z1418,Z2358,Z3441⟩,⟨(R u6 Z650 6),Z1622,(R u57 (R u49 Z2502 49) 57),Z3906⟩,⟨(R u90 Z882 90),Z1837,(R u56 Z2754 56),Z4002⟩⟩,⟨⟨⟨Z161,Z4152,Z161,Z161⟩,(R u71 Z1144 71),(R Z2060 u120 120),Z3245⟩,⟨Z480,Z1497,(R u43 Z2387 43),Z3505⟩,⟨(R u7 Z694 7),(R u49 (R u1 Z1656 1) 49),(R u49 Z2607 49),Z3929⟩,⟨Z931,(R Z1875 u5 5),Z2786,Z4025⟩⟩,⟨⟨(R u70 Z273 70),Z1191,(R (R (R Z2273 u106 106) u107 107) u124 124),(R (R Z3316 u120 120) u124 124)⟩,⟨Z557,Z1540,Z2416,Z3645⟩,⟨(R u71 Z730 71),Z1725,(R u60 Z2655 60),Z3954⟩,⟨Z993,(R u6 Z1920 6),(R u56 Z2812 56),(R (R Z4063 u91 91) u93 93)⟩⟩,⟨⟨(R u71 Z302 71),(R (R Z1347 u59 59) u155 155),Z2332,Z3376⟩,⟨Z596,(R (R Z1583 u91 91) u93 93),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3774⟩,⟨Z772,Z1784,(R (R Z2698 u120 120) u124 124),Z3980⟩,⟨(R u6 Z1060 6),Z1958,(R Z2856 u120 120),(R Z4085 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4134,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1110,Z2011,Z3200⟩,⟨(R u1 Z379 1),(R (R Z1449 u25 25) u157 157),Z2369,Z3469⟩,⟨(R u70 Z664 70),Z1629,(R u49 Z2511 49),(R Z3912 u93 93)⟩,⟨(R Z894 u81 81),Z1842,Z2758,Z4006⟩⟩,⟨⟨⟨Z187,Z4160,Z187,Z187⟩,(R u71 Z1152 71),(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u43 Z493 43),(R u90 Z1519 90),Z2392,Z3524⟩,⟨(R u7 Z701 7),(R u65 Z1679 65),Z2626,Z3937⟩,⟨(R Z973 u148 148),Z1886,Z2797,Z4031⟩⟩,⟨⟨(R u70 Z277 70),(R Z1213 u120 120),(R (R (R Z2301 u41 41) u61 61) u173 173),Z3320⟩,⟨Z566,Z1545,(R Z2429 u107 107),Z3670⟩,⟨Z745,(R Z1744 u106 106),(R u60 Z2661 60),Z3964⟩,⟨Z1001,(R u6 Z1925 6),Z2817,(R Z4069 u91 91)⟩⟩,⟨⟨(R u71 Z310 71),Z1381,(R u42 Z2336 42),Z3384⟩,⟨(R Z604 u5 5),Z1589,Z2475,Z3854⟩,⟨Z781,Z1799,(R u49 Z2707 49),(R Z3986 u91 91)⟩,⟨(R u6 Z1069 6),(R u7 Z1971 7),(R u56 Z2866 56),Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4100,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1077 6),(R u71 Z1988 71),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨Z315,(R u60 Z1393 60),(R u42 Z2342 42),Z3412⟩,⟨(R u6 Z635 6),(R (R Z1612 u64 64) u160 160),Z2486,Z3898⟩,⟨(R u1 Z804 1),(R (R Z1824 u44 44) u164 164),Z2729,Z3991⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4141,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1124 7),(R u56 Z2023 56),Z3211⟩,⟨(R u42 Z434 42),Z1481,(R Z2380 u106 106),Z3488⟩,⟨(R u70 Z676 70),Z1638,Z2580,Z3922⟩,⟨Z907,Z1849,(R u56 Z2766 56),Z4015⟩⟩,⟨⟨(R u6 Z256 6),Z1163,(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171),Z3293⟩,⟨Z528,(R u90 Z1526 90),Z2398,Z3613⟩,⟨(R u71 Z717 71),(R u42 Z1701 42),(R Z2643 u113 113),Z3944⟩,⟨Z981,(R Z1900 u69 69),(R Z2805 u120 120),Z4039⟩⟩,⟨⟨(R u7 Z286 7),(R u90 (R u89 Z1303 89) 90),(R (R Z2325 u105 105) u125 125),Z3328⟩,⟨Z577,Z1552,Z2437,Z3743⟩,⟨Z755,(R u43 Z1754 43),(R u60 Z2667 60),Z3969⟩,⟨Z1019,(R u70 Z1944 70),Z2844,(R Z4076 u91 91)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4106,Z35,Z35⟩,(R u70 Z1093 70),(R u71 Z1997 71),Z3178⟩,⟨(R u7 (R u6 Z319 6) 7),(R u90 Z1412 90),(R u42 Z2348 42),Z3420⟩,⟨(R u6 Z644 6),Z1617,(R u57 (R u49 Z2496 49) 57),Z3903⟩,⟨Z849,Z1831,(R (R Z2751 u113 113) u125 125),Z3999⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4147,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1130 7),Z2038,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z474,Z1490,Z2384,Z3498⟩,⟨Z686,(R u1 Z1647 1),(R (R Z2591 u113 113) u122 122),Z3926⟩,⟨Z919,Z1860,Z2771,Z4020⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u56 Z1178 56),Z2267,(R (R Z3311 u120 120) u124 124)⟩,⟨(R (R Z550 u44 44) u140 140),Z1537,Z2410,Z3641⟩,⟨(R u71 Z726 71),Z1716,(R u60 (R u56 Z2652 56) 60),(R Z3951 u93 93)⟩,⟨Z989,(R u6 Z1914 6),(R u56 Z2809 56),Z4043⟩⟩,⟨⟨(R u7 Z297 7),(R (R (R Z1344 u25 25) u59 59) u155 155),Z2329,Z3372⟩,⟨Z586,Z1570,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3757⟩,⟨Z763,Z1773,Z2689,Z3977⟩,⟨(R (R (R Z1051 u69 69) u81 81) u93 93),(R u70 Z1950 70),Z2849,(R Z4082 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4112,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1102 70),(R u71 Z2003 71),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u71 (R u70 Z345 70) 71),Z1430,Z2359,Z3443⟩,⟨(R u6 Z651 6),Z1623,(R u57 (R u49 Z2503 49) 57),(R Z3909 u91 91)⟩,⟨Z884,Z1838,(R u56 Z2755 56),Z4003⟩⟩,⟨⟨⟨Z162,Z4153,Z162,Z162⟩,(R u71 Z1146 71),(R Z2061 u120 120),Z3246⟩,⟨(R u43 Z481 43),(R Z1502 u26 26),(R u43 Z2388 43),Z3517⟩,⟨(R u7 Z695 7),(R u49 (R u1 Z1659 1) 49),(R u49 Z2610 49),Z3930⟩,⟨(R (R Z945 u81 81) u91 91),Z1880,Z2787,Z4026⟩⟩,⟨⟨(R u70 Z274 70),Z1194,Z2276,Z3317⟩,⟨Z560,Z1541,Z2418,Z3651⟩,⟨(R u71 Z732 71),Z1731,(R u60 Z2656 60),Z3956⟩,⟨Z998,(R u6 Z1921 6),(R u56 Z2813 56),(R Z4064 u91 91)⟩⟩,⟨⟨(R u71 Z303 71),(R (R (R Z1348 u25 25) u59 59) u155 155),Z2333,Z3378⟩,⟨Z599,(R Z1584 u93 93),Z2462,Z3818⟩,⟨Z775,(R Z1794 u107 107),(R (R Z2699 u120 120) u124 124),Z3981⟩,⟨(R u6 Z1063 6),(R u7 Z1965 7),(R Z2857 u120 120),(R Z4088 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4135,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1113 7),Z2016,(R (R Z3205 u122 122) u125 125)⟩,⟨(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z1450 u25 25) u61 61) u157 157),Z2371,Z3470⟩,⟨(R u70 Z667 70),Z1634,Z2541,Z3913⟩,⟨Z898,Z1844,Z2761,Z4011⟩⟩,⟨⟨⟨Z188,Z4161,Z188,Z188⟩,(R u71 Z1153 71),(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),(R (R Z3259 u123 123) u125 125)⟩,⟨Z495,(R u90 Z1520 90),(R u43 Z2393 43),Z3546⟩,⟨(R u7 Z703 7),(R (R Z1687 u105 105) u113 113),Z2627,Z3938⟩,⟨(R Z975 u148 148),Z1889,(R Z2800 u120 120),(R Z4033 u91 91)⟩⟩,⟨⟨(R u70 Z278 70),(R u90 (R u89 Z1296 89) 90),(R (R (R Z2302 u41 41) u61 61) u173 173),Z3321⟩,⟨Z568,Z1546,(R Z2430 u107 107),Z3689⟩,⟨Z746,(R Z1745 u106 106),(R u60 Z2662 60),Z3965⟩,⟨Z1002,(R u70 Z1935 70),Z2823,(R Z4070 u91 91)⟩⟩,⟨⟨(R u71 Z311 71),(R u60 Z1382 60),Z2337,Z3385⟩,⟨Z610,Z1590,Z2482,Z3866⟩,⟨Z784,Z1800,(R u49 Z2712 49),(R Z3987 u93 93)⟩,⟨(R u6 Z1071 6),(R u7 Z1973 7),(R u56 Z2871 56),Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4101,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1079 u150 150),(R u71 Z1991 71),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R u7 (R u6 Z316 6) 7),(R u60 Z1394 60),Z2343,Z3413⟩,⟨(R u6 Z638 6),(R (R Z1613 u64 64) u160 160),Z2487,Z3900⟩,⟨(R u49 (R u1 Z808 1) 49),(R (R Z1825 u44 44) u164 164),(R (R Z2747 u113 113) u125 125),Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4142,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1126 7),(R u56 Z2025 56),Z3231⟩,⟨(R Z442 u26 26),Z1483,(R Z2381 u106 106),Z3489⟩,⟨(R u70 Z677 70),Z1639,Z2583,Z3923⟩,⟨Z909,Z1850,(R u56 Z2767 56),(R Z4017 u91 91)⟩⟩,⟨⟨(R u6 Z257 6),(R u56 Z1170 56),(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59) u171 171),Z3294⟩,⟨Z529,Z1534,(R u43 Z2399 43),Z3632⟩,⟨(R u71 Z720 71),(R u42 Z1704 42),(R (R Z2644 u113 113) u123 123),Z3946⟩,⟨Z984,(R Z1901 u69 69),Z2806,Z4040⟩⟩,⟨⟨(R u7 Z287 7),(R u90 Z1312 90),(R Z2326 u125 125),Z3351⟩,⟨Z578,Z1553,Z2439,Z3749⟩,⟨Z758,(R u43 Z1760 43),Z2676,Z3970⟩,⟨Z1022,(R u70 Z1946 70),Z2845,(R Z4077 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4107,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1095 70),(R u71 Z1999 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 (R u70 Z342 70) 71),(R u90 Z1413 90),Z2353,Z3427⟩,⟨(R u6 Z647 6),Z1619,(R u57 (R u49 Z2497 49) 57),Z3904⟩,⟨Z858,Z1833,(R (R Z2752 u113 113) u125 125),Z4000⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4148,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1139 71),Z2042,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z477,Z1491,Z2385,Z3500⟩,⟨(R u7 Z688 7),(R u49 (R u1 Z1650 1) 49),(R (R Z2592 u113 113) u122 122),Z3927⟩,⟨Z921,Z1869,Z2784,Z4023⟩⟩,⟨⟨(R u70 Z271 70),(R u56 Z1181 56),(R (R (R Z2270 u106 106) u107 107) u124 124),(R (R Z3312 u120 120) u124 124)⟩,⟨(R (R Z552 u44 44) u140 140),Z1538,Z2411,Z3642⟩,⟨(R u71 Z727 71),Z1720,(R u56 Z2653 56),(R Z3952 u93 93)⟩,⟨Z990,(R u6 Z1915 6),(R u56 Z2810 56),Z4046⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z1345 u25 25) u59 59) u155 155),(R u42 Z2330 42),Z3373⟩,⟨Z590,(R (R Z1581 u91 91) u93 93),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3769⟩,⟨Z768,Z1775,(R (R Z2694 u120 120) u124 124),Z3978⟩,⟨(R (R (R Z1055 u69 69) u81 81) u93 93),(R u70 Z1951 70),Z2850,(R Z4083 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4132,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1103 70),(R u71 Z2004 71),Z3198⟩,⟨(R u1 Z370 1),Z1431,Z2363,Z3445⟩,⟨(R u6 Z653 6),Z1627,(R u57 (R u49 Z2505 49) 57),(R Z3910 u91 91)⟩,⟨(R u90 Z886 90),Z1839,(R u56 Z2756 56),Z4004⟩⟩,⟨⟨⟨Z163,Z4156,Z163,Z163⟩,(R u71 Z1148 71),(R u42 Z2135 42),Z3247⟩,⟨(R u43 Z484 43),(R Z1506 u26 26),(R u43 Z2389 43),Z3519⟩,⟨(R u7 Z697 7),(R u65 Z1670 65),Z2613,Z3935⟩,⟨(R (R Z950 u81 81) u91 91),Z1881,Z2788,Z4027⟩⟩,⟨⟨(R u70 Z275 70),Z1200,(R (R (R Z2297 u41 41) u61 61) u173 173),Z3318⟩,⟨Z564,Z1543,Z2422,Z3661⟩,⟨Z735,(R Z1741 u106 106),(R u60 (R u56 Z2658 56) 60),Z3962⟩,⟨Z999,(R u6 Z1923 6),(R u56 Z2814 56),(R Z4065 u91 91)⟩⟩,⟨⟨(R u71 Z308 71),Z1375,(R u42 Z2334 42),Z3380⟩,⟨(R Z601 u5 5),(R (R Z1586 u91 91) u93 93),Z2467,Z3823⟩,⟨Z777,(R Z1797 u107 107),Z2700,Z3982⟩,⟨(R u6 Z1065 6),(R u7 Z1967 7),(R u56 Z2862 56),(R Z4089 u93 93)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4138,Z88,Z88⟩,(R u7 Z1116 7),(R u56 Z2017 56),(R (R Z3206 u122 122) u125 125)⟩,⟨Z421,(R (R (R Z1451 u25 25) u61 61) u157 157),(R Z2376 u106 106),Z3471⟩,⟨(R u70 Z668 70),Z1635,(R u49 Z2547 49),Z3914⟩,⟨Z900,Z1846,Z2762,Z4012⟩⟩,⟨⟨⟨Z189,Z4167,Z189,Z189⟩,(R u71 Z1155 71),(R (R (R u42 (R Z2142 u41 41) 42) u58 58) u170 170),(R (R Z3260 u123 123) u125 125)⟩,⟨(R (R (R Z524 u73 73) u91 91) u107 107),Z1522,(R u43 Z2394 43),Z3586⟩,⟨(R u7 Z704 7),Z1693,Z2639,Z3940⟩,⟨(R Z976 u148 148),Z1890,(R Z2801 u120 120),(R Z4034 u93 93)⟩⟩,⟨⟨(R u70 Z279 70),(R u90 (R u89 Z1297 89) 90),Z2304,Z3323⟩,⟨Z574,Z1547,(R Z2431 u107 107),Z3690⟩,⟨Z749,Z1746,(R u60 (R u56 Z2664 56) 60),Z3966⟩,⟨Z1003,(R u70 Z1938 70),Z2824,(R Z4071 u91 91)⟩⟩,⟨⟨(R u71 Z312 71),(R u60 Z1384 60),Z2339,Z3386⟩,⟨(R (R (R Z627 u69 69) u73 73) u93 93),(R (R Z1609 u64 64) u160 160),Z2483,Z3868⟩,⟨Z789,Z1806,(R u49 Z2713 49),(R Z3988 u93 93)⟩,⟨(R u6 Z1073 6),(R u7 Z1976 7),(R u56 Z2875 56),Z4095⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2388270 ok2388270)
