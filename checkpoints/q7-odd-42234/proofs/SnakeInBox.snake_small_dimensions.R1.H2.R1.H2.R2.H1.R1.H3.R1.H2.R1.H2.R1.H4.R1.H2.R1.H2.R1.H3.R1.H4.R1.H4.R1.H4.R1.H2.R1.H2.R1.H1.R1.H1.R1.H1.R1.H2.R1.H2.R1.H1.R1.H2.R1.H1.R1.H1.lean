import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2311898 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139104396091597) (lf 155653) (lf 155653)) (node (lf 6644080675) (lf 1884167) (lf 6644080675) (lf 6644080675)) (lf 8389107757) (lf 972894631594852500)) (node (node (lf 385041) (lf 17181941996) (lf 385041) (lf 385041)) (node (lf 468396903785332744) (lf 109963377180726) (lf 468396903785332744) (lf 468396903785332744)) (lf 14161600707) (lf 999919527894007962)) (node (node (lf 30238650343447) (lf 3326231) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906349229) (lf 139654889193596) (lf 15906349229) (lf 15906349229)) (lf 119311039013061) (lf 123710025179297)) (node (node (lf 981886983952621714) (lf 3211631) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638307581975) (lf 4058707078566841499718) (lf 132506789404873))) (node (node (node (lf 873787397950718084) (lf 69826438324271) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3020202019) (lf 12482723857) (lf 3020202019) (lf 3020202019)) (lf 4228309023) (lf 5973385289)) (node (node (lf 1187857) (lf 140754603131102) (lf 1187857) (lf 1187857)) (node (lf 128104984289417) (lf 128655343566906) (lf 128104984289417) (lf 128104984289417)) (lf 112713432342723) (lf 68725718556701)) (node (node (lf 18143619768341) (lf 3227943) (lf 18143619768341) (lf 18143619768341)) (lf 12819243183) (lf 50033081278531) (lf 7181459523)) (node (node (lf 10805813397) (lf 10201636888) (lf 10805813397) (lf 10805813397)) (lf 135801968320663) (lf 62128917192781) (lf 59930565173323))) (node (node (node (lf 1237127) (lf 141303419347177) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 16107044881) (lf 1368103) (lf 1368103)) (lf 140200551866527) (lf 53332287234073)) (node (node (lf 5570224147) (lf 3219847) (lf 5570224147) (lf 5570224147)) (node (lf 129204361732267) (lf 15436775508) (lf 129204361732267) (lf 129204361732267)) (lf 4899528771) (lf 6376087631)) (node (node (lf 88520954912905) (lf 3195205) (lf 88520954912905) (lf 88520954912905)) (lf 132503030849705) (lf 1053955576194228418) (lf 130307766132933)) (node (node (lf 10805829787) (lf 15301910628) (lf 10805829787) (lf 10805829787)) (lf 279256166205636634) (lf 8855446076609906966672) (lf 1941613))) (node (node (node (lf 630789) (lf 6577340466) (lf 630789) (lf 630789)) (node (lf 127005338427555) (lf 131951596797976) (lf 127005338427555) (lf 127005338427555)) (lf 4161142816) (lf 51133398278171)) (node (node (lf 46731190509587) (lf 3293453) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315234859) (lf 138553498501216) (lf 7315234859) (lf 7315234859)) (lf 44535120453641) (lf 1008928926708908190)) (node (node (lf 50031738707987) (lf 3178845) (lf 50031738707987) (lf 50031738707987)) (lf 12282388643) (lf 15906480331) (lf 1108013067185733798)) (node (node (lf 2214830105) (lf 11274616839) (lf 2214830105) (lf 2214830105)) (lf 855787295844155546) (lf 14698569875) (lf 68726792429613)))) (node (node (node (node (lf 286739) (lf 9298240007368016167116) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 16107044871) (lf 6644129827) (lf 6644129827)) (lf 139100906021037) (lf 118761551593620)) (node (node (lf 647215) (lf 16980476092) (lf 647215) (lf 647215)) (node (lf 101716168335525) (lf 125356540198966) (lf 101716168335525) (lf 101716168335525)) (lf 46734143692867) (lf 53332555816989)) (node (node (lf 3691175955) (lf 3277083) (lf 3691175955) (lf 3691175955)) (lf 3288719399) (lf 119310502109321) (lf 141302345441489)) (node (node (lf 4093878299) (lf 3252619) (lf 4093878299) (lf 4093878299)) (lf 34088551759894) (lf 13893198023) (lf 132506789388457))) (node (node (node (lf 303109) (lf 1974385) (lf 303109) (lf 303109)) (node (lf 55528357437477) (lf 14227767313) (lf 55528357437477) (lf 55528357437477)) (lf 34638576148527) (lf 794713)) (node (node (lf 663569) (lf 140204243140798) (lf 663569) (lf 663569)) (node (lf 8560081976655523119240) (lf 116561655005256) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907840311491) (lf 105181121517887267174711324)) (node (node (lf 18143619751945) (lf 3244331) (lf 18143619751945) (lf 18143619751945)) (lf 855780697969082534) (lf 12175328513094859710530) (lf 59930430972003)) (node (node (lf 1302559) (lf 12214902838) (lf 1302559) (lf 1302559)) (lf 9076626847213796245654) (lf 101553901350691461298487312) (lf 58830516477995))) (node (node (node (lf 40134926082057) (lf 132507057660081) (lf 40134926082057) (lf 40134926082057)) (node (lf 30239724199971) (lf 17046683665) (lf 30239724199971) (lf 30239724199971)) (lf 1144019321196298414) (lf 123709622493337)) (node (node (lf 10403094675) (lf 3293443) (lf 10403094675) (lf 10403094675)) (node (lf 102816082649251) (lf 139652204838996) (lf 102816082649251) (lf 102816082649251)) (lf 113812943986883) (lf 69825364451359)) (node (node (lf 119309428072601) (lf 3162439) (lf 119309428072601) (lf 119309428072601)) (lf 1080961228892078224) (lf 5167996997) (lf 129757943210180)) (node (node (lf 10671579287) (lf 15704563818) (lf 10671579287) (lf 10671579287)) (lf 105016045559987) (lf 6107603027) (lf 62129722712109))) (node (node (node (lf 9887797121271134814212) (lf 16510501042) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486285992611741450374) (lf 102265856147496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5033730115) (lf 423388948615282714)) (node (node (lf 5704458261) (lf 3244303) (lf 5704458261) (lf 5704458261)) (node (lf 4094009381) (lf 131956697071716) (lf 4094009381) (lf 4094009381)) (lf 3246987285079943315464) (lf 1843297)) (node (node (lf 102815008792731) (lf 3342685) (lf 102815008792731) (lf 102815008792731)) (lf 837769598262853778) (lf 1062963875027697860) (lf 62129454227529)) (node (node (lf 87046200935750735069642768) (lf 12482723847) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 499771) (lf 51132995624981) (lf 132507057873125)))) (node (node (node (node (lf 1335429) (lf 9298226494919463764140) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 17046683655) (lf 12013838499) (lf 12013838499)) (lf 138551150198940) (lf 6375923735)) (node (node (lf 1695889) (lf 8523726910) (lf 1695889) (lf 1695889)) (node (lf 97318121824393) (lf 138550679928886) (lf 97318121824393) (lf 97318121824393)) (lf 55531042021443) (lf 68725718605901)) (node (node (lf 100615582834835) (lf 3277089) (lf 100615582834835) (lf 100615582834835)) (lf 4228243499) (lf 8560262142083443769540) (lf 1013431976446263456)) (node (node (lf 6241394717) (lf 1105925) (lf 6241394717) (lf 6241394717)) (lf 135802505339063) (lf 1712209) (lf 1080992019110461608))) (node (node (node (lf 1351813) (lf 62129856913457) (lf 1351813) (lf 1351813)) (node (lf 95119098552483) (lf 15033171985) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705567) (lf 729113)) (node (node (lf 1712273) (lf 141304224686305) (lf 1712273) (lf 1712273)) (node (lf 1400875) (lf 15436677192) (lf 1400875) (lf 1400875)) (lf 125908377215173) (lf 53332690034767)) (node (node (lf 396334361072533512) (lf 3211569) (lf 396334361072533512) (lf 396334361072533512)) (lf 7583703087) (lf 120410282221763) (lf 59930430971941)) (node (node (lf 6375612447) (lf 13422862408) (lf 6375612447) (lf 6375612447)) (lf 12416630952) (lf 132505178595529) (lf 486447590205374506))) (node (node (node (lf 110512261243017) (lf 1153054011597586640) (lf 110512261243017) (lf 110512261243017)) (node (lf 10846928735012479320070) (lf 102264782405656) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 9371806279240076607646) (lf 123159866671256)) (node (node (lf 12013723795) (lf 3178761) (lf 12013723795) (lf 12013723795)) (node (lf 837765199746654370) (lf 128657491050586) (lf 837765199746654370) (lf 837765199746654370)) (lf 927851487757353094) (lf 123710025195727)) (node (node (lf 7969822186296669536392) (lf 3162443) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 417827) (lf 6241787981) (lf 129757741613220)) (node (node (lf 14966579351) (lf 16912523388) (lf 14966579351) (lf 14966579351)) (lf 103916399648923) (lf 680003) (lf 68726792478797))) (node (node (node (lf 1286277) (lf 139654554501302) (lf 1286277) (lf 1286277)) (node (lf 1384489) (lf 123156577386536) (lf 1384489) (lf 1384489)) (lf 5570617411) (lf 122610245066955)) (node (node (lf 117108257235091) (lf 3178773) (lf 117108257235091) (lf 117108257235091)) (node (lf 11611234469) (lf 16108011632) (lf 11611234469) (lf 11611234469)) (lf 114912455614661) (lf 53332555735073)) (node (node (lf 120409073885339) (lf 3342687) (lf 120409073885339) (lf 120409073885339)) (lf 4093943829) (lf 6376005711) (lf 57731139051561)) (node (node (lf 725166411895472272) (lf 14227767303) (lf 725166411895472272) (lf 725166411895472272)) (lf 4094124077) (lf 414379549934632980) (lf 139104127639781)))) (node (node (node (node (lf 1597575) (lf 62129856929839) (lf 1597575) (lf 1597575)) (node (lf 801734203301724323) (lf 11274616849) (lf 801734203301724323) (lf 801734203301724323)) (lf 4228341807) (lf 51682952658966)) (node (node (lf 1433759) (lf 141304358953183) (lf 1433759) (lf 1433759)) (node (lf 128104447402121) (lf 119859250413626) (lf 128104447402121) (lf 128104447402121)) (lf 55531042086981) (lf 53332555767837)) (node (node (lf 819738705199775878) (lf 3227941) (lf 819738705199775878) (lf 819738705199775878)) (lf 7449600047) (lf 8560262142083443769480) (lf 1153045214162190496)) (node (node (lf 3394471143134332141588) (lf 1187845) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 105015642841239) (lf 62127843434569) (lf 1925227))) (node (node (node (lf 188423) (lf 4169459615997977296944) (lf 188423) (lf 188423)) (node (lf 774711505958748292) (lf 1884177) (lf 774711505958748292) (lf 774711505958748292)) (lf 105015911309487) (lf 5973385289)) (node (node (lf 3422724115) (lf 141304157569248) (lf 3422724115) (lf 3422724115)) (node (lf 10994520702001000833058) (lf 139651399532616) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8412670170696942895236) (lf 8523620447)) (node (node (lf 101715631349911) (lf 3244351) (lf 101715631349911) (lf 101715631349911)) (lf 7583703081) (lf 129206509461699) (lf 486445941139456036)) (node (node (lf 4228112407) (lf 14630821978) (lf 4228112407) (lf 4228112407)) (lf 33539064487963) (lf 132506252353741) (lf 15839617194))) (node (node (node (lf 237585) (lf 1153054011328954544) (lf 237585) (lf 237585)) (node (lf 100617059377319) (lf 123155503644696) (lf 100617059377319) (lf 100617059377319)) (lf 4094042145) (lf 52233044189267)) (node (node (lf 7748434236364146507923) (lf 3178765) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1053944579064422562) (lf 125359358771296) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1646665) (lf 140202833862815)) (node (node (lf 17044376608787) (lf 3342667) (lf 17044376608787) (lf 17044376608787)) (lf 3691405331) (lf 7315628109) (lf 135255501365446)) (node (node (lf 2214846493) (lf 1105937) (lf 2214846493) (lf 2214846493)) (lf 105015911211163) (lf 14698586323) (lf 62129722662957))) (node (node (node (lf 1679517) (lf 8389492796) (lf 1679517) (lf 1679517)) (node (lf 26940786647049) (lf 131952670539816) (lf 26940786647049) (lf 26940786647049)) (lf 13356277955) (lf 122060489244874)) (node (node (lf 954848892909928580) (lf 3162391) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12685025453) (lf 138554169589866) (lf 12685025453) (lf 12685025453)) (lf 119311039013063) (lf 436900846807679008)) (node (node (lf 120409073868947) (lf 3195245) (lf 120409073868947) (lf 120409073868947)) (lf 32988704571412) (lf 7449731147) (lf 7047028777)) (node (node (lf 1335331) (lf 15033171975) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 119311307530389) (lf 139104127639725))))) (node (node (node (node (node (lf 286725) (lf 139104396091565) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 1884295) (lf 2886000675) (lf 2886000675)) (lf 8389107741) (lf 118761551708308)) (node (node (lf 647185) (lf 140754468831420) (lf 647185) (lf 647185)) (node (lf 468400752277372936) (lf 116560447045686) (lf 468400752277372936) (lf 468400752277372936)) (lf 14161633475) (lf 53332555817045)) (node (node (lf 2080579607) (lf 3162395) (lf 2080579607) (lf 2080579607)) (lf 8707709976289488486564) (lf 128107132035269) (lf 141302345490641)) (node (node (lf 1286173) (lf 3285391) (lf 1286173) (lf 1286173)) (lf 34088551858214) (lf 14027448523) (lf 132506789404841))) (node (node (node (lf 1089541) (lf 13503584177088541573166) (lf 1089541) (lf 1089541)) (node (lf 55528357404707) (lf 12483436602) (lf 55528357404707) (lf 55528357404707)) (lf 8523341879) (lf 729173)) (node (node (lf 139273) (lf 140754603131070) (lf 139273) (lf 139273)) (node (lf 128105521160329) (lf 131953878499386) (lf 128105521160329) (lf 128105521160329)) (lf 117111478853827) (lf 105180088500219139439820828)) (node (node (lf 13745439023113) (lf 3309863) (lf 13745439023113) (lf 13745439023113)) (lf 11745452199) (lf 58829979639883) (lf 7181459491)) (node (node (lf 12684894365) (lf 11274616837) (lf 12684894365) (lf 12684894365)) (lf 7010591510958326464662) (lf 62128917192777) (lf 59930565173291))) (node (node (node (lf 1368199) (lf 132507057856721) (lf 1368199) (lf 1368199)) (node (lf 25841275035683) (lf 16107315312) (lf 25841275035683) (lf 25841275035683)) (lf 140200551833775) (lf 6510288921)) (node (node (lf 5570256915) (lf 3227907) (lf 5570256915) (lf 5570256915)) (node (lf 102815948431523) (lf 128657088397396) (lf 102815948431523) (lf 102815948431523)) (lf 5302198343) (lf 8523604059)) (node (node (lf 101715631349909) (lf 3227973) (lf 101715631349909) (lf 101715631349909)) (lf 132503030833321) (lf 1053962173398221003) (lf 130307766132901)) (node (node (lf 10805829783) (lf 1884165) (lf 10805829783) (lf 10805829783)) (lf 279256166205571098) (lf 8855446076609906933904) (lf 62129722712165))) (node (node (node (lf 368669) (lf 2023635) (lf 368669) (lf 368669)) (node (lf 127005875298467) (lf 138548666662936) (lf 127005875298467) (lf 127005875298467)) (lf 4026925088) (lf 52232909905947)) (node (node (lf 5704425491) (lf 3326221) (lf 5704425491) (lf 5704425491)) (node (lf 3288703013) (lf 139653010145376) (lf 3288703013) (lf 3288703013)) (lf 44535120437257) (lf 1144037465621479582)) (node (node (lf 10404224882845128286226) (lf 3195229) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12282388627) (lf 14027432133) (lf 135255433986214)) (node (node (lf 53328528777241) (lf 11275395112) (lf 53328528777241) (lf 53328528777241)) (lf 846779546229620890) (lf 981901281160872082) (lf 110016382146554406048989228)))) (node (node (node (node (lf 548883) (lf 9298240007368016167084) (lf 548883) (lf 548883)) (node (lf 3615787041520735256611) (lf 16107233392) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 139100906021021) (lf 6376071191)) (node (node (lf 9961593105864873607174) (lf 2089087) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 92919941079177) (lf 15436529718) (lf 92919941079177) (lf 92919941079177)) (lf 55530236715075) (lf 51133398294605)) (node (node (lf 3691241495) (lf 3178785) (lf 3691241495) (lf 3691241495)) (lf 4228259887) (lf 128106595131529) (lf 141302345441441)) (node (node (lf 6241361947) (lf 3187075) (lf 6241361947) (lf 6241361947)) (lf 105015777091763) (lf 14966972619) (lf 128108474212521))) (node (node (node (lf 565253) (lf 62129856946281) (lf 565253) (lf 565253)) (node (lf 6778331173) (lf 14228267092) (lf 6778331173) (lf 6778331173)) (lf 34638576148511) (lf 6510288921)) (node (node (lf 1187977) (lf 141304359002353) (lf 1187977) (lf 1187977)) (node (lf 8560118005452542083208) (lf 119860189937736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377182403) (lf 105181121531399715324264476)) (node (node (lf 396334361072549908) (lf 3260715) (lf 396334361072549908) (lf 396334361072549908)) (lf 1450033) (lf 12175328519692063694914) (lf 59930162520133)) (node (node (lf 2214846491) (lf 12482723845) (lf 2214846491) (lf 2214846491)) (lf 9076653869361651826838) (lf 123709085573325) (lf 495455339820105802))) (node (node (node (lf 79790579942186610048679940) (lf 141303419314385) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88858040197222780681601030) (lf 17046839422) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1144019321196298398) (lf 119311307448473)) (node (node (lf 12013707411) (lf 3318163) (lf 12013707411) (lf 12013707411)) (node (lf 129204361715875) (lf 123159932829786) (lf 129204361715875) (lf 129204361715875)) (lf 127007083520195) (lf 8523604047)) (node (node (lf 6789122479188201341064) (lf 3211591) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1466419) (lf 6241755211) (lf 129757943210148)) (node (node (lf 12819095707) (lf 16107044869) (lf 12819095707) (lf 12819095707)) (lf 105016045559979) (lf 5704933443) (lf 68726792478821))) (node (node (node (lf 1286289) (lf 17114783975) (lf 1286289) (lf 1286289)) (node (lf 8486322021408760414342) (lf 109962437656616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5570601027) (lf 423388948615217178)) (node (node (lf 5704491029) (lf 3260687) (lf 5704491029) (lf 5704491029)) (node (lf 7315234853) (lf 138553766936676) (lf 7315234853) (lf 7315234853)) (lf 3837319124235667931144) (lf 53332690051153)) (node (node (lf 120407194837147) (lf 3162463) (lf 120407194837147) (lf 120407194837147)) (lf 4094058533) (lf 1695823) (lf 62129454227497)) (node (node (lf 123705863954589) (lf 12483354682) (lf 123705863954589) (lf 123705863954589)) (lf 4094124077) (lf 46734814781461) (lf 139104396091627)))) (node (node (node (node (lf 1597573) (lf 9298240007367613317292) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 17046757502) (lf 11476983971) (lf 11476983971)) (lf 138551150084252) (lf 51682952757318)) (node (node (lf 1302663) (lf 8523595838) (lf 1302663) (lf 1302663)) (node (lf 128104984289447) (lf 139650191573046) (lf 128104984289447) (lf 128104984289447)) (lf 46734412161093) (lf 68725718605853)) (node (node (lf 100615985504407) (lf 3326241) (lf 100615985504407) (lf 100615985504407)) (lf 7449468971) (lf 7969930299079227113608) (lf 1153045214564909216)) (node (node (lf 4093878293) (lf 1089543) (lf 4093878293) (lf 4093878293)) (lf 101717107859607) (lf 53331750412365) (lf 1049465172316979368))) (node (node (node (lf 1613957) (lf 62129856716849) (lf 1613957) (lf 1613957)) (node (lf 125905424130211) (lf 15033573472) (lf 125905424130211) (lf 125905424130211)) (lf 69823216672815) (lf 53332287332425)) (node (node (lf 1204243) (lf 141304291885296) (lf 1204243) (lf 1204243)) (node (lf 58827831877675) (lf 128656283091016) (lf 58827831877675) (lf 58827831877675)) (lf 125908377247941) (lf 69825498701915)) (node (node (lf 88520954929301) (lf 3244337) (lf 88520954929301) (lf 88520954929301)) (lf 3288703017) (lf 129206375243971) (lf 57731139018789)) (node (node (lf 2080595991) (lf 14227767301) (lf 2080595991) (lf 2080595991)) (lf 12416630936) (lf 132506252353743) (lf 495454789460115498))) (node (node (node (lf 6198790635083801870468) (lf 1153054011597586608) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 96218610196643) (lf 109961363914776) (lf 96218610196643) (lf 96218610196643)) (lf 4228358193) (lf 119311240331416)) (node (node (lf 14161207443) (lf 3211529) (lf 14161207443) (lf 14161207443)) (node (lf 1053937981860438178) (lf 131956025983066) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1035937878814244998) (lf 140202833862875)) (node (node (lf 7969822190145161576584) (lf 3195211) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 417811) (lf 7315529805) (lf 135805324288167)) (node (node (lf 14966841503) (lf 17046683653) (lf 14966841503) (lf 14966841503)) (lf 103916399583387) (lf 679955) (lf 68726792478765))) (node (node (node (lf 1417349) (lf 2072701) (lf 1417349) (lf 1417349)) (node (lf 26940786663461) (lf 125355600674856) (lf 26940786663461) (lf 26940786663461)) (lf 6644359235) (lf 122610245066907)) (node (node (lf 117108525670547) (lf 3195157) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992683) (lf 16913318012) (lf 12684992683) (lf 12684992683)) (lf 119310502125765) (lf 436900847076180048)) (node (node (lf 102815008776339) (lf 3195235) (lf 102815008776339) (lf 102815008776339)) (lf 4026941476) (lf 7449747535) (lf 7584161865)) (node (node (lf 1008894837821505680) (lf 14228185172) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4094124061) (lf 396363501956268052) (lf 130307900350669)))) (node (node (node (node (lf 1335443) (lf 69826572574799) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 11275477032) (lf 1351717) (lf 1351717)) (lf 4228341791) (lf 51682550005782)) (node (node (lf 1695903) (lf 141304358953151) (lf 1695903) (lf 1695903)) (node (lf 128104984289445) (lf 123157785346106) (lf 128104984289445) (lf 128104984289445)) (lf 97926090784102505085681668) (lf 68725987057741)) (node (node (lf 819742003801809030) (lf 3309861) (lf 819742003801809030) (lf 819742003801809030)) (lf 4058562945784431853606) (lf 8560262142083443753096) (lf 7181475939)) (node (node (lf 10805813403) (lf 1089553) (lf 10805813403) (lf 10805813403)) (lf 100617327796375) (lf 62128917192783) (lf 61030211084387))) (node (node (node (lf 319495) (lf 508967238280806448) (lf 319495) (lf 319495)) (node (lf 1026913085091496068) (lf 1884305) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 105015911309471) (lf 48933972287513)) (node (node (lf 5570207763) (lf 3162371) (lf 5570207763) (lf 5570207763)) (node (lf 10994736874783114616866) (lf 119860995244116) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8412670172895966150788) (lf 6510338079)) (node (node (lf 119307817394327) (lf 3309887) (lf 119307817394327) (lf 119307817394327)) (lf 91882494582086001678942224) (lf 129207314800843) (lf 468429893160960036)) (node (node (lf 6375596055) (lf 15033171973) (lf 6375596055) (lf 6375596055)) (lf 33539064422427) (lf 132506252353737) (lf 129758144315562))) (node (node (node (lf 368657) (lf 811091) (lf 368657) (lf 368657)) (node (lf 127005338443943) (lf 125354526933016) (lf 127005338443943) (lf 127005338443943)) (lf 4161241136) (lf 52233044189259)) (node (node (lf 1220629) (lf 3195149) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 15436873824) (lf 1417261) (lf 1417261)) (lf 44535120453701) (lf 140202699612367)) (node (node (lf 32437539397651) (lf 3178833) (lf 32437539397651) (lf 32437539397651)) (lf 3959840803) (lf 3984911095072614334532) (lf 135255501365414)) (node (node (lf 2214846489) (lf 1187975) (lf 2214846489) (lf 2214846489)) (lf 102816351084699) (lf 14295916739) (lf 68727060930637))) (node (node (node (lf 1679533) (lf 8389361724) (lf 1679533) (lf 1679533)) (node (lf 57727649128485) (lf 138549740404776) (lf 57727649128485) (lf 57727649128485)) (lf 13624713411) (lf 122060489244826)) (node (node (lf 1237015) (lf 3211543) (lf 1237015) (lf 1237015)) (node (lf 15906250925) (lf 139653681234026) (lf 15906250925) (lf 15906250925)) (lf 114912455614601) (lf 436899747296051232)) (node (node (lf 837756402579759250) (lf 3309933) (lf 837756402579759250) (lf 837756402579759250)) (lf 4026826772) (lf 6375989319) (lf 132506789404901)) (node (node (lf 2617548835) (lf 15033491552) (lf 2617548835) (lf 2617548835)) (lf 499757) (lf 117112149942421) (lf 139104396091621))))) (node (node (node (node (node (lf 548869) (lf 139104127590605) (lf 548869) (lf 548869)) (node (lf 3422871587) (lf 15704342535) (lf 3422871587) (lf 3422871587)) (lf 8389107757) (lf 972894631594852500)) (node (node (lf 385055) (lf 17181941948) (lf 385055) (lf 385055)) (node (lf 468400752277356552) (lf 119858981978166) (lf 468400752277356552) (lf 468400752277356552)) (lf 945866985711370435) (lf 53332555817037)) (node (node (lf 3691192343) (lf 3195163) (lf 3691192343) (lf 3691192343)) (lf 1433647) (lf 114912455598217) (lf 123710025113761)) (node (node (lf 2214830107) (lf 3309935) (lf 2214830107) (lf 2214830107)) (lf 34088551858198) (lf 14027448519) (lf 128108608430249))) (node (node (node (lf 73733) (lf 13503521126143666798638) (lf 73733) (lf 73733)) (node (lf 6778298403) (lf 13422362641) (lf 6778298403) (lf 6778298403)) (lf 8523341871) (lf 5973385241)) (node (node (lf 270353) (lf 1153061708849987774) (lf 270353) (lf 270353)) (node (lf 6789194545579406164104) (lf 138550948364346) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907571876035) (lf 105181121531399715726983196)) (node (node (lf 18143619768329) (lf 3162411) (lf 18143619768329) (lf 18143619768329)) (lf 12819226795) (lf 58829979607107) (lf 13060772240729089523746)) (node (node (lf 12684861589) (lf 11275378728) (lf 12684861589) (lf 12684861589)) (lf 9076653869361651925158) (lf 101553310987325458780586000) (lf 61030076801099))) (node (node (node (lf 1630343) (lf 141303419347153) (lf 1630343) (lf 1630343)) (node (lf 30239321546787) (lf 16912449553) (lf 30239321546787) (lf 30239321546787)) (lf 140200551833759) (lf 5973286937)) (node (node (lf 3025491222364862709779) (lf 3252619) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 129204227498147) (lf 131955623329876) (lf 129204227498147) (lf 129204227498147)) (lf 5302181955) (lf 6376087583)) (node (node (lf 119307280490633) (lf 3260741) (lf 119307280490633) (lf 119307280490633)) (lf 797232803100295312) (lf 1053962173398212802) (lf 128108474179749)) (node (node (lf 12819112095) (lf 1884293) (lf 12819112095) (lf 12819112095)) (lf 270248416591036442) (lf 1728595) (lf 68727060930667))) (node (node (node (lf 630813) (lf 2023603) (lf 630813) (lf 630813)) (node (lf 127005875364007) (lf 139648178307096) (lf 127005875364007) (lf 127005875364007)) (lf 1597507) (lf 423388948615282762)) (node (node (lf 1946361877) (lf 3162383) (lf 1946361877) (lf 1946361877)) (node (lf 4094042157) (lf 15436906596) (lf 4094042157) (lf 4094042157)) (lf 48933703852041) (lf 1144037465621381278)) (node (node (lf 10404368998033204142098) (lf 3244381) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12550824099) (lf 15906513101) (lf 1908841)) (node (node (lf 6509830173) (lf 12214255623) (lf 6509830173) (lf 6509830173)) (lf 855786745484361882) (lf 1744981) (lf 110016824881924623630434348)))) (node (node (node (node (lf 9518817198302440767492) (lf 8855504637150434525356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11208532131) (lf 16912449543) (lf 11208532131) (lf 11208532131)) (lf 103916332482716) (lf 6376022039)) (node (node (lf 1302673) (lf 69826438225983) (lf 1302673) (lf 1302673)) (node (lf 128104447402149) (lf 128655075131446) (lf 128104447402149) (lf 128104447402149)) (lf 46734412128323) (lf 68725718605909)) (node (node (lf 84022336846697872777953286) (lf 3211553) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7449485359) (lf 128107668971721) (lf 141302345375905)) (node (node (lf 2214830101) (lf 3219847) (lf 2214830101) (lf 2214830101)) (lf 101717107957927) (lf 14966972615) (lf 132506789159081))) (node (node (node (lf 1122437) (lf 62129856946257) (lf 1122437) (lf 1122437)) (node (lf 6778363941) (lf 14630469649) (lf 6778363941) (lf 6778363941)) (lf 69823216705591) (lf 729161)) (node (node (lf 1319057) (lf 141304359002337) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034123400) (lf 123158724870216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111747322053) (lf 1826911)) (node (node (lf 396330512580509704) (lf 3309867) (lf 396330512580509704) (lf 396330512580509704)) (lf 3288719401) (lf 120410416455883) (lf 59930162520101)) (node (node (lf 2214846487) (lf 12483338298) (lf 2214846487) (lf 2214846487)) (lf 9076653868811560468630) (lf 132505178595533) (lf 495455339820105770))) (node (node (node (lf 79791760533807327459983364) (lf 141303419314353) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10846892702916925472774) (lf 92369177608216) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1144019321196232862) (lf 123709622395033)) (node (node (lf 14161191059) (lf 3326211) (lf 14161191059) (lf 14161191059)) (node (lf 129205167055019) (lf 125358956118106) (lf 129205167055019) (lf 129205167055019)) (lf 127007486189767) (lf 8523603999)) (node (node (lf 7969714099905612644488) (lf 3227975) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 450611) (lf 7315497035) (lf 1062977070777794724)) (node (node (lf 14966579355) (lf 16107217008) (lf 14966579355) (lf 14966579355)) (lf 105016045559963) (lf 5704933395) (lf 59930565189709))) (node (node (node (lf 1417361) (lf 17114783927) (lf 1417361) (lf 1417361)) (node (lf 8486322024707362447494) (lf 116559507521576) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 6644342851) (lf 414381199000682522)) (node (node (lf 83418980732527781374738436) (lf 3293455) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315365933) (lf 139653278580836) (lf 7315365933) (lf 7315365933)) (lf 3837319128084159971336) (lf 53332690051105)) (node (node (lf 102814874558611) (lf 3211615) (lf 102814874558611) (lf 102814874558611)) (lf 4094058517) (lf 5436465227) (lf 7047258185)) (node (node (lf 123705863954585) (lf 13422362631) (lf 123705863954585) (lf 123705863954585)) (lf 4094124061) (lf 51132995510293) (lf 132507057873101)))) (node (node (node (node (lf 1204359) (lf 69826572574827) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 10200743953) (lf 12013854883) (lf 12013854883)) (lf 1564735) (lf 51682952757270)) (node (node (lf 1433735) (lf 69826371108926) (lf 1433735) (lf 1433735)) (node (lf 101716168335497) (lf 109963645616186) (lf 101716168335497) (lf 101716168335497)) (lf 55530505183301) (lf 53332555767885)) (node (node (lf 100615985488019) (lf 3178789) (lf 100615985488019) (lf 100615985488019)) (lf 4228243495) (lf 8560226109437932765320) (lf 1153045214564843680)) (node (node (lf 6241361941) (lf 1106053) (lf 6241361941) (lf 6241361941)) (lf 135802102669479) (lf 62127843434573) (lf 1080992019110232232))) (node (node (node (lf 1105927) (lf 508967238281003088) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 15301640209) (lf 125905692565667) (lf 125905692565667)) (lf 69823216672799) (lf 6510288981)) (node (node (lf 1543675923) (lf 141304291885280) (lf 1543675923) (lf 1543675923)) (node (lf 58827831894059) (lf 131954818023496) (lf 58827831894059) (lf 58827831894059)) (lf 7822338331541218279556) (lf 53332690034719)) (node (node (lf 101715094462613) (lf 3309873) (lf 101715094462613) (lf 101715094462613)) (lf 62125695672361) (lf 129207314784459) (lf 59930162274341)) (node (node (lf 4228112411) (lf 14228168788) (lf 4228112411) (lf 4228112411)) (lf 12416516248) (lf 123709085556937) (lf 130307900137643))) (node (node (node (lf 7379382255801213173892) (lf 1085497268139327664) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100616656707747) (lf 116558433779736) (lf 100616656707747) (lf 100616656707747)) (lf 4228358177) (lf 123159866572952)) (node (node (lf 12013756563) (lf 3227913) (lf 12013756563) (lf 12013756563)) (node (lf 1053944579064430763) (lf 138553095848026) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1035941177416278150) (lf 123710025195679)) (node (node (lf 7969822190145161560200) (lf 3244363) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3959873587) (lf 6241755205) (lf 128108608413863)) (node (node (lf 8191210140627843104918) (lf 17046741118) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911276715) (lf 6107586627) (lf 68727060930661))) (node (node (node (lf 1679493) (lf 68726792364093) (lf 1679493) (lf 1679493)) (node (lf 26940786663433) (lf 15436415016) (lf 26940786663433) (lf 26940786663433)) (lf 6644392003) (lf 122610245001371)) (node (node (lf 117108525703317) (lf 3227925) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906218155) (lf 17047535742) (lf 15906218155) (lf 15906218155)) (lf 128106595147973) (lf 436900847076180000)) (node (node (lf 120407194820755) (lf 3228003) (lf 120407194820755) (lf 120407194820755)) (lf 4026941460) (lf 5302214727) (lf 7584161833)) (node (node (lf 1008894837821472912) (lf 14630469639) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8389107771) (lf 414379549934518292) (lf 130307900350637)))) (node (node (node (node (lf 1597587) (lf 69826572574767) (lf 1597587) (lf 1597587)) (node (lf 2751766563) (lf 12214255633) (lf 2751766563) (lf 2751766563)) (lf 8523341883) (lf 1777753)) (node (node (lf 1695919) (lf 141304358756543) (lf 1695919) (lf 1695919)) (node (lf 128105521160357) (lf 125356808634426) (lf 128105521160357) (lf 128105521160357)) (lf 97926681079912863791333380) (lf 68725987057693)) (node (node (lf 819742003734659206) (lf 3162407) (lf 819742003734659206) (lf 819742003734659206)) (lf 11879702699) (lf 1663051) (lf 6778806339)) (node (node (lf 10537361557) (lf 1187973) (lf 10537361557) (lf 10537361557)) (lf 105015642742935) (lf 53331750395977) (lf 61030211084363))) (node (node (node (lf 581639) (lf 508967238012370992) (lf 581639) (lf 581639)) (node (lf 1026915284114751620) (lf 15704342545) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 140200551866551) (lf 5973385241)) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (node (lf 10994736881380318609451) (lf 123159530176596) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 8412670172896167501956) (lf 69825498701903)) (node (node (lf 119307280507017) (lf 3350935) (lf 119307280507017) (lf 119307280507017)) (lf 97318524526761) (lf 129207314768067) (lf 486444291670442020)) (node (node (lf 6375858207) (lf 15033475168) (lf 6375858207) (lf 6375858207)) (lf 2287666513556575436826) (lf 8265082710607389065360) (lf 129758144315562))) (node (node (node (lf 630801) (lf 811059) (lf 630801) (lf 630801)) (node (lf 127005875314855) (lf 15436283928) (lf 127005875314855) (lf 127005875314855)) (lf 4161241120) (lf 52233044189211)) (node (node (lf 1677893651) (lf 3244301) (lf 1677893651) (lf 1677893651)) (node (lf 3288703019) (lf 128657893703776) (lf 3288703019) (lf 3288703019)) (lf 40136939708425) (lf 140202699612319)) (node (node (lf 50031738724379) (lf 3211601) (lf 50031738724379) (lf 50031738724379)) (lf 3959840787) (lf 14027432139) (lf 127558852591782)) (node (node (lf 53328528793625) (lf 10200743943) (lf 53328528793625) (lf 53328528793625)) (lf 855787295844221098) (lf 14295916691) (lf 68727060930605))) (node (node (node (lf 918828892453732484) (lf 68726725247036) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 216195324652584968) (lf 139649252048936) (lf 216195324652584968) (lf 216195324652584968)) (lf 14161584323) (lf 122060489179290)) (node (node (lf 30238247673875) (lf 3227927) (lf 30238247673875) (lf 30238247673875)) (node (lf 12684992677) (lf 138554572243056) (lf 12684992677) (lf 12684992677)) (lf 128107668906183) (lf 123710025179345)) (node (node (lf 981871590655615122) (lf 3342701) (lf 981871590655615122) (lf 981871590655615122)) (lf 1499191) (lf 7449731143) (lf 128108608659657)) (node (node (lf 2885984291) (lf 15301640199) (lf 2885984291) (lf 2885984291)) (lf 499741) (lf 119311307415701) (lf 132507057823949))))) (node (node (node (node (node (lf 286727) (lf 139104127590573) (lf 286727) (lf 286727)) (node (lf 6644097059) (lf 15704580202) (lf 6644097059) (lf 6644097059)) (lf 8389107741) (lf 117112082825364)) (node (node (lf 647199) (lf 140754468831420) (lf 647199) (lf 647199)) (node (lf 97318121824421) (lf 123157516910646) (lf 97318121824421) (lf 97318121824421)) (lf 1613893) (lf 68725987057755)) (node (node (lf 2080563219) (lf 3244315) (lf 2080563219) (lf 2080563219)) (lf 3288719403) (lf 128107668906181) (lf 141302345490593)) (node (node (lf 1946378261) (lf 3342703) (lf 1946378261) (lf 1946378261)) (lf 30239925518358) (lf 14966989007) (lf 132506789388489))) (node (node (node (lf 172037) (lf 13503584176538449985582) (lf 172037) (lf 172037)) (node (lf 3020234789) (lf 13422960712) (lf 3020234789) (lf 3020234789)) (lf 8523341855) (lf 6510288969)) (node (node (lf 401425) (lf 140754602934462) (lf 401425) (lf 401425)) (node (lf 8560118009301034123428) (lf 139650460008506) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 117111747289283) (lf 105181121531399715726917660)) (node (node (lf 48930482233367) (lf 3195179) (lf 48930482233367) (lf 48930482233367)) (lf 12819226791) (lf 12175256455500821782594) (lf 1876069)) (node (node (lf 846764701413228692) (lf 12214255621) (lf 846764701413228692) (lf 846764701413228692)) (lf 9076653869361651925142) (lf 101553901283135817486237712) (lf 61030076801067))) (node (node (node (lf 1122313) (lf 141303419347121) (lf 1122313) (lf 1122313)) (node (lf 30239724216359) (lf 16912621692) (lf 30239724216359) (lf 30239724216359)) (lf 860289795624386718) (lf 123709622493385)) (node (node (lf 10134659219) (lf 3260675) (lf 10134659219) (lf 10134659219)) (node (lf 129205167038635) (lf 138552693194836) (lf 129205167038635) (lf 129205167038635)) (lf 12027628456416746422278) (lf 69825364451407)) (node (node (lf 119309428007061) (lf 3342661) (lf 119309428007061) (lf 119309428007061)) (lf 1080961229026328720) (lf 1679437) (lf 130307497435301)) (node (node (lf 14966595743) (lf 15704342533) (lf 14966595743) (lf 14966595743)) (lf 279255615845777434) (lf 696403) (lf 62129722712141))) (node (node (node (lf 630829) (lf 1728691) (lf 630829) (lf 630829)) (node (lf 6715398561535624495238) (lf 100066832859176) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4765294659) (lf 3468402267056396386330)) (node (node (lf 46731190542357) (lf 3211535) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315267629) (lf 128658162139236) (lf 7315267629) (lf 7315267629)) (lf 3837319128084159971396) (lf 1144036915530023070)) (node (node (lf 10404369013426501156891) (lf 3277149) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12550824083) (lf 15906480325) (lf 7584161893)) (node (node (lf 6509830169) (lf 12214919222) (lf 6509830169) (lf 6509830169)) (lf 1548349) (lf 51132995625029) (lf 110016824868412175078228012)))) (node (node (node (node (lf 1204357) (lf 9298240007368015970476) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 16912539772) (lf 11476967587) (lf 11476967587)) (lf 138551150198956) (lf 5570617367)) (node (node (lf 1433745) (lf 8523726942) (lf 1433745) (lf 1433745)) (node (lf 101716705222823) (lf 131953610063926) (lf 101716705222823) (lf 101716705222823)) (lf 55530505150531) (lf 51133398294557)) (node (node (lf 87421443301523) (lf 3244321) (lf 87421443301523) (lf 87421443301523)) (lf 3154468903) (lf 128107132035209) (lf 1153045214564909264)) (node (node (lf 4093911069) (lf 57349) (lf 4093911069) (lf 4093911069)) (lf 105015777091751) (lf 999913480378728646) (lf 1080992019110461640))) (node (node (node (lf 1220741) (lf 62129856946225) (lf 1220741) (lf 1220741)) (node (lf 88255274378863047984037892) (lf 14630920282) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216705583) (lf 5973286937)) (node (node (lf 1450129) (lf 141304358904033) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034107016) (lf 125357748158536) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907840344261) (lf 6510338139)) (node (node (lf 396334361072549896) (lf 3178801) (lf 396334361072549896) (lf 396334361072549896)) (lf 62125695688745) (lf 129206509478091) (lf 55531981545509)) (node (node (lf 4228128799) (lf 13422362629) (lf 4228128799) (lf 4228128799)) (lf 101717107875993) (lf 123709085573321) (lf 495455339819909162))) (node (node (node (lf 79791760605864921497911300) (lf 141303419117745) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10846928735012546469894) (lf 100065759117336) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 1144019320927797406) (lf 123159866671304)) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 129205167022243) (lf 15436824666) (lf 129205167022243) (lf 129205167022243)) (lf 127007486173379) (lf 105785658228184424664121374)) (node (node (lf 7969822190145161576596) (lf 3342663) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 483379) (lf 5436448837) (lf 127558718357668)) (node (node (lf 12819095703) (lf 16912449541) (lf 12819095703) (lf 12819095703)) (lf 103916399648939) (lf 745555) (lf 59930565189677))) (node (node (node (lf 1679505) (lf 16577781943) (lf 1679505) (lf 1679505)) (node (lf 8486322024707295297670) (lf 119858042454056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5033746499) (lf 423388398255423514)) (node (node (lf 86321931657363) (lf 3326223) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686315) (lf 15705358442) (lf 11879686315) (lf 11879686315)) (lf 3837319128084159954952) (lf 53332689952801)) (node (node (lf 120407060603027) (lf 3318163) (lf 120407060603027) (lf 120407060603027)) (lf 3422855189) (lf 5436465223) (lf 7047258153)) (node (node (lf 123705863938201) (lf 13422878792) (lf 123705863938201) (lf 123705863938201)) (lf 8389107771) (lf 414379549934633028) (lf 132507057873069)))) (node (node (node (node (lf 1335431) (lf 62129856929871) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 10201735192) (lf 12013887651) (lf 12013887651)) (lf 4228341815) (lf 48384015122454)) (node (node (lf 1695879) (lf 69826371108926) (lf 1695879) (lf 1695879)) (node (lf 128105521160359) (lf 116560715481146) (lf 128105521160359) (lf 128105521160359)) (lf 55531042054213) (lf 68725987057749)) (node (node (lf 711652314142883974) (lf 3195173) (lf 711652314142883974) (lf 711652314142883974)) (lf 7449468967) (lf 8560262138234951729288) (lf 9445746397715736690848)) (node (node (lf 6241624093) (lf 139269) (lf 6241624093) (lf 6241624093)) (lf 105015642841255) (lf 53331750412361) (lf 1080992018976014504))) (node (node (node (lf 73735) (lf 508967238281003056) (lf 73735) (lf 73735)) (node (lf 125905692598437) (lf 15302008932) (lf 125905692598437) (lf 125905692598437)) (lf 96114251522628260181950494) (lf 53332287332377)) (node (node (lf 1812111379) (lf 141304291786976) (lf 1812111379) (lf 1812111379)) (node (lf 58827831861283) (lf 138551887888456) (lf 58827831861283) (lf 58827831861283)) (lf 8412634141899923931268) (lf 6510338127)) (node (node (lf 119307280507029) (lf 3162431) (lf 119307280507029) (lf 119307280507029)) (lf 7583703085) (lf 120410416439491) (lf 486445941139456068)) (node (node (lf 6375596059) (lf 14630469637) (lf 6375596059) (lf 6375596059)) (lf 1531963) (lf 132505178579145) (lf 15839617226))) (node (node (node (lf 7379454313395251101828) (lf 1153054011597390000) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127004935774371) (lf 119856968712216) (lf 127004935774371) (lf 127004935774371)) (lf 4228259873) (lf 1794139)) (node (node (lf 14161240211) (lf 3260681) (lf 14161240211) (lf 14161240211)) (node (lf 1053944578930204834) (lf 139652607492186) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1035941177349128326) (lf 140202833862863)) (node (node (lf 1269787) (lf 3293515) (lf 1269787) (lf 1269787)) (lf 3691405347) (lf 7315497029) (lf 135805189808295)) (node (node (lf 1318945) (lf 1187847) (lf 1318945) (lf 1318945)) (lf 105015911276699) (lf 6107586579) (lf 62129722662989))) (node (node (node (lf 1417373) (lf 8389492828) (lf 1417373) (lf 1417373)) (node (lf 57727649128487) (lf 128654135607336) (lf 57727649128487) (lf 57727649128487)) (lf 3615931174303144902723) (lf 120410684874907)) (node (node (lf 702645114753925252) (lf 3277077) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11879686309) (lf 131957099724906) (lf 11879686309) (lf 11879686309)) (lf 110514274869385) (lf 436900847076114464)) (node (node (lf 120409073901723) (lf 3309923) (lf 120409073901723) (lf 120409073901723)) (lf 3355738132) (lf 6375989323) (lf 62129453998121)) (node (node (lf 1008894837687255184) (lf 14630838362) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 68723570860077) (lf 119311307530437) (lf 139104127639757)))) (node (node (node (node (lf 1597603) (lf 69826438324303) (lf 1597603) (lf 1597603)) (node (lf 55528088969251) (lf 12215001142) (lf 55528088969251) (lf 55528088969251)) (lf 4228309039) (lf 6510288981)) (node (node (lf 927837191354318982) (lf 140204310257855) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521225897) (lf 15436562490) (lf 128105521225897) (lf 128105521225897)) (lf 97926681115943859833552900) (lf 68725718556749)) (node (node (lf 1253401) (lf 3211559) (lf 1253401) (lf 1253401)) (lf 11879702695) (lf 58829979623499) (lf 6778806307)) (node (node (lf 12684861595) (lf 10200743941) (lf 12684861595) (lf 12684861595)) (lf 135802505322663) (lf 62127843418185) (lf 61030211084331))) (node (node (node (lf 1122439) (lf 508966138500743216) (lf 1122439) (lf 1122439)) (node (lf 1026915284316102788) (lf 15704662122) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 140200551866543) (lf 6510288969)) (node (node (lf 3422740499) (lf 3195139) (lf 3422740499) (lf 3422740499)) (node (lf 102816082665643) (lf 125358553464916) (lf 102816082665643) (lf 102816082665643)) (lf 1630279) (lf 69825498701855)) (node (node (lf 119309428007063) (lf 3178821) (lf 119309428007063) (lf 119309428007063)) (lf 132503030849709) (lf 981897982156300482) (lf 486445941139210276)) (node (node (lf 3468267126628559306774) (lf 15301640197) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 279256166205636650) (lf 8855378520966094717072) (lf 15772237994))) (node (node (node (lf 237573) (lf 679987) (lf 237573) (lf 237573)) (node (lf 100617059360931) (lf 128653061865496) (lf 100617059360931) (lf 100617059360931)) (lf 34088887386144) (lf 51133398278219)) (node (node (lf 1946329107) (lf 3260685) (lf 1946329107) (lf 1946329107)) (node (lf 3020251173) (lf 131956428636256) (lf 3020251173) (lf 3020251173)) (lf 48933703852103) (lf 1144037465621479630)) (node (node (lf 50031738740763) (lf 3342673) (lf 50031738740763) (lf 50031738740763)) (lf 12550856883) (lf 13758980293) (lf 1108013067185733798)) (node (node (lf 6509830175) (lf 10201653272) (lf 6509830175) (lf 6509830175)) (lf 855787295844221082) (lf 14698569923) (lf 68726792429645))) (node (node (node (lf 253969) (lf 141304224653501) (lf 253969) (lf 253969)) (node (lf 468400752277372964) (lf 102266795671606) (lf 468400752277372964) (lf 468400752277372964)) (lf 13624729795) (lf 120410617757850)) (node (node (lf 1677910035) (lf 3277079) (lf 1677910035) (lf 1677910035)) (node (lf 15906218149) (lf 139654083887216) (lf 15906218149) (lf 15906218149)) (lf 128106595147913) (lf 141302345490649)) (node (node (lf 981886983818403986) (lf 3162479) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638307680279) (lf 7449862223) (lf 128108608659625)) (node (node (lf 3422855203) (lf 15301927012) (lf 3422855203) (lf 3422855203)) (lf 1024061) (lf 118761551708356) (lf 132507057823917))))))
set_option maxRecDepth 524288 in
private def p2311898 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x28ac3248a17020a31ac08289d7133202840fd88cb0c2e136c26e883f106a04b409782e3061a0634126806916662472465c9d71332217c2e98385001a0c54464824d1196248a637c4870436187405880af01560aa41208c6e98eb086c51d84870c3a02c405780ab0f060aa4120825d143e31d45198c6f98de125c513864d0a2a285c25f85c7020a185a63ac72718e6301c5254c73816202bc037806d18aa204442a4c7185d20b8c2314c6f9456192450b8c6d820a31ae1a6838698d304141c34c67869a0e12632c1df08421182631c0e506e931860748bb098bf079c37c4c5d87d2117262dc34f07d20dca62cc6b9111d315e05880af10b1315605880af11562162629c7c3188531463c28758989f23640344c4d8d5a1c52625c34f1893171c4304c47816202bc6188854988b1a5c43b4c438eda30aa620c7c110a930fe0cb806911b222f4112836b117621842e9800c987b1f2c5924b3b917a2cea61dc7cb10ed30e62e38c3781d217c261ac767148530ce1ff887a98631dec51d4c2f81d20dd2616c7c510ed30ae24b87369853022c41288ed12de26124a8c98b12a1104623d855f0975103e2088077081d309e12e82ac984b15942b18748984709843ad4c019802308c535876b155d308e3bb876914e530066008ae8981b01240984c01956a1dc453c4b9195621dc453a47178c9a1c5a305cb911346182c0158029004e30344e5837b06ee0f9c1ff885d139e220c3e087fb18012ea63c0875a97232ea44d38bf5133e0ebc5c84c1f8d5a30125d2cba9134d263e1a088588c172ea44d3860b174a268c60f87650ef2270c4d7898f183b13343ac4ba58c162ea44d38b9181f600a4013837706960ea412e89c2931f03ec014802706ee2e745c8460b8c162ea44d38bf5133e00a40138025075e268c60689cb06ee0dec42f83ff139e22c445589bb13a61ae45df888f0c2606e421284530afa263a305cbf5133e03ec4cc89910046187431186290c5a26cc4dd89af0c16014460e815302a206840f6870d01e2270c3c2851b0a3211e425684cd004201f404f8257067a0ab2305c62d135e188c4d9860b0046268c5d287650ede1dd44e189bf139612c43a787490ffe1d6c1068238974b03ec0148027004a0ddc5ce828106960d344d58241134e0eb420a843d174930863e08748983f03ec0148027004a0ddc140834b069a09041d489a6983b2fd44cf8029004e0ebc5bf89a6983712fc3b14c1984820e0a60bc42d177d30564e387cb137d304e4d98c118c462eca607c4231121303601480250eea300a605c241075130263e0883a980f1ae46024b91869626ac5c883a6980b108c4494c0386720a12600c73d137d2fd60828bf5134e21bc4e14bff973a26aa5fec6c317f31074449498f931e09f25fac63117ea2fe44e94bfb87ce0dea5fcc029004e009409881e713760dec1f383ff139e2fde456888497eb18c40148027004a2ecc09889b306ee0dec1a5845511261b0c4db8bf38bb221a25e7c571179d25ae0f3813091df262c4b548cf8116233c4774bf190661be25f7c3f507812fb62d186f897d7217c2f94be98b4613ba5f3c6ad0df12f960bc83e497c71ff403e4be18fd221525efc6bd11292f763a88bdb8f8221e25ecc4b10e912f364008bcc97af09743ad4bd586be10f41ef4bd3864e027a5e8c6bd0df22f3e2b9888e979b200c03e4bcb895a17fa5e4c3550705240e4c58902978f1ab44494bc583a6113a5e1c8930afe22425e0c08b02ca239c482c98d12092efe35c8892977b10544494bbb8c2615f44474bb99036223a5dbc6c311252ed61af83a6976700ac0138bb18b8e17ca5d7c3ef10f52eb6403807c97571ab44474b858056009c5c24ba98052009c5bf4ba78d66224a5d2c89313a52e8e2ec867a97430c5c4484b9f8052009c1bd48978d5a225a5cec34f173700a40138376973317144304b97805600a439d4b958d0e21ea4cbc36306c200824c7c9970006263c045825111d22e4e4c48920972326644c8843b0872027a5c7c4b10a352e3625f8612971700a40128284971323a44a6c98912992e1e4588880970b17242f94b8380560094275856f09dd24ae484898312552e061a783f506e52dfe1a6837696fb125c39d4b7b8b9221825bcc4690a92149c24e8b7792a2262c49f4b758e9e1d2c2b387ff00f92dce3a7874b0ace12d25b8c2cf0f7d2dbe38d87c30f592db638d87cb0f552dae2b082f500f92da616483e496cf15844404b65857e0f825b1c8ab11412d863e1873696bf03a452c4b5d86e62d6e10d875096b3036c1bb4b5782f219ea58ecb1d0be52d56248873696a704141c24b5187be2d3e43288a2969b038c1ba4b4b90d621a25a4c8bf00192d1e07185f0966b00341168b34968b102c5974b438f721efc180856100f92d064738b3f80d2230446d4b3d917a038c59dc8bb00192ce60758b37801a2cd603488bb1667262c46c4b318ece1ce2597c7f90fee01f2596c53b0db619e2595c86516252ca62168890964f1f54592c3ff10f113262648b238a6e1212590c00d011622fc4c688e6963f239c0454b1d81f62c6e06d80d896330d544304b1788f61eda58ac2570ebd2c4e12e875e962312ac3024b0f8c3a2c142ff84b1161b18a43168aac961718b45404b0995ca1d9c5784b078c522b62582c6230c522af2581c02f019206740bd808d00f9) (ReplayFast.packedGroup 6 0x6541ba48e180d225bc4704df38d8637c62e786129bdf216c39b4ded90ce0f7a6f5cac31bd31f1443c4de78d0e2aea6f2c32b055d378e12080fb070d378646988c5918a0032238c47110c1377e3438c2c928726244a14ddd86160c241c14ddb87ce0f726ecc3e71baf036c1ba4dd590be32da4a0c98d1281374e3e18ac29ba3223430c8dcf897e1d726e6c20f0479372e028814a9b9303240ce80f89b8f085410983dc9b8b0b4c1ee4dc3897e1d626e0c6151b7f1ab44544dbd86460f926ddc5b50e2136e616783dc9a870d9c6a14db7890e1cea6dac7d510f136ce34388769b63173c55d4daf8fda1eda6d6c4af0e9136ae1f283dd033e2d0a6d4c08b11ca23426d3c7c1107d2f8e3e087b890171ffc5f14809901201ec4054da581ae21a26d1c08b11ca24ba4a4c98b1291368639c873f0e3a126a6cfc25d074936763b58cb29b370d5421683c09b33098c1d6444b80f201dc40644498cf20c040cf8b6700f90eae225809908910e8e1d588650745365e4378bd69b2b041430c4d938d3a21ec0c786f49b2310d46c7c6cd1125326e4378c9a9b1b29c456f8ae315360ce420e845a99830d7c43483dd07c610ec6604d8b89a2161442a4d898d6e1be46c3c56f0c25361603c807b0819360e30f8cac9b030fbc5504b7396e635fe019874e9afb15942de4d7b86aa35e620b83829aef0d2c4344d7584661d2a5e9c04317a535ce21f88a2996318cc2e48cb09ae311144524d6f869e0d3453f4d6d803a007c69e4d6b8cf619f424185409ad31c6c57748e5931623926b3c47b0a81359601781a51799358e01780330c0d358645c88a092ff262c4bf4d5b829a12fc6ad48bf931a236c45f8069001a089c1fd835106e5357e045810d11d6260c47f4d5d869e0dca6adc0fb0c2d356621e83ac9aaf0d345a94d55867220fa5f0c0b1015e2f826a9c33908c133ee05880af19f5354607d8c669a9f108c50f4d4d811a01ac6a5c0d502f5352624b84e6932f26744ed89969a8f0234035835f06c605ea6a2c4151121350e06783de9a8308ac1bb4d3f9156343269ec36910d1310605880af188134ee12b875a9a7301241404d378c8a01242754d3590de1d62699c7650ee62e3c5134ceb882a108c20e8cea9a6312fc697c5cf0d5e18a43094b8f816202ac5c74d2d8b46139a695c6390bdd34a627182849a4f1abc67a4d258d66223a691c41d1121348600d801f0bc5347e1a783749a3b21b44504d1b8436316a68cca3f0f86345e0ac8d158e361ce2689c77f0e9123a6474808a9a231dec3a44cd599aa28aa687c72310c1343643588a09a171fec64b4d09816202bc3b288589a0f173c30a4d05885a224a681c5cf0d5e1852680c5a30df5326600e8179193133fe490838499fb1f043a54cfb8f82215a67cc7d510ed33de1f78a2299eb168c31f86f299e70d341b94cf1882a228a677c4550de9334e3218cd299db08ac39d4ceb9446287c1af83de99d31f0439b4b899712022a673c0e906ed3396115837299c718f461b4ce1902a1edc51f4cdf90d628ea66ec3e90781336e0a3813f01b133661a6886099af036c0a68cd581d2285a669c1e70de93346115837a999f0ce41414cbd8b8e1ab465e4ccd8c46332e2e3861499930fa45114cc7998a285a629c71b18a533163128c38998702340358cc181ae05f265fc08d13b6034c08b4cbd8c46185265dc0fb0c2932e6035899d019a03e265bc1050c2932d605880af0fd6215a659c339106d32c624b85ee995f1b4c38a4cad8b8e17ba655c815111d32a638d87c30e71329e3b68b7c994b0dec651c3e7111132860ee86f891b301a4293895111b1327e1aa8c48993b098c3b14c9b84c61d7a64cc5410d01325e4558882992b171c2f84c9391562202648c5410cfd323e24b8be8991b168c41a4c8b8b4620fa0acc1590456286a644c4950e6d321e2e88b3a990b1ab433c4c83820a31ca640c27908c531fe3e0888898fb1f2c43c4c798d3231d62e585cd166d31ce20b838497cf1c6c3e688bb89321cda0acca3b043628fc05780ab011e01b40ac88bb0552090412b825d05a628fc39388bb117a290c6398a4b143e02c4057808f011a01bc036844f08460e0c1a583551446215442c881110fe0f72490c105142d22f638d87c30ece1cda45dc71b0eca1e0c39b87c31485056651d821b147e1c9c30e89d7133202bc05580a100de01b463a8a43101a056450f886f04ba0aa41528785075e289c50b8495091608941168921169201a446c88bd117600342e980dd0c2e137626e812c96930784072812a9243275c4cc80a101f603fc00688bb117a236403481e101ca0ff41ba845d069610541d648cb801a247c462c98d117d23060f3846282b3232c51987330e6a28ec138821b13ae266405780ab01422d2412081fb05521e1451384950916168c41f883505c60c3440b824d123a247c49088bd1182231446c88bf11d201a4006808b03ca04240ac86bb084206fa5a4c7350c3a1ccc6358105142e04240858a3313ae2664050834d07061054112822d0846107c525886b18f231f422b8be7106a168c2cd8a270116192c4738a2b118212445a44be790662f9c4544c7d906e20fc23188170a9e31ee0f28b419682022a63cc3e707fe22245234c7790be0e1a637c879148d2cce25f8616919718743998735147609c438d8c6f0f0a289c62184950916)) (q (ReplayFast.packedGroup 6 0x1c7401e85ef192a125c0718ec29d8b00f42ba8ec3898e00344a74ec1869e21841bb8d5d0e3a1c7c07580e307e22cec6278ebf8d2a3af624c85ee9d77230c4aa4eb995361abc54c4eb7957a1abc55d4eb5914a3ace4358ace9d633aa45fc4eaf920a2c7a756c6f517a21a545a04eab87d2280a754cea90d721b0c5654ea995c61abc56b4ea78b0e163428c4ea5882e0fbc22d4ea3859e36aa750c5a10b362d0274fcaa11d3b105c1e04e9b8a02141c42a4e99930631f44c84e97951a1f2c5444e95839a05f2749c04905093a46571868715ad3a3e576876f14f93a36405807d09661d42745c2610ec53a261678e130f713a1e70987b69d0b02742c58e838f7e27dc1684e818f021d6273fc1d1023539f65288d05149d39ee2c385c29cdb2fe47364e739ce639e657d87cb15d939de6828a8f19562a3273ac1cd02f539ce57d8e6915d939c66b48e6f8f961cda736cc0514fd39ae4c889831cd31c6c39b4e599cb22bdc3e58ae89aff00c46bf46e381321b9236fc6e301361b7a733c09701261b92732c8410f6d398e2ed88689cc3074408b4e5f895a144a72ec4a30a25396e0e8811c80af02ac02b4e598f8a1f545734b038bb212ac29e86070f6e27dc33f87f31605395e56c86871599395652b81051509394e314863114b1394600f82170a7e1efa4f3c9e71c9f0fd443c4e4d85de1ee2725c62913b139264ba868713b1391e23d84a7141d38fe3ad876309fa1e5a6e6c3690082010c1d14d9980f205ea68cc04500861d8a509c60f070d283e3db89f7102527ce10789f2941708ac5c04a078bb214f429a84b70bfd279e4f3887694070d3c67249ff882e116a4fdc53d090927de3db82f50f7d27ce178823893df2c5c259853f0f6d279e54d86871531278e3b38d188043273401049df936a279a4edc9a913c527464e889de93b326f44ed49b993aa27624c8c9c9132126364d8898c931726844c54989938a26224c1c9c1130525e64d2897892ef26b44bb4975937225d24cec86f1b31027e4ce809e92e726744b9496f933625ba01fc02d007d00d64c98034927b008c49e49eb806237324cac31d1c7d015e016805680a700b40294055805a0152026c0a30099012e051804a809f028c027404d806e0132025c0370095013e01b804e813f265404f40198032027a00bc017013d005600a809e8043282c01049e793e600824f1c9e70041277e507802093b727ec01049d9942600824c8ca07004126364f780209317277c0104989940600824c1c9ff004125e64f1802092ef27ac010497593ee00824b9c9db004125be4ec8020812b0254010409381260082022c0450041010e0218020807f00fc0104035806a008249ec9910041025e04b8020808301040104069927a01a2006c93d0019244e49e8912920324f4480408b92de022a464c96f1191255e4b7895691bf260c46f48cd93062332463c983118d25164c1894491af260c46b48eb931223aa461c989118524664c4891891fb262447e48f5931223d246ac98911a91c964c6872492c726344bc4953931a258a49bc98d12a5249e4c68926922f263448b48f3931a23ca492c98b126d24764c5892491f3262c48e48ed931623e2392c9730e4923ae4ba872491c725dc392408b91da022a46fc8eb011501a6471806891bb237403448cd91be01a2006c8cd00192326464800c918f231c00648c3918600326c5c0451b15369606a8da49933178464c4d9986c2366271ec86f1c79367e4378d9e9c8b22ac684433b814e0cea0f4c0a503d103b601380ec845f00a4117410d80720432126c03b0499092e01d824a849f00ec127425180760942263c03d098d1276015849c96f300ac5bc449b8056126a24fc02b093d169605485a4809b0094026404b804a012a2d4c0a90b51169e05485a6809f00940274dcd85e2373271fc0af1c7d35f60588d7c97c31dec5f04cb5915632d22e1c0b10b85135e02284d689a3011426844d3808a134a26ac04509a912e601984b880af00fc02b45bd816216f22e0c0b10b8116fe05885be81ef00bc07b40f9805e03e21a2c0af06890d26057834883e302b40f841f5815a07d2029c03f00a507de05681f680ab00fc02a41178082045a08dc04102350466020811884db010c13642678086099a08ec041023912d601984b4868f02bc1a3423f806208fa0f9c0ad03e509ae021826a84df010c1374269808609a225dc033097512de01984b6897b00cc25e423d806208f211dc031047508e601882389b9300bc6e44d678abe359a208c0330821390e318810507120e14120885f16661d82720c631196d38fe17783469c7b0d7c6cf4e3b83ce117271cc07b082538de40a88909c6b14ec33c4e3398321d6a718c53b0f6d38be20a8bbe9c5b03bc0d34e2b977e2af2714c0510a3137ae6f58ac49c4f12943a74e2588662242711c6b91955388602881549c3f12fc3af4e1d8d86223a70dc36707bd380615887ac91cf21ac45148db9c0a207c04588e7131a236c70087d30fa201a270cc8650eb5385e3f987b70abe1d2270ac1cd07bd384e3f687ef00f9384616383dc9c1f065443d48e591ca022a706c52f0f6d382e17a82d29c130bac1b94e0789da13bc233849e9c0b1a74701c40710f5380643c8877080e101434d80689bff0c6418b83829bfb10d46fdc6bf112537e6072840706e937de203887b1beb) (ReplayFast.packedGroup 6 0x1240974fef9f5e3f7c56485d914fa2b8c23881849fdb06e40d7812e89d3165c26184e89fd706f435b8b1e9fd306d47dc447187ea2ebc70288790d360fd45648a0315da0d3c5248a1113a6357478f8375043a237447080db11ea24b430186070c3a121c2588ab90ef23f9c0768fc1009213ac23984709fcf02dc05d83c510c20c447e64fdf9f5e195c0c28ee31fbe29c27f2c90502c93f8e3518fe1919a259a7efc3f5146226ec1a78baf10f237d47eec5590d4625a478f80689fb7005c4bc4fd9816e03b276fcedf01d93f5e1a783f5175e38141e088930d361afc7dc4f278d363c9a7eac6190c2603040864fd381da3f4605a85d30c293f3e2cb86f89f9b1e8c15d4fcb804e00945fa812c9f9312c43a64fc7814602a41ba80db0c0e121c2588a250ef213ba7e2cbaf0d3638142178431069e0fd46ae8f1f1f72087459f88e1078a2c7c49686bd0576236c4474fc3896217fa7e0cd5d1e3e3efe10e8b369f7b174c05e86149f7712ac2ff4fb9869e3c7c1ba88cd016e24240b24fb79e3e2cfa7d7c1851f5e3ea45714fb3835e1bd27d7c1851f5e3ea47d94fb59206313a7d9c34f07ea21e41df88910f821e7c15887b915b93ec61a78f6306ea038c0b24faf9f5e06125ddc6cb17753ebe7d78fa914e13ebe21784310cae3ea44fc89bb14623eb61a783f5175e21e478f8d5d1ec60dd42ac821d01c617a462788dd11862184481891d0e4205947d5c2bb07893ea634b8bae9eeb1af47ba448d91ca123458f4fa781ce04c2070c63511ca2c7c7a08f9f0be217bc24c8491189e0384462448d989e12344624fa58afa184a6c6c71f0e3a23120c2c18515c229c41f48a0315b20edc44087fb1b193e8e56f881515b93e867a08c371f3f172c2e688c49f3b1bc42774f9b91ca2c7c47488c3189e3d042464f1384260b42763c8c30366241c0b24eb188623b1a0c2c1851d623b8c7898a7c9f330fa471d4f97882e2a4a789ca491422274c1a786570c6a3d8c78f83e918b60dd410e80e31f2a3c4c7b4816507813c4e31a834f149228444e983e906ea03a40718c5b043a3c7c7b184170832106c7be86b70b8e1854309810d098a3c4a7cac9071212230c466869509193e4e1b0836313713e4635c8cca9f1f233c474894f11fa043407184c71f1b125c2f94f8b8146029c1424f8982ae19ea7c3c4970ee217bc42d8b7c9f0b0c3418b827e9efb18d47be4f8388da21827c0c5f10bea3ce424c8c4e9eff239458f8c4f1e8212642fa4f7d91ca23a458f8c4f1e8212345a388c29d8318d41a7822b0ede3cfc7604b478b9a2d1a246c5cb091a17ba7bdc15707813de62f78f77890e1d427bacbcf0de53dce26d86f89ee3125c39f492b82ca24ac15d4f6f93821fc43fd89c9102a27327b6cae9102a2b9a7b5c2c50f713da61f48f6783be11727b2c7d70b42156a7b1c34f07e63d260758374830b3ac47a4818516013d8600c801500853d7e02482828f671eb42a687b2830b061453d4f238eb61d3c3a4820d1e453d76482892705760f1405b81649eb71fa47ab4f59809213ba7abc77b0e9506165228a0d083a2244449857f0d7e06127a4c3b71dc627545258a7d15921764442888108920f9c1808a0315da1fc47a4840c9eab1f5c2d088349de71c6c4108ef2830b0d3c20e83e903093d4e3f887fb147e32ac5214f5195ce32ac5744f4f84561cfa7a6c06912d21aa25e0c313178106161ba83c108b638ec22e80b7030a0cb47a5c0ed11ea23a2224c8851102112433d4f49833e069433f86071e8f162c6b34f4585fa08e27a1c82111213d0634c8695167d3c7e1a78f1e9e7f0ddc2f5c85b0bd61cea79ec21d044e31d279dc20f0ea13ce62e585cd16753cde34a8f26986f18dc61b4f358bae230a799c7e500d225f2798c81510693cbe51c8a0116813cb63bc8aae9e571c842ea88609e531a14793c59d0de53c963a787491e470bfc11c4f218ff62142612cc250b793c7e1f88f1d844e0dca78dc285050607ec1284949929224fa78cc33911813be63f888809dd72bdc2d18ab29db30bcc3dc4eb19dd63be43938ea9160a3ac45718ac91db22b5a78bc5910de53c56243821b0e9d3c4e46388fe9e23099c00f820d16e53c3e7878abd0c422ab2787c61f0c4e2aa2786c33908b53c2e21683849e1323c40764ef99dd63aa477c8f0597f22c0277cc7271d520d3c7588ae313a6284453e8ad70c52173c43086130c2a11cc1f48c5b06ea086c10e80b511923c1477c88e29e0f12c455c4f058e961d3c3e087fb09622bfc55c8f038eea3c0619c8c8a9df32bd423985cf149228444e987650ef61df457f8ab9098633d42d186890d0a1be40d68ef9106a20f43e48eff865e2d0277cc7230f4a206477c4efd8bb612ac2424efb8f922cfa77cc66f11d205844614ef78b0a16f2775cea91dd62fe45764ef5865e20f2779c739163e1f3459f4ef1886210bc5a04eef8b9e2182775ceeb1dc63bb67558a7c9dd73aac5384ee995ba3b9e38d88609dcb03b446388f69dc710745df4ee182c22cda76fc8f511b93b762d184ec9db702a405286f8945f28bc00c8015002e25d276cc34f0b8e1a0c43086131daa1bca76bc49d001a251a76ac4730ade17bc26d854f1d953b4e1a788609d5f3abc0b14ed1835a02f40c281629d9f12442634ecd8e3e3b12765c49d127e3b264a484c69d8f10bc6af4ec38e3e))) (q (q (ReplayFast.packedGroup 6 0x43161158ca8a18732ac5775005869e425c53d8a1913c229e420e83e9112642d44488bc3102a29dc8028a730fe2430681687b8a00b0fa41a78c5b077e0f04112822d036e401285fd06714d942f64ad85a4a17700dc01d89fd217308ac14050b78152029c41e50b5885e42ce40e8890975b20145d650b19f1608ac51a50af8926139a856c7f1006200cc3a850ab9b1a2182854c02f006618244da50a7815a02c438c50a5807a00e430b50a38b4a01a44af50a18cde19940b0815d0d162cda59ecb3d189d427e24c87d71e9d4276106875aa12f425c5fc509b89261a2c2f75097a12e0d3c50489cb148210741f48f1f18b60dd41e083bf1786224410e81b7016e061c189808b11be2c7c462892d12120aec7958164a13318b47ea5097883a414a84ac3e9185d424e0748d40a12303a42f9508f8c8e17647e1508d87ee4224627908b8d361f6c43b50898d3a0fe443d5087866a20fa842cd931e4e313a1fbc3f721071f7443c50818c3e184a83fc30d062e0a0a83ec2eb10f141ee2178431119e3bc44c383f7104a41e63e98878a0ef12c4792507583ce1182823c7f10efa411c3dc502b8bfe3ee623d855f096d3ec64a08b3f045236827bcc67b1d83404c30344718efa2f620c2d00b14fa06145d78ae31f522b2474886870bb211c47dc427b8fae1f6446a88dc830b402c53e8a491422274c571827b159206147608aec830b402c5808ae314fa09ec5648f1f030a40ac1f48c5b1f623de2819c5c715913de6564821b0ff618d42e38f789f63292450889d30dda3d0422e84191fd53e564f987b89eef16842ab88349e7b086c7bb4185a0162b8c53e8185116e2b244e9834f07d20dd407186351ec6292478f8a1118b608747ca821b0ff60edc4448d8520ea2bec81986f50de6077c7bc8c5b043a0fa47b18f1f069e172479e8fb10b260f0420c8f7ca0eb1d443a5878720e72c5c25a50718e422182819c695201f17a446e88611e9b1c84461427ba01629f4580902b07d2280c576827b1e9a299483286ad07d20d3c1ba80db18b6087478f87fb0bca292c5248a1113a62b8c4ea83b71d52195c80786790cf6181c444864b0a3a157c0ab819f090e2ae403e82f320e62bec1e090710832037c7f59033118941ce52589d5168541c60ab86bb076e0f0420c8feb11e63d7407687990166359c04d817a9e9b0fa41a7837501b60edc08f90650d5a3aa47a6900e84f7402c5718a7d0bca28444e9827b20e22b5c1f4834f0c52173c4308c5b06ea40a4309821d1fa211cc77250718bb20fa41a78a6514062bb42f28a1113a62b8c5878c5b06ea087406d8fd120d6192c55c8f0701da23c459d906f8982418a783c1e5032a1bd213dc3e914062bb45248a1113a60d3c3218cd303ce3c7c62d837518c61be422e88c101b603742a88419083609ec7838fc11f6e17546c48b1ea0db036c303502b916e06127a6d02b0c0d3c1e2f28a4913a62b5c7a685d90aaa15443038f591e0d41ae2ec8602a0d315547a74fcda04207a2104c2091f993fa6470892d07ea0d3c7f450678b8e2e3282dc5a314d53fa65c08fe920b541962ec8ea8a0c717443095061866a1f7441b4379804e00a41bc505f8562207415d892d11c21ee451e505d81523a8282dc3c5043a0aea82cc15102a606840f950578b8e184a82ac473098d3ede6318fb6a0a70fa47865051816e0f1a827c3e706e941362c48540a047408c33c504b8fd21d22824c8f501d9411e4f9874aa08b168437950438bc20d8c4345041923a0aea81fc77b0ff61d2a814c689205140f659f8c4f163e2cec40d85210b0140ee20e8f98a073189c81bc5a319ea064437c500ba0162fe475485d90d5a19ec81ac157069e107466e50338ba21c842608476a063167c3e38834a05f0d84434502d85620efa815c4b10ca940a60ae86688a9719a42a5866ea04f090460d500d903e4032812d0130cfd408e0e6867ea043237c488501f8df2154437a4ff38ef201247f9501d8aaa1bca80dc2650ec5406607d812ca02f11cc30950159a6a2b92809c19d019203da808c57d09cd3b7601e80371dba27b2807c5d91ac617fc3018ba30cf2036c0ce80c902f611ec2af8375013602341f38541165e22221f9c34f07e54036115876f1de5402e7718bf91d522af451889f90cae3d8c20e889117860fa45e0c34f06ea0f041df80e3036e2f02804c493098d37d63f8888887e70fcc6fa50078ab22cfa802cb1f124e0aea801c21d06ed40063f8875098c70d3c1f98c629fff0ac43dc4ffd8152029437d4ffb87ee21e417083be9ff3207477a4ff7886210bc58f4ff58b2e130c2764ff3979e15f42764f0b86aa3c2a7f7c0f3034d3f7e3258fc29f8b15742de4faf892613ba758c57d1d6106160c28faf1f8a3a445d74de78d2e379a7e2cfaf030a3f145388fdf14dd3f167d781851f8a3fbc56583f5069e2ebc1e0865d11253fbe1fa8d5d043a0d3c1ba8f1f14062b2c2178431146226ec4fc83b713ce2ebc2ac8693167e238458f892d12f61b1c7f38fc11e562ee43f14fd78d1a2eba7e2cfaf030a3f147ef89b7145a3f5a7e2cfdf145a27d44db8fc49fbf1a1c5d74faf9f5e3f7c56485d914fa2b8c32b81851fde3ee27f8c1b3017a05927dccbaf07ea0d3c1ba80db1e3e2b245018aed1c0a29244e9869b0c06181c46e861d096223d41e08ab91f7202dc0d981ab01da) (ReplayFast.packedGroup 6 0x14fc19285cf0f7e3b9c4e45189802600440078033006246228c5c0130022003c0198031231632f48c89193197a004c008800f22e60ec28c9c34b06be26b48bb83e91d5626d44d28c2f075e26828c8ccbd00260044007919110ca1d6c4c4412783ae03ec017802d0c3a049c0a689a0a3230d2c120838d1352108c1c1518f879210328c6c72b10ed462e4e091898e9e1dec4c451879e7221848c2c72f0be5460e2f68376a303188c4da472b90c21cac2f7517f8e3631228bec1e30df535fe6bf89c0a2f71c6c77751798b9e19928bbc033005e219c3034cbd806600bc433800f0026004465e91758c0e277a8b9c783131145c643c89d0a2df193c0a84cbd802600440078cbd07ce0ffc4e888830fd61fec4e489c10e3645b61a58c48a2d71dbc8b4c22b0e71459e0e981cd07c1459636b8b62a2c31b6404f4cbd8022003c009834b197a30bc4c54cbda2c2275465e8865069601c4017802d22ca052c07d8ccd0d5a229420a8399070a26a28b2c86503ae117420a88a50e0244ea65ec00f10ca00bc016815502a2070c07d811d073232f4452516180260044007834b185e26848b089db06be26b43119163883a0d2c4cd899300460dd41b98f63077e0f0444888931786116c07181fd05c60c4c0db8bc10cba12328b0c34b005e00b4211838508ba457e07d81d70295457638e871f1675456e19c827ea2b31c7c59b49ff867227fa8abc6c313a945562e391538c4a32da8a8c7eb0f6d453e1cb8762a29b2d1c1168225229703ac8a4c49909222cda8a3c7c10faa45163a889c0a287219c0f981c1227619ea8a0c1d70de944fe2c5867ea27b072c22341f783ee07c438081c5114944ee0e381f2a27307cc0a551378fc2100443e4d15845a345289ac7f50fe601f2408c07900ee2042899c4810b0a135a898c409081601f42b38880a25f05c433f512d8d5a184a895c5c721231894848512988f2135a893c5bb0e3144960828a64a2470bd41f1512190ca0f7c1f282f30825447e1ef82f307c944760e08710a2370ce43ba883ca23321a4065836500893ec62d28fb112b9445e20181e108c544561c290fb08422392851c87910ee100c20085512145444e39c911190ba0dca887c1c703e1443621e83dca217152424d51099466005c00a89d8966b089459a5107880a1f8443c51058e3e0d444305103807a2cfc87f510187ea0dd287fc57b21fb06f458f50fb870a0c541c350f98ba2130430b50f781ba43d61a98374a1e7014428b50f18e861d142b450ef802e006402050ed8f460f12875c02f00661822874c5bb0f0e2142873c4870bfd43962598d10a1c702a405184ef14494386363888ea1bf08ac3b78d14a1b31b0c566507b8b9219a282fc0c701ed40f63228f589fd3173c3374f5d916222121bcc185200a0de453c841d1eb93f9e7ee83be9ebb3d7444989e1134628641fa834f175e0fdc34f86a1167e0f0485a8bc3036e2c7a7eec1fd05be0aea7aec9a314321ba47ae88929faf1d9c5394fc781d204aa7d6c201045d3d761fa834f175e21e41fb8f5d07821f6c0c58fe299fb086c67e4fab8b3e156a392c1b7085f0c4c58f4379a00a06143928379085d3d761fa834f175e19741e04ef18b3e20d2758c72111890de61fa834f0eea2ebc43c83f706f20dcc85a83f30f821f6c3e2821d1d620efc82f88909d630fcc1a783f506f2223485b8c4f1fd2247432e8faa885f0fd41a786e91412272c5208a031e3e2ebc43c83f30ab223844bd87e3085e1e7e1df879f112110be5d783f510f215641f98431085e3bc43638fad1fb91c9680287251fce18741fa834f14062e0410d8879112634144478cab216a1f042188eb1146a3d747eb87510bee3f1a7f3c3f51412272c5208a031e3e2ebc43c8893111e0fcc2ac8ef111c2207c4bd87e29d63206c78f834f173610bc21683f50eea2ebc43c83f30fb620bc46e8ef117264362392d0050e4a3ac27dbc6910d263bc2392cfb71126437c83d85cf0e4a3f5e7eb8a288e4b2e0410e8f1f1416223c40d8ff7124e32ac2178431069e0fd41ba8b9b10c22ebc43c872508e60fcc348882d1fce40f283dc42f085a10c486f8cab1eba41ea86fc03d13e2437631190569ebb2e0410e8f1f21be09447ae891ea0f7223c40d8cab085e10c45c0821d1e3e3fdc7aec34f07ea0dd45d783f31eb93ede1fa834f06ea036c8358893085e10b45c0821d1e3e0d3c1fa83750bca223c655881b1f6e41ec2e790dd123e094486f8ff7007a00e430d50df8146029c3ba8282a1bb23cc49382bb078a436e0b0815d01d941ee5c0821d1e3e0d3c1fa837520f6435e1f98bae9f6f223c40d8cab1702087478f834f07ea0dd46fc907b069e37e440d842f08620fd41ba80db1e3e2e6c5058baf10f21a443e0882b105e180c3048f2f10c617742ed80331a323edc4fe8a351de13ede78f842f08620d3c5cd8f2f023e10b420a90d71f6e3bc448f90d9806e3c6a86bca3d143a27bc4ce809b022d41ee217843113ea28b47ae8ff69d63290450483f5069e41ec56286230b8e0dd46178ccb1fa2184c4498d051d62223a83dc89307ea280c5748a41139628241a7837501b641ac569907b156a43562588608a0f7173c3168baf0c26223c0ca8691098641ea869c33108b543462e38a6ca19f160c2df50cd86021032865c4f508f212da864d0ab163d431e23f858909a1)) (q (ReplayFast.packedGroup 6 0xff422e81272369088e230818f08b503161a580130022003c3928021234646548dd8223234e0e148a189bd021645dc4da83830482266c4c9802d0062451441a883f237e0cac19c8b1f134a0aa406289c10efe2622062d145018a468c4c980231177363445d5145802600440078725004200cc01887c10fae45128d6c34b0026004400787250042468c8ca91bb0446469c1c29143137a042c8d6837d17c621944cd89930046313c47291bf106a1f048e089d5115a229444183c906d1470611189bd237e469c44851bf97c6004c008800f0e4a0084432881b13aa46f645688a0a3770cc46ff883ca32b004c008800f0696469c5f191a30e4a00848ca91b98662467c8d051958696469c1c2810b22ee26d48d6899b1326008c3119195236a46dc62788e50ae2361a8dbc54f0aa232b28dad1b308ba06440c68c94a367065c0c98c94a28746b41a580130022003c8d3838507061c9401089930046450c2d1898d235e46cc085905ca367469c8d8c1e507fa11728d7c24100e600b40188305048e0d1c4d289c50f0a0aa28a1d1a7002600440078be323461c940109143107e467e22d87c11945450e03891af0dd2003c0098011233e25d48a191770c0a0d2c8d3838304820e1407d8725004200bc01680310656377419c89a5055246c437c81e7134205343278785138946c68d780130022003c8bb89b51336008c8d68f410696469c1c28be323461c94010899303761bb458f845d0afe0f9c63f8834a35f45dc4da8605235a0d2c8d38383018a266c4c980230df61bcc0d881e5235e377422c837303f61adc24651af8026004400791a30e4a00841a5899b132600cc0118031107a20fc6ff857f0f822c7c3a88b3f0fae27028d6d1a700260044007872500420cdc1fd845aa3571abc37951a981d617c28d3c42313aa088c43291a5882a22a274cc81b0d7a223a111c223183e2752111c0130022003c3928021006600c411187c10ea227043e18e99132145d61e782d09d333a641be8011001e1ee41e783689d3322245f14223844645d474c518f820a07a28bacbe300e601c48c788849d332d3c111c0130022003c3568be310ce22b44de86050446079437a86991d31088e1a580130022003c392802123462f8c8d088ad137a1814038913b0d5a03144cd8993004645d419b8c8b107e166c1fd845b08c6105c37882230842079c4ba8b1f11d20dd41b9890511e603b411081630b92230c33384690bdd088e009800f0022263403386ad06fa03141a5899b132600bc01680230dba04748ca8cb70c2a184c4d0810b029a2c7c474864b128226d42f7846706e6230c111849ca2eb0d2c0098011001e1c9401091a317c6468445689bd0c0a1ab443391a50de6467c6b18975136a171c8ba51a580260044007872500420d2c4cd89930046166c2d0905d189e042c88a51a1866237fc41b519f90ce004c008800f0d063a628bacbe3115a26f430280130022003c35691a30e4a0084433899b1326008c36e86db013e0c1430a861302163a8441a86f30afa2c7c6b18f4113692f8e0078013002227445f18b2483131b2c5dc4167820a04aa062c0130022003c06289db06be26b41a58867006600bc1f4837501c645d2062c109234226f48bb89b5233e45dc4da862306960e1420a9177136a17348d289d5085a10d407180c50be60ddc1ba818905d20f9c5a3899b00260044011800f0aaa313c442890313a21a340b351a590ca22943568614a347004c008800f0e4a00846bfc7650ece35fa8cfc0130022003c8cf89d5069622b44e883ff169946868bb89b50b9a181430a834b070a467c4ea841510ca36fa8cfc34b0846451e0848384997b04246664be3802600440078725004200cc01891468e4b0d2c65e89d5233e26a4211838517c646840848724a34332f44ea919f1352108c1a583830482219412289a5138a46263c1875a97c746244e09177136a0d2c2e5871d10c11c9665e89d517c6003c00880130e4a27448cf89a9084622c44de834b1336264c01188c51bfa22445e18dff163d467e8bb89b517c6003c00880130e4a274445889bd0c0a32f44ea919d86be26b48b1c3e922c5466611683fb06e51c964338033005e004c008800f22ea466465e89d500260044007834b1336264c011872512ee0d7c4d483ff18662c94211838507060dcc22e81910d3e22445e181ad062e466e1758b408e4b266c4c98023083a0fbc6918baf1ff62f0c1e083bf08ba064434f8b3f0e49466665e89d5002600440078c051126276c20e835f12ed465e21991919bfe2242302c0130022003c4338033005e187431a860513bd32f65f188af137a003c0088013115627448c88cbca3270b343dc519190ce462e0098011001e1a5c74ccd6313bd32f65f1800f0022004c4558c3313a12f8e8c489c110ca462c4ea88a31142074c1a58013002201d40078be30da61b5c8c84be3a31627540078011002632f44e891891382219445188a103a6392c8c986db013e35cc19289ad07de21e45f18e98a327003c008801313a20d2c43389751ac639242e7918d136932f665e886523162754451838b135210541a583830482228435680130022003c8c98e4b232a184c25f8763131146564338033005e004c008800f0b8e45d28c9d189138221948c589d5114622840e9834b0026004403a800f22ca1b4c8c8c09f12ea) (q (ReplayFast.packedGroup 6 0x3c3118d6313420e2c32688bb13aa35fc7a489b10b8e266c4c9802f005a40844698b1f0986184c30b857101f6042427384ed0926122402582710762052c385919123020dca8c8c99b1326008c7dfc2271f7d40864d4834d21fe26d43118d6313420e2c32688bb13aa35fc7a489b10b8e266c4c980230bc6234446a88e50986184c30b85710212139c249848911ba23141fd822106e53d261fe8f488bc7004c008800f0bc60f9c1ff8bf713a135fe4d880130eca1dcc4e289cd10d61d6426886d7115e22822f1c62306ea0dcc071899b1326008c6bf88c5043a088402585e29aff266c0118489098232b427384eb0aa2475c02543819326008c1c081fb23d909de1958241005a00c43b282770552269245dcd6313420e2c32689b121fe26d431185c713521ba41a6899b1326108c1c291b5021622ec7d78d7f08ba116c0f48ddd204135fe4d48623001e00440098423236a0d341c2810b1afe27447e3c3e711093ebe36584c30c253dbe211834d232122ee0078011002626a487f89b50c46108c8da834d070a042c6bf88bb13a135fe4d48423069a266c4c9802307fe22445928c3306e62f0c6ff869f233522ee4d4834d084643fc4da80130022003c311838501f600bc6b189a1005a0e2c385814b076209c4085864d13621ba445880211afe450c8dc91b51336264c0118b1f11ca2344485804b03d211741fd85e3967e46dc7d7438ba1fe26d40098011001e188c4d48d6313420d344cd8993005e00b401180311f8e0ec41c588630bc647dc4ea8423070a0e0c8da80fb0212042c120814d03ae117423083e707fe0fec1958ddd13a20aa444288b10eca222401087c122862c7c59f91b7106a22ec7b751f78da646946b189a100e601c4017802d0026004400791f7115a274420983ff23eb11748fa91f983ae05328fbc9a91ac626841a6802f005a004c008800f070a03ec0a681d708ba46061f383ff110a27421c5cd6313423f1c1d8827121fe26d431185c71352358c4d0834d1336264c017802d001e0e2c8c0814d01f604748fa90fb070e185430b81a907ce15ec1b988e903f647c65c9824ca30326a40098011001e075c62e918112ed317620b8c5ca303075c4d491f107ce117420a842313aa22b48c051f19ac626840f681d721fe26d44d4834d018a01c401680130022003c01891f108ba0e141c191b508c20fec084810b04820cac6ee82a90eca47dc4ea91f907be0f740be888511621c1c33c888900421ed471b89c8a3f327548f880c51336264c03880130022008c03a800f089e027419283e302fa221445887070cf2222401085410f82450c6fa8b1f138222ec59f51f7818a004c008800f169626228f8c9a908462fdc4ea438b9352358c4d0807300e200bc01680130022003c4e8841307fe47d40a681d708ba108c4ea838b23e147d64d4834d018a004c008800f01f604740e48385039e105c8f9c3df12ed47c66b189a11352031403880130022003c0eb81ed08ba105420b842312ee27541ef817d23df1b4c45451e98f0a1d6a87fcd63134219248754fc7805e00b4007815102aa070c08e4d638c6226a47e389bd001e004c008834d23d227448c589df020a0ffc4cd8993004643dc1b9838521f60e1c0fd8d630b8a43ac30b8cb70c8e43fc4d891eda1f223128f4c9a91f8e26f41a691e907ce221445689d523d7108c5a951e9869a266c4c980130022008c0078c2f13be43ac6b1861d0c8e17144d8810521ee0dcc1c290fb070e185c87c8cb703f6231487f51e7915a458c6b151e5a38a1abc4ba4fc7935247947e389b4a3cb004c008800f238a358c4ba85c523c71abc720518b87fe30ba724c9bd00260044007918b1c91478635b8fce9f8f26a4082862b03ce3f1a8efc3fb220547763ea887ca3b720545b751d98f9639aa8ebc227167d475640f88e4a3a700cc01887650e9d474621a83850376224a8e7c7df1e9e155443b51cd816e058a8e5c11f0ca9420e2029082a39304041c251c78f0a26228e2c033005e470e2ec8606a3831cbc4305005a00a2752854c00f002600444ef8649215146fe3bf874ea35b1a7c43b51a797823f8a8c5c0130022003c34b918b0bb2277a8d1c5790a4f11a42934db587ea36d28cec2cd013d46060078011002646028cac5cf1c8146061c588a2a2ef1e2c28a516390c622827d9c6bb1f65451608586149ed31b7433c4be3809e04b2392c76b218918160749100871721ac4c440c590ce358c4da860513aa0e2c89c80c48733106c7b440c5801e004c00880c513b60d7c4d688671ac626d47b1916313422f8c0398071081a31fc8a289bd001e004c00880c513b60d7c4d691a30e4a00844c9802307320ebc4bc833920a63c7c41f8419083641721ccd14510ca01c4017802d0732052c89d88a8a27303ec6664399a28a003c0098011018a276c038802f005a0e621c5c60513aa45140078013002203144ed916313422194038802f005a1ab4454838b073311141cc91388c0b219c6b189b5228a26f430280130022003c062919d13b5458e4338d63136a004c008800f018a276c1af89ad069642526fdc4311bf545160078013002203144ed8be306be01cc0389163228a10344425163a2ee46028a2d177136a0d7c4d68be3115a458c4ea4bdf90362f7a8a1c81b0d962252093c623192903161a591a7070a45dc4da80c5235a) (ReplayFast.packedGroup 6 0x1c409d81f3038a0e9a904c697195946768fe919ca40f09dc43780c507521d8c07d84bf240b171c30b520384ba367c8b882a4a3ff1f043db51fd8db622a28e9c1af0362224a8dfcc1b0c2d45c61908346a15b10f445450058f822c926e0c32704d12f765ee8415237e271401880330e9e004c008800f0ef600846e08f0d12f12f760098011001e2f744e2803100661d3c3be9171215a26b43a887c11362004c008800f0ef6008413b886f1b8225e48e98873200a22a42ce8f01137945c613b886f0026027413291f8a15b45c40198031138a1d3c3be827710de0314039801300220f9485682d3013a0c8c8fcc4d10ec542b60098011001e42b45eec9d1237e00cc0188bdca2e346fc0198031138a1d443e0874f0ef609dc43780130022003c6e0897923a6031443491df115227548b887c1002600440078021139247ce40a8cb2a37f271401880330e9e1df44d880130022003c3bd87511b8225e48e991bf132242b41ff89d0a3bf01c400786731d29471e0e48116a37f004400780130f82008403980750f32203c13b80130022003c19c83e9191620dc4bb89bd102a275421e91af915a239a8b8d0ad22e145861a98860a2bf2c944e84dc1802600440078dc113110c2618a8308840b08140fd837286130c2422d4dc1806600c48df4d638ade16a260cc4971886216c2f949a98d2e21ea4a2c6d7013d1d8646184910bdd167636b916089d31a3443d449f8b921a342f8438b869a306213bc38b135209dc4ea8c0713790e0619c85a3107909de0078013002209dc1c090eb13bd0e061c589bd135218a413b915f0ec20d344cd89930046171c7a484e9070e332c30b89451fd6127c2ce80e3195a0e0424991df06e513a62e3800f002600448e38977071626f44d4862904ee457c20a87612302358c4d0834d018a266c4c98071005e00b401180fb029a37040eb81f30382362437a83df163e0f9c2748f40a2bf26a41c58d6313420d34038802f005a0e1407d91f302991d864d48d6313420d34017802d083e377487d846101f647e213bc9a9071626f46b189a1069a09dc4da876104e20ec48af91af083e091c1c151af93520d341c589bd0c523c747a491811336264c0118b1f1efa3d0459f8245236e0e0c6e086f2a2bf171c314802f005a1adc6c4915f19993c761fd8f1c8ec30e2c13b864f136a26a44de80130022003c314834d134a1d8420f8ddd0706116c12091af07fe27144e891ff0d5a34fa3b0c9a513520d341c589bd00260044007862904ee26d47a4864f2302471c4bb80c500e600b40188761070a0e0c084824123ea47f40fd8373138a0f9c1ff878513a20aa48ff86ad1a7e26541a39201887e0f728ffc78510d6171c70f8612a3fb171c314899b1326008c7be86b70c2647de26288cb049947d61fd837323e30b8c22d4761871609dc32789bd002600440078629136a171c20a8dc10c2612fc4c489bd006600b40098011001e21ac3c285150b221bcc34189751b461b7436d809f04b61d826e0c4150d5a27146d1c86b115125164d4834d071626f431485c72302266c4c98ccb0c2e3fac35b88e9129a16746568467098d16764cd80230dda3d041fd84e998e20dca24fc6291336008c1ba91f7192909de4d4838b137a18a48c08d6313420d344cd89930c9626c413b841f1b82127c00485d302120e1c30a86b723e223a224fc5e50c52266c4c9859d11a63fac58f804b0b2e130c8f08ff509d21bcc30991f50eda15542e888f7128a127a2cec5e51336264c47991f523c2368c2ce51f583ca11548f2c0ed06e9167647985e51336004c0088023001e3404076837507f62cfc8e2859d12ea1abc37c4d0180c60ff41ba8463032a340419d4dc1935209dc20f838b137a18a48c08d631342266c4c9802f005a09c41d88dc11fd62c7c26191e122be18626e0c2710762003c009801104ee10542f289a9071626f4314834d11e637048fa83fd06ea47947834dc184ee10544d4838b137a18a41a6899300460e1c87c8245138a231443585d31b8147d64d4838b001e004c00891c712ee358c4d0834d018a01c4017802d01f604240a580ed03e607041ba83e707bd09de4d4838b137a358c4d0834d00e200bc016838501f646c413b82710762052c8f9c1d703e607140e091f284ef26a41a6838b137a18a41c28109070617948c0899b1326004c0088023001e09dc1fd91c512ea173c3578f290c262cfc46e84c309822c7c12488c284ef26a41a6838b137a18a41c28109070646046b1899b13260dd413b845aa38f26a41c589bd1ac626841a6899b1326004c008800f082e0fa48e389df23ea187432589b108ba07940ef8d5d06ea2f241c2845b016a09cc13bc2771bba03b447888f711ca235c0258ff4a38f471c8fac07300e20edc20683e91352105c6b189a1005e00b48fa51c793520fa46ae8417179209041c585e5005a004c008800f0062193c22d832b04e626948e382a8a3e726a406280130022003c22e8c5d07ce47ca8fdc6b3180947de1fd8f40a3af0d3463951b9859a0f928cdc919045d464634b8c32a1ff081c8f85021859a10fc1f24d7f8d1a30ca45dc3ff08b5178e16983e2871743fc4da89a90dd2358c4d0834d071619344d888bb13aa35fc7a491812042107c6ee846103d2243448788d50bc546061a6842102160e12810c9a9069a43fc4da80130022))))) (q (q (q (ReplayFast.packedGroup 6 0x12441bb837b10ba0d4c8d9873911860bb446e402d801e010c020834b069a0d3c4ed897710da3562011c22506a20dda009c34f1dcd00460748770801f008c311800f002600444ef80230c3a43aa011cbdd138209dc4cd899300260044011800f005a00bc4d083af12f208ac3b7807313aa01c44e4871b22d61f3c03a89df215247144de89751d52349468188930b9e1e740dc866f0cca062c806407597ba270439d8bb10bd603ac905886080e3003c009801117ba270413b802d005e26841d789790456316c4bb89c510de01c41c7920d0ec61d6c266858922be1e5a038c00f002600445ee89c104ee00b401789a1075e25e41158c5b12ee3a5403880750f8238c48c9809f018a47144ef40c5938a09dc01789a10026003c008802d17ba27041d789790ede01cc4ea822b18b625dc43780c51336264c01181a9022605dc1d683df03aa09041f381d703da485413f837b137a0cb407586b91d5901d65ee89c10ede08ac4cd899300461ce439f885d0e3e1c748e28f1d06e60ddc4da83fd09322cf2038c00f002600445ee89c104ee00b401789a1075e25e4115876f18b625dc4e2886f018a01c403a913907be05f404d81130a7e27341d6515f8f6e1f043f5915ea273003c009801112ea01cc4ea83e70d862f744e080130022003c13b802d005e268403989d5075e25e4115837310ba45ac3e0885f06f602e44ba8c5b1336264c03a8893084e10943db851d0a7e1994337856b032a3aba74ac00f002600445ee89c104ee00b401789a1075e25e41158c5b12ee0314038807522723a541ef83e706e621748b587c10f6e162c29f51398d5a004c008800f04ee00b401789a117ba27041d7897904561dbc62d8977138a21bc062919d07ce0dec1b991c510ba26d48b5873b227203ac90583ad048248528cec27710de03141ef91df10d127363db82410f8209fc592833913a21fac4e64073801e004c0088bdd138209dc016802f13420ebc4bc822b18b625dc4e2886f018a01cc038843d23ce273447388a91156274420983ff221a2f5474a81cd240e09dc21e919ca3cf003c009801117ba270413b802d005e26841d7897904561dbc62d8977087a271443780c5067209fc1208763075a22a425f80fb0d5a18625f1c8ab114525162008878805f003c0098011005e277c08f8be313a209dc4e2886f018a487c8f3920f075a105471d89451379483e08f89c5005a09dc12e83b4a3cf003c0098011005e277c08f8be313a2398407d800f002600448e28975241e26f48f389ad13a9487e0078013002200bc4ef80c504ee2714437811f238a25d401683e707d225dc1da825d243e0eb48e383dea43f09dc20a843d176e27528b9c6c319552f8e4e2802d164a2f744e082770faa27341da89a58f06365a017c0e917ba270490d811f005a00bc13883b48ee31dc44d24bb197ba27044cd802306ee0dec42f83fd0be612648b9402f81d22f744e0802f06ee3d241128bb10932125c2488be2a43b22b4452402f81d22f744e0899b0046217c2f98499092e124401788d1189e013c0f0813097c7266c4c98023189e2cfc59d88d301fe2f8a90dc3fb045a0dea90cc0fb0759485e08f83b4837f057c20d81bea42b0ccc114827e84eb04bc13a8460a42719241da520b97ba27044cd80230aae45ce248802f189d3e1e20380e506f526c62e4868d0bdd26b62e7920a934b08ac6a0885d16f900c6245871d0e7500be4c9802306a60d4459d402d805a3e1c4d8402da2e6484c0168759138900b601789b50b8e484c13b80c5097e185c4e280fb099a0e9c90689ad07d245cc5ee89c1005a00c420a8a03134a0abc195845aa41b09dc21d8439013d3e1e8b980130022003c01789b517ba270413b802d00621db47c3920c981703ec60552138022003c009827710de2622906c9a5055609744c4520b8d861852903c8790f962722901cbcf0b5145ce0098011001e00bc4da9203139a481c8b989a4a40f1d940098011001e3e1c4c6878113113e1e5ee89c10456266c4c98023092e2df47c38f4f10b6217438f871d0ab217cc7a48f1d1679480e0098011001e1d945ee89c1005e26d4414920312f21e44115833904fe090490352039052004c008800f131209dc0628073005a00c49014c378d2e30da8abc1df16813926198905c986f462c42f8c368b3b03ec20a83a6805f39243748013001e0044905898b17ba27042f2899b004600bc4e883ff22ae105422e81e10b3a27546198b25176e441c3ef8fe28b3b2f744e0827710da110c2ce88a1164e22bc4e65157801e09dc062915713aa21b41d38e611151455e008800f00262f744e08c33164a441c3ef90eb0c8e26c4906899b1326008c2e78bb70d263ebc2128033884e2d02017c0130022003c724920b04ee0314019802f238a25d430385cf10c625141d380fb1cc218548f39156928b003c0098011238a25d413b8415176e275422291e708862512724c013001e0044905898b04ee0314019802f005a26f40f392131c9227448e289750b9e1abc30986f9097e164430390eb10c619541d38515082a11747cc83e712ee2224442843d108222da724ce491865484e4de920b241d484645588a4a41f03ec008800f0026045c73081c91a062e8c4ba520b8022003c0098277005e00b44e2886f21d619244de920b029603ec681920da38a25d2905c277018a) (ReplayFast.packedGroup 6 0x4241bf90aaa4c303ec24b8cd69243353c5138a3b142602444908a370eda49749308a2b24d613442ed84790bfd49ae92e875910de49a66028a1ea4c303ec4eb80ad015602844cc85c7092e184c2f785f3097e130406d81951fa2053450b81050246287c277886f0aa21d7c120825d143641ce03882809243353c5138a3b1426275c050899924c2291c92e8893111e10540dc831912421f0443c887707ce065c8398a2b0b8e1a7c7d78b1f080a2cfa839d07324cb176c7dd5073a4ba0244268875d0eb2218c4378603143e04146828a17144603c46e389729243497405880af012221545218cab147e41cc3a4874b095613443ae8759041a218c43789730c06287c0788920a0e701bc8398748a4c349843f887fb147e290c92e8caaa4c3353c51d8a1301f602443a4874b090e086c66b8a2b095613449308ca581b63292930c60310c61d6266bc0ad0156171c66b85f29ba305540a980c7023930862438c2110ed284e9308a3b24ba185430c84bf111e224c6e88241142634d450f5261a4c2499451585ff24ba171430a52658b8e4992930d26124cb497430a5261a4ba28ec93085c7145612ac2e287410ef6290c3bf8d4f144e32ac51f87b90c06286c06d9265142e499e024812ca4cb222c078837912e60b3c51152618eca353c51d806f146e49744478615199a171442d885f1456498450d87831486205451f85ff090e12dc6748b16a4c328dc930860124c7036c6a05261946e121c676525f90de21a26a7ca3b13ae02c4055899909b2497c51b925d1a9e1d943c287811436290c93086190c2a223c25f885b0ba6174440d8513098e121c4a5873b043e2312930d25f1a9e03ec51d878114861e1450d876524ba28dc4eb80ad015602844cc9261142e053406d9263143e042c084926520c6223c40e881b163e008c462526581b64992931c0ab015a053406d878514361d9405892630a26121c932c22b24a9498607d8a3b24ba28dc05880ab020a040c07f8a1f24c64984289526390de1d542658997177a0eb2930c78114861e1450d8765090e223c4eb80a11332207440d8b1f1b1a33b26a7d25f24ba28dc51d89d7016202bc05580a1133201bc28c851b097e11e424384bb0c26186442d85d30ba203ec4478893082a0c640dc8d4f142e365450f886f132e0eb412e8a1b0ede1cdc39d87c1043e21544628a4310362c7a6a7c0ad0156053407892291a9d497605880ad24b9497e51d80b101561df45c78519145612fc2e380b1015a184c92ec6ad0d721c44519525ba0262e8a92cc6230c6218b45158a17144e222c048808d015a02c438886e70bb202bc055906b0bfe036c0788487094625cc92a821b0456286c3c2925784ae0aa292ac73b10ba0dda929c47f0f6d49461f78a7ea45b1dfc916524f8f861eaa509c85f142537061d48dc1074d493616787bca497233c4c352498d72223c309857d098d491e1b2836713b542ce18590b287f321dc43d87db07f2313a79ac5d51e6949161ad88609d5f19bc33281b503163aba921c8851102102c5e652418b76191c387523f8f0648f612d875aa4771f7c64452399e4e1bcc37a8597031e2d0291bca1f002e005400c89da9dff20d483088372062166477f523590f648ce376845ca46322445e191d3061a2c7a917caa51af22a42916c7831025306631c8c18a45700ac014873ea45321bc3ad87590996098c022522780d225f43f152258e5a444289fc5d9227e2e8a911c61f241548860698e60a43f285c00b8019002a262a907c34d070548362d086951335482e0f286990de9481e4338863074a0ea40e78116a267146c89985169c8b01b4035843d081932be4568cae986b391461a51e793ae02844cc888919260f9c521845d08c60c2c8efc3371681418e2339062a38b023c04680910b8a176430986af145d46761f38462a2eb45d451d861d10d61d6c6cb8241143e0ecc1a683830c96105451588a9225b171c8965175897e457e51d913190d61d62007c00f226143be00790ee975b003c5d65135801e44d288cc00f2231112600784489ec3003c7b04e8d801e3a32744c00f1d113a8e0078ea2812b003c04a4e67801e399a743c00f1d0d024e00780928083003c0204dcd801e373204bc00f012d010e0078042808b003c0224d19801e3462405c00f101536ae0078daa9c27003c7094bcd801e2f325b5c00f16d52dd60078b7480fb003c03e4b43801e2d0a597c00f165d2d160078b44a29b171c66c4fa181d2079c011921b02623e84469804e995f02c40568caea2731e1451d503790ce19fa6a6c47f08f212fc37489d7014202344cc80910d5a219c2658a270dc219fc3138d4d1a8e0f441ed8a1f2272291c442888911561f0452187bf19ea1dcc2d18a3f106a206440b883f09ce460481b83370aaa2d0289ccb250f821ef451f87c50f96290c6888a36a1fb22e445150eba29a3252854c1a501ed3ab62b384b69d2b12dc3034dd98bfe181c32580f697bb192c0a649b5801e21944da4bb18abe14fa59ec2f322e92cd60cf817a93ab0bc416849cd801e26d24e4c6350be127162b890fc938321bc3b149bd90d61d8a4dacd191311268636684271129266e35c86f2932722b444045eb87fe21f213bc49909222cd2062c889013f376430340758c2e15ec30a4073820618540d8812a80e308a410f8b36805f171c2f9822b0046)) (q (ReplayFast.packedGroup 6 0x195c52588810f821ab485386e91f1e28ac32486470bb2285c513876d222643dc30e906f0f8221cc4eb80a113320564112822d0f321fac46288c3148625545dc852b12ca0dd442f888f00e63eae40e8b1e92cb259451580a11332036c072860711ba1a942438faa9f1f32bc52585c7016202b438a86ad214e187430a888507ce22043e090ab092e1db4621873f1f1e05643f58a42a157171c30e89d701422664513864d142e03fc0748c390be60dec011849104ee08ac462819111a6013c0984f8f8b8e184c30a89d701422664239888f1126207440d81b9163e363485580ff1f1d32be442808d011e02446578a2f0b9e02c40568715214e28ec356861d0c2612fc9584d179a2e28fa958c8e7137a09047228415255f483c50f52a98efe2c4a678ccf108b5496e19c84629d2b1d8c3ac82970f2d33ae05680b10e2201bc32385d924b63a524b1c0ad016232fc35687111496258c51586491746055c67587f11bea0f9c954888d0f720ac41e983c314454aa65258d2314460f4c3dc4ceb8bb219e4035809100de359c2a086071933007407b4963815a02c465f86ad0e22292c5218963147e20549348a1f193221fc66ac08f011a01b44488d23082a33ac5118d4702f20f741698dc7147621bc66a4c99947e49a450f8815015a02c4388809100de22241f38d2314460d7c64c92a9142e193451d886f10d2177c956c97309a23272934c815181d258e05680b10d5a1c4430e8a4b0dd21fc46fa83e712c6287c60792a924d1258e6fa8a4b00da01ac4b1840c99ab26741d2813f022d258e6fa83e70fe21e6439380ad01621ab4388861d10e61ba44eb80a119aa4aa450b86cd0d9649a49558415084a2c7c472896312164ab4231833914360ebc71e8a3aa55b115c0f4883700c601943f352ab93ae028422d845d236a0cc47e652698d961b344eb80a1111a207422e91b51f99338648581e8997f292c521809100de32fc51b92690846107450f8a2306be32ac51f87f1111e33843dc8a3b059e21bc43484830a7e17844b952a98c7a03a45f592a79e7a0dea66ac7650ee61dd43a58a3b144e286c10d84711a9e33541bd52a58eea32ca951cd97143549a64498a4a997f49a4521860f0c3a275c050837d112610942138cbf023e19343248a2714562ee42e38ccd092e23a42f988fd1fa2043265fc41d14461054951865314760d7c437886924de32fc4ce52a3883a288c1af84150c3a191c51585c7199a184c07d84bf147621bc3b1825d25430ed41d3529f859e25ca5f5cc2f01d22faa94ec82f08bd4a6e067867aa5331ae4519529785ce116a94ac7c1105e22241f3845aa5270eb414b83a6a523105471d528f816202ac2588514a51b10840ed845ca51705e41f15289869e4402943c7df10ed4a1634888769c1f101c707837a857b275c050899911ba313c461891d06a20af410552838f961ce2940c6650f3a223a93fc60f149549f63c08a3aa4f7023c04680910d2e1a3451986d3145d49e63468876a4ef1a5c616527582f219fa939c7c5147d49c606980d110d11cce1be92610e660ec2936c14d1a67180c069811c8e67183c5258a1307fe291c3998a33115a429a399c60f14961ccc50983ff148e315452183fd07f60f9c8c0834d10d622243e08d329bc7146c2684d3393ae26648d0905d107e114c7194a13869a02bc05680ab19e60dd410d80db0552378c0a64733869a183c52580ad0156284c07d814d01b61ccc5158d33148e498e1ff83749a67315461a8a431a6628da399c62319ae0ddc243873304361d3c51b5261815a02ac0468dd09427183c52580b10156284c52187670ee628dc5138b8f0a3228ac25f92598c464812509c0b1015e315442a9005148d183e51d860f0c4618a43168a2b1466289c8538a13146e49643b28767148622c4523925d98822c926a7c0af015609741d782ac94271df45c7460f9a9e289c307925d20dd183e4908765142603ec51d860f0efe286c930877b1486353c51389d7015a02ac050899924da036c05a814d142e040c024925d1772498c5c988c30486039407488e51e3628ac19a8609189e121c2cf8f58a4df0d7c73188690bba25ca931cd4f144e28ec490860f0ef6290c3b28a1301f61dfc50d926d24ba2ee405580ad01b6053450b8049020602d44eb80a111d2090c931526da4ba24845098a3b0c1e1dfc50d877b14861c9c4eb8999195649b480188c311d6174c05f8860a4db28ec490860f0ef6290c5dc8a130efe286c936900324c5090e19782430505400e1a89002a4db275c050810711d249ae40e84251129498e4eb8999118a23ec6a78a2714762484307877b14862ee4930877f14361d9450989d70142498c081804911d220741978895062a0a0a931c10d037206b46a9526194762484307877b14861dfc50d8a1301f6353c51389d7015a02ac0508999020a042c0848a17029a036c930925d20de2ee459084338866207444a526186ae400a307ca1324d6183c2e885d310be216c2e28a3b12421d9451b925d1a9e289c9308a2b1126223c18c81b924da15cc40d84e71486121c3c1860124c6286a936c9d70142266458f88c5044a1cec243802301b61802935ca3b146e49746a78a271426224c44783190372275c05089991f5e184c58f88e9097e13048558a1f10de1d8c12e91051436230c11580b506a60dda855c9d71332) (ReplayFast.packedGroup 6 0x21b467d885710b21d8c43b8879245a1dec12081970d22286c51b804920e52f864498275837218520ddc073148e09d4712861d0c9a289c2e3845f23fe06ea22fc4030d4221ea0ddc2751c4a18742e381bb149601cc5238bbb08be047c37489d70142266494e8be1119a2cfc472891123da07a4448830d08c12f8620088790fc21f4c3ee8a37147e290c5f08a3aa53b09d422f8073148e047c37480a11332242c62781e924f7100443c82e708c547fe34f84930bdd38960dd927e88bf06ec525842708be224a5abc0ad015601ac0aa8153018e03e222fc1bb0d9a292a0ddc275023e01cc5238b57115e290c31185c71c4a1a84346869f24f628ec43581bb199a185c03a84bf08be06f40d884610672286c3b1824104ba0e2450f445f90d6222c37492610d9e23bc454841508bd06ee51d886b16ae188c0398a4704ea22bc5218e2524f61a7c35085c7023e1ba4050899903763e94454841523fe498484188cd12224a360f48460a4d71dfc50d445f80e6291c37480a11332242c62781e90802117a930c9d7014226648efc33123bd47fe20a810b035a287c21e8a2307de4a7443c41bb947621ac5ab862300e6291c13a88af148602b471280b124f61c443268a270ee61a3434f86a10b8e222c08f86e9014226648ff8c4f11ba233447788d5122206ec30984bf0986498408581b9035a287c9358339143649f612e8762a4d720dc43a845ea4c321ac0398a470dd2275c05081e911ca0cc441b88a910ea105422f41bb8ee606ec30886cf0b3213b488d804aa3ff1f7419b8836976b10f45da4e2584ea188c7128a3b23fe287c2e380ad015617c406d814d02aa03ec1c98617097e26f28ffc5c7015a02ac047808d06fa1ccc93085f101b6053407d811d0c2e006c25f89bd052e099a712c275198e2d5c4578a4300e6291c37f864d144e125c51b8baf144628ec43588a9082a10f450f8e2514360ce445d4e258efe354e1c5875a998f188c6564ba181f605325abc073148e171c5ab8ba1148630b451f8a3b00e6291c047808d012221ac45086ad0da628bc33288770a3a47fa5d0cb5704ea429c3268a270c3a315c51d877b146e125c6564b5780e6291c05880ad24f61c524b8d18d093909d613a80b1015a1c544b88a4b142e18940398a4724f630e24b8c275214e179405880af12e2290c42c927d0ca525c650b86250b8e01cc52392b1177609d44eb80b1015a02844cc8c3921061a8434f8b3f0e2a2c7c356926a92db084c1f2427580e6291c663869f0d1a1a842e38a170c4a1ba4050899912da287c0828cb70c2e01d45ab840100d225c413a8085083e1b3c5d0838884eb02844eb8999189e44541ab88e112462cfc8818b1f0712076c13a824c99ef20747124b57820a01d465b8073148e1ba443c80a113322d5c1738069167e25c467b928d0d9d33de4eb80a1084648c422e4b5793ae028422d841f08461084589c8cf12e21b3a4b6c073148e285c312808d011e0244663868d145e1a7c35085c70bca02c405680a113324aac4b6808701122eec52588af0da6290c38890830ca6238459f893b11a62c4c1ff845b06fa0d3c21b4b1389b20ce450d804f16262d5c43c4b1388b22c4a5abc7d5146e1e2c6cb8a3a96271894074813092db01cc5238a170c4a02340478091198e1a34517869f0d42171c2f280b1015a02844cc8b57115e1b4c52187110ca613648418b3f11a625b408181db0c2a04bc0de8d53009d25b6436808d011e024451786d3111601cc52386e913ae02844ae896d163e169436783310c2612fc67b911b107a286c3b28b13147533de43683191152116c21e8cf696af01cc5238a170c4a02340478091198e1a3451785c70bca275c0508a4b1166183c95886ff0ca64adc8f68b1f112228ec186878108b648a41f785e116ae288a95bca1700e6291c663869f0d4202844cc8b3f080221e495ac2eb256703a41bd52b182061b3430a52ab80e6291c8c58a169f4b15fc7d2529f8bc22d5a8f6c9d7014210942138b1ea157105421e8b53143d33ae3bb8c038092300a65fc53d253d31be3e0807318dd32be200845a92cb15c42bf883492c720546914073815a02c403988ad116232fc35687111496290c047808d01221b0c5178963146e278c4b28a2b0c92176433c853d19d5259603980ad016222b44588cbf0d5a1c4430e808d011e024452586c3145e258c51b8a430d961b3437489d7014226642e3896511120f9c657811f0c9a4aac51384250846125c8828b1f11d217cc47e80e3021a47b2657c0730122023c04688b1115a32fc52586c3145e258c4b28889015a02c435687110c3a28dc1f385e513ae02844cc8a170ca643dc0748beb09b232bc1bd4f8fa3d6287a657ccaf04ed3d4e8c28ce692cb01cc05680b1115a22c465f86ad0e221ba45218a4b0d9a1b2c046808f01221b0c5178963146e1f044b2864d142e1d9c7a9873910ba339a7a9c073015a02c445688b1197e1ab438886e91486292c36686cb011a023c04886c3145e258c51b87c112ca193450b84d90b8e18744eb80a1133203a42f9872f18920d4c13b836b195f42ac5a449658bca18743b38a270ca6125c6218c19023e259439f4bb98a7a19e24b2c9d70142266407183711b1a4aac2128b1e80e701cc6578a4b110202c405687150d5a3d4a039ca37016202b438a8caf01220234373888507ce))) (q (q (ReplayFast.packedGroup 6 0x287c599c07314660564525864310d64a642658b33132e03ec1d6929d882a10f47cc8a22a533056493fc9bd14952cce0ac8a4b10d6132c4cb8b330b8a21a28dfc10502b2292c120886b00e628cc93f885f0c8646fa93fc241070a10540ac8a4b10d601cc519864311521d8c35684bf1b2932a63b38ca8975321ac5d4527386ca0f728f6c0732531445e2cd881b1069429e03986291465404628c8479097505660ac8a3a9f9f0b9c17684629ee7165c8084d178d7a3f3a4a0c6bf0c1f109c44945f7832e2cfa0acc073146617dc85391170e4e275c05089990d7218a430781591486206c40e8d171ee6047c0f38cd30ca21be42f285a1106620b42318461032e109c8f68ea112820ba46d04f73944e183c0398a330c521ae42fb911710de02844cc8a170c9628ac2e3920b241a184c25f87590ec61e141208a1b067248541418e5d967e234c0264d17948601cc519862910de0df44eb80a109b2168c32a86f9023e077c47488fd1faa12fc3ac876319bf09743cb41598c1e01cc2fb91171116337c3c187811cba289c3278655023e01cc51986b90bee445c4378bf9177e288c0ac92bf10d1056621284270c1e01cc51986290d72429c2fb837d13ae02844cc8a3f02b21c6c40f873b0e7223a43e788fd1de63f540f28f7299bf02c4057885519be1f0468b51178eca1dbc95150ab816a0dd2853c07318b228ca7c8c61f1f213cee3438c3a9cbb01cc1af81851445391e3ec8c4e9a1322d442b4cff8bc2177c4b94cdf80e602c4057885910aa1fac45a4c6f8fd622022fbc5f7143d196e0fd87388bef01cc6038a328377207441e4073837628ac2fb8a270c8e49fc0398a47015a02c40dd8a2b0bee289c32387110d5a3424055808f011a024445786d3148628bc2e78c6f097e196c309861b0c6203ec50b814d01b60ffc5938b2506f628dc65fc7c116b5196e68488af148602b405881bb145617dc51386470e221b4c039809100de121c25884a30cb531be68488af148602b405881bb145617dc51386470e221b4c03980ab012201bc2898e5d090e12c432dc53f146e283c45e8a3e8bef01cc523865b14460fbc65f8a4b18de17dc43c4cbf80e6291c32d8cdf144527be0c8845c8bef33fc50f8073148e32fc32d8a2307de34240dd8a2b016202b44578a430f8a1f5451f8a3713de1c442fb8751043635722fbc5f70956265c43449ef837628ac047806d01221b4c3dc89ef1e760b4267fc073148e196c5118ea50cb6288c1aa841700e6291c1f786e90142266443c82e7175e0f045a9855903162334488845d035607a265fc073148e196c5118cbf1496337e20e83ef037628ac37480a11332183c324845d10f2285c0f08baf176e116c2ac82e71fc532fe32d8a231a1206ec51580b1015a21b444c8a1f0e22105c1aa864919fd196e65f8a4b0cb6337c88b465b837628ac8538649142e342465f8a4b115e290c3168073148e391c047808d012217142ec8a2f24e642ac21e92bf10ba287c51f8cb7185a1f1432d87aaa4e701cc52381bb145617642ee85db12e6330c43383df07ca0f9c167927310f1445e0dd8a2b214e192450b8d090dfe32fc5258869069642ac45450a7997e292c68488af037628ac05880ad0e224aec44c86d3147e4afc94e4f8f87fe33561a68374997f34244458073116620a45238e47037628ac37489d70142023c04680910c1e18b432486ff142e223c44889a11f1e1b2c3618415084a47b44728a2f12a624bc2ec8679256e335465f887b0ab21a8c0319117032a0644606833a997f02844cc83e7080610041ee8b3f0fa232fc51f4cd5837628ac68486ff256e176433c8073148e22442118a1f082a21e41f38cd5197e0f72723ce47147e429c95dc073148e342430792baa14f01cc5238e47147e342485392bb949622bc52192ad8f8a2c92853c1bb1456192450b861d1c8e28fc26c80911042207c7c78a3b214e287c43788690bba176c95650a793ae02842118d91214e2c7a723cd091c8e22bc52581bb14564afc4eb80a10c1e18b43248a171f1e21a451d886f143e108c6c881051786429c1c48317163d4ade0bc8ba29f1f0d2c1af8f8e9c8f06ec51592bf256e292c72392baa57f024403785d90bba176c29f8b7112e54af60ca8fe2a5772d2c51d4e4780e6291c0dd8a2b10ce0d2c1b2836712e60ffc72392b9a0da0dd295bcd0900e6222c459529da53a21a2955c6930d222cfa94ec1bb145601cc048806f1ca20d9c2ff89731c8f12ac72350a793ae266408290f9070a0d5c1ac88c49c4b0b3c3dc4d099a12290c0398a47016202bc80288569a1301cc05880ad0e2a34243698a4b037628ac8538647144e192450b86ad011a01b403587731126105451d8c05083a287c511886f1c4a0d7c1d6841320e7350c08b4d09837628ac8538647144e192450b80b1015a1c54356861d13ae0284047808d1332024451785cf1a12290c3b98cb70c2a184c8378a1f020603fc51d84c320e6090412e8a1b00920a04141832f163e08744625073837628ac85380b1015a1c54048808d0dce192450b861d011e28bc2e786ad196e287c4368613097e1d8c51d4e258482097450d8049199d34260dd8a2b214e02340478091145e173c0398a47016202b438a86e70c8e289c3248a170d5a18744eb80af014201b44cc806f1a1232dc30a861320de287c07f8a3b097e) (ReplayFast.packedGroup 6 0x168c277894504f6012a61ac34d02b2292c19786510c823d240398a330c6a0df41d882711156290c07e80a11332372c72287d70fb22cfc469804b1426323c5134a1382b2292c89c9174904f0564525832f0ca20df41d88271069a19044558a4301fa285c0398a3313ae028450983e719e6375c61a861d13c6192c51391810b4646ec413873509ce13bc2618da9009530d605680ab011a49b2509c65102b2292c197837d07620d3432088ab14861c9c07e8a1700e628cc4eb806d133201bc44487c1101a46844138c3504820a5c9078a1308420fec1fe845320ba20fa413c7990ca20564525832f1156290c32080fd142e01cc519861d0c96051c51391810b4620d495f8607090e3dcc4134c3580da0cbc0ac8a4b0ca222ac03787271112203407e8a17186a226c95f85ff0c0621a4078836507aa26d423d87be986b30d443385d919860f7a61ac159149601cc5198603147621ac5a58763223235344544651865e01cc3288829117130661c38375016a03b2599c64b0c0519465238a4324ba2c941ff90a70ca208ac50d878d144e1cd432087df0fc203f40398a330142266443d8e0511c22cfc49a88d3057a012c7ce46518fbe1f8407e8073146602844cc8e0f06e60dec43d88cd06a61a5c47b80ec8c8303f450b8159149601cc51987650eda1d9c61a876f1476289c5218a47143631046a78a1f0e66192c6228a2a865f0cbc3b287670c810cbe3288a47065e2c92328cb33144e194450d8881110a1f041f38c188ca3023407e8a17015a02ac62b83af143e0d3467d86511456192c6998bdc8ca31944521834d13ae02844cc8f491f02221c1f38cf306ea08b41128e450fae1cb46278f3910c13e061a68f490f82372c722c073146618d44eb80a11332038c6f7824b0932124413b8cf30e720fec8ac4def81c601cc51989d70142266434a85ed0e7e1cdc11682250e3a2cda6e5cf4900e628cc31a89d701422664011921b06ee3e0434a9187189d33ee06d8cb498af315c67d8dcb02b2292c436806d00d62214722840d06be49bc6f0c2550749372e0ac8a4b10da03f450b806b16ae03e409b80cb0752097451d4cfb81b6287c1a68cb59f8e0dd262bc091011e02340398a3301fa285c05680ab1b96055407d861d0c9628ac6658d030d5a28bc62b811d0bc24a6a62bc1591a3a292a60cc22b22252cce393806d0ca201bc440880d166628ac60c8a3a98ab0d3495c4c1982b2292c442806d00d6239c20683c920e52cce3288a4311021f0424b8073146618fc2d184ef128b125c07e89d71332310c7a78c190e3e1c7402580e31bc1194651d81591496315405780b110ae1f043c18a1b196a28fc38d91688c83315c521432f8faa33ec52140fd81fa28ea15ec45d08c60c2c19d424b9bde17ba07ec159149625143cc8641145603a40398a330c6e03f4513824b10d6047c39386510eca1e143c08a1b148608ac84f925506f6339c13f849105ca217442f834f06a60cbc2f886990579194603980b1015601bc3ac84cb0ca212ec28d494581fa25145134981a022146a320c0fd144e19044a2ca3f128a2ccc12e8a1b0ede08ac38d80b1015e431439c8a430f821e0442a4945849631b450f464181fa289c08f806b0c8200742ed84a301ee181a320c159149603f4513824b10d601cc047808d012201bc3208b4b257e17642ee853f0dc225cc3df88a904262ccc22346418696265c6348a1e81fb01cc51980fd1486168c0f386410df21ab40ac8a4b049621ac4548415255e01cc51980fd1486168c0f386410df21ab40ac8a4b10d64a74454457b8d5a228207ec76d04960564525811f015e02ac4c088ab148e15ec50d87831b2e310450f894501fa086c1d982ae81fb275c05089990e7e1ce40188879092a217438f8403070e313c07e8b3a8af71db4125857aa0e74afc5a549818eda092c05880af10b21e0c50d857b809242e2125c159149621ac120824b0eca1d6a125c1591496092c50f8073146646fc5138641048221ac3b1875b097e15ec3c18a1b048a091c02484ed09d6165c2459073130204ba839c9d70142266408080fd1641260603981e7146524e603991c5146515ee1208159149621ac3b184bf0eb6092c50f8073146646fc51386410e4e02844cc8a430b461e5c13884e7092a15ec51f87c3195220d441f865b05c60c5c126891f11f22cfc497834d03c634022bdd1bf04820564525886b0ec602442bd87c10f6e232e23f84d08cb71c7c32d482793ae02842fb457b82b201cc51991bf144e190452185a30482292c4358763097e20d418b84e7092a15ea2fbd24b104d15ee41f8a4b0f3221ac0398a33014226640f383370df21bec35689651152209c20a89810bee1172127c7c31069092e8df8a27049601241388159149601cc5198641048221ac08f81e7025e03ec12783b50751093e1af8eab1445092e1be89d71332093c4cb835f08ca288c1f490f7040a0c24465824a849f056452591bf144e1db41be807314661904120886b13ae02844cc81e725320eb407d812b025e2d2406e9073062a093c48f892311f22e4c6c6892f12724a8c0de843701160fa462d857f0af615c42318c7109ce0cec7bb8b3ea5471db40398a330142266437c901f09c62374116873aa0e70564525929900e628cc0f3811f011a3e6422e8a2307ce41ca94cc073253a28ca8dfc241237e)) (q (ReplayFast.packedGroup 6 0xffc679406f80de30c4623406f80de248403989811a8722dc4404cc386ca21a24c0c073146618fc5218a47164a1f743ed807300de292c51985a323da26024b9d10309cd220e03985f9916e220a037c921198628fc51d85f909b2023c036809100de2c5c3db87b9096a14fc2ec89731695330e4908a43255a291c4448a4312421dcc66187c70f9201cc519863f01c228dc2d185f9090e0f9c51d886b1a86286c3bf874b043633cc50f825d1c3e139a6a1c0731466275c05089990672446c2318819102e31ee0ef8c7a998728ec52185f909b201bc66184b508f201cc51985a301c228dc6a1915e9987290c0708a371a9a1dfc6618a1a9a87355493549218bf2038451b87411a8624846a6c0e1146e17e425584d9012213448af492180e628cc31f80e1146e17e43a084d9124228ea6a1cd43149525ce10b897306ce0b426a3c6b30d0e1bca6a1c07314661f0461889e3148628fc2d187731e6133ee06e8376837742cc0dd4c4781c2311c51b4cc99ace19e22fcc0731466038451b8cc90e9230c452189e3147e28ec31384d9124217e47118a4a8bf3038451b874f10d633ec43482110bf23c9267dc0910bba176c2688973041a1d7a490c0731466023c04680911456193c2e38921149621ac3ac84bf09a2184c240847f0d5a1abc33c8a2e9993038451b8a3b0efe1dec5218cc90e8633ec7ca8a3e9a67120c29f4cfb80e628cc26c806d012208e400f820d09a2388c93f4cc98eca28ec0708a370efe286c3bd8a430ea21f04661c0731e0228ca4f1c0e1146e1f043f889e2997321b41af843d074930e600d80f69863038451b87c10ff6278e5928a46930301cc5198e9913ae02844cc8d930df2223c59f91d31f55209e00e817a8ec30244047808d00e628cc31a8b470bca038451b8b25148e01b42e38c391b06325450b848701d630c45218c8f1496260443188670ec2288c4f187f1147e32e4413874f046633fc1698a2f19861abc681907b0cca0f941f186f30366147c2b6841507ce498422d4cb981c228dc0398a3314361dd419c8c8b144e28ec3be8f2298af08343a749e381c228dc0398a330e92278c3b28a1b0672322c62b8a26991f121c2f280e1146e01cc51989d700da26644cd920d0d72168c6559063147e12743f8893f0ea2278c59d81f9047126065928a4700e628cc31a8c31148632540758d830b8e2d1c3b08a231302038451b80731466023c50d87750672322c5138a3b10d62d2c3be875b06be056262bc0e1146e1d24620c77d147530c60398a331b06121c0708a370ff630c43a44b5780e628cc31a80a113321dd419c8d5519160a148db8e5c930301cc51986351872260450b49e381c228dc03987490ea21e2c14e864f16ad26060398a331b06121c2f280e1146e02c405588270e9e08cc51d8b4b1a9e0d9c50f89730e66193c2658514904f038451b877f14751d861a783e910c211b41a7848701c228dc4eb80a113320dcc10d874f14761dfc3be8a1b144e124c7e046518caa180a320c1e702cd17e603980e1146e1dfc3a7821b0bfe181c32a80db1a9e2dfc50f432f89a21d6213dc423241d056610a826681fb208446d40e182b2292c4138a1f10da09ec19786511156290c07e8a1700e628cc05680ab011e023404885f90296055407d861d13c6340c51780e110d2265c6a3853d206d0386046808f012203f450b827b015a02ac2fc81550c3a0564525832f0ca201cc519814b01f6340c51788ab1486275c05089990b8a176467f80750c2a28ac0fc86bb01c203ac07186410f821f5c3ec91e711ba1bb43b0464181d603f450b827b015a02ac0aa861d029603ec320861700ea275c05089991bde092c76190eb0e7103860398a3301fa285c056827b015617e40a5864102b2292c197865102aa187407d85c50c2a1aec046808f0122340c5178cff03f2176451580751156290c4eb80a11332486c64a80e10d2a1a6437686eb0662369c8f345f982b2292c048808f011a209c50f886d04f603f450b8073146602b405580db130221a465c85f90bb2054c51780fb186b18a4681498186960d7c66483748bf317e465c48279302105c5118415104e286c1be827b01fa285c05680ab011a0d341158cf306ee0f9c06d814b1a8604724c0c827143609ec07e8a17015a02ac1a6822b1301209e4138241241e0564525832f0ca2108420f8827048209ec32088ab148603f450b80731466275c05680ab014226641a6838701f6052c06d921b06ea0f9c1fe84531d42284e6d38888904f209c511827b0e4e02bc055806d054a086c1a68a13082a08f44f58cf306ca376a509c0ab015e09ec152821b01fa285c0568981870a03ec5ac814a904f09ec05780ab082e0d541c182411a360a9213dc0fd142e01cc51980ad0156209c5118981143e0d5420b8383070a03ec61a8a1b18b60fa462e822506ea0c240f280db016a05346208a1304f6289a620c0fd01da23c447c824c986b09c41d8498181fa285c1d78eab1435209e320815914960cbc32888ab148603f450b80731466023c0468091104e287c43683af06be10f450d822b067209fc12083ad01f604d409f86291a0628bc8358a2b1b7e33324a2c04d0505209e1be8727069a0ec4138882714563d2461a827b144e44e405880ab00de260213dc073146618d41978159149619444558a430c8203f40508999092e) (q (ReplayFast.packedGroup 6 0x44d60359134889301ac2244e8d80d63a32744c06b1d113a8e0358ea29d0f01ac743401780d6005a00ac06b002900660358018901701ac4054dab80d636aa709c06b1c2535960358d64979b01ac5e64b6b80d62daa5bac06b16e9014e035805280ab01ac02a407d80d601f25a1c06b16852cbe0358b2e968b01ac5a251bb8f0246ae266875ca30f01ac04880150032005c022875ca2eb21ac5d48759099a0282189c331062620ea8b4c71b2505457e2118afea2b3218c7e1513991e62432762c4171d8944660358b2f0f71443603585df00fa442e29886789fb701ac00c8fdaa1cb21bc3ad4e1583a63852862c6030c0e191c25b50a788462252850c06b002e005400c8976a13f0c9416850738ff62202836c58908fe14fa820c01f0a720b4a808c06b0a6a01f40b5867aa017007408b4cff839233fa7fac713108a1c427e3c1a103e13ec60e98f2e9f571dec3ad4d498c721db46a44f9d8e3631f43e58c3b10421ce491d819705d2233459f8967163e1afc36486a29f031df43ad4f73882a2f1a7b0c19b0e293cde16387b89e630c8442a4f2f839619ea791c8f912293c4e2008f01866e116a43ec40313de21f276ac59f092a139a766cc4f11ca0d348d04ec587de0d545d78e4f07ee2f241e083bf0ab2062c3e28c4f0612080c82041b78cda19940db91cc9d8701442894ea18b063f12738c10f0125397617783449c8b09943ad4e1f85fa0f726f7c893111e199418c85791851376e38d8e6e9b97187c8d54d5b953a08ac5344d2d839e111a68acaa30faa2a7267fc0cf02f518ce3b484970c6634b2647c06b002a43ba61bcac115b630dc52e4b399bce2af43468aca8b97172c1128b389883160c2ae85c09863104433c4c1d834a104a5f5c2b10f7d2f4e22188a2971f01ac00b8019002a27425abc7c10f6e3962048c06b01212cf642d8ed486f3222c1bc4a4b8f3239c2523c7cf1a29290e035819d00f928fe0548fb0947717248504a378c7a2faa038c02900e109de01482769467222c8054605869e1812515c9c31e5d289e38d924e8c4f189c8f04a238ffa439250fc76b213d286e3198f36942f189c7fa49e388de3b1223ac4751d99275e3bc8e92938b02a44e249d588d2442a170c35f22190826170820892730c8c7894883842e2cf23b0c20f13a91cce28b85850a3503860358017002a00644c440b1983a02b2057c0cf238d02b603580150032005c68c40ab81e20362050c06b17a5024600b8f60811f0134142406f958e3e44580406b80de289c0708a37188201aa039c2390ea101ae050873300de289c0708a3700e628cc0358a2b171e4a3c6e5861d097e30c44f18a43147e316c71189391446292c046c35f00db21b4434406b80e628cc050873306fa376c523806f015a02ac03686350ec2220c1a5885f069e0d4c51180af148601ac1bd80db01d2285c058808d02960ebc50d82390eea0ce4142827f08c6116c026830903be275c46885ef124a323c21b408d80e628cc047808d012203ec09f8f911a06292c517886d197221a41068cfe816301bc51380b1015a02ac6ad8518815f02c40578c3110a9220e3b08ddb148e038451b8883148630c46f78748910702841b9806b90521d8439980e1146e0fa4511835f143e21a40358883003608cc106811f076a481a50fcddb148e0f9c039873310da265e45b88849107220c035c733011e0fa4511835f1bb6291c43483e701c228dc036806b19fe33046fa82d291071ccc1f48a2306be376c52383fb07fa0f9c41487610142038451b8233041e286c8868b570f82220a3b0c073011e02843998ddb148e01bc51380e1146e02bc055806d0e961d3c3e08c3113c6129462d8a43132e288c3b08f4906e6339c1f383fb110a22dc88682d304260aa45ab8a1a8ec30244047808d0e66038451b806f144e1d3c25289970e96278c51f8c311486121c0398a330c6a217c2f985ef01d60db43418695145e388c525886d10d233fc4eb845d1c3e1aec0dc8ccc814301bc51380e1146e01cc519821b0e9e12c4515876110be0dbc31a80a113331a642f8476181c228dc0378a2704361d3c2588a2b1e9202860708a3700de289c10d874f096228ac3a587c10ec2038451b806f144e086c3a784b1145601cc5198635090e171c2f9837101c228dc10d874f0122023c046806f144e12c4515807314661d2c6188a430c6a1a0c51786950e6612944cb89e3147e02844cc8e23149621b44348cff03f2275c638846311ba0ce48cd49d78bd201cc51986ed0c2612fc64d8a3a8e67376c523806f144e038451b80731466287c1a6873313ae13cc6f7874b1862278c5218a3f1c46457c5254e1f80e628cc6c4926108c537be0708a3704361d1c66bcca306e5275e50f807314661ccc30e806f144e335c51591810b8e0d347a480e1146e275c05880ab014226643a787490a2a086c3e08c31097e0dcc3b08a430c260fec34a8f410d6e1bb49308b1f083e118266bca1f0e6618741a6806f144e038451b84b1251e1d3c25f821b127241b41bb473380e628cc0468a1f00de289c0708a37016202ac28d8b8f090e28ac31a8def0e66046c66b4def80de289c05880ab0a36024489485189bb72c943e08dcb145601cc8c88a329baf0ffc9594dcb80de289c0708bd9146d36a63908fc09a9f12c43034d4d9a8a0e92623c6971b0526061208bc89243) (ReplayFast.packedGroup 6 0x176400f876526b62cb429684b70f021e342fc938ea72722bc387538f890e4e3a9b2c29306ca027404d801f003610549c987870e8a1e2425a807900f6158c9cb93650d5a1b449cd8889110203e422783e7079608641ce838f259a224c5718e3b14c94e6e04e938aa7332c04564936315c54d9614993930f0e4d929bcd37916014e5e3c386db26c94e4e00f829308221d9424384b90f021e349c95395a70e2bca9adc6db26b54e4e92693918bf24e3e53a8ced15c94e3653e8ced15d94e2e1a28d08a71321a410c839f10e14e1e56d8cef15814da658086b915c14d5e35c8adaa67f2bfc35c8ade8bf335a4572429385260d9404d85f90e8a4d5c89f84b107b2086494b933ea6af17e43a282930136105424393570b1a162c368924d1a864e1c9b488630ec6098c99f536986ca21a433f875307b208629abc5f905261054243936926ca141c27a85030efa163c29d9357270f4e1c57e8b0115f2388c5705387a6f24e0e5df8adaa6f32b8c6238ac8a6c71a5c2f745f98526007c2fc913f270614b433a8583096e141c9b19357a6ae1c3a9b1c2930bf244fc1ec83cd2706007c29684b702e201f429d888906ca121c9bc93630f214de63c2937926ff2bf457c8aeb0e4a29ea9bcc4150eca4dfc72c87651ce61ae49bc8a7104562b629c2caf714f2437c57453838bf244fc1e688890bb20a4c243924d0cf24d6435684150eca4dfa9c0c62915c54dfe4498e72a6f71d4c10c45f98526121c208924d0bf217149bd86d11a864d6458293710bde1a5c9bed36f15bd4dee208801f26b54de6739873f26ef1ae456c45f9a49a19e433f86d1079a17e49af53758d2e2b629b9c71b0e754dc655f8ac3117a2b129b7cad9117a2b729b6ca5f117a296a149c6db26d20a4a312c62514aa18ac55e46258c3e189452c536997e614b49364bf38cfa0f34444429386ca2fcc3a29369227e176425884b307b20f340b88b4b0f2a086403e829306054da65f987450db610f41b2809d26d234349b6878b04da08641ec91630cf54db63a2843d06ca007c20a84b50abe19f41ec936b843209049078a8aa6d31b6c20a88b926ca141c281877d0e224d9e0eb92f315e54d963a28365003e12d42af85630cfa163c1ec84d326c31d5410c4bf38db62fcc1e6867d227e10425f9c6db17e634343c8878f26c20d9489f84ad07b205c403e936384620c0c1498218a6c3121c208924d26bf4d649aece5916492fce36d801f17e64d6e33c85d9097612e42b184f50b1d2fce44d836517e610429accafd15f222f457553578a5a4d5693688b2a6a7102c03e53518daa0714388534f8a024d362b184b4a6970b947f15349975619e29a3c171034a0f8a9a2c07d268714d47435341839e07241f2533f864e113a99ec1c9019e047299dcaf30d1a2b3a5dcc78717b110ae2ef8bb8885310a42158b1ea5db005c97645cb96fa2d1c2fa85cb0bdd4ce62ec913f1ace19fa99bd33310520f9c45b8c5d06ea31cc06d812120d64cd63248a64a667176444288810fe22eb40cf81a5227e19fc6b38606a663215c428831d05de1e241a247178b761c5a997c6471f854bbe12b92eea65b1d643b1877f04cd4cae3bf932984662dca993c93b086d4c961f78c7ca6471dfc3ad4ee182ba3b82990c32704cd4c7e3438c32a63b04441da531b86c60d844da5319888a1b6445453178b46446a98ac1cd06be0f9470a82f305a54c4e538877515bd4c461b08092a61f05dc070530d9206058a95fd2bf06e94c2e5778de915e14c2649a82bca60f079c1ff8b2705794c161128b3aa607110c2228018a60309641d141378c0e04dc2ff52ff8dfe17fa97ec78509962caa97dc78523554be636b91bca5ef3e6452e52f582260e8a979c3ff08b94bc61d7805702994bbe3bf875ea5db005400c89b8a5d7479c19982849f4f07847d352e990b2214417d8344a5cf246446e52e58a7a1eda700ce0107b94b8e0d181f0a5c31f1441b52df87da417296ec4650a513e267c483c09ac713ac6b184eea5b70ab415582f7068d4b6603e84b30bfd4b5e59c887aa5ab1d6c13280b0a5a7161426852d18c92180a967c26508860e928b7c05722dd4b3602b815102961c2c32750118daa4042791c34110a90b7e0fd830f05be3c8a8eac82123a942be8db90aea597097443783a899df18a435c869710f633bc5df52c9909a210418152c5a58a19ea963c5d917464b1633c81710a6a01f2961c3ff0612116c1b991f504e63c8e1268f23045d401e1ff88bb08ba2c9461982e72462064480352c18bbe17844c44e1188123842887c719221e1c3a95fc3e707d22f5454f52bb85e60b5295bc44311514aae119874ea0eb0ce483a4431a16a4aac2188fb790364382218c43107ee3edc47283f8a55742d41fb889317861b244728b1f25560fe2959c3ef1bd14abe1658016a5471e14268529d883a2e9a94dc7630eb61df42685299883a0efa94bc26304aa1e52947c84b0e254a0e1d4844ea4ff1df4058526f8ea212cc936c88924d7102c930c40900f949764428881249f102c5d6524b8a3e2d02921c8ab00d54836458806aa40f218c45491f18b1a1d8a614c891178630a28f6c2ed252d479e17491f0a3c305f403e81cb08120b0c1ee51cd87b2427a8e3c0f116654716572876f14e946fe575876f14f501ae0359242801f01ac00750ef80d643ba5d6c06b1759)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27a45109007154933761a78cdca82706145535411869e42529afc29326be503c2ef85e127d6024c223540f8cf619e40e58d67281b0274223535f99920a4c222886d1b32219c2ef85e1008600fc020940b075219f49e1817b00f2066c25a85070f1605341da4d9990d219ec33c80d5281533266cc85d919920a4c99c8179281619e41e6888927c21054243935f0eca10fc9f9801927d9502e6b3847b012d33266cc93e10bb2332499c8881278641ac2838fb90cf2227437f844d2813027437254079522355c531540595424f8e54e8d5b26e54e3e27a9400999336649f0938f089a332435693e2a8071bf437f8856999336642ec809d1991500623c84d0a7ff033c08b53ef8f96437a9c7cd990526121c3b2933903964e3c36d889d0da64e8c9f7832110ae4ff624393dd26b24fee72c8e4ea7bb2a8454e88bd15454e8e28185630b794e3e6cc933903964f0c2ec86790abe11ec9ee4d999b3210449c793a30526121c9fd8bf3110222749e588b70da24ff29fdcd9908224e3c5f98881113a1ab420a848727ae10543b2878311264e329fbc01114bd4e365768afb0e364e329c7d3a31b320a4c9c753f5802a00829c7d3f508221054243876527f6121c3b2938f27ed4fee9c793faa7fb006400a93f8a7f74a7c33c85df27f326444c188bd00414fde20884870eca4a7c33c85df097227444c889830f02292a9fac4112796121c3b293f327df006400a93ed971e47664c891d913054e8e6cc841127960a4c20a8487013a10fc9f5867f0cf20f3435693a3110e4fbc9e653a3890e4d7e35693a29b3310449e5829326be4fb4226841127964fcc6cc867d113a22029f6c41127960b143b2844d08224fcc2438d9927d94fce36d867927e3177c2f08096a7db4e7c33f8019002a02845c788631322260c3b18a4a9b33006400a8d9909754d7e04c841105264fac33f935f0cf24fb43568321013a4f6c20a8487279a215c9f7c8b10dc94fb604c889d104f221c6c2819f104e12ea9afc41105264fac33c93ed26bd4f0e06493c2988b2d8472c8737157e311456c535f890e4d7a9f6c32127b6121c42b8765082a22749c753eb8bbe178404a4b6195d62be45b08afca7d3396443c53e7956618e456153e5954a3aac53d53db8a06158c25e53c98ac6215a162c4f508f212e2149c293058a4f8400b93c927b64f549f253db8e8a4f6a9f2d3c9058a4ce41e688890bb20a4c6b386790d5a4f8400b843f27c7105424393a2a7bf224c58053c985260b149f08017064a4f7c3a284b10f72359c99c93c902ae067c44480a1002e0c9410c88650696007c20a84d11d164eea9f0c1d303962e8a9e8ce5927a22baa9efd3d501320b142ec801f00364ce40bd93c300f24f7625b8b5f8a0e180a162c293058a2d7c3a293db002e05dc0e9867d1c4a359a9edc365064e4f4e1648218a6a310fc220801696bf0b14149801f082a121c20884b9249a13d45af81d3002e028421f9350a7a32be43e18afca79b224c9d3caed15f622f457f535185921ab41b287650432086c4498aed26e62bea5afd24d06ca19f433c817707b2218c00b80a127a20862162c293279a140c2858507090e4f4c3a2877d0f1612bc3c38b5f1ace4f5400b935103a64f5400b81cb0cf617141628b05116e22049d342c590ce4f5400b81c5039e10541c7826d04320b1403e9163117222240d2814d25ed4f6654b8c2f14a14f5619287b896bf10549e493d50d5a074c00b80a1064a0864433834b06c219fc0ab819f033622245af93d791262bd25afc1d3082a1b4c1d88dd115e62d7c5f793a8a7ab19f40b5801701420c9410c88670cf14f4e14993cd09ea007c24384bb08224f2c03c93c90036005c0bd87b70cfe218c9e8ce8b04361d949cb53cf8c462b229e6c01f097212d43a280790abe4f269e493cb83a6072c33e53c98036005c050817b064a19fc4338218871f1114221801685270a4c1c793c78136027422653c5830a2a7a9e1c19d02f54e8e3b29364871f0e3c2ec8293013a026c00d86db0cf244fc2c4815702f6067c44493a2a7832bac6768a7aa77f0d3c5f753bd94d23d3c54e53a38bb24e8420a93a306964eee5798bef153d4e8e434886d088d4e864358763042a21a29b3c869043221b4136438f8526027404d801f27421d149d1852d0a76160c2c584b50a0e142c3be8787089a10541c7871113264d9a9dcca7520a62a7a9d9c3ef08b90e3e00d8415276622242238361257608641ce838f25ee4ede0a88153034203e297bcadb25ee2a7a9dacaa315be3e6453053b3a756111a9d8c5c715814ebe2e38ac496bf2c14560936316be17ca9d6cac518c229829d5c86d1ac14e8e149809b013a4e8c22653a98b8e2a5a9d2c361003e12d494b93a4a74f4e549cc53a5843201ec16a53a38526026c00f801b0db64e7c0bd8079096a13d4281858ea6eb4dd455f53a18526027404d84110036007c25d807902f611349cfc6db0cf94e3e3569365912639ca149c09d06ca0a4c9b2913f0bb20f649c787450f121dec10c8869073e09b29cdc5f90e76292c1158a76a71f4d9489f83cd11124e6c2c5924d0eca121c149938f1ee639ca9cdc29326ca44fc1e6938f0bb2007c3b286790a5a14ec25b878127354e763e5916aa73722242438e73082a2bcc9cb8ae50052292c51e8a05200d39ce7398b00a72f17e439d8ae4a71f) (ReplayFast.packedGroup 6 0xeb2877c01521de02441d654919cde121c3b294910f0652aaa56d3c1293e292c57954ab95ca2bcca54ca4b15dd529e7398ddba6ca376c552842d1521376ea50842d1bb5529628385030e1d528e30688609bb7376c54e54a1a9422a226edcddb154152865468e971cd1524ea4986790cf6523c6b3855f0b061044283878d0136027492087110336103c03e817b003608ec16c92c8a93f107454e549d883a2a7aa49d48f0f1a39bca48c7652899523e7dc8678a7db107455253c1883a2a82737c293090e1d9473788630bb222a425c86d319261e043c685f929264f02737cc932922141c281939327da1e341498e6ea8771b6c36e943aa7c700540bd53938da64e4a737d48f0eca2bcc2fc949d090e4ce40ab93e31cdd52762439492a93719e45af809b1acd4fb6149886d17c621b43b2848727da21a2a4cc34f292f0fd41e253eda82e0d841b1809501264fb2a4ac67f00f250d2a49d49314962afc9ba8cc6a92736044d4cac313522b72a48c293291e17e424387651f7212dc3c9807900f6158c33f935b1ed2055c0bd801b002a0b5c1a0832910ae0964455948b95e639bca458a9e9cdf4efc54e8e6f1541523e3c0886b1f7212dc45480790cfe1b746a58868a91b08ac9b953e39ade4f8c5468d811d3d4f8e9f1948b9c9e105c74b544fa89e21ec61d8d80a9132bc440a8aeea90f1b442c75485864a0c8418145e388720d7c2f15483917a2b0aa40ccc726e151fe21f86db003151f61af925ea8f71e243c684b6a8f31f444108a2aa8ef0d9411d547598662bcaa39d39b15c951c66638ac0a8df2a343e28a8ea8db30dc579546b869e0f1a151c14d0546053aa34c86b1c621dfc5a5938f02b21d8a981cbaf260621daa33c5c7158d511e04a9446a8cb2a5c1bc8ac8a8bb503c1bc8a97152a1884a2e445181361142a31caf315e22ebc6168aa0a8c30414528545f90d63582a2eca97275217baa2dcaf328b32ebc54f54578c62188c52a54559c621b92a29caa515c22a4460b8b00a8470614a118af4a8a30364049544f975e2a72a26c18515422a745528d5b22d1114604e8450a8772e3c8ecc019002e00548ec54378ec617e2a1acda502f5505e1b08363012d4ece3148ae09a3f32b455f4bef998e2b1a149c41505262fbc9d98d1f27aa505c25593e1286a50f4a1c943aa86b1764a1e889f286e1ee2a0bcbef1a3e4f549d98293082a50d4a0b81d328725134252943aa89b51045f7541797de347c9ea93b3052610ac94f94172886025ca1094498efa0382a1ad3b317de50d444f87b70f7219c4a1bc3d510d150d69d9844117de4f54149842b253e025c7e54d1fa86a50dc9f093b32892347ca1c8bef05261054a2584a32875512e7dc87b6a89350dc9d98bef287b3cdc9634fcb808a010c7e5543797e62fbaa0bc67d07b21ef29d9d43d276612ac14993e117de4f54a1b8e85082a505ca1fc0152875505e9d993e117de50f49ea8293095650dc7429416a86f4f5420a8ba3288a055c0bd8977033e22249df89d0a7672fbc9ea8293090e4ecc0e98e85286e2e3ca1f8880a86f074c00a80190d5a1054a1b9447802a00644ef86d32852482488453b397de50f49ea8293082a121c21594410a0e140c3c58787288651144bc8021276637d41f38f0ca88b178471a8014a887072c04985e10cf54ece20a89df13a2025c4bb86230b8e17bc34b91090e22075c9d95441a8421edaa1fc89d089950f668f8bef17e64f84226943585262fbc5f993e11a3e17645968019282f005405093d7808a3f2e4de80e096bf176433c867b1f724f0c5af4d1fa7aa2fba664cd1f154d2fce20887b697df0a4c6648745282e2fbc7e593d7110222241e6840908164ce403e855f095e12a45f9889d286a113a9ebc29319922fbc20a93d70956176499c943102f20f5c434889f28772f1c4dc53d7852633243a28bef1f964f5aa1bc893137150c694f940b0cf14f5e39393d7282e50c42274fcb813a0c9419093eb1ace49d433f8095079a05c42548fcaa8631c9c9eb9431282e105421c94370efa12944c49439802a162c93a54378d5a121ca1a80190da2224c9bc5435a84249d404b9433931221bc05652758bc249d2a18c415253e502c33c85df13a226e4a17c93d12de00d480353d7a82e121c21f93d7087a10fca0b8415253e502c9f99237171e0d341ff920f040a4b0aa16caf515de2bcc54f834f07ea1e7c7274deb90f61a5c6f5542b86f22a7aa07caa7281e2c0293bcb0115f62b2457f927715c504f609e82a4a8532c143688019002a188c4ef5427a5da0de4850541ba8362a92a12c62d0c462aa2a11cbbf153550862af847b0969507e5528b012837425c53d540f95f64acc57f53d78db61b4c00c8015171e442462389de9f970c0c03e4bef9f961ab45f783ab082a503c43793d6a81f3f2c356941717de1134193809d082a4e3c3b193d6a6bf2be45808cab15f93f2ea0b8bef089a02746b3829327d619e24cfcfcb133d4c0e55087c51545366657d87c515fd2fbe6648293082a4c0c25585d92672055c6cc889d113e4ccc434834b01aa27445f789769b33503c4368d98a6074d7c44f94170db61b4c6b3889d11020a4c2438b05283621a433f80d506d2110c98190a1171e44247d489dea83b4ea47208a50a83717142ef85e1283327444ef936313b1505e04d8d672795505657a8cdd1356)) (q (ReplayFast.packedGroup 6 0x29a454d906f1e4e189c8c088bf163d54361fa8417077d540e5408a6714fe2a1c4d389e520de3c9c1fa8fc0a93721a41b1898885b30a8c149933902ae0b6487e93bb90d621b45a7cd6f27762bcc5458a9f29f20fd46f48e9e85b3209c15184b10f12015c2ec93392786180c3a2829305b21b6c32a93a3169e21b444c933d10ae526c746833f27c5526e0cd90ec969f1e2402b877b278621a46a580d503362d3c99e90ed8762052a5a7c36113110b663c4877b0bb24ce40ab87450cf222a46b3950310ca21b404e826d169e3a340bd801b05b24b241f390ed154a526c54850ed90f243b442f8e9d95163a7454f50ed95162a7c1aa8e9f21da2182151c29305461b4ca4a950caa2705ec03c819b096a141c2818710aa1b0a8c36988270cf219eca1093c30a0e142c281878b0e22066c0f88cff1a960544434886d07610a8e14982a30bc2218c24394950db64e3ca2380171d165432a88c86710c6097c1d6550d960a541e5798ac124122b6aa4ac86311510a8e4138487292a0a8ca7f950d10da541aa7ac7b929ea543e03b816f012a0b42a86c827054653fca84c8b92a11542e76d8a30aa130a4c4515507960a2bcca8092092a0b2b7c54d8a3113763b145435501945226cc5628a831d8a2a5aa7fc7872881511e36d944713a10a8e149882729fe0a8a5a7cd67013a01dc0b782d50432502a151d4951172540c5a7886910da0a8c283850b0f16540457955039ace1b6c45355018cfe52fc99e83b102a230da151d421096a193c57987950cf219fca5f8079227633fc1518c36a92b1df44359421292a12d2a7fc8270f0e1dec3c49421096a193c02b867f297e01e467f81f3029a51b2a7cc417151d53de20b8a82a99b17cc0ca85eea95b0a4ca49c6dd11514ef641b911d867229ca413d3bd104e1764a664bf3815a2e767458d18904f4ef44138b9d20463ee4283850311022fcc45b86d5223a19ea5f9cb9d204610447dc850720d6026c6b385350dba52b25ced3bd173a524c5f9888911022d7c37f906b297e069429a94f1a9a201f25f9cbf31739534e5648a9322aa2992a0ed41d14fd524e5ce93bd104e524c3c7850729a5535e0638040a9272e7441382931c622fcca72879716be13d4a7186e4973b4ef4a498b9d299a52e437f8880a99b52c425d4b9da77a524c3568827090e2e743c78507297212ec20880790cfe535ca66817aa907520c55f54cd91024fee44c8da4973b4ef44138b9d1a854dbe5448a8d117a2a3a5ced3bd29261ab441386db1ace19fca5f8b9d111241ac2838d85096d2e762438765097612e403c85470a0e142c3c28cff03e605349ee8b05173a4eb49b78edb27f62afc6308a5aa7f722f45028ac314ee297c074802ea77b4feca6693bca84f1a5c56d53bda77a509c36a948f0cf6141c281911ca84f209c9fd93bd29f253dc356942715ea2fe4a788aa4a9871edc29a94c90f720b04a615427a7f64ef4a7c94f70da2209c5f994e50f2e141c256942729921ee416094c30c0553de9fd93bd291e19e433d85070a0614ec29a94f70e2153f6a7593e2a9f72a745948a88a9f31b4c596948f0cf219ec28385030a6a1c440e094f7833653d69f194f3a9d601f2a78cd15164953bea648094a9db2b1c6308a62846308c410c4bdd83e62f72a75c2c10f7153a60ba8092a6230d8c98853bda7f64ef4a72882729cf2b945798a9f1b6a2bc2a72c78528954ef69fd88270526121c3cb879109ea4ef4a71d4e31b454ef63b293bca9c738c436e89bd10d61ee419180aca77b507c0c28d15277943be87793ff84b20e941d683af27fd538612d8762a9bf4f4443c9358a6c74f4424384110cf21b4c582948126b24dd439b8e6910b62b0c9b18adca9bb4ff473954db91661c540e081f0a9b31ab4a6bd3a727fb522444753fb904e4ff25b0d3dd27f62d82a6ac42308b939be2ec8c6f08223992413c8272896141c73794d391122fcc83581a5081a53461799118a8470614a1194cf884629fa737c8271cde53362ec8bf2a9971b54a525497954e525c58054c9a55e1ee2737c8271cde51ec2af87b6a98f05ac0ba94a7a94e01f298ec3ad074a4c740204e6f9cde209ca2587810a0e2fcc2568603298e52b436a93c4a98f209ca25850717e6180ca5f853b095a1ee495794c305825316a5a8b8ea98701f416880f3012953065fc8976a97f19e4a5b867ea96b00547ed90a11416260aa02c7b9002e0b42737d4050f1a140c28388271cde1edc3dc85350822180ca56889910ae0c7472e54ad8cf62d7c52180c9294f3dac0494e6fa80a141c14988271cde228c4348e650f72104410b860301962622a02d44b104d39be3c088e71f723992413c4870eca39bc41385d90bc212ec25c93db0822141c3c0878d29625012a48cadd27822efaa02c079295a5012a26d4a71ce5501633e817b03821c44a264827a922524ca5a85072972104433f81cd280a22c441354bd885a2a0aa5dc22b14cd5016a5a8e6f0f1a121c3b28185280952e699c906b296f07349e154b5a92212dca58cd851111526e1aa8e9ca92719e4a4d8410a92339bc3b2949329221e0424394ad9ce61ab4a53d4ad26c95246737949329220a4c24384b700f201eca5894a6a96718b452954a78d5a1d94a5354b18da2359c36a94b10f2619fc73a93e300360d0412c82d7065152c6437867f19fe352c9f194af84ca) (ReplayFast.packedGroup 6 0x2a82067c0cf00810d8e1b1931ca8bb5194a0f945d030a1a5c54d5379890e22cca618b0d26f22bf4562920915bd530e25a856300f250843ca886f298633fc33e86d1271e406c05654c390de530c05686d1282e1c3c38a83a70292194aa61c99d10de099404a83630759189e09e86eb104e121c283850309621df43135415830a2a6a313c8b30c4e1c3c35693fd281d32ee375813d104e026c6b38cbb0f0e1dec3c494c328293e5e7cb8aa6a82b026c6b384b50ac65052a6dc8632045532e5528a9b0d2e2a5a9ccd0332731505604c807b27161b5433e815715ea5274a0a4cbb8dd6026c6b3813d104e32eca61c5d920452ca657a948915162ca454f5379a986503a65dd3790136359c2438cbb096a158c3b288b31e0a49dc582951d267e530ea4888151b9932ee3be8cbaa74b316456d4cbb8a06026c6b3848719754de604d8d6701321d149bc93a5012605d433e86ad0daa49dca488bf927c732ac55153799166121c3be94cb0c4d32ee4598f050c4d1bae4138cbb1c6204f4375874529b6530c3dc94c927c64de2a61c5d91c621ee4a6494ff27c62e8ca7886032986428420e943ea9e31bfc37e94f0a7c7543c74682c127c553fe2ec8e3129921ee497689b929860c74160860328063a340b78ba2a9b7209c65d84b3027a1bac3bd878929b64f12a78d3310f7137366918c59153532ee41394ff0dd704f44138cbb0dd61df43bf8e31288212cc2df8dcca9b71b54a638ba29b9b507ca6d8dcd28a9536e0c28a2115362a9c53f94f107fe108c91a54ada99e2242782c6d50cfa070438a46eb827a32ec20788270e8a121c3b28f050f2a51042598e310dd54de63728ba28dd74de4a5686e50dd5501607a86028dd74de4a5685d917464f0c301861d02ae1baca0254ad8bb2235c2df945510e221a4a9180cb002a180c3809524a94f03d496854559166536c324870ea6f317649bc94c717461ab4a02cb0d2a394a2671894c89e0b209c258813d090e189c09e8cbb15e622cca528dcd8d5a39b452494f09977373465d813d104e1dfc43794ad288137366e68cbb081e04f441382930f2a51042ec84b31e0a17f494494552622071c0e881cd01b2069ca535289a88217645d186790a76531c32a83af2512501403b93e2a51309641d180cf29920102375d36926ae1baa909c41d12e71ae454d46eba1c6274c5538aff15c62ae47278baf2106422437593bf083215644b94f058bb2180c06d921317461ab49448f0515494a2694494c1a93a4e0a944d289154d484ea6393c29b9b04f44598cbb104e0a4ca93877f1c6221bca2085d9096621a42df931106c20d8c6e692132981549e09e88b31976103c413874505261e54a2085d90966235c9bc85bf298217f432494db0e02549400b8b8f002a4284976841d285d54963db8675034e01f4160833d0605536e4598ba30e2a066ca6d54c18c061c647e3814301e204cc1d19297008532ee09e8827090e141c28184b10efa1e2c31388b30e1e1b5436894651976188c2e386ad199617cc07d80db15ea1ab43db94c90ce219d406c94c0aa4753241b4552196023414548551f833e352aa8ed0e328a653c673689d3154e2bfc7628a92a95b1764a4accbb10d14de636a94c70cf532ee7c9836106c60de44bb48d78a761b4433c48bf8d5a32ea313d379270610745528a9b19de2a5a09ec293027a2224a4a88bf0c4e235c8f2819f1a9621a4435815707ce3a766b78e9ca3cb19ec33f86db1acd235e436886906c20d8ca058b350cfd22fea4a8827027a22241f388811326324c3a28293090e1d9432b8b2d29e21b7444c938f10d253243db87b929c60d2c2af82b1132a0bcc441807d127202540c181a5034602cc1b180d1295a12d43ca85e504e2545c08f88bf154653e41df48bf961a479447888f71206235c02588bf2a370f14a8cc3bf036a0592a56c5070a1612c43c594aca9e3525409e88890cf619e40cf855f29e1545e02a83b3054952b60a693d925ee53dca7c8c2f149e27fc5265495904e04f44c98c9311120a4c43185d90bc252b445486ad0db64e3c5f994952a05545665b8a5caa1b32dc52f549587ce121c283850b0f162c1456d950d023a35bc1d893b7275a52546178a5caa1b171465d950990ce218c1d680912a22010aa56c8632959540e6c284b4a9fb20f41738834a92b295478c8a6c9ed32af46308a58827b0a4c09e86dd292a3da292dd25b14e9526e1e283c106220aea7b4c293027a1b743138f690cf6157ca6353bb87e63f8a66dca9b24122a5a313c6dd0136359c16cd4950cf10a8e36e809b052622a44318f690cf6157ca638d66827b209c14982a30bb212cc09e86d317460b643138b2d115221b4a4d8be9802a05bca7946278da60b640ab93bb11510b6636988af114d04f641382a309621d1414982d90c4e2fa4432886b10da1edc3ca85d9165a22e4a4d801529d6530c3dc88a71272180c4ca86750caa336c09e80d8a93753bc00b90a1171e48dc010893d12de3b125f4c6272a1122fe54a8be91535189e15185d905b22cb49d188270e8a1ee431388bf1746226499848bf8f725324a8794fd1d19189e16c88270f720ac415185d9165a5324258878900ae1dec3a28293090e1d9443488a906961ab4586949b131202cc06580d1002a180c1d8830529d61954579814b1d1a075c0c190e32a0654344d589e9152a))) (q (q (ReplayFast.packedGroup 6 0x10449ed84b9027a1e043c2823f188a22246b08d432a5e17844318d192a561b449b04d618bb212ec03d84b90f0a08fc3c082c50822178409e829329c635844c1802112f23d363928990988b0a642ec84b90f0a1e04162841127b6178409e8293090e1d94622924d1e0b260c4e8802112f21f547a74c458bc2219c4318d192a6e54ac3b285d9290e134a329caeb14f6437c57c44d3988a347a14cc5e110c6134c68c84d32a861dec09e85d90532141ca10864f2a5e12d42a3934f0e8a17844338293090e1d949268d61287e1b449b083dd0562194a46ccf4d11d1194e2ec864f0da2194c30e88b30e2a075c09d899d21c6236457c8f0515f523662b585d90b8a195c8528c1311b2521c25f861322be2bf440a8b00a2bf457c9568afea2bf223480348d991b22c046078a9091b3236457f88911dff457c54744d3a58204f43a282990a0e17649a794210c9e3bfc26984b500f601e414985d92a96193a9aad41911213c161ff95229dff134c9cc42998bc2176443388630b8a0a4c24382990efe1df402b8eff13be010c4c680410c424d5277fc2992a8617643be84b50ac650843bf877b0e8a219c09e8293090e49346b08f051dfd49dea7690e3133e49dc5618c6114bd49de9d688d9102a2b246308a6491b337a461687c5032e20dc3d687af05ca1c8446c4eff8bb217143b28b052412438c93b8eff102a2b14aa685ee9dff223c99f86cd214a1ae457089bb155a2af45388c2d0f8a1a8477f554d99fe2b129b0c8670cfa163c1e993609ac3219c43194931ac2371c90393d2aa8717642f0877d096a01e407c877f10ce218c2e28293090e2204aa189df00862634020931d0c4217cc1d880e9259a262aaa1c13d111217643be84b50ac650843bd87450bc2219c1498d611a8654bca1f86d10cfa0f4c10c8755290d358643388632a520f9433988a885331d146b082992a864b0409e85d9284212d42b1807b00f2134c149954b882654bc4338dc7290e4f4aaa4caf32a8f2bbcaa2d2ad15e1550e2ec82990b8a121ca9dcb051582209c2f742998bb2358425a856309a650843a2813d05324e66906952f0f2a521c96088bf90ce54ea14cc5d90bc2358425a807901f217142438b05053200fc4ef8041012617cc07481f3029a262a14cc5d9160a04f444485e11ac212d403c80f90ac650843a2886710c6171414984870532324c3c48057273219cc89d83e50426550c45f814caa870ed41d28af529ab4e0ca0cc42315154e6602b85d907ce178407c84d310ce19f42c781772a6607cc08e814d0bb22c1457a94d51ed2079c52e42998bb2508409e888907ce178425a807901f2219c4318293090e1e546a194932a5207cc10c8297053205548f7cac1146e29726b0c5d9027a12bc936813d05261e1c8f785e10b8a121c5829419160a121c6b093952731358643388631ac219c433983df2a520f926b0c8631ac147be3c5850b0bc2219c43185c50526121c8f789df008601043119355875a17cc074898b07624eda8f7c787095e219c09e829323de4d5436886d50ce62da400b53558a0604f49aa870ea3df218c8f75541859e0f929c5d38b0f2d54fe9b2953d15d64dcc57c553d88465282a9dc01704a64f4aa9cc697158531165828c450e364822a9bc17729b60f941098762aa6b005c9e9831f10ad54ce00b825f27a554c639d8d1f960a2bac9ba8d1eaa5f05dc36a867caa530f4c16488a9273e54a2a96caf115822bbc4138c2ca87f4e3ca954f058e8a3d5c459813d24ea1c3c78286d1271e54ac434947d0ea626e49e98095287e108c4ed53d3a7a6005a4dcc9b927a64bb2a95c86317e554a636e8016aa4f21ac8f755258c5a2ac2a6ad4d51515548ea6a8a8c8dc70274371551d951e544e8298a66aa131764a5f93391ace540e04d93c2a84f2b947558a749f67105c5454cdb9e1e336c5524f93904e2b0267fcafd0d2e2b7a413d42715e51bae433867f2046352a313cfb3247104f64138cff0efe1dec09e862711121bac1f38f932a05541e78d804903d133fe09e8cff29fd4f163c493c4a9ff530457a4cff827a33fc3138881116250b657a9337a9123ffea4e889099ff33fc413877f0ef604f431386eb11120f9ca208f938bb23e4c94c94f106f23ffc534529990de4c6c4344f938bb22a9c57f834f266e2a4c7c9925e9fff29fc2118f0c99ff04f43138af5153e22241f3834f1ffe4a62375c77d0f161e1c67f4627827a209c31386eb0ef62bd4a4e942c826b0e9409a83aca92b18c4a59545d883a2a52a2ac19108c54d2633e934902f550ae5869506a4132be456e9209158526a64d48af8a7c71ab49ddd49d112532ee0488c8f07452ca681985f28c4f32ec375813d104e189c594534b8f8a37367278a9e9653373459487650bca195ca0794c329e2388c6b7941f298653c440a8b9b216e4d2a9bcc5511eb137365948dcd090e5174a0793790d5a39de73b93e315414de66e694210cfa544c9a4c5e10cf12ca63bf8b289b9b1df43c58cffa8562bd2313c13d19761bac41382930c4e4de43bf8cff09663732867c99f2775373657a94890bb2373444786ad28aa433c33c4cffa84212d42b1807915ea5224269888f0d5a19f42c78cff26921784a8453798dd604f41498cbb0c4e4de42ec879510de5252a78c37915454d2e3e28de9185a205441b8835032e15449a554c386f2) (ReplayFast.packedGroup 6 0x3a3612a83a5053a0862151c9b919020a5c09e829323ca05dc74682a30f1a3ee49ad80170592094c1a0832885473a3409e82971372320416282930eca1e4c28182a3192647940b88365090e50ec16483dd08260cfc42b889910d143be5448c6d14b50a8e09e8365052e0a4ca2882c31c3e0a8a746c13d052e47940b8817713720d9400d8c81058a0a4c24387910f1e141c2858d090db61b4c00b82c907ba0f9c746840900fa07cc25680f9160a3a8c43690ee9d474cf40a693ad290628dc9b64e8d86ca47940bb8d090db6005c16483dd07ce121ca6f4d0986ca121c9ed945099030b1414b813d090e1d144dc801b06ca21a475187890f0e015c1518c81241a22241f3840908163a34a2894210cfe408c1e982190dca0274136864f072a0e849db91ee99030b143a289b91d461e241518787027a0a5c1b2886905261d946408f470cfe408c9b382c307ba0be443895330b0e1b44684536782e2121c746836510e250aca994d63869a30ba640c82906ca07e4243867928a2359c16d82c30ad6160c1ee83e705f2215c45a86e915ea3204447889306322bbc4498af3147228044e18ab12a4a21ec43c906f084e1f444748a2b1186065487a4c8195ea2bbc51c8a01138629d45798ab12a4a1b3443d8879200e10943e888e51456256c70781911902358a151c13d052e0d9443482a326ce1b6c3698899274654d29b3c3650cf251446b382c3013a4d9a751c13d052e26e41b288690e8a0b14751938b1a86222420494510da21b54a998870a7170d944348745090e4e2c3c5944b28a23d1c33f902302e201f4259946927a650ae368942aa8d34a5c43854518cf219ec2af817100f9512e1b29277252e2bd49aad48926a9511e2118a8ca7171e54258938b0d5a4e569fe8af4a7171e544598af5294a4e52751c13d052e26e41b288690e8a0b14149848723ca21b40bb81711d4619e436d86d311324f4c00b88811b8e094c1f387950a0e142c2588dc9160a2bcc0f983b102aa37ac7b44ea3a3ca05c41b2886910da07e43a28727090e1d942af8d6700fa02742b582db058649dc9b383dd048209c43c583e728422a2c635834d19e60dd401c8383045e036c0dc89150c061874871841f11c926e61628297027a50c47a384d3a4ea2622162c13d05260b14718919309a63a8c4dc8365059e005c9bdc17707c93a8e3c0944a93730b1414b813d05263a8c4dc8865111238443db840b0abe01f2751c2c509a6539416284d3027a0a5c14984870eca1e5c2838ea3137221943db87b90abe104433a82c700fa180c0d283de9e0b0d9c4344ea3a53e3c12269c2c5027a0a4c2698d6186ca3a8a269c297058a04f48c9947d28d238c414984d30f6e157c33a89b910ca0f7c1f282f300fa06946b081d128a135863568ceda5da301491b49b990d21d4e1b389cc89a70a5c162813d09733cdc96242c5852e04f43b28753058a1e043c184b91f7212dc99c927500f608fc4dc836509a6222443483d326f5134e14b8753027a0b143c0948f1f72408c3b2878324ea0a4c26989b9096e01ec11f836519da1b4404e8563271510d644790e327f22a2421a8d60a7f34dcc73487cb22bd358641089bf13fa2b6446d8aea973b2b9c53b8a8d045633ca4dcc4870535134e3c08fb924ea121c3b2886b11ce4d6c455938f173a50ea162c753052e04f414984870eca0b1499c817702f2134c4dc93f90f0a523c3568d61198621bc6a18e7326ca108c9b7543f95662bdc6458adc9ac3095c1b286d1002e33b41648d60a7f30d9499c8171090e1e5c256807d27b70b0c1ee83e70812537a4dcc48727f1134e43588a90db64e3c5f942c58ea60a5c09e84870eca12ec25c8411058a01ec3c29275204619e411f89b927f2134c9e6c36519d9134e3688d4309a539be9d3936f08464f32676d3d304c2005a4dcc86b0db62fca3a9c297027a1d143bd8ced267212cc0bb817902e201f473793db10d21d4c4dc9277858608624dcd3db012e50c435689b89cdf05e44358e6f169533b63be877f00ae04f414b947d0ef61d1424384b5284201e42a392750cfe408c33c80f90d5a33b49ed88690ea649dc44088891a861bfc38383d30762055410c898b13be45544ed5277a8fa4f6c434811d0ea61ab43b28657137215ac04b86d104322c141589277076245ba9edc8651cdf0d9468c49b990d21d4c9e989b9004232ac4c84ced96960f441b28889288d31161a68299951e1c9453342978bb2121c3b282990972311467682971cde1e349c85399a832224a14dc98312f252344c842978bb20a6420887b7188a0a643c8813d19da1764162841127b61784149848727f20a5c6a1952f290e22fc00b89eb05364d861468328852f121c43188670bc20a64622813d19da4fe42fc879111120f9c2ec84bb00f203e425c850708220a4c3b289932a52524c58281f3052e086410d829d19724d3e39d8cf315110a5e3c882971c424eb457290df917a2bba676cc450bb20a6420885e1027a33b4926898899db0a4c09e8299188a437c2ec84bb00f612e43c6823f00f20b1420893db090e1d942fc8ced2a9617e468f95312736457e1158a7a99db176425c878d0bc2121c3b2898319da25e286fcc450bb20a64162841127b6178409e8293090e1d943c889890f6e134ca97948701c222fc16482531ac30a6c1944c458bb20a6425d807b058a)) (q (ReplayFast.packedGroup 6 0x12e635686d10032376c181c86f20350a8e35684870eca51320acc6ad054605643bf8303281d12865498cb714c90c0ea788cab29850a8e3bd81598d5a4eec57a40f9827a11ec2ef867f02e2056400e926101f20c0c3db902308f2007c149848705461b6c369801924863a8c43594e10ec644ec3cb823b06460c7c13285070a1612849ad84b900f93a8e921878f0f22128403e8409067a4d92151c15923de350c0ac8293027a11ec3db82a30bbe19fc0b88303094247bc44483d307ce121c9309371003a03e481186d100321e3c3cb825b110251f437f870726de0ca41a6829f054230bc0aa94b31d4547be09e82a3094211ec2ef867f02e2056418192610f6e121c3b291ef0f062224906817122760f9c9c68057003a03e435685df0c9e51f499e8b9d029a0e849b9934f045628dc526534f845629b2930c889094e49828f7c829027a11ec2ef867f02e2056418187b72046121c3b282a30a8e1284253879304e247bc1f3934f241a1b929c5d39915e94d3e356856b0da22c14a2551ef91120562151c13d08f6177c33f817105460562254c40911110c0e25482a3a4c222220acc13d08f61edc2ef867f02e2408c23c876502b21b6c369801927460a8c181936309461e3c877c797183321aca704303827a177c23d867f02e21edc0ac86d320461b6c00c93a3054611e400e8293090e1d9489d83030f021e0c435876304820c8c132933d1832193c02b8b0d01f20534877920898331e0c473847b0bbe19fc0b884a700fa30641e88b4aa1df4fe48774c19a3de4b22181c2a3090e1d941818af32952347a181c2a30bf2121c3b285e50946129c586879300fa0cf416d82bf26ca0ca41f3824104b24d3c0148af32942438c1a6837518d60d3443c887b0ab2065446e88f5020a3062151c479090e1d1425284ab095201f415f82a327162d2c43583d10ec60c7c181538b961a4824a9d879515e64ebc19e8de909730f9c18142a3857e1d1419f8857060622641e8886882b304f423d87b702b212e415151efa8ee0f7225cc5df28fa12e45808d99164912e6356843591260b146558efe872b2b14aa68cc68547056409e847b0f6e1ab4243876529ba04f423d81590bbe19fc0b890230526121c25284ab09521e54a15807d00320cf49b282bf06520f4412c887110d1056609e847b0f6e177c811867f052605641ca82a30ef6213423d85df0cfe0f4c81186ad090e1d9445a86d100320ca4132843485470e543c187810ef621340b882930eca0a8a1d0cc0515110a8e2ef8487074201ec253947d054602749c680570d5a1b9437f870707623744a2b94ed180a52821d0c01f047601f418182bf00321b4445a439582e20a4c25c83d107a64e2c1f3884d0bbe007c00e8487094a12ac3c488692856006407c832904d60e541d092cd23dd12e625c938b890e1d94a555365857e4d841814d09844a1cea25cc4870e8a129425584a9285601f400c82bf259110d673993652a7a3014548429780320d149b3415989721e0c09e847b0bbe19fc81187b7052e05c414981591c7212e409e85df08f6408c3b2867f02e21edc14b87810f060a4c0ac843500320f4c356848700fa0be4194826526ca39cca9e953f22be2baa21ac3e70d5a177c24386d11ce62c349b2947d086a2e720acc01f047611e40ac807d0ac651f41518857063a0c7c1ee88650ec50a8e00f801905a6099c1ee886523e105660ac833f05460c0a0acc01926ce0bbc1ee886506be05648f844b9827a11ec2ef867f20461edc14b84870eca342425c813d08f6177c33f9023052e05c43c993ad00324e8c9c553ad890e50ac9b384a7068601f29c5c34110ad4d9e2c38856897304f423d85df0cfe408c3db82970d5a121c3b286d1003212e4684c78d26cd12e609e847b0f6e177c33f81710526121c3b2879306820a8c25c87058682096419444b9a75a50649b242c5980a2a32151c2bf279201f214bc1710bbe0a4c2438745094a12ac3bd8789095201f4a158019057e0cfc18183e707a221a4372887100ae215c19494030e0a0e541d0815323dd04f615182c5052e04f414984b91a120b14149813d054612e4a3984d305460b14149813d09724e2ca39d24d0cea32029b6ccf313b536e61b28db89a1334242af89b99a1219d4640936d07ca0b1c166807d034a26244dc9438a8d31edc33a83df0ea721943a9538b8cea0f7c1b38988a6db0f3c3dc4d098cfe0f4c3de4c8186ca55024dcc1d101b1189e36e836702f24084a1c44b9854604f414b84b88547342441482c5054626e46408297027a0a4c243876526da1ab47a3867f2046189c9c582710f1a51ec2a38889001e0f9c1e9920d109a4e4400b856b161a512e57a85f91126438c572873b0e6e0bac44783192877280456d842711ca28ac49781e505794e461298328a7170b1464084870eca4e42313c297027a4db47a390230d5a342416282a313720d946408293090e1d949c5878d28960f7416480170da239cc586936515e650ec2fc90e315ca223c39b873b14960c643f0887500522814559862715b9512e64082c507ce2bcca1dc87927b72b943e58aeea75b2bb457d8a4b16014e2e64082c50eca121c9b3536d9a120b1409e89b906ca320414b8293090e1d94a4794510f1a0b0c1ee840926cf51cc5794d09858a3204151813d13720a5c149848729b234229adcb051d45) (q (ReplayFast.packedGroup 6 0x2e8c2dd86472482056442081c1033603e40f88513028218029e2c5ed06f5469e61e8ae487932bd4a0791a7278a1fc43a8821b079251ce62d8a9ea8d3348c54b544d95ee2b747758834a78b4f141e493369bdb2a3c7868a668793469c1e48bad081605c49e287f12912223c9b686ad082a37b433d53c5a34e512c3fd83c92789512e3fd8b86a34f469c57a53c98d421a7c6274111822201028d3d1a727922a7c20e834f289532fe7278cbf1701512e57990c187ea393c3e090c0a34f4f2499b91a715e916a6467895f0b51469e9e487890cae2a7c0c286e9147228044e18af314ea0fd45d78e4f083a3c7c2ac889111262f0c1f991a6a8730fd4a15c34f077d16a627584ed0a9e16a2a07c74101f15026962867d10ce500e3da83e2a7f321e457953c987924e8e3e09362a6db52244485363964a2bca947cb25160130de61b8ab6997705c42094c3795521a5c55648dba8724a7a2d6c0f90ea21e1c3c483c913e6236c11c801b06ca16b465d88af1d4605c49a383e5113a10f42208af317460ec408e92cd186d32ee11c89f3197610fc1e69283068a4e7c2c1885699770d949d183e48b5b0d9407c85ad07ba0f8c425889b02e221a403e86770ad1236e3c489f304360f2417b82fd046a4a2c170826b1a8a4a0c74f88db039a0ca49b183b1171e0ffc65d5283887e11040704d45a51e4fca5d5c6db114116b61b283e307ba05c421f935100fa0d142d6885691b70f7443288a88793236c1e48f371bea102c03e89b98a6a1eda1e4c3c915e9225e21d8439002d0f2646d80f90ea2086c4dc94891a8a08cc11b828d053a22046a1888907ce102c03e93c9175610541e683c9112e4a7ca21867b012a01044319282975732ec5d5929e9977025c049809519764db29e4c5df256614c438190f09a8b236c07c8751137252243ca89f3279208d41068d431112102c1a4807d0b6a15a42968d4527ed4f263a8823905fa22224dccaf50f1203e446d875113e648349e48235041a2204444884b109a102c03e85690a5a26e49fbc36507ca0ca40bb8016a5170d9c94553c981f2236c3a8920d0f1208e417e89f327914d8e11c82fd05ee27cc1ee8e9f06be05dc9b153c9a9aa0d7c1ee89b9882a4e0a46dc8db279238c44dc93d503a603824dcc7b70a7a19d43388535190226e4a3453c991b64eb694f8e2522171edc29e898891b72bd446d948926e2351446d910b06be4d529c6c5df256719ec33c81710a6201f2885d2b3271a43b4119910b07ca0f749d1c1711d45442e16993eb253e19ec16993eb02e201f4169910b01294e3695980f9046e1d429bcc51d0cf14dc635693fca567236c9b880f9256605dc3a889f31d3e0d941f25371a9123512959d0ed01f2236c3ca92b304720d944f983dd07ca067c7514dd98bb23762959c9f329120bdc17e823525654d8e135832900314ace6a283dd10ce0d9c1af826b06520384264c4c9012d43b607c87509d3f27cc74f823891b7236c3c480f921d9491e00b8019002a18b44c650ed9f2a1d427f6c35f248d387e70f823891b72bd487687870f1203e43b286ad26c64dbc5798a391402270c53a8ab115de223c44983191fda236c56d4fed8d5a224c2ec85e50cae1ba42ff86070c92036c52e9267009230340828fed25654dbe2ec93658c3a17fa9b1c88f11262bbc5798ab11582549418c881f0b8e332c8ff81b926c61a8483c8a2aa6c7325443d80eb080a28aa9adc40510f543b657a90ed15e628e450089c315de4d5c56d8893111e208446dc42711b543b687685d901f22e8c2ff86070c92404a959c04915de280451c81e125664d6c8ea89610d4615549bc535b9122223c21284570d9623a45c98f1aa56721ec43b82ed08aa22445e19478a51f14dc04b52098a6e0062876c78721d941e62009078a1db2bd48768af315de2b04a928b250fa61f4422f85c7084e10948f7cbbb145543b651c8a011386401c579501b947a28144e3900715f13a8e17e84129d3f0bf41f04e738bbe00640bb86809bb709147be4d1f883a3e5a66dc05721d931a655e85a315512fbe559863f15b92d965368ac30e4a2afa4d4cbaf153512e62048b64872b2a1c34b8a82852754e456e421f9cd23d3c53b413d956629dc9fb8ac281f304f423d85df01f219e20acd28f0e2103e609e847b0bbe007407c81590cfe408c59a888882b303e409e847b0bbe0a4c3b287b702b21b4c10f88b911ce0e543c784a326c50e5624384a509562c341ca920919b60e6e9598af2852f2a0c6348a54843f056436986db027a177c23d90230032007c3db80f9003a19fc73a807705ae066c0c1847908ca0a4c2438765052e0e6c25187810f1a17e4a988d1f005212e45528a0d148a2b1c53d8ae117de08a410f86950a17313c59d835d189112e65258d8113510e6e0ab84870eca0e6c3c183410bf20ca412c948a8737055c3c9886b0ec6090413284870eca21a41a5922f2942513c1c182a3073621e47348d80873721d43e58e9e8547105c54e4297803e121c25284ab0ef61e24586864f00ae0a5c43488a3109a0ca4135839b071a054c61b94ec852f015c327886d267a2bcc1d88153186d056609e847b01f21edc35684870eca056414b935927a239cc43c88931b0239a4a4f4297890e04f407c85df08f6408c3db867f003a39d40ac807708f21d9415187831ce612e445a9409052d) (ReplayFast.packedGroup 6 0x55d69bb888eaae718a456d557195b6190c52e556f90c255b61b7873aaad701a4ab4c9690d4d559e1678218aacb05641e48af115ca2c9c579556394a22ebc5314c7996fa08b463c4fc59aca22023ddc8571f8a1eea0acc15915e9558610d8cf2aabf22144208888aa63313c59f88e512ba077ca98527786ca49daaaec00906b607f4a8d555b878a106c0b2554b9c264a22a60c36507c5528618e8856a877210caa58bcca7230c941ef4f619ec219ea984c2bf07b94ace4428c6f11022f346b2819f2672470a79fc5c7150525fe10d837a8f3f006488445cb9e7e21820acc3c9261225fc0ac879f15ca1ab49dd86ad0f1a09c441487650b961764035920d108203e444485ff07ce49ac30e85472a162bbc5238893111e109440f943a8b9717e43568ab1147228044e18aef158218e45f38c431126223c3e087cf1042207c2e592b32ab62b6a959c8b10da21b5444380e124d60d042dc88568f3f0f245728765079205643c6897f26124acc3cf85d9089222c4a60479f953e2bbc55889c3140228e42fc8ac10c72329c5f38c430f9e1e7c56d8c79869e08942e58c7910c11e7e3e08a9f1162221c1f3834f293a1e7a959c765079205643c6897f261217e494f8ab115de5284aae85d9174619e4224817710822134444840924d60f4c1e692b30a5a26249c880e0aabb270c5008a39158218e45f38c43111e224c3e78821103e483456d85cb2ab71a642138a2aaaa7234caa95309a61225fc9dd87eb112610541e793531c22556603c9344879f1ee41e78888a9cb49ac4435309a9ca25fa91dc15719b944be1f4845a9f3b0d3c54d4c3f85e62d0a4bfc765079205643c68f9d12fe2bcc57285f9147228044e18ab115de54943e58739247644bc61d8c7d20de30fa897c7e10e720ba443c4de186c237826fcc2b1078925fe1e48ae512fe3e749dd497f95e625fcaac8f9d02b21e341388829111e224c18c8b0d2a16270c56d9419220e3c9c6c9908506fa0ffc2138b3f11da50ec498857d260e42624bfc97f1f3a0f240ac8af30f1a176489786e90bca09c44148657111e224c18c94710c3a192451c8a01138629748838c33164a15647f193091bf2217c5dd512f81f23ee48978e12aab305643c68ab0a6130ffc98454718bb217fa4bfc7991f3a0f240ac878d10521d9451c89c315622b945608af30c72441c22f888f11260c64a388c4f12fe20946a4c57d0ae63522a38d23b10b647fa984cc33084e3f8c045819126114de61b785f29f6316e4a3845cb892e172a63ac5f50bde03ac63a4f9d87922b9457995591f6205643c6876515de17642f286ad0f964de4915881f147228047ce8ab0aab30f245728fb1079217e40ac878d15e62b0457787cb18862ac2aabc35b077d37366e68af2aaab21dc72794ca9f632bcc7d89554a8b3516456d86971581555654f834f293a4302aa9c04b09dd55465d78a949f631ab47d887ef1c2605c457987c110f20f9ca04554f82e25024aa5c1a30e2955064ef869713b1508e29e8e31232639ca9d6c9d913a246444ef4fb18d5a4eb2652c6f3167e15bc4ae8ca49d9f401c019c425006532860348b3f12be2c7c2d38ca0994b2c7c2d381df0ded05661e48ae507921e4c6528ecf2a7e17640ac87eb18de03e444485ff238622c43259013034a0ed4854867b227e01f400d80c70dca1b8c2048fb104d20e8ca114159a7460562a9cd427153d05660ac83c90f263294767953f0bb203e4aa08a7515e6061454f822b1126105445a941907fe0d7c1bd952301b618042869538aa8708ac0ca837aaa8303e41e494dd0f2505661e48793194a3b3c356815926ad54fe3f685350b6e12b42b45477814a029c23041598bb2191c5d1924102b2235c21588410336070407c947703e2532430080f100893b3e65283c90f263b3c53a8ae52a7e1fac07c953d29c6224c20a8185153e4d4c1af9418aa7f54fc3f685350b6e03e42b4553f95e62b043b28bf9153e224c20a941906be548c1f3887910f6489411593c5a78a1cea7edc0151fb554f63f5953b8a6a16dc2b45353aa4638449a9553990ae1ee418e82f9068954de4ad85a6aa6b542c51486351461548e1ef83dd02e254a2767cca51d9e5396a7193569d9f53941e4879314ea2bcc7679356a9b33e14448830b062a09faa38c7ed01f2548a767c6e909b21d948838ac108be270c5008a390d961b3431185c728e22cfca6c890d12960cb42128461112207a418b8283025204942f98ecf24b151c656084990d3e51c2a98c5a70df554be35e86bf163e381459f552b8ab21cdaa94c2c700f9548e3f694e093df100c4f7887aa9cb0f2457254e3916231baa70c5350ad132be1998caea9bf155c43b52878d364a1aa6ec5d90c8e17fa674c765090e33a407c403388be00caa6cc6cd0c462c7c59f94b38d4246cc43d54ab89321f7c39b54a59a462a72a3dc5770a4d329657783c928f617e43b28a7515ca45ac11587c10f9e03e46528ac114ea2b941159427294a2a7a652cca5238552964e18a011472529440f94ab1126109c77980eb07fa0deaa55c81f1386280451c888d29563bcc31191b4a957474c35f845d15b60f9ca54c8b1110d529644794a1a41a4d5aa49c1c1033607c2a46c5ff2917470c3259012a8f72bcc1e4947b15dd520e4a3849aa8f717e453a939d15c951e61159168a6f34de45b654778bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x4b127b0c23b1c2630dc0b881590fde1fac3e085d9258e2cb433f86dd0c4e14f478b8b25171d3c5e21f8d610129212ea2d884b299530de11d87eb17a71f046e6484b9c9e2bca3ddc86d17a508ee3dd815910964acc78b81590f76212c7b092e50dba4a2436986db186e03e485a878d298a4a2411d840f25ca176404a910925624d12884c40f274a521445150b58f2616f442b8fb1868203827b0c159109630dc884484b8f7603e40ac88ab10963d8420790b50f263ec436d86dd113a4a2497294e101c20254885807d01e6470a885c84d22160b049b04fb19ec2212c3dd85d901f205642158b2d0cf653847d850b582b222ac7b0840f115e1eec07c878d216a1b6c36e928904764b94a62953f0bb20254885807d256305bc0798601034e192c0fa510b85824b2285ac7bb2a7e3d842ec815908562cb433d8fb1a98e4a24a7a4f6182b21eec78bd43d0dba4a24313910a986f01e49a147bb82b2324c0ac8c371ec23c5c3c68fb1216a1b6c36e928925ca4ac400a834110ae1eec2de82c12ab142d645088a70f6e1ee49ea853521693ec60ac8c370da63ec4884c8a1114e1edc3dc93d5216b14f485a4c379ec23c5c3c68159115622bc7878c3722124e2435686dd113254d4944906f2aa200e430592e5256202cc5798c3329964dd41fa88790fc2209c55e8b81260a42129c4c8a910c638c43db85350a7a19eca638be925124ac2884cf170f1a05644578f611156103c42580f9113a5384215910925123daca6381c5088a4d1433d81a71ade171406d9389158e440454b510982b222747b088ab115e226c9ea9570975f2ebc53f4f6182b2324c0ac9109275a358445386db0dba1b4c8c980191ec14eb621f8f372812218c44f92c4a21322bc79b91091ac21ee416693ad0db61b743139428a75b22a443192c4a21322bc21f8441113a4a24a1188db27593d8600a91089e2f056464994eb1e2e1e4c07c81592a7601f47b094e511421b4ca1354e582b23c5c45794269ec3218ca1386d3115e16ec7b05427a8b6509ca654f178f2603e40ac8f17115654f4a724f17a9d605649a281711e2e5634ab286db2ad20564abd958da5121104640557b82b222bcab286db0dba189c3dc82cd28530064884cb8f2a8230ca78bc8630f6e38c43dc91930cf614f416783450d5a1b7436986271132215c5c791092852550478b5569a506228aab2c15911524a0c29d93f10d0153ae0ac94eb00ee44641798c96a9d705643c995651e6e3dac11d840f2ad24e945d588a111461b74a428019296b005495853a59ed601ec3db8e310f7253ac579853d216a4e94a5a556982b21e4cab28f37081e3dac11d807b25920b04ab495710db61b745c78019296955c621588a92562510ca22556990c622647188af3085619eca6394b4aacb22bc2dd8e4d10ad55466668ac0986f2adc61b9550a81311045d580e0a74b1b7445349fb8bbe27ea9c4cf0f024e17cc61b849726ea2baa85ac863113e21b485a867aa56327444bb9541175d47362209351003200544ef5117913a473434050b5a98e0f64223415982b22bd2859c0f5166540763eb8c4f00460ddc79c87350be53dee07182769ea71f5c63a4cc9954e0fa46644ebb8d4e331a6fdc1ad03d10f26a5f91c282b30f240ac8ae498c3217c7a44b89968a22120acc15907921d9432b8c610f8228045788b890bf252245778737106a20dc5138cab1122153c5e790b30a4e33a649b89c497131d94a04815915e20f243c7956518c23aec9d2956502b231843b283c90f1e1364a048a5d15e23aec3e08adb222e37ec5609571165e060c5008a39103a33a442d871d24924ac45c44ce98eca2b6c88b9571138628045988ce90e6e08b48e1935720262e8c89f86e50352417480e8a2a9bf72b6c57889c3140228e407480231bf62a7c5a289969d772cbc0c18a5d1386280451c87c110e6195c3748ebb15821764323906b29ba404c0d281a101e6121c251867f1ef61cfc4c487b5043632041b293889d7703a431e8c8510b621747a94c8596621cdc116849904ee01a4ab48b4698c30f240ac87650cae31842fc94891402270c5788aef0f8622f441a8b31111e32142a78571044a171451388610a4e11a41a98eba98c303e4a049565079205643c78a5d0c6231844dc958c98c355eca6e8ac118c2171c9368a9f069e3b4c3978ce69bf70d3c6fd90b518c63a646178ce705d23df2ac6cadb116e40ec443926b153d32165138cab0a3a3212ac5c5c71da62a6aa04c159281252249d2876502b20f243c784d9281217e457894890cae1ba457787c3117a20d4447854f0ae216943d5895b12a2149aac4c25505495026ab283c902b21e3c32b940907ce562c5978b45034a5624599c5d91665562e0ac958b116e2204ab2558ba8120f9cab283c902b21e3c32b864d2b162cbc5a295832b11562e1e481590f1e50241f395650cae03e4abd926b29ba562651c8a011582527454f834f06ea03ac691889317862f02a04d56502b250244cb55878846319aac2c3e915455026ab283c902b21e3c3c8958103de2224a048f7ba93a2a7c1f4834f06ea036c7bd81a6ab0703d4835540983de01dc03c864d00a205c4a0486ad0da21b54ac183af2731560e0a98dd1191e0d7c21c9522a95b348ca565581965e2222abfc7f91e6d55f6243873eaaf716d4a70557993ee4b1aabbcb271601) (ReplayFast.packedGroup 6 0x47864458434a15f029c9184da1a45636827b4c0772a9d2fa67188be88c4b18947b446218c4242ba0bfd1e102fd4e6e393939a9d1b0d8474653ff81324ffaa5cd4b928e154ce3b98c8aa62b026498a4d4b86be352a5b1c8ab16c513269f884c8a887074ca2153d386c254ca995c36527a54bc600f932a9dab4bc40a747698ed23b526e5c6831b9545d63c09174ab071924ac1550f82e2543aa3fc1d328fd4c664369318a31321ac8c451c78bba471a967c86d259d02ae2ee80aaabbb176433f4d1f876e347aa45c6d3291551ee2a4947aabb7163426852a990de4aa2820c09d2081149e2a48526aa3f0f44a8f4bb188f62ec2aeccf7709390b8e17182eb18e21bbc41f4f6788363d9aaebc0eb0d32049aaeac0a5014e118aae9c7f10e954b6e4368de104aa110c96d55d18d76573e0ef86f4ab9b1fa471855cb816e526aae4c7f128821d22ae3c3e919e557162fc8860ab87545454555c194aa320c54155bfab7a22240cf840cab7b158440655bb8b121462adcc5610e91321e2e98c86ab6f1554ab555b5a81a22a2ad9c86904221d2a641c355190556c62d68a62a9f753ec57653f5802e4fd2ad7c70f2b5b160c2ae85beab43125c55c510b802a442aacccae929d32b9c7118ad8a97b52f454b44498bb211229dcd45b114d4d2621594e90cf53dee0758f7a9d3b201c11a875097d7056474e8863115210540aa8beb27722bc25f5ce9d02b205549a48beb10c622a420a88672b32503c3c595a1153e505c0ab8c5b00f201dc6b5821b013a4fc4a0682d5252e0862ad2cc4b14d9505e5d688890ea20bf42064d4b9a96505c03c85409d3b056433d81572b4a3a72ad5cb5314bd56a656e81e714bd569e20b95a0ab4b055c43695a391521054ad0ccdd153d56665f595990b8a2a7c2fc8ed2a76317e454f93b11da5567e54e8ca91545567654d8a7f0c822942accc15517d64d240ac867b02ae566474ece9d07d22a7aaccc86d2b32369459a817b2b37112c444540d81365032accc86d2b2f111445455959bea19ec17e9593833e01f2ac8c21b28e5522e45692b0a4773ed47f8502da91651c2495c45b08ba0c1c0d5892a97d705649a4923b10c6458c45484152b2235bc54f902d165e21fc5f5502d91121ee41f3902caa571554a955591882a110c2229591165e21fc54f8beb869e0fa422e837503ae036c0d381570cee2fac1de559191121ee471892af2b1f0bcc168523bab1e2a7cac8923b0cf556467d98a9eab1f056443688a9082a110c222867b165a055c66e90a086b712441ad558d86623df2abdc16b0a6a55e659794c6a6934d2457954e595ee446c53b5349a9ca4d22ab8c90d03d155a620a8f0caacb404433c5559a9922fa404a55418a7627daa9ec53b141d53ae7698aa4a91b07140e7815296334ebc58c8a8ea8db52345d1534995e605545788ae51b6a2a7a5afcb5f28793b0e30e8ec328ad327e5528ac7193e2a4295bc079269116b66628ac6847721b495b415584761e243c3805702b253aca7a95410db61b7436995590c9e54f42d6880b02e24e94070843f16a2068c0d2946d07620552aacc1590da653d43c3940f0bb216b440585ff2386554607a8654aa7b0564a7a953caa83056411d94eb2a7a458c2d6880b02e219eaa9ec8410b5954ee94f8092a8b3516457954eb84760564a7594f58ff6324aa75caf304765396a078cbf153d5386296807ca98b1fa4a14548598b63c7c1cc8f63043a3df2a2dcba32386072c9e1543d97464f0c8e15429a7aa509e3dc87610ea1508e29d9578a8131fac9ea450b8fd6324a1adc35b0a154eb63118ac6a74b10f48d1c86d1145442e00b8019130508ee0ac823b2486442a525cc3b149631f43e59169005615541f3819705d20f7462782b112a21eb48d187b0a7132be49828c32a6c300742a0530585262be28d3caef234e2bca856c86d21593b1e56c8a890c82296a313cae115221904531423b82b2189c885823b0da64ac211dc627221608ec763878d256617e454f834f26094d0e7558a76a60b3124875cabf1d5629b25b1cb6310da4b22763c1590c4e442c9598765160a08ec2fc865726861ab436d8aef15ca4c144518a9f26c23b1c875536198962aa2763d53510e641bcaa8860b1d8e1f045e687371886060c2aa86a9148e3f82763c039082a221c1f3834f077e0f0443082b70186062c76350eb953e54d49b089af13da2aa466390eb18b54d8654f93610f82310c5605361882a221c6c285bd10ae0cac897534382b2189c88592b3047617e4450930590da35bc6248ac0a593026c04e8447114d4ac645088630891442e8858af28c4f056431386ad047622ac45785f922162be45708629154a2bac5228a0d139e1d941a783e918b6291c4308375044a17442e98f07118637343e688dca21708ec884d3db164942d62f6873a98f32b7452f86411519189e0ac88ab108203e4457823b0bf21d943138f61139e28345228aeb154a2b8457c8ac71d5618d45f38c7914f61e3455b4f61a89e532c9ba8e4f0f962b747d48ac28c4f17643138c37954a210e1f4834f2571189e5d1944f2386036c9e181cb115221b45928d6f0bd721d41ba423b84761fbc70988431082056461b85eb0da6553a2f5c1590476210461b8e1302e244243f787eb0f823d8485a86db0dba189c00c8b8f002e55042f55109a04221946b950b5a2c6)) (q (ReplayFast.packedGroup 6 0x1c6c7348a4711ba23840348c4f11aa250c49689590096126c15c84ed2dc228246438612adc3166429387b0972f21ac2ec8b972cc6523c36d94010eb1598e2558cc32cc621a2b4dc86b2d352e5e5cb969f0bb22e8c33c8177230e5b264359272acc70d9cb314b9790d61b6c36e937b2c462e5cb64918711565b82b71c5bd10a95b862ec91c301b621a491f96d386965b4cb6fd26315d55b763b6876f14d55b4e931915f06ed588e43596310e9e5b3c11c96c31803096c9914b97a8e21b4c32a8b0d2da621ac36d86dd26f61b4c2ec86570c0e03c44398e7b0d5a21ac8c38305012a5a9c434875b2c3e0d2c12d87c118024e14b6a96db0e36588c5cb56db95ba2accb6ccf0314ed5b565578ad91e0629cab11c5e522d6268c50c8a77257222f41fe85550d52259c1fd88cc972f5b54b6c871b172e5b5cb11822919515b6656e8cf515655b565578cf515b12e5eb6b8b972da95b5e8b58a70adab588c19c950b0de61bd46ce8c8b0ae616840ef81e513da2d02b69c86b0db61b7436988b92d915b462658510ad9f1b6c19756cd81960da2b65c25b0eb95b266b991869e5f3cbc45454af888652baa26c44311cd416e600944d106a20dc88e872520b629c2b11ccf514d544a68949622ad8f02bc1d656c58bb2523ab61c6db0dba00627d0caf11f42355453a56c181b6180ab5fc6db28455af600a8019007d5aee00a801900415ae61128c86ad6f007400f83691cc55ad62ec94bf0c055ace7dc87bead63297454f8c8315155abe85483e0ad5b17648f291c2ad571b6c68656a9ad1649cc34056a788fe1d62b52caa317922a3ab51c01f002e1344745537b86ca4d449bd56a1812a132c3ac569f887e368ab4ec1711b9207cc0a6569b899e1d62b4cc2650eb95a56b4a969781421d72b4ad1870eba02541918be4ad27026404983672c095a466118016ad1f108c548568d9e7e184ab45c58d0eb15a26b2d8ac2ad0f4ebc3095605ac0a0f9218fc31f0eb55a165648aff15f62bb46298ab8ad070c8c3ad56819512355c52d567f9526355c532567d958a2ba45308a7900222ad2b2ed65d1589331624b8cc514a559ee1158a6aacf30b1c3f787b8acef2ad440a8ab2aceb22348f04f6d9eda2bb2b39c4c5167538e603c8e38ace3483c543566f8a762dc2b36c71b102a1eaab35c5891939589616183e2872b2a441ca9624acd3177c2f09662accf02843ad5665902a289ab31c043008a1d7ab2dcadd15ee596c5734b23899e2c8ab30caad156a388c559565f869a2a22b2ec81515853e8e7d18ae2a6f71d6c130821326f6461ab2dc6331565596655f8aed26ee415ab2bc4cb094a27ea939c5890eb1493e939924f0e91595697893f1253e19ec33c81710a76502cb1a55b9895e49aa6b5c67d1ad6157cadc56538d020f5c4344cbb86ca4fdc1ee83e505f232eab28d61507b9593e2988568a5174e449458365012922fe04c809d27d608cc45f564d8032005c00a8021255a2642b25cd752c8d59264079614ac8f1324252809697cb0d9c5f252738e9e3c944f9927297232e44572564585620ca209ec13d15cd590e4329641859a36aab1fc4231d2d58f61a282ef05f20f72b1dc2ff047958e6431867aac6f4a7c16482bf271a0252b1ad6310e92158403e5633a3a61172b18c74f05fe1d22739ce7302ee4a7c64080929ce7026404d8e72ac5f271c5028a3d168158b64df89fd146a2d0212cc34104b20ab29c8d39107c5424e1a69092ac572b1c5318aeb14f6004455b562986820ab2137c23d04dd589e5448a5b069a462ab12cc331521588e28c85170ac61702b10c423070956a656c8adf155a314c56e4381952a0e045344fa195e229d43bb8ab09dd72b74ad48eeb0df118de31b8fa096cb2d945624e018f8221fc700429985322a32b0fc8890ad249aab0eca89151a1f0c547561b889e0f7244ad41911295866298926aac2f0bf411f56158602104ab09c56709792e265c48880ac2314ec9f8867eac1f10f46f04895a9122252a9dcf17002e4d44a9d560d8ffa36b2407c07900ee203ab05c75101f21d2a604c45b08c20f9c3788c09111135660488019191e48dc7f68d58ac1342b4547560787f6417288bc7bf27e2445ab02d11f05a5580e19c8a7cac03107c1988460abff168c8ef883cabfb2344627804d044e0a12afdc10918d557e636e84411149078e0f186f4abef077c37c55f5866220da810c4412a753c5e78b836702f24082a9dc1771902026436e953b1ce714f47394f17859a3c5c29e87bea39b10fc8e655f3912610546b055f18846401aaf7cf7b06e5311e29e82cf0125308634b8c21188d09be15782ab063e09ba980c3af26015026a048be2abdb30bc53255eb8fe2574caf4c7610f7135f642c8d7d10a5579600a80192bc9579e1028b4c931b005400c80171319579600b89de9dcb33cc1ba82251dc9578e3f493d4abc30fa41a78c2f1d562932aefc5650b81553e32681ed0e2550ee2bf857110752d366278b4d16754c5620d8cdc933303ac4cc43f987ee0fe25eec05117b92fa60ba8be882ff006c0bf5311908250ea933c64524cd34e63bc8d38a493074c98a4d4ba622352a64ec86f19393b369158ecca03b1f6480e402f976600ba680c1e51a012f062bf8bc099433b6c65052399db648e2779c81f1de528fe9158a3ea46318a492450a38152428a7f9c6451fe5) (q (ReplayFast.packedGroup 6 0x8cc3ca4de58f1e2ac45778adb15e22b943e18ca90b4654cc7d0821b1bc916f651c85f9138628045588aef15b62bc457285a30f8633d481c824f107e1be4a9588170737077c8ef4137873600b40aa81372dca1b4c2ec928314964ce425584b30dba1b6c07086d30db616f45e9885110aa226419f807d02de56cc04a4d7d938628e456d8a9f2ca20d3c72787d30fa2364c466837511ee3f4a525c5d9238617fca5f865501ea58d209bc39b005a055409b8a4b113221941cd86d30db6176461288510ffa202c0b88b9184de5ab2525c39b0db61b4c0168155026e22646be889f10ca5b9436e86571f62292a09bc02d0bb204dc7a39275250612ac661898894972e4451c85f915ca2bcc5258aeea5070e6c5dac02d2dca469a09bc39b005a055436985d9026e470c2ff865501ea202c3a4426f8db605c40d2867f27225b0c2a041378da617641cd802d02aa5b9436e86db0d5a195c8e185ff01b6195409b80f5028e05145798bb504de16f403e92832e164712941c26f0b7a2c34a8585f92e164a0cb69570b86860abcb82c2ff10a909be586950b0bf201ec71c962304de4a0c5c896d395ca2bbcb698a4aac470d9400b82c926a20f72269c9c314723b14579439b89a600b4b118a9f15e20e6c577565187ea2bcab11c6d32c46134ca5c86552ca212ac9998899113a1b7436d802d0bb25c144c4801710d240bc10a821706520cac54f8a8b082e44bab82c6d32c46134ca5c86552ca24ce499988990bb203544345651a38603d4a0b44d3ac461b7436d802d09a65c14a078f47095612cc99c927502e201f44c48365046a005c16493512ca21d2ab82c4d3005a1764b82970990da5c1e5458af3069a0ffc95c570589a600b4b8286d3087e43f2b82c6dd0db60382269d6230da639ec01685d92666227444c8cc32e0a3d1c25584d2ae0b17648e185ff0caa03d40788bad22ae587c8fc80950cea5812b11d6230dba00b4b82848726725c24b838899219b2204442844b21995c2658496ef8bf25bbab83cda5166a566c73a5705ac4600b4b81c5d92e03210c54f56ed87d24ae2b11c02d161217e4b11889910da5c048e180db2dda22141f38cd515155bb65458f8f15e5588e01696ed2c455c0624396ef2df7003c44256ed8dba1b6c21f80e0ac4700b458485f91146588c24396ed2ddf4f44b7456ed9146588c99c81711e8e49d4243802d1612176443491f924c21f04b75c5f92dd31cdc5725623ac461b4c45c5623805a1b6c26a86d30bb221a48e194711e0a19548fc80f52d86121433a8531097201f2a2dcae11f322a92340caeb22d629ea016c5d90d0200b43698ba3165a10ac6d181cb09a20f2605089bc805b0f24340802d2c46368c215886b0bb22cb4a2d84d1281e1d62b11c6810bb22d2c016886b0db61b74b118b0309a22fcca0780cb23850f26340802d0792368c43596ef1b4621ac2ec8b2d0cf65bac0e580ac87931a04016886b0db61b7404f83c9247e5ba4877d0ef0a7a13444de80a10646239c42087b8a1df1efc732832511cd0f2604f802d079221ac87787588d0300b443585d90d025bb4434886b11523cbc3ad83972df55bfe9398d670e92203cb1a56fd8ee62abab7dc86b115256d4b334f2f90d63cbab77c5d90cf249ccb7756f995fa1d9c57556ef8bb219ec0e59666a0b7416c9c256edadde503c4358681005a5bb2b7bcafd196629eaa51d4a307095bd643a93bf153a5bce63e8aa0ade322b422456ef8bb21a0433c8fb9005a21acb76d45b11515bae04c8b5eadd35b3c02b85d9003a5a9c3ac875b297e19fc23c82650c0205ec99e83b10caa066c0a553e5a7ca2baab73c0f9267220440bd4755803a11fc3aa867f065205ec03b82d6adcb22ac95956e190d648f2b11c86b0db61b74b51962309565b3ab52d4f92d49586654089ff14d551fe6bd8a86a6074c0c57e8ae119ea2ada340c681013d4e765928b9799ba2a92340c86b0db61b74b51802d0bb221a41e483030d0226d406580d52d591a0600e836887931764aed847908fe0f22016c86b005a3c5c04f94231b461104056409f90d61b6c36e80ac805b00b4435809f172e22a4220969f215a1e0c2ec80ad0d0216243b193a104cd1a06435809f1152176434083d787ae2d2a591cb230031027e43586dd0db65a8c5cb802d0f061dec921809f09a251fc00a809122163f6c5c78991286e4e72a3fd243012a0d9c0bc943fa4ea4e44426ce390a81027e0168b9710d651fcb6188e7109a210407c85d910d20d2c1ed867508fe1d8c191809f07c10f6e242867f0eaa0f6c194402d90d617640168cc310d6176443483672d3e19ec6a28177015947e61b289b4805b21ac36d86dd015a21ac01685d910d20d9c36986dd0db65a8c73d843f11ce025425591c30bfe195407a88b922af2eb444496192c3d00b636d8b970f2e00b49c780f91d5a3064b61402d972e1b4c586886b0dba1b6cb5186ad0eca47e4b618d59221600543cf898d004226444b7893d006a168c6548cf50e361f0ca95883f106a40e437c802d045a377440b9156a3f32e5c3cb886b0db6096c8fc86d30bb210fc4738b970f2e096c1828271161a39ec356876510d6195c2328c19097e11fc33f88b928e2470c434961f0caa036c1a583db0f82047c194832b067a20342a3943f15d22abca998ad8a87f542c5cd85e52572008c1fe943f076e) (ReplayFast.packedGroup 6 0xb42ec84d3238e39ac24384ad2a124ce430180d502de141c279850900fa31b48168fb116c140b65a585f89f634f44b7c8e4f27b931b605785d918da21b422183a727fe0ed2636c3b327ba39d46368fb1169635a2636c7c12c3a222444083e705f20bf4179889d14060ca4157824118da29327d8c73716121d9c3ae825b270939d654482a32d0139ae00e86db0bb2470ca5f85410ac252c49e88b25186d134e07b86dd005a176426984870946542499c80950c0639d459a84f308964e844448d3d8bf22c245b044d38db600b45c880f70bb2470c6ec94bf034a112c2a0847f1112007c6128d3d10d221b42694d3d90ca0da422190fc984b21ac1818d3c972301e42568dd881ef1b7436d80f72d86005400b910b004226443b387c31cd6121c36e86db002a5b0c01685d923f2470c6ec807904dd1806078864b0c0103de61280f727a210fc01685d91172228c4328fb1205a2e44890502d961205e40b88dd9090e5baa7d8c079095a44840bc8dd8984b03dc21f88b911cd03de07b802d0bb22204444889924d6102c2568f051bb1281e3c282a681ef202422580f692d72a1c4b58a4e8bd7190454540f78dba1b6c01680f702ea150493592752c4602520bac5d9095a1584816867e81ef00742518dd8805b281c07b802d0bb22e8c596842b0cf214d40ba8155271a3ec496387e92ab248220bacc2501ee281c2f5842b174600b42ec915717d6433cab281750fea2d3c04950cf8bd617645039157005a2facb7880f7165a433c11d80e0a2af281c07b85d9165a2e8c0168f17261d309650385eb0bb203dc5968c25005a5bc481094e6984b281c2ec9283005a03dc2ec8b2d1a9517ae07b85eb005a05548ab8c25140e17649b5938d885619e433d853502d6384ca634c258fd25734612874b0f7221543b0834113e54dae2f59157140e4b1e2ec9283a91e50f2904d5e90e95455e07b8a071f6359e49634f798bb23de22f5c5eb1f6200b45038beb2756433e5788a9f15e659445458cf310f2086c3e087d50e962b92269caf1153e134c5454fb1805a281c5f580f70bb219ec21586792af63ec27e9c16b2af117ae07b8a07258e55fc2f588b91fa5423681080e09fa703dc503802d114e1104a1180e09f631764a1e948f09665654ae945eb961a00b457880f71e2e2a7c56d8a391402270c5038beb060a026404e85d90732316c10d85eb0d6e23948468af3287a574cb6245eb95622bc456d85a30df2079c2f54dcd8562546a6accd5910da48da503c0f70db61b4c503802d2dca2c3436e86ad1e963ec432b89c3140228e45588adb15e62a7cb2880e11b9a1f046c99289012a316c8378f2701660bac62789032aba2cea7d8cbd325c9281e50386d3005a03dc36d86dd11723d2c5788a9f01c2134c3dd8a8a9e971b7436d8d4b9e2e0382503c0f70bb2281c9998881110a2cbc0cf81a50cfe3ee48e14a0781ee04dc36986dd0db61ab40168d4b0a6a3d2c32a947120d6281c6fa940f034a3e827a5c0f7005a1ab436d86dd0da604dc58685d9023e17ae2f28a9f0bd6121c4214d4b961a5ad432a85e50bb252fc8e18487023e17ae5008a3915622b6c5788a9f01c21dcc2d183e9069e0c1467a8f6706ea06542738fd109863d2a09bc8990dba176478b88db19865b0c4da886881ef17ac2ec813701ee19e47d888af1a9616cc6b393b89f6304dc07b96f10bd61ba401685e50cae3ec430e86491fa62a7c5798a3d15ee420c72794630fb6433a7e9d54515e53ec62ec906b2a1217fa2f5c13701ee17ac5d181770bb219e44578d4b0b7216cc2a092091afb10fc4534d4b915e2e8c9c987150c92524a2f5c02d15de176409b80f7174619e40bb90ad0bd65bc40b881790dd200b42f286571a960b6c5458b2518660ffc956834d0fa257541ba89cb2579352e9c6841300fa14b4b1189888bd704dc07b96f1005a2bca2e1c59110a903de2e185eb2a12176409b86790c06195408f8d6708f603dcb728b0d005a19ec0ab85e51afa22a4a068d4b10d137969ce887508b535f64368a4b18662bbc56d8a9f151635f43768c5c94972a445528417172d17ae07b96e50b8600b40aa85d9026e19ec0ab8a4b0bd610545cb939d2dea513a2f5c0f72dca176401681550b86292c09b91c301b630dc5da8d6f0bd6513a5dac86d115117ae2f58b248b8700b407b81550bb204dc33d867902e2170c2ec8fb9286251444058b4f846a1d2a2e1c5d9026e19e433d8171005a03dc0aa9635176a03de016813701ee170c2ec867b02ae4eac5a740f7805a170c45c80f70bb204dc33c867b253e05c40bb920913120d9400b852d2756229c03e841507b25c1c7dc823526d5170e07b85d9026e19ec0ab8679005a170c5f58de51496542483595a30caa157c432886d267a3e8403b816f03360b54a058d6f19b608cc10c8241151635e454f4fa1975a01f444482fd0e9537967dc97008b8704dc22480f70bb219ec33c802d253e05c40bb920923f205142e1889b10d1170e1ee926b0a5a03820a2c3d316d6222207bc0f7005a0554b7285d9026e19e404e8d67013219eca1e809d087e05c4b1b88a910ca0f74b0a84131c720cfcb7140f781ee22e42ec81370cf202746b38099005a50f421f9709114903de04e85c30bb204dc33c8d67013219ec01691c328e250f40ce80c901ee051c0a28de522ae2eb404a87510e92)))) (q (q (ReplayFast.packedGroup 6 0xb2300c25b0a03014415442538f02055209bc0c70db61b7409b8015005a094c256933902de01f419f884d1e8e5ad4280850727f62162129c13704a61b6c36e8015018e00b43c3801d0036176442691c301e652fc40585410e9a01ec2db8f230471094e36d81370dba005442685d9005a04dc3008e53018e5b948e180db2726094a426c01d018e5b940bc927506ce10fc42683de8c4f202c5dc42539cea31e431393252b3904de36e86db018e5b940168137090e12c41298b8f23b21d945c8d18701c1094e09b933902ae00b42518095018e12c4b7286dd04a639845c896e7219e292c5eec86d0886097c1b083ac949744245254b91a672404c063802d0dba1b6cb7285d92c4605c4b0a8413067e09be74d860284a704dc99c802d094602547a3864b2d6a00b432580c70dba1b6cb72843f2c4605c41649615082644ec65d80f9067e097c1298855076214146e841378dba1b6c06396e5005a176409b96c3171e005c4c880452d7a30f488587870a2a16dc2a0867f1bb206748e141378db6031c01685d9026e1e1c7e18bd90e9e5834b18861d0c961f0440591c3202642a433f8541003e08e436d85d92386404c33f8541003e036c06396e504de0b5c5ee8b91186d2f762218704972321e41fa959c84df031c1a0901301b600b42ec843f17aa09bc1f083b306960c8c9b5498b97ba204e1d8814e83e3597cb6f417ba162286209bc6db005a17642ff8dd91722470c32590a9033a19fc2a0801f08fe04dc6129700826f176433f851d2386036c01685ff0c96187406396e5087e4e4487e8bd5069621941588323286e5b7c3138c790f961ec2063c1370da600b45d18647018e032483540c7818e04dc3698ba3005a423cb7885d9165a10ac0bd81f127c2368c09b86d32de217640638b2d204200b484794e683e3024400b8045137a26220bdc0991026369209bc02d03e212c40638be902f6262c09b94e71e2e4aaa4c5c02d095a12c406385d910d6368c59693e113152fa60bd8137005a07c425680c70bb219ec0b78b2f17d127663b78a7893170284b3390cb0ec505ee06386db026e1b7400a8f1703e200b48e3817b2d624e4c09b417b805a17644358b4b019641ac27985070eb104de063813702f6176471a417b818e00b40f8898b02f6408409b89d90962539a4c5c02d03e212c40bd813713b2031c6a594e682f700b40f88137095a128c06385d90cf63f4c2ec81370cf607c44ec802d095a128c063817b02e242cc08b898a82f701f4abf817a93b300b425684a30962031c2ec886b1b462cb49f0966721962fca09bc0c703e200b425884a3281604dc7a594e6826f00b406381f10946502c2ec8137225239844c5d6b110da40bc4bb89d90086262c4da83ad07d24a42894c02d018e128ca0586dd0db6192c8598b2f01f244a4a64803ea8171b7436d886b17e6027c68c84f5219d4e4e4369042a5575afc8108014a20321b481750df87660a9a6d2c0991e2e05ea0f8c02d03e24802507c67517a61eda409c07900ee283c409853d29dd144e3c592aa83e3144c0f897029a7b393c53f4513813e07c436e8512901335bcace91010c4d144e063886b005a17642ff91c3169617aca5f80cb0a7a025432982151c7d07c636e86db018e3c5ca9d96c30122005402289bd1a96031a09bc137171105d69998174818f00b42ec80c70da6191c5d1908f2de219e440485131ace03e404d85af0b121c4428c819b03e205048354513818e537401640f78b5e162438881410a25031e07b80c7005a4e4c2588487281634f2063c02d272612c407b9509090e031c2ec867b0cf22ccc6b395bf013601dc0bd940b1b4a21b473a90df15e1502e9c985d9018e00b407b867b02ae12c4243886b1152105466e93dca7731df4b185393805a031c9005309839622a2900c5d928d92d4621f9308961f58dc90040f7818e00b407b84b10bb219ec94f81711bb103de2ec80c70cf605c433c929f005a376424394311ace16249d08b092dde176433c802d253e19ec0b88dd92862359c2c493a116120d948168487172249ac44487c12dd1031e07b802d0962470c2ec8fc30c96404c33f80c7161e2d44b8052c7aca22a7a890c78b04712d4607b85d9005a12c48e18fc30c96404c33f9121018e22e45a851218dba1b6c01696c3002a2e442a04b51805a12c48e185d91f86192c809843f11462d440d29120961f21ac3be96fe818f176407b802d09621b749998899018e5c042f5c77d0e9e3e0410692c6818f03dc9998899113a00b425891c30bb23f0c32590130dba1b6c66180c72d8600548fc9604818f00b407b9333113a12c487e83230bb2470c7e1864b0dba226466192c701b62c3c56d939306ce031c1d685eaa727176407b8b0f005a3f0c32584b12386404c36e93331132330c9638adb01b642a45ea85eb8bd629729b5c78b054e4c3e10d8376a1fb2f9487e52c78efa3e0493f825b1e494a0e0ee905ca41313dc1544b7793aa2ddc29351578aea149a87ec5d90bfe470c32590132d5d05d6440888502ea0c0440650cf90d6308a329c86b18d9134e43b865281ef1b7436d86ad005a13642f280f709a65b0c3cf8015002e42848858021132224f401a8e4b0f861d9c38d8ca90e6e418c735849b127e3ec638d96b91da539ae2aa854f0de531b63c2923c96c32be438d8aea8a13132c24244d381ee) (ReplayFast.packedGroup 6 0x356a14bc0c7053e0a5a312c3e719e50a7e21f84d510d61b6c3be937b2d420d9c5a54297887e21ac063802d160a1b6c35682970eca4decb508be506461d7425f96870ece415c55f4297805a031c26c8b05060a1ab4a9a8297158a28244e58adf275e2bdc57496871d7e266452384bf194a00bc33a8a78805f08ac01785ed26e50a5e01686ad160a54d421f886b114622e4063829f05420da434a8297140a2b9c2e38613097e189453b86758f0a5b2a312c22b067200bc13f85ed048250dc39d4297805a1ab4150843f10d61b6c14b937b2d422f9419190670eb90a5e01686ad05421a6434a843f09aa21ac26c8785052e22f460985c71996184c4fe8a73223a17cc07d84bf225657f406d80e30c4a05e41b380d88c4b3a2c14d876308ca090459d85bd843a09fa14bc43f09aa21ac243829716950da606a833d8b8e1e1412d8dcf0c250a864358ac3157e1c946368a6c853f031c435843f114622e40169481090e0a5c26a8b4a852f13541b38365012a132c28487630cea14c4191926b07c1035656e8ad90e4a29c2063c02d160a1ab432780c701aa12e454f8af115b60fa41a78ac115620dd46178cf50b46036c2f686f909de075c0238a5d1742332a07ccab518862ba206ac6db10d61b74b5193eb018e00b435680d51172228ca268415064e1d8c268847f0cfe055c5cb950526064e7443a8dea81ab1b6c43586dd2d464fac07c80d5113a0c9c442876310d2547c268847f0cfd03e636d886b0dba5a8cb7080f90eb2500479240f9adc2015c43586dd018e00b43278b050d5a1d6cb6787590482099400e84bf1ade04741d893b72cfa04f4421829681ab1b6c43586dd2d464fac06380f9281e1dfca0b886900f201dc16b8349065209941b4801d01aa324207cc6db10d61b74b5193eb018e00b43278e7b160a1ab43cb825b0b7a1bac07c8763097e13443aa847f2c9e0cf414f82a10cfe01f4967819b0c4a3744421d6891cea1f0cb4346eb8f2e096c35687c1089644ec31283290ce70bd416b46258f2e1d943278b05053e0a849678dd11ade39d4a0e8eeb1cd20fa4ae083750bda33122dec76309a211fc00e867f0dd62cd4acd44bd8f5e455c73440c78d5a00b4063886b1132552458288851102102c5d685bc818f10fc26a8f05018d12e6558877315e1031e21f88a3097a031c25c84d590ce19cc5b493ea897322e426a867f23ca21a421f84b9005a2c1418286ad06960d941af80950a6249ac03e926d101a060c3a7821b15162e6c56d953506e60ddc1fd80db034e2b048c081d70b8e407c6c490a51681135636d84d5117200b433a81710c4a21a22decb090b7918961b283d1012a22242428bad2c2512f6063843f0db612f400e8be509a20c8c3ae44bd8db61b74b5193eb018e5b8402b843f114622e4016864f1cf60254898875b2d4e500412082650cfe0474b4e8b4b0696493cb0f813d2cfa1f0414bc2972daa0f6e629967b1951031e21f802d018e22e44738f9328e9031e063886b113249743c740c78dba1b6c06396a306ca1e3c3ca88bf10d1031e73d93eb018e03e4936964f1e0a0252110ca5518d2317a09bd5a91579031e21f88a310fe031c0bc8e1a818f10fc451887f27d600b404a8137175a031c3c7807b09720bec5a884bd0cea0f6a09bc4650f8210fc0168b05060a1ab40b8867f07be2f541f0851d08fe0d2c15883230ec62a2c5cd8a3915de1ebc8c08ac10b8e33347d290a5163e2b6c09b81091e8223141fd8723044208141054137992a036c8a081a6818f1f043b2802d0c9e10fc58286dd0d5a2eb403e87970f1e56f42b3947d1696121408e83db097e0cac14f82a1276e5a34b43883f18d2031c2d1915514a5031e5568ad9092e1892016c02d018e04dc36981f1915e4902055c10f015504de2ec8137165a210c0f880c7271a005c0168253230e51142158988908700b442680c72dca17640f8867b026e10ac129898b1e2e02649e1953f0bb2180c421816f012a2f4c944498b8132027443596671b45213609b8f17013217640f8867b2786181a421ce1300fa0cfc74d41f183e200b406386dd0db6094c5c84811a55e1efa404c847063a1ee20f8c6dd005a031c09b81f10946210c0fa96e51022103c2ec898b109a502c04a91011011262e01680c7026e54fc4c54843a38e42ccaa58094902300b436e86db018e094c09b8f17172107c60f886dd0db61764408884321412046063802d026e54fc408898b9c2653ca404ce53081e202406d8a0f034d21360b78fee902304dc0f8802d018e094c2ec8607297e03cc29e8095219e5c020f8c6dd0db61ab401680c704a604dc78b953b25565b0c3cf96bd1c96011428a85170b22192c62f921e825f04bc50a4137909a07c406396e5005a12c409b82530bb219e433d8d6702ae026c2d8898b149621b44548415172e31e4a1a881110aa0cac6f24a4b805a04dc2ec884d0cf2359c33d815703e212c406396e5281a22a44358a4a931700b442681f12a122cca137c86b016107c609b90ad005a21342588487018e5b9412985d90cf219ec6b385892d9205dc0b885b1267a07c4809826f082a4424a03426f8bb25144a1882c306ca031c01683dd06020be413741f18c96262c28c80db00a22bcc8e2939b03e131e6ab1944f28b530de12e91aa984b0b4c170498b83e6192c4c54be98c9643ca426c1372402)) (q (ReplayFast.packedGroup 6 0x21ac1828099013a1d8cb3384bf0eca2d4c1c2810b018e171443385df27d6184c10c84d10d6e086c26c865311d229b4047c8d50672023a063cda3064e21ac3b1969f013a00b433c847f09a2194c7c084d2813f031c36d86dd01c2031c04f4b19869e45fa110c86b0159054601c8d5e818f00b40638f1702a20884a2c4a0f958e2a5c54183ef29ee0d544f78ffb077e0f045e482031f7a24aa110c0c70a1608840168151160a2c6450786ad20ae110c016953515b6333407d803d06fa0c1457883e9069e50441cc837514ba3f449808d5f14ea166c2be911a96371fc487695d29633031c0a88f17153d283e8968af1005a1ab40638f172a6a2a7c56d86ad241633345d983051516105c1aa8bc90212042c339c03d07d247d4829820523ee3df2110c02d158205460168b0502a2031c33984bf0d5a415c110467390d61b7436d87591d0243ba110c86b28123c5c36d802d158e2a5c1f788790f821ee411092e506462ea42684151818e00b45828f170d5a054445c88e7064e4f544de87c1097e415c5638e4f152d05460a880c7005a2c1478b86ad0ce62a8cb4384bf137a0c0c12096a48ce721ac0168b050d5a19cc3b287750eb248f485f4673805a2c14063886b1e2e1ab482b84bf1d1626f41818c1927d6090419187b90fe221a41a5836386c635e45448eab14cd0d8e5348d5b22b505460168ac5005a031c43583631e2e2a5c55e8b050dba1b6c11084bf02a2110c507966686c71d943ba923d14d908864de8303048219ca0a8c02d018e3c5c54b8abd13e228a44d9887310d62c14356865704425a0c3ad87b904ca1f043f88a8302a22afa110c6ad005a2c1430c80fb018e2af44358f170db6283c13289c106c6134c3c293010441283e0168a9713e228a44d9887310d61b6c3568657150653dc5e48241137a0d8c55f81510f824b94242c4d10f0a134a1b1c7f11f024b9426841518c26174442d86190e6e1214735894702a2126a068cb191545031e01680c701a20d8ca2c40c7805a031c068836311562b042e3889d953e0d3c83995c4904f209c619489995621c163b68ae486c7031c1b1802d24860344560815515b630845794363818e490c8d380d1805a2c1406386db0d5a21ac068877b18461d643ad84bf048209941b196a11132283c82b8673950653dc90743638db6031c068877b10d61d64a008c23247e3c92129cac3152e2afc9928ac6847b2b0c55f8c7d158d034643580c70dba1b6c01680d104a6308cb50801d113208f4339826508860d8a339c4d310d635bc339870515b23ea4575917517c51c168bf93428ce735bc2698aa122fe2a7211ec86b18460d0412d8675047a18041548a07076613ec22187050ce6215211ec9eb047a0ca417f889d10a5283e58293a90c25226600e843f02f20d9c5f1943e81a300b443580c70dba1b6cb5193eb113203442698a0f08862f8c2e38f6114972d84a754a0f805a134c4c48d6f0762283c09e917f212a296a507c057005a193c36e86db1ba207cc0cd81a100f245bc33f93611cb526265508a9d117f2a546ad871b194d134e8758a9681a321ac21f8be328fa21341d880d1027a58acb13871b0f965b5c34b84d281a3015c3278dd103e6066c0d081a322de03441ef48998f065b82426cac3157e30f45634843a0ba35521cdc5a30986322c1cd86f88e9b2a547818a6889ab51fc54d44bd90d62b6454d871b10c20d2c1aa94af150d03460688e5a890b0d5420b81090706196c006415199ea40e464586a9066e3f82063c15115e2031c0a8802d1582171c56d86ad160a2ecc82b90a52bae2bbc3568ccd0cae171c54f83e91ece0d3c769941106ea11cc39180e3118a230c47d8907021a3fc4ad340c78cae00b435680c709b2054425e8b05087e13544c4876515821dd44e18a3914022bbc56d8a750b8e488caa39057199a2bcc25f80fb24ba22642428cc3109a210c45f859b102e362437981e70d2a29749808a8b02121d348fa83831812313c22c820516751d3622a845719e620ec10d87c10e9a12bc936498982a2262457748bf88ca119c45f4989805a2c140a886570d5a031c25e875515b64ab4aeb86ad199a03ec82b84bf0b8e42945d9802d2a6a10fc26a84d915e6497444c848510862134507859b102e362426286f3107a53f422c86952bcd1216661832317ca262443484a506be1214ae1826b188201448bb4a0f999a03ec2e38843109a166c40b8d89223620f40f3845714ea29741c193011515213607d90570b8e42945d983051986210c42684c708ca418c45fc0950be605e41b38b1a909b252c4a788cf2ba206e48fa8f4090870d2c1a683ad15151d560168ac08bd70cacb2244bd960a2c2415093b086d33b4c54f42a1860a2bc414bcaef2a6a2b045728107995208943e1922b17ce291c45e83b70b8e429482b8ccd1ef62b6caeb8277189e041c48e89511efe0ae440b84bc82a30a5c43580c7005a2c1436e86ad05421df47c0824104ca096c13087591ade0ec49f596a1097e17ac434968d09ee13cc06580d10706054420b941c85430a849d78af715d20cf60098aa285431ab4582953505420da4182833d138e28145738aa118b6171caeb905707d20d3c112822d1d7e313c59f839906ea2c7c0719672867b0c1419e829f137e27f454e8a7324460e6478f948520ba1bae40b911a853f1c6c65487252b4a) (q (ReplayFast.packedGroup 6 0xdd2017c09f215a027c69f886b018e00b470d8415088200bc92e80ad24fe15ac09e83b1053a0a645478d5714c10a7602b864f1ba207cc0d0929f023a4b3214cc3d70c9e2c141d8829928ee0a744e38a0515ba2a3453b96db236a460490791ed048e376a1ebc7730eea29aa14ec29d10320cc48cf8836853b51dc02b829d1dba0f5c19c90751e1a118411183fb03ae077c6e88b1f133e294c59f87c71e050f5ea3b8a6714d6268c8da9181069a2c7c8fa8f41167e124c663429d937627e45438a712ce2171c8c0834d18ce091458f886102123ac214cc9b3145227c455e8ac3150631a45548a6d223646c41a691811e06206478e87c7168104f63bf9654805f00b4063809f1a7e386c20a8441027a0a7426c8b0507ae0a645208a0913962b7c57b8a8f15d229e4395856b236a1dbc5f38a47241e00bc12395308533386c220813d07ae143c20a829913fa2a2456c89bf14e6597c8d88f1d2236483c8c086768533143c04f8d3f1c36110409e83d7053200b40638415053a171c1d88ded160a304406a83db165a429426495d7069a2e7453b94e507060fec33bc24720b9143e04f8d3f1c36110409e83d7005a031c20a829d160a143c9d786768e5711049a896ba8cef2ba453c876f15ee2f9c5048a41270a3114017872a8a1f027c69f8e1b088204f41eb8ded005a2c140638415053a05ec06a850f221627f45448ae7137e29ccb2f856b236a460440c8f1d1bb60e0a287cded0762110420a83db0ad613245ce8a8d14ee46d48c083fb069a287c6ff962e899321ac3e188bd090e4a7c05884cd10d600b408e84c906ca1d8c10993a10cee143c2c746778cee14b46e4d26b07c5143e2c8850d0a1e35549db8a671aae29321edc44126a2005400c8f4d1fb50f5e43580c70f0a02c214ed5e515862b145418abf19524d3c907824125f504f614e8e1b0882105404f8d3f005a031c72d8e7b005a031c04f8d3f1c3610542208e5b230e0f6c0f9864f07ae015c1d88dd102790f6e0b896c90cf904f609e83db2d010f5e220918710d60f5c69d93f10cf534669078a8887af11048c3969b10d605e469d8096853b027c69f8797005a193c70d8441082a21ac0638e5b1cf60f5c43385df0bc202b408e8d1904ae1d8c25f85890cfa05c46e483d903e6086410d829d029e5a2465496809cf72bdc5478ae91cc31c6c8a643d7813e386c1eb867a9cb726cc51489f1157a57945618ac515062afc554856b0f8622f48d89533092a46048ef4e1b90d6027c45449d99bda27645744ded8eea3f5a6f5ccfd15d21db455a4de59dba1becb0095d720b937661aa83ef1f11373e4d98a29158e2a5c5618a8307de0d544f788790fa21f4c1e0923b0709369654b8a9b153a18cc54a4d4b9536105c5434cfd8ece5bf2652ccdd13172a546298a9c818f262c0638827194933166b39634997754b45794827904e2bca652c98b0ea9327e5ba823700f92cb635d9144961f2c9467e8cf2931700b4063809d013e21ac6d1945f2d3e110c19386db2536194c6d18327013202744c58ba921dd194e7b08b61193d12f65638a9715060fbc1aa90c10479031e04f84bd018d0a862e390a5176628e45778ae5165a041a063c0c7013e0a845f58b0f194a194c5784ca5813202743f88e1729924b94aac93eb0cf5194e063865305422b6c04f8aef153e280451c89c30b8e0c14375823b15151bae20b83551af20e14430810902161c8439188c5123e2c7c126859b0dd532565008a3913860d3c1f483991da6316c1ba87210e46086c07188c50e962c7c3e0859b102e20d2587c0c715e2195c182802d160a031c32982a1013e08ec5874c9197662f9458f4b0f976619ce6b785c714722b6c54f8a8b082e35e48c08f63228e2e4433986128543027c58782a098f340c4aff4c6d9e3a417488d4b0fa4ba10fc04e88a910c6219494f8b0f081621fc204963728a244343a88095041a4fdc11983488543194c78b85c7018e00b458283050cae2c245d990a5165a0a8262fcbb30b8e4294596ca3915de2b945f38aef15b62b9435d86b7148e575c5a04653818e1d5225ec8ab2561031e016886b013e368c193969f0db6031c69f8b05097a194c5964c218b8e3082329c6b70d76027443583272536171c2218415060a195c32980b317222a3c53f89e5134e28745448b1f18433afc5f2d1b516692e4635b86bb0b8e2ecc85291b528ee237c58f88e512120594171835517922e845c88c4e97430fac22d82dd07792e460338695091a07ec62d4b35a8ee477c59f83eb08b50b8e5518a9d0ece3afc6c68b3f05c61f6439c4653813a21ac193929b0b8e110c20a8305013202543b1966703f25a8c25f876509b2194c92c80390c162cd453f8a1d151237b458f8ebf23662d461f58b3e966b00e42e38109020a46d4a3b808b163e23a449188d5009a2cd45e4824d25d63d042464b35a8ee2a745348ebf25d62cfa36dc6db0ec52cb6063809f005a2c142e38da3064e21ac5c68762897b031c2e3809f1b46110c19384151a7e5a7c0168b05150e2a6c56f8355070a03ec08589bd097e184c04f969f1b460c9c4de8a3113f20c9443583050132027444596670eca1b6c94d84d1097a194c56e8a710f720ce43e0943b0bee20da36dc5df08fe19e2063c09f005a2c1455e802d1b46110c541969f152e0d5469f8ac513e228a41928327082a) (ReplayFast.packedGroup 6 0x2c140178089047a0a7c9c4802d047a21ac04f88a9082a0f6c7d58241072b483c1ca43db90d6027c4548441018e0f6c8c88bb30b8e10545228b6115222bac5c78b2d0ad610bc2f7873b1cd217cc1758f41163e0d346ee837108b510be24b9175156d0f6e5708c3d15b108f6435809f115210540168abd158e2a0c8e689ef07b62afc11e876f0eda29b4554929f1a8a095c97d43db90d60e2c7d5423d8ad600b45618ac713e228a44d98657157e08f43e58c3b0e3639a4200869b253e351459f8069189e07e44ac8c870a4e2cb45b6842f0f61041e016802f020e20a465d41079052022601788b9013e3432017c089005e00b45608af1020e171c1ed4089805e1bac044809f17d620a40638adb153e1d3444e87730eea2c245588a75005a2b04414941114ba0ebc028939325b6591a44ec56b005a2b042e38a9f17d6227250dc4670be522765778a0113860d3c62295c5083232523a6c86d2b2e0382375c0890d77027c856430f85e20b4a044c089005e0c3c3aa85c715e20f6e455889c861f00bc0448107a4862bc2044c02f15de00bc0168b05020e2b0456d8bb3053e171c51c8a9f15161bac7d9808918890a5e19b87c9106d041e017809f005a2c14083875515b6262c5d985c70e4e031c32b82970eca1dcc3ba8a8b156229d4aeb8b2d069a08842b583db0d761d3420a920f23ea286c1988309061e30241f38cad16f231fc3d74a1b94722c7c7be8a2b20ba3d0410287c71076210e22c86fa8e9b0f6c45446bb8ad60d3453a8a39176620a404f881911522c7c47484151726355c90791f514ba09347a0805103f232b496084872ca631042c48514852f00bc04f802d160a041c3aa8adb13161c9c06382210ad60a5c35d856b151646d485b8bb30b8e2cb41a6920f18f20a848fa87c7167e477c0348b1f107a1184604894704921bbc63a90632bb11aee2e38a8b133242dc5d985c7165a107c58f82a10f8e3bea150d0b7176620dc41a91b723bd0a5e04f80c7005a2c1401781070eaa262c56d82210ad62ecc40c8a3915160d348c095d7163e23a45c982a10d7629d414b8ab107b622a420a920f23ea09347a0905d040a1bec22c883e852f575c8c08bb32a660a5c8ef8c671436184431046bb9e3a210a1edc8630f164a7c33d964b02e22eb214bc4d9052e54ca150c79b18910a5e19b84571e823792083c02d160a20a40178b09158200b44c5865715b6041c1508ae50f8620dc1988c5f052d0a8618c82a0820f2b94a3b83db010a1aec083422181c204f60bb84412c7222a2017c09f1a7e00b4582802f027a08845628adf15462bdc9d789cb141229041be83e9069e575c7b38c49185e1c6c390872306ea2ba41c080e314f223147e088fb12961a540868cad00ea402430b429990323bd2110c299027a00bc04f8d3f005a2c141108ac3138e281451e8add1542316c2e395d707320e0453b90531e3e087420c8f7d20ba3e94a72438190d60d8a110c02d053204f4017809f10d6031cacb8b0510d608842b588a924fe10541b18b1913160f5ca3b8c690672414c786846104462ecc54d83fb03be1d341c087c710322d02634ca6914e243444d18c4496332a5c8298a6c86c709749914299805a04f4017809f10d6031c1b195970531262e01e803924090d8e016802f013e34fc435856b115210544c5836316310d6e8da8bb328ee1c6c65488bd17ce31248f3835a86c72c14a3b856b06c631a44e38a0515ce316c8da8225069e0e648fa958d225d31a62b585c717664294622d477069e0fa41cc8cdd225e3b4c1ba80b706621c843918b2086c70d8c56e4b19936627c455e8ac3157e32a41a791b107d23e647d88cdd06ea23c47ec498b960a51dc54b93a9153626ac4f48aa1153a4f74acf8ebf236a0f6c629849123ce01a435d894f098e415a14cc2992bc904f6017809f1a7e00b45828657027a2b1450489cb15462bdca7c8a8f06aa31243908723070a46d408488c3120e3fc466e424591ca2cec0848074827b00bc6b78245013e031c017886b2b6a04f41108b1913163114a89498b827a09144c58b19813e31b2122c02f1ade031c017809f10d656d48508a7f153600b49d48b19160a04f46368383236a06a451089e9135631148fa8a69048e09146348fa51ef931b643591a498d306a44f489ab2bae31146368a68988b1dfc6b5816b175a52c47d04b19805a2a0c0178a9706aa53dc09e898b8e4e26261c1872b87d2316c287d05305be0efa09ec02f013e34fc016813d158a2a8c57b8a8f0a1e2ba209ec02f013e34fc09e467786aa105c2e38dff1f4a3242287c5c709930d5477343db9952479c3b387c324562f9ca3b85c7236a0f6c59f88191f4a2c7a1edc7c3049e392441b436395362c6456c42a39542105c546429f807a00e492c429d85462a2214cc0150032005c850910b0b8e004c4c8413d805a04f443580c7013e195c4548415088e06a414c829d076237b46b7836304821d6c3b18e3f09fe523473a95e1053e2a8214ec86b0f0a3cbc69d966885332c1409e8cfd026e0a64138905313110a6676e947705322a84b2d8ae71566171c89784c31d7e0cc464842999ade3d24a3b91f51dba2e6c4c58ca5225e0fa462d8331077e0dd482e82b701c63df40b28817120e093c8cd413d9ade2e6c4f88abd152e2b0ca7b8a83157e320c8d8838519520fa47d881091e12))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x8f436d86ea904f00bc36981772c7257e2375caf306b700bc3698d0c847b00bc4568af3047a00bc45688af005e1b4c0168ac7275a1bac552886b15fa2be450688a9082a1cacb7c835b15d51cae435802f0da622a420a8aa506c6414c53d46eb8b8e2a9457e8a910dd60d5420b87270e5648ba11ec23d005e1b4c85647ff9e92321236ec339048e3f34230423d805e22b443586d3115210545488d53005e22b443586d3115200b45638a91275a10543b291b50b8e2be450689cf148a0d34907918123ea218411e8241040e1c847c082450ec62adc25f8620897b00bc36984bd0dba1ffc6868beb104e2a7c57888a706420fbc5ed8852904f00bc36984bd1a1a2bbc25e802f0da6343436e934b0fff12f401786d31af91b7601786d3097a343457986dba91600ba25ec02f115e12f4aa3802f115a2bcc25ec02d005e22b4457809d0da621acb4f8da30476105419386db253612f42e386dc8eab2a843a6cee715391bae552835504791b769e88d6f164a08f235dc86d0dba35c233bcda3015a111429d92b72a7919ce961920e8ca705dc33d44858ffe215223bc75904ae1e5a1fcc77b0eb10b6662d8aa0827b095c8c440c7950e352c1c2409fabde17ba017c13d005e00b404f82d9018e0e3c45088b907f238c43e0884a87f314ec3df95411cca24e43ad438f90c638d2063c02d05b204f4063809f071e02b4a2c439d87ee4f241fc438f805a0b6409e94590cae00b4582802f0f3204f416c8653071e027c6d18477082a12121c7c09f018e00bc1ce886d005a0b6409e88a908560e3c22294b4873b00b416c813d073a5162329cabd158e283c54b94f707de48d21cec02d05b204f401780c7013e21ac6d188a1082a10ac45c84bd073a1d6c242c2410909134e1aa90c0890b35bc917967107061a5c5d7439d8f021e0c42084d10f7226f4171c21304cd0b6601782e305b21fc471842d9813e00bc09e82e30a760b64a06802d160a19cc5f5839d053e2a7c04f853b05b210542b5850b15b62ecc2e38a3915e22b9475f91b5073219da1ceca97082a134c2428653069e0fa4897821b075e0dd422e832b054e0abc06d81d7073a01443278ed48ce700b401782e3013e04f429d82d9281a105404d850b160a38c4aa087bf0cf22cbc158909f0b8a4e7c64e81572786066c25f84cd0c9e185c07d8ed5276a51ac6d24653957a3e6452a44ff8436571a23bc86b08564a6a171c47705c5121662d8a9688ef027c063874d015b21b46d1844501590b8e09e802f018e027c329848505c62facaf58a8b005a2c1409e802f0a16031c223829f2796147420a8a9f1792031c22381a915e22ecc32b8477049219ca171c13d005e031c17187f12bd6503ca1342e3805e21ac24285c7013e194c063813d088e0714696842b082a142c0168b0505c62a1c5478a7f15123afc27f8759097e415c35b8a1d134e27940d491b50cef477c89744ff805a2c14242802f013e142c09e8653082a031c223842b1a5a07141718a8f151229fc54381a909fe027c01780c7027a111c2158415137a19dc017813d14fe142ca8e467784ae510a27fd1b50b8e3afc50e89a713ca12fc26890570c2e1e1435b8a671842477c83a88fb08c2043437680b50be10b8e4358d5328ee46d4435850b10e6195c3b284ff05c60d546bc8385048204243b184bf09a2415c3c28b911bba091c6ff846114f21bbc41e42e38352195c171838b871626f2171c5c7153a3afc551876528ee262c8da8bb3097e134482b86170c661e1435b8105021229a48ef8b9105c6091c469894489ff2ecc2e38a9b15be1354641824114b21d8c26884fd09fe1e140a68a7101b627fc09385f307d656da242c09f005e194c063813d085600b456084850fe250a4a0795ea890b21ac0168a83152e0d546bc82410ec612143ad4653805e027c285813d005a2c1406386571b4622a416c8beb10c6147407081a9269207e456095eb053e11de5d98a3915b62a7c5788a8b1f662b948da85c71d7e19dc329871d092232b423b8c09098a477a329c355070a04244638245121205945d0442f86fa21b421e91fd1ce6356209ec09f005e031c09e839501c20f6e29d8b7127e50e564358da308822284056853b2cde550488b4253870229c2122c8dd189e230c122810921f508f65b0886081132cec4618c4f120e0acc1f88165078900be017802d011208f4a2c408984a600bc11e808910da00b4063809f072a0f6ca2f88a9082a11148c3969b18664c1434b94cb07de21e43e087cb15b2116c93f832b1b161d621edcf610ef6517a1cac253005e08f4044886d018e027c9d58395115210542228b8f07b63eac13193f12d52055c5cb43db954a2d846254395954a171c3bd8b611da5094e017823d011200b4560802d10da031c04f8d0d117222a422295e5072a094c7d5927304c64fca1cac77b04a508f635d8088820f2a5ca7b8dce811300bc04488270ea90226083802d005e031c04f886b011256d411e88a9227a194c3bd8d6a847b2b1457e8cff18650226435809f011222a4016802f160a08f41ed842f1f56090420a8394885f031c435809f115211043b29187085e031c435809f115211043b2918723221d94435809f15b21dbc538929f1a763512217c76510d6027c4548415005a2a4457591bf1c861db469d8a63156e4fc402884cd0b6230c428a43db805a) (ReplayFast.packedGroup 6 0x5374a3891c31572192406d849514ca059c0ed81e11626477c40c8836872b32ac01693a7090e5374a3891c31572192406d8a65020a13746ca40d18e363362056c1af035a0e12017c02f0d5a00b444a8af4805f1ab401680d10d5a00b40178435160100be01780ad0e4e1ab40168d6f1cee2a4c7cb8989154d02b601780ad005a497445b87070dfe1c0c37486d10daa0e543b286ad0eea1dcc8f086ad005a4f3c8198a7d1572184c25084bf1c510e5601786ad005a0e541628afa872b1c9c356802d0cae32ac56489d31422292454993cf20664bb430984a1060a0d348c08f49072a1f1c3e480692ad62cfc4a38cc7163e418c261849c872b00b450883950d9e0a821cac6ad0c2612fc30a80fb005a4bb41828a491422274c32b8fa5163e23a44a9894d072a2ae4263877d08ca1d741309694872b0e5466385f30d4e036c8db814d008e13ba1cac4db0926477c41f40ad805a176499988b70dfe4bfca5c84b32672503c0b88fa0805f1ab401680d10d5a00b405686ad005a0e543b3802e872b2bb46558ae6805f1ab4016842f005e0e5437486ad005a12f43568cab005a195c56489d31422292454993cf0f861c6c1a687fe89a73db4a7d44bda3c22bea1fbc1df17e231921cac02d116e1ab444087c1116e22141f38e6f07ee2b0c5028a3d151a2b9c1ca8cf287ef0fdc217caed1eda223a1fbc71b166232aca9a8ac914222a4c1cacf7b19a905d656495a115d900be356802d005e4d7c01694b9219a1bfc45b402f8d5a00b401780d195fe3014547402f805e1ab401680ad0bb20344b7d888528e2470c935864916ce4092068c5d90d5a00b497f84871cdd00be2ec802d116e00bc57e8a8f2df622141f38c54805f1ab4016802f015b2c046558af8805f00b445b85d902ea5bec6a1888523861f041f3926b01b62d9c811867f24ea0f441e986e31646399c1bd821b0432095c82d96db2daa205438d916b14f900b6068802f0da600b4056838f114102b6068802d015a0e5401786d31a390e5601786d31a1a0e545f586db15e2458c45382032aca111c1edcbd327a9080e3f78e4d10a502b6068802d0db60e5401786d31a1a195c10187bb0d760382016c0d1005e22bc456802d07b602b45518afd07ee393a056c0d1005a02b459283f78f8238c2056c02f115a22bc04e83db01361b4c1c791fd088e2bcc1ed809d005e1b4c3958676805b00bc45786d3097a02b40168af0847700649fa402d805e1b4c06884bd085e134c425802f0da608ec05686e9005a2b0407085c7069e06a451c89c307de218472783f711b6117c3ea8b3f11ba243448c94732316080411781e904e2496a425c02f0da622b40568af2904f1064198912e89a72a7c056cda3088602b2217c02f0da63c5c21744bd805e22bc06884bd15e200bc45683950cae080e3cc8af31516080c1aa8a9e84072a7c1f7841707ee35e463989ef077e0f0410180bd125512f6068802f115e22b41ca86d31b46105425e8aa315fa134c54744bd81a200bc456802d072a1b4c6d1842b082a1ba425e882714fe35bc8604827805a00bc37480d1115a22bc1ca86d31b46105421584bd1ade209c01786d31b4610ac20a886b0dd2171c311884b07062d4c085824121824294a3b89bd2536345443e875b097e13443b286130f0a259436e8a68904f00b4a8044bd90d62a449d68ac7148a283455285c706aa320c9178c73236a090408589bd0eb612fc26886130f0a29ec36e8fa50ae2446a1cac02f0da63c5c1ca908c86b746dc2d24155925a0ae2083c5911aa903460aa802f0da603440838d1d259108f66b18a50820f08f40aa80d1097a00bc369835b1a3a00bc3698107114a2a2c431802f0da62a7c7d98dd8820f00b44398657020e44f454585c7005e1b4c5f58a9f06aa35acae2435b81a20d6a0aac15501a212f4413889d2d562bba0aac4bd047a0344956835b104e0384578802f0da605542d98bab10a2216443182fb0e2a19e433d819b29c10b663e887d311b90886436843d1149034611e822101a20b6244ec019002a005c4c842d99542271c01788af15ee28f40168ac31d8a2a344368d810da6195c43c90830faa1f6c22f839d11ba240c48c82d92aba08bcab488a881a308f41108b19005e22bc0168ac515460fbc9d7887310f24f443e8845f01a22bc4436802f115e272c5048a41005a2b14551836314f20d3c769837501c636a2068caa3151e0344a7c83550f460efa367c9651b0e20d2110c2210d9e2bba375c62315811b3e110802f115e2c645784221844208f425e802d0d9e227401786d310d622a420a809b115e00b437486570c4618b44d98a29158a2aa43e284cd0b5e49fca438abf082222f467c8ec310fa15545368caf1fc51b3e110802f0da642b4457802d047a1b3c56189c7140a28f457b8a8d005e1b4c43588a9082a46d42e3856b0dd21bac46dc7db23591bae7898b3f121a2512367c4bd0442026c46d8d4503f208f437585c7005e1b4c43588a9082a42b42b588af0dd2222c32b8c1113162c645478a41109627bc085810926ba49fc55a91ff20f2237462788c311de1b3c8374b19a55a08f2507d0a31aa92516a3b884b021604148ef928c9097185c81383888dd700bc457802d1095088601784bd0da61bac110489d8c462b0a375c23d005e12f437584412a4d212e9568ac48dd700bc457964c847b)) (q (ReplayFast.packedGroup 6 0xec63589e4913b223c18c8892905f18a437a479f8f162f6228bc0150dae228214dc82f08c508ee222801481c3503445140918ace17fa022c5ff0c06159c52140359d263cf47ac4021955e1f0c55940199ba62afa00ac09100424bb400b8019002a4f5a010c0e1002e006400a896f127a00d4647809100422e3c4ed9006807f1f4443b40219116038400b8019002a0114647809113b608ec010910b0fe227045f987b9089e21945db8975163626e49a987608043005404880170032323c0708dcf002e006400a879f13be0a6c4c680e10476024464789db0a2e3f6c445803f008a25bc01a89c10eba2fcc91b844f0f0221940108bb7236a206c4ba89b919da4d4c35c86cd12ee2f2464186dc8f3f1c9c11d80e1002a024400b8019191e276c4458045136a27043ae8bb7089e25d44dc8ced26a61ab45af429b89b2145c393823b01c2005404880170032323c4ed888b008a27043ae8bf3089e1e5c43287eb176e1ee43db89750a6a557c9a9958e8477005404880170032323c07089db0a2e011444e8dcf102a1d7411d87650ef61e044c1898d176e2efc4ba879f11624acc14d849713bd276e20e89da9b9f348c44889db92ee105421189db1fda21bc1d64dc59cd617ba6d8c07b047136b61128f3510c10d1e17d83469b53042435d4b6d8e362db26bec5c923192f965d688070fe2102c6e2451797ca145c9764be58032005c00a8c8f012235f45f24da592c2156462792b50d45361e2e786c31d5e184c237852897cb2f945c7801700320054a174d7d882a107421189771afa276a6c0c1e1057935f67f68d7c97cb005c00a801917ca50cc4ed4be581c2108c00c8017002a360401091870f0a1dfc4c68be51c6e22725f2c019002e00543b2888b06fa113c211803f008a25bc49e803517e6218c4328189176e25d46c3881d137233b49a986ad0d9a25dc5af8b1f1e16277c308862117c926e63fb89b89b0f006400b80151a46223c4bb86ad2afe4b126c0c01700320054022809113a135f61d6886f01c135e6343935a9ae31a0c0934d6b8b761e3428c49d18f061d724e6c34d23d500fe01f8863002e005400c89cc92f303d40f7814c8b832fdc18089928a2f005c00a80191f950a962da8e5e807f00fc91b8631243e005c00c80150c46277c725861d069a180c06d80f506ea498c1f383e913a225dc4da8bf71112113c5978e0b07b900fe318921f002e006400a862313be491c2e0861d007e0ebc7e182a524520382152c017002a0064022809113821e4201fc631243e005c00c80150c46277c72592470b82008430e803f191e02440a983a303ae07bc20a845d25e611841f389d106560ce428b89790bfe222415284ad165e0bfc40645c18c3a038400b8019002a011401f92471c9616ec3c085188a2f12c40228093012e025401f85c10c8e512428b45c196f612c42e0807900f6201443e91210ea1170604b8093012a12c4022803f0b82512428a4d638efa1d726afc7f51e6d35662e8907098cb3194b00960708c535163248fba9a8727ac4ca82a49a5b2b2434b8b009a3b1f248434d1581ce17c267fc0530a352c66516802d149125c62e484e910ee17bc17681930aae313c034894712fa33fc4b8836d16322ca44304971801602e44b84cff8b9217bc2448b198bde155c5a38b19167533f635c86af152600b45424cfb988a00b461d4b51856a0efa1f6c3ed16a133a63ac906d0f6d33568dd8c8e995f32bc5484cbb9d222c02657cb0126d23012652cdd523d532562e38abc992340cc642c02d17e131d69288a9098e710541ee8c699f2e347ca674c5f953a5bcc5524c4b9d2e2a42622ce79160130ee5668ad50f962b42618cab7092e2baa610c5b910a130262118a8497e3171c6d84bc99a3e2f220f9d11f183a0f7a0e0c1a3038207ca5f5d68305c52f6e5498f8f16012ece9358b7907bd2ebe5438a4f207629fa5d5d587150d2e8677f8c67151d2e5e1b2962497231f5c723463b81d218ec2f94b7b8ff62ee25bcc36723f1078e34481e296732ce456a8ae10d062b1a5b6c34d16f52d4e59d83fd189d2ca68ae87210fc52c6688283511a1e1f8a51ed2730a81264649c87be931707443704989919e253c2e38ccb0c26357c00584c6928b2ca456448ef8996129428a487d80fa2eb46d646e18dc200b43724159805a0562425c35319f51ffe8b48225148e1c6c61d8c7d2a560dac203886111ba3cd47f1472b8efa1d2236dc8810aca1c62369c2770be51aee126891f1246231404585d10d6e1314309467790ca49f226ec2171ca21ee42b087be897b219c7dd4215842a386221ac5cf23c510be5fb8993034a2eb21cac8b124810d661ac802d16022bf457c88152df22bac5b093d1141a195c513824f0ada4d643d68cab1122149c1888ce886b300bc2248ba30bb219e401688b7086a3ee4a38861d0c920e5455a8a6115fe2bdc5208a0913962a3c77f810511222f0c6c891eb21f220841ac835716410e5628e802d19fa0e545498a8d2c3a59b454443959f7251c430e86492386036c016839515f6511c52f81670312076c2174435805a191ca6e906b1ace157c2519509033a032404d809d24d647e40a2961a885f00b457d8a3d140a271c5598fb928e2192452f95ab020a0d641ab889121f220745904395872a49a401686e90cae274c5088a4915da4e9c3e1848712ca) (ReplayFast.packedGroup 6 0xb4a136c32704d93bd656c8add0f862b7a775c52324953b7e192830311961efa742c8e71a1a074c37080e11d0a163464e463b949a125c31d413b82760e8a76ec7eb0f713b462e78a849d87173c56b4eb1a97a2b2274dc8851f8a180a008ca671506293c0088a809d2f45945f187bb04753a4e38d94909d230d3c5344e7b883a2a6273cc0d901252ebe5d78a92847b29fc11e8a969cef228c0e988a0822b0d3c5534041822a0102739c6c3159d33965448ce514cd255e2bb82b9125a255c04586c928f539be3c3960c9ccf03ec6814e6594ee1f2c5394b538046486c5a9837a92c729e4534896314ed396e55a8ab328ba38da728c41908360fac96f4e4d8dea4a0c3794e4b83a61b82724c7f1162e4002723ca8308462eda718c4f12699386e36b8e1a9c5334846614e1b8db200523a9d28b2722085c3a94e198b1a074400a4e0d875e4bd261bd21b06ee008c1bd835307fa452251bc63d01d21f6470685f3146e217c61b4e0d81d2008c39a884b06f6065c8a44de5838a070c1d64de38e3e09326eec8c5091e2cfa6edc7b90f7e158429f4dd98b121efa6eac8a1114635cc0e980149ba709046674dcf8c26185c3578e549b5310e48dc4d7d86721dac13f403586721ddc6aa87c10069178e2f183de9ad70f8c1ee81cb089d34167da8ed099db110421f801499d303cc0494c8f869a339a635c42b253e024a623c2cf29812f6e2ee85db0126274625885128a23132c2518510936318c45304981802a09849578328909f299440a8a5e9093005413391f0908f1df43ac4845932226f2087c10f15991d5e2b0906d0eb11b7e91589be8a2b07446e8436784ae0862160c5e1028b177c049410f8ece2b4a073c5cf099102565668ad119522b4a049c0930129025e2e78616812b025c04a801481571054b3f40439a0a010c4d2878310a2214c195810f160233b414887830086214c1a1807d021e2c041a0832b10a2039c57187b90f6e160c750801502d2051416083df07ce069423181e723222994564864b015618246238bb085831edc3dc886506ce311c6744145882a22ea087c7830086214c1a1885101ce26943db855d00fa4e043ab404385821fac3db80e7134a1e0c28a8ea110aa0cac021807924da2a9c634912e80870b043f5878301ce1edc28a8ea110aa0d0c1958f23270226943dc807d268a14cc2978ad71d521b7c44484d1002a173c1f389d104ae24e402181450796118c0eb81d5021e128228ac0e72702269454982c10fd61ee457187830eae211453280510a2a0d0cabf82f1154e31a44c085008a2b4e043f587b700fa4d142af855d15ae3aa428a85cf171921163f587b911120bcc9a2843515ad1fb6634967e8eaf01e45498ae304e2292450889d3230222241f3926b154e2f248eb8309040a36a2160c0e711690a462ae87b681cf1e0c42480e705221fb42dc88548523212416088b10f061d6c073923f04ae0a443ab416b82d619fa3abc8550e0616cc00a8ce92cd24e32160c84911622c043c188630eae1c0c38488450b6616ec3dc87b7157218b4423938d0856532433d950f002a0b0403e484795ae2ec482585ff159205d44d84757909222c4073878310aa0a463e0928e81cf269454988b116021e0c427884706860d043ab870b01ce01f40f581ef0346066c00a844f14ca38c456b85cf0c62041430b84bf0eb2475c43283df154d039e1a08343134a2a4c3c18a491422274c03c934515ae0a444318e170f6e2bb42af852f0b9e323c2ff8015159207b434685f114ca44dc6be80e7017232b41ab914885231e0c3ad875905221edc2af853324e6378a3abc34106861d5c03e8bdb1c1a00525edc3430eae4d1456b807d134a2a4c3c1809b17b627443ad84bf10c61edc2af85330b9e13446478c6b0c2e01448924c8f8c3a188c2ff8ac897b72694147829117b531ae25f84d10b9e146c32691250c2d2f6e1208bda8eaf0d0c4d28a9316021e0c03c8c6b013635ac3dc87b7059e323c3ab875910c6404456b8bb1069a0ffc61992b90d1a2b22647c78313a21d6c4318c8e9ad70cac4d28ced99da2a4a635c32b134a2a4c5808ced068200547188ad7134a113c03c8b010f06358467487b710c62194836853913a2010c143816d1eae07cc8628c219afe2b22424c7831ad60d0442480150b66341442848499ad60d0c3c18c2100fa2694549832b18d627443ad886310ca323c0f587b70f821fac4248b011d4a2a9c38a887907ce3852610c7ed184131ae4d28d6b06861e0c12b828f050e0a4463587eb0f721edc4288887127215749354c6b952609046e78dd31c2607ac5edca9317b631ac06d80fb020a052c5324dd3960206a404d8a491422274c3db88510aba01f43ab81830eb2218c7ab901115da2b5c29f85cf069a30cc883910508ca1a441224dcf9b9e21442dd862d1571373e30e8e13109207ac38c4ced9d4a2a9a3abc75719d935ae3c188531a0b1f043f5928e99db41b4b348c8fa02241b261bc19720392fce2668e80971f15446aa4b5f957e1d9c5624b1b8a02437a4efc355106a20dc2cc8ddd0852472458f460d9a0a183478549db8c9a01446b549b9841a099a4dac1ed0e212636112800900460dcc0c98ede930723147cf8a1a92ef110c2228c37002925d63d0866492df00b44b787b90f6e427c03d906c92df00b43f987f520da427c3df493d8072))) (q (q (ReplayFast.packedGroup 6 0x2a844d58a2113d22a7c435901114fe03846b7901d15462f8c69f86d901423b9c7d58a9ca03b18b42e787b5229a46047958f490e4609141fd833719e14046a268e1b1a19402643688a48d9f3e943674ffb84ba21bc0be83ac9fe315fc18688e49fdf14cc0594fed8eda39a274bc86d1d2d34563508d149fc320dc41d87730b493f6e34f94df198d3f663ec83fb045a44445984d8f884e363a7ebc81d084a22427e9cd0d153d3f3670d88a09f97079c5e84fc58d7e474c37a49718efe365a24fc971093d3eee801837706f6452442e82ed22d53ed63b78f4f0e764dcc79982ed24493ece1a980e306ed172e42d885f0b952296456832f865e1eec70d88a49f5321ac69f878311ce03847894f6992460932758cd8d0e721cdc1128ddc9cff2a243b38a8e91b31ebc3d88819102e23625a8c9e30e461eb2214c35511862314474842916a139f630180f524ca2eb496c8b4f01e138b63248da98c06499407844df89b6137c2f74d3d84c631ae0b6886897832b842d18afc96533d8c5e04005800a2ca2601d31b26392f261be8bc897db0734984424f8ece093a5efc34d228d1ed631c87b497a7007c9944b238c7e2fb2320c62b0c812c760b9969296070b04a1845df8bbe2c8a2eec35f1b5105f697e931a82db176c0be409382da024a0b9c173012503be077809281e303c4049417982f2024a065c0cb0125035e06b8092819b0334049417d8bba024a064c0c90125034e0698092816702cc049401d803a05f20c0c01d0301006e00d817c9487006c0c041178036045a08cc01b0231047600d811c941b29ec69c8ab693f72bf453d8c03156d235e537868d14d91fd65308a4d20a629423f9c6832b9d1ed62e4909a8ea70fa4a15474381ea4352372c6c50bc3042c666458595aa1abc570451796f221a20cdc1a30336311a286d68f160113ee5458a7513fe2a7a27cc1d708c510ae0b48c8087ef49c408c438f83de3cf2197c7bb088a145a14fd619152905be99d8ac081b334b45714017805a1fc400b811b01b205bc2ec8b0304c24014a29426190de410c8178092842b48f4058416f805a005c3f887e901b2046c3fa87f302de507c9168d9728a505be00b87f102361f04aaa4145853e27c2079c16f0125005e00b80d98fe2046c5e940178fe21fa43fa811b226a1fcc06c80f3028a14ec3da8215002e098400f801b005a1f0494d886310ca21bc10c811d04661d0ca0f94650eba171c31184bf09a20fdc30b86ad0cf6290c0cd8d3d020a0cbc326871109f60532197d46106f2299210ac1450a7603cc06c801f0fea00b489a87f30fe21fa40f586d52022218c94d820d042a2dcc3a7875909e213cc38842158efa16fc197414581b21fc43f4802d0fea046c89a81450f7e24e410a86d10cfa0e3c0cd87630b0a0cbe4598714842b007c00b94db2535051616587be81e7036489a85d911ae03cc0b5881081e71fd42ec88d7226a560c84780d9003e40443da801704c203cc7bc95db25361d744328743043103cea078747042a086206cc7f5023644d40a285d9211e560c46b8b03012605bc079867f1746470c80895db281e0054181832f1cfe219406c41458fd200b43fa811b028a024c2ef842b0a7a595c356867f132250940ab850d097e13e4437836320ae5192286c9fb281e1d7227cc11b0a7a1efc01687f11ade0ac47369496828b1fd42f088d7226a05bc33d86d5002a00743f887e902361fcc3e08145245a1df42688303005a1ab40b7941f28ca34f42e3887922a60f9c27c81ef1c5913e673e94d2828b05bc2f0867b0daa005401686ad028a219443783f70eba096c7929465090e171c3118b1d19990fde25f83f68867437456343f7a1ba2b247588892828b00540168759180212fc86e9464823713e4356913502e200b40a286d50da2005416684330ce214f45bc87531b5636a49a383e701420fdc54986e50126036407d811b199a143456446e5aac24caa1fbc4f9028a1b54368913502e2005421986ad07ed1436324906a88672dc49f5867e828b051427c91350f8221e40b883e7188e00b421981d32c221b92219c3e707c20f7c3da903687ef14f43da8b79177a0f920a2c7f10fd213e489a817115fa2b840a28ac70bb219fc89f853d0f6a2de472583e4828b2914506802d1602273c35681830c6a14340a28a91086631ac21183fb214e2f7c7a083f7163d31ae1a686f50de602b4b03414582e214341f38c470289143635681710a1a31ac5488145ac220512635ca45141a00b458089cf030631aa0a2c17106be36a400a843b07ca1ed40b59275028931ae211834d19e610cc9078bdf08ba47d40fd81df1ef9143664082cf03a61efc2c5889701424cacab08a9089f344d40b8802d0fe21f046358c81188e0f9c33e853b112e3ea489a817118d6311c33e853b0cf6218c01687f10fd21fcc45981a307ce1f047b487130b7e13e4286875927f13ea643c8cae9f2f171c3118bba9f271a7c1ff8ecf11ca3f3c4858da503d13e2632591589eff0f9c4bf4f61894a5b424e4c85f1391179e42d88770bce1cda797c6e90d5e3cbc99f484593ee21120c7c18f032e20ba7a6c805096615a27a5cf2f15fd3cf638987190dae16fa79bc7f91ed53cbe0168ad29e4703ec4d64f17810a021c4124f1383a6599a784c1e50df13c167dc8d670b060144add4cfd99fa2a1a77dc3e32722) (ReplayFast.packedGroup 6 0x3c4662d821b076e35bc1f483750766105c8eb8c5d1af644bc090824106561fd415395170f0a4bda732ca67262e2a02039c07b100a01ca72cc6ad1b45381e57e91db15f1380e17a83e0819349945bc83e50036032406b86029ae71a4c46e4d05950a1a345414cfb81ae21a262fc7bb1c35312e5598de915693056788875a981b391481d4bd194ae03a455d4b838b9e1b140818614942f1a3424f48f386a208ba1dcc4272c650e26357868710f60bb431485cf0c2a063c4178ffd10c219a40d680bf189e0ee498642798d26380a060d3db10e603046258e5904f22f441c48c4510d6281450b841704f221cc1c48c4510d603046258e5917a227bc5028a17182a23cca3b91ed167e2434a27887523ae11740828dfa940b22bc216cd731f990e26060963f13de0304b1f88f317860e2403f808121290e26060963f23da23cc13c8c15167e243443980c1189658fc448842d010a0c5c1868389231e1182216c0c12c7e2f0c479909a84f321cc0608c4b04f2301c622427984f20edc439862911e600b44358c3b0d0e21ec7fe82ed08061abc2e78d030dea19a43058d0484f321cc374944f04f21a1c67d427990e603046258a1706aa10b45e891971786224c4798e5910521afc84a80592112281413c4a17954228163e58a9c84f3281461441c383223032060c873038631140608f2704f23992479c7df0fa22b9a13ccd8f142e1ba43bc862d186642c42ac88f3084a317c13c8f971f5e2e0c42f92631e3a4af213ccc330ab21de485890bb07fe396441488e5212a24fc4ad805f08be383c0c892030456118c13c8e0698bf15642e7869317764252479cc330ab221cc4f7901b178622444109094888b16342c48678838703044378e5910e600b461d88f3082a1114221843d002a15ac0e1862b097e163445088af1a5e2f420e1c62d0b9e39940e1944f0d8a21d430a81ad08b923ce439802d1876396447388af263e2f420e1d44f13de21d42ac81c28c571e0c12e875c83bb21bc8a740c190de396482d8bf320b6030472c84cb210d030672c905b0f0203040ee9699002907760ee8e590f02326c177c43b163907760d488731e4e3994a27887503ba31140168c3b172a4c645e841dda89e156443a887318be2fe420e86cb13de070e22d832d2129030698d905b038621cc7938e651cb21e0443787c1097e077406085bb0c5626741d68265002a214442a88af068a311417782f911e605cc1f048f387fe23cc3e58f3194062a82479c9fd137e28d4a4f90068c57396432685bb0f021f043158f31002918ae0f681d30e2103067938e6510de2f4408f837d10e618a46978c3b005a31148468bbf21ba364c30c86130072030430581b9021a174447d88f3118a03b480141dd897e416c4398f271cca410c8338bd10c5634bc4cf8c3b005a311484690dd1b26186430981dd2a1600e4060885b0ba21f843ef876f00e201a4a41873aa0cf410c98d90670d5a39642dd84bf038621cc3c0886f0f8218c442888af188a224c30984150b9e0eb461d82650daa0052833ce590b763c9c82184bf2636070c439878110de1f044288855115e0cac62290a120ce191c85184152541428e23081d70e21428631885c70c2e437468a81030d963f6c84a842508c2116c09088750be1070e72c878110de428425f84cd0996428c82180fb10e618c430b85cf1876186401686ad188a070c84650a390de044cb488110838739642dd878110e6171c2e790671876191c38881c32d22535c83550a19cb2421e4378e809e4f269472c41dd95ce1f443e98a35137e396441488731b2601a4627895f03ba169c2b78bcf1a5e33ea0eeca3513fa2b9c43986f30df21a1c0ee8c3b005a31148ea8c589a1f0d5c6874a178c5a42345e88d931e4e285c7ba90a097a3421c56c4a17a11a18b42ac950b111e1a748508087179e207c5dd8bd10986271c57385d30c321f843b688dd142e139c47e81250e6a248408650a1913a426e6c79095a12a2b9c3f0962ea12b1f4c3e5962ca11b1ae49bb90878f962b725f0c6cd17c1419e56187cb157d416e55987cb155d410e52f87cb14b540ee70d88a6a06f1e042d88850839340dc0e4801aa06f033c0e4801c98f71bcc37a855318f540ce6278b91045a1cfa812c78502b117d603385590aa23ac47a795528097125c3b6863910b61cec621822b045a089479c88d1189e15642a985f509de03a402550218efe0562364c34d1ddd183e364860ea03b1cbc8c15011824e17bc5a3914a9fa734c43ac4e4397b63f0a626c1cf022d27a63bb8d54913f083411c474d8d7e57da30dc0fb0c35140611285cb220908a61148e1b115a3f4a114c8ad1fa6026404e8aa113d21d3455188ad045229a46268a9d0f861c6c80884150886227c050832114fe2cc410d8a9f0f0a390c2808a50989b29a44568c4d2023239c54f4c4d913e300454f42298132027455089e90e9a136445686e904522a7c435877d2cce239a114caa306721dd455089ab14422a749ee87c30e362cc46ce8229102e355454f854f0b4a239c4ae841504462cfa3a6c02d1532173c4568e970b7635bc626874c9e431e344c74c4d8f0e3c824f4c02d153222b455085cf13d22fdc2e089931b0a10340d18c4d1d2e1fec6b7874c989b00b454c8f3d0c922a7c528886b202229fc07091950b7e31324f4ca97152a00b454c85cf115a)) (q (ReplayFast.packedGroup 6 0x2e0465fc21b22011dde0169117159638145688777136e0fd443d8e4f0ab21f04877834f17020dd417580bb189e1ee44818dcc8eef24c401683f510f6395c88b8acb1c0a26dc4398b390bca393c2ac90ef069e21845c08375197e41f487e84870962238446e9227155624b447a87770b4618fc7ac846ca22f00b41fa887b1262395c4398b3907ea2e544dd89f910f61a4c2f28e4f0ab243bc1a78b8106ea0bac47088dd125a23d4890886121fa080465f848709622ab4885846d2936191402491171dc1442e79587a3221544863308f3503fa526288bc4731ea544361c08acea2033d5c5674931805a43bc1fa834f220226dc5658a0b1c0a393c43d910718fa156434b8b3f11c22374498892d11ea0dd4983846ca2173b841e25101a1de0fd4727887b220e2e542ac869313f226ec46e8dad87ea0d3c62d92251b5943f617592e71f593c4eb458f12a1e702140b250ef814e02941fa84629f5b1cb47d64f8387ea0d3c1ba80db185e43dc5058c6304e23f044f889fd1f0627e401e8f5313da41c625886470c113e0e3748185172a3dde01689f49ea71de4275446b88d63e0a761c635168e17bc4cc9148815f0ebc0574d01a3260052581c2c116063d1c33f49c986da272265dc59b0d621bca646ca93229a2b225e4c77d15e9055681186e10cf103660aa928f1792055457f8b011572323406c8c32996b1df40ac4c8d96021f5457687c108e22bd25e4c15516022bfc5e48aed191a1f043ed87dd15c613645808a4913a60ffc65d8cb504360dec1b98e0f1866036c1a988dd01b21a5c47a85d901da472c3014cb596020ffcb058cba991b05549474bc982aa55dc57f4b5d84823e0259bce6b20c62526263894909351fce35a87f296671c7c922493b8b360a9e40b824e82ab055455388b715fe2b8ca09811507d20a9c5648c5b06ea086c49d80db1df22bb459b84d917922d748e18b330946281c1308af496bb2b8c62d83e906ea4e047548ad709b229244e98a111e0e1d9c2e78b5d1a5d2f263b38ae31492274c50885c50bb2419456b86291a5e3c1c5aecfd110c211d48ae872f0cca1a148194b3782aa2a9c5718aff116e504c08a82a71592316c10d893b1df22bb4112822d07d20dd452489d314222ae431f8b5d0bb2419456b90391fa241bc7948b3696bb2ae445b8ae302aa504c08a82a715922a9c57f8c5b043624ec77c8aed0f320fa41ba80db0732292450886070b4618fc3b3848709ce22043e09533191a0cc42be85f692772bec0aa8ae3116e504c08a82a715922a9c1f48aff12762bb445e871b06ea121c43080db23863b0a49dcafb1492274c508933315ae2bd43bf874f0e96121c25887c1175a2ae40c187730b4654cc41a8331066e205c1cc8eeb23be1a142ad42a7954e0fa457f8c2f14ca316c1ba80e312762bb457a8aa707d20dd4071821b073217943bf8ef90e962bec3e0831b054e1c8c6488ed2854f274c5088b5d054d0c6e19883090832206415a831a96bb23147cf9070854f09c45248a11123e2c7c126859b102e2f2441d8a9306560ebc12e82a692772a9c7b18c5b0c6a2bfc52489d314221d9c7ec822504ee092c34a8c4f22ba1cdc3e0888084973d4c1254155916e05545c48afa8893217c1a891490bdd055657188b70892055492e8aec891f0d2c5ae415595fe1c6c3e187671492274c50888bd1662055438d83b71492274c5088861091e02ec65a448f917a1c6c3b3886108d61f0c5988225045a45ac464800d125a24d44a3848f21ea0ff47a481e50936118c31f83311a01123e7bb854921e50556112822d0e361f0c1db834b069a0d4c1b7836b127643d47bb848f0a92206446481550f6124ee38d87c3076e079422e8463033210541988157036a0f9421b82b1127623643d68579011511261db8aff1492274c508925d15da2e24440888515f61f0418083e724d61c6cade85470ace2cc445e822d044a43bc5648b9906a643d434481e515ae470c22494712bba404c356864b16462ae287ac71b11c2237449688c308d2289c879c7b110320ae25cccb99257143be34c85ed21ea09da876c8cd11ba24244618469036d0b961158775011e2ebc172915d2bf9023e04788dc997732ec43d8b0082d70b040d2816b0a7a39e2875ca6f212e2a62870c2fd034a01f286ac88f21aa224286fca6119062a3a86ac6c318111d863b0809d1761380620a8e00a19f3ff43dc50cb846a01f2860c5db0c0617fc07a8b2f24c142fe4af85a4864f0f746b583270eb542de1ee843b08720052590c09d01321b9a081c10301fe2c82859c3e71e3142a604e80990dc25a7a853c4bf1be5428e569881515a106fe08181bea14303d4304509b8e4e3a3c0218af4a0fb101483e9110a12b2edc57f508d90ce17fa613c785184d3d0e2128f42a113183c47291d521c1419e80981f288db03b400495ca8247130423690f9024613aa82dc6c10d8a23a2821c5290cc9406e3c28d96a007222c5db86c318d257cc8f04ffdad06397442a4fcd96f22d2a605d267181634e2793c4ab0ea13c4632186af1a0604844174baf8fb22cc22c9c6b10d0a164c3794a0787660edc788802d18b631a45d781851792086c89782410656545c5038159054d3c461f483b71ade2e6c62d8375127a57547888a85149e2a1c54780e50c8638ec1cc81e70832118c638905d0df21bec358868523bd) (q (ReplayFast.packedGroup 6 0xa0c1f383e9082a2914510888906be0f741ef88f785ea011241cc41528ed1f8e31487e2825f03ec09747e39db61abc35c8b1889df4c6c251908c82f701fc040805b0106016402e817b14550a0e1ff95d484fb128c2ff417b80b6017403f8081010601640bd827d144a1de4141821b1f1509f6141821b014e028c277827d0482358a277c283043613bc4948a4089df132c26684bf09de39bc2a087e310c621ac524883921ba28a47c4932f1ca6542a41cc6ad0d8619e451647e38506086c05380a3107209f2141c05b01060174040805900fe13bcb178283148a4fbc3f18a34907309047d547e380b6020c02e808100b201fc277962f050629143f18a411eae1f041418b2514891f8e05380a90eea28ca141c05b01060174040805900fe13bcb1780a7014602a44f2876517022904858877d144a0a0c12087e309da438c25f84870ea21f0441c881511ee1d8a3f1c9e50eca42c43be87e293cb27945208b8180b6020c02e808100b201fc81f817b82f658b24f2c77513ca42c2519c7c5107d282e060887693cb029c05487751252086c6d3874a91ef21ac52444ef9416290402d805d00fe0204041805909de23dcb1644ef941629044f284ef014e02a43a587c10eea20fa505c9e502f63d6c51a417b84e21c9c3b7817a93cb09c44f989e5047e0bfc3dc49e584e227cc4f28a4113e31fa43dc49e5843624a63ba8f8a91ef1dac39390b084071ee44298203063a0d12277c4ef0eca42c23f1c62d144913be3b2877b0efa28943168a41014e028c0548f8b09de086c2438da70ea111b684d876715fd0fd6571863515910e760038aa6802f005c65a8bd8836b06d4349869111c106d643d887708061f7c470418b979601f2042d4a71015001e3f1818b1702086c0da8aff000e29f45058aed010a060c4058f5715e9030e2c18bb0800b00a4470897b189e087479c80e310c200147df40858fc606d400381850dd20fd41a78375170229f410e8f1f14162844014818b21de393c43d8559119a489c4b38c0d0d46038c236400784e2435c00390d704e21f8c0da8b81005243bc1fa834f15c62e54727887b05d6156446690fd121221840618085001207f4aad4209890e18220dac3f510f63b8c51982090739030e1fa887b170250e49df81fd0cc202165c08e4f05d60fd443d855921de00a4470892d11ba24644668909069e08bc63e949b0186059404281b5202d0fce01488cd11ba43f448488c310c217540b2439d87e6001e1a790ef170200a41fa887b1c9e156487e88610b8a0bac470892d0dd20dd42f48fe311ee198400389f11b9a526a104cb811c9e0bac1fa887b0ab200a40c590ef069e282c20e93bf06ea0fcc91382090bd20e7247bcb811c9e0bac1fa887b0ab200a487789e51ae511b6013869f201d11ae00f8ead0c110e763308fe28413393c1a78861083a1e8ca1c418b87ea35740c583f50fc620a46f4908310f6393c2ac90ef0d2600a4470892d22020584330891b119a23dc10485e50faa0d3c4308fad04e2425c0c28a1115da1dd47e0837508e611ac06d846d20e234dc55c418b841217941fa87e310f6393c2ac908321de2e04014818b04e206141f986e91fc5062e5c08e4f0faa0fd443d90831bd2062a104cf590fc620a472787d521060fd46f4887b17020824564909703170e740c59499220207f48cd8928873b00a472787d507ea21ec2ac90831bd243bc1a788cd11c243f4484891b125a2184117910101863e0a104cb8100520fd46f490ef069e0e74481891d220208241ba4f8383fa5462104c45f07ea21ec727834f0bd2038c4308165036a50e49df90f304113d661fa87e3105221ec7278559210643bc2748693159226cc4f888dd212e35744f2c3f510f61a4c727855921de0d3c8908f588fc743bc1fa834f005a2794727887b0ab22e6c5c0837507e60bac46688e1121223dc49687e31b5a37a488080b7221605942748f8321b5442e042841b202f3f74a1c4dad95a613a456247e3869e1ddc4f28b9b07ea21ec1f990ef1c9e15645c082eb00d225f446e86e90bca3f8c80b8a09181a36b43f1501787ea21ec1f990ef069e2e6c727855917020bac470892d1bd2405c880c3f5069e0f04a4c83111fb9405e727877717020bac1fa887b07e60d3c5cd855921de17943748fe30cc221841fa8e4f17020bac43d83f3069e2e6c2ac90ef119a23dc470892d06ea17946f4846d12363eb43ba8b3f123e3b1419c905308c610640948f1a9f070fd487b887b07e6393c2ac90ef069e2e6c5c082eb11c224b448d85cf0c6221847d682012936429432e90171f813d6687e8860981b43bc1fa8e4f10f61a4c60682d89b9b393c2f287d307ea31f443d85590dd243bc1a78b9b17020dd41f992b91fc6036c16c84871e56180c48c861d0c923034003803713ba3e0c1174c0d8ab243bc1fa834f1eb2448443049e59b9a0fd443d8e4f0ab21ddc457882921de0d3c62d886117360dd41f9907d244a080446e92270f321c843d180c1077e0f1420a8417016e230c50089e510d61dec6064f598e461f4c8854dcd87ea21ec72785590eee1ba4877834f1b9a316c5cd837507e60bac2f48fe311ba27c48904dcd8bca1ddc37483f510f6393c2ac90ef069e316c5cd83f305d6173c7f149318c92296a197c86d065d1dde498802d07ea393c43d87c11cae445c3bb87c515a6) (ReplayFast.packedGroup 6 0x307600f80990bb20b4c811860722ce14c49358c1c9c073a7c3a883011c053ce60bb81d317453cd62ec86d10c9219e42c187108fa31f4c3e8893c9e6719bc3358a430d122372796c8c311d13bce34286649dd7231c484437f93ca24f20dac8e512790246431809100f900de01b837e80b301640da4005806e016400243f3806e01641f94ee580b243f2771c059244d3b0e01b80591d85092e02c80370495112602c803708913b8602c803721e93b7e01b805921d90b9602c803705c9023e02c808e809700dc02c804a9db700dc02c905a8beb00dc02c85f4942f00dc02c8a16820700dc02c81029daf01648194c7b806e016463d4ecf806e01648444ecd80b200dc8084ec580b200dc7c94429806e016421448d980b200dc46c4ebd80b200dc7754eb180b23ed2757c059006e3eea728c059006e3ac2726c059006e3fc224fc03700b2127a4abc03700b2255a4c1c03713050fb602c83ec9bdf00dc7284a37806e016451b4b9180b22e426eec059006e37724c6c0591319373601b8e4c96a7016401b8b529b4f016401b8fbe986f016401b8c3693bf016401b89de8bef016401b85f698cb00dc6324d8780b200dc6c34989806e01644c44da5806e01648a446bb806e016435d46d380b200dc3694d8d80b236923ffc059006e1ffa044c059006e02226b9c0371f61091601b805904892cd601b8b349ac700dc02c8f9a962700dc02c8b128dbb016401b86dc813f016401b809e8737016401b839a854300dc15042d980b20b6263cc03700b231e20a8c05902a1321e01b8c86969b00dc02c8b4c9a7300dc02c95fe9a6f00dc7724cb5806e3b5a650c0591e65315e02c80372be1313e01b805923bd313602c80371ef530a602c956a8c6f00dc02c8636983700dc02c8ece981b00dc6504033806e01640194b8180b200dca9745a980b200dc2d44b7380b200dc6144b41806e01647704b3f80b200dc8034b3b806e4572594c03700b24752218c059006e10c258fc0591d892c6602c80371d99292601b80591bdd291601b80591d5d290e01b8f34948300dc91c4a3b806e42ba038c03700b201c213bc03700b209da4e2c037138928e602c8037222928d602c9084946700dc02c8a3a946301648814a2d806e3e7a514c0371e71289602c8f409443016401b8ef2943b00dc6c64a1980b200dc7e04a1180b200dc5944a09806e01647be4a01806e01647fb49fd80b23f8a246c03700b212324fcc03720b927d602c8037201927b601b80591fd5232601b88c8801b00dc00648c7806e231a462c0371189230e01b88c293cb00dc59d49e1806e016458f48e9806e016447448e580b200dc47248cf806e016446748df806e016446f408b806e016404548cd80b22332470c05911c101a602c806891bb016446e49dd80b22cfa49ec059189d03f602c803701f913b6b6e8f2d14e5072e0e58a4286c70ea462683a4842b1efc2c58dda828b437454b41338f0a0852096c94f098d00f67118ac480772b4c3468ac480731f046d94037927a28040a2803902da098c0968a11007600dc01e862d0c6227b44ee8ba9141204cc4f08775199d04ce3c28051075e4b6a01ec0390b8a429201cc4ed13ba04b45088363005a27d42e78a0110de051401c803d0c92185c31689ed1f8604cc4f0825d075e1e144bb817d0749191632488ad0b822fdc2ff9405001e1032276c12d142200b44fa85cf13c904b6096836393f218a450c412d825a278401d803706c613b44fe876f217113b60a2803909da277432289ed211e26b44fa4645940200ec01b803d0ef234e410d8ccf1ea62824243877b0e9d13b60a28037007200f432484ed13da3d4c30b84870b8a17fa276c1450c9200e401e8fc30b8a185a1b1c12d13c2280443781450c3a18b44f681330efa3f0c2588f8118ae05b2099c9fd0ede42ea096ca0110de0d8c4fe8a1d13da1db40a28a01006e00f431684eb1432121c4fc812d13ba0ebc0998649211a4b2a096c9fd143a27b43b68145006e00e401e864509d604b424380db1be6470c4fa4133828a00dc01c803d0c5a13ac2768a190c32121c2c889f90d5a192438881330c11287680d8a00943300e401e86191a061ae47bb8a1093d712ac98d49e58c6242923f1c78110b20c84473437f80b233340848f97112622741bf90c8889b420455d4283a78e3b7c226417b859e0b1c0b981690a6601f2097c099013642dc6b540a98f7e1d5c3dc40a593d658ec3dc40a38e9e11e45b940838d5a31b2040c69f1d79009602c8025006e2d0203fc86b1409016602c817b143228e412d87e3146202941418a49148a21ac70d91bc80bb1054907405b82e22e8a02cc9e5144a18b409780a30106020403f805d00b202a402d8a1d2c5a1db451c8c1b09d92876097817b14324c8c51c4a158c9239f24f2c17b143228e43c2812f0eb502960528a1d084651da097c12f28ed24a69358bf69073024c03e412f8106020403f805d00b2016c0978a4910d628aa097c0a508462872053c8630c924b4407a92d8814b029c041808100fe0174052805900b620e4aea846107d21054510835f125204bc4378a2a825f05ec50c80a3014a0e941d683af025d24a60bd8a190106020403f805d00b2016c12e8a2a815f0e9405783ac907305ec50c86310c46285451483af1252218c0b688391bc124a63118a290c3a029c05295d508c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2eb430e85fb0279030e30e80c3111218c45d680f5292a390c52640c3811e1874061819b265e17fca4a8a150e8222220cdc08f1bea10bc2fd87510e9e3d7431887c1175a1d9407a8a6514be47cc4d840c3811e10bc061886702da22247ae8631041e2eb407a819d14ca0f8c84b8a508187187499785ff292a1d1450a408f8c3a2c345828e530c52023c56c84b10186066c304413d8c12036c09e419b81ea2eb42388ada827b1d447bf888881872c145868629011e2b6425880c304e2394c30e93b3000e2a6c304813d069a2a1c07a80db09623f0c43185d9164a1f043a8821b13e60dec1f38cc0827b12c430480db06ee086c3a7877d15b5023e31480c303362c1430e8d4101b608ac1b98193027a2b7c1388e53262626ec08f8b0d09b23c7404786090fae55f20cdcb050c5204f456f80c304e208ac989885d0c3a1cec24389bb2066182209ecb05027a176c58684a326c905561ff8372827b394c582813d01e2394c58280f501b6030c3148b0d02aa2a1c1a68d410c4e2b620aac0c304e218a47298b05161a18742778adb10de098c09a91bb1752225ca0a413d818609c43148b05161a18743048487096212b456c876f045604f442e871b15b62b743c0873f22221f041f387b902aa21bc3ac84f11ff9055658680c304e218a456d8add0f0220a45438155270206146c8919715362dcc5bc9193059e105413387b72a4641b43ae41558f0221ac5f58ba8827b030c3148b05161a187430484b115b208ac3b78db681870a4430e8b050c5229c472980c3161a066c256807d01ea05547218ad915ba121c130860302da04f456d42918c5218745868b051ca629c40aa819b095a390c56c8add090e09843c68733052241745434291934a2b6a130c8bd15bd066e314861d161a2c145388e4315b2055456e871b0186394c028860901ea01f40cd8adf28e217fc56585c510c605b48b9886115c60d347ce8a87075e583a0cdc78d0b6e146a0aac62915b62c140aa93b3018618a430e8b0d14e2394c3c2819b095a01f407a8f890c05066e3c280510c12146c07a807d165e0a420aac0c30c5218745868b0514e2394c028819b0c1203d403e826115b61e1428d85650aba49340aa42618c1203d403e816d01e214cc130419b818618a430e8b0d160a29c472984ad00fa03d45f48051081e066c0a6440f90e6103c0cdc19b02a9103e710933d023a069c0e7842b081d2fa607a816d0c0505560038a9a818718a45388f37276618745868b051c862b640618c3d15b9030e3148b0d20b6055403d8e53161a0144582861d13ee41b45f480c30a3109862848ada82ab01ec7298b0d00a22c1430e85d9204a1ccc0aa8ea71c69055630e8b0d160a394c03d90250e663cdc01693810bb24ecc31481550a7a2b6c31485d913760984782cc57150d1cce2ec8e430e6605542a08d6708fe2fa2399c0510e663a9c78286789e6f18745868b051c86394c02890810bb24094a38906b094603c479b8f0502aa3a9c33c5085965e3daa840c6290c3a2c345828e4315b242148408adca10b01dca689580a10318a456585cf160a01dc03d861d0e36420456f88bd090e21842ff834d1f3a218c0b68a8724d60b0c660508180f618a44018c9311124e04754926b17f22a6a82ed3811d52301282dc78515b508261ff837b2222036c104873aa067394c08f8b0d09b2036c1158fd906ee0dec42e83fd011e1f5c8b5502385560bdc1565021a27e1b82710c3af1c413b166c7845f0b8e188c5dd8c33167e2c942128ec48fc71e043f192e8a02f590c81d50119036278270fc9f31c3d403e6868f1311cd403604e80990dc139c60f68e710299401e435809d25353fde84e874a9fe330e43034feb9002221a7f1cef725d13f0652b86af14b13efe356867d1d513eee4a688e89f6b095c99149fb93f6298a1b1c069128d0d861b083629f6312c48998fc28fcf23844bd87e698f307940ef8c789f5b04d43044f9f887a5b1c5ea4f9ba80a2cba193c327059e0bd44064bab94b22a1c0828baa8ed72bc43b58a749f2724dc4f04f8b90de05b4131875a9f13218c69d816c87274c6c1c98e78890b01dc24282f716e9110e25f83f88477110c11d4f839a5e2b827bec8e521793dee3bf80729eef29f494e8a689eb303d40d34f5382da51f27a0cb8303ce313c2308def08c53ce60ef8c4e9c2b0ad415b81029c0725c4a444d4f97b6353a2b0c35f0ac20052581c63114b9194e3188a5a828f155408dc19713f900be3298147003e05dc2ec811b10e6408c5d18b030a6249240178c1d24d6200c444411b8236194e0a385d90a7a408a08dc147003e05dc04c811b06be158621d9604823700b408d81770ac21ab45d1456182d60a560608b2482d714349ef414782ee051c5d1414f829e053414a83b0828f051c5bc85d903a607440b5902287473a3c57d8aed14fa51e458041478bb22de404d865303a6408c2a0807902ee0f9458e8213267238540e8802d0c0e17fc4348c39028e192c1d184d110e21d741f386ad023615843c193e9005d15860bb933907ce046c2ec860701b600b42b083a125720dec1a694ba8ac32bb46688a7c823705dc04d85d91e72046c5bc83e51746408c0e8816b0a822c742b0820f2c1505ae0bb83df223e14d4640816b00f9046e701811b25c9380e255801f1e7205dc7018c1d1745380eb1890211c05) (ReplayFast.packedGroup 6 0x108c9198c04805f09c48e284f10ab21f0414c882915ca08ac4e19539005e2bcc27d8ac11f66154456d88b1110e0f9c88893c48aa308ac34c8eb10bda3aba27dc9c3241a490c4448adb15ea0f9c1b98cf322220dec42f835106a61cec06d8941090e470c3048607159e18748328d250c2a3e9444e906302060542017c5590456270c1ff87e106e644441bd885f06a20d4c39d80db032a36942438ddd11ba2b0430488f511861874076848b08ce2ac40178adb1c762304309832d13d913c614c8ae509e208ac888916a89e32b941f383ff15e645ac2fc87eb11110a66572822b04e2270c578876b06720a6427d85511fb235f414284f1032e01a44a3856d22d63d3c42e871d09c6407424d456d84e208ac2a88fd91afa13c459387c119462bca27dc29915e20ce457282710ed620fc3ea84fb15e513c618484f089f70ce41158271107a35543e085590fb235f47c28ca309e3270c92d837b040a06341288b9311b90a661a68af10672270c3ba8f1d05322b941158b271a8233cc57983e709e231fc6aa44f1832a15443218069127a25a43558fb30bda13c214ccaf10eea1c9c14c882f1e1a33cc211841f0842086c27d85510ad913ee57a802d0f320ce441e8d550bee1f042b587b717621d4214cc34d15e21dd478e833915de4ab457984fb107a355414c9489102e1f042ac8af5005a264c567929515b61a242108a2a89f72bc43ba837d04e22bbc9568af30672270c3218adb0de232cca448af5115a497444283e709f51bc63e0882d1326303c57a456d95ca0d3457882711e3a270c4178f0d24b627fc6798375083e10840c6821d11ba23344ee8a2b121215b442789c513861bc40168acf148619ba417c3e707fe37d457946f186fa4e2a321c6f108c6065c63244358d5e20ba217c007153d0eee1a690fa8487168434281e70df505660458934805f191c0178ae504560822017c3bb15e600bc258811f02b22b6c323932f0c1242340b690130ea230e410781a5000e10ba0acc11f16060eec57984d91386381421a876502b21e2c3c38acf14ea2bc42e786af0d0e35e46978d03105e373433280ff024a090c4f14435805e2f621ddc02f07762f62217c3e3153d0eee3c3878b005e12c41dd8adb0c8e04f21ddcaf114ea42cc444402f805e1f042588b7b085e0eec61e8acf005a005c57a93711ef10eee5bd8a5d085e2b6c57886430f8212c426c89c30fe22eb44028aef0306388c57a802d159e10d42e786af170634bc6818a8b01fe350c3038d4f10ce05b453a81f913c6199433788d90d0a055c15883bb1b922a7a1ddc34f07763cac50c4d4381b6404c0d28bd5153e0d3c95f442f8962423c3238d430fe218242178af51ce64ff26a1cb7b0f822bcc7278a9f0f8241c4809932f02da21e461c83e7188e203a5bdc64b09624e8c02dd0a1175900be3e084b1101600bc07a864b0c1100be5bd8af319fe30f443c8acf258e05c402d802f204133fe3c384b10c8e16ec7218cfe987b2bcc6d98ada807f21e462c8e0f080a208440f8815007e30325f5d26b1be92fa628f868b0cc92f3e38c81d703de2f3442b8887065646725d1c81f15dd2cf68338602846f08dc7e4403f8d3600fa588cb110a2d232e93988ca944f02d41c2459d8b3a26b250ac7b91cba215a136c1ed0226054a135c26b04da3582294c529036d0d8e1b1849c8c3f187c82b8b3d1b95213e05b818702c51cce8fd8a808ca73bac0b1463b8c7629aa2fdc17307bd16de24c868b19591576307889d13c1141612a956689a7134c0f444d7979e135a278cb3b0e75135e472953689a7237c488447b89361cea222c5a500d2257a171c32305c510ae21e8d60881f3c741224379803e133c435932c86cf0264220960486b311ec3a442a58b3e27a2148c92713c108c67978ade8337067c0e4417f81c603ac1bf411991923da2048c87f034a0c0404881a5085a1032061c0c3011e2fdc4448119292a03d4ac08bcd02fe121c9b7862d15562acc55c9173156905fe3168ab3155e22f455a41198186023c5fb861d0f822214458811929ba42342ff85c510c605b42ed817f0896066c1188aed15f61c6c8b58a7d10c201441a681151526330412a83af1a8508c611890d91ea108c60cd84d90bca023c30e8291270a2b4c02886c3180a2a3c12a83af1a8608c409a8cc100fa45c49e382a5184e135a148c76705221b2c36190a315a2289c5bb8e688523430c8f0889304c3098c20a8134833718c44d88a5714ca213c70e417f8c62023c5fb8b2f01ea067452b8a65188e1b0c5fc8a508233023c5fb861d0bf6128c0bf8b2f01ea33a40ce81a1188e2c0c94c8c6907560464b3f8e6d0d5a1c445d181d50b5e4abc6ed417f8946159c2fd8487011e221445887c101862fdc30e844b0336203407882fb05fe0bd4148817f2a124f74130876516124e9c1bc805124ad09869ee93a704c2086498d90d52006428a0bfc0f110e62e5c5bc817f06b242dc36884451e6a19e40a0966b02b21462148c4a3090e22c45fb85910a0616bc28284f10e06359c33c8291172e2de40bf4291a7ba0a445848759274e21941b3837885234f749d3826105524e1410f911d107d09861308737043e095c6b4426189a609541bc419b8ca626c445e863114bd030e047842f0c3a030c0d2819b265e17fc96c949508122854a07862d15562ae45fe8a948337)) (q (ReplayFast.packedGroup 6 0x5e3be89ed1f86192c02984b10e9e2f644078017175a181c6748211169625bc437902e92df1df44f680170962181c997874f043622dc92e896e901f27b499784b10efa2f6447785090b06577a00bc77d13da3f0c32584b127721d3c5ec889f1e4a27cc00f8017101e3fc200bc77d002e1d742668dda93db12c49dc877d0e9e218c5ed889f1f0125d62ec85c50c26185c0828fc0807f2a9c5528aa114a22a6c4d5803e92df35bc5ac495990f20f9c1ee89e68c0305b42ff8603095a33a403e42a980a20aa43008257002a01c60788e70806b187401a80710c96191c1e4ccfd150e2a341e48a8f005a3b445428a8d12b2377c5484959951e293c0168a851a0603fc5c18d2f09b22a3444589a703ce334c34486851b121be46278f4108c2118c1f388890f8215ec40c831116a21eba2bdc08b264d15b649d8b3711790f260168ed107922a44455888310c21c6c8398a8887932a1c0168a8519fa3b444d380398d0e199428f803880e300b401a8a8d0c3a01c476883c90ada2184545807f1add15b60168ed1115e1c6c5448a8b0ef621ac3ac84bf0af6184a1e4c02d00e219245278a81006a2a34542861d151e15b45458b83079123ee7d288c1903227821e4ca910ee637a4435802d150a30b43498691134e0f2437f8c751152420cb4f844113ba00542b58c4f13c22064970456d950200b40388ed10c9200d4546899317ee1f041f388ad0ee6293c0168a850c3a269c5c18a8b10d633c4198856d106a40c42cc8c4f03c2117420a88e68adb22b44d38fa51142228c21686ad082a29fc30a906f1c2a555c08140718caa00d4546861d023e33f40168ed1150e2a045428d031a5e2a2c25f84c310d601c4533856d151e1e0c3ac456d9e52269c3b985a320722c8c0d6856d017e02f4773866f151214749778efd016515b6086815111f62064a7e89dc80e32a040168a851e5241bc681856d15121c6c79d8861152202fc4418a8f195240e40384883a48635ba2b6c86b150200b45428d2f098612fc2b683f9151d15b6540877904e2269c73285a320722c8c40c8d1d035a06d201cc6871b6625d41c440358c3a00d453380390c92192c5438cfd08e32a040168a851e5211c454889a71a5e2a2c25f886b18321d644de87650f06095c547816d20720e6c5a587c11112220c3dc4471805a3b445408799150a269c3438f290de6165c23886871b6621ec176818f1dc601a44ac83890e3a410a238c68719e900e65458039150e00d4533802d150a21ac23887851fa511c632a8039806a191c5338a8b10d600e437f8da308e21dfc3ac8f891a76232c434896f07aa1efa238c039115a2a4401a8a670ada2a3c5448db508e229fa01cc03514ce23e43bf80388adb1e0c45788f888e301fc5938a8e80732a24435803900fe10b454788ad164e2a4201cca7f10d600b40038a91115a46f4b5b88e71c360c9410a403584e200e454480350fd21ee41718a8b015321ac7d5403580722a240168a850c3a269c547877501522a0423887c10fe244d4548818310ee36cc3488a870c92293c0248b83006a32cc83f856c88e300b45428039151202a42388649149e2a2c5408a8f04e200b443587b70f7233ac171821b0ec61d44259906c88e32a1c138802d150a34bc54584bf10d623043b140a98c8e2a1c0548471151527164fc86f881531f043f88db3152100e60168a850c3a269c3b78039151e2714054864b0c8e293c5438cfd1e32079c83a8b8303c60f9c37c88890f8232cc18c8fd913f102a601c82710e4e1e5c545802d10d638fc17180a8938b00e4547876f0e4e09c40168a85152233e43438a870c92191c5278a8100922a2c4358dd31c7d23e6435900e879310b463a4039805a2a1430e8ed1007213643258647149e2a1c67e8d031b9e03fc1e488ab17123aac53f43c9950e269c54886871b6619943ef8475071100e60168271150a0f245278649150e34bc54584bf137a0b8c76e87b900722a421e4c61d023e195445783c90d5a343454543c9915e00b47688a8b0c2621ac473807f1a1a12fc0e980e10791230617187b89177036c304482f8ef63c4a3b5d36716c51bc6482884e8d3334fc473862b0b1a08ea1b1ca6f005a29f2000c00b00020d8a321c87710f6117c17685571dc5186630c8878815b1084056845c8c3321cc43a816f0c321f54566829b14de1dfc6798d971a09186655d86a1136e1a7c3ee88dd12321f5414d8ee5045e0d4493185e910c106be22d81af08c5154655d86a10d3e26dc4308ee510f113967fe89f085370ce445d833909ca1dd42a88b8b1bce0a6c830911b1966277443a890d08c606bc0f4861912ba27142b883151ebe169230cc3390eea139414d8cb310ea118c0d78551171641844ee890d1bce07a408f893d22362fc4a2b86130c2a15bc09288e5062a333a272c40328a90a6e18c87750aa20ce45c58de70536021c0dc81af037a1084231887508023554507893d11f2190c27084e50c31190e19c87751e3515463ed8b8e85370c6414d855111ca420c49e4551957615fc2be90dc85371dd4346829b0ada047c6aa87dd127a23942bf857d17e2515c309429b9bce26cc55d86910d2615442b68d5510ea1f7414d857393ba55c22b6c82d0ae621e447284011279154619c90611966277443a890d09f707a423144f1869a0dd48fa8c671c76237405a90488533) (q (ReplayFast.packedGroup 6 0x2fc4311915521ba333452b84bf01f619345cc842d0e061c1c2008a6f053617c406d8812880319342008051159a1e2c28c4b99808e3acc56b4b8f808e2b5c21f88ad101d05365fb89930c8e02443014047959e2e6456a8ad3087e1ab45c7886310ce011c5e8814d15752f46431816d0bb6095c3ad876323e24a8a0a6d0dd199a12fc07d87590ec64a4c120827b1509011e4338863087e1ab4537877506722fe46558a9915a236ac6b08b8902da1bfc3838abb21ba333425f80fb0ec609041718ccf04fe0e9c023821b076a08ac0a68acd1c9203325dac22b1af92e3e3568bf9153251f45c74b9995a610fc35689b717f232ac449818915322b44604835f1ac22b3c437886902da2aec7ed908300652e3e6028a849433214c38188548bd70d541f78d7b1d4a0efc12085ea941f0d7c85b819b83360f9221fc6ad082a283c50c843f166d2e2e2e2864517e12dee0f4845c96c72fe454c4b59a4ba2cde0b28a98943754a43dc483995a22b3438d87c3117a0dd45988487189a2e6455d417b859a0b1c0bd80150a5e410441c4a199c363dcc56b4a0f91262b5a503ca8514ae395463b8e4093db1de43b78aab159e005c56649c5832227f2495cbe111c91f560038a988ed7089459844218842278232dcda31b56239c16685e79c3622e21abc65b06ae0e0a1f9c65b0499046e3ea8767136e30b438d952b10c2179c08d402593f20094a9586fa877b29bc5e883af1c7a2b3a153c3dd07ca102c0e441fd915a21b42164165876e001c56a81651cf6105c56b8a8520120d3c1f489ed076e059420c841b06ea0a9c1de81fc854f27b41db81651cf62b5c20b8a8507e621b420a8dbf054d0fce3ba876b14dd07f622b833703f90a9e1538acb02ca105c54283b71cf62b5c20c841b18b6086c1a783e906ea27b44db8463031a44345378f1d13f235543e08acf011e1d2c7e886f30efa1564555906f14310a9e56581650832106c1a783e906ea316c4f689b7159a280c112822d03fa063422b89f9107e2e443eb872d123a21843e1949b01760fca0fecacb136e023c78389c4835720a4555878f1cb22c8a0b2c3e908ba0d3c1ba818d13da414c22d91f518b626dc1df8cdd03fa06ac05b83071256059448389091232233446f822f0b2a0a9a4f6cad3076e07ea4f3c83d106e0bac2a989dc8ed720a4886810e877b1ab454c83e915963aa47b386b703f62b4c1de8415082e2ed454243bd869e0fa41ba8c5b236247d422d8f9906620ef405b8cdc877b237c48488e511e20d3c4db80ed02ca28240fe83bc83f72a640038ad503f61ab43b5895995320d3c1f4837515ae39ec366845b08ba33740c68a3b016e3f923b5cd3f159d07ee54c800715aa0d3c1f4837518b626dc4ac8bf915962b5c4588c6f0ed62b445428d591af6475c62e8c8303f604240c68dfb118e24424acca9912b2001c56a8bf90ed62b5a4acc6e907d22a1420b8355136e023c7b38c5b06ea35ec22d8fd103f609cc35dc3090d751dae455876b101f239c567476b8dc608ec2c3841511563a5c565808f153226dc1a783e92362316c8fa845b06561dac42c87c10ff61fac3b28acd15a235cc7348e6b12791b8e436921116c608ea2efc77715a9114653789a5159d10063b3862308a21f542f380810bca1b3c2ef9137080218622efc76716320d3416b44518d4246cc8ee43bb95ea00b45674385959a00b457642d782160e14145c1bd19990a265dd88e51fb624f20e7c34d232e218483e845f070a3f6c30b8a311999053e00b84d9159232445498a65020a03a431e967f0776128403a8617037a23a44a68a1b098d052e1b29566819730cc563403f8efa21ac00b93230eb2300493f82570996073c0e280cb019a00fc028814a819721ac991877d0eb2300493f81cf038a005c01f805110d6132c12b877d10d2032c0a5c14b029e0a24279874e807f11044358759097e3c4c016803f1a7e46f416b83e905150b5e75c8144851735bc50393d8807f110420a94071ade0ffc00393d8802f1df45ec801713a200fc89a8a0f0efa2f6401f87e905150846437817d10d100fe00b84b10efa27b47e1864b0e9e086c6a780db202600fc16b8b7904222fec1ef42118efa27b47e184b1002e08446a789d105ae33a401f9635265e3f3406c864b20263efc5de42d784220a2a01fc017096227443be8bd9277208446a782d713da3f0c32590130c3a4cbc3a7821b0f821364434886b10de0a2c674963510fa57747df803f13ce5482145c0170efa12c43a784cb101e0a2c3ae42d782fa5b32108c01713a212c43be89ed1f86192c30e932f0e9e086c9dc8bd90f8213643fd880b04222cdc432886b10de11442ef8ea90dc60f7c01f82d72a411b8e0ce8d4e85af0b5c4ac45df8efa2f643fd8b3710d627b49978fc310de005c40584b113a2192c30e874f04364ee43e084d92402353c35686e319d2177c60e803f1c9e5482228c77d17b22cdc435886f10ca202c511801713a212c44f68fc30c964ee43a78d4f19d2132c28484512d2e150c0e9920088a311448208b58966f1df45ec8017101627441fc84cb141f33a46a74211834a353a00bc77d13da3f0c325861d265e12c43a7821b17b21f0426c80170ff6288c3f48a0f041e08341088ba9166e2d66303901321c20f8a5a8c6ad24023aa259bc185282625cc01f4a0f8efa41da4b7d68305a5) (ReplayFast.packedGroup 6 0x2394474890b1726541a0e3ca6f038e2b340858a851576059454c8acf04fb51f43bf8f8a83fb08dc0858a8502ca2a641af8abb07fe37a45928ad10f8238940fe423795a6042c542845115a6029455581c7159a1ba44db81651532483456a8c33164a2cfc3e08559084e08dc4fe86a3044e3f3c199896913ae244c0f4423787fe065465f837a838f042c54286e9136e071c8838acf164e0ffc6198b2515a615644d289fd2a8629ba0e3c16515320294393810b150a2aec56a920d15a63f640e383e724d62b3c0f88ad1214620e43e188bd111e599438d87ad1fae0d444ab41f190de0d7c3fb925f02da3e2c92682cf0f2e59ac44b8e8c838f0294555876d02ca2a6455d8ad5241a2b4c0858a8506be22243e081a114de071c10d81f1117a08dc56841f182ca2a6456a8abb038e086c0528aab0eda483456988890f820684537888502162a141af872f03e208de28281fd82da497c56741f195a62b448518e011c6d071e55d88890f82483456980a515561db47ec8727136e444c0188b310e7e0ff442e871b0e3e125446e837715a2230cac080dd03d6295a0d0c3391e9e08ac69489e88217108c08581a1159a38dc5688abb164e2b541be80a50dd226dc0b28fd918ce2a640e395811caa07ae03c864901ea182486084b68243319c1a6845d06ea02b409080b503d2394448641c798ce0d341f3926b08ba0dd40568547024206342b941a18216108c55d89b702ca0d3454c8b3f1c6e2b5456887f11bea0f9c935837309662d6a085cad302162b549068b36814b0294567414782da09f43004107a9ae16f46e040c38f1608da052c0a501862694061804715760e5456a87810b7602944378017159a1ba453789ed220e041c59287c1219d041e56689b715a203045058c7d028e39a2061c0a51576005c3238ad3018613bc80d8a6f020e29bc569886f159a43ac3928ad124be05b40a582cf2c2e08fc03b8cc0820f005c56682411769030e0238ad701862b5400390ad1531030e4568d0c814b2aec00b8acd0c8e02943c0878515a629bc5938ad5020e105406140a5957602940d08ad3038e07aa061c0c31e1a2b5c1f38bf683d7005c5668b2715aa1054323804713262b5c1d58e3715a222248c9926b089e07146dd41c7802e2b345428ad3164e2b5420a8647038e222c71b83ab15a22d143fb81eb1f36355c52b41eb90c6219c193816c838f005c5668b2715aa191c56b8bf7115a024459b96fb0c11068655d8047072a2b540e381f115ad02965428abb002e2b344db80a514de041c56a8b2715a6059c62b8ad682cf16ec45787e2820f191c023839515a6030c56b886b2439030e19c89ed008e3024786846107ce075c44487110f82041a052ca85008e368c56b8c091aa2005c56681a10b762b4c5938ad5181238dc56880a517122cda052c1a10b762b4c6048017159a2a1471b8ad1164e2b5408785b50b5e164402386470e1a030c22d832b02ce28bc4c0825b014a2c6a0b3c1d502ae366c54c926b02d25602061c3e711121f0441f84591f12180c7cd80db0186059c52b41a18c8e011c0fe8ad5072a1c443878ad303ae22b456b8c091c6e117456883e72b0207ac0d0813310c6180a0fec017159a2c9c56981c715ae22bc4c7903a838f2a14085c9b718ad011e356804702162b5c0fe81c7159e100456687810b762c8421f910717f230146c7889d15322a141af886f0b522aec3238511210e163470c8015133a0eb41d38ffb039a16f40b683928b7b03c41da45a9936e171c311845f0511100600b8abb21ba301425f8a8510de0fe20e3cacf02162b5c55586ad008e301454281c7080212f64d28a6e838f042c56b86ad008e07f45558c05150a21bc4db86e91d8a2aec5928bf915320d7c447889d1b1e21cc590843f14ae192425e856b002a071c0e681d103e63b5225ec82911d2233c47e89872132209425f879907f20302200c77902162b5c356804703fa18b46028a8510de223c44e8d8f112620a437480491fe616a447488cf097e2e4c4c383f91e362094566845318f907f656a810b15ae011c356920d16c5046e0ca855905d627f2085c047115e10fc40740c9882e17aa023c10b15a203240238ad715a6059454c81fd255a2b52085c10b0c62295c3168aab0c462aec30e804715ae032443688a515aa13bc3ea886d085605b43018e6301e1042e567804715ae03244368e1b0dae1ab4132810b25363e0418184bf2802120486e8abb25fe1eea085c43f0192011c56b8e1b04ca21b436b8ad30d5a1ba4566810b115a2b546da8a9906be0eb407d8a0f0c2a0b3442f8ad127d2420c08d410b8192011c62f8ad68193011c56b8ad3087e2b3c0648acd164e46bc56a40c9808e2b5c3568a8501922aac3168acf10d6042c52b8a07204e3652085c6ad15a6011c56b8e1b150a03240858649155618b44db84010c2617145c58ad5163e2a646618da88803386c25f8acf1d1605b43b182411af62a647e684bd1695042e555862d0ee641bc18289b7157643746668acf097e130c085810910d63004474876314de230c12083390b790326542804715ae1b6470d8ad3087e1ab44db8b8f15aa2c7c54c8b27159a10042e288631c8210b452b86ff01922aec86e84bf108e2b3a064c16d0e860b24064440195a62e3c56a8b27159a4cbc0238a85171e2b544db8ad315ae2c7c54c86ad1576)))) (q (q (ReplayFast.packedGroup 6 0x1f045678215800a2b2c00b8aab1e063ed453741fd800a2b2c0b28a9915a6023c43385c503962b444db8acd021e02543e1893b117a1c947ec821b14de2b3c0c88257150a086493b834d165a4684158880d11ca27842a3893d126e0ff40f2852706ea118c3d7819510661bea0fdd24303f5072e0e58ace83ef067c00d41cb803e0d9c43581cb1b46085410989bd0eb647c4268938f03ed072e1b3886b003e07f420a8393077a2dc43db8a990f82072c7278ad483970d9c1c68415054e34341c983bd0f7e0b2c5b881cb0f6e12fc0c88a85000a2cbc43f844712ea07147ac43bd86ce21ac00f85891bb613445d882130eb607de0fb84fd0c110e4e1b3819107162a121c6cb4b2742085c6ec84dc86cf00145658ad71c5e2b5c1b38a851ac22a640028c1715950d9e153801f133a03ec00292990b8a419430a42a7800a023a0fec21503a6084c8f892ae83ef2cdc435801f000a2b2c6b08b71059e10549a88589042a1ee46869273137a210412b8ad3117229bc83a8b2f01ea295a0e3c1cd06cd06460e38ad518660644356886b000a023c0e38ad507fe07dc54c843d159626dc34e869b03fa03ec30a885f0ba6174445183731b4e12f445c41fd838e0a9c0fb8a99087a0d7c4ce81fc854f001456a828b967230ca0fbc0050bbe071e0c8800510d640340e381f702ca2a641af83ad1c321d8a0fbc1f7071a097453782630482071c0028acb0322403404786ad136e059454c8e1f03fa2aec5f8824b15a61dd419c827f043a08ac1138acd17ca1d443a584870efa360c2f98aab0d2a41bc0bf424b9156239a0fec16d169507de0e3819110d61ab40b28a9906be0e9c07d8ccd1a7a2aea0e3c43d166d06468568b3680c718e403183fd1e9203ac1bd885f06a20d4c2f985f1092e12240c889e508c6245419c822e82173f64085412b854e0eb2085c639092e012c84885f31a56038c2fa8c28814b076c080812a808f23a41ae88c2800b042c56a81c7014a188c2e38005136e059454c91b5008e07f456681f724ba2014456888915ae0f9c8a1845d08b6313c36681ad0c2907f602380a5038e001431191b50216171c37489b71fb230a48828ecc808f011c54280a5038e001431191b50b8e20a44db80670a8e07dc566810f143e12648828a6f049642442f98acf01c6365c2fa8785155507de00281651532042c56a926b038e22144568ad71c6e37d45684047814a071c0028623236a042c56a816515321ba46338d57069a04248fa80470a8e49ac0fb8dfb121a07f444288ad15ae38dc5f58ad083ef00140b28a9902162b54023854724d602940e3834d23ea319c08491810c4646d4b0081f715ae450c71b89e115a237d40fec829136e2b3408787d71ca107de05280050c46011c8db918102162b542e38829111622b45ac8acd021e1f5c5f386cf0bee20d2023c0a5000a071c1a691f51aae460431191b502162b5402386e9136e277448681e908c2313c8a18ad7115a343456741c783ee001441481fd1166105402381c6837306e414541fd83ee22b456b8e7b084e10946048873014a001431185c70dd226dc1c983e710fe10249358547077a2b340fe8fd9087e30a422443bd8a8e21cc05280050c46171c2f286e9159e21bc71483bd0efe1df40398aab090e062469594cd13c2254c35343bd90de1d2c5eb8238872707dc4568ad7181239ec1af8427014a001420a8623105217941ee88890f820bd4567886f03fa37d45d68e292146060c4b78f970eca0a820fec1f7115a2b5c73d8427084a30240528005082a188c2e38829136e2b340878fd90d9e0ef44f091b308a627748db883e83ef105402381f71d6a2b5a0fbc3930802042c56a80a5000a105431185c710521ba44db8c09084a109c73d925d24d62b3408785471fb20ef4912843f03ee07f4224c127168e112404f443fa99a03ac39a8c36877b029400286230b8e17944db86cf11ca23a4889822504560ef408d440187ce0e4e085888515a9042e1ff887b000a02942f28618800b2b4c0028a8502162b5c195c8af065d042e08580a50dd226dc7624327945221841a98da5046f55b42f9410b82162b520fec5ed243630a20fbc5ef0e7608b4614410b800a2a1456988b11d2e2b5c085920d1cf5046e3118127243617cc2aa8491127a230c1a98f4882172b4c0028a8511623a5c56b8893241a2562002cad302ca2a64002920d15a900161ff834d014a179461988790d421a7c7c78cf30bd20bac0028550814b011c37489b7014a2b5c0858ad507fe059454c81f715a622bc1108a8519e60d34619887902360dd20fbc10b15aa059454c8abb03ee07f45428b271f1e2b3406d823710ce2194588423782162b5455d81fd150a2c9c1a680a515ae011c5678b4b1b4605b420a81f90ce507f60b28a99014a2b5c02390ac83ef059454c80a515ae011c0fb90ad150907de55d864914ae029456b80471aae10540e3cda3159d042e55d80a515ae011c4c98bf7115a0f9c0b28a992df60884494840b150a15941a6870f0e2a4ae4324886303ed02960858a85159e21bc11b81c706720294555877310522aec3748fd7064e105473d835f03fa428c6b08c6a83fb1ba40528aab021608dc3b981c706723f5c19384271576011c88d8cb30b2216643e088e917263c6c0248a570c9207f456a88890e220f9c27c43278446224c5e184610362) (ReplayFast.packedGroup 6 0x5602224d5f327f9111e2c78014843b0874462409b813602642b0440195b63e4456043cf989e118cb0083fb03690de6292851f06fd0a9e33786ed0cd90a2e014822d044a08ac7bb828b134a31a45d38aa700862a4c1f48cdd15f60e640b08f2b0852164c5a0428b95ea52745d3421599421f948d881e512f6109c2128d17011507ee40c95f482cb407c37a893d032a0ff41ba40fd845645ac6a0837303262e4204ac6f31e1254ac49e400587fe30cc43c869d0d361f4c59f89dd1282109407e400182ca2a640028ad50516025400089b7159e51f46048b3e82e71fa43dc8bb90f6e3a849984005959e059454c8001111600145658173082a30241af886f1d52223c0fd8acd12e251f42e280951a42113470f84bf207e0c0c3ac90a317ca1df4a20900083f7000444580051d5205cc2118425159625044db81fb199a171c7cb910511ca23a408d88fd01c603a408641fb8002059454c817318122aec04a947c8357169c3798f090d510646837876d118a291c01182251e0e28820b9c00515962efc00041318172289a087c41d24662fe205dc7750509029642d9184812b02540b64025867241d478c83e71bde284a000cad7000a2b2c4db8165153205cc56a8acf03222a141a680010e4e490c569810f01762aec05288610b8a00940fd876a814b3f643938ad7159e0644542834d10d60014565816515321c6c56882a70a2e07ec43491a1014a128c23c96b3155626f43ac83d52a6609040d58457241d029656882a715ae2b3c0c88a85069a001456589b70c0e423495c80db0c3a0f9c1fe958101ea295c0f380a513f220d437c857f0bed00960028acb02ca2a640c88a85069a490c56989b70e4e043c05d8abb10d6171442d81fb004a17141a68869000a2b2c0b28a9916f22b44393810f15a6216c39b84870b8a3f644db80bb1576181c84692b907ce0ff4444844b1932192c55585d3092a3b82012c737090e0644542834d000a2b2c8d08fd9136e2d2c303908d2572036c30e83e707fa560407a8a5703ce04c4052802513f2259437c41fb8f821f0c56883cf169502ee7a48fd903f6140405d8a29172107ee7a487671fb2140405d885b0b9a369439b40bb8a0218d44308ebf1d861c7480e817f0be5000656b8acf10d605cc56a8165159a0e4c56980bb042a07ec5668bad000a059454c8001002e05b40fecfcd09564994aa8860680032b345d681830fe22b440028acb02ca2a641c98ad303222a141a6886b157607f467980ad04360de4000833723ea3c74a99841514de42a45558be50efe389c5bc4379869a0dd40718005159618d456980670b421a5437986ad06f246949074379800a2b2c31a89b7040a0c2435b8d6283fb00145658abb0c6a2b340c88a8510d60fec00085a10d2a07f437d8aab08aa2d749074001957606445428005159626dc49e88dd089e2464232800108922792000c6350012038c7d985cd0be608bc7818000842b2b3c5668ad702e62b5410a84010a8e111c1fd8378888f0644542834d19e6086c3a583790efe3c74537440182ca49b454c421595ae05940b98ad5159e2b3405d839315a621ac0fdc1fb042a348205dcacf159a2b5c0b28a9902e62b541c98ad303222a141a6886b136e1f0405d840115a21f243e3837903f207ec2e2809510c22aec3908f4906fd0de60028165153206442008ad1088e113c854886b06f24cb2227c191150a0d340028165153226dc7e685c502da023c6878abb1ab246047a4824486f321ac1bc848108f200545a5848f08820f9c8b388a888932fc46874447800a42a425482d2880321ac3db91930f720b3c996858920da2ec47bd8e1681771f040b28a99159a0e4c569886b032202ec56887b723261ee416780b308fe4cb21c9c86b1a7e20bc12540bb959a1f0405d8191150a0d340b28a99136e1f243e388610f36100455d83931f9a02540594401801600247a48ca316990e4e0028acb002e12ac5558749262e1dfc53740bb83222a141a681651532171405d85cd1f9a2aec9878f26847310f44368be2839722ac3f58c9724d6102c5b38e8682e700145658ad707fe0a2c2f2839302e630cc43c869d0d36001456587c115a20ffc4398ad7136e2b3c0c8886b0f6e2a1428e834d124213c405682eb082a107c47089dd1152228c4f089850d5a22e42cb88290986208c2c0417385162b440e5887302ca2a645558b250f8208e45668b2715a62b3c435878117e61edc8c980b10eb21104265906d1c7205ca1dec353118508e6258879f0ea2357c11c439395ae2b3c3cc83ff10e606445428de915a60e4c61d887887271dec1c9428b90e60014145439387fe2c3a1c6c99d163903f607e86bd13c10d9e35f8f17111d03f607e888e82e736e45bc83df07ba05cc1668a2e8597192c0a342a7839605b20fec63f0b46210ca9941fb99862a6204ac09515aa2c940e58ad1012a2b5443187c118761f145698acf0ef63fda04ac005011e171404a8ad720ca224c30a8acf082a3024095c0fb133902560fd8ad3000a2b2c04788670b8a072c568801f02ca2a640fe888907ce49ac2a3812b159a043c04a87c3127622f43928fd90436121c5378acf0322095c5428219069a2cb41e583751632481c0f281950a8a1bec2c8961e8257059454c886703f607f444483e710c649bc10d820f041a33cc542843d025507f6569886303fa)) (q (ReplayFast.packedGroup 6 0x21043ab89910eb5025e04b816f8f822c942858af2812f0324016800110d642a40b78759097e025c67688a90d5a023c6f84097805a21ac06490a902de1d5c5b88759097e023c70987c10a160004b4d8b7901263e0c43b8b3902da33a473c80fb012d05be435878310824e944508dd51146074c2c58b71109104464358e8481930cac457816f0222149c47388af20762bcc54580c9153d05be4578c6e8223044403f9363005a0004088807f0b9e59e467680cd15ca0cac5458af313861f043f087df1c4a1edc29c852f016601f40c1893d069a2cec4304111805a0004457832b281a033c2e78a9f15160d540668ae515e6270c20a83ef0222386c00a81a9038a05bc43c89ef0fc21f7c430817b8e3a1c7c122416f96061c5ca924111915e0caca0683db019f00b468681d31c36028419289bd0f7e11fc6ed40cd819a22bc3f487b713e200b499885b31762033caf1801508825312067c0cd115e1fa44f893310b661edc01685b91a6614fc87480cf0a3a229c63786ad0dfa11644458c91005a00040b78664819b04440e589f1059a1fa4712808f0f6e147401680011052033422080150a72160c998889b0a2e17140b68b390cca161475b813f970a127a066c11113e21fa471287b702f6033482587510f123a7a066c111019a27c43f48e250f6e05ec0168b171762157c5bc8a1b0b1622a40778da310c639e407d808f005a000468386af15b5033608881cb011e1fa43db851d0e4e00b4000888b0f3220a40668c91167219944cf85851d6e190c2f740cd819a219443187e90222072c5dc81730caa226c59e40cd8fd2044471280cd177205b432a84590a2d03363f487b7022227c4712817b059a04fc454844107960f5400a81f510d214e429780cd034e286a09fc111039600b459c888b19221fa43db851d00021ab433241118fd21edc4f8802d02221e1c3a58761209504463f487b7019e3a8428e89f1266222ac088802d000245e4016800115e61a1c56d4111856200b4000858502221a1c32e94991535044635789a8819f21ac1fc877b1195030e21e835f10da00b4067809901860eb45ee832307ba0f9467d819f0039030e436835f019e21a401d886d005a027421e8a0f215a4034502832319720b24000816d24420ebc06140cf805a033c07d8001215a1ab470d828e819f10f41af886d005a0eb406782552c0a2fb467d84510039033e436835f10d221b41af843d075a00b40678269042607dc5f683e4819f0d7c21e802d133a581406b811105a60f740cf80ce822310f44ce835f005a01dc067c0cf0039030e9e8937f24f22d9201dc43d06be21b401d83ad0186371c1708bd50646382c15c811104d22d2c3a8847d01ad044601d835f087a21b41d680c31b8e0b8419182d300f601dc088813f04ba551a088c35f087a21b41d681112526327a067c1c72159030e1af843d10da00ec1d680c304260c8c1e996048187033c0619648819f030c01d80cf10da0d7c21e83ad04ca15ca067c03b01860d7c21e886d03364a4c1f2819f07ce04fc0168bed0f2a07dc00e80d7234622e499780ce8337030c1af843d07ce21b401d83ad027e066c12e930a83370d7c21e83e510da00b45f681f71c3e1d2a061c35f087a0f9401d813f018621b4502835f087a0eb40cd8111201a42b20cdc86d06be10f41f2802d03ee0734454411190da09a41fc877b215a163492491868187067c405886d140a0f9c1af843d074e0eb41d78255082604440b680c30caa2cf2088c02d25ad00ee21e835f005a00ec0cd83dc8077115421e835f10da00b40e490ad00762814806403b86be00b421e845503924e94191803b07be0f9c65c90ad0d5a03ec09f888b11721bfc08883af03e648843018c9128ae1852088c02d076a044493280cf90f60a6c6d6403b805a0d7c21e8455039242b48068455005a033c0ab835f087a07249d290ad0d5a04fc43680011116281437f926527fe3244334803b05370a6c46b458788fa1d420e4d60505a601dc0e44455887a0d7c0168587059211522c3d34103ed115622a8e1b2159115685680fb057f1ab40168001051f023c683413f887a0d7c436802d000216a4856813f03ee0b241098e1b075a2b849d98e66827f10f41af886d027e0eb41478dbd2c090a3e1af843d10da04fc1d6828f04ca2bca147c86d06be10f409f93a5215a16a400a8e1b0b1a161c15f83dd033e15cc1fc880b051d0afe8568e1b0b5200542c3886d06be10f409f93a5005a0b4c7058077051e007406b8b4a827f10f41af802d08aa03ec85686ad0b5210f41af802d013a283c19182bf197216f477d80cf027e402a2dec02d087a027450782bf08264e94016843d013a283c1918cb901f642b435681a50b9a044409fc13f24ca16f22e6c0fb2442403435686ff0c0616f66668ac683ef0f740fb83e48b5316a40e890ac8b5310f41af886d075a42b492481cd12d9163e5bc85fa8aff1ee40bd87b6851f0e9c1d6826925260a3c42a88b88ae7228c2f388a88ac3239c2f38da28aa3233c4c34527915e405c50244fd8c963ec227ccf1d13f100860108ab489bb00b400044d383ca3ce225ecf330d0a19aa187c22308c22f0c30784d28573083c187429185220ae2254c34d1a6d12262e780d08903042450e4459962e17fa22ad6050392114603b819f1849113e481893c889b052cb0b823f00ee) (q (ReplayFast.packedGroup 6 0x1eda420c7ef0f76074ca108748907308cc12b814a8f5b14ec92687ac90672074808482f99ee37f4808888e90471ab40e9480f901e1eda409c7b72cf2203e29a807c8fdf176437e8d750ead1f560788e788f8b3e5c6c889e08b87170c37940ef82e2311c0d382c101de14f400047bb97a60b023d9c7db13b91eb6160879f8a761e362f581d28a2b05c47ac415382a6145438947798a761eda314c1710001144e2e786291c3a22745f092311f4a3eea27ec9d10a26353c3cf8bad19d21194258878b0e9e086c06d801709fa2f6c99782711ca613641bb899f06960d341a88353118a234c027896b00da1de2289c01709fa2f6c289932f1a9e404c06c948927fa1ab470e86008ef303645a893fc8a27137400b8af3002e2f6c5778af10f8a4cbc61e44fd8f16005c02884fc869321bc94c902f1e8a3c9a194c35f07ca05dc0bc80150a26097c1a483288eef49ac1ef45ab90de098c8f8801f263659aca3e8619038e22241e9926b043216ac87844b5a8fa11f46d884b48ed71e241a088528ec30f64057475782f2180217cc5bb10ae214417c878d06890c861908a1882931dec43789a507f258f40fa885482771c5438792e3029204ea3a1c89d1d9d1cd62d985eb0e291cbe1ef88670c0111fe23f904c8e2f121c6884107a636041a143c48510aa0a1c44f470d88fa35b236acb79002a5a44b4186d48e0f0b040e947038efe096c1a0875d10aa07d43a4429186220a4237ec4ab0e911b462a386d10f651bb62ec947c8dcf05b4937801f041a08cc1da80d28dc721b426e843d10d205b4937820d041e22241d683e50816044c00d46d582f20f92368c2b124d60f722a9c5530ab2266a35fc7c90f8e24f2351cbbb012d169e2d386f28d3b03a47a48ce7004624f439a8a290be51a660e994b7000119fe7a38d672a06180233ec64b179519eeb02900d0c01077e0f281df036919e666882bc8ce729840f38ade87af0f5c53c8779156919c600c8ac481a70d8406983a88b372834531419990d648f42b040cf90d622b497c80cf11cd063e69785cf031e3c246aa911b17223e94764418f9a5e340c2cd85a1098e252c46289dd016a3ef40f28689031e0662269c2e304ce1ee43df801f0fee162c29f41c98ade173c263894f1202072408643c38f921f1c0f28c7913ba23021aec63f0ee62c8c0ef85a31e121374794888b1a5e130c1cd8d390bee0c6494a42dd8b4618fc59184d31e12077c4728b911915076643085cf09b906c620d815f07860f0422d845d05ba0adc42f835d03b206c41bc866e8c4f33fc16486268cd71d243a8878b13e5134e2d186f91e52134a32ec109118900e62e780388caf02847d5462f84c643921a1c8370aa620f2154c9db099a16ec28883432e0a0aa22f4c1ef0e21142e32485d90a1505ee42d817a8bbf1abc2f4406180c2177a091c62f0245000e1a8800289cb1dec27240918122264a2d4c85d203907de0fb85a881ef162c07b458590da16120dfc1db037d15fe712857e8c8722ac34c461f8cae1b9a00dc6570035007632b801c8303195c0c046198cae34822a1c6570a8514fe32b853e8a8b195c2a240018cfe0002300c67b000105e60bc800081e703cc00045378a6e00020b8c171000105de0bb80008bf719c400045318a6200022fac6d5000117ae36880008a7714ec000452d8a5a000229ec53d000114d629a800085830b0400045d98bb200020bdc85d02f517a6341861e8bcf009c76f45df8aaa17d2044c34f0111176e5cf8d8c8007000c4c645cd960e3b1a04fc09f06e913963f484e48b7b00a44f3409181222fda2dcd22b1ca116a64578fa88b1f00ac61b40f78c9a03da031cb072cb1017e02f80628b0b0d7c7cf41bf8d8a06fa2c1c86f1a79149e31e8d148a1722c474d45059606570a24fcb032a29062e323818a88b31e2464f44558b922fa20bfc02702fd11462338948889f1de481e410397ea040a201c0291b4d0fbe0158da487b700ac65a403f853600fa1b2c3650a090cae0148ee4864b218c3ad42d386be42da164c64b0e850afe3be8f60857321bc722429b8f0a25da147c6471b7509be3be88ee84db19244bc42698d0632c2132c5db1a890966436960e83ef22ac74b4043805a010a0fac4791c6105f6028864d04da0974028817c819301443c280c883a719e400041c78cfa00020bec17d0f0a4b2c064825919a9033645582210dc5032612e817d184e408c8b88d9e812f250444e88e4805b025c28580c9019a00b40e3800083933ef433441c795b6270c5798ae50d0e023c2e786af10ee21ec3f087df080624f41c486691f7a2cea088d31f150d025e08880970f6e072486389bd23263894435819b0f06099c85682410eca0edc28e850b019203340168001011e071c4e78ae115d6161455b8a7b0b9e19943379215057e3ca434481b31f7a072e22781628393025c08891931c4a1edc435850b005a2fcc3c08e8104de132c676906d1c72163a0e3c0c9011e025c0888e250afe464c3db851d10d60334016800103361e0c86389bd04ce42b45ea8b250d5a0f9c43d86930d221a1c72b85cf1a0e26ec55687e10cde02f4837910506fd066e46587588223025c3db87b910d6142c06480cd005a044449c807b20da1d643c193e502df00b400083ff172a1ddc54d4111812e1edc5d490c71379025e064802d0fde025c0b7886b0222) (ReplayFast.packedGroup 6 0x224c3568bb7070f176444f42af834229f205ec9ed055e52544cf80bd1bea0f9c4f78a6515722bfc549967f21ee04141a682b5070e43e42108205118902f6a4a899f13da0abc05e89ef15da299457f8a930fda59fc7ec8b83056a041420f926b11ca2d242a3893c93df27bc4fccc69176d27bea4a926b168a2edc77f82b50a8e0edc3cc85cf1c3a1b0c5f08319106657cc49b854b9b0e3fbc3db40bda92a267c4f68799055e21ccac088851112060c3e0854b176e02f4634454b9bd652545768a6515722bfc549967f1fb22e0c15a841f163217dc77840bd83061ba42f280bd176e105477f8db902da180c38581a702ae173c70e86c317c219a4419854b12a61aaa05ec18301b6404c6238ce908ca2edc20a8eff07be0d2c1ba837705d2173c70e86c3135a21845f0883307421c7c46289dd017a152a4f6c2af13da25643f683052cfd27b615789e792b212265768afb09122a4a157c5d9055e279c6fa87f113521fb473686ad0c021ee40cf82f30819279e2ec89e713521fb473686ad0c0222960e990131149279e15785d9110a56044eb87ed1cda1ab4300819d03a5275e2ec862902e23ee44e8d2ff0c010abe4e882ae87c317640d2819f130e181a157c3e10bb201541d98885111224645d6880713aa404c0b880450c0e31a437f84ab0e821d1c0e98541013a0d1c15787ed12d238dca6149d58bb218044c392fe87c30f844e8c9a9136f31a43f689691c6e26da4d4c5d924d624645b3800f1d8200021f0cdeb110a22243e083e118d21fb44d48e5a92af404c300445385222dba1f0c3e11502294c4e68ab887c337ac4db8919101a0bd416d844b0f82176422989a9082a31cc1f0834b20264ae44ab8602935326a44dbca5f151a2bec082944718cd114e36f89a91dfe114c1fe8837107e59d440b859f1526277421049a9ad0259fc734871b11222f0c71b848b0e7220845d08a61044a040a4cbc4dd0d5e26ac551835d1529265656c8a9b150e132456e499195c6107454d45978b2e1ac437c498f81fe361a15bcaff083a2a8a0edc45b03b611720f0cbb714c9076e0ed81e0856b3edc55c84c30d8237c2073cae915462bdc0738a8e856753e4551415d86aa0efc1e095ab056e0acc15a815f02ba2d0475e893d0e42239440b87aa8cff176433f8602808f52546f5899f12d62ae45328aa7037e011a012caf115b62a7c53a802514b92636b3587be8a8714243c292730a85261e0008f470c010b0e1618b97025e006a4bfc97f132d26069dd9213176d25fe5e6888892f72efc06c497992d64e9a33fc5d90d3219fc2ff497790be19b24bacafb15da2a4c0738aa692df2accb6c8af692db2a6c7d18d22808f173c57f8afb15da4e9c3e18ee716661b3c24581fb008d25ae3618bb717f24f048b98aa28f1b522470e45378a6e1e3223ec47d0c1125a686f8aa292b31b0c8f043238d664e62170c58505c210f46e383231c1511f623e8eac92af1bfc7dc81d291d7066c3db47b194a22ff4532478f80aa1e3c157475f8e363b4c553411795da1c6c2e2886106a6291c3cc816d03f2274c275811714fa45ac392822b0f821f3457f873b1112220445883e715c6023c832837b20c63c1c1bf4117822a0d34549835315da1c6c08b821b0e721f0c57f8379934a2bd208bc16d04aa2bb452385d910ce218c2e2821905620de493583cb1bc20eb41d780fb14ca488408b8c350c6237945718617241a0a3c25f8e9515e913ae622928e86f31c6c2ec816d03f217142f289d311121f0473487b10a4a0de446189e5030624fc5e689d515fe2bd431681fb193a3b6c5c643659052191c0b6886315f60494576823311121f047a78af514fa0a9612b91e8846705b4433886307ce08cc06d8609095a49ac5538c5b1d56086c53e8af504ae1e1410c875f132a4822119c37506f6334408a834d043629f41b28a92824b2bec3f881251572191c258813c824b2bec6fa83e70fe205b42ec886710c6171431682a509ce13ac30986170b221ab407d812508ba118c20a833914fa08cc6ba929324de31a2092c1d7024a4cd438842a58e4e2bec0fc84bf0986130457a92ef14fa0ce478681af054a138466780bb04820c5410d814b11d204544758860854b2bd441e8319193a17dc68f82a4849f205c57a824f106a446c57687c11a2629f2182caff157218b43b98af515f60edc2e7830504ea0a9440b85230d82130c2cc858084eb06f413a4305882a2bec57f830503f60cc420f83150f822a4c4b8835f28fa29f413f821b24de161c30c80d72c090a962e7862d13a623a44f088e50af62e4c1a68d0f1e56231408483870c2a185c1268f1d054a0ff406f8374854b1afc1528a30929321bc13e816d076a098c1b0492987ce49ac22d845d0a8e07860f08c4e9233176448a9013000218042af92fe922b176430186070dfe157c0e949139566222c4e38add116e2fbc4148214920325fc3a848ef8f822e1a46bc13101d9234e35a89e08843107c21044f1a36213c2465c7670fb21f5c4e384dd0b9217cca66893d01c62cecab748c194c222f452f48b9901a229e03e8603034a2222057c0af07bd1426251850887c300045b583e0833b1764ac08df5033a22967dc860691471aa4450c8cd12cd227e44088850602074c3008b672b25226e29d81d290af007c7448b7100f214fa424c17110863a240bc48438a7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27404c85bf0c3e04ea0a3c045029a361406d81a5193212dc0a3414d803a011409588852b02222403c8077029a036c3038603218a1c2c00f81a70302026416896b2829b0074022812b001e051c7dc8ead08f2007c664814d02bb1b0c9dd414d86063a0a0a3c045028e0454b768aa6828f011400e812b292a2edca4e800f24be4a641a584650b9e2edc6f986c3135a2eec430949f097e227438f8d41020619dc526412b825604bc2068b2f05e622040f5860725fe255a097c1a5033e181c7dc8000825722140238fb9033a2742023c69903a61bfc3014045803a003c023804502da0b3c05e840b168502f61678db905a610544c68bb715e9011600e8047076e1e64a4a800f28fa011444483e724d6102c2a38af5176e02f406d9013193230e42ee80b3012217fc2b1812f1f8e0054388856b0d5a2274095855c825f1e640d4837510be1b0c70e8bbb15e22274419812b926e361a048cb890e161c2437f8090817b003c00e804728fa01144448af50816181c9308fb9249a0d7ca4a80bd1e4639e205ec3d32d650246444840b24d6404c2fe905f0bba587c297801508760752022c01d001e011c5c487f9165e2d143fb8091202605a430390c51f7211e4b598045059a1c2437f844681231f046f5947d06be177462383df068e58ec20a8869212a0e443c78bb715720abc5764047971226a44eb9580803b37aca4a800f003a27b402380bd0156439a00ec01d008e176486686ff114a275200ecdeb292a003c1af80ab003a22044448709135202f401584870122181a05ed495274e1b0c70e89ad1be6173c44e8f6d2cee3e94260910502062302048c88924d6151c20583e7202617f464c8c392c3e02442a2401d8f821b7c00e40ab8bb205b404d8bb70d8626b420a812b0891026e08b8afa803b112c007835f003a0f9c4d4887f24d65bec2a385650c0e404c61c809b1f8e1c5430f8091813a15acb028415212a076c0f0401d86be007403d85670c0e404c61c85e2803b0d7c03e82f507c60b4c0979013218a007429b400f81562fdc4c988ad001e2f340d180910c8e449a048c0ab13262fdc0078d6529ea02444c9864908fa1912048c0ab001e538c906822929ea264c5fb8d651002220c1f38e75140602442e288610bf21c6c0fb8a768123181c862870d10d65ac2007c0ab115a264c2e08bf709ba02f43238147029a0244304801f10c612c4256800f01c201f4406853f03461c4c36c8810817b02ac4c988ad17ee02f40678b2f168a1fdc0d18f3d0c925ac205ec0ab115a264c05e864902ba2eb4402838e82bb19140b688670c9222b44c985c109ba2034866844b0aca1b6c38781ed0dae386c00d8ced16d102f605589930f822fdc1f388ad09ba0ecc5d280bd175a201492e81a31ade08a44b48f3d06ea00d420b95ab070604c41e0815d1e5608140af829f08521d9440b859510690a7e1c1824106ea04c41b9821b00aa0a7c15583d6853f25a45d280552b560e0c1e08f2b048208140af82ab118a10a43fa829f102e277a05ec0ab17ee0f9c45689930b822034866844b0ace15948878035069a4ae4431842c815702ac32480bd0f7a22c42dd8bce8f7b02f405586490f7a2bfc549834d112a2bb446b846d0f3225d4119c23306ca560424390a091af2bfc576876714191ef605e80ab0c9222543de88d71ade31a45188975a5a2036c07a904f2b01235e45389ef0bb1229e33e8f9b24d9225632484b105922eb409e47bd815619243de882392d619fa3deca13017a02ac32492d10cfa17fc07a926b1172128c44482ff05ea2de4078812f1ad60b0c04e93cd1ace208c44a40bd817a483463480ab0a16538c3de944b12e91ef65db850a83d73ee43de40bd8156192405e879903d637d41f388d71ade229c55c8aff0ee60dd406d86030c12121c09248a78156192405e81eb11ae31a44538a31976e1762453cdf51b0a1fc4132864925a2229c7b580f091af1fc46fa926b096604f20f5c0bd0156047c37485e514622a4c1a681eb18d22a9c63383e918ba0dd40c68dfb2272235a0f5c64903d6560459783e706ea036c301860902da3ee49264a31817a02ac3248a2718d239b43568bb7145f176481581d2944f19240f590c117125604597926b122a1b0caf9816d01e24b4248ac535122a286e92680f0817b02ac32480bd1436274c55c8aff15f62a4c1a6862d2302289c634867f154e3bbc6ac8c67056a0fa439181090851289e55c8aff23022bd4316834d15f6274c50785d902da0c1479582b503f2483c633824102120c94462877f13c2091c53e4a1b9426283c4ac867e942725642ec4a0f8bfe39f4259874124d902f605586491bd602f4506cafb274e045c87340bd815619244ac85d90bfe3ee40e986ad23c102ae05e8647015622c4503c5bb221e1c640d18f5c936f49ac5bc88b922462222055c0bd0c8e02ac4db84b10fe204f24dbc0ab0f3202f432389b715da2bfc3f6846d13ce180c4fcc609090e0d924dbc9b7015602f432389f913ce180c4f7c16d0d8657ca4f3d01313ce06942048c39028d279eac08c4700ee051a4dbc0ab017a191c2ec85ff0c06128c80980010c0214ec35685f5002a26dc73687ec936f26a45bc9390815702f432389ed13ce4cbc258926502da182461c901300f226dc4ac80ab176527b62ec85ff0c06404c4c340bd817a22c49068c692cfe) (ReplayFast.packedGroup 6 0x2f45db84151c3a223418c801d00d60edc4398655202617fc24380f706be0f7c1f283e724d6102c43f8547094e158c61c96050166027418e940110aa0c0c3b28ae50bf22e8c39d8737045a244c1ba879d10be291207bcb0d133e2edc70e888d063217345d582c524361d0c3998f29103e3fb449e868918f502f6007801d01222f344bf926b017a180c3038655090e3ee44c392610ac6074c0e083cd07a20f4c0bc95db0d5a403407b8c9d026a049410d8899272d04d6b1e879310a9049612a821881ef4cf466d93990f06049205ec00f012225fc1f380db017a047c07b8fb9130e074c0bb86ad201a00542b5813506fa045e586889d06ea217c1a98be1022d04d6586812281ef02f458680f728fa2b6c9ab89c315ca223c44e8ba31b1e2ac44f092b915de0d4c0c840f7823e036c58680f70245049612b875c82470b14449888f113a207c1ba885f069a0d4c213811782a2185207bcc5519f902f632a9013130e17fa048c171130e181caa885fe803b007400788b7219a22144408d8506022cbc0d2819f0c0e3ee425b8fbf003e11e406c889318d25acc9dd830305a1007600788b71712036400e89591c3a51f4a44401d801e22dc5c480d9070e1ab48f0947d2729003e00790090039011e30384ab263601b200ec01d017a0244a2580468123142c32488b1072a16ec38c81ef03da2f3430f94a9013a0be2023c01d017a1924048816d170e011c23540bd803a03dca2580bc81ef22c43238a06817b0074a7180910bb205b40fc85c5292a48343d880bd15722bb43b6809a817b2eec07b86c3135a418c44e81028123007490694e30122121c7dc80bd01ee2bb408a917b15f503de00e920d29c61b0c449945d293e4f043b688ef1cd1034e7488eee817b48340008f5d170e067c401840c8123007430380479eba35945c34045a92a173c3d88bb70d8626b45dd945d293e41bc44e802302050076007801d0c8e13bc022886302da011c25886091d3a0244164805b282e01f493785b5041a3d3409a80f7112d024600e8647008e12c43048e43002e01140b68863001e13bc1da901318720d840d282131bea0f8c2ec896b15e9011e022816d0bb2218c2e2801d001e024406980bd0c8e1b0c9dd84ef04c627048728bb709ea011a069c091008a05b42ec85c5003a003c3d88631025602f657f8aed022a2a9c3b38ee718b647041b24091808a00743238091017a2bfc57687670136045c11940bd82da1764431800f0d8657cc05e40c9875e032205ec6c30c8e4ff413184ef029a182464e84f521c90246022816d0bb2003c00e864709de024457f8aed0ece026c08b89e713f1024636195f327fa007c431826301a6406c1da4045801e007402286470bfe128c30180db09de332404880f501e2062c842801d0c8e180c007804501b6208c6644091801e024492f815c8123180c809800f0c02497c9f140458c8e17fc25184ad0c064cbc277926b1112024445380f501e251f44db88b9008a0b0c17f82fb0b5e17ac0e9871108fe050c0a085192b121e42048c5ff094612b44f39013136d011e20a8fac803b003c00e80470bb205b405e8123017a0244324811f008e05b42ec88670b8a007400785e513a62bfc55c8115154e1dcc31683e9056a0dd443080db2222182410d8487024a06c418d8af511ca160c478821921b637e2091c6c312d64eec3f887b7218e327205ec0910c92011c00e800f017a048c7c58af48247048c93787450279048e3a0805a817b1764361864902da007c433886308922edc2c184150ec626741d2929b25a6163409c87108123011c0b681f90bb200740079495012202f44e98aff1572299408a8aa70ee60ad40df83e921ee0dd40918eee81231764433886312921b9c3f88146808f007400780470c9209949688e7d0bfe4c6c07880f50e821d1494b92d904320bcc44440478122525402380bd13a62bfc55c8a65022a2a9c3b985cf17060fa462d82b510c243dc1ba82010247048c462882713c102f600e800f12d638743f88df50f6e1ee486382f3127227049dd888d176d011e09d800f003a02f40488ef9008e14f494c83ba8277003c00e80bd01223be4023853d253224646fa87f127761ab4300819f1db201f205ec091003a003ca1692990956505c30383e1202627544424091803a02443248a0e8123003c00e947d017a051c3f88df5081249ac20584b325b2024430340bda4ba26a46fa888913aa05c45d6401d801e37ac00e813b10c6219c2ec816d017a05a40c08aed154e0fa45018a7d075e095457a8de10752044c1414181976e04ac316945c82d317644b5809a817b05b42ec80ab017a289c93581f115e902ae2ec8deb0156026c31696771c39053636193fd04c22eda09dc01d0c924b442ff80f5090e3ee409d869912f22cbcac0840d05e607aa09dc01d0c9217fc7dc92d1001e04eca3e81471f36430450d41478f1a2bd209dc01d0c9217fcb7d800f06be3ee49688a2f00021ab42fa85eb002a10e4022926b10fe129c078825f026a21bc48a9394808b222447b82d2803b37ac0079495008a00742ec816d0256274c57f8ab915da299408a8aa723320ad45c18c6307d2316c87b8eef16761cb450e893d13c2167c198883e825737cc36184bf193a4eea00ec045003a003c095814d1b0a051c30390c5003e3ee4b598b1713ee24e484f82d110fe)) (q (ReplayFast.packedGroup 6 0x3144269400d95b244143098adf0ece26ec56e937d1dea3b9c83186cf06a60034096414d9696368c5bc85090a7233b209cc7d71911034e007801d248637ac586802f01a604e44df8aaf02822ba209cc00f003a490c6f5802f01a62c3409c89c3028f2bc40a1cab10283137409d8c35026a34ba09cd47d001e007485492431bd600bc0698b0d02722e94435924309ba173c6978c3504ea441425f813b02562d2c28b8cc3137a0d2c2328267233221842388109083e05ec462859313c104ee0f28689086904e68d8886b248613742e78d2f220a12fc09589bd19860904133920f08e104ae26e8c351a5e173c5d2812b026a2a040688ab2826b13747948b2306ba130c1cd81ad078504ae2e78ba5156a2bdc547906f1e52291c1a691810489034e58684dd15b22ab42e78d071be241bc88284bf09862b6c069947d150d034e4dd8109118a10841c5402f803a1374357800f15b60074356886b234a007400786ad215a21ac35696710482368c28b89bd099e33b200ec00f003a00bc0698115154e2bb406c8ae318b604ac2ec9381051504ae08a8aa707d2003c1ba80db2332316c06c8829282609c4571938105160e641f489d30bca21cc301864b14ca079c7cc8c63008a0af420c86b702b1034e017801d09b2003c06985d920ca05b44338863011e04ac0c288931cda341c20a82552431034e007802f003a136404780d3176e38744c88319111a2fe469785cf1f4a002e005851281a7003c047802f00d6007406988931cda527492f931b025f14f428440d389b2003c2f288730cfe5244325806b1126223c6558991103e2fe404b8a5112b625840f3901f035501ae3568973206a1802017c01d09b2003c1db802f0bb205b4832812f01b22b8c9c080d300d62bea097c02f001e41941db801d09b204ae2ec85c5011e2eec44e889317c237cc04dc8e900162534263402f801e026c57680d915c60edc00e84d9011e00bc35780d315f604aca3e8af482571abc2e784a10247192c45340d39a0e34bc2e78aed0e364414430834d06a62a4c57a8aed13a626944f18e8f0cca19bc52386850d1206cc0e5402f801e023c57189d30bca21cc017812f14ca079c0698a9306be04ac20a91b1026a38ea069c1e7069a04148cc8b49008902ae4378df3135a12fc07d810d0c56485c1d3409b8136003c00e84d9011e2edc70e80ab076e034a044d10501122912069c319111a173c6f98275177623a44a692310017002c2378a448157387444680aa8137003c00e809b005e034c091835f177a04aa09ac3fb008904be325867d0c0649ac07a897e8257026c095926b081612b433e8607202630e433d412b92fe04960b883de8247003c047801d09b2223c1628815103e003c2f28873180a025c4ad89610356151c80f926b03ae079c4bf8515149d026e5c488b70fd6026c44440d3801e02ae08b947d15b5026e07b926a805f1ab4300817112fe49ac2568b50803b003c00e85d9161a00bc04d8115154e2bb406980d881371764586816d0256048a017c00f003a05b40178aed01b22ae43b6809b00d70b3c76e402f801e00740b690650bb22c34af98bb7082a26b407d812f10c6182c6f984bf10ce171409280ab2a220eb464e806b1b8e095443f879314ea58f401785c2824b2c345dd8be1113a27845db8e1d288e04941d081910e364582097cadb133a045a091ce6d0d6626ec7ce8ad9153626441f483c1225e11740b086631476287476940bd95b21db455640898a4a2312022c6f5203e228a00ec00f161a007405e8089008a04545538aed01a72b8c1f4828b1ab9011600e80450fd6022405e800f161a2edc634949f1322034c1458cd681a70d2c1a7925f153d011605e800f011252445db949f28ba1c6c3618e6d02ba0074022876d0c0e121c39d822b134a034a022c0bd0112003c0ae86c31cda21bc06d804501ea25fc43483e706960dd2044c0bd001e2c34097812313a604545538afb15da2b8c55c83e90e361db47b392b910c20dd46ac84871f72174c62d873703a608943e686ad1e0e0222097c0bd003a1fac444812f187e1032091c00f017a19fc32a801d0246181c2438fb9130e074c0e686ad0dc24eec73688930b1a18aca4f81851d26356c276873a8247003c33f85fd01ea2f3409193bb1cda21bc6bb80c4824725cc1a780c4822f301454340bd803a003c05e87eb111249ac20580f7161a045c57186af0b9e2bd4a3e8e871c4a04d42508fb901e2181a08bc0f7176e105409a8123022e181a091cd6101e2048a09ac5330f6d048e32a85ff022f3ee474340f78a6a212400040bd803a003c58680bd13a62bec5768ae315721c6c3b68a47022e1abc7948c350b9e3bbc83780bf220a230c46e83fd1e0e03da08bc0bd15f6003c5868aed15721db45238ae313a600742f2809112fe0f9c935854701ee036c30186070caa3ee408f81d300061ab48378f071fa20dfa07bcaed06ea33441a68a7d06f22a4a05ec00f017a38745db888d01ee180c3038655090e047c091837d027222241f3947d15ca17e45d18ab1022e1c1409a873a8273121c3e0947d15ca17e455887050e6d048e0078b0d176e387444682c507421c6c092876d0e7639a43e0888907ce048c09ac36f1ddd04963998aac81ef003c58680bd176e387444680db01ee047c07a897f07ce048c1be947d1746045a07bc0db001e) (ReplayFast.packedGroup 6 0x2d420e897b12d902d654d8aa115462054692888f0d5a0e1a036c15f2629007620c90d2801b01b4572806d001e003400e84dd0bca034c3cc802d13862b6c095834f07d201e48cc83750e3e2bc4ab980b4825700340368a9e81a717e454f8079869e0762036c00f001a007426e806d0f3201e44df8ad9153a0d3c1f4808f0b9e1abc4308c5b06ea08046978fd108e6232447140c78d0a411203cc01d00da003c006807909ba173c063879909ba17940478bff01a63f64095834f07d22ccc4308375016b04b405a8c34825b1c7459d88c911e224b40a3949a825713740918d2f02da12fc5a589bd0cee09046ad8d7d14d1034e01684dd15463aac6978a79097e09744de40c7805a13744dd8f9d15362b7c1f48a0314e24414430825d1b2e466438e89bd0f0a2ab425f808f218e1da43df8b411bf101e600e84dd0b9e01e2017c5a303ce58042cb802e80f301b4006801d10d65adc6b7800f09ba031c03c808f005a1374096812a80f321acb5b802d09ba05b469784bf108a034c4de8c511d160b8c26991191b4601e4a06853e825b0534059812c829b2d2c26e8217274244643df80790b1214fa096c8610e3a44148cc8ba50f3213742f28b3b119223c4496812d07d2526c1ba81479682090c86d412d90c21c745d29105118e242459d9199005a1e6426e8a7f132e1abc697813b230213640b2847502c60a9a095c08f174a08c45518a8f1a0e0fa47b38a03166635ec08486ba818f2e9454d8a871dde031c26a910507d2280c38e810906120462066c3e9015a13c46878f2b0b260dd463380b5085101b6006800f003a13742f2806d0256033400f92990b8a051c091c4dd1a5e12fc091412b811e2ffc56c8a9d15ce1abc09d85cf069e316c1f48ed31ab20dd41008fd113ca23c407681e718e20592066c16d00da007409588ab019a239c11d858d03ba2d2a095c00d003a13742e7812b0ece04b2095c06d001e023c006801d09ba173c0a384dd1a5e12fc35785cf025a2ffc2f28141025615b4550834f1d56218453b902d0f0a2caa0a3cf9d1dd104b6551801315ed01b600e800f001a023c5ff84dd0bca35bc06a806d15b22a7414e8ae915ce2a241f48d030b9e414c907831b1a1e3564070c1090231035643588ab11ce34fc0708e4a80db023c5ff85cf10c22654773871d0d5e340c5508a8d196e042481483e90951003606a800d02da218c2e2801d001e04b42158ae5003a003c00685c510c605b406a812d09ba01b46978ada80db00340b680d5001e00742e2886300da04b40a692431612270c26e8af11516023c0fc8adb0276340c3578fd9097e13648c081090a0a278c0a38ef302f50536135844c828f192c02881470f8249344448c411cbe49aa0a3c6cf0e6e39ac58c412d859e137488c842b1ac22dc4205841519da14742c48c470ec6055c12096710d5e19ba06ac00d02da218c2e2801d2486137400780d51a5e12fc096876516122c544ec412d801a218c007808f003a137492185c502da035468180fb00da219c096801b02872b940a18a8a8037137421e83ad0426371c1f2840b17da006a0a1c34d1dce2bba096c08f09ba34bc25f8d030c161abc26c83b7024604b4573813b02d104b626e808f025a34bc681860b0d5e13640fc85e50286047c2b68a8d02120a945ce8a771a5e278c357813b1fb2063c17284670d0a3d920a1c08f07920d34773950c825b2ba457b80d1151d048e13189bc81ab023c1db84dd111626ec56c8adf15ba3bd406a81230ece3b9c36781fb14b20d345c18a870af60954494858480db00340b6806d001e2c3400e92431bd6218c26e812d028e34bc25f80d309ba340c30586af0285051e56d842b1ac22dc45438415218e0e2a096c4dd15be34bc25f8af101a711dc4de406d80da003c586801d248637ac26e89c315b61abc0a3406d801e2c3400e92431bd6137403689bf155e2b6407f8ae880db003c00e92431bd60034586816d10c6171426e85e500da034c09186af1a0634bc3058141025715b4559412395ba0354773834d150e0ebc12c40d3961a07e426e8adf0462340c09d80fb025610f44ce406d801e00749218deb001a2c340b681f90b8a13742f2899f00da034c5568ab314a61abc69788bd1276079c80f845081a713746f58b0d133e01b44cf84dd01a603fe357814081a7267c56e937d1dea2964773848b0d9e07ec5c183531e5901b65868adf04622ad43398a6115ee340c0f1901f20de291c07f837e805f00bc37c89dd11a500be344917c801b04b4572801d025a003c04789c302b2034c017800d09ba173c26c83b7220a01b4091835f10da10f48178e631c2202cc16585cf0c26278c52e813b1fb219bc5c182430395048e26e85cf1516048c24f406d803a13742e785f910c20d2c1a6806d151504b60ac800f011e007426e85cf005e184c25f80d3001a30d426c83b710d604b4305814d15ce04eca3e81698b9e2a24b2f91810212343c79589e3118619bc4838162829b51f47ec84dd0276173c8828767186a21ac30584d9029a2184773871d205a2a340c78b792302091453b85470a850566007801d005e0564069412da15204b20acd24309ba023c2e7861315e2490c57484bf21520564096c86b025a13720accaf70e3621840a6c34b1695003656d808f09ba173c30984bf09b2490c43590a9001a04b60a6947d137a))) (q (q (ReplayFast.packedGroup 6 0xad42e48e1d0d862edc8b98be12cee380c18c906f00be1ed453b88e902ca3c74b17412392b22ad484a8d8f0f6a3e5c70e86c3084a380c2ae906f11d229e40b28f1d02450606006812d0dd205a40c081911566363c7eb818911be24440a68d8f00be271ca238a8d058a319c6ab86111bf618841e74191825a4974006942502d232ac3568e37082a062c444926b0a8e0f9c0de88150302304c2e38189052e3f5c4f089dd299a03ac953418f831204d66558e37037a205409a418b975a21fc0b8872e83035094561965d155238dc60789a103123f5c20a8a8311d251f45c985c5058207e4978899d04a229b407d8ccf2236138430b4169825a003457b8ac5275e3e5c09e814d90de51f4160801f02823fdc13185ab25350506a3e82c106be49745d6887f02e20f7c44b85eb2cd6071a09ecd8f13962a3c5d0834d1ede343c0848d591e5904b61db86e9001a21cca129685027a04b405a8b850b92008442e85b70d863e5c2ae919902473d244ee4021824621840108ca706de3e32096cdeb025a217438d8b9b15662bdc561805f021504f66f59685137e2b9c5578ae9157e3db48188d8f1f2e04d67eb805f052e06d2096d425024600843388ca7092e00a417594810b8e1564095c43f1851048e6f58739045a089407f81071566310c5614107995638dc40a8965037a114a07fc0f9158902d65619173158901ae160875680b72b9c5768ae924d22a22023c24b01aa0a6c11d85b10fc50096435842c8037346c81f400f8efe344c7c49662801b003400d80470962005c00795912001003e006800f00d6006c02394f500b613f400b84b117fe2a7c1a783e906ea036c304864b14ea1dd4012405b802e2bc2023c01b00d6003c02d80b5008e2ffc04780d31561011e00680470fe201ac066c7b90f6e21ac47590c70efe26f44f982e31e4e4c6c2c140c58b124cb205ac05b001a011c3f8806b005a006c551834f07d20dcc10d90011e4e12cc05a84dd0f6e1ee429f82b10b1631b41df405b808e006c0078f9d15360fa41b98adb001a086c80084b30fe23c9c007806b005a2b7c26e801b1f3a1c9c3db805b0a7e4a64b35816c808f01ac007804715b60314414813515610316007806b008e2b6c00694f5016b04d455a4047803601ac00785e5016a011c0b6808f024635bc07f80c4808f011c05a800d003601ac00780cd16960d2c0478bff01fe4a64255848f07d2034c54a40cd808e02d4006806b16960d2c00d800f0bca03144b89299069212ac6859585091d03160478bff09ba03541598a8f15462bdc2e780cc808f02d4035886b0036003c0068bad0ff6060c02385c502da023c0fc8fb507ae048c6b780ff025a2ad2023c00d016a006c035800f018a2d2c1a58bad011e03fc023929901ea195493240ff97fe13742f280d3152a2acc54085cf082e0332069c77301fe1372062c00d00d62d2c1a587fb00361c9c55183e9257212ac94c94f9151e44bc1df920f19e609cc16f40b580d6003c05a80c519262b7a062c01b001e2a6c7ce800d00d61c9c62d821b00b63c9c94c931b0b0605b44448219200e4aea05ac06b0036003c54d83e91f3a003439388070ff62b7c1ba80db18b6086c02d80471f16219c0b69297003e086480382d480b72a6c1f48d4b0a1e135200dc00d01a6003405a84b100d6003c00d805b10c6219c937808f043604f4444864b07ce1b9c67983c880b7006c006806b248602d427e800d002e12c40358889018a3f0c303840b069a192c01a8c39193221b4083401b8256003403580b5002e497426e800f10fe023c0a085c510c6219c0b686af1a0603ec00d85050962192c02d4141802e12c47e186070c96036c17083c90c822972095c00d016a005c0a640b5801a02d4069c7f11c4a05b409540b581a62ac403580d3016a490c09ac4dd027612e431f84dd0d5e340c69789c3026a2bc2069c0b500d60034435814101a605b49378ff704361d14444813d07ce33cc0918034828301ac43580b5001a490c00787c1175a060c0fe85c502da023c0fc8fb507ae25bc0918ba5025a2ad45358a8103f635541a6918109f104b65d284dd0d5e0504794906f14f22a3c1a69181081d02d6035800f001a02d456d412b8fe204aa05ac0b5025a034a0accd131f2904b64358aad24862b7c433816d24de3ed410d888914e233ac1f38a5919e61b8c54340d390d621a47e6834b0956031205ac86b155a490c56f8773137613743e087f1175a2b740c181fb03fa17140b6808f0d9e3ed453889e90b3e02d46f884bf09c2374c3b140b589ba1ab436289e113ba22a41fd956880d702d4069806b15ea003c4c0406b81a62bd400780d3016a176403593ba816b003405a87fb177204b405a80d3001e00340ac87fb02d2023c3578af513862ac44a08e1d111257cc2e78fa520de2274935816d11d212cc0b280c482d3023c3578af513862bbc55889411c3a207c794813b20de227451588e907f605941b9821b24dd05961a883bc82b3034c0a6c00f15b5051e8fa833a825b003405a87fb0bb204ae44483e724d612cc30380db1201034e007800d002e02d43fd8a23207e086c09580d318b61dec5538a9b0d6639b443790e50eb23bdc143412b801a1fec511926c81a71dec3fd86fd207e288c00b85d911123e8417e83e1033e1ee430095db12721d7205ac00f001a036445b8ef924ba) (ReplayFast.packedGroup 6 0x3b5c07188cd16762444653837108ba05a40f440938ee6274c3748873021500de2e3803680e7028c04980e1083a01cc006815b033a31a20d9c2710f2906763f887b70f722a7ca1090c710de1d8c80082f11271056e0069425084a1074213818f1c3a063c3f884150f32206c4198d61126e37d493585470a95024e0708073014637ac2118425083a109c20a800d284a024c0ad819d153a26ac0c88a94833b00340ce4191892e171c0c8419d8366067454041bf8bba00520d9d4250366067670e819c83672a244d38f3f092e06460c494cd11ca06065c882a082b700340c041578bea0052049d425082a206c446883311ca241449b81810322024c54e89ab152a4ea40ad4093882a1e640ce8093155e16dc4c4898f1995024e2e4835f1ac21ed404987b70a3a431c3378131109e3e32049c799165e2d141ef815701264b743374191a84a2a2454089a71e7e056e24b8f8d299a3f445c8815a83032a5c5418ac110de0d7c0ce8df3135a12fc07d8e95074d0386051800d01c21fc43dc87b728424004178820f11261ab45db80f38fe2210c0d882c101e61802070c0e1112104e61508c4f0fb204d6222883c81ff55fc09a40e1801a028c0398139103637aca1280ff01c226fc5578bb7033a363c54e883317f204c425f818124b104c6572901519be2702070c0a300e637ac00681391b1e03fc006881d10361e643748873106604c449388e5284a304c2e38bb7236a2e440858a9516662cd40338499057617cc070873682632edc0ce40ff801a509440d87990dd206446c7883301fe26fc54e8aaf15120d545fc81812c4103fea12881d103620cc4748b9301fe2a545408355190635ec62491b50dba378a07fc8e5182604c407f8a7e835b1b342f04191976e55fc5e381348263304c2e391b51f1a2e44098815b943a310a09ccdeb157e06445418ac1155226cc40d87990dd221cc5db819d152e363c41981ad0362060c0ad8139166906c6597880e82b7254c49b885d0e3a2874295815b00ca167c3eb84950d4a156a0adc3ed166a056c1e041ad93ee431ca3281a584ba27020ced57f06be04d42fa85eb002a0b3421c8daa83232afc4d99425176e064454b83551e1618346c78861021228744194191aafe04d435685f50bd6329400a8a55059a464c88c8b4503de03ba09ac1350a6a14f4935807d00d605c462341259a364002039c0a300e62a8c15b8bc31a46224c3cc86cd016a03e6186912e80e7003405180f9082a109c77f842506be384403981251c3a063a092c35f156a2b143748ae9092e2b1431c8873275e3ebc6638e1d299a237c4b386a70a8e49ac092807c80e710541af8ac51ac206443f896411bea1edc1f3926b2842240470b80730a5e4004074828d002a38345304191956a1e645748d49016903e605180f9212a224c57886ad026a14f48638c9d00d504d65b8870681f30034547813501f1063e3f888890f6e14d493541358fe21edca108df520020f9cab040f98f3221cc55a8ac515d2125c31c93af1f5e46d466380f910ba04d444840f995d237ac55a89cb194e03e4a9591e7194104d616b8dff016b154441240a38dd2003405a80a315f62acc57b8aa127ce2b0c9e088911fae2f0c09a818f1c0629dc19c8f0d08c2088c1f591d32c5e237c24991b71222113c0f4418f97863f5c3b98893138e2a34785835523a227840c0d1b50c22188459a4135938e2b9c07fc49717863f5c3b985c71b1e53342f9808b13c223945c8892d1ee2310c7ee80e190ba414450e40a3826a2ae405a80ff025a003456487730c722a9c4e98c9115ea038414b903103020df40518a7d0672446c2cc90530372106447489e11726277478d84e32999028e954877f1a36028a0c0caa713a631a454983551a1e0b5c8da8d59048903860068c9115921dcc31c8aa70dd23e9440c80e106fa25c453e833920a606e446f88e912222e4c78d804900be0fa427d41698d8a06b466640e1954e274c63487ed1526047c1aa8d0f236a35ec16b91d71ab21b740704135816a03fc09681350ee6396a09ac00d016a03fc09688151cb651a440a8e37206210744d5818e8247048c3e2412d801a4ebc15b8aff11261b34365889126da20844f0812312e253c2091caa313962a3c1aa96211a1e356432e40ff816a003407f96851cb6205471b949f18a651a207fcdeb016a1ba4006887315fe2ad45628ae90c72125c38d80ff17ce1f3c56289cb12d64ebca4094cd1851006600c8abf0e362cc41168225020d008655a8ac50c722bdc574871b004102d6096800d284a02d44e98afb19222b2457f8af51572017c3b9813502460c143da814d152605a43628ccd21ba06b425f84612552580a0b4cc4f08b60f9c1fd89dd11f631fc150414d869a1b946878f2b23ea0912091d42515f62bfc55c8773024604d655c84c30b32139c243824e8247509455c8af515fe2b246488afb13a61ba4091814d1525048e3b9805f069a0b5c6878d59024640c414b82448247206447d8b13197a231205ac12d001a02d41eb84b9024604d43b99173156504d655a8af7158a4ebc36190dd097e130c954813c824702d425c83d70eca003409687bb28fa048c3b98ab324d22a02091c0b502d212e205ac00d025a497405a81811582304c57893fd26da1ab420a818b111249ac2a38aef031204d455840b5a84a02d45c289590246)) (q (ReplayFast.packedGroup 6 0x38644495b90e55024eb2e8815103620745469447229a0d340d688e917263d246ab827b0dba07fa043c00d15ee2b149d78f970279013e049804f001a2bb457f87671592188c64881cb00e6038409a80870d9e1f643eb81390372446c53e810715e906e62b7857121b9041e57f89d30192041c5324139954e188c4e98c69152646d41aa817b189104d60e5804f15da024c0708aa7001a2bfc564862313a601cc26c86e9027206e40d4841b236a04d453e8af503bb21bc09941358ece367419c813483731d9c31189d309b21ba47b1812682732a9c3b3862313a631a454991b506aa0b5c093c1390fae0a82070c00d1592188c648879900e63e940708aa7024e2bd20c0c1151891049e80d8eec81c32a9c0708a928127013c0068aed15fe32440e58073030206e45498af5001a2bfc3b38ac90c46274c03984d90dd2024c43781270b6e077409c856b0d821b3c03a90dd0f8203ec2b791932236005453e843b1ff507760d481690266580a0dcc00d00e6072c0278aff15da060464883b7001a2bfc3b38ac90c46274c03984d90dd2024c37285b7024e04e436086cf00ea43743ec8b91021215d4262817b120627940b18225004642d4333412781260034564868f01d6049a0c0cac90c4632447d2818115262bd43b387990126406c53e833902d217dc1158f8482d306e40b4846083031e6404986e50bee107c18b920e81f30cc4b0082231bf5013e0f0807301f252940068fff09b21ba4a348d231b1e223c4488623154626ac36584250ece2394468895b030201942d2911b14d2013c7d381dc81f30784039800d01f22afc57285c70c462ba440e881b153a527c26c86e91b1e20cc47288cf1216253c10289d91062406c54483551892415430b91b523d637ec23042058116248c31189bf040a46d459a420595ca171c31181f7236e20fc6aa911d20362a241aa8d7b10c207fe103824c81f3078407c800d1582304c6c793bb15e207ee365881d11ca223431191b51722056207cc1e1001a304c6c781cb00e603e440d881d106623940ff86230b8e07ec0ac41ff952e51940ff901b150507fe1aa860d23ae120443040f99b1e1e6455182b701f22dca09ac7d9068604d20fec22b220a09446be41f78aae156465641e38a6a15a20f0c1e103c6072a0f0c1e1076e072c03984d9103620740fb85c701261b0c86e860f01362eda0fdc43f172107de0068abf1582024c36185cf220a183c602808b1506248c128901b03e329b49a78d7c83c3072c0068ac5275e07840f1ce1d012507863118fa51b1e1e6404980b5084a42520edcc4d06e90766b2e94688397076403986e9001a21cc0e58afb15da32443af41cb83b62d7c58481e3039604920edc1e103b62b0c55093c107d2224c36181eb9422348a0edc1eb09b2076a0f5caf7275e0cf20edc7c303b5078e3b381e19eda52920eed4ad1a46032452841db902a223c45e88350ae2153c2d2895b2cca25ac4a8947a820f1f5c3ec863d146e1a7442f8ce2803327649c28019020e2b9c53b821f1fb245ac1158a1f0922217438f817f06ed041e40a8837066e4474280810683b301cc374800d01fe076457d8aff0f862bb20ecc873001a1ba403980ff0ce213640e581d90c462b9c7b687c90f8e26847cb8fd72c5a278447291b31e9203ac48b895b06f60d442d2911b045d076660885c70c461f0c3ec87d7087e07367cb8fd71b1e58ba0e5cc110b8e188c57b8ae90f9e1f348828ecd087e056a0e0c73106f5056e49e8c290d861d0a07fc3b709b2056c57a8af101fe2b920adc3b702b6274c57d8ac915fe2bb4648871b0c461d9c9d38b310d9e08b411281fb1dce0676248862306a605941f788e9037246d20adc12509b203fc5738abf1eda188c7cb89a100b638dc7eb88e9082a23540ad89d92779056e26c82710192296c7fd804f01d2406207fc76702b6006431185c7106e20d44d08331236e03fa0bac76719523b9c0ff810680330064561415b982659740acc7671fb2171c40e881b0a02363c41988e911ca046c07580e30b7104964e58af7158a2ba49c2871b04e245346248a8f06a60324530912b01d212442c7921b02ca0dac13b89331b0103fe3678f7c814721849bc8b7c812703fc2fa85eb2afe06c400a840b02e20b349c887bf0a7a2de2039c09300e62bfc0518af5001a32445648ab90c721dcc3cc86e902b206e40ad95c9154e1dfc20c8a7d0672049469594cd1bea0f9c2318175033a0ad447289e10bee242c2de8ceb03d1067600695c90efe29f455389d30dd221cc78f8c2882eb167c2ac883e824b056c55384870249056e0068ac9157205640dc8c910c721dcc4e986e9031e1ed40ad8945299a37d41f3912b01c60ad4627846303d2242c486890f11da239420f8319021a16f487c816506e5056e0068ac9157206e43f886390ee61e6424390011a26086c53e82b5067209fc05d831509c617dc41e4159801a0564ae48aa70efe414c53e4159801a32445648ab90c72274c0c787b502b253346fa83e708ba116c15a8169189d05663f884870217056480040e186aa37fc16b85f6812701cc57f80e1001a05d45768ac9157218e43b989d30dd232444a294cd0372024c2db8fd922563b5c07182b5119a2cec6278911194e07a41b8846281c300340ba8aed15922ae431c877313a61ba46488945299a024c2db8fd92256) (q (ReplayFast.packedGroup 6 0x22dc77c801b01b22b7c0068abd00322b6401e88911322224420a8423150e0d7c70884271fae1d9c4dd808f1c3a06447cb8127030606c201ec01b15be003406c803d103a206c56c8abd1376023c64a8d8f119e2784472894f12be01cc5c894cd092e124426381fb20ad01ce3b38073155a406c538835b1aa901ce4dd8c431f1a038c50e403d80362b7c06c8ad9001a045c55e89bb011e32545f081fa8033006400d88b724ba00f200cc00d0036036400c8af1161252240398e2315dd01ce6918add15b2325477a829702e9006600d8019007b03644b694911c4608c45fc8aa280431d9c7ec8fd712823a6428089e1141228b44cc4019803622dc92e803d003622dc06c800d0042221c1f3926b0a8e566404780d9173e006477a85c72bae016c57b8fd90399016e35c87cf0d4624f2010c03d0036036400687c12b32006606c808f00b60edc00c82710042136407f80c9133e18dc5308e2314bd00866f5922b0041016e06c83b7011e2e9402d85c7004203fc0928ebf2bae3f643b38e230d9e2a346c88b188043171c04781371bd659840108ebf2bae18cc35c839a807b006c06c800d158600f455e404f869e0fa47f38c5a803f03a487b86d306f5006e02794e3003e2bd400f804f00e6483400d8aa680e7007c0398af4810f0d4c1f7823680e7007c5768087009e269453e80731d562a9a044c22b0b921c6c773835106a6291c39d814f07dd007e02788b120e604b400f808902b904b60068089003e2b0409684d9076e188c2e485f910c22e141a88353176e1b0c6f98f97084a278c522418b948e24f20a7c5c90d1e46a2096c5f9284a183c5608aef176e1094361814e803f01cc044804f116204b49dd86ad113e0b045c38f5d003e2f340cf81a3038e1cd42a0414f911e270c624881f111a2ac4474906f02c9041e45f8aa08113013c0438107241a20a40a7818b176e527c20e8088831721bc12e8bb7082a4f04a4f871b0d86333462480fb06960eb20a7c00d17fa2a5a083d20d134a053c45888811eba1f041f381070316527a083c18b020e2a720c5c18b0e363cc453b418ba2d63a44624414f801a2afc54b83e9140626945364089884a109c2e480890c461b0c5dd80b5111d022638d80890ede08ac8b587cf0f9a140439d849102fe163a044c71b084a17244d18c490d860d4c7cb80890ab90536307919716e504b66c28fea810f021ca71804e824752b45e18d6f1b1e02d4186919708b60fa453f4087809e512c043411595861c6c55f40f9a9261802079c1770bea1802043c00d010e17e4646800d010e4e64a0c8ac1112201cc54f815d01c30fa45084087801a021c049cac915da2a4c7308afa810f013c0398c691ade39b435686c3010e22c44428881113e0f9c98888631c663392043c073009e39b436186ad11621e0c44f88631a760b02039d20d009f021c0278073001a03cc0708af5029a024a070c0f315ea03cc070800d1592021c0398afb154e2bfc4e9837d09b204546248d5907d21c8c61783752bda007407180c913ca231453e88d1123e1dd419c804d1e35038600680f3010e013c03980e102462bd2070c0e115ea1df4a3e861910de0ae43ac80b109960bba070c0e115e903ce043804f00e603cc07c812d02ba05363f8877d10de1cac25784a50f6e0506939853e825b03e402780f30fe2021c039800d11120f9c096809327763ffc4468a11153d024e3f8809311121df43958fa1094a1edc0d1931b24be0b042fd8c9b09e607d4388412d8fe20034a32878b1aea0b041088ac0820f07ac44940f9809e03cc07c807281e7013c04380f3001a01cc0ec81070dd23e5c6c78fd711ca256c99b812d29862a847018d22825b136440a897112c61dd419c911b06861692083c12d15ed03ce1db8087009e01cc26c80f3020e026c039804f010e038492e93fd26da1ab420a818b1112102493585b5095e15a4298852d0cd60ca2083c087009e01cc31181070d8637cc9fe84bf0efa34d2083c04f010e01cc0708af081e700345618ac5158245cc070c14101c1024e2da84af03c5021e0278073010e024c0798a9317922a9c27f95d281e7024c1d58c69009e021c0398e6d0d5a2edc3f887b90f6e222429a853b05e601f4079866b0346067ca64820f0c020754ae9886307ee140c28385e88127021c091809315e903e63f887b9020e19aa049c087009e063c1db807309b20034049809b01f1048e02787f100e61cac083c4af17d5026e2e486c321ba3e5c6c788931fae026a07cceff2129024e723818e810f01cc26c86e9001a021c634809313a62bec5648aff19222a4c553862306aa21846ac8d0f236a475c6bd8c8305ae042409c88c3118a2794487891f0d7e03e4952824c812752b40068c69020e024c57b93af151e2a8c1aa91970245041e5618e371589021e0438af5001a021c56486231526324457f8afb13a60edc03984d9020e1b94687834d229a3d247958139027a04d609a85230d8201d433781090ca504d620f8135084104f61a68f491a1e1b943118c67029a47d408487c70a3e115434591b70f5e1b042468307107504e640c8fa511f604d647488c5129a042482a8616820f013c039877d15260034564925d01c22eb443f814f02e207bc0d380db16fe3c542f94087a6aa2564039804f01c2021c92e86e9001a024c6078a8d1c6e32ac20a86ad0315) (ReplayFast.packedGroup 6 0x2af494e8a96805700ac07f8af48237172433280450a4a059448340ff815e00340158ac900362b8c34185c9003200243fd811a80570edc057812701fe04b40158aee808b1724022402b8d061acc447889d103e183c4f08d71120a00aa096c0ff00362b6a07fc0af01fe006400487fb001a40fc3bd8d1128fa2224204840b10fa18644d284b4824f006c0068abd158202bc07f835f003200243fd800d0ef634445d384150572052207fc01b001a2c1407f411b8e2e17ba07fc0af001a046c56480ff15e9046e057801b001a02fc07f832315b503fe2e4801900121fec00d903f1a22086c24385ef0d0622243128a86817f2af48fd8a82815f006c0068b05003602bc57d9491017e02bc00c800902362bba05fc0af00362bec56e9447177d02be05780bf0012006c09394fe815f03fc004801902362bd405f8019001203fc08d89c300362b6c1be87210e4621740579357199a488c7cb8d8f113a040c504815107f642aa07fc0bf003200243fd812d01fe2bd2096c0bf0012006ca6a812780321fec07fd03f0436328c88840bf817e02bc07f8af50032002408d8180817f03fc1be80af0012006c006812718224d5c56d889d111e2504200881f1892437405f815113c20d440748982824f006400d800d10de40fc10d811b024e2fe42218144824f316c4b9411b8ef651f431782c081ff03fc57a8a93003200243fd903f0436328c67940ff80365354057801900121fec81f8d110436121c07f89410d723014447889d103e3e448958fb302a103fe00d914d150d02be057800d00122b040068ac900362af400c903f0ef6086c62d8a9728fa17141608c9b0d722e32057c00d1592006c55e8c07150502ae3578ae2812b03fc523871b0a0228a4430835307de17cc1b793728013002457a800915f6006400d800d012a269453e8e8f15922b8c31a8aed0e3632444308073220a0d4c523822b07de4dca04ac00d0012024a022c5f10057213c83d40098012006c015888f001a183c5fc804515b22afc57386830c6a172440f81370be10116004801b0c1e00ac00c8829001a01145618add0b92018e3418a48808b006c44e888f003220a4767881f12b6011422a809500c62b6a04ac6830c6a09a42d340638036223c40f889d0e36301408d8a86808b006c307889d111e207c46f88ff0e3630145fc8893082a00640068ac1152e2a0c1af8a83011e173c8b080aa80130024572801b005600240068019105217e4560939915b60114577405b9282218426b80bf0df2079c0a8404586fa223c40f89c31282227431a920b0802171c02d40379bfa00da004c01b0056049c022809515ce0e8400c800d1126223c44e8941082a207c5fc8a9d06be18d4905837d137e02bc0318f91023e12fc0a8862b00123ecc5398227141102560158127008a02540158019105204b4447889d128205767cb80b4825b18d400c871b1126223c44e8941082a207c46f88ff025a45b4057412d8e360df408f810d9f22312405f810c815f21bc7c8905701f612fc1d3862b0769025600c8829001a0b1431a920b18221c6c447889d180a250440f8f3f1f22016e4308ebf017e016c0a88c4303ce135c37c4045824e00ac0068ac3001a006c0478abf180a2a0c00c882910e62fe4447889d1b1e2efc54b881f1652237c20a895b12c223fc022835f10de21cc3b6876f035629b42a3825d24d602ba022cb29125e207c541871b136620a45238095008a3f5425f862b14da4d3c4fa937300ca136c228404583ce334c0228197032a19e2093c02b111e006c015811715b22b7438d881f1042046e00d800d011e3254437837d0036003455e801910c20d2c6c788931996415c20a80fb017e12fc1d381510c56485a015c6c3005503fe5f3818a80571ae400d8add00362b6438d800d157a562c00d86cd0d96003464a8ad90e362af44dd8873005631241a583511122105421286d111be23a4472896702ca046c24880eb1d7500ae00d86cd0d96003464a808f0e362af44dd882116522234474890b18920d4408d91b501d20db45bd40198032006c45b8ef9005501ce63089988057003400d80d900562b6c4e18ac10c6a01cc0108ae480e72bc4015c019003622dc77c802a807b1fc43dc87b713e65084800402b80360364015803d01fe01ccaba801b024e0362015c03d01fe01cc00c801b116e0364006815d025900a60158027005249520aec12726ee018c5fc84bf153a3274098957f06be136404d82c10362102c0b886292806221a093cc11024d04de83d86f10ab904b6039801b01b200f407f812d180e2a22096cc110036036440e881b007a18d409687d90fae20b43a6883303be289437d412d8ece006c06c922b02b1049e31a802081ff00f400d80d918b200345af8abf00e600f400c801b01b2207440d89b3011e1ae45fc8a97180e2a0c07f8aa9203629b49a78fd9024e1f5c41681df0df1049e6aa85a11b42025c49f40ffaafe1ae440e881b13662c8c16e81d703ce06c452a840b01dd01ce00d807301b208c44474073807a00345628635139600643cc801b01b221cc11893af00e6049407f855320ae482c25f8ca113820bac173824104ba09fc53c41258eca365c4ec40ff90de2b1431a8ae913963afc82b8fa5241612fc4e087590482097453c879709b248544ee894b098e41545aa40739dfe224a01ec0190036))))) (q (q (q (ReplayFast.packedGroup 6 0x53c2e4804513ca00f435f86ce808b0d342e480e3168e0dd434583fb048900f646189e511d21afc8d04025801200345628013157a26cc008886b09ba222c64886af01a6184c55484bf108d006e0b1866e8027004400494f5001246bc20a88ad0022497444283e72012137406782291ade1ba4445800d13262eb40c18c91002621845c28c2f06e60dd410080e300330f040af83bf08ba116c0f48307121624744f28f2b009d004e4d98a83158a2b0c7958d0f0079004600d800d160a004c57280250036004c008800909ba006400484dd0b9200b46b4823906d100660a785c9161201143418d710fe62d1c2f7827718b6011c00c9199005d00662e486830bde12442db814f170a059400c890712aa1ac42944047829e2e1404a40458b92011456f4025801a2b04009c01106fa006c00484dd001a3214009802500c62b62012c013001a0024008801b09ba0094455802d0c864e940238b85029e13b4083809526850096642812509ba0094022cfd9005f053c05f9105010e2182012c37d09ba018c56f4013801a00240088c8500362afc0068009004a2b14455802d274a2b0c0098a96804b2af426e8045048209740f8401180360024006887300222c1401684dd174a00945728ac10b92031a012c02d174a137444580250b922af45418abf16be2b1401781e50d1246c404186f4805f17542eb85c910be216c3cc802f197602842d08f550de61ad406840a1814224f44ee806913ca28e4210897d0006089408080d506ad00be05085d50b92216c32c86610cbe54ac25e88dd000608944a1802f08f5009626e80af004900ae3418cbb0bde1abc6978d2720c600ac76540d58f321f043f287b919760ac44728249041503466ff85f6818f441405f8861069a2a1c54786831fb23b0a057c0af01a202fe42e85b72332441438e80ab82fe02941bb4025974a2a0c55f834d10c2137455e802d158a0d348cc86af230204ec063817a80230024006888b004a004400d800d1609004600d800909ba222c0068c910156004406a80e1015d0046006800909ba006c4458c91015621ac05f885d01c2092c69f841519da11047898bf323e21e0c327824126420ec402b811d20b25a041c1801081c321745d2814f01a21c6c77485b715ee2a345968fd902f503462ef8ad8817f0034004888b19221374057c861069a018c54340ab95862a0c0688abe814308b41fd8cf280370024804801a813f0034375401b8036002426e888b001a027c01680a11ade270c6488af110c22b9438f871d15162a7c1f48417007b00f46bd40a1915a2e2204fc01b0012222c00680259922050a00dc01b001200946b78623001a0024067888b1922027a00dc00909ba02ac2e480cf004a08a46b791af281a105443588ad003634fc73b86ad014221845c69436803713742e48d6f07d2006c4df8ae715122ba409e8bdf015a45343d287a70e461e6c46c401b87d213742e48d6f015e587400d87c31196076c67940af87d217246b786e901ce1d9c7738ba506ea2a340758fd9024102ae00480251ade222c0068c91001a0024067809e804b22b4012409f95863b9c55f40638fe61a0c2f785f10d5e34bc61a8dcb1e22418c26f81c8808b34c44de403d86aa00744ff83c102c2046200dcaf709922a3a00ccb470089002600d800d160a006c057801900121fac006803d15922b8c2e486830bde121c03180f70e91018e5648ae30b921a0c2f78d7101c61fcc4e98aed189a316c05580458b9217bc24891051dd6011201ec00d0036018c057801900121fac3cc8829017e03845d38415007a049c04f80fe824f0d7c2bf8776807b39bc01e8e1681c30024006801b003202bc05f800900321fac00d8df501c2224c4c8915124d6157c6888ada817f02fc359888f113a1e64414860f024e3dd405a412790521e6404f8abf13661acc3448685024e217c330865f233212f44ee80031f961572093c60f0d66223c44e87991052048e5dd80b4817f2af430786c3111e22743cc882902b9027e34180be80c7002404f80af0032006c006806315922b8c1fa85c90d0617bc243904b01ef1e1c01ec789007902fe2e486b30259018e00480af00321e64414801b001a02fc30785c901ee1acc031409f815e0064004801b001a21cc3cc88290246274c5648ae315da2a4c1fa85c91ae21a0c236834d01d6038c04f85ef04ee0fec24c8ca1127a2cec39c41238f3220a40938137180a048a09bc0bf022e1724341812d9f8a2922093c79910521acc07bca87069a108c0a640e18d8602be00c8009015e03dc00d80e1154e049c57a40e18032002405780f700360034070841d025a2a7a070cbbf01c104b607b87eb024e210c98d925f058225cc0a284bf1939038609680af0036006400480f71536224c0708d22825b006c0068e2a824f26940c240f78fd62124093853501ee493416041278bba0d7c9358c4707be0f8c160843b058e005403e853b0c51048e5418635150d02be0918af50012006400d8043015e504a091c01900121e6441480af18d2048a057c00900321fac3db8535108621248c98e2516f249ac1ef8bc500d500ae34a8dc48013006c0068b05015e006400487fb003600340158ac915c61a0c2e485ef090e344457a402b805602bc00c80090ff6006c00680ff024e1a0c2e485ef0e2e2602093c01b005626445db80ae81ff) (ReplayFast.packedGroup 6 0x2b1c4d989a500c103be004876d158e441c4d98a6d269e473c70794d9000624f46438faf125503560048ac71366041c030cc571505008e3118061004603545768a891fb645340d68f97296641f47b7962c81ab008c0308ba5220e117c0738c911526020406a40e7a20e0472011c06101ce20a44d28007182203bc54e947d2cf2285c01182c081df018408580e7000e007c4d284ed182220a450b80ff0f82384c43c81ef07ce03bc54a8d5b1ee1042e03080e70216049c09089bf15da315c54441278b76007c3268781023504864148ba501ee441c22f811d08da2a4c1b191cf01ab460406a411d9fb604667cb8c1a821720a4080868d027d018600480e7003e047c5808aeb28ce042c548834d02322adc618876d198e441443085f30e3a03ac071806102fe08b488882ed0e7d046600480e71602042c548801f023e13643c0864d0b76046408dc05113b6146c26584111b5e12ea08cc009069a2bac4e791bf14f6457c4308fb316762874468804d0502091c3e2410b80122bac4e78799105226948df8a7b22be041c55b877116fa3dc4075922503ee0bb4650410790de04048538e8081ff1de442184d12636327407f410190de1e04740875b0996098c98d80ff8582497a073c62301cd03de5d28a1681cf0a54004801f15f22d84a33800915d61ba404480e718622adc3b680a281cf00248a68a91019f0ebc0be408980122bac4e791bf14f6457c044916b1dce1f343e783511d9a1cec61485ed032e334200fc009003e01fc06780d7958e034e0038a96819f13742e488af00fe00b4049832f1ade033c52d8a5f16da293a067c5c90c0a1d52052cee71541024e0048a4a808300244264023847e098c0a5401f8082024c004804128ae007c4df8aeb019e2bb200fc0410046007c532804314fa424c549401f8082515c0588ba508be441c06980e9003e0d3464780a51891007e22f8f3f003d034e5278fdb01a503560bd914c81a745346c8817a816300245488a63020a143463340238046024e5648a55139a2a0a011d4570162024c0608879174a10142038a0b0d3e24f401180cf94b62a242e38105039d008e0118a5f1cc2293a011c0e9004628a42f985a901a502c60048a9116c2519c66c40418dd20024a2b899f134a0ed40588abf159229545638a6d269e0ffc8838b2500821dbc7c3884b06e61f7c554835111ba00c446140b181aa2694a2b80d708be02c45768c9114ca007e1ff801e8163515c4d280d708be0ed43cc899f105201040678a7314b62c946eb8fdb044e3b8a020c86f0f023a043ad82b90996098c058931b00820e9c20a8b3e81af002406b8aea81ab002406a80e7109903564d280d481cf0a54004945701c2267c57c8b6114c6519cad894ed1f2e21840749105243612640ce815b084a46d2070c009052a2baa06bc00928ae298c8af94ed01d2163a067c00928ae58ac276845f133e033c31d9107010208ac49e8be11776536447240d580120e8a069c8610a4e0d441a983ee819f434411585ca818f1af440f888e817f1ae46e190dc815f1724ae240a18c8e146a04fc4ab1d81025623f862880cf08ac7a78e6b1b41018e44d860102ee0052022c5d9025d00962e78504802721945bc84cb18a100461a786c31da635640a78f1f08aa1c8c51989dd1682148c3d48a01078d003659d893c8013004400494f5002600345828025008a027c00940458022002445688851b0a004c30e886b235e264c5d681a30e263cf43be8f12804b004c0068b0500220024456925c80332774470842113c2246c1c18247045d004e004801909ba00942e4801306fa018a009c0090032004426e80250e4e004c04a8a8a8033004c56d80092012004c56d8025001213742e48011115a22141f3925d1ade30bc430814f06e60dd410080e3008a00643f88992803300245d28011115a22141f384dd24ba35bc11482a3003101160088009115a22141f3925d1ade0dcc1008ba509ba004c3cc82291516105c00c4025802600345604013802200241c9804500120df426e80250b92018c02280a10026019c56e40a1802200343f880a112e21edc823942080cf00240088013004a011456f80c709ba1e6405f80af00cd031e26e81690672094a05fc5c903721b047d285230b02446c25f92a914e1019e2e488610e4635645c2814f017e019c3e3851f0d1646dc5a3848d0626236205fcc4f017e3ecc071821b0be60dd424383fb0ea21d3c4ee87c10eca23ec15040bf918a27944ae88fb0d7e3f82057c00900221374006834b1f3a2d2c21e90a90c322f94b02897101ae387c2c34045801213740128b85029e17240088727008a35c434187f301c617bc24380a1015e2a3c5468cbb017e3cac4308723118a27944f086bf06622064a99883b0b420f6a05fc00909ba1a0c65d85c90bde35c407187f3170a053c445834b10ba35bc1a783511392046c05f83311032118c22d86ef082a20ec36887c90bcd02fe504857b1e0102be3938094814300443f8810a812b0d342e485df10c1011600484dd002600945c2814f0b9200444358727111621cc5438adf069a011456e87f10f6e460404180870eca385c1ac8140810f1b3c06882a0810707dc3f383fb1c11011600484dd004a1b940098adf00121374012803d8b92343c1a68f2b10c22e140a7803d0ee604e409e8417026900f61a68f2b170a)) (q (ReplayFast.packedGroup 6 0x272c5518b25167e183c3ef8415084a3bfc4ee8e3d13c20ebc363888f0afa26c46f9401b800e007c055876d003626bc4d280a080372c943e589a50036009c7c789a681571ba4003801f0bca00a43ff801b134a00be01780a198ae2a0200dc783220e09e42dd86470a222c9406087df134a2384466898512121b0c447889d1cda57cc78b88250b9e02cc2bc801a8103173c3618e1d17762f8444e80b480cb01040048afd0012173c3618bb7082a4fb4286886f06be097431583ad097e186a023c5cf0d864a0452440418012011c5758aed00822c92025c62d0b9e012c13a8bb6808300245748aeb137e1f04060879900821d9427680650b76028404085591865028642a8a7305b6089c1a28c5b23262a72040c2791dc5019600486c30b9e2bac56c808f0d0e04b2020c00915d22bac06087990f8229cc4df801f000e2a742bf82790f721edc1ff8c33167e315c3438691082a2a2456c8ee310de0d7c7e78227066601040f9828506f63ee430481291261011e004801f008e2c047478b2500122c0453e910713a6473c13c88dd04560ffc1048c33244a0dcc343873b02ca2b8c24586471571011e0238b250012011c00f85e5139e46fc53d915f0d021cfc42d885d0e363504889819300ca466446e8943005e3682032c5550a920282023c04701821f7c032876513b21dbc27687291346315c533886f0eb2132c98d89a318ae299c43787c10712001c59f8a7114d210540208daa80cb1f7c3f0800704f200a447089dd127a24d4486890307fe2cfc619860f084a1a1c4f086c7111e15e403282bd03d243dc0b18fe880cb08ac6688373109e217c33740478012007c2f289cf237e29ec8af93e5076e183c03280a3008e02040f280890d661bdc37a889d0c7e135a051c00923da028c286406580ca155c2ac854d0e76495442d871f0e3a06dc3368907016e230a051c00910de29ec8df87c105b61f3c8f69215047e2be420a8241029627049298c028103002430789cf0102011c1fe922519a20dcc39d80b9030e063442f835112ee11743348469084a1b1c79640478012183c4e78ca1008e24f2040c009139e022404040a18d861992049c7810b760282044c195032e0dea040c8a10d5501ce32385bb0bb21e0c02882a90a3612b4a53807c80df0d5c126405b8ece0ba419a873f107e02ec2718a3e809700bc023cb291c3901062dd87811ff900ce2dd8781219d00be31685cf176e38745f08faf063202d2010c5bb0f02214200fc00900422b1c55f801f164e2b12010c02f0042002402540218012008400f802f160a016c3b3954d18650086004801f005e5be4570863515fa273c01984dd00420362019c5010c6a17243418d71029e011c2db8cbb168e17bc7618c4d09222ebc88888c307e2241c4aa8528805f00bc55f801f158a00245938ac6805f002400f802f15d60ffc0048aeb006613a41c2403395d2002457589bf10f61a7c59f9083031200ca017c01f005e008c01bcb2715e100be00f803709ba35fc00484dd0b925be457e8fd9275a00ba01bc01f008200dc4ec8deb0ece272c57f83ff00de032462b8a8e80df1d9c53080e9038221e2020c0091602002400f96f915fa1ba402080091fae273c9d681591f2e363c0c88835119e46dc85f40418012007cb7c8afd1fb21ba43eb80090a02273c9d69467005e04ac76640378c46016a00fc009006e2b1c00f8abd000e2a5c4d98041005a2b240658b250d0e315c59f87c1150610544248c81058251f456040378012007c01b804b95d64dd46194037803e00dc787804b00b6464405e404b8012273c55b8c3115c21db4039850100963e3475f80a310ba1c748cc817e80b7441c02d80290125016e42e8080806f002401b8ac7003e2af44d98041005a2b24065868718ae2a0c0808ac0806f002400f8829006e26fc575937508be21ec5058877080a1e647ed8ee2806f007c5828009003e00dc26e802d0b920a545b08861069a02ac0618a90806f00dc592910701820224608910710ba024c08e846c806f002400f84d9139e00dc0048ae109b220a442e885f069a3afc0048ae116024da4037889d1f2e016a055c009069e3e745528d7101820db443c40899892020642d871f010100de0048ae116024da4a33806f086622748828861006e3e5c5f0847302062622040c71d010202aa00fc089003e2b02034c5d10ba601a449e894713ca126c68440898112035426e802d003e02bc004965f069e030c54e4089803e0354044802d01da226406085f918562ac2076c009113217e426e85c9156e30c431c80a28113035404484dd0d1a039e0168a0a8113002406a802d15f216ec00f85f909ba172445786e9275a022479088611da6386c1a68aa504422a4206bc1711c26212206ac01f15ca007c06a80d715e9024e280809281af270c07340d58012007c5794093a20e117ca5583271279008e0048af2803f002400f807f01ae007c03f802d09ba1724049807f004602960038a9c804713742e488af00fe00b41978d6f000e029200fc0d50c3a008c5648abf003e047ca1287810b7603bc08d8009158e26cc536876f000e2a5c8e7806100122b1c88389b310de04045f98e8104f2215c26588dd07fe02cc47a80ed19a103be0049425158e2afc4d98115018245ac53680cf00c103560118ac9157e007c07f811f01aa03bc55440ff8012) (q (ReplayFast.packedGroup 6 0x2b640228b7926ee227444995f3082a05e41ef83e710f621e434d87c1006358b40d480888037004c5938000801b2a74079900501110006004801310522bacb7c800115c2003400d8ab71782002474c89cf0d722efc81c8b23113a474c4728b9108ae20fa00dc00915c200c45df400d8012004c575800115c2002c41496f9003e179453d800d156e2f047fc80090c7e3a644e786b92072266c59191d311be23944b38b9120d21aa2006c0090026002c575804f003e0114414941b22be29ec0008ae10d722efcaf9816b082a21bc60182411af90006009800b003e003400d8189001213641388aeb009e1e6441496f90bb23f5c6c7808b124624b402080f301121f041f9827b152221bc12e835f1382431c3df87610001013e0048aeb10522be49ac8e072cca32ac71b83110aee51ec0de8f92803700240068271003e002c0098aeb10525be42ec85e5156e062400d87991fae363c0458923125a010407981dd01122a4428687c100de09ea020c009154a4fb4027401b80122bac4148af926b22ddcb32400d8012007c00586e900262bac41496f9139e17642f28a7b22be506c39280f315f202243e086811e9e444c00d885b10ba187432486471a822eec5318ab70326037424a805b0019006e0048a7b15d6007c3408f4f10ba121c45d8d408017004c00d8041164e26fc56c86870d6633d470e881d103610c400540418012006c0098829139e2bacb7c8ae11a4a3edc359881d0082018c00484d920362a4460b800a8083002457086b3139e0614020806385ba2ada020c00915c21364005cba70d66173c0058d2e8037018c0098b270026006c0318065210609e455785cf0d8618b444e804080cb1f6c94240638012006c55b80630012173c361862d176e184c28684bf0349018e004801b156e2bac00988291bd63edc374801f0bca29ec8af89fb023e0ce47ec8fd70c1e06846be830f11d21f5c2118b930006094200dc01300362c9c1ff89bf002600ce3618279210621e40c487b30ab9006e00d8009176e00c680d850c8037004c7db801b04f2420c593911d18660ffc0d786911fae58b200dc009002637b47db84d9139e2bac53d915f1fae0ce430788e9050a23944f088d5172601344258a1d01fa217c1a681fc802700240098b0115fe006c571803315723814018804309d500c60048b0115da441c3b689d314fa08ac8e7803111ba05940aa40338012004c57f8b0109b200cc004801300362b8c4e98aed15fe2c0400f85e514fa3a3c11591071c0a473c46e894301463682019c0430529006e004801b00262bb40578b008027006c019801315d2018c9bb806480c7002457583ff00ce21e2009c0090066007c00d85d900262bf44e583ff01662b7c43d810f053221e459f8aa3151e1f04060841510de09741af877923260eb44c580628167002457e83ff003e006c2ec800710f24fa455187c1015703cc044c7791a0101ce0038aa280270024019801b003e1e0c0448073116a004c14a900501662142009c5d9000e029414a801301561f0470988790c5205c41f39402815701142ec9037102615fc712860119d2262c73c40a592e6269473640738f06007c2ec80b501e601cc14a80ab1c2618a429d819b218e0054b4b964280e7007c2ec80f30f0601cc32385bb014a17ac00a825b068219d442c89a507660ab427b92fe816b007c1ff80b5134a31a46b78bc70bb2074c7dc92b8816b01cc32385bb134a31a45e380a58bb203e43884089806600244d280891b1e2a44286871b1ede2dca049c009154a4fb41a783e91a462fe489783b9061a39344978146811300244d280928067002400d803315d62ba4592800915d60224051c8b5014502260048aeb00cf03043e080ab014900ce004801b003e179401989d915fa272c53c822b07fe2c9443d87e10fbe0224104911106e653644fe88dd0c3a1cec0b28b8120c500ce004801b006622d40338b2501471f0406087b90f6e080c3c08ea129422852033c009003600cc5708941011e4da4447889d00ce1a0442d871b0245019e004801b006622d40c28aa5011e4da40b5886f06be019c55b889d111e2b844a0915f14f6273c05180b9016a08542ac8f74817322744478941018e27d40448c7a80cf00245708bbf082a29ec8df801f0bca136405c87c10d02019c42d86a3127d02e63c08853063e58f205bc00927c900ce01980af964a007c37485d90bca1f0406087e10fbe02ac42183ff253235bc43d83751bee009c4fe40218f721e042dd802110aa202472e40338012007c2ec91bf14f6457c9f280330d02444c39f885d16c20f9c2438d410156036c709860902e2069c3808600806700246c793e50f82028c0558b610066024e548850d069a528c602403380121f048af801f10de00cc04940ab8ef2210c8c98e2502ae01aa049c00922be46fc55b803127ca0d7c4e7801f16c22be439d87cd090e024c324860901b60ddc1a98b528127002455b915f14f6273c1da8a630b36302c072824114423532019c00910de46fc04984870e7600cc5b040938f02191c2dd851101261824029862f01e101065f08bbb2c59006e020801b15da2ba43618065934a0e8200dc04100362bfc02189a50911006e00480650082001c0558783003622d459287c1134a21442c880ae81673a843db40af9c3a023c5db888d1a8e045a055d10704f2) (ReplayFast.packedGroup 6 0x3cc20a80a599020b0204fc39d005102463f49441209500d657a80050002016401180350bb221c49cc8cc30d5a38b4300809f00d500d60488627006a176407985e50dd20294a4a899f15622bbc52e8a7520f230cc592855913fa06540e140a586fa189c08f86491c5a180c0fc8cc301b6029c11a93d324ee15ac1cf8dc707ce2e7c1ba885f06a654945f08ab115de3d0c4f0815121f22312048c5d901921fa443888430a2d00d62ec80f3012200d4405817107c2180435685eb273200541af9390806b1e242ec80f30fde00d437e85eb02f200544ea876a8123032406a4059885e008a023c0851c5a00d63c48d74800b011c002803507fe2b8c4dd80e7000201640768add10f63d0c3498ecf0fa22c9202cc00101ce001457189bb006a25c47824047800a00d41ff8ae31376011c5828abd186621e43508b3f0772109464a8f970512239493d890b0bb607a2023c00515c626ec01a80e70bb2011c0c28a9b28fa3c12023c001006a26ec052827d1e090016414800500b202bc3598047008218d46b886831f8a03ac071907b253a3dd40b189050ab901660028059263e00a202cc00101ce005c511800500b21dec04891fb009e21bc4b882b91fc60fe2048c0051052011e343808f1f8a011c6d94005816e02bc07380b700021dec05c80e7016e024402c80010ef62c943e0820318661a5c14989b3000902de048800101ce1dec2ec80ed016e02fca09947d07fe2a4c67980e901dd02de2ec8185000651f405b40bf8002039c04880ed0bb202fca3e8ba5000a038205fc185135600145504091812202fc057c0af005102fe048800101ce1dec06580b9808201a405f886f0171032e4d280ff174a1a5c9ad811c812300040738a230bb21164048802900860ffc43c87c11a26001c0658aa6812300040738a2308b2176413888290122024c0b8827d0c02307c02740918002039c51184590bb2005c05280e50121029600380a481f341e402580f18fa24a1449e40ef84362dd2076c9f113e63d6a074c017012102be0578c3281cf2bd456d80e7158233bc01140d381a6010206ac87101a9039e57a800115b6039401189c3000a2bba072c05902e50386a238b3e81ab1e243f480d50dfa2de206ac7890fd221a46ba816c819705c44c340c98bb203cc06b879f037d00260048198818f00247c140c38012030a01dc009007503060048572817b00242b040bb8012419a05cc00902d502de0048cae816b002428640b38012519a057c0091a59028e00496f681170024a0d407f80124eb203cc0090b5901be0048ea280d300249b4406780124fb2031c009139d017600488b280b7002457c4059801222d2027c009152101160048a6280830024563403780122bf201ac00915c100a60048b00803f002455b40138012104a006c00914f5000e0048aa4800300040018ae4801717640e9400380120004005800309ba2bcc56d868719f2039c578400380120004001803715e5000e004800b0002007c2f2882915e62bd44e18adb26ae023c6c99287220e227446e893d1286003442d885f0ba2321c112800306e6004c3b68c0d09363dd443a873c8027217c6c99107250e24f4643822506e6216c4708985113a01a4592916906ce21d4520400d97c247ba005c00100160024579803700122bcc01691088017000400580370016000457a800107fe270c374801f0bca001c63e9107164a30cc54f8aef0f821f7c00689fd0306204a006c001138620a48838b250fbe09e4466890900b2261446e89dd07fe489463e80070d86173c430835302ca223c78b81630aba1484337400b80122bcc000c00900162bac000800d07fe00a40048aeb07fe00b40038879153a1f045ab80132326431c2b089bd026210541208d18805300240168ae915d629cc0038a9d10f23c343e0841523261582006c0e100170034593800a802700244358785026611040cc400b801a20a4000801f0026002c00d80290063002455b84bf09ba431c2e7862d0f7e37c430b82b10d5a03ec6d184150ea62a948568ced07aa2dc41ec9407099e05b43ea4029801221ac3c2901b03322a4420a8d528017002426e8b610015006e00489bd1832090412e856100ba2a42009c009105221ac53d915f0e4a2be405b8d7d048226f43ad8797099613345bc8ced0cb5003601a8013001a000400f801b0eca00a46f58b25001221ac26e87c101821edc91e813324e606643ac8e1b038a132c147853e80530004018800c80371ba426e85e5000e00a43ff801b15ee2a8c1ff8b25244a1f042e7919310c2386c1a696088027004c01ac00d00021374018931f15bd00c601682948027000400989d902ce13b2009c00d0002007c00380131649006e016807f1541004e00487c1018200b453c8aa323261ee4115857f041224842b083cb17aa00d2006c00900022bf40168b6100122bf401684dd001701e455280c30d922a42000c009002600045808b2715d900060098829003e002c000800d008a006c4df8ad900624ddc0478c591056364c0928877210639fc34d89dd105d00c656c80072106381454e8e9900822abc2d181bb00622c92022cb2729d1003600d8045003e002c00085d9000e0032022c009003e004c0058001164e20a47b68ae727a217646558e3703121ab4366949f076e074c28e87ab0f5e1c8c841829080631f043ed80308083)))) (q (q (ReplayFast.packedGroup 6 0x49ec17588e51bae3382019c0230bca00e4374803b07fe00448418c33164a2e7c2ac925b0066271201dc0010e4e001413883ff18662c941dc8b9f0ab22cfc2128af1210606244f08a2b122e37dc4798e0e8073008c00280d900722e9478286b9273100e600280d900464e1c00280d900464e0c20a8039000200ec56d80050d724eec2248b2506be05b470f80bb0f821d2c30386030a0e1e5201dc00501b200e456d8001000a4e0c20a86b9277611241af816d0176353c3284039800a036401193870076000456d8039186500ee00280d900460044047908303122ac44e18adb26ae025c51a40398d0e17647ef4035800a01ca017c34d1ab21c8c462824d2bf500b6356806a804b420c7028e9913c2422c4ee40219f6e01940da401399e60cac43c401195e200160088013000a22bc000877b11f1004e0118829000a13740098034802b13a40694013800a13740008015005a004c5778727174a09e41ff8c33164a1a443e98a8b004a173c8c0834d19e61b046878018802b00440008627000a22bc01684dd1116005421783b7140a218c05382db00f601dc22c8aef0c92008402b83b1174a09e4078892507fe2c9416c8e2d0c06054c0fc80db03ae290c7c7845d08c609d4185843680432c2c1a696c124c50056002802d0027030c2174011800a00b426e8001002221ac05483f9048212fc063808f09ba05bc01d8111069a0e0c20a88a90d5a37c2008c005005a0004414802309ba1c9c00a801300762e940088ada802b023c56e89c70d0e1abc2e78db31b2635e4332854d1dc5004e0038bff15362a84008c6af00710016009802f00b200140178013002202d45db40119052014431180f6800b00bc022801300220d7c0029457134a0ed402c886f0b3a2eda002c011008a21bc01780010026001400a8059000250942218df2802b1dec6cb886f0b76193427282bf002a044c21d838c802300bc00988290022515c04f804b00410046017809f008a004c02189a5000220a407685cf284a012c03180110005010e04f804510de001400085bb019e1394017801300420ffc05740118082016c008800c805f0004022877b002600144148a23002e019c038804301da0ec4023802f0306202c5ba807d00de018437e82f101322de46b5402f805e00a455c8a9314fa299457d8c3307fe04141a692670d223cac1b980dd0805018600b8a230ef6202c5ba807d0dfa2d3c17b848516f2362c2d996971c3d011e00b805700c1010e0338001008a005c511877b0026001439388291f1211640c18047292a2e940178029152629940218c3307fe173c082834d15f61a4443c8d0f015a0dcc3e98075003100be5d280b1014203e4017407180ce00040228017002600140428057076201c4030c09103da0182048ca230ef60242038cc6900e102463248dd103de202c03e8b4f02da38b2042c06718d20004022877b002600147c4804700e359fc361809080cf0004022877b1b2e1dec03340618c92026400b877b00ae01844dc83250eb6021405386fd169e01c2030c6490ef62dd403081d104d90246449967e80cf21bc7c5902f10d227ac79240619fea3d5a025c0071356285c54b4045802601140118af510520ffc4e18ab12a4a30cc43c86930102012c3e84059984200a202ac02300a735fc560405193660182022c023000a00040098627105200d64e18ac10c46285a010c067176d005643792d48027000401a8005008a004c010801501e5008600081770bea1dec07981c710c60b042418e6f147a1fa441c8020802701440298013002b1dec43182c10bb2308c04e401380a601543bd8059002a02fc15c83b3012203b4049801302e218a41f0819b10ca4e42049c60103a605c4662409184b658a202cc77b0b6617ac0498601144605c4242807c80a71dec029886317e60322029c5bb0ef60164029826f1cde03b4242807d02e218a4048860080b3005c02c80150e0619d43f4880b0ffa025202cd1bb0bd614dc12b806a80a31dec05c805101320164079809d8f7602da02cc1ed0bea16ec326871080a302e43bd805100b2027405f80c990c65a4416040bf8ef6005415c80590126004c0b886290336431c432875d2d2e0b8c1f240138ef6202c50c8321063e0cfc18e886500260f7204ec77b013a17ac04980b790c60b0419282631829024e30081d302e25084b1a40598ef61eec02c801504b61c0c3ae880b218e18a202cc5eb0ef6210430081711015014605c877b0b76193415f805100b2218c737848501da01f42f48629012317ac2a0405997e60162028c64d0b761dec6cb89db00a2133428d801504b61c0c1a08747163501663bd86570da9011604f8035000a0004414805900c6000c033809307d22fe46918d8f069e44bc22e832d1c9a28ec5b9890b012201146ac8d5d21ee0872048c6e9023e02e40f48f490081016600280350dd200041ff80590122525443c87c1000e30cc5ff8a9514a22cfc7ab8d8f084a086c70783730bb6217c7d788e481230ffc0008017000e040411e40598ef602dc05c80070122016205cca230bb2192404286031eae38b407a90ca816f16ec00b864d015e1fa43bc80210e0600542fa89b4815f001c02cc9ab152e02bc550403595ea00d402c89c300462bbc56083ff015f3f6c43c87d30231016602c800500021fa406b87ad232600544e18023167e) (ReplayFast.packedGroup 5 0xa426e803b0b9e000c1f4834f003a316c0368eef0402005402d8d5900321b3c4f088c502c20f143d383810145006610087c705d61e8c5a083c4802b001c00080050022005c009802900620c0c4e080bd072e160a009c005006e004400786ed176e45cc20a805b1ac23d4a007c011000a25c40454007800a001c007801900460ffc000801110f62c9495687c100421374435868d002a2b0c3db9193002500860028b250f820ffc00780070046017406c809f159230845498d99069a0224af685f503da1edcaa795ad0e2900660238f4a801f001c01980210071001e0038019002221ac26e80270002005c01183ff000a21ec03286870d262c9484192ad174a1f0446689dd019a003c48885cf14ee312ca3783391e1a18b41a680ad08c610840f4810500e9006601380250002004400b85e500460ffc393800513a6036455c8a930dd218b41a6887b1bee33cc056908310f21f6c4fe8eef056a080400c4027804a0004008801700460ffc00289cb15fe2a3c55a84dd069a173c3168c3310f202b434886930f822184066892120fa080457b87210489001e012800700690096013804300460ffc01085d9164a4ab45d283b91fae1f04070802501563c12021c88b004600144e58eff167d009e0118d6f111631a41ff8375004e2cfa011c01110de008c021804500a60d7c6108051887a014406140538086008c1ff8014808b001401180430042011a021c01107fe00140228043007621e43e08d9928fa38940b6404380860114003c0010022005c1ff800710f24ab455387c1019a2a82021c043008b0004008801700460084011800513962ad43168c330d2603e40404043800a010c57f402187fe21ec3499083173e0ee47eb802080670ffc00289cb158a3f6c6778c33006621e2011c02309ba001459287c1008a00e406c8d99011202ac0bb843b014900e626e804500724ab484183ff10f62c942ac87c1173e2cfc1dc8fd7082a009408c8ac3157a022405581770149011601c908307fe21ec5928559173e027c08c80d2807300141ff887b164a15645cf8aff158a33bc019cf97167e0ee43508c1b084a00e2011c5d900221bb42f284dd07fe001443d800710f22e7c5518aa70fb61f747eb83b9004a497c4fe834b1bed004e05e8e25018a33b2008c0110066015426e4011804600cc0228a8b069a00441ff800109ba0014032887b19e6498c6fb86870436036c56d8b2520e21f04777874b0366004a028c0052c820302022c023008a00cc02984dc80970ce427d40479afe2b12022c023006600ec2174043806a00ee061808d085605b2019caf5004600cc008908313862b0446d81188073)) (q (ReplayFast.packedGroup 4 0x6247eb827b21fe23a2001c00700160104002807f016600dc0008727002221bc007802909ba053c0158013001a0ce40b4801500060d7c028401587d20d3c00e8c5b08c630bc0f4890b121a23947d285bc802725c4008400f86fa001c0058041000a01fc01b8063000200446c781891fae23a446f89e111fa2e4c4888971001a0ce478d800f00be012400989dd03ee167c6aa40139b1e0fec1138463222204340f4400f80220004003800b00fe0104002800f006e3f5c6c7818911d2250c46a83b70e4e007c04d804d0efa01e489585550c5e1274232802d20c5002e0028007006e018c0008011002e007c3b98013009e0d348c0862d001600a426e85cf1dde005402d8d591a1e00641fd83fd048a1f1c818859f0d9e468447d8d5511d22e4c0174019800e00040088017000a00dc00f87730026002c01484dd0b9e013c00a805b1a1e0d346ac8eef0c5a46040318cf306ea006436791a111ca2784474890b118a2e4c08480df21ee00bc61a804a8033173c3e382eb0f4209140ca81870cd9005600380010022005c0028037003e1dcc009800b005213742e7862d009e46041a68799019a00c43e0801b0d9e0344051400b809e00144458423180a01740588bb70d5a01a400586492b5d004e0028007006e00040088017003e1dcc031862d0026) (q (ReplayFast.packedGroup 2 0x1dcc006801f001600a401f80088017001c002803700061dd4006800b00820004009804f001e4532001c0070016010400280370006013c1a6914d23023d2400a8189084647ac603827b0dba003a00ac007001601040028003009e0d347a4918100fe02cc01b806300021c9c01484dd007a020c043400fa302) (ReplayFast.packedGroup 0 0x440028001000e00dc00187650eea))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  intro h26 h32 h43 h51 h58 h59 h60 h61 h64 h90 h96 h107 h110 h113 h119 h122 h125 h188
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
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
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
  have good : Claims4 f s2311898 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2793,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z802 1),(R Z3967 u51 51),(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1496 32),(R Z2165 u110 110)⟩,⟨⟨(R u7 Z286 7),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z975 u28 28) u148 148),Z4065,(R (R Z975 u28 28) u148 148),(R (R Z975 u28 28) u148 148)⟩,(R u65 Z1681 65),(R Z2328 u125 125)⟩,⟨⟨Z480,Z3430,Z480,Z480⟩,⟨(R u70 Z1103 70),Z4167,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1836,Z2468⟩,⟨⟨(R Z632 u69 69),Z3820,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1339,(R Z1979 u167 167),Z2679⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2821,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u26 Z850 26),Z3987,(R u26 Z850 26),(R u26 Z850 26)⟩,(R u32 Z1540 32),(R u43 Z2225 43)⟩,⟨⟨Z315,(R (R Z3258 u119 119) u125 125),Z315,Z315⟩,⟨Z996,Z4085,Z996,Z996⟩,Z1720,Z2348⟩,⟨⟨Z528,Z3501,Z528,Z528⟩,(R u71 Z1144 71),Z1863,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z670 70),Z3904,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1368,Z2025,Z2706⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2896,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z4007,Z898,Z898⟩,Z1576,Z2241⟩,⟨⟨(R u1 Z383 1),Z3320,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1034,(R Z4117 u51 51),Z1034,Z1034⟩,(R u43 Z1748 43),(R u43 Z2393 43)⟩,⟨⟨Z564,Z3633,Z564,Z564⟩,Z1196,(R Z1901 u69 69),Z2579⟩,⟨⟨(R u71 Z714 71),Z3926,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1451 u61 61) u157 157),Z2061,Z2753⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z937,Z4028,Z937,Z937⟩,(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),Z2283⟩,⟨⟨Z428,Z3378,Z428,Z428⟩,⟨(R u6 Z1067 6),Z4145,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1806,(R Z2430 u107 107)⟩,⟨⟨Z599,Z3742,Z599,Z599⟩,(R u121 Z1257 121),(R u70 Z1941 70),(R Z2645 u119 119)⟩,⟨⟨(R u32 Z751 32),Z3945,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1478 u125 125),(R u121 Z2109 121),Z2771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2800,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z811 1),Z3971,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1516,(R (R Z2169 u110 110) u122 122)⟩,⟨⟨(R u7 Z297 7),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z979,Z4070,Z979,Z979⟩,Z1695,Z2333⟩,⟨⟨(R u43 Z490 43),Z3446,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u7 Z1116 7),Z1840,Z2478⟩,⟨⟨(R u6 Z641 6),Z3854,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R (R Z1347 u28 28) u59 59) u155 155),(R u71 Z1997 71),Z2686⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2859,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z858,Z3993,Z858,Z858⟩,Z1545,(R u60 (R u43 Z2229 43) 60)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3263 u119 119) u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1000,Z4102,Z1000,Z1000⟩,Z1725,Z2354⟩,⟨⟨Z538,Z3521,Z538,Z538⟩,(R Z1158 u119 119),(R Z1875 u5 5),Z2542⟩,⟨⟨Z686,Z3910,Z686,Z686⟩,Z1372,Z2035,Z2719⟩⟩,⟨⟨⟨Z161,Z2901,Z161,Z161⟩,⟨Z909,Z4013,Z909,Z909⟩,(R Z1582 u96 96),Z2262⟩,⟨⟨(R u65 Z399 65),Z3325,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1041,Z4122,Z1041,Z1041⟩,Z1773,Z2398⟩,⟨⟨Z572,Z3642,Z572,Z572⟩,(R Z1215 u96 96),(R u6 Z1912 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z723 71),Z3930,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1455,(R u57 Z2070 57),Z2757⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z947,Z4034,Z947,Z947⟩,(R u1 Z1647 1),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u26 Z437 26),Z3385,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u6 Z1074 6),Z4149,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1821 u164 164),Z2435⟩,⟨⟨Z609,Z3749,Z609,Z609⟩,(R Z1263 u90 90),(R Z1952 u110 110),Z2659⟩,⟨⟨Z761,Z3951,Z761,Z761⟩,(R u32 (R u26 Z1482 26) 32),Z2124,Z2780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2804,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z826 65),Z3977,(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R Z1530 u90 90) u96 96),(R u43 Z2188 43)⟩,⟨⟨(R u71 Z303 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z983,Z4075,Z983,Z983⟩,Z1701,Z2337⟩,⟨⟨Z503,Z3472,Z503,Z503⟩,(R u7 Z1124 7),Z1846,(R Z2483 u110 110)⟩,⟨⟨(R u6 Z648 6),Z3896,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1355,Z2011,(R Z2695 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2866,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z872,Z3999,Z872,Z872⟩,Z1550,(R u60 (R u43 Z2233 43) 60)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3304,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1004,(R Z4107 u51 51),Z1004,Z1004⟩,Z1733,Z2384⟩,⟨⟨(R (R Z553 u28 28) u140 140),Z3546,(R (R Z553 u28 28) u140 140),(R (R Z553 u28 28) u140 140)⟩,(R u32 Z1172 32),Z1883,Z2554⟩,⟨⟨(R u7 Z695 7),Z3916,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R (R Z1423 u90 90) u96 96) u124 124),Z2043,(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨Z187,(R Z2906 u119 119),Z187,Z187⟩,⟨(R Z924 u51 51),Z4018,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1586,(R (R Z2272 u107 107) u124 124)⟩,⟨⟨(R u65 Z408 65),Z3351,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1051 u69 69),Z4135,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1794 u107 107),Z2410⟩,⟨⟨Z577,Z3661,Z577,Z577⟩,(R u57 (R u26 Z1225 26) 57),(R u6 Z1920 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z730 71),Z3936,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1460,(R u57 (R u43 Z2078 43) 57),Z2761⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3050 u107 107) u124 124),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z951,Z4040,Z951,Z951⟩,(R u1 Z1655 1),Z2313⟩,⟨⟨Z451,Z3412,Z451,Z451⟩,⟨(R u70 Z1089 70),(R Z4154 u51 51),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1826,Z2450⟩,⟨⟨Z616,Z3757,Z616,Z616⟩,(R u26 Z1286 26),(R u7 Z1967 7),Z2663⟩,⟨⟨(R Z786 u96 96),Z3957,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u26 Z1486 26),(R (R Z2140 u58 58) u170 170),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2810,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z840 u113 113),Z3981,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u32 Z1536 32),(R (R (R u43 Z2195 43) u59 59) u171 171)⟩,⟨⟨(R u71 Z311 71),Z3243,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z987,Z4081,Z987,Z987⟩,Z1710,Z2342⟩,⟨⟨(R Z524 u107 107),Z3491,(R Z524 u107 107),(R Z524 u107 107)⟩,(R u7 Z1130 7),Z1850,(R Z2487 u110 110)⟩,⟨⟨(R Z656 u142 142),Z3900,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1360,Z2017,Z2700⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2882 u184 184),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z892 u90 90),(R Z4003 u51 51),(R Z892 u90 90),(R Z892 u90 90)⟩,Z1571,(R u60 Z2237 60)⟩,⟨⟨(R u1 Z376 1),(R (R Z3316 u96 96) u124 124),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1025 u5 5),Z4112,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1743,(R u43 Z2388 43)⟩,⟨⟨Z559,Z3609,Z559,Z559⟩,(R u32 Z1181 32),Z1890,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 Z703 7),Z3922,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1434,Z2051,(R (R (R Z2748 u113 113) u119 119) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2910 u119 119),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z929,Z4024,Z929,Z929⟩,(R u32 Z1601 32),Z2277⟩,⟨⟨Z417,Z3372,Z417,Z417⟩,⟨(R Z1056 u69 69),Z4140,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1799,Z2418⟩,⟨⟨Z581,Z3670,Z581,Z581⟩,(R u57 Z1232 57),(R u6 Z1925 6),(R (R Z2641 u113 113) u119 119)⟩,⟨⟨(R u32 Z742 32),Z3941,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1468,(R u121 Z2096 121),Z2766⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z963,Z4044,Z963,Z963⟩,(R u65 Z1670 65),(R (R Z2323 u110 110) u125 125)⟩,⟨⟨(R Z472 u90 90),Z3422,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R u70 Z1097 70),Z4160,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1830,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z625,Z3811,Z625,Z625⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R u7 Z1974 7),(R u60 Z2667 60)⟩,⟨⟨Z792,Z3963,Z792,Z792⟩,Z1491,Z2147,Z2788⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2794,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z804 1),(R Z3968 u51 51),(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1497 32),(R (R Z2166 u110 110) u122 122)⟩,⟨⟨(R u7 Z287 7),(R (R Z3206 u122 122) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z976 u28 28) u148 148),Z4066,(R (R Z976 u28 28) u148 148),(R (R Z976 u28 28) u148 148)⟩,(R u65 Z1684 65),Z2330⟩,⟨⟨(R u43 Z481 43),Z3441,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1105,Z1837,Z2469⟩,⟨⟨Z633,Z3823,Z633,Z633⟩,(R (R (R Z1344 u28 28) u59 59) u155 155),(R u71 Z1988 71),Z2680⟩⟩,⟨⟨⟨Z35,(R Z2828 u51 51),Z35,Z35⟩,⟨Z852,Z3988,Z852,Z852⟩,(R u32 Z1541 32),(R u60 (R u43 Z2226 43) 60)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3259 u119 119) u125 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z997,Z4086,Z997,Z997⟩,Z1721,Z2351⟩,⟨⟨Z529,Z3505,Z529,Z529⟩,(R u71 Z1148 71),Z1866,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z673 70),Z3905,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1369,Z2028,Z2707⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2897,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z899,Z4008,Z899,Z899⟩,Z1578,(R u60 Z2242 60)⟩,⟨⟨(R u1 Z386 1),Z3321,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1035,Z4118,Z1035,Z1035⟩,(R u43 Z1751 43),(R u43 Z2394 43)⟩,⟨⟨Z565,Z3635,Z565,Z565⟩,Z1202,(R Z1902 u69 69),Z2580⟩,⟨⟨(R u71 Z717 71),(R Z3927 u51 51),(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1452 u61 61) u157 157),Z2062,Z2754⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u121 Z2937 121),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z939,Z4030,Z939,Z939⟩,(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),Z2289⟩,⟨⟨(R u26 Z431 26),Z3380,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u6 Z1069 6),Z4146,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1812,(R Z2431 u107 107)⟩,⟨⟨(R Z601 u5 5),Z3743,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u121 Z1258 121),(R u70 Z1944 70),(R (R Z2646 u113 113) u119 119)⟩,⟨⟨Z752,Z3946,Z752,Z752⟩,(R Z1479 u125 125),(R Z2112 u107 107),Z2776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2801,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z814 u145 145),Z3972,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1517,(R u43 Z2177 43)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3211,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z980,(R Z4071 u51 51),Z980,Z980⟩,Z1696,Z2334⟩,⟨⟨(R u43 Z493 43),Z3469,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u7 Z1118 7),Z1841,Z2480⟩,⟨⟨(R u6 Z642 6),Z3866,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1349,(R u71 Z1999 71),Z2689⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2860,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u26 Z860 26),Z3994,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1546,(R u43 Z2230 43)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3292,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1001,Z4104,Z1001,Z1001⟩,Z1727,Z2355⟩,⟨⟨(R (R Z550 u28 28) u140 140),Z3522,(R (R Z550 u28 28) u140 140),(R (R Z550 u28 28) u140 140)⟩,Z1163,(R Z1878 u5 5),Z2547⟩,⟨⟨(R u7 Z688 7),Z3911,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1373,Z2039,(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨Z162,Z2902,Z162,Z162⟩,⟨Z919,Z4014,Z919,Z919⟩,(R Z1583 u96 96),Z2264⟩,⟨⟨(R u65 Z402 65),Z3326,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1043,Z4132,Z1043,Z1043⟩,Z1775,(R u43 Z2399 43)⟩,⟨⟨Z574,Z3644,Z574,Z574⟩,Z1216,(R u6 Z1914 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z726 71),Z3931,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1456,(R u57 Z2072 57),Z2758⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u121 Z3036 121),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z948,Z4036,Z948,Z948⟩,(R u1 Z1649 1),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u26 Z440 26),Z3386,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u6 Z1076 6),Z4151,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1823 u164 164),Z2437⟩,⟨⟨Z610,Z3750,Z610,Z610⟩,(R u26 Z1274 26),Z1958,Z2660⟩,⟨⟨Z769,Z3952,Z769,Z769⟩,(R u32 Z1483 32),Z2126,Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2805,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z830 65),Z3978,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1533 u90 90) u96 96),(R (R (R u43 Z2191 43) u59 59) u171 171)⟩,⟨⟨(R u71 Z308 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z984,Z4076,Z984,Z984⟩,Z1704,Z2339⟩,⟨⟨Z506,Z3475,Z506,Z506⟩,(R u7 Z1126 7),Z1847,(R Z2484 u110 110)⟩,⟨⟨(R u6 Z650 6),Z3897,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1356,Z2013,(R Z2697 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2869,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z875,Z4000,Z875,Z875⟩,Z1552,Z2234⟩,⟨⟨Z368,(R (R Z3312 u96 96) u124 124),Z368,Z368⟩,⟨Z1013,Z4108,Z1013,Z1013⟩,Z1736,Z2385⟩,⟨⟨Z554,Z3547,Z554,Z554⟩,(R u32 Z1174 32),Z1884,Z2557⟩,⟨⟨(R u7 Z697 7),Z3917,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R (R Z1424 u90 90) u96 96) u124 124),Z2045,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨Z188,(R Z2907 u119 119),Z188,Z188⟩,⟨Z925,Z4020,Z925,Z925⟩,(R u32 Z1589 32),(R (R Z2273 u107 107) u124 124)⟩,⟨⟨(R u65 Z409 65),Z3352,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1053 u69 69),Z4136,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1796 u107 107),Z2411⟩,⟨⟨Z578,Z3663,Z578,Z578⟩,(R u57 (R u26 Z1226 26) 57),(R u6 Z1921 6),Z2629⟩,⟨⟨(R u71 Z732 71),Z3937,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1462,(R u57 (R u43 Z2080 43) 57),Z2762⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3158,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z952,Z4041,Z952,Z952⟩,(R u1 Z1656 1),Z2315⟩,⟨⟨Z454,Z3413,Z454,Z454⟩,⟨(R u70 Z1091 70),(R Z4156 u51 51),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1827,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z618,Z3767,Z618,Z618⟩,(R (R (R (R u26 Z1291 26) u28 28) u58 58) u154 154),(R u7 Z1968 7),(R u60 Z2664 60)⟩,⟨⟨(R Z789 u96 96),Z3958,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u26 Z1487 26),(R (R Z2141 u58 58) u170 170),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2814,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z845,Z3982,Z845,Z845⟩,(R u32 Z1537 32),(R (R (R u43 Z2196 43) u59 59) u171 171)⟩,⟨⟨(R u71 Z312 71),Z3244,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z990,Z4082,Z990,Z990⟩,Z1715,Z2343⟩,⟨⟨(R Z525 u107 107),Z3495,(R Z525 u107 107),(R Z525 u107 107)⟩,(R Z1132 u151 151),Z1851,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z661 70),Z3901,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1362,Z2019,Z2701⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z2883 u64 64) u184 184),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z895 u90 90),(R Z4004 u51 51),(R Z895 u90 90),(R Z895 u90 90)⟩,Z1572,Z2238⟩,⟨⟨(R u1 Z377 1),Z3317,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1027 u5 5),Z4114,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1744,(R u43 Z2389 43)⟩,⟨⟨Z560,Z3611,Z560,Z560⟩,Z1186,Z1892,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z704 7),Z3923,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1436,Z2054,(R (R Z2750 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z2926 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z931,Z4025,Z931,Z931⟩,(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),Z2278⟩,⟨⟨Z421,Z3373,Z421,Z421⟩,⟨Z1057,(R Z4141 u51 51),Z1057,Z1057⟩,Z1800,Z2422⟩,⟨⟨Z586,Z3689,Z586,Z586⟩,(R u57 Z1234 57),(R Z1926 u166 166),(R (R Z2642 u113 113) u119 119)⟩,⟨⟨(R u32 Z745 32),Z3942,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1471,(R u121 Z2098 121),Z2767⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z964,Z4046,Z964,Z964⟩,(R u65 Z1673 65),(R (R Z2325 u110 110) u125 125)⟩,⟨⟨Z474,Z3424,Z474,Z474⟩,⟨(R u70 Z1099 70),Z4161,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1832,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z627 u69 69),Z3816,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R (R (R u26 Z1295 26) u28 28) u58 58) u154 154),(R u7 Z1976 7),Z2674⟩,⟨⟨(R u1 Z795 1),Z3964,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 (R u26 Z1492 26) 32),Z2152,Z2790⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2796,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z806 1),Z3969,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u26 Z1499 26),(R Z2167 u122 122)⟩,⟨⟨(R u7 Z295 7),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z977 u28 28) u148 148),Z4068,(R (R Z977 u28 28) u148 148),(R (R Z977 u28 28) u148 148)⟩,(R Z1687 u113 113),Z2331⟩,⟨⟨(R u43 Z484 43),Z3443,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1110,Z1838,Z2470⟩,⟨⟨(R u6 Z635 6),Z3824,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R (R Z1345 u28 28) u59 59) u155 155),(R u71 Z1991 71),Z2683⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2829 u51 51),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u26 Z854 26),Z3991,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u32 Z1543 32),(R u43 Z2227 43)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3260 u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z998,Z4088,Z998,Z998⟩,Z1722,Z2352⟩,⟨⟨Z532,Z3517,Z532,Z532⟩,(R u71 Z1150 71),Z1869,(R Z2511 u51 51)⟩,⟨⟨(R u70 Z676 70),Z3906,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1370,Z2033,Z2712⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2899,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z900,Z4011,Z900,Z900⟩,Z1579,(R u60 Z2243 60)⟩,⟨⟨(R Z391 u137 137),Z3322,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1037,Z4119,Z1037,Z1037⟩,(R u43 Z1757 43),(R u43 Z2395 43)⟩,⟨⟨Z568,Z3637,Z568,Z568⟩,(R Z1210 u96 96),(R Z1904 u69 69),Z2583⟩,⟨⟨(R u71 Z720 71),(R Z3928 u51 51),(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1453 u61 61) u157 157),Z2064,Z2755⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u121 Z2938 121),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z942,Z4031,Z942,Z942⟩,Z1640,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u26 Z433 26),Z3382,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u6 Z1071 6),(R Z4147 u51 51),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1817,(R Z2433 u107 107)⟩,⟨⟨(R Z602 u5 5),Z3745,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u121 Z1260 121),(R u70 Z1947 70),Z2647⟩,⟨⟨(R u32 Z755 32),Z3949,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1480 u125 125),Z2117,Z2777⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2802,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z821 65),Z3975,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1528 u90 90) u96 96),(R u43 Z2183 43)⟩,⟨⟨(R u71 Z301 71),Z3231,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z981,Z4072,Z981,Z981⟩,Z1698,Z2335⟩,⟨⟨Z495,Z3470,Z495,Z495⟩,(R u7 Z1120 7),Z1842,Z2481⟩,⟨⟨(R u6 Z644 6),Z3868,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1350,(R u71 Z2002 71),Z2692⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2862,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u26 Z863 26),Z3997,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1547,(R u60 (R u43 Z2231 43) 60)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3293,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1002,Z4105,Z1002,Z1002⟩,Z1730,Z2382⟩,⟨⟨(R (R Z551 u28 28) u140 140),Z3524,(R (R Z551 u28 28) u140 140),(R (R Z551 u28 28) u140 140)⟩,(R u32 Z1168 32),Z1880,Z2548⟩,⟨⟨(R u7 Z691 7),Z3912,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1374,Z2040,(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨Z163,Z2903,Z163,Z163⟩,⟨(R Z921 u51 51),Z4015,(R Z921 u51 51),(R Z921 u51 51)⟩,(R Z1584 u96 96),Z2267⟩,⟨⟨(R u65 Z403 65),Z3327,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1045,Z4133,Z1045,Z1045⟩,Z1778,(R u43 Z2401 43)⟩,⟨⟨Z575,Z3645,Z575,Z575⟩,(R u57 (R u26 Z1220 26) 57),(R u6 Z1915 6),(R Z2590 u113 113)⟩,⟨⟨(R u71 Z727 71),Z3932,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1457,(R u57 Z2074 57),Z2759⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u121 Z3038 121),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z949,Z4037,Z949,Z949⟩,(R u1 Z1650 1),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z443,Z3388,Z443,Z443⟩,⟨(R u6 Z1077 6),Z4152,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1824 u164 164),Z2439⟩,⟨⟨Z612,Z3752,Z612,Z612⟩,(R u26 Z1275 26),(R u7 Z1962 7),(R u60 Z2661 60)⟩,⟨⟨Z772,Z3955,Z772,Z772⟩,(R u32 Z1484 32),Z2135,Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2808,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z832 65),Z3979,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1534,(R (R (R u43 Z2193 43) u59 59) u171 171)⟩,⟨⟨(R u71 Z309 71),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z985,Z4078,Z985,Z985⟩,Z1705,Z2340⟩,⟨⟨Z512,Z3488,Z512,Z512⟩,(R u7 Z1127 7),Z1848,(R Z2485 u110 110)⟩,⟨⟨(R u6 Z651 6),Z3898,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1357,Z2014,(R Z2698 u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z2880 u64 64) u184 184),Z88,Z88⟩,⟨Z878,Z4001,Z878,Z878⟩,Z1553,(R u60 Z2235 60)⟩,⟨⟨(R u1 Z370 1),(R (R Z3313 u96 96) u124 124),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1019,Z4109,Z1019,Z1019⟩,Z1741,Z2386⟩,⟨⟨Z556,Z3550,Z556,Z556⟩,Z1176,Z1886,Z2560⟩,⟨⟨(R u7 Z700 7),Z3918,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R (R Z1427 u90 90) u96 96) u124 124),Z2048,Z2736⟩⟩,⟨⟨⟨Z189,(R Z2908 u119 119),Z189,Z189⟩,⟨Z926,Z4021,Z926,Z926⟩,(R u32 Z1590 32),(R (R Z2274 u107 107) u124 124)⟩,⟨⟨(R u65 Z411 65),Z3353,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1054 u69 69),Z4138,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1797 u107 107),Z2412⟩,⟨⟨Z579,Z3665,Z579,Z579⟩,(R u57 Z1229 57),(R u6 Z1923 6),Z2630⟩,⟨⟨Z735,Z3938,Z735,Z735⟩,Z1465,(R u57 Z2081 57),Z2764⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3178,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z957,(R Z4042 u51 51),Z957,Z957⟩,(R u1 Z1659 1),Z2317⟩,⟨⟨Z460,Z3415,Z460,Z460⟩,⟨(R u70 Z1093 70),(R Z4157 u51 51),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1828,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z619,Z3769,Z619,Z619⟩,(R (R (R (R u26 Z1292 26) u28 28) u58 58) u154 154),(R u7 Z1971 7),(R u60 Z2665 60)⟩,⟨⟨(R Z790 u96 96),Z3961,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u26 Z1488 26),(R (R Z2143 u58 58) u170 170),Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2815,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z847 26),Z3985,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u32 Z1538 32),Z2223⟩,⟨⟨(R u71 Z313 71),Z3247,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z992,Z4083,Z992,Z992⟩,Z1716,Z2345⟩,⟨⟨(R Z526 u107 107),Z3498,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u71 Z1139 71),Z1852,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z664 70),Z3902,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1365,Z2022,Z2703⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z2884 u64 64) u184 184),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z896 u90 90),Z4005,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1573,(R u60 Z2239 60)⟩,⟨⟨(R u1 Z379 1),Z3318,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1028 u5 5),Z4115,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1745,Z2390⟩,⟨⟨Z562,Z3613,Z562,Z562⟩,Z1190,Z1895,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u7 Z706 7),Z3924,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1449 u157 157),Z2059,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z2927 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z933,(R Z4026 u51 51),Z933,Z933⟩,(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),Z2280⟩,⟨⟨(R u26 Z424 26),Z3375,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u6 Z1060 6),Z4142,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1803,Z2424⟩,⟨⟨Z590,Z3690,Z590,Z590⟩,(R u57 Z1235 57),(R u70 Z1935 70),(R (R Z2643 u113 113) u119 119)⟩,⟨⟨Z746,Z3943,Z746,Z746⟩,(R Z1476 u125 125),(R u121 Z2100 121),Z2768⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z972 u28 28) u148 148),Z4047,(R (R Z972 u28 28) u148 148),(R (R Z972 u28 28) u148 148)⟩,(R u65 Z1675 65),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z477,Z3425,Z477,Z477⟩,⟨(R u70 Z1100 70),Z4163,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1833,Z2466⟩,⟨⟨(R Z628 u69 69),Z3817,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1322,(R u7 Z1977 7),Z2676⟩,⟨⟨(R u1 Z798 1),Z3965,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 (R u26 Z1493 26) 32),Z2158,Z2791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2797,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z808 1),Z3970,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u26 Z1500 26),(R (R Z2168 u110 110) u122 122)⟩,⟨⟨(R u7 Z296 7),(R (R Z3208 u110 110) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z978,Z4069,Z978,Z978⟩,Z1693,Z2332⟩,⟨⟨(R u43 Z487 43),Z3445,(R u43 Z487 43),(R u43 Z487 43)⟩,(R u7 Z1113 7),Z1839,Z2471⟩,⟨⟨(R u6 Z638 6),Z3825,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R (R Z1346 u28 28) u59 59) u155 155),(R u71 Z1993 71),Z2685⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2832 u51 51),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u26 Z856 26),Z3992,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u32 Z1544 32),(R u43 Z2228 43)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3261 u119 119) u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z999,Z4089,Z999,Z999⟩,Z1724,Z2353⟩,⟨⟨Z534,Z3519,Z534,Z534⟩,(R u71 Z1153 71),(R Z1874 u5 5),Z2541⟩,⟨⟨(R Z682 u110 110),Z3909,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1371,Z2034,Z2713⟩⟩,⟨⟨⟨Z141,Z2900,Z141,Z141⟩,⟨Z903,Z4012,Z903,Z903⟩,(R Z1581 u96 96),Z2260⟩,⟨⟨(R u65 Z396 65),Z3323,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1039,Z4121,Z1039,Z1039⟩,(R Z1769 u51 51),Z2396⟩,⟨⟨Z569,Z3641,Z569,Z569⟩,(R Z1213 u96 96),Z1905,Z2586⟩,⟨⟨(R u71 Z721 71),Z3929,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1454 u61 61) u157 157),(R u57 (R u43 Z2067 43) 57),Z2756⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u121 Z2944 121),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z945,Z4033,Z945,Z945⟩,(R u1 Z1644 1),(R Z2298 u173 173)⟩,⟨⟨Z434,Z3384,Z434,Z434⟩,⟨(R u6 Z1073 6),Z4148,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1820 u164 164),(R Z2434 u107 107)⟩,⟨⟨(R Z604 u5 5),Z3746,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u121 Z1261 121),(R u70 Z1950 70),(R u60 Z2658 60)⟩,⟨⟨(R u32 Z758 32),Z3950,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1481,Z2122,Z2778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2803,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z824 65),Z3976,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1529 u90 90) u96 96),(R u43 Z2185 43)⟩,⟨⟨(R u71 Z302 71),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z982,Z4073,Z982,Z982⟩,Z1699,Z2336⟩,⟨⟨Z501,Z3471,Z501,Z501⟩,(R u7 Z1122 7),Z1844,(R Z2482 u110 110)⟩,⟨⟨(R u6 Z647 6),Z3895,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1353,(R Z2005 u119 119),(R Z2694 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2863,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z868,Z3998,Z868,Z868⟩,Z1549,(R u43 Z2232 43)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3298,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1003,Z4106,Z1003,Z1003⟩,Z1731,(R u43 Z2383 43)⟩,⟨⟨(R (R Z552 u28 28) u140 140),Z3545,(R (R Z552 u28 28) u140 140),(R (R Z552 u28 28) u140 140)⟩,Z1170,Z1881,Z2551⟩,⟨⟨(R u7 Z694 7),Z3915,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1409,Z2042,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨Z164,Z2905,Z164,Z164⟩,⟨(R Z923 u51 51),Z4017,(R Z923 u51 51),(R Z923 u51 51)⟩,(R Z1585 u96 96),(R (R Z2270 u107 107) u124 124)⟩,⟨⟨(R u65 Z405 65),Z3328,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1048,(R Z4134 u51 51),Z1048,Z1048⟩,Z1784,Z2406⟩,⟨⟨Z576,Z3651,Z576,Z576⟩,(R u57 (R u26 Z1223 26) 57),(R u6 Z1918 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z729 71),Z3935,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1459,(R u57 (R u43 Z2076 43) 57),Z2760⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u121 Z3040 121),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z950,Z4039,Z950,Z950⟩,(R u1 Z1653 1),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z448,Z3390,Z448,Z448⟩,⟨(R u70 Z1086 70),(R Z4153 u51 51),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1825 u164 164),Z2444⟩,⟨⟨Z613,Z3756,Z613,Z613⟩,(R u26 Z1277 26),(R u7 Z1965 7),(R u60 Z2662 60)⟩,⟨⟨Z778,Z3956,Z778,Z778⟩,(R u32 Z1485 32),(R (R Z2138 u58 58) u170 170),Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2809,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z835 65),Z3980,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1535 32),(R (R (R u43 Z2194 43) u59 59) u171 171)⟩,⟨⟨(R u71 Z310 71),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z986,Z4079,Z986,Z986⟩,Z1707,Z2341⟩,⟨⟨(R Z522 u107 107),Z3489,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u7 Z1129 7),Z1849,Z2486⟩,⟨⟨(R u6 Z653 6),Z3899,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1359,Z2016,(R Z2699 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z2881 u64 64) u184 184),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z884,Z4002,Z884,Z884⟩,Z1560,Z2236⟩,⟨⟨(R u1 Z373 1),(R (R Z3315 u96 96) u124 124),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1022,Z4111,Z1022,Z1022⟩,Z1742,(R u43 Z2387 43)⟩,⟨⟨Z557,Z3606,Z557,Z557⟩,(R u32 Z1178 32),Z1889,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u7 Z701 7),Z3921,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1428,Z2049,(R (R (R Z2747 u113 113) u119 119) u125 125)⟩⟩,⟨⟨⟨Z190,(R Z2909 u119 119),Z190,Z190⟩,⟨Z928,Z4023,Z928,Z928⟩,(R u32 Z1595 32),Z2276⟩,⟨⟨(R u65 Z412 65),Z3355,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1055 u69 69),Z4139,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1798 u107 107),Z2416⟩,⟨⟨Z580,Z3668,Z580,Z580⟩,(R u57 Z1231 57),(R u6 Z1924 6),Z2640⟩,⟨⟨Z739,Z3940,Z739,Z739⟩,Z1466,(R u57 Z2083 57),Z2765⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z958,Z4043,Z958,Z958⟩,(R Z1661 u161 161),Z2320⟩,⟨⟨(R Z468 u90 90),Z3417,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u70 Z1095 70),Z4158,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1829,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z622,Z3773,Z622,Z622⟩,(R (R (R (R u26 Z1293 26) u28 28) u58 58) u154 154),(R u7 Z1973 7),Z2666⟩,⟨⟨(R Z791 u96 96),Z3962,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1490,Z2145,Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2820,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z849,Z3986,Z849,Z849⟩,(R u32 Z1539 32),(R u43 Z2224 43)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3256,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z995,(R Z4084 u51 51),Z995,Z995⟩,Z1718,Z2346⟩,⟨⟨Z527,Z3500,Z527,Z527⟩,(R u71 Z1142 71),Z1860,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z667 70),Z3903,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1366,Z2023,Z2704⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z2885 u64 64) u184 184),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z897 u90 90),Z4006,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1575,(R u60 Z2240 60)⟩,⟨⟨(R u1 Z382 1),Z3319,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1032,Z4116,Z1032,Z1032⟩,Z1746,Z2392⟩,⟨⟨Z563,Z3632,Z563,Z563⟩,Z1193,(R Z1900 u69 69),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z709 u143 143),Z3925,(R Z709 u143 143),(R Z709 u143 143)⟩,(R (R Z1450 u61 61) u157 157),Z2060,(R (R (R Z2752 u113 113) u119 119) u125 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u57 Z2928 57),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z935,Z4027,Z935,Z935⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2281⟩,⟨⟨(R u26 Z427 26),Z3376,(R u26 Z427 26),(R u26 Z427 26)⟩,⟨(R u6 Z1063 6),Z4143,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1804,(R Z2429 u107 107)⟩,⟨⟨Z596,Z3696,Z596,Z596⟩,(R u121 Z1255 121),(R u70 Z1938 70),(R Z2644 u113 113)⟩,⟨⟨(R u32 Z749 32),Z3944,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1477 u125 125),(R u121 Z2107 121),Z2770⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3199,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z973 u28 28) u148 148),Z4063,(R (R Z973 u28 28) u148 148),(R (R Z973 u28 28) u148 148)⟩,(R u65 Z1679 65),(R (R Z2327 u110 110) u125 125)⟩,⟨⟨(R u43 Z478 43),Z3427,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u70 Z1102 70),Z4164,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1835,Z2467⟩,⟨⟨(R Z631 u69 69),Z3818,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1334,(R u7 Z1978 7),Z2677⟩,⟨⟨(R u1 Z800 1),Z3966,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 (R u26 Z1494 26) 32),(R (R Z2164 u110 110) u122 122),Z2792⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2311898 ok2311898)
