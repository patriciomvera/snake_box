import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2209013 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 17114833145) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 12483354682) (lf 12013838499) (lf 12013838499)) (lf 8523341855) (lf 8389369885)) (node (node (lf 1433735) (lf 3178789) (lf 1433735) (lf 1433735)) (node (lf 58827026554915) (lf 128654940913716) (lf 58827026554915) (lf 58827026554915)) (lf 12027664488512300269574) (lf 15504023779)) (node (node (lf 100615582834835) (lf 3375445) (lf 100615582834835) (lf 100615582834835)) (lf 401453) (lf 15906480331) (lf 2040041)) (node (node (lf 2214830101) (lf 3424633) (lf 2214830101) (lf 2214830101)) (lf 136901614297241) (lf 990910679573102740) (lf 69826438291503))) (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (node (lf 12148056227) (lf 16912539772) (lf 12148056227) (lf 12148056227)) (lf 4228358193) (lf 1826911)) (node (node (lf 1543675923) (lf 3522861) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 119859250413626) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14564335815) (lf 13134568226422340206628)) (node (node (lf 31337759301653) (lf 3277149) (lf 31337759301653) (lf 31337759301653)) (lf 12550824099) (lf 7449731143) (lf 129207851638955)) (node (node (lf 14832607389) (lf 3408255) (lf 14832607389) (lf 14832607389)) (lf 11584825526706189451290) (lf 999917878962077846) (lf 7449747505))) (node (node (node (lf 1122313) (lf 3162383) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 14630920282) (lf 15503581351) (lf 15503581351)) (lf 5570617411) (lf 122610245099727)) (node (node (lf 801725406134829203) (lf 3277117) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879686309) (lf 125358687682646) (lf 11879686309) (lf 11879686309)) (lf 58829979623499) (lf 1892455)) (node (node (lf 6789122479188201341064) (lf 3424613) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996995733) (lf 663631) (lf 7315693645)) (node (node (lf 12819112095) (lf 1491077) (lf 12819112095) (lf 12819112095)) (lf 4094124077) (lf 51133398278171) (lf 25233924200))) (node (node (node (lf 1417373) (lf 3375385) (lf 1417373) (lf 1417373)) (node (lf 15637881009) (lf 116558433779736) (lf 15637881009) (lf 15637881009)) (lf 11953868503918561476612) (lf 193520355475536)) (node (node (lf 117110136283283) (lf 3227973) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 139653278580836) (lf 7449468967) (lf 7449468967)) (lf 1053955576194228418) (lf 1071984270166769830)) (node (node (lf 120407194837147) (lf 3285391) (lf 120407194837147) (lf 120407194837147)) (lf 855785096552530086) (lf 51132995624981) (lf 1067481769849749676)) (node (node (lf 270361) (lf 16644087928) (lf 270361) (lf 270361)) (lf 103916399665309) (lf 120960977551514) (lf 16980484317)))) (node (node (node (node (lf 1204357) (lf 2081020) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 14362402902) (lf 15235080355) (lf 15235080355)) (lf 105015911309487) (lf 121510733455565)) (node (node (lf 1695919) (lf 3326245) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 12483739706) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15503777987) (lf 15772475619)) (node (node (lf 118209782161559) (lf 3490133) (lf 118209782161559) (lf 118209782161559)) (lf 3959857203) (lf 14832738501) (lf 13355938164705535475754)) (node (node (lf 6241361941) (lf 3539321) (lf 6241361941) (lf 6241361941)) (lf 16711622809) (lf 1540282755446358086) (lf 140203773485263))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (node (lf 12148121765) (lf 10201735192) (lf 12148121765) (lf 12148121765)) (lf 4094042145) (lf 6376087583)) (node (node (lf 1812127763) (lf 3375413) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 136351925076026) (lf 3020251173) (lf 3020251173)) (lf 15638077637) (lf 128108474425541)) (node (node (lf 10330428900450345598996) (lf 3318163) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 33538930286643) (lf 14966989007) (lf 1062978719843958954)) (node (node (lf 2214846487) (lf 3539327) (lf 2214846487) (lf 2214846487)) (lf 103916399648923) (lf 119311441764505) (lf 1657385143260479568))) (node (node (node (lf 368657) (lf 3293455) (lf 368657) (lf 368657)) (node (lf 127005875298467) (lf 15436226662) (lf 127005875298467) (lf 127005875298467)) (lf 13356277955) (lf 140202699612319)) (node (node (lf 46731190509587) (lf 3350935) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218149) (lf 138552827412566) (lf 15906218149) (lf 15906218149)) (lf 12175328513094859710530) (lf 13208364209916567371814)) (node (node (lf 7969822190145161576584) (lf 3359079) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163571348) (lf 5839167571) (lf 68726792429645)) (node (node (lf 14966579355) (lf 14228168788) (lf 14966579355) (lf 14966579355)) (lf 68723570860085) (lf 12765570287955625001034) (lf 206716307046456))) (node (node (node (lf 253969) (lf 3490073) (lf 253969) (lf 253969)) (node (lf 1044936280432230564) (lf 126454038577176) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 117111747289283) (lf 193520221159456)) (node (node (lf 117110136348821) (lf 3211591) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 139653412798566) (lf 11879702695) (lf 11879702695)) (lf 5167996997) (lf 66527500755045)) (node (node (lf 102815008776339) (lf 3457393) (lf 102815008776339) (lf 102815008776339)) (lf 855784546461073558) (lf 1531274456545771540) (lf 7449960551)) (node (node (lf 1335331) (lf 17046741118) (lf 1335331) (lf 1335331)) (lf 139100905971885) (lf 6241869901) (lf 2089087)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 15301927012) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 139103053766813)) (node (node (lf 270353) (lf 3309863) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 15302312036) (lf 102815948431523) (lf 102815948431523)) (lf 118211393151171) (lf 15772442787)) (node (node (lf 118209782210711) (lf 3424599) (lf 118209782210711) (lf 118209782210711)) (lf 3959840787) (lf 1695823) (lf 13355938164155175485482)) (node (node (lf 10537361557) (lf 3391869) (lf 10537361557) (lf 10537361557)) (lf 34638710399019) (lf 12617996332616565440534) (lf 1144045712696983758))) (node (node (node (lf 73735) (lf 3227913) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 1491089) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1441185969377509408) (lf 8523604047)) (node (node (lf 5570256915) (lf 3506485) (lf 5570256915) (lf 5570256915)) (node (lf 4094009381) (lf 119860995244116) (lf 4094009381) (lf 4094009381)) (lf 14564335753) (lf 130307766132933)) (node (node (lf 84122774184073) (lf 3440993) (lf 84122774184073) (lf 84122774184073)) (lf 29140480991253) (lf 16040714443) (lf 8389501035)) (node (node (lf 4228112411) (lf 1187845) (lf 4228112411) (lf 4228112411)) (lf 102816351084699) (lf 16711885013) (lf 1657384043480219696))) (node (node (node (lf 630829) (lf 3195157) (lf 630829) (lf 630829)) (node (lf 11208532105) (lf 16644186232) (lf 11208532105) (lf 11208532105)) (lf 15235342531) (lf 1004422578034032798)) (node (node (lf 46732801155093) (lf 3473729) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 128657491050586) (lf 3288719403) (lf 3288719403)) (lf 120410282221763) (lf 13208364209366475784230)) (node (node (lf 50031738724379) (lf 3506535) (lf 50031738724379) (lf 50031738724379)) (lf 105015777091763) (lf 6107619411) (lf 130307900350669)) (node (node (lf 8191210140627843104918) (lf 14630821978) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094074909) (lf 12765570287405265141786) (lf 136904768684216))) (node (node (node (lf 385055) (lf 3244315) (lf 385055) (lf 385055)) (node (lf 1044936280432214152) (lf 139648178307096) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 15369609413) (lf 6778806339)) (node (node (lf 7822230220957683957892) (lf 3162443) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 138555109113976) (lf 12819226795) (lf 12819226795)) (lf 7315529805) (lf 15638257893)) (node (node (lf 837756402579759250) (lf 3391859) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119897) (lf 121510599237781) (lf 8523735143)) (node (node (lf 6644080675) (lf 1187975) (lf 6644080675) (lf 6644080675)) (lf 1135011022429913244) (lf 68725718605909) (lf 1720444884026638398)))) (node (node (node (node (lf 1597603) (lf 3260675) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 15704580202) (lf 55528894341157) (lf 55528894341157)) (lf 1144019321196298414) (lf 995415378645057692)) (node (node (lf 1319057) (lf 3260715) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 16912924796) (lf 129204361715875) (lf 129204361715875)) (lf 8486466157489704943750) (lf 59930162520101)) (node (node (lf 7896026205551489900678) (lf 3359067) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12148170899) (lf 5302214727) (lf 130307900137643)) (node (node (lf 12684894365) (lf 3506557) (lf 12684894365) (lf 12684894365)) (lf 32439015923739) (lf 122609976533143) (lf 1144045712428351662))) (node (node (node (lf 1122439) (lf 3244301) (lf 1122439) (lf 1122439)) (node (lf 11745419427) (lf 14228267092) (lf 11745419427) (lf 11745419427)) (lf 5033730115) (lf 52232909938719)) (node (node (lf 12013707411) (lf 3359035) (lf 12013707411) (lf 12013707411)) (node (lf 11879686315) (lf 136353669906516) (lf 11879686315) (lf 11879686315)) (lf 1044953874094915720) (lf 1062977070778040484)) (node (node (lf 119307280507017) (lf 3539297) (lf 119307280507017) (lf 119307280507017)) (lf 11363446580124630417428) (lf 8781650092566125297862) (lf 59930565189709)) (node (node (lf 6375858207) (lf 10201636888) (lf 6375858207) (lf 6375858207)) (lf 846779546229620890) (lf 1117012018962530456) (lf 203416228479026))) (node (node (node (lf 1679505) (lf 3211543) (lf 1679505) (lf 1679505)) (node (lf 12416589989) (lf 17046839422) (lf 12416589989) (lf 12416589989)) (lf 46734412128323) (lf 6376104017)) (node (node (lf 99516071190675) (lf 3424579) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 126459138850916) (lf 3154468903) (lf 3154468903)) (lf 129206509461699) (lf 131407143297191)) (node (node (lf 10404368998033204142098) (lf 3457387) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015777091735) (lf 6107586579) (lf 139104127590605)) (node (node (lf 270367) (lf 15436128358) (lf 270367) (lf 270367)) (lf 68723570810925) (lf 122610245001371) (lf 208915598639164))) (node (node (node (lf 1302673) (lf 3522845) (lf 1302673) (lf 1302673)) (node (lf 32438613270563) (lf 117659824472116) (lf 32438613270563) (lf 32438613270563)) (lf 1630279) (lf 6913024035)) (node (node (lf 47830836387863) (lf 3342667) (lf 47830836387863) (lf 47830836387863)) (lf 16040583343) (lf 100344827939109294114947140) (lf 1908967)) (node (node (lf 1286173) (lf 3539315) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 990910679573102740) (lf 8523735087)) (node (node (lf 6644129827) (lf 12080701492) (lf 6644129827) (lf 6644129827)) (lf 4228341807) (lf 6241820749) (lf 17114718399))))) (node (node (node (node (node (lf 548883) (lf 17047716088) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 14227767303) (lf 15235063971) (lf 15235063971)) (lf 69823216705583) (lf 68725718556749)) (node (node (lf 1695879) (lf 3195173) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 136351522422836) (lf 58827831894059) (lf 58827831894059)) (lf 12027736546106338197510) (lf 15772459235)) (node (node (lf 118207768879251) (lf 3391829) (lf 118207768879251) (lf 118207768879251)) (lf 11879702701) (lf 14027432133) (lf 1925227)) (node (node (lf 4093911069) (lf 3449251) (lf 4093911069) (lf 4093911069)) (lf 12416622745) (lf 1761367) (lf 140203773485287))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (node (lf 15369281699) (lf 17046683655) (lf 15369281699) (lf 15369281699)) (lf 4228325425) (lf 6376087639)) (node (node (lf 1812111379) (lf 3408175) (lf 1812111379) (lf 1812111379)) (node (lf 1053944578930204834) (lf 125356808634426) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15638143175) (lf 13134550210374361710628)) (node (node (lf 31338296188951) (lf 3342685) (lf 31338296188951) (lf 31338296188951)) (lf 12550824083) (lf 7449862223) (lf 1071986469458690250)) (node (node (lf 8117414157133615939732) (lf 3441023) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559979) (lf 122060220711062) (lf 7315726417))) (node (node (node (lf 1188959098322862084) (lf 3211535) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15503646887) (lf 15301640209) (lf 15503646887) (lf 15503646887)) (lf 6644359235) (lf 140202699612375)) (node (node (lf 1220629) (lf 3309885) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 126458199326806) (lf 12685025453) (lf 12685025453)) (lf 58829979639883) (lf 57731273482311)) (node (node (lf 7969714099905612644488) (lf 3457381) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916265447573) (lf 663629) (lf 7315693613)) (node (node (lf 14966595743) (lf 12482723845) (lf 14966595743) (lf 14966595743)) (lf 4094124061) (lf 52232909905995) (lf 206716307046456))) (node (node (node (lf 1679517) (lf 3408153) (lf 1679517) (lf 1679517)) (node (lf 15637815433) (lf 117657945423896) (lf 15637815433) (lf 15637815433)) (lf 11953940561512599404548) (lf 193520355475488)) (node (node (lf 99516339658901) (lf 3293509) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 128658296356966) (lf 7449600047) (lf 7449600047)) (lf 1053962173398221003) (lf 1071983720075411622)) (node (node (lf 102814874558611) (lf 3375473) (lf 102814874558611) (lf 102814874558611)) (lf 855785096552530070) (lf 46734814781461) (lf 1135037413930401964)) (node (node (lf 88521290514576) (lf 16912449541) (lf 88521290514576) (lf 88521290514576)) (lf 139100906021045) (lf 122060489179290) (lf 16980484285)))) (node (node (node (node (lf 1335429) (lf 2081016) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 14630469639) (lf 12013887651) (lf 12013887651)) (lf 105015911309471) (lf 139103053766869)) (node (node (lf 927837191354318982) (lf 3162407) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 96218878664867) (lf 14228570196) (lf 96218878664867) (lf 96218878664867)) (lf 14430101703) (lf 15504007363)) (node (node (lf 100615985488019) (lf 3539285) (lf 100615985488019) (lf 100615985488019)) (lf 3557187619) (lf 15906480325) (lf 109411845445267746617638954)) (node (node (lf 6241624093) (lf 3187075) (lf 6241624093) (lf 6241624093)) (lf 1116994424628740248) (lf 1540282755446358038) (lf 140203773485231))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 15369347237) (lf 12080021521) (lf 15369347237) (lf 15369347237)) (lf 1441185969646010416) (lf 6376054863)) (node (node (lf 3422740499) (lf 3391797) (lf 3422740499) (lf 3422740499)) (node (lf 7315234859) (lf 138550948364346) (lf 7315234859) (lf 7315234859)) (lf 15638143173) (lf 130307497681093)) (node (node (lf 10330428896601853558792) (lf 3342687) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339638579221) (lf 16040730831) (lf 1071985919098699946)) (node (node (lf 4228128799) (lf 1105925) (lf 4228128799) (lf 4228128799)) (lf 103916399583387) (lf 16711885015) (lf 1657385143260479536))) (node (node (node (lf 630801) (lf 3326223) (lf 630801) (lf 630801)) (node (lf 127005875364007) (lf 15704342545) (lf 127005875364007) (lf 127005875364007)) (lf 13624713411) (lf 140202699579599)) (node (node (lf 46732801122323) (lf 3375425) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 139652339056726) (lf 15906349229) (lf 15906349229)) (lf 12175328519692063703115) (lf 108202919607636519910162470)) (node (node (lf 7969822190145161560200) (lf 3408231) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 828761849185206420) (lf 6107603027) (lf 68726792429613)) (node (node (lf 12819095703) (lf 14362001413) (lf 12819095703) (lf 12819095703)) (lf 68723570860077) (lf 12765570287955625000986) (lf 16712016089))) (node (node (node (lf 385041) (lf 3522841) (lf 385041) (lf 385041)) (node (lf 1044931881714614408) (lf 128653061865496) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 125907840311491) (lf 1859683)) (node (node (lf 6641530511650192507012) (lf 3227975) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 136355146301546) (lf 12819243183) (lf 12819243183)) (lf 7315497035) (lf 8121032807)) (node (node (lf 120407194820755) (lf 3482023) (lf 120407194820755) (lf 120407194820755)) (lf 1515577) (lf 1531270608053633044) (lf 8523735147)) (node (node (lf 2617548835) (lf 139271) (lf 2617548835) (lf 2617548835)) (lf 139100905971869) (lf 8389369947) (lf 210015244632158)))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 15435874311) (lf 29140078338083) (lf 29140078338083)) (lf 140200551833775) (lf 139103053717709)) (node (node (lf 401425) (lf 3162411) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 15436529766) (lf 129204227498147) (lf 129204227498147)) (lf 127007486173379) (lf 8634112179769926238370)) (node (node (lf 6715326495144419672198) (lf 3473751) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282405043) (lf 5436465227) (lf 131407546245323)) (node (node (lf 12684861595) (lf 3416479) (lf 12684861595) (lf 12684861595)) (lf 33539064487963) (lf 122610110881991) (lf 1144045712696983726))) (node (node (node (lf 188423) (lf 3326217) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 12482723857) (lf 1368103) (lf 1368103)) (lf 1441184869865881632) (lf 8523603999)) (node (node (lf 82814444134824463330082835) (lf 3522869) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234853) (lf 125358553464916) (lf 7315234853) (lf 7315234853)) (lf 1044953874766020804) (lf 128108474179749)) (node (node (lf 101715094462613) (lf 3473761) (lf 101715094462613) (lf 101715094462613)) (lf 31339638464533) (lf 14966972615) (lf 7315742797)) (node (node (lf 6375596059) (lf 1089553) (lf 6375596059) (lf 6375596059)) (lf 855787295844221098) (lf 14564368537) (lf 811091))) (node (node (node (lf 9887797121271134814212) (lf 3227925) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15637733541) (lf 16912449553) (lf 15637733541) (lf 15637733541)) (lf 15235375299) (lf 1144036915530088606)) (node (node (lf 46732801187861) (lf 3506497) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 136354072559706) (lf 3288719399) (lf 3288719399)) (lf 129206375243971) (lf 128108608643271)) (node (node (lf 50031738740763) (lf 3359083) (lf 50031738740763) (lf 50031738740763)) (lf 101717107957927) (lf 5839151171) (lf 130307900350637)) (node (node (lf 1318945) (lf 15301640197) (lf 1318945) (lf 1318945)) (lf 8389107765) (lf 122610379350219) (lf 2072701))) (node (node (node (lf 647199) (lf 3277083) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 12215287860) (lf 1400875) (lf 1400875)) (lf 15369674949) (lf 6778806307)) (node (node (lf 7822230220957885309060) (lf 3195211) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452267) (lf 139654620758136) (lf 16040452267) (lf 16040452267)) (lf 6241755205) (lf 15638257893)) (node (node (lf 981871590655615122) (lf 3424627) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639513) (lf 119311307415701) (lf 7449927759)) (node (node (lf 2886000675) (lf 10200743943) (lf 2886000675) (lf 2886000675)) (lf 1135011022429847708) (lf 51133398294557) (lf 1720444884026638398)))) (node (node (node (node (lf 873787397950718084) (lf 3293443) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10773132750418740527108) (lf 16643981319) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1144019321196298398) (lf 1135028616763703452)) (node (node (lf 1450129) (lf 3309867) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 17047142526) (lf 129205167055019) (lf 129205167055019)) (lf 14564253893) (lf 55531981545509)) (node (node (lf 7896026205551422750854) (lf 3391835) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12550856883) (lf 6375989323) (lf 131407411962059)) (node (node (lf 14832378013) (lf 3539325) (lf 14832378013) (lf 14832378013)) (lf 94902964506261946789871642) (lf 122060287959238) (lf 7449976913))) (node (node (node (lf 1237127) (lf 3260685) (lf 1237127) (lf 1237127)) (node (lf 12282290339) (lf 14362001425) (lf 12282290339) (lf 12282290339)) (lf 5570601027) (lf 69825364418639)) (node (node (lf 10403111059) (lf 3391803) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 138552693194836) (lf 11611234469) (lf 11611234469)) (lf 1044953874766020744) (lf 1044961022799544484)) (node (node (lf 119309428007063) (lf 3309923) (lf 119309428007063) (lf 119309428007063)) (lf 11363464594523139899412) (lf 1712209) (lf 59930565189677)) (node (node (lf 86441664369572614550798358) (lf 12080021509) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 855786745484361882) (lf 1794139) (lf 1859763))) (node (node (node (lf 1286277) (lf 3227927) (lf 1286277) (lf 1286277)) (node (lf 12416491657) (lf 98966247473176) (lf 12416491657) (lf 12416491657)) (lf 55530505150531) (lf 6376103969)) (node (node (lf 117108257235091) (lf 3490115) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 128658162139236) (lf 4228243499) (lf 4228243499)) (lf 129207314800843) (lf 1071984270166999238)) (node (node (lf 10404369013426501156891) (lf 3506539) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 105015642841239) (lf 102157552558725185994768402) (lf 139104127590573)) (node (node (lf 2214830105) (lf 15704342533) (lf 2214830105) (lf 2214830105)) (lf 68723570810909) (lf 122060556427466) (lf 1711436585126035516))) (node (node (node (lf 1433745) (lf 3408159) (lf 1433745) (lf 1433745)) (node (lf 58826892337187) (lf 119858847760436) (lf 58826892337187) (lf 58826892337187)) (lf 56630151012419) (lf 7181459523)) (node (node (lf 47830836371475) (lf 3440973) (lf 47830836371475) (lf 47830836371475)) (lf 8781505959783715651750) (lf 14027432139) (lf 16712016101)) (node (node (lf 2214830107) (lf 3252619) (lf 2214830107) (lf 2214830107)) (lf 136901614297269) (lf 120960776315028) (lf 69826438324327)) (node (node (lf 87650737709102135901454371) (lf 1490951) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228341791) (lf 8389369941) (lf 17114587327))))) (node (node (node (node (node (lf 548899) (lf 17047716088) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 14228185172) (lf 11476983971) (lf 11476983971)) (lf 69823216705567) (lf 68725718556701)) (node (node (lf 1433759) (lf 3227941) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 138550545711156) (lf 58827831861283) (lf 58827831861283)) (lf 13893165251) (lf 15369789635)) (node (node (lf 100615985504407) (lf 3424597) (lf 100615985504407) (lf 100615985504407)) (lf 97318457409680) (lf 14832771277) (lf 59930565173291)) (node (node (lf 6241394717) (lf 3473785) (lf 6241394717) (lf 6241394717)) (lf 16711622837) (lf 52232641470535) (lf 131407411994831))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 17046757502) (lf 125905692565667) (lf 125905692565667)) (lf 4228325409) (lf 6376087631)) (node (node (lf 3422724115) (lf 3440943) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 126456320278586) (lf 1417261) (lf 1417261)) (lf 14564253833) (lf 13134568224772871192612)) (node (node (lf 31338296188949) (lf 3211615) (lf 31338296188949) (lf 31338296188949)) (lf 6863008549520194945170) (lf 14027448523) (lf 1071986469458690218)) (node (node (lf 1302559) (lf 3473791) (lf 1302559) (lf 1302559)) (lf 105016045559963) (lf 14564384981) (lf 7315529777))) (node (node (node (lf 1253513) (lf 3244303) (lf 1253513) (lf 1253513)) (node (lf 100617059360931) (lf 15302008932) (lf 100617059360931) (lf 100617059360931)) (lf 6644392003) (lf 122610245099679)) (node (node (lf 29138736029715) (lf 3277119) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 128657222615126) (lf 15906250925) (lf 15906250925)) (lf 58829979607107) (lf 57731273252903)) (node (node (lf 7969822190145161576596) (lf 3506533) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103915996881045) (lf 14027448525) (lf 8389501005)) (node (node (lf 10671579287) (lf 12483338298) (lf 10671579287) (lf 10671579287)) (lf 8389107771) (lf 52232909905947) (lf 25233924152))) (node (node (node (lf 1679533) (lf 3424537) (lf 1679533) (lf 1679533)) (node (lf 15637880969) (lf 119856968712216) (lf 15637880969) (lf 15637880969)) (lf 14295802051) (lf 1585318752055590944)) (node (node (lf 117108525703317) (lf 3342661) (lf 117108525703317) (lf 117108525703317)) (node (lf 91277957943850287122169894) (lf 136354877866086) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1679437) (lf 1908841)) (node (node (lf 120407060603027) (lf 3408241) (lf 120407060603027) (lf 120407060603027)) (lf 828762948696850582) (lf 51132995510293) (lf 1135037413527748780)) (node (node (lf 88521290481808) (lf 16912523388) (lf 88521290481808) (lf 88521290481808)) (lf 139100906021037) (lf 1810525) (lf 16980353213)))) (node (node (node (node (lf 1597573) (lf 2064632) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 14630838362) (lf 15235113123) (lf 15235113123)) (lf 140200551866551) (lf 121510733455517)) (node (node (lf 1187857) (lf 3211559) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 14362787926) (lf 102816082665643) (lf 102816082665643)) (lf 15503843527) (lf 15504007331)) (node (node (lf 118208171532435) (lf 3359063) (lf 118208171532435) (lf 118208171532435)) (lf 3557187603) (lf 15906611405) (lf 13355938164705535279146)) (node (node (lf 85837127663781805736280084) (lf 3219847) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1531963) (lf 1540278906820018198) (lf 140203773452495))) (node (node (node (lf 1613957) (lf 3178761) (lf 1613957) (lf 1613957)) (node (lf 15369412773) (lf 12080783412) (lf 15369412773) (lf 15369412773)) (lf 1441185969646010400) (lf 8523604055)) (node (node (lf 5570224147) (lf 3424565) (lf 5570224147) (lf 5570224147)) (node (lf 3288703013) (lf 139650460008506) (lf 3288703013) (lf 3288703013)) (lf 14564237449) (lf 130307497681061)) (node (node (lf 10330428900450345598984) (lf 3375457) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 33538661834789) (lf 13893198023) (lf 1941613)) (node (node (lf 6375612447) (lf 1089543) (lf 6375612447) (lf 6375612447)) (lf 105015911276699) (lf 14564384921) (lf 1657385143260282928))) (node (node (node (lf 368645) (lf 3522835) (lf 368645) (lf 368645)) (node (lf 8486322024707295297670) (lf 15704662122) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15235326147) (lf 140202699579551)) (node (node (lf 29139004497941) (lf 3408193) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 125358956118106) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410416455883) (lf 13208337187768711561254)) (node (node (lf 1269787) (lf 3424615) (lf 1269787) (lf 1269787)) (lf 846776247694688404) (lf 5704933443) (lf 110016824868412175078228012)) (node (node (lf 14966579351) (lf 14362386518) (lf 14966579351) (lf 14966579351)) (lf 68723570860061) (lf 12765570287955624935450) (lf 16712016057))) (node (node (node (lf 647185) (lf 3162395) (lf 647185) (lf 647185)) (node (lf 1044936279761125512) (lf 136349643374616) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 125908377182403) (lf 6913040483)) (node (node (lf 7822122132367603810436) (lf 3293511) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040468655) (lf 138554169589866) (lf 16040468655) (lf 16040468655)) (lf 5436448837) (lf 8121032805)) (node (node (lf 120409073901723) (lf 3539313) (lf 120409073901723) (lf 120409073901723)) (lf 3825639449) (lf 1531274456545656852) (lf 7449960527)) (node (node (lf 2885984291) (lf 1187847) (lf 2885984291) (lf 2885984291)) (lf 851282596235411612) (lf 6241869853) (lf 210015244632126)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 55528357404707) (lf 15436144742) (lf 55528357404707) (lf 55528357404707)) (lf 140200551833759) (lf 139103053717661)) (node (node (lf 663569) (lf 3195179) (lf 663569) (lf 663569)) (node (lf 129205167038635) (lf 15704965226) (lf 129205167038635) (lf 129205167038635)) (lf 127008023044291) (lf 1876069)) (node (node (lf 7895918115861830975622) (lf 3490135) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550840499) (lf 5436465223) (lf 130307900334283)) (node (node (lf 14832345243) (lf 3441021) (lf 14832345243) (lf 14832345243)) (lf 34638576115755) (lf 122610110881943) (lf 1076488969238724782))) (node (node (node (lf 319495) (lf 3178765) (lf 319495) (lf 319495)) (node (lf 56628003266595) (lf 12483436602) (lf 56628003266595) (lf 56628003266595)) (lf 1597507) (lf 52232909938767)) (node (node (lf 10134659219) (lf 3178809) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 126458065109076) (lf 7315365933) (lf 7315365933)) (lf 972891882010476680) (lf 130307497435301)) (node (node (lf 119307280507029) (lf 3490145) (lf 119307280507029) (lf 119307280507029)) (lf 11363464596172608782372) (lf 16040714439) (lf 7315742765)) (node (node (lf 4228112407) (lf 1187973) (lf 4228112407) (lf 4228112407)) (lf 855787295844221082) (lf 136903762026649) (lf 811059))) (node (node (node (lf 1286289) (lf 3277077) (lf 1286289) (lf 1286289)) (node (lf 12416508041) (lf 16912621692) (lf 12416508041) (lf 12416508041)) (lf 1017924579749298371) (lf 1144036915530023070)) (node (node (lf 83417800140907063963435012) (lf 3522881) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 138553095848026) (lf 4228259887) (lf 4228259887)) (lf 129207314784459) (lf 131407143526599)) (node (node (lf 50031738707987) (lf 3391851) (lf 50031738707987) (lf 50031738707987)) (lf 101717107957911) (lf 5839151123) (lf 139104127639757)) (node (node (lf 2214846489) (lf 15301910628) (lf 2214846489) (lf 2214846489)) (lf 8389107757) (lf 122610379350171) (lf 208915598770268))) (node (node (node (lf 647215) (lf 3440925) (lf 647215) (lf 647215)) (node (lf 32438747504683) (lf 102266661453876) (lf 32438747504683) (lf 32438747504683)) (lf 125908377247941) (lf 7181492323)) (node (node (lf 1237015) (lf 3244363) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 139654889193596) (lf 12819226791) (lf 12819226791)) (lf 7315497029) (lf 16712016103)) (node (node (lf 981886983952629915) (lf 3473779) (lf 981886983952629915) (lf 981886983952629915)) (lf 1405189058262892568) (lf 121510330671253) (lf 7449927727)) (node (node (lf 3422871587) (lf 10201653272) (lf 3422871587) (lf 3422871587)) (lf 1135011022027194524) (lf 68725718605901) (lf 1720444884026638398)))) (node (node (node (node (lf 1089541) (lf 3326211) (lf 1089541) (lf 1089541)) (node (lf 10773348923200854310916) (lf 16644104312) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1144019321196232862) (lf 1135028616763637916)) (node (node (lf 1712273) (lf 3391789) (lf 1712273) (lf 1712273)) (node (lf 129205167022243) (lf 116560715481146) (lf 129205167022243) (lf 129205167022243)) (lf 15637995717) (lf 59930162274341)) (node (node (lf 1253401) (lf 3440987) (lf 1253401) (lf 1253401)) (lf 12282388643) (lf 7449731147) (lf 131407411962027)) (node (node (lf 12684861589) (lf 3359103) (lf 12684861589) (lf 12684861589)) (lf 11584834534455804051498) (lf 122060287959190) (lf 7449976881))) (node (node (node (lf 1368199) (lf 3293453) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 14362484822) (lf 15503515811) (lf 15503515811)) (lf 6644342851) (lf 69825364418591)) (node (node (lf 12013723795) (lf 3440955) (lf 12013723795) (lf 12013723795)) (node (lf 12684992683) (lf 139652204838996) (lf 12684992683) (lf 12684992683)) (lf 1044953874766004360) (lf 1062975421309026468)) (node (node (lf 101715094446217) (lf 3375461) (lf 101715094446217) (lf 101715094446217)) (lf 11363464596172608667668) (lf 5436465229) (lf 68726792478765)) (node (node (lf 10805829787) (lf 12080685108) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 52233044189211) (lf 1851570))) (node (node (node (lf 1417349) (lf 3277079) (lf 1417349) (lf 1417349)) (node (lf 15637880997) (lf 12215058456) (lf 15637880997) (lf 15637880997)) (lf 55531042021443) (lf 6376005665)) (node (node (lf 99516339626131) (lf 3178821) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 136354743648356) (lf 7449468971) (lf 7449468971)) (lf 129207314768067) (lf 1071984270166999206)) (node (node (lf 10404369013426501148690) (lf 3539307) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 100617327796375) (lf 1744981) (lf 1135037413930598604)) (node (node (lf 2214830105) (lf 15704563818) (lf 2214830105) (lf 2214830105)) (lf 95509714816837451367415836) (lf 122060556427418) (lf 1711436585126035516))) (node (node (node (lf 1695889) (lf 3522847) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 125356405981236) (lf 58827831877675) (lf 58827831877675)) (lf 56630687883331) (lf 7181459491)) (node (node (lf 10256524826167014998022) (lf 3162451) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1450033) (lf 13758980293) (lf 16712016101)) (node (node (lf 1946378261) (lf 3375481) (lf 1946378261) (lf 1946378261)) (lf 12416639129) (lf 118761551593620) (lf 61030076833871)) (node (node (lf 11208532131) (lf 1491079) (lf 11208532131) (lf 11208532131)) (lf 8523341883) (lf 6241820701) (lf 140203773386943))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17047716088) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013854883) (lf 14362001415) (lf 12013854883) (lf 12013854883)) (lf 11732696719070832476190) (lf 105181121517887267174711324)) (node (node (lf 1695903) (lf 3309861) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 139650057355316) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14430036163) (lf 15369789603)) (node (node (lf 118208171548823) (lf 3473749) (lf 118208171548823) (lf 118208171548823)) (lf 1466419) (lf 15906513101) (lf 13355938164705535475786)) (node (node (lf 4093878293) (lf 3506553) (lf 4093878293) (lf 4093878293)) (lf 136901614280857) (lf 52232641372183) (lf 131407411994799))) (node (node (node (lf 1122437) (lf 3514795) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 10200743953) (lf 125906229436579) (lf 125906229436579)) (lf 4228259873) (lf 8523604059)) (node (node (lf 5570207763) (lf 3457327) (lf 5570207763) (lf 5570207763)) (node (lf 3288703019) (lf 128655343566906) (lf 3288703019) (lf 3288703019)) (lf 15637995657) (lf 13134568226422339960868)) (node (node (lf 10330320810210796666888) (lf 3277151) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1482805) (lf 14027448519) (lf 1071986469458493610)) (node (node (lf 2214846491) (lf 3506559) (lf 2214846491) (lf 2214846491)) (lf 103916399648939) (lf 136903762043093) (lf 7047094321))) (node (node (node (lf 237585) (lf 3260687) (lf 237585) (lf 237585)) (node (lf 127005338427555) (lf 15435874321) (lf 127005338427555) (lf 127005338427555)) (lf 97322144410151951708749891) (lf 140202699612367)) (node (node (lf 46730922074131) (lf 3309887) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 136353804124246) (lf 12684992677) (lf 12684992677)) (lf 12175256455500821782594) (lf 13208364209916567371846)) (node (node (lf 7969822186296669536392) (lf 3539301) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163571364) (lf 114912791199888) (lf 8389500973)) (node (node (lf 12819095707) (lf 14227767301) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 52232909840411) (lf 206716307046456))) (node (node (node (lf 918828892453732484) (lf 3473689) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 828759099600830600) (lf 125354526933016) (lf 828759099600830600) (lf 828759099600830600)) (lf 15369543875) (lf 193520355377184)) (node (node (lf 117110136316053) (lf 3162439) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 138553901154406) (lf 11879702699) (lf 11879702699)) (lf 5436448843) (lf 7047274597)) (node (node (lf 120409073885339) (lf 3441009) (lf 120409073885339) (lf 120409073885339)) (lf 855785096552431766) (lf 1531274456545771588) (lf 1957999)) (node (node (lf 88521156264080) (lf 17046683653) (lf 88521156264080) (lf 88521156264080)) (lf 139100906021021) (lf 6241869909) (lf 139104060407996)))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 15301640199) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551866543) (lf 139103053766861)) (node (node (lf 139273) (lf 3227943) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 14631223386) (lf 129204361732267) (lf 129204361732267)) (lf 15503909063) (lf 15772442819)) (node (node (lf 118209782145171) (lf 3408215) (lf 118209782145171) (lf 118209782145171)) (lf 3959840803) (lf 8707854109071898132676) (lf 13355929156955920744490)) (node (node (lf 10805813403) (lf 3375485) (lf 10805813403) (lf 10805813403)) (lf 34638710399027) (lf 1540282755446259734) (lf 140203773452463))) (node (node (node (lf 1105927) (lf 3211529) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 1490961) (lf 125906229502117) (lf 125906229502117)) (lf 1441185969645944864) (lf 6376054815)) (node (node (lf 3422773267) (lf 3473717) (lf 3422773267) (lf 3422773267)) (node (lf 7315267629) (lf 117661971955796) (lf 7315267629) (lf 7315267629)) (lf 15637979273) (lf 125909316706469)) (node (node (lf 10330428900450345582600) (lf 3408225) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 33538661834773) (lf 14966972619) (lf 7315742821)) (node (node (lf 2080595991) (lf 1106053) (lf 2080595991) (lf 2080595991)) (lf 105015911211163) (lf 136903762043033) (lf 1657385142991847472))) (node (node (node (lf 368669) (lf 3178773) (lf 368669) (lf 368669)) (node (lf 12416508069) (lf 16643981329) (lf 12416508069) (lf 12416508069)) (lf 13624729795) (lf 1144036915530088654)) (node (node (lf 46731190542357) (lf 3440961) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 126458467762266) (lf 1433647) (lf 1433647)) (lf 129206509478091) (lf 13208364209916567142438)) (node (node (lf 32437673631771) (lf 3457383) (lf 32437673631771) (lf 32437673631771)) (lf 846777897163456660) (lf 5704933395) (lf 139104127639781)) (node (node (lf 14966841503) (lf 14630469637) (lf 14966841503) (lf 14966841503)) (lf 4094074925) (lf 12765561280206010400794) (lf 16711884985))) (node (node (node (lf 647175) (lf 3195163) (lf 647175) (lf 647175)) (node (lf 1044936280432230536) (lf 138548666662936) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 14295867589) (lf 7181475939)) (node (node (lf 7822230218758660702340) (lf 3342663) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11745452199) (lf 139653681234026) (lf 11745452199) (lf 11745452199)) (lf 6241787981) (lf 136904835916005)) (node (node (lf 120409073868947) (lf 3359091) (lf 120409073868947) (lf 120409073868947)) (lf 8120639541) (lf 121510599237829) (lf 7449960495)) (node (node (lf 3422855203) (lf 1105937) (lf 3422855203) (lf 3422855203)) (lf 1135011022429913260) (lf 51133398294605) (lf 210015244501054)))) (node (node (node (node (lf 1597587) (lf 3227907) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 15704342535) (lf 55528894275619) (lf 55528894275619)) (lf 860289795624386718) (lf 1135028616763703500)) (node (node (lf 1187977) (lf 3244331) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 16644489336) (lf 102816082649251) (lf 102816082649251)) (lf 127008023109831) (lf 57731139264549)) (node (node (lf 7896026202252887867526) (lf 3539287) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12148170915) (lf 6376005711) (lf 130307900334251)) (node (node (lf 10805813397) (lf 3473789) (lf 10805813397) (lf 10805813397)) (lf 34638576115739) (lf 119311441649815) (lf 1144045712696787118))) (node (node (node (lf 581639) (lf 3195149) (lf 581639) (lf 581639)) (node (lf 1324083581831888902) (lf 14227767313) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 4765294659) (lf 69825364451415)) (node (node (lf 10403094675) (lf 3211577) (lf 10403094675) (lf 10403094675)) (node (lf 90673421238059478307651620) (lf 128657088397396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1044949476048404616) (lf 1062977070778040516)) (node (node (lf 101715094462601) (lf 3514795) (lf 101715094462601) (lf 101715094462601)) (lf 11363464596172608782356) (lf 16040845519) (lf 68726792478821)) (node (node (lf 6375596055) (lf 10200743941) (lf 6375596055) (lf 6375596055)) (lf 855787295844155546) (lf 16711884953) (lf 679987))) (node (node (node (lf 1417361) (lf 3162391) (lf 1417361) (lf 1417361)) (node (lf 15637880999) (lf 17046683665) (lf 15637880999) (lf 15637880999)) (lf 1613893) (lf 1144036915261587614)) (node (node (lf 83418980732527781374738436) (lf 3547567) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 139652607492186) (lf 7449485359) (lf 7449485359)) (lf 120410416439491) (lf 127008828350631)) (node (node (lf 10404224882845128286226) (lf 3441003) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015777091751) (lf 6107586627) (lf 139104127639725)) (node (node (lf 2214846489) (lf 15435874309) (lf 2214846489) (lf 2214846489)) (lf 8389107741) (lf 121510733373595) (lf 208915598770236))) (node (node (node (lf 9961593105864873607174) (lf 3490077) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827026571307) (lf 116560312827956) (lf 58827026571307) (lf 58827026571307)) (lf 8412670172895966150788) (lf 6913024067)) (node (node (lf 47830433718291) (lf 3260747) (lf 47830433718291) (lf 47830433718291)) (lf 16040452263) (lf 7315628109) (lf 16712016103)) (node (node (lf 981886983818403986) (lf 3506547) (lf 981886983818403986) (lf 981886983818403986)) (lf 12416639157) (lf 120960776315076) (lf 8523735119)) (node (node (lf 3422904355) (lf 12080021511) (lf 3422904355) (lf 3422904355)) (lf 1564735) (lf 68725718605853) (lf 17114718431)))) (node (node (node (node (lf 73733) (lf 3350935) (lf 73733) (lf 73733)) (node (lf 11611185315) (lf 16912449543) (lf 11611185315) (lf 11611185315)) (lf 1144019320927797406) (lf 1135028616360984732)) (node (node (lf 1204243) (lf 3440941) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 117660227125306) (lf 837765199746654370) (lf 837765199746654370)) (lf 13356277897) (lf 13134568226422340206660)) (node (node (lf 18143619768341) (lf 3490139) (lf 18143619768341) (lf 18143619768341)) (lf 12282388627) (lf 6375989319) (lf 131407411765419)) (node (node (lf 14832345237) (lf 3383707) (lf 14832345237) (lf 14832345237)) (lf 11584834534455804051482) (lf 118761685827734) (lf 7449944145))) (node (node (node (lf 1630343) (lf 3326221) (lf 1630343) (lf 1630343)) (node (lf 12282355879) (lf 14630469649) (lf 12282355879) (lf 12282355879)) (lf 5033746499) (lf 105785658223678075989245982)) (node (node (lf 12013756563) (lf 3522875) (lf 12013756563) (lf 12013756563)) (node (lf 15906218155) (lf 119861129461846) (lf 15906218155) (lf 15906218155)) (lf 1663051) (lf 1062977070777794724)) (node (node (lf 119309428007061) (lf 3391845) (lf 119309428007061) (lf 119309428007061)) (lf 101716973740181) (lf 5436465229) (lf 8389501029)) (node (node (lf 10805829783) (lf 1490949) (lf 10805829783) (lf 10805829783)) (lf 4094124085) (lf 51133398278219) (lf 2039929))) (node (node (node (lf 1679493) (lf 3326231) (lf 1679493) (lf 1679493)) (node (lf 12416589961) (lf 102264782405656) (lf 12416589961) (lf 12416589961)) (lf 55531042086981) (lf 6241787937)) (node (node (lf 117108525670547) (lf 3195205) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 138553766936676) (lf 4228243495) (lf 4228243495)) (lf 981897982156300482) (lf 1044962122311188646)) (node (node (lf 102815008792731) (lf 3309933) (lf 102815008792731) (lf 102815008792731)) (lf 105015642742935) (lf 51132995625029) (lf 1135037413930598572)) (node (node (lf 270365) (lf 16643981317) (lf 270365) (lf 270365)) (lf 103916399665325) (lf 999920078253801626) (lf 1711436585126035516))) (node (node (node (lf 1302663) (lf 3391779) (lf 1302663) (lf 1302663)) (node (lf 32438747488291) (lf 126455917625396) (lf 32438747488291) (lf 32438747488291)) (lf 56630687948871) (lf 106993846205060452603936802)) (node (node (lf 10256777031044682629126) (lf 3342675) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 401455) (lf 14832738507) (lf 1908965)) (node (node (lf 6241361947) (lf 3408249) (lf 6241361947) (lf 6241361947)) (lf 16711622839) (lf 120960574849172) (lf 69826438291535)) (node (node (lf 11476967587) (lf 12482723847) (lf 11476967587) (lf 11476967587)) (lf 8523341871) (lf 8389369933) (lf 140203706269886))))))
set_option maxRecDepth 524288 in
private def p2209013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2edc3de4c9793be2fac4db89cb0b5e324c6204c75804a008c01088ab120631d264ac3d30bf6318a5d9c02300420ce45d8830713862ecc1b14c63804600846314c9397d626dc1c089be9923311c647cba70b1132364c189109917267c4864c8999121f2c60d4c8997d626dc643c387190b16dc3e84c838b5e310638087d098772e4c49e49439876275a412c6e50dfa1bdc4e989d717721dc44a187ed104a269261dcbb913a52316423896111892fde34187bc97d72fac62089de909700940108bf6903f01dc40f884a986710c43d0866697d72fac4df80f5186630ea62ec3c9073d30ce6418c8518020fdc61989e310023172619cc8713860f146194c8787ee103462ec9e7188e26744158901180a3172642cc1b19070db44dd4c8198ce1faa61dcbeb01ea30ea63dc5510c46172a61dc9bf18f61f3c0f0801f004204bc4328823119e2184415899d190230041b189bb063630ec1df89c299030fdc2168c4713ce200420689e3078a270a63dc1e118f531fe3dd872498f7007c010812f10ca208c4678861105626744df8c7b137630ec1e983bf13c6270c400831b13ce18b43f78c7d87ee31c263dcc0117360c4c1bd83f70fa210b41de8253068d31de0b785e297d7272c07a8beb0b5631da63cc903132624ba63bc9b113560db44df89bb18022e6c11f859f0b3a14cc0e7808a98eb0ce4639c7b70ad52fae4e580f5004a008400f8beb13ce20044f181e1025e218c43288211046240c4988c73171e2fdc4e34c738c42190c33185eb139d2fae5f583f701ea0ff44e18c09137d31c61bf836298df1b5c3de477f8efe1faa5f5c9cb0b56008400f8beb13ce20044f181e1025e219441188cf085a0f4c60d89ba97d7272c07a8bea98db0dec3e84beb8042007c0f0812f10c220ac4ce8beb0b3931ae0f0812e98d305bc1dd4c67978a24f2632c2f50839318e19e8c5f0fb12ee601280231771318623986b698bf2c644564c33986631762d889c698b719ac3de4c338bf630cc6024c599632241262bc77118ab19b43634c538cda1b32628c7d3189f1fa44044c4d8cda1dc437386c89897090c36e4c49863610341da4c478c5a1fba620c1e1188131163408c43891e1b6a620c3730042007c6144c3f84862f7261ecbc5125930ee0118021003e04bc19e8c39985a218a61bc2f5011530d64118930986724243ec882713312d4e5a9899c986330b44664c2f90d2209c4c387c4985b264c4554c2b932624fa614c7c5025e261c613c93710d130963bd86d0984711bc2bb4c2190462602436c98b10d9307e1de842c983b26044c188ce98371c045e64c198fde148c3f64c17862a0ed260ac07702b2210c437c98d10dd304e39f86e71721304626e85e0981f162429087ea981b20ac4ce87ee98170f8c1da4c0986fe0c6c1b14c07868a1af2602c0250042300e2a4856a98030c4c1bd836297ff0f143ec4bfd8c82136c2f14bfb88d215da5fcc75b00cd2fde2fd856c97eb1f645f9c97f17e3264c4c84bef8bd620844c887d897db169c3e84ba1804a00845d04beb8c421fba5f4c6210b392f9e32285a297cb2f8419a48b3905222ca5f1cbdf12052f864558bdf904225fc3e24bdd86260ddc1b24bdb904e24225ecc56b17af250c4b5890697ab0ce45e9c90917a324dc4584bcf9326240a5e6c3850fa12f2e3b887c917931fb45e3c97d178b267c4ce4bc38d8e2f065c9897c977f26044c18966977b190c2d14bbb8bd61f625dcc66d0d452ede4d5801d176b0c7c18e801a911f25ec44748b9905622e25d9c9b11356102c204808a97630c245d7c02300420ce25d6c48f173d2eae23984bc975311fc2c485230d8d2e9e488898313452e964bd88ea8c6b154431a8ba388fe16225d0c54b0ad52e7e2d2859e96d32da44554b9d8a96271a5cdc31306f60d925ccc48f0b56167a44cc87312c222625cbc30907920cd25cac8a91727267c4a44b918cda1a825c7c5a70b392e361688286971710e427484c708c62e26478898b11b92dee29a8b7a970f1e3c29a808a970b0a743954b838cde1cbc3844b81847a1bdc36f4b7f8cde1cdc3834b7d931e254e4cf895296f70be40454b798d1a006a5bbc501057e019a5b9c68516e52dd61d485dc96e71a1c00d4b71851a0eda5b7c56708f2115c22a4b6d8d0e1ef25b5c93f16d3264c4bf4b6792d6253a5b2c0c30ad12d8e19a82110d792d86208864d0ffd2d7e0e785dc96bb05bc2ee4b5b904a250a5acc58b0ad22d4c4864b578fc21c8a5aac6890f792d4e415890096a31bf435b4b39800e086459c4b4f8c1e019a5a6c3e7165d2d2e190832300352d26392872b059614040334b4790862d160298815106d2d0e3b486c89683203c0034b3f8d1e13743944b3d8d1e1a4400d4b3b800e2ce6029880f166f262c41a4b358dda1a82599c90d105625f43e04b3188f21622597c7570eaa019a596c4db1657191c2ed4b298f762c3a593c73f164b0f4c3eb4b23891e166a242c48509ae1152590c00700ee204c4c68842963f210c03b4b1d8186030258dc7d51633208c4ca4b17889a112c3914b1588f21b32589c1090b3d2c4637587c2961f090c36f4b0d8dda1f0a585c22106952c26073857c960f1bac3e04b0588e62c0e11686ba96031bac53f4aff95f208b457d4afd8dd62ad257dc36b068e2be61b78a7295ef2bdc56e86e715c92bde37686eb15b1) (q (ReplayFast.packedGroup 6 0xd923f8c7f1145216dc5288a4d102a3576376866f1ab31f044bf8821127e355639786a09a830ef43f347f1818620546a087f114aa35545288d399ab216ac51e87d5132a208c4828d391ab715242b44d598bf634e26abc053098e23c441a4cdd8136025c1b58cdc9aab293433786ed1aa72f8c35047f19a822054526866f0fe2200452883731aa31bb43e48b6b0d41353e4008a509a9b09243714d3f84921b7a3f8cd3f0d2a016402b80550fe21d843f385710c311fc65268a591a7e047434a807d00f6016402b8055136a1d843b587e703c217942b880f301da005400b8319016e0a8427083b90bc628d43108663187a1fc26a5c3730f89352627085e29a7f29343978d3e9a8707842164d3f9a7e29441de80c3102a350c51683711a8f2f8419e4d43949a19bc1a283431a861a8449f882112fe35161b987c69a87026c04b86e504e135063978a4c91ab1a4c3de48299052235269fc11d0136025c02a89b50f9e1f2c2d88271068a03ca69ec3bd01860dac1a1833d145934ee3b58d369a7316c451c4d378c5a1faa3eec5490bf61f742b44815949a19bc10888151042252c66d8a511a7234da3eecc590fb934e666d87cf14a134de04d809704ce09c411986e50dee2d0c5244d358f9609c258ccb19128134ce1bd8313068d34c61bf827099b72054410897f19b534be37487c09a5b1dec3644cdb8422026c04b87c10dca336a695c553168134a60f081289a4f1cdc2fd87d49a4b115c2bf4d238e5a1f9a690c7370fad347e2a6854f1675347618b831900351ce6337873908be1a7a68dc055136a0d1c1a7831901d934663e782709a2f1f8c1d94d158cde1cbc689c6ed0d3d205640a8a490422026c04b8a310486342a688c3f706d1204e4c688129a1f07842194d0d819a07740944d0b8df209aa5a3cb4700ed34261588d07855a10aa59bc053166e222a666cccd0e1d33e615882ad08652056526866f0e5e1da4373893f0422026c04b869f19f229443e0897d130220ac411894912ce1b243d5823303d60ab41338815145a34161bb8a3099f3115c360809d0136025c03e807b13e216ac380826b04e212dc1bf8cf8902b240c45589ed1362026c04b808d0f8225f44c0882b104625244b386c90d8e1ea43d58233086e13b4133836b1a0a2054409883711be001c0298461061a03242a78337031615a2682c2d313da223411b4d038e221c2427584c69a030e141384cff819a0cda601c0d1180533f60f0866699f707840964cf9849a006424c4cf78ece33d611986c899e70dbc18483bf066933c63978b9099db0efc6764cef8df21b6a676c66f0f8e25f44bf882b104225bc455893f0f720cdc19a854f0a9a158c06982170432001c34f880f0e722044675c83500a5333e3108627199d33a61e9836f0fb2339e5f987c499cb1cc4671cb1b130133864bf8cdf904226446634cdd84de090c5184cdb84e20dac3e24cd98a92335e068856899ab2f8c34f4cd392fe1f02668c3710f89333e2ed8a40999b0b741434bd997b21a7a665c5890ad611e422b84b6968320445a04cc9930e2f6c2b44cc787a61f62662c0d1066d330e13e82850b9617240a88155098a130459d47f187fa1fc2478c98b11e10fc622584fd08ed0fbe1f8806107dd330605e8112997f090c1374cbd848e1b7a65dc2470db932e62848476996f2b043738ac2996b27644ea8cb38d021aea658c5e30bb6168c05d861102e12d3e3088b4e995f123436d4cad8b52167a655c4670d7532a61b787c497c72dac3e04bb7847209b25d9c82517662edc5f14bdf84760d925dbc825176e272c5ef89c7180a240c410897f0f8226fc41280f517ba090c37589d6976f2fac4db85ad17660dac5f589b701ea26c40228149028e065c06c8ca9176e1682654c0f513560074243801b137e08ec5ee4ca7934631d661087c097bf2fac4db85b3104a2ecc5ef8be386de26ea5e4cbc90f812f7e1b58beb136e03d44d8801d01ce05142be857b03361424033822906960c4c4df4bb3904a2f8c4dd8bb3138e2f7c63a4bb3994e20945f189bb137e03d401180211766272c3e2897d12fe20ac410899d11560ce45d8830713860d8c1fb840d188e279a5d9c82517c626ec4df8beb136e03d42d4859f0b3a14cc5f080f51765329e4df8beb06fa26da652c72d0d6d209e4138c04993f188c3314be397c620945f589b7193e1f144bf8821120630142d989c69947090c1b24c9f97d626dc2d689ca98df31bc2d14c1f979e25fa413c9090f86209c4c34be3993e20945f589b701ea26fc189836307ee2f8c4e587c512fe260441088231206233c60289c701ce05141a481d3183d2f8e07a831306ca0d8c17a88251946271c5f189b113562e844e7859f0b3a1914299808a99472fac4db80f501ce051c128834a994301140a34c9f97d60e0c4db4c9d8d121b6a64dc23306c932664158c97921a162264ac7e30d71209641289df0e020dac5f58c85136d324e5e2898e991316bc3e84c638e5a1eb25dbc1c303c520964ef8c9717d626dc2db8c93191226ec0118021137e2edc4e38c05192a24244f18827100222c43e889e706720c1c4124bb7937e324c64489bb004600843e88bb71002279c412830706360ce44e188a907fa20ac4ce8c46904b03d41b183f710492ede011802113c60f4c19e8c63115a17944118995164e15dc4e9846d0d52) (ReplayFast.packedGroup 6 0x37ea6cbc09d012e1b943758d970975381e2b7805500b2186437f8baa9c0b0fdc03c805507fa28c451a831b076a05cc05d859c9c0708b45164bab813a025c5d54e0192d625a25a5cb4b053d37fe1b5814b145137f603d807d0d061a043ca4dfb8f82307c2b34dd388e6374a6fcc3190f792f46340822d0de61aea484c90917a20cda6fbc3fd0fd9336e526872f19b637d633786a09be71bcc35b4ded908a01da671cce30f8137ae6f38bf30f8115be520805500b218642d9856f0b6229422b7ca290ade17942d28a3d0aa2188c6f589831bd937c64c08983126237be3118d8c9bdb24c46c64deb813a025c48889810b1211e46ea84b69bd330f43314c3583c2198c61a87c8926b24dc49a4db781ea11e46db4de78e621f5238fc71f081a28c26f2c01702de35225b9cb73148936c6232857c96fb2df43844821904236c26b7c22d06991c7e38f881100f601e402b80550ffe377c1d983b51ade05cc00a8de50f7935be0b78d6f0f7937865f987de9bbf0c6c5184dd38dfe1ada6d9c48908a90ec626e8b3f0762178a6d8c9910fa91c7e02b80550fca1c7c18a83f48e3f1f94408807d00b2015430e87ff0f7a35bc00b816f0bc60eec38f84e09adf01f403d89f1136a2de459e87949023179403c89f10c4220446d88db31ade29445188dd306f60c4c6e387fb1802378408a892f01c220841a489911bbd379638e82a09ba728c46d98dd300b2015c02a83f51bca28d462485d50c3937966e98a55146235bc52888110c4217945ff8991104224bc33181e1145216c46f1c3811881371e04c80971b8d378604c80970cc607845148dc78b620e1c6e34ddf877a374c52a85e50fb136de6db81429bbb0f243ec4ddb81ea162a6b7cddb132220844bf8d6f195228b26b7cddb132220844bf8db1102218842f28d750f8a28a42d98d6e9aef016402a861c9adf0dcc6bb8a31145204040738d6e9bb7374c52a85e517fe28d43ea8cc70e7e1cc45168a45149a376618a8bf69baf0c543de4dd58dca1f026e9cdb1102201f403c860b0ca1374603e80790cad373e586873f19c537365c9898e9b9726746e4c99f12c5371e073814a9b8b027404b86e50979370e3b886eb1b83329c3f54db19b6236ce6d988089b7f358c3b88a4d16aa29226dec6630fb236ee5f8892e9b73026404b8109070205226d9c81100fa01e430586549b63015402c86430c3a18842f2880114a236cc6d888110b4a027404c80970292052c2cc8db78aea12d26d9c5e50c42015402c86430c3a20045288db3146136d63b486750d8d36ce1be8db19aea28a25c2c691170936a60618da89b5f03841a64dad8132025c1b58373146228a408485a9029136ae0848cac9b53115c2be4da79af21ef2415c4570969204602c8055102220ac32186189b371c741dd4c45845a09c2415c05900aa18642e9881114b22dbc310807d00f628c46d18a511b4e366c52687971ac62674415897d160e1f0452486e51889369e52c881100b2015430c85d3146218846d18a51148a1bb43e0897d105626746b18a4d14b2188403d80571b4e1a243de831b063a0a7c39587670fd5369e52c8621149236963b887ea9b4716ac6cf4823929a208c6d0c9a30fd5367e3808d9d86fe1f426cdc07b00ae1d3c34187290f7a0c6c18e829e9b331cb434f4d97891e29226caca491b27027404b848f0dea16ac25d4d918e02363e2d587d09b1b07843314d8b81a20ce26c4c9a31b0f260c4a64d8581a233243e34d818132025c1b583711b01360e34487229b0328a46bfc109029135ee02a89b50212043c0764b6f80b2015430f481180fa01e432b805900aa187c03c807d0ca2174c51c8a3d102220046bd8b6f1afb0c4c5184b6f94a21eec31085e513e226d45168a31063e006c654854912fa25fc4158821121a240c5b785889af70c745184b59877e0e7a408c07900fa19442ea8b590c4217944084d79802a005c3494d71921e264c4b848118f7a20446a74cf1813a025c03e89f100b226d424c8477096d204651c8a3d0136025c4088ca90f8a1f04516836b0dca28c4138826f045a090c6b848118a92027404b89f1136a25f44bf898110562084411890d120624fc498858b0b12356c2b386610cc603d405084790186115c21b84ed03be030425b8b3d0dca29345bc8a491022006c3428a4519b633c2408ca4d13da26c404681e90d0e001c522880f19b620445c888350e76014a5bcc9f1136a1a2c5bc4d778132025c1b58373029228a26b8ca490dd229125acca39147a35c45288b590c42179404c80971aea28a40a4814306d6030c3e28c1f1ab535d61b981e10f8a198c61acc35130135c603e807900b2015432b88010c3d2d6651c86210bca01f403c805900aa195c30f8d4f147a03d42a48b590b16030c4868d71105628b44be8ca89ae303d451e85490b16243441589010ace115c6b780171ae135ce116834a9ae3027404b807d13e212f425a86f9093135be04c809700f227c408a811b06f2052a5acc54916b135b6645897c9ad70efc51a4d69818603441a48a2c990329645268815190134e62a4856699971f2c6658a4d0e5e200469c8a549acf026c04b837f197d35964008a54999716c451c8a4d14b218b46658d638ed61faa665c549013a025c4ce89a31056208c48089111995358623c84b6990318b4337872f0ed632043504d5f86fe))) (q (q (ReplayFast.packedGroup 6 0x1ec26bbc0c30132025c6bb4d7b8186026404b862d0b1635de07a8141192f0df45184b4b86120cd2482ca45147224145a58a5896df03d42c64b4b8cda1ba436085490b06027404b807900aa27c403e8d2f1bf626144be845712d6267c722894f121a12d4366858d093208cc07a8017089e28c42f18e2902e226762068368920b1ba42a4862d1a5e37ec4be8457133e391464b471f9c3e29244ce8905072215bc38f860b148a28e45a5880114b12d2e373866d0a92027404b862d0ee2387459ec4791c29267648283911c3e160c04e809713e201f471e49058e3e200448249118e861a82482c5e507221c7c2b7860b1472152452c862d0f962cf44d1899d1c72260c4cf8457120a2444496856d0b6e162c331811f14512cf670f8a490ee234dc1c8494d949a250639b87d48e3f15bc5b78a550722387c5248583102201ec03c8057136a27c402c8d7b1c8e37343b387690ee2293452c871f0ffe28d41fb8417078a39244ca89911306264c4a0894d119a35dc3e886fd148a1d943368b4b1c861eec59e857d016a0d9472282330d99392652a8e1f149237343b8886914b137362f283911c3e292452a8b6f1af6160c7238e0b148a19b439f8dcd1c8a115c58dc69f163625026e6ca550e7e387c524866d0bca0e445b78d7b0b06391c6e686c69c8f1b9470c4e45813a025c23c84b49c87115c2398a450cda1cfc720c6e70d3d38fe5168313069138f637d84bd0976119c24c4e3b86360da271cc09d012e268c4c189111ac2162268ec9b513e23472705c5b11c1538de62c85669c6b260c4824e338ace2c6c48248218f5220844b24e1f8dee387a718ca351c570c6c3de4e1f9ace28c26bdc05900aa16c430f48ab930625021c8ca3d072229442d588aa9ad31f845a548ab872229447158801147a20441c88a510ade1674518810f1c56166c71487bd0c1628e46dc8a291af6296407a87e503c222ac1fb8359069235a4516836d1c3e04a44d1886593062192714ce211c622ed2455c07900aa26d44f8807d00b21eec4558e29076605c2718c44f0bc538ae7158a309c5338a43de4e2f8e42178a716c7b70ad138ae51e839114a2204402a89b500b2187c2d38b8f0b3636e40878c4f14b238ac075857d093a3672715c56f147a20442cd807900aa26d44f8807d00b20c4c38f87bd02e238a659e84511a9137366e687d49c4f169459148ab80f6015c4da89f1115538960c1866296971ef4391872509ba082c5a54391872228f2711c017017635226e0c7c112fe264c4c888698bca2ffc6e04391872216944344e1f97961fb2637c72107752f2e3b8876b14921a2452648ab841a2cf41504597817e05c21c8ca310ade21a440885e518de2924583897f130a26044c9896b130624fc4a788cf1262165c1c88b73089e178c71087bc87231794408856f10d228e45b78c6f14922c1c4bf8993127e26144b5894f1302260c46789310b2e255445586eb00f601e403e85a3021228a470f8a4d0f2a19d43b487bd060e0c6c1ad8313146a32c43ff8a2d097e29641b880d10e222f2c1c883369c3f01e44da89f11c3e1ef25b9cbb50f79165e52486eb136a27c42cb85a3021e2cf466d8b728b2f1eec3358a4908f2165c36686c7046616b41b2836914520dac1fb81e10cd233b63d0843098df15bc408807d00b233b408485a3092a2ed463787bd0bc61a242704bb5936a27c45da4c6f82123884637837d06c9388603c805506360c7c0b84ced8ade2dbc51c881113da023403c89b513e226c4514848f0b46043c5bc87bd060e0c6c1ae83131c3e28d436f8a2d149a1b94378837119da291270fc5a3021e0c6c18e8cb109ba006a706c68119c30c4c3de4869902226d44f885e51b2e21a452a8a310b3a043c7068a4919c228b418987c112fe264c4c88de7108a29326c0ca450e7e1f52670ca551b0233845884e0d946220442ce810f0b3626d44f8849516f2006c703c31d0f7937c64da89f11a3a1ef26e0c71f146936de3358b791c1a2922598c0bb076921a6408856f0c1628e46cb87c1130e24dc434898512d6253c2cd859d166204245184b31945228c407a8479136a27c408781e106e604a40688a2d091e0c4c52487bd0cd62cf436388eb8ed229323bbc1e10cd115be02a80590c32381c522856f1482027404c80970bca2cc452886ed0eee28f42a886230f8237c44be8a29133e24342c48db70b151dde408856f0eee2c8c5244777902215bc2f28a411c0e29145988a510eee29642cd84790b3a36b437689b513e219b4588898512d6253c36387670ed21ffc5268a3106b6043c422cb3d0f791dde37686270eee29243b88dc08eef1b045918a3d0aa2189c4f6808d1b821f043bc877712fe26044be89931306267c48d89311346243433187ef035601dc422897b11d616242e4843f090538762c486c71c372d9c4894e19813a025c4f8807d097612f423284989c2f2f1c3f54e05864a1ef26cace0111a135de1b5842d03c20e245144b319aee381c522856f148220443f2880114b2189c5988a3d1c0a166c23c8d951b7f1b9c62b8d890fdd2cc66bb8a4110022964313856f0aa236fc4d1898312222cc470b4dbf9482189c62387eb07fa28c451a831b1b7d385e04e80971c2b1c0425d4e138dee1f42708c73f0faa26544c189810dda1f02707c23d0db938363b886c69c171bec5d54e0988ae) (ReplayFast.packedGroup 6 0x23ca44ac98d1129220e4c6888290a32634428455b9316156a449c98b1125222e4c5888a90af262c42b489f9306227a223c983088d23664c9897090eb264c43a41fb932607ea46bc993123522ee4c988ba913b267c44e48bf933e246215bc8d7056d06ee46b81ba831b235c0c640b391ae02ca453c8d7117d21ae46b886a90f724dc43d4847926e211a452c937123d228e49b891485cb25ac17247b992f21ee2450c9770f71227e4b987b8913b25bc3dc487f92ea1ee233fc93b0cfd156e47e855a90fb23fc2ad44f991f613e2223c8d9088d21ee46d844685cb229c172487991460b9243bc8a505c90ade45082b690eb227415b484d913e0ada0fdc87f03f506ee43e81ba909321ec0dd418d90f20632423c877031920fe43a818c816721340594077909201da41dc84700ed014e41f8052907320e4029481d9076014a003c81d000d206e40d8006903320640034817902e001a481c66d1205369e05f8da69b0b0dc46c2480f8046203a71cc66d1c713a6e3418e9a9a1b0db46864c258cea3092727c31d1c9d39c61c48e7098170c546054cbd8d1a32f25c3c03f170d035e01080d68437008c10d421d8046087207fc03301fd03f601980fc846f00d411b4481806e1202241c0370905118e0128462971700945c54461804a11825c0c68d1701010e00f804281ab008406a4ebb8df6363a73ac2bb1ce93ade04d8eb69b7316bc6dc4d678dee359a65cc02d1971330601d8cc0893300fc24c4547813a151a075c02901d503be01480ee81db00a407640f1805203c20f2c09903c9079e04c81e6971b0a9c5c64b7b807e2dea089c03b0225045601d8114823300ec08c41178076045a08dc03b023503ce01480f2860b026c18241e38132078a126c03d049911de0168476846300ac1184e77805239da486c4fd12190fc601683f09d731bf43e8480f8cda19dc33c8007043a203c4c588809d6f0ae41824eb586363942759c1e106da10b2758c1a10c3e3abe03283f49d5b136c2ed4eab89b61ca2754c4db0e452f1e5e38cd09d4f136c34487850e453a9626d853892b325ac4ac4ea3808a052a750c7190bc122b64c188ac9d3f1cc474c49559326255274ec4710d7d3a6e3a8872309fa1ada74cc7c5132326444bf4e9783920ed274ac2950765210642080769d270afc1504e918c020f6c3ec483d80a624a441e4e8f8c6e3a362a885889d171ecc34f4e8998ea259a743c7310fad3a162f58ab092d325a44b589329caf395c3d44e838cda2aca462c8c500ed204e409800691c724a44714e818bca176a73fc5eb1bcd31fe63f83b291c325ec4704e7d85360eca73dc3bd01860cda46fc98d11bd39e63978ab69cef02dc0c880f09ceb07fc1184e73808a05026e5cdcb0f5539c602285b7029139be2f587d49323264c4c887d69cdb0aec1d94e6b8ece1ffa734c6271ccf1dec3f54e65853a0eca731c4870b3d2cc61918b309cc318842cd4e5f890e166a6e4c6430ffd25266e489489cbb136422a4e5b8aa22ac272cc7ab1caf1f5c72acbf112c9394e23886b68ebf0eec1d9819316911d763ae80650ebd239e4c588e69ca3090c1b04e4f84920da2726c06300c21d8220dc1cb039e2e3a20cc41b010a1062712c9951262180471287d89a7f1a3469f4e4b85e60a82724c6150c26019a723c25d04b612f2721c62b0cce14542c44e3f80c601941f64e3d839e107271cc6e90f862f043664e2986960d1c0ce80ec9b9b0f145534dc1805a1aea6bdc3070f7925c64b887b89aef088c35c4c37807a30da6b8c029005a15f26b4c30915112dbe2d3857a93032874045494f802e0064702493f8cda19bc571484193162102486c44b09c124162d88ad292071b1c61d869e90bb1ee46b88588908b00a4016857e906b211441a8a590ade295438f8dc114a12116522871f10871bb452848358ade1c7c3f488068adf1c7c5288a45106a1bb438f8a510ade29241c8860b147215242c1809d012e17946fd884308ae16e437c84bc908729241c8856f0c1628e42a4871f14a2027404c80970bca1f046fd897f12fa115c4c9899f127e240c4868569018621143168a59108612d40a1847916dd2116524809d012e162423c86f9096d210e2b7871f14a201ec02b89b513e2336c34487831ad120d61c8856f0c1628e42a485830e3e2944522881113da02342f286e90cda24142dc811d106a34bc4bf898512fa264c4b5899f1206253c48685690d8e2ea4366858d0b120b84050862f106f01dc07e884712c2217241ac71f14a229143748b330bca0e4438f856f0c16160c51c85491022294448285b9148a1ba46fd845f012e34bc4bf8993120615a46bd8a59018626044c188cf130a25ac4a78969127e11fc33689ed013602344d88cdb1aee162c31788370d9208cc4218c9704ce0844350874300a620d44c5884100ee0bfc3d7865d046619b437489ed0136025c04689b104ce084435087430f4a014c41a898b108201dc16f8431085e28c41b783bd1c7d210e0618099012e26d44f880d3145a0e0c5188141062604044224837818634bc4c089831262233c4c2896b12d225fc4c9893f0dd227b404d8099012e02344d887670eea01dc421898d106e3734334879b0f422e441088e2900a6061c0698433145a0dac0a0826714620d741a54e29856210bc70fc3f70ffd373604689b10cba077c02987430602)) (q (ReplayFast.packedGroup 6 0x3f9618e8b6c9a470ef46914fe382a2172a7f0cfdb0bc13f7e0e485e09fbb199c27786629fb7064405b80ea9faf3f5c3e24fd98de2310a60ac309066e0e7c1ce80cb036630527ebc987126a3c427eac74f0fcd3f4e41484309fa30dc466880d112fe30b479e4fcf8e9e1af267fc309078e33fa7e6c3091f013f2e1e587d705560e726a1c3c51a853f26516800f0026004448f4d1f9a3e159a7e3c11f0cc53a162fd8e849f8b1a046304fc38336052a4f5c4c911f2014c4f58006815306bc05481589f83339c6ee4fbf837218ac58f4fbd90de05625f0cbe1066d3eee05180d69f73004449d4fb78f8a286a7dac999126a198a7d9c0a10aaa162a382c70505113ec6010801f17d604aa7d7c4730d7d3eb623985769f571554054858a9f5306ac3314fa78a9e032c2b44fa596ce21fa607c63b181d148629085889f2f21047cb8b1e9f4719bc5404fa18ee229fa7cfc76b15013e760f08a5a9f37210458f8f4f1f1a3d442b3845f08ba33ac06488129f33210458f8f4f1f323e347a84f99819e031c7cbcceb1ee2204a7cac8db163d3e4e339867110253e463168f689f1f3d3c66b8f8d8a9a153c4094f8b8b5616727c4c0a901fd3e1e34186b89f0b210458f8ded102e33ac7a78f709f07081414f4f81877e30c27bfc54915953df64848d5a9ef704242d6848f0b3d3dd63e2897f179e3dd27bcc43d11b13dde4208b1f19d63d3c22f856c9eeb21046f68b1f19d63d3c7b888171ee7153c0658f509ee3153422c85669b7328c45148db9147922660ac889905113dbe3378ac49edb16ac25e4c3181a23acc61883369ed71a4414987249ed315242c54f67877e3d960ec842c9ec7152444f4f6186120f1c7afc0d3066d3d76009800f00793d6e38484eb0e213d6634187530d793d5e3a085430f513d5602989230c0d305616e8c149ea714bc4864f5199921f12779c5ef1de53d3e2fe85f916893d3619c87b30ac61a8a5eac0d117aa335a7a5c54d0a9e2d027a4c559102d3d1e5238a13168d36a66158c2d0d4636a419c4f458b523d0e084859c9e8319ec79fc55711b13cf61df83369e7714ec3304f399082237279bc21119e53cd63bd8e179c2e1f0a799c10906c53cc647388dc9e1b15244d189a71c6a3234786889e993332644be4f2f974e1faa796c5e70ad13cae6238eb31e5320a44d44f278cea1dec46c8f2593421faa791c6810dde1b6a790c73519d53c7e23684549e3b1cd45a24f1b8f760d8a78cc0f506c53c5e0aa8b3a9e2b204c42c80fc9e27214c41c4f11812a02443334f0f9582188c5664a419482004c007801111f93c3649a85891dfa1982785c463000e239277ec4430a2a15a42b380cb09da3bf2784c66d0cde2ad43c18ab69e0f0c2446c4f05917e254c66187089dd33ba40ab4f038b12162c77f81af11b2055c1858f01902e21c277fc66d0ce63be277ec46311ba239c5a0867909053bee46c89a09def19cc338866d006e356c0658ef69df300dc28c8ef78906001c4774ef58bf23bce22f85669de3205c47a4eef94f6188c53c4eed9562188c5574eeb9c6a2472774c86f163d214658f885101a93b9e2a8858a9dcb3b94313862d157d3b96565862315ad3b8e14787269dc315f4224859e9dbf17ac5694edd8c9619340094edb8a5214cc25d475f853a1d7a76cc5430a822d1a76bc2470dc53b56044852f1da71cac4bc829e9da301fc04186509d9f00fc01d859e9d9b073408c4ecb8a661262696c6751a593b262f58ad09d8f2a24762c3fd0fdd3afe75f8aef0e6e2b82761c7690e0d3b060e481709d7f2bbc66d8ae09d7b1fc45224eb7927e39d639b869e9b8324a448a8cdb8cde1a7a62fc02b1b81315e29b8799144b021432b4a21805600a41a54a1d8d22194e18b87bc8c9f194c043864e9433020c03f8656942b1a3c3de4a11839a0452506c4650969282634586da940b0c5c500c7bd04060d1a4fec7310e7e2b6a4fcc0190416137c39549f58afa067c2bb498d902218244c649f1821e0d8a4f7c5eb11f927966ee87d50e7e29f24e8cc5f0fad26d6192803b007a0d9a4d7c06302e126ae0158029069d267e01f803d0dc5264e39189790ec926362e9860d12f2019a4c5c5b11c25260e26e845492f716c475c49798e460afc39549778dda336a4bac6e718ad006e4e6801a92df27244b7496b938225aa4b0c9e512c124ee4f0893a926f27a449b492993ba24a248fc9bd123d246e4dc891a9233276448c491593aa245247fc9c511fd23f64e888fc811726d404548fb936a23ea47bc9b311ed00e60138038805f26b401748c9803a23224b9c02b1ce925c61738eb68087023c0188042811726bc04540138026022a008c0110115003e007808a8037282400d496f940a006a4b5c9fd00352586510801a9277287400d4937944a006a494ca190035247e4fc801a923727d400d4919942a006a48aca11003523fe500801a91fb283400d48fb93e2006a47bc9ef00350206040801a80ff01fc00d403f807e006a01ec03d003500e601c801a805f00bc00d48c99356006a041c083003500ee01d801a80a7232402940079192001a444c8c91111217e464885e906723244194077925201da40dc929103523b649488ec9077258441d481d92c2207240cc961103123ce4b088f6902f25ec40b488592f6221242dc97b10b5214e4bd8852906325ec41848db931a) (ReplayFast.packedGroup 6 0x15fa881c37d137144060ee8668a1ff003400580090a5243ee3e2893a98bf317c4ea4c15801a002c0048c15183323fc18d89c0982b003400580090a5224ec01680290afe17941b783bf07fa1f144bf897d17e22f143ec87ef21f625822dec1cf03920eda16ec3fd001a002c004852912760dbc18389b3135a00743e2897f12fa26245e78c2d11762f144148337066a3d841ce839f0fda1fbc60c842b019607b415682dd036630542de8f96a1fb074c0a050fb805a00a4006800b001215fc305862711f943e67b489cca1ef078421688cf1842352a87ac70121e143ce7a588810435439e3388673168114a68738528a1e30174013802b21d709b413882e90609439e2d5870121e143962d790e387121f42807c3d3066d27464e883368a53273402d802d0052009c006800b0012403c2f290e312c2439487985290afa1f944e489ab123e43bc4dc81bf8296051c0df81e28a5343cc4e690e713d20024005800d21c6258480785e500b6017c2d889c90c3214a44ec90e50bca003400580091c26246c3f289ab21de247a294c00d001600244e490e50b6e246c29486fb13aa19b4875508f8dee423a879c7cf0f9a43c6016802700be400625c9001097943be0f08cd921db31e433150eb8a920c1c006800b001222845ed8cd921d325ac18989bc8a531eec62f89d50cda152402d802d004e017c00487710dce387423c84b70a76151c2928661010e14a449885e31c6a05c466c83151379439e004800b001a438c4008960a1cb18b440089e8a1c7403c02d805f0fa6187c870c5b11ae1437e1e986691b761f7a86ec999126a3632807c9cd001a002c004884513921524807896113820c6c4e2800b00120034189891f139217ec5ff89951c6a335c4dc90db870243662db8c40a1af2f4c2b350d59f4e086410b80d321a7117c868c45d1675433e396873f0d7a2752866c89d131d403e4e089cd100227a4316884513920c1c4d6800d0016007400483130636247c4e283bf07fa311c7e689a3134222ec1ce900f073d432e29785e0a193071c20b50c78b4e35c2862c1c303c5430e0f181409d8f18b476343d58e960f543ef4df5843237d2860c7530ea2019a85fc0e7069142f62c68e1b0d9942ee23e847f164142e61f483eb00cd42de0b385e09213152406889090ad542d62248498a1670ed415e83ba977f1ea45df87c2a1630b640f982869d27305c1dc82f11d2542be11686b8a107420c34f50ad915622b435090ab8f6a0cd2854c37b17360d8405a840b0229429e20683b2a14b13a42305065a0ca1a7a851c6730616227a59cc217167142861ec874b0fad4276339909b861623624a4c73f0cda1b9c3b8909b0fda2524363894b1b0e2fc44b387d708421eaa4a4c77121361fb44a483f70fd61b9c336873f006e147c84e896712ca22ac6c38c2117e22e4434f8bb9189a1f543eb8437046613cc0c582b12122428c47484810b0a4282851c4f3046607ac61083f711be204c230854f21431f0444f8a4f060e0cb45178a2b213f0dec1b05091806e424284ec77121361fac28f80370fda25240dc86e70cda1cfc83187a9103e23bc84e869f16b6265c32c87d4a13b147c21b862d0901426e3b886e70cda1cfc4d189a1134a22ac6c38bf11c022e4434f8bb9189a1f543eb9063056207ac279818b107a221c592821aa133169c2cd5091968a42424a4c7710dce1cfc16f82d5189a25243d55097866e2f4c2b450958c961e343ff5093838a044a848c51f03722c7a847c24306fe09b2062c0c5061a0cda846c6ff2117011425c4b438cea2d0a769c7bb1da54226237902aa10f0044009803aa10b154c4094581805200b42c0508388ae15da840c54b0b9541fe05a80eaa0fb03446688b6996d20cda83dc1ed05520a2283cc1f1043941de6b687c4a0eb21ac48b50498a92032c8245073931e22fc2e450718a923262837c8a7133541b60aa815101ad41ae5ed88a0a0d30bfc2154cc586da3312833c7eb1ac61dc4571506596b621fa831c09501261eba5fcc75917f14186341874f005600b435e505f806e00cc2c6505d8cea236282dc66f20b31cbc34f4fd98d023f6282bc6c70f66162282ac7d31011414e1e5905319d617fc3a287d4a0a718041e687d887970f2c828c7470fad413e6468e351ed2047c6ad504d9c6a323449a8d5b1f8e3da2825cdbb0fa9412607e858aa08f078421850458e861eaa7e2c6f11f89410e7da8ddca08320c441c503f83c2035a81ec829127140ee2a0854303b20fe45a350398cc206b433450378a8613d43d4503584e605341d050338cf6205a818c1df0312198a817c473205540b6061857ea05716942bb50298c1615ea382c1f90e09409e2db8eb8a04b019c811c4fd0bc1408637d86b8a03f11cc2be501d8aa6162280dcf45147540666468590a02f37746dd8660a02b17ac6ee5013812a3b627e6c36d1f9940460a38149032e078a807cc8d061215242c48fab1ed2227c22181af03f23c52806c0f51ed1402e2a48588a0131bd46214e138b6e384a803c723200b1f842ed4b238b562c8a801c8bf1259400629385469fff3b042f04ffd8b623eb27fdcb6f1fb617727efcfdf0bb53fe63e988069f8317ec7e04ff78bfa034c6ad4ff5892a24ea7f9c66b0d913fc618f87bc9fc717b47f14fef95d619bc56e4fed87fa3fae1df8eb29fd30c747f3c6910f79)))) (q (q (q (ReplayFast.packedGroup 6 0x34004800b1276456c48d8a21123e27844e0805f22c61f144c4882906c60fdc7f588ff081a202a8b1c009001a002c510915b1ae2458607a800b0012003448f89e100be017402d85830f8a0454508897f12fa072c0e28bf11916457c47e8c5f12c20fd42ee83b50bca37744e2515f8aa24576311858aa2b7016c014802722b316cc0df514f8bf634e24f0d14f13c20dac87a4a2180be2882847c9c1004e00ac84751579382017c1b151558a9223628a9c5490b1945461218e5120c2099a8a7c36b00be00a4015836f229b0d2c4de514b8cee19e440b51498bb6451629b8722a2871e2432387fe8db31b642d1506185d60c124eecce716490d461a889e113820dfc37e90f0932326443e149ab84660da2273c5e50fa90d460058009001a139c48f836f06a1139e4e0805f005200ac1bb834a86a30034004800b1356246402f802900561f144bf898512fa25545b384e7077a0d3448f83d3079e0f441df896120c2277433a83510ed21b240068009001624644ee867511fe2f144e089b3135a016c00e86c7228a450c00281f503e63d6c388889d19d614644788841098e06942dd85c302e6419c62489e8a287450c8a3c88d046d45164e0805f00ba002c16782df05421fb485389e8a28726cc00e8895168a42c47ad44e7805a00ac273872d0dfe1afa89fc2df227d45060fa81eb06692cde59b8236a27f0b4c2154e9986ee0d82273c7c5130a2d9c700897f12aa30b40068009001626ac48c89c11366009c00e802b06a23a644b0906113ba1da433a8bbf0f561c1c38486c905fa0bfc18081f3046608dc133888f09ce0df41bb88971072246c48f8cff216126ae016802b13553f3e3418fcea19f00340058009219d44f6334913b8f4a10ca89cc3e30699433e398873f219e24a434189d4a26f17c43ec51359e260352899c1e1123544c62a585f10ad144be20783b29a0f0f3c6838334a25b090437040b3819602ca895c3d103be3072894c66b0db943160a190c50b39449e2d4857ca24b17ec663511d879e0cda889c8850439444614d840f07753d7e1e88f5e983b1f1460e842ca2131dac3f650e98cda24626b8c01b0b4a35c2861c3d301a217ec828c337115a40ee4ca8cc69f531cfc3ef4ed98146055a1ecc3d920a1347e3e28cb59ada163262fc02d0052441260ac6270fde172c1fb814d0769230640e88c093571bcc65948458872131a294cba5090510863178fa886a31b94016802b0dda1bac65a42dd913a25f202fc7bb005a00ac88e800d00160024294893b221225fc616896b06362714189891f19e60efc874805f131220a44c28e0118be26b400e821905ba0bfc1a887a9108a10b41fd8421202625bc67f8d710b6626e2422c9b3135a00740ef81d91db10d460058009001a25ac189891f0a5224ec884897f185a0c6c4e28cf304320b7410b805f130a380462f8f57108a17944c38935179e26cc4d6801d0d3a1e9488986691392077c68f42dd80160024006896b0626247c18d89c5077e43a402f9109131220a44c28e0118be26cc4d6801d08661ebc21581df2075017e874910912fe30b4006800b001225ac189891f0636271418383bf066e017c4f48c1505ba272202fc00d00160024294893b221225fc616896b06362714189891f19e60efc02e805b07da1d9c42285e5131220a44c3893513561eec4d6802d003a00ac88889b906a21ffc31087e12062198433186bd00be07644ea89dd04321dbc809435180120034005896b06a2430a888ceb31aea0fdc886c6210ffd21168749125137221144e4910912fa322c004800d001625ac88689e9222243e48938767221225fc6168009001a002c4b5831b138a0c4c48f884513923d844c48829130a38044d58c5f135a017402d801d07da1f9c39687a90f560bfc18090131ecf0fec7b35127a24a26e4004800d001625ac1be805b0052009c8618141218a1ffa87cc0f5021243e2861c009001a002c4b5805b0052009c8615111a21a27a4884897f185a0024006800b12d60c6c4e28313123e21144e48f61224a26e44d5805d00b600a4013862107da1f9c39691110ece1ffc1a890c3882a0d6c861511180160024006896b0626247c18d89c5077e44244c48829130a380462f87a90f56197417f8301222210b2886c845139200340058009221a25aa892c845139244244bf8c2d001a002c0048529127625ac189891f06362714183837101a23cf2891c431030610aa277c4ed09de34e20c2d121085a06140c08d5aa243062c0c38d5aa23f348c2155113935600b4014800d001600246b8857f0c16179447e86690cc20784311911288430c1c4d989ad003a0c042108f5f1db144764ea910f8dfe1aea87fc987126a261470087af084e19a260cc3a7053d017e4d587bb001a017c3f387f70e4614bc2e984de93570024006800b12c230644d5910f132a308487f510fa21e446e1e287d69357443c1b5910912fe2fc43eb83bd079226aa88cc3c91d31445e2d6859c98bf003400580090a5224ec3dd86e50dda317a88ac0cb066d444e4dc85a9003544461fb800d00160024294893b135a007431081b90ffe404c3b38bbea21f1eec867c02d0056433a4d5c9ab13794436189831b123e271416ec3bf05b9442e10c83cf0669442687f90e9801a002c004852912760dbc8745107801a002c00485e50bf621144b751058c16) (ReplayFast.packedGroup 6 0x3aa8b0c00913c2342c2bb850b13aa115c48a872d007e00e489984bb0dca45845ad89850f821c0449d51618dca1a7c33686f9123144ce00480830a8d275668589d51ffa24ea4eac009010627843a7875909c223ec5fc8d0b007600fc4ea8b9f08e615fc0c885e11da127560048d0b13c21d64041874f09c224a401d803f0b46176c00d88fd0aa200244ea8307007e00e404184730a8e12dc3e086f112fe417448c50c78012275401d803f0b46006c68589e10e5a1eec04188fb218e154447e85dd0bb614042708b2f0e2606444cf857f0af624647ff8b6b1a5d440e31b87eaa1f7140427050c793aa0c1c863892921ef19bc874c2dd0f81433e2d980eaa18f002401f89d51a16278439687bb007a23ec4e48b2f123e431c2bd857701ca115c48d8cd112fe30ac34f866d12321be436f50c7801223ec4f08b2f02f2272448f8755007600fc2d1801b13aa342c39683070072020c01788f7119216cc3e0891b0a8e25fc4c2897d130e0dc46158c2d1c02322c6138fff0afe12dc06181910052003419c85dd043223f4311915f0df2162407b891908fa42ec5a087751eae33aa7ffc0090f7600f401f845709561a7c36f90e89a171f844f0c009007600fc4f08c19973e006a4f0c0091a1624ec4ea8c190f82261c49a80830c26151c30588fd0bca00ec01f80390c46198c0e989e1226639ee2d981429c2b002473d4d0b8012306430980830a8e00fc01c85b11c2930663f38c19001201fc01d85b10af606741a081e31ce203aa60cc00912761f9c4ea87c112fe30ac7ff857f08ae020460c87bb0106342c8478729125234542398914a11f13f426f4c19857a3062812c2c30609275600487bb007a00fc37286eb13a93ffe1a090c7123e30b44bf8ca89a17002403f87e71a161eec47d908f10021fdc3fd893b133e246437587c112fe30b4863857f0af6409486790b907d613f47ff502580120f941d483e72049433e00483071276246437587c112fe30b41de891f06de0cd41088989105200f401c8325136a0df448d81e1095610cc17e826aa18f0ef418380c30682247c1b78336a11f002403f80831016195c73dc5a71d9d344e1b990f69a1717745ba8c5f832605c260fc7fd0b452ce639f8b9093c3067c30c85750ae212d24ecc2bb053d275636f8918939b1a243c186e2939325ac004803d00762f724e0c385069126f631e84010fe526ce31686608b030f4c3ef435188be117459c408b8c161f9c73d857e80bf2ea423e84cb10f500b62c6851f0b1500a607c858b035a04a200ec009007a00ec183830912d6267447f400d842e0c2c19c400b983e15aa004c9c10052440c01489c100120ddc4de400980120034005802d13b22784045801c80b70fdc7594027838a045200ec93100120034005801d12de0d444b08c5f11fa00a401383bd077e23fc02d90c7139a188c0f0858080b70024005800d003a25bc1a8896118be270401689d900be016c121880b081a31241b481c502e500ae31b8d62804f270401689d90486233c4f080270056078421982fd1a150d468678351135b26545924351805a27644f0800d00160024045cc21211e43ea00ec0d106a227544f0801d220e30b44bf808a803b00a44f089c1001a002c004837f1276022c4bf8987184e0072045c00d001600244e0802906fe24ec4f087c4803b03441a889d5136600745e78c2d135a0ce47af821722c22f3c615835113aa15ac04587b31a2500b601489e106a227544e0800d001600241bf837d06ee24ec48d891f1a5e25fc4c38bcf185a309c01689c901a2441c4d683390012003400589c100520ddc48f837f12760df448d802d13920d444ea89e11a5e25fc5e78987184e30b40689107135a3d7c61586e90cda085c8b3808b0d3d459e1a889d5136600748b0c45f168a20bc8abc04318d526b6068835113aa26cc00e87b70ad6117c22e89ad105a076e675804303b604ba883c3cf04320cf26b8c5510c461622016c00d001600246b88009001a002c88388fd005227041be891b03c20d444ea837f127634bc4c48829130e24d44be8c8b06ee247c4f0805f005a009c8b0915f0aa2188c07c8d750b12199c2f684790a7612dc12b8d1122cd441e1a889d5001a002c00489c100520dfc49d8d2f12fe2fc41bb891f18be25848838cc68b03198c2f287cf0b01454611980f506d123164628406a29b03e48a641bb82a60fec0dd514d8c723da24d5c9ab0d9143e62a585e71bf53cb6068854b1e5943d608883688eff0f6c066833c8c7718ec3bf50f1991a3e4202ec55100b9326e3bd87ec935b26b400e830d14430c2c5a049e98c463eca014c02921e1271629d84b6937303d464d405d8c6e162a014c05f005200ac02e914c811730b45e789b3135a00742b5856d0f6e3d2c27b8f5f19d501764f0800d0016002487a893b0dca1f244be8c8b130a2d9c51089c91382017c8a8891900ba455c1b0835113aa19b44e08009046608fc3648c4d0ece27a43ff8621039a43e4045864b1421017600680090016454448c8989105226145b3835113aa270402e8029004e00ac1fb906104ce08cc1af8c4d13d210344e28309077e41f421689b903a639ca8a8c9c100be0174013802b22a1458e2fd9162a2cf07844d6801d1d6610c41e7916585fe404a8b1d0c30f6e335a870c0f507ee0d8a510d0e11441456e31b87ee9443)) (q (ReplayFast.packedGroup 6 0x1a0c6c0412580fa01640928ce5148a1a0c342868709c233c2672c6d714a2049451e86210cd61bb439f87c112fe25f46158bf1191625dc34f86910d1e407447d87d509e6023403d8079136201f42fd8601147211842bf80e111ca3f248508052824b188436b8a51013a025c03d807900fa40ac32185ad0b2628e45208a29096e17ec3728ce5148a1cfc3ea8995133238d4610893522621f24092866299cb17ec36b8a510d021a0c5248a4d19ca2c1a66ac07b00f201f402c845719aa190c52085eb1aaa169451c91c50a961a0c6658a4c9aab17ac22b86d714a219ac6cb8b1b148a1aa45d58a391a33152c6fd4b1b8e7e2c6a66acd19148a1b5c52884570cd61bb439f8cd49a33113403e86830d0e2434678c8fb013e1a0c5268681149228f4310807900fa19448e086d714a219ac4f6808d13621da439886eb0f8225fc4be8bf112aa415c829870908fa0a145a04b3d8bf6332a36bc6d7148a1a0437d809d012e1a1403e8b3d0b56126425b86af01363462665c7311c6518ee31086230c7532066458d708daf1a5459e809d0136025c02c8c810dca1b9c52486891b2616dc2d88a3d145228e48e284b719961b5c068826f070a28b2640d1bd19021a5459e809d012e01642d891c51aaa33c422884b69aab1f2c59e4c81a37a28f46db8a2d0d2a2cf43dd866b0d12293475e89c1077a32046aa8b5b132e34846b251bd8b562cf269ac7cf1a69355652688151aa936de34a8b3d0b6228e42d585b7147a28a40688ccb0d121a3c3e58cf096f30ef419e4b3d8e3e027404d809700ae472451c857b237a2cf43468b790dea038425d82310dae09aa59ec71f239228e42bb844d237a29142bd84570cd6027404b807b00f201f452486e71b6e1a4447d80e11f92474452c91c31796268c6c38b3d12e947464008a550e7e1a7c8e7cb5b132e2c9a6dbd1bd148a2924373871f239228e42bb8457149a35e46db8a591002295475b8b5b132e2c9c60d8a2c9b6f46f452286e70e3e027404b91c31ac6268c6c38b3d1b6d47360f08de8a39717ec6f351c980b215748de91c5013a025c8e3c70109794716226847697972f2c3f551c380f601e403e80590c4218b451e859b0b3a189c6678451148213842ee8691017623ea8e0ca35237f05bc2f051bd8dfa1f443408687013a026c04b807b097a1abc1bf824d04d546ee121841ea373154477d915aa36f02f43de51b581863d428d6c583235a0dac04c809700f601e403e85490bf63d44061814301ea046c2c5915f017618842ee8a40a35b026404b8079235946ce3788baaa363090c37151af88ae1ada8d6c14b029202d408d4ca588ae32943ea51a98d82027404b807d0dca46a2722c7bf0fd2202a712c07b00f201f451c85490b12391422b83f10ace1d2e2f3863b8bb62902210c62d13da02344d88d2f12fe25f44c38c2117e22f1449a8e250faa34dc31d8c470e961d243c08421168d46ae073857aa35312ec85a84bca34f1264228844f0e45469622b8e44a3470f8c18a83b2a3431cbc383519f8fb2265471a8c21113e15a419587c4a33b005c076519b853a1ca28ccc315068e0f861ef83e100cd465e18b8687232b0d2c1a386b90d76067428582cb00cd464e190832312d54646207878b0ffd463e37b8bcca31b1f543ec8745079a33aa82bcb931916415a8c5c167034546262d38576a30f14340d080669e93155c7a45185861e2362774c5d10b9206c40bf8ee8a30722ac45690ab0d45460612086dca2ff28c4008800f002625aa8bec6850d0e25aa8bdce27175a073408951798dd62f445495177804a008c35351758ffe168c0e58112a2e72c348b8cb6b1a29432e86585dca2df034c8b4916d98f2356a479c4c911e621ca8b5ca290022004c007891a9367150c2fc89b2a2d3077c2fe8662a2cf067407551618ed22a02899c6950ade0dcc0f08b0d131220a46a0842ca1ab10b421982d5218f0c045a3502d88ae1f144c38c2712fa322c0f0855d00f601e403e857f018604bc8168a410c4635d480e90c6a05b115c2bb857f0fe207843e28987184e030c0948a3101ee25f4645897f185a15744f689b1205a18846ba84f3203a118446e8b4103d2003451680e10626285447d501d886e4072816c5dd0bb604742bf85770fe23f6c05b84dd143a23ea2c3c4570aba40b421b87c9130e309c0f08129025e161c61a90c789e6118447288330085430622b902aa1731cb43ce87e7210f0ef42194009801242e27ffc009210d2fe60048bf89ebb00248604f5580123d723afc0090ebd020600480809433002450c498d8012263203fc00900fd00ee004803a936b00244da40838012020a01ec00900793b3e0048ece807f002401f499f8012267a724c0091c9138a60048e28969f00245a74b7780122dda033c00900cd2d260048b48965f00245974b4d80122d32768c9ed011a26c4685c0d103c20034883812f1f1e20bc02148118bc220442f14c19834206541db49e1a1aa356a4eac00913aa245401e803f0f76306436f891922c216c449d86e913c21cb401c8d2f12fe30ac7ff84b70a0e44ca60cd1610f96002401d803f183200248b0893b13aa24544f090c70c421b943e08989105225fc6158d0b0e5a1f4c2ae87bb11ee23242c18ed1143216ec3fb899f123219b45c885b309561a7c48d857f03c235d41b98cf909e63d540bc896b0626) (ReplayFast.packedGroup 6 0x176c52086ff0652126425b84730bce28e2194c68114921a0c526812514aa1bfc3b4832900f201ec03e80590d0a13842fa85e50842176c52086d714a219ac04e80970bce28e46d687c3130a20d45b387e70d8e1aac6b044218dfe1a04342807d084212642fa85e50dae016434184e10d0e23ec0928a55013a026404b807900ae015425b84bb08e61aac3f386510b72178405b80bb02de05041f683791461108631085f50bca10844d186d714a21a045248683149a049452a866b0136025c03d807900fa1bfc1948769179629643218a410bce28e46d687c3130a2d9c3648233106a1f9c356826a906b19ac194868114921b5c5288683149a1da43e1898516ce1b24119897f185a17d42f2809b012e09bc13582110d5e34f42bf45f58842268c37f85f5072220d452c8a3d06521b5c528809d012e01ec03c807d10d218843218d75148228a42d68bab097a28e422b8d1890d317d451e868114921a0c526876906521b5c52886870d0a23ec33588690b36167423c81030d8e28a45b389851a9521a621089a3024a295434086830dfe17d41c8883514b237f43ff83f7147a292452687690652233c36b8a510cd6027404b85ad0f8228a44c2837303c22d9c21686c7077a11e43f386ab096d20d602c807d0d061a142708a4d199e358a2fac6810d0a01f42c184990dfe0ca436b8a51013a025c3e0897f179e12dc22b84731a7228e2210cc210dae29443e083298d02292436b86eb14a1049609284210652016402a87d30c3d10863408834865304941c8858300fa29241948a450d0a12643418a4d0dae29442f2809d012e11cc25b86e51bd50ca636b8a51024a0e442f284211a5e29644bf8bf106510fd60b783b8865321a4092c3290dae29440928a391f5a291437686d714a22f8c1948125147215dc7d69053148904961fa80c30652049436b8a5100f601e403e80590bea1a0434186850d0e292447d84e1016a176c2ce8a412352253489845f5865217ec2ae83f501861b5c5288059238a37142fa8569129b2f3c66945f58dae29441fa8125065217ec02c855d238a29146e28c75132a01ec03c807d0a961f5452087370bba29347198e7687eb0ca436b8a510f7619ac02c857b147217ec1fa8a290bea0dac1b88a2d06920d2c1de8211045a29148e28dc50fb238cc4ca8a4d11561cdc35045f5865215ec51c85fb0dae29443e2897f17e233921fac12501320ca42bd8a390bf61b5c52880970296050c1b580f507ea1f144bf8bf10bea28f42cd845111f61a1c348894d148917d636b8a510f8a25fc5e785491a3e469469c43f586521b5c5288103020228f483b91ac8653049403d807900fa01642fa86830d0a1a1c27088fb0bb629046b78a3d07ea28a41948a3901b61cf6239857e865328a42a886850d0e23ec04f8683149a1b5c5288681149202344d885f1065233c43e28f5112fe2f3c5f8905d1a7244dc3ea84f522420cbc39e913499e3026404b836b0282040451843298be21b5c528866b00f601e403e80c301b244c47a88fc91202467c194889c87eb17d436b8a510136025c6aa807900f601f409280590bea1a0c34284e10bb629046b78a3d0aa21b5c528868114921a1c47d8057054229343e987bb00aa1f14678897f14724174239857f016e03847e48309146a0fd41dc4d6f80f201ec03e812500b217d4341868509c2176c52085ad145235bc67885a5147135be36b8a510136025c6aac36b06e228b411686ff04e133c62a585f10dae29443dd87c51ea225fc06180d117e228b489b83bd1add17d609286d714a201ec03c807d148a33c46aa86890d221a3c52488fb1a5e027c4bf8bcf185a364c1b58d971f9217d451c8db7147a16b451480d1226229045ae8a3506120f2419b4db78dae2944697897f179e30b45f890a1237a034c4f6808d13623af41a88db69d7b30ac3358ebca37b15244f6808d136200346ad856b0c0a180c86845f580fa01ec03c8d971f92355434891bd0dae29445228689149234bc4bf8bf119e2364c1b590a112fa322c4c28b67185a1a3c47d809f024a19ac2bf80c3016e02d400685dd1482169451e855111b20c2451a91c10e9217d43ea51c197e21eec3358551146247043668589046618dc1b4840d14b147064f6808d136211f45a08e9119d546f652286d714a235543448a491a5e25fc6158cf120a719ac8294d97948a1b5c5288d550d122924697897f179e30ac347869111f633c43358d971c6615fc829c4571d7b1cfc34f4e338d1e1a4447d8a450d12292451c86d714a234bc4bf8bcf1b2e2fc409287d30f7601ec03c805700aa01f46db8211069a0ef41f98b5d226e29026dbc6d714a234bc4bf8c2b1671364e52286d714a21a245248d2f12fe2f3c615868f0d2223ec3dd8d931b2e0d2c1088b389b2f049403d807900fa030c05b80e10bba28e48988a409b272914348807b00f2015c03e8fc904621cfc36b8a510d122924697898516ce25fc5f88c2b0d1e1a4447d809f024a19ac4f6809b012e023403d8079136201f43ea8d530d3e086410b845709e6099c11986cd086e2d0467586050bee28e4520857f1b0302dc2ee4d5599e2291436b8a510cd6293440a87371aa533c652286d71085049636b81251ff133563e08a50824b335436b8a51013a025c0928577147217ec6728995184212f425a86d3160e2922672cde7149a))) (q (q (ReplayFast.packedGroup 6 0xca4310808b024a29542b7809b012e470c2ce8a5908421ffc1338359146106b64c28b671756148c4c488290c42022c2c18329148a1b5c52886e9024a29542b7866b13da023403d8079136201f42d6881514521a4434788fb013e204c40b88e909021b341708ded0c5206b452087150bb52eae310808b0b060ca452286d714a21ba433589ed13621b1c36484790a3e12040f5859b11d2205440986910d1e027c47d49258fe20ca452286d714a21ba43e0898516ce1884045866b124a1b1c23c85a30b362054348868f11f6249e0878a30924b0ca452287410a461fc41948a450d3a1cb436b8a510dd2016c51c87c1131220a44c38935130a2d9c4bf8bcf0c42022c2c1866b13da023449386cd08f2166c2d68bab145223a449281ad09022c7c22087810ace179c31f47f18652291436b8a510dd2016c51c87c1130e24d44c28b670c42022c2c1866b0bea354c22f845d0fe21b3436484790a3e12042cd8bab11d11fc6194866b0dae294452286e91aa61cb402d8a390bea117422f87f10f8226244148987126a309c4c28b6712fe2f3c310808b0b0627b404689b1124e1b1c23c851f0902166c4778ba50b5a20cc51481ad1bda08d40038043018e078409341ad824a2954194856f0fce0ef436b8a51037206b41b9842c924f0b8449381b9035a049452a83290ade1cb43f383bd129b1e7421749278a461d9c0928a55065215bc39687e7077a18842c1805b147227b404c8097011a2c7c41d89271756470c52c863f0ffe152c2f383f70ad21e744a6842b018637fa5d5c5ad1452253602d8a390652291404689b10f361d0c7a7910116891fc61948a450dae294437487c1130a2d9c4bf8c2b0c42022c2c1866b13da023407a81b70b3a168c23c84510d8e1b3429182e11bda216c07f809f12ee1a4447d408b80fa1b0412b8329148a1b5c52886e900b628e451e87c112fa322c4bf8c2b0a9201648e2812514aa15bc04e809700f601e425b84b5011603d42c5862112ee1a443f8868f11f62904434c0bb0bb91fc602d8a390a924572210c329148a1b5c52886e90d8219ac03d823304121b24126876706be1ffc6268a5884af114424c408b8652291436b8a510dd21f044bf8c2b0f76026404b808b06d628c41b2820912ee1a3c47d837306de28a44348a2c81170ca452286d714a21ba402d8a39147a1f044c48829130a2d9c4bf8bcf024a29542b7866b011a26c412b84210e5a1f9c1de87f1145a1aac0c2842b055e253469c85f509ee20e4442808b0d9207ac10d494d8842049452a83290ade1cb43f383bd148a1b5c52886e900b628e451e87c1131220a41f18a350d5610ac157897f179e06143358549129a0c4446c46ab8f760fdc355494d80b628e41948a4508ba117c0928a550ade1cb43f383e3146a1b5c52886e9147a1f044bf85490cd627b404689b11072461440b486981b205023f8c12514aa0ca42b7872d0fce0ef452286d714a21ba402d8a390f822624414897f185a15243dd866b13da02344d887f10bea0cf422f845d213a28c406980cb102e0da441c83f7106b0abc21547f18652291436b8a510dd2016c51c87c112fa322c4c28b6712fe2f3c4c385490cd627b404689b1102a1a7415982170e0634e42b584f701a6032c41c8ceb102e23c42f3805e88430ca452286d714a21ba43e08989105225fc5e78c2b0f7619ac34f8b9108421aae1b48a3088430ca452288150d221a3c47d809f042228f43558a2d0136025c21082668d570fdc02d8a39065229144f6808d136206141a8442180b61b5c1c185b884af19ac1948a450dae2944374805b14721f044c28b670a9225f46458ba9131220a44c38c2712fe2f3c61586c1024a29542b787bb13da023403d89b104660824364824d04a6095c1b189770eea0fdc34788fb030a027c0458b9108421a7c1a8834b1459108604f8329148a016c51c81850a921eec4f6808d1362030c6ad856b09e60d4451680d9068e28a41de8029218e10aa045c72d0f3a1f9c1de842a80b71b5c5288329148a049452a856f0f7619ac04e809700f601e403e805b08ae1134210857b01861aac3448691149223ec37480b501b603845148fc906e21f0c4bf8c2b185a1a7c39687e7077a0cdc1848a351462022c25d8e4514b21034356c36904ae0d8a045c329148a01f403d8079024a29542b784210af6016c22686ab0d2223ec0708fc90dae29443448a4901b628a41b880570462026c04b8479093a022c71c46ab949a0ca452286d714a21bb402d845722e21f02210c32900b6115c36b8a51148a19ac21088150dda17d63e08b6b0d4510860928a55065215bc52286d714a21a2452486e900b6115c3358d2f12fe30ac34f86a304222624414898516ce16cc51484ab0136025c1b981e121721b24045c23304d5016e03c807b00fa016c520812514aa0ca42b7857f148a15dc3f886910d1e23ec0708fc901b628a436b8a5106e2030c3448a491a5e25fc616800d12fa322c04f89ed1362169451e85510c46162423e8b41105a0ca452286d714a229246978987184e455a02dc12514aa0ca42b7857f148a15dc3f886910d1e23ec06d8a290dae294403e807b00f203847e483710d1229246978989105225fc61680b70f76178438a872101161f9c18483bd146a016c1dd432980b201f4341868509c21a0404e809700f601e42fa85e50842) (ReplayFast.packedGroup 6 0x1e403e8fc9011a18ec0f090b88c7701644158a490dce19b431d869e8b0f161c8608a3c8c77115c34a856f06b340ac8168a3c811b01642ae882b149234bc4c28b671c021b9c3368db90d8e3d5c046869f0f56359421b82d308c2049646e888b046d02364158a490dce34bc4c28e011eae2d9c33686c71b7226244148987126a309c4bf8c2d0d2a15bc4f6808d13621cb43a187e7077a03148a081e1124a44fc759851f037242446f690bb1a1a216c07f405980f601e403e8a3900b21d9c1ac8fc9024a1cb431d4125905629243738d2f130a2d9c6dc8e010f521eac2a082d3024918ee4158a491a5e25fc6168bcf0d2a15bc6a080d10d561a7419e4359905629243738d2f130a380402c87671eae2d9c33686c71b7228e44c48829130e24d434a856f011a26c419383590e5a1d0c3f383bd03c2249489f9133086642443d285fd0cd10d664158a490dce34bc4c28b670cda1b1c23c8db9147238043df811d013a025c5c8869f0f521eac6b2845708ba1504156821b096a22042dc88e70b06120202cca39105629243df8db714b21a542b786e70cda047402d809d012e01ec03c807d00b218ec5168d0517221a7c1088457096a16e44bb8d670fc6346c50e87bd06ee347418c83151da613748ba8a410c420d626b3c05b00f6015c3f3872507c6287414f4d058d2a15bc08e805b00f6015c396872f0fce29341f18725053e005418b81ff1a0a38a231dca39105629246978987184e25fc6168bcf1da1016651c882b149234bc4be8c8b130a2d9c6db8a590d2a15bc373866d00b601ec03c807d00b211e436686c705c21dcc3b48a4d0c76121c6f88fc9024a1cb43928d670e4504964158a491a5e25fc61680d1001a261c6138bcf13da02344d88b9104323e3c7cc882f03ae049231dca3d0a9218ea6f8c05b090e37c231dc47900f601e403e8a3d09321624227863a9adf3a2c2b3482b9462090c4154d6789be190c6b785dc9acb19cc0f586a099bb36dc52c873f1ac920ae66e8d6714a22c344bf8c2b22e2016c6db8a59013a025c3718783149a25dc4158d14a2e3016c2448b72a2bb1cbc3d551578cde1cbc37691358422354a880c8a90669431e00b80eaa14336243f94e338f9e0d8a712d04b0cc536de5188e331c4a1dc46db509f8802311a829c2af056a10ca278c4f709e219a275ec37d06c539de37c8c429c8b1b946254db79b6e38ce7228a509b6f28c46b38db70dce2922712cd67149137f66fe8a349b7319b43644db79b6e0ff46dc8a349bff0db48b14deb8c4e1faa6dccdfd146136de6db8a490cda2f245288db9147a18b43f989a31c6a21944568c8d1b0e1b2411987e900fa01e432b8a3d1bd628e42d887011c3137ae316871f14621a5403d807900fa15747c880f51c4a2e6c2db8fc914520db47684db9979229446db8a490cda28c42c18db90fda268c4d48d8710521b241198deb1bfb016c7154deb8fd201ec03c8a35083a3fb45168dc58626427a6dbca311ace2f245284dad8e6e19bc69086a1077a08441a34d978e8633aa6c9c05b1be107f6138826f03fa08c26b7c07900aa35bc00a829d02e135be03d805711f605bc14f4d598dee1b6a6aac24d04cd34f607580b90f79337637c8cdc9a3f016c2368b729a33016c3de4ce58f321c92669c1b50b15333e2a48dfa98eb0f5c639c6050fb1303e04c809700aa052c0a480b501e12f2e17f90c697571d1c587c3010f55249e06181408c7b2e6c20f452381f218f42c545218a461482475cc8b178a303a40ac4370b191b5e4d189a11c6a2fc465285668da717c40688517998e316489844218a2e148c3d4432984222e420d6c4dd0bb50496021812e81171bcc587405b824a022c52480590652016c8e2809d012e12f436984b4824b022c52486890652291440a8a4d0dae294433586ed1ab1022e0928a55065215bc52286d714a21ba40d687c1130e262449a882911d61cb43f383bd011628a40f083731249022e21085ad0115249689d866691d70ca452286d714a21ba402d8a3908421f044c48829130e24d4613897f185606b4045866b011a26c434f8b9108be16b4514916903c20dcc6ba856519f204bc418c8391062010a3f8c34b016a38a2355c37120fa034463944218dae294402d8329148a1ba43e089891052261c49a898516ce25fc6168bcf084206b40458059238a049452a856f0f7619ac04e8097096a11e42cc86cd04661fc43f388eb0d560d9451846ab94520ef41b581e10d5610b2475c3bd00b628e41948a4513da026404b808d00f601e402a89b100fa05240a1836b018634f41a18fc901e245a419b809f0f6e0d442b547f18cd60ca452286d714a21ba402d87c1130a2d9c02c91c5013a025c25a84790d9a1b1c228832900ae01643f886910ec11fc61948a450dae294402d8a390dd21f044bf8c2b0e5a2e440f5866b0d3e117417089ed136223ec04f874b9026451a210c08b0b36167422884210cd60ca452286d714a21ba4045859b08f21f044c28b670d8e11442ce810311f61a444754421884228a40928a55065215bc0d686d714a2016c51c807b00f201f402c88fb0d2213843a58d748843249c04543598bce30d20d6c329148a1b5c52886e900b628e43e0898516ce25fc6158621011619ac3f88211124a1a7c22e8bab06b220540d686910d1e07ac47d86cd08f2249c2d143598ece)) (q (ReplayFast.packedGroup 6 0x2c6c39c86a10f521eac22e81ed055215041689013163e225446d8f8d10262e34263815501923f8c1e6865d108d3c0e04f8b409dff324c7624efd9d8a29d273ac66f1ce93be627f84e09daf188c3304ed58a923b4686687d49d6f072c20b4ea38bc6176c0ca81709d33018430f4e8b8e7e2a8a744c0bb02e138c602a800f1ffd38867058ab49c3319b47204e0b94fe37fc5344e03a2c229fa6fec21104660bf413444fb8a4a13ec2a34df587e2178c2ed81950a12187a6f8cfa51b69377e0f090ed19ad374611f83609b8f03441b68d289943078c0f28197194136de17c87949b2701540088013001e25826bec4b90976140c23b4d6f85d609ba6b5c1cb16f5359e1088c129aab01141384d4f85ee016a6a0c1110b3934f661b8a5c9a6b30dc531405b80aa016a68fce850fa9346682f8d189a3b1ecc77e4d1b86e241f24f8c7031d6d1cee39d8df48f270c7c4f8479180aa0644033461b8f2202243c946178c2e018c30d4d199f563c0a680c0d1209133c639f8e5886a3008c1a84ce7806e42ea66fc31b215127e63dd89f899bb275c7a34c3586e630d2657c66f234130de1b690c296e710fc77c4445888a3bfa52cc5371da929563468ed694a31a448cd4a4d88724292522c31b214d28f60d78f888e0b0aac3824a398d0a3c7a518c2ef1f0527660ff89d8945302ec84949098972149c25e471f80aa0044007801312310d66657807c804f02ec013408d86da242203ec055001e004c008899e80f7090c572407980aa30da02dc0111ea901665fa87c880ab016452286ff00fa01ec03c83591f9228c402a836f06da294466e8a2880ab28c402c8a4500b6294402a8a3d00af0dfc75d405580aa0164522805b14a2382c51c807d00f601e41ac8fc91462337451480d116e622a466f833c80ab160c02c8a45011a295402d8a5100fa01ec03c83591f92382c51c8a3119ba28a438f805700aa2f144008a591ba218b469d90ef149a179c7ea8a4107da2dd45fb405b96e628c403e807b00f20d647e4805b195225fc6168cf31c61337e518807d00f601e41ac8fc9077e37f2622c62f036a3da25b9c05b00b2291410886bb1462119c5b94bd390d6242a046ca31011a1cb46228a3900b6016452286b904222f4c51485fb00fa01ec03c83591f9233746748a5099bb01645228cd58702409a5e9c07d00f601e41ac8fc907a60db4068833d17a6458a64bc4570d7d311602c8a4500b63182607c015044e38a251ac3210f7923ee5e78d3890873a243d4482b863610341b0435d862604241bc8364867f0054075409b874e1ef204cc5ad0979025e4ca904d1331023668c808d1bbe28d2046c07d00f601e404c8a51011a3f2488c807d00f601e41b78fc8811b023451c85fb00b2291404d80970faa265461087c50f820dac3728c4482970f244e8409981320c7c5184099811a01540a580f100fa01ec03c814b1f92016452286fd060e023451c83d3164a2654456809906d60e248618a2881330c1c04d8099012e09c41378211067603445148a3106ba0502046c059148a0234528871f067e15fc68f8a308723337c487433f811a294419f814b00b6015469e433f80b2291437e8a2c8297016452286fd0136025c607408d829601f403d8079072202320a5c059148a0cfc0a5822311f6036c678882a82970cfc04d80970296036c47d8c9704ce08ec518414b82960dac415cce700fa01ec03c83911055052e04c80970b66052a273c0e707060d2a1c8cd93067f210c02c8a4500b6026c04b807b00aa005c00c846d09ce160c1c885770afe16a4075822d0f7a338419f8d5489cf0164522846d00b6139c116910e89cf0164522846d09ce15fc2bb801700aa433a273c059148a11b4421805b0dfe1aec70c85b31452380c273899518423342607c22d1a012ed61e487d694932dbc05a8b8e945b16d4871484380b2291403d807900fa382c8d9847314a216cc5e8808d811a28a2408c2070f7901664218995115620446078bb5145a1c7c02c8a2907121f4437286f7149219b4841484380fa01ec03c8059145220446078dc710863f22607c811176a01645148c0f070e3102607c811176a01645148389181d2ed640880590b6e28a2516ccdd102125de2278ed2908736dc52c8801164e2952408ca31145a294442187c112fa322c4bf8c2b00b228a402d8099012e01ec03c807d19aa05040a580f5021225dc51e915f14821ef45da8e2109ba204266aca5100fa01ec03c83591f920dbc51888430f8225fc616805b018633543de4d0581ea457a66ac307063635ac19b4b3987c61f9a516c059192e28a2460c8c107b927b623d86c693bb16cc2bd49b181ce15fa415cb251f9118ee5e78c2b1add161e11d83608adf0e0c2d980e71d45016602c8b5b130a20ac6db8a590d2a15bc4008af719a915be02c8b5b132e01ec03c807d14aa0d645938fc886b3016c6be87bc813b4434331408d9f920dc44ee405990562924336805914aa1cfc373869f08ae2ce4108809d012e20348e3809b012e34d202ccdb714b2353c1b9882b149234bc4c48829130a2d9c34a856f0dce19b402c808d03c20d646dc86c70466161c39687e7077a10b41fb8a3106263a622c3c82b149219b42c3869e86b301644158a491a5e262441486950ade1b9c33681e121721a7c22b8358811b20ac5248d2f131220a434a856f00f6) (ReplayFast.packedGroup 6 0x12ac2bd52c7a58e2b7a62ec30918b94b1e68a8aec90232044371400b80161f020a3c1470292065c07852c58cea1b22961caa514fe3fac53452c1956e19d455a52a18bf64a8295fca9f0a922a7295ec4ab093a166a95dc6ff253602240438019002a11dc1f8806302e24adc20e52b98bf62aca95bc6470bbd39d63e08aeb15ba39d457852b595e62bd43e08b6b1d7d4ace3f789a3115630843e08aeb13e22b7294dc70125354ac61c28a00a55f0e141a352ad8c5a2b02955c62d158524fe49f8adb0cea2b6259ecaeb167a2ae2954c5fb1bf54a9e3168ac6994f329c3f74c6798ce1a7a94dd29b10154a961a3834d070603b2951c66f0be94a866fd8ccb15d54a7e5638ac11a2a2b1294dc64725364a76380880ca5374a6c2669200a537177c1d287e6a5331a343de529795da2b7c1b79172a52b0f9c033529392de346c8b5529192922452852c3e12149046e0e280bb02354a3e3748db917821f0a946c3230775491600892449be319d46f85139862a44e2945d0cb121a17825f0c57f01862f82944cd390ace152c55f5287862222728bcd17914e54a163c187fea4c3115c93052838f7a0c5c18c803ea5031eec1a5527f8d121e0c621527d88ae2f42893c5a9224e039c2bd85091c920024114834e918f166c2ce8497020e38c2203c8c7080d449e0739126908f211c21850a98d0242a278bc1511e2d48b6247922ca4f70fc425b52758c9a49d293cce27175a19343258e30a4ef1b8c9178bbca4eb192c02d52038d02480a939c6810de24582925c64d0c9649cc125924b0f760c7492a86e2a497092c1b4924b0b322952939c31f001e092c861506f87922ed4837839ea4e30c7403f526f90da055a426c8ad109949b60618337187204a2935c3c91d0d424e2d29092a4d308fc1b452678826105400952658afa27d40754edd82123d141be8edd24c708fc1b352618bca15da92fc6f909122ca292bc37d24ad497637c91f4a4a3490c3269250a44f004c2489226a4b73f345345259882a042c1b451f58f1a47d260fc6f90486123c69f8b290dc2492c9298c1ea4af10540828366a4ab125401f5253822248a2928d2430c96003a925d0f506d2430c914922f249600ea87ac41521e9493e1e9842c81171a040454da99b5225fa926cba51071492e24a86e2a493043c91750eda1da15a2923c4bf0b9149160078013126d490e08785a2a483221441c46d98c9a044436c523f89ba466a91ec31306ee394291dc013001e004400d52398786404a91bc7a70865350e420882d00852fbe1e28d4317de233291ac19f01d948ce137826d05820c12918c31306ee3742917c68d0d1600ea916c6f90dc148ae125841306c148a63c6878f1c61489e76e85a2a44b05040c781e2a44710343ff5221840e0804135521f8e4e1c8c106829e996b152465a87c0a43b17c42e7521b8a96179c7a852198bba176c0b384d500cd3a561f28e94a42f1c042d88d9ca42b0dcc52e521386e629aa908c4132175483e11186ba90471dec4118d2ca41b0a64008520b83a610b2904c8bd0739481e4bf8c2d19e547a633a91e8a40b19d48f552038de20d62900c7e723ff0f9c1f28066a3fb13045a351fb8e7e39ba2b7ca7f156a15bc5344835856a20d28fcc5b30aee15ec8c38465123e03940bb81711d82021c2ed890d0d221ef418e8a72a30f036c4ee405580aa461a8ccc0552331465e02a9196801301540044fff80aa3ffa5fcc05517f13d7602a8f5c8ebf01543af401180aa0042007c055001d004e02a80129dbb015476e4e4980aa39225a7c055169d2e1e02a8b8696ef01545bb4b7b80aa2dea033c05500cd2d2602a8b48965f01545974b4d80aa2d3216ec54905ba1f128fbc6e904322e4415a8334a3eb123437051f380aa016c0078013002200fc37051f18cda1ba434f4d7f86fa35fa8f7c0550c1a182403351ed86de2c428f5c30906de47a616e8b10a3cf0b1c11851e586fa3cca8f1c36d01894786346868b1275477e342868712754776164834c9f7301540098fb89303015432386491301476e02a91db0c9a192c00751db80aa193432580111dba24ea8ecc0551c921d8a8ebc50b0a1a15fa8cac055045a46521f0c05507c147560d083f2a3a707643178fb4a3a301545978724a393166c2d185ad0225471e02a8067169e13442ed4d6b80aa0d9436f8d6b0db9470e3e9880ca38314c48dec5e3177a176c8d9c1951d1146b65498b07152d46a62ce91a5816a044a8d0c40f07660bcc3ff4e97839e3a5a850c771214231328cfc055001e004c4e4519b8e521c8c179829ea08b0c04822518580aa0044007801311fd45d639187270d2245c6178829ea2c7067c1a4516180aa11cc7d686b70d7627d428682c900cd44ce296844f09bd443e00c84d90541430e0878368a183005c08a50bb8f1e1ffa744c1c51d1142e60e790a6a1531bc436e50a7838e1772852c1670771424e245859aa1070e4c2e54c918a92324283ec3c5226d41362a087a8a093086c11b888b110140b61428ef09f4b10542098fc89f330c042154f8f896612dc76cc0450b7106ce2e785c903663b627c4c27305993e0e1198db89eab188407a85951ed229e27a3c10d00fd3c7e0b58e4f00fd25062a4854b14f2190c53d484783b2404a3fac8d913421fd21e6c5fb1282265c4ac8b8316fe263c45f8e01132a22ac4cc87370cde))))) (q (q (q (q (ReplayFast.packedGroup 6 0x333c82d8aea97932acc5e48ac0a6770a5439453399c56107a999c41f2047073c8114f6f9ede2b02989c7bb0d224c4a1d2c3a5262a4cca752c6470f123a9299bc6430b351ff618a87fca66b4b5c14a87250e52136c3cc5333874a1bfc65c5331803624ec997cccf12dd2fd65fa87c0a65b1ef450e831900fd286600b84dd14314ca655e8a871bbe29c296ad32925aa1f52995c31706323b3a8bac08122e94ca66ee93279bce2a02992c34d068e0de4076532395722aa45758ac715ca2a0c2a48d390cea0c248355321833e06841a6531f86ee4be275fc6ff1d7d4c7654e92bf1bf5083e1078080a6370de497c53198ff214e298bc53700253aae14980110d223aaa98ac60b10194c4e060807ea61f2ffc55152ef8c16202294ece890bc51cde6c98981002600440078929122a1cdc5f18cda9d7f3afc1d2860b25394b4e6d38170a5530c7418f8082a047021c0e3890d0bc53afe1d2850907e2127465c91c5002e12ac40285e30ff6073c20e81cf0112195c20c87bd06b6167a653cab31793333c56e4a59928a2d6c5ed89850f822ae469c8ac69433178c402c195038e05c21d1cfd507ca0f9c1d1806709fa1ca21d2c6ff07491ff61f0834c874b29643fe87e707ca0f9c1d2902300cd1ff650c87fd217229645e48805261a3afc1fb86e508ca2454041893712c2329c37a930e994f24dc0418621194d28663fd8bc8900b1ff452c8a191d7e0be420782f125ae4aa497787bb02de13541dc84ab0af6037c03383e50e0220125e4d0b914b2286475f81ad16ba48642ee8081122a020c14a83a50fce364c969893717921c94344930f92921c7a5e4c9370102020c1fb86e50ece4c4c5e48fb8a5a73afc50c8a5916ba06b40408083217210348bf47fd94b2286475f83f707e24b4c8df85db25524bbc3fe8537002618843728083261e4c4e37a8798a5df1c9c1d785e0a5530be458b808094b3296485c8a190d524b5c20e90b9143229643548ebf0ff64b5c2ee8ead02e201848b887250ff210728bac00f1f72004c4b7864322e93ab6756800ea2eb4aa400d4a59a2ea42e452c841c994f329c7dc4a599d7e286452c90b90ff64b2696485dca2eb3afc50c8a592172022417c8b17010212ac24e857b259602d42ee8b9f0ff6195a52cc3f125a637044d785db14b214dc8e2806522e926be1f889af0bc1370617c8ee322e9286650c8dc10d524bbc94553119b12326a987c93b194e24da986c00f0a5e46fa954c54925514c2e5ae92fb0bb549ae5548aeb15e249ac5414daf863236ba984c7d90bf63a1c55b5307861241ba2d7c5a30b3616bc5144e75955a39d457a53058f2e01f27cfcf9f150d4c0e3b88aa4a5ff2f045a14e7595de49ac5434dc19cea28643548dc108321074044890d25fe1f9c2f081931fe205c2980caa915060c241cf52ff9b82202297ec3130fe20d92973cfb1136d4b563988aa69b831fec6e04e75810e24349694b5986122d625d8cbb11385385604484169b8328643548ebf0f7a17742ed80bf25f528666e092d51d7e4a2c0b792fb0bb60e943f383ad2172115c3728a191c2a4b9c20f4e158bb61b942078b2b0026364c49489150cde1cdc34f8b5b130a1ef434987c10dee260250cc40d1cea1ef42268e15143139d631083f708ae39d297dc90d0896020a97cc31306954ad6009800f1d9d39d695a87ef134622ac6108e74a5ef02ec08a52f5954e2a8c8b98aa8a5b70e0c1a452d59b824a2c0e392c9a5964b226e0d2d507e24b6c6e052f39d9e28626e0d2f31d7e1c046e052ef875a1ef26e0cdc107e20fdc22b86e525de176a6e0c3f125a6115c3728b2b0026003c6c98929122a1cdc6e08b5b130a1f043808fb8a5e74b541f88ebf0bc205bc1d692e7a5ce0202978c36f152d4b9e22687bca5ab0fc496992e7083a0fc49698b2b25aa26be009800f135e11da977c621256a1fbc4d189a118422fc43e08ab915ba2bac6938af0a5db317c3f352e7810a0fc42f092e70bb61fec2558089093a195c2cf8e8903261f9a965c0b725954b9e1f885db0ff6202296fc69f20ca2d6c97692be967b2ae45788ac70a922cf2968c7fb100d416656f905915d94ace71a8dfea537018c03283f29d7f4a6c85c801125a24acc96f8ebea5671a1c35992e69d7f4b4494d90b90022103c94583a50fce24342ed862106420fdc22b92b325324bbc49f86e51d7e2b7c57a8aed0fde1cbc6334ebf93fa3afc3f789a3134222ac5f8869f0fae473e1e98a7c9d7f2b8454391cf1d7d4bbe3e68a04a5674b4494583a50fce4a6c48685db21720044204840f07ee4bbc3728a9908ae18849598a9aa5df4b44975c32125314b4694d90b900224b7c96880850956005497552ed932e446a975c57b25964a2a970c9fd25c22b7a974c7d715460f2453e52df8d224b5a968d29b25a24b7c34386b325c64b9c008816d039e177c486829d0e4a1bc43cc52e786420bd4972c297041d4b8e207841100214b7e968929b07e2176c38092dea5c31cbc57652df839e0044207880aa5bb48543e152db8fce0e942f052d18dfe4b42955c7ef0fda1dc495552d995522a7468d8a5ea5af0be41788724a5a3006423b83f125a6018c96852d58ff6177a969c1cf038e177a968c01502e21782967c41508260042966c08701121072965c19102e14aee110820ea5374aec94d8087002a432c0b881912593) (ReplayFast.packedGroup 6 0x348617786e297c70a349da82cc8d533f7c8a49375002513f610687bc841f1c0435486f902920e94372820f0dfe39949b684fd18de46fc2f0808101060eac39387f70f3113f622b919109fa47fc7328d2113222f8a9b6c6f90dfe0e940a486a9041e399422b86e526da31bc3f391bf17c54db637c86a9041e45249b693ad0fee1c8a9b6c6a90df21bfc1d28149041e399422b86e50bb21f9c1da832317c5399652885d91cd931be3dd85d918dd385e1908e649a4346442ec8e6d229218841d383bb052a0a6c033819d19ca34849864ce59276246449b93c30ee2385a1d3c323074e020467251918bc20eac3944e6d864239b2690c1cd01812646324832302de4444986420f8d521be40a48d21074a115c5ae85db0bba48649de84db02da0a5437f820f07660c8449d808112324f0c4c8420f852a05b45ae8b75058e46441078691275146460b691911f721c7c7e4836f13234db45b58b108d5708e417d46a9901605249be816702da4f1c19080150d521be469083a508ae1b9425584af093a4cdc950864700220a5c1d983bd13220f9403381e308de03c47ff811b14e64d140a18a970f8625fc5e793770d5629ac8b98a6693230c849be816d2542191c008829707660ef411c816708ae2cf42378067043e0c0c1338fff06d629cc4c8929795d62bc44f88adc93234b844c89296a78f052435483a526163d4c8df93c326163d4c8df893b125224549e0c45722e51aa60a486a9146a4f029e2c5db0bba13f40b38066a78305249858f53237e24ec1d293c312521be448c86210dca4f0479a8936a78700ec01e836b06ce25aa9e0c1492616115c372937d0c9205bc0b3847308e245d49dd8066a77f05b41dd53bd829248649ddc3e50fcd4ee619187bca10b2c7c2aa90849b97358c3b58dcaa5cb0c8434692e4a76f0c849824b7d8e622df474353b584a60bea982c081010601fc98253b3a06637b2413c827138d4cc61e98e869cdb0a741dd4d2182920e9418a93311a4214242ba91ef07c239b43fe52e5847a4b92998c149062a0e9422b86e51a42179428484ab19720f84359849d0df60ecc60b834d068e4c840b785d50f2203b409982910b424cc29d8cccf0035348638093b0963317ec55b49f193e22c646904be392760204041807f17c54ec60a48b3910194b969728010a75f294404193ad8e464dd43cc4a25811228929d5d3590af54ea6040808300fe4a429d3c24b06c14e969ac928b121a021c96553a38d521ef20a4c70102914e869cf8ab4a5a74b4c564539f8bf62b9a9cec34d068e0e1c076539b8bc23f7c2cb4eff9dfe2ffa9ccc7d9078a331c53a5397878a0f4c53a5395820a38c29c8c7d90faa1cc46e653418fde4e449a0539380b638c41b353918ef64d0a9c7d2a906d14e3605d803aa7172aac2fd8a9ca71307349c452a7a54e2bca9c4c1c50bbd3dfe7bf8abca6e34dc43f5538781ca15ea8a4c4db2291451626d9144a70b0dbc5435383a30a3b14922538186260ddc1a3537f8326165a107c7251a9e083c3cc537d8bba1784323890ca6f70e849abc39d036205620a4c6ff02910abe3d782af0f510a261d0839f05b60a229a8ca9f25a6377296cc00f02ca4dac0334baf975e26ea969c5fb155d45d6323917512c147e696c8a74a19717d434f874314ab490410d429f80fa29544cf41499016203499f829f1fbe0fc425590290186021c48684d50fce0ef425780090dca19242ee9357037a07147ed871b23f205243de836b06fa0c1c54b8b6996d21f0a14fd2d3101a4cfc1d284570dca1be425584af093a0a7c3f3846f20524b241de800925960674310880b07da432c3fb82bd241a47443dd89af0d5a2a5c4b5918726f526be05a803a853f4cfc22b847707e2018c2ed85e126b2165c7448621053e191c4d7878b26a21f9c1de81e302862a5c9bdc7c1130e2624414893512fe30ac90a8a93152229748f8937983c22492969c80d267e4c6437c84ab269a11dc1f892d2a6ef2acc8b98ab6a6eb1c8c1798728a6e70dc452e53718ee22a4a948c00f1b261c7c008929124890a7e65c847707e2018c03285e11fbe3a2476080150b3e315c32b872701120a7a5f1cbe326d94dbe3c58ee2a6db003c6c9871f0022245439f91f0a6d71e2c1478724a6d305ac03f5271863e49c29b3c73f17693ffe97b8ffea5d32c645da52c7a5c21f044bf8c2b17e24b1c34f92e8a5ef08fc1b0836906fa4bda9b2c78f04821b8a950c7ff26c2176a59ed2e108ae2cf465387c112fe30ac96392b90d3e336c3d992a1156d4d8e1148346a6c314c4486535f87920e829aec59f016a3b3a906c691241a1c929adc69105261ca29aac16102d64d5403353598bb64d2c2f053578bba4b243c880b726ab3dac03f5353a5960d329a8c3f1135e1c9c2f082ef1d120da26b4cd6914e54d3e5629341188d4d36945902926970724965534988fa16229a3c24b06d13ffe0078fff00b60da29a2d2f114e54c662ed931907e14d0e1fe8aa4a6830ff4553533f8c1632e239bc6470c921cda99ec00f02e14c662ed92c9262f021c48652d38bc2018c969505b8ee21dac5714c7798ee020a1d2c70107493afe17882eb05990e9675f83a520b61134225872925ae2c5c1d785e3039e4c5a82dc4a9074a11242258ebf2046202c20780130c8e4c62653ca59194e2acc55c8d15156d329e52c929f194e)) (q (ReplayFast.packedGroup 6 0x72c9e55465877e0dbc1848be0a8c7103c3af8080a8c34b2c2bf46a98d1e13743544e2f82de38bc1fa53a380c24e8a853c649214d517e20892e30026003c4b7545d820600eaa2dc5b90969277632185ad1a42040c9e540e581ca2772a2ccb671c021dd46dc82d30f55017e02f8b40a0731dd43cd9039163d515e0658350a8ab478c2fe8350a8a70db46158bcf185a18ec5c88cd71f4e0d44a28c7b71ebd513e3368b9106a21a7a6c2c83311c915b67ed857a83b729a41b889d71426291c2f2860b169e2ad415280d11b0a00342b68f8d1e96117c41781daa89b17749e580bb18bd512e27d85470a561c8aa24c29507e90ca639790671046372c4d1823305fa22ac19482669e4b3c1c792544782de020aa22d16906a1510e1ff9012a88313548ff543f8cda354aa1ecdf7151150ee59787e6a8730dbc53f4ea182ce3a8485254378fce4b6c0718b2ea86b151c25a54338452019a90cc97924314cae19886a2832f065c0cc83489cbf397c995543194be2ffc537542f92922b2279ccf3908c150b605380d6a35716cc8d5542b99d64a1e7a5928716814dee000830f03da4deaa14c3210771509e17883b4a84b0c2444e5423897e177aa10c28d0765507e2a48a8a9e9b30ac6168f4d11b1507600a80eca83735e49dc5419969e174c2ea9414a82f030c5b4541587ca0a5499d87bb0771504e0f080d4a8230efc1b7842aa81f2a7c1848a78a81b025404886688b0f0c742c3540b87be08a418a8346a813020c270523f80321a3c91f5407843e0a4c166540597fe2a92a01cbff11fd294626a8a50a80317ec4b750a5862a429403353ff84520b323afc69106421d7a7e8c3231fa148668f79218a6ef1a3c26e9376a7fb0c4467353fb8122024c21853f98a2a1b1a94ad3f11d2a4a529fbc0090fcd4fc61da83b302ce4fc29fac987126a25fc61581e109e219a427691f093071a3c4c153f389ee1a7a9f8c29500cd4fbe01b80350d9936665a7921898e7135428743db87b631ca046c6e508ae36640464f65968a23047b28b1ea7db3d3c9f5c1df0cd14fa628d88449b5b30ac5f88dac8883147c2c2844109014f9e305857f0fce030c5bc53e58afe16cc7ed53e381ea04b29f0c10f090e00fa9efd20723d94f76070857ea337466c1178b4f1fa9466e163874f0d06089c00484d523354f6e5a787e6a7b337dc53a53d78cba10ca9eac9591349181607a83648c0718143018ceaa7a7178c0ca8f5c961316cc58453d1820200ea9e7c0e3069d4f3633b86c6a797168c251859ca79337e44b553a381d24e8a9e3c1650bb94f0e1e4830907394ef6358808c972b2e5419b53b5829a4c029d8d1ef0bb94c9603090b307be05bc99253ad89c246fa986d30d16b92f265e48b2a874f1a0c1639335074e3f521fac32307e94ea659c822f169d4e8e8f7857e874b0c540b783a516b94dde2438454a38b17742ed816709a2019a867c4bf0bb53f460b78b5d21660ed42f191ef034213fc30f4fb9a3de3cd62bf90cf0aed121624280829d33003c7dc4be3a16647ba5e4c4d7010512a626b801288ef019474c43a58bc613fc1f082b9982e0ee417882a0841f1a14343803a8293023437b808d0292083c2f283a508ae1b944059285101a182c15c92bd194d0af6009816d0bc50ae6379808d8e023cd437f83f1041e142423b814926ee178c0a68b4f054a184400c8017095e12ac8e2849d0bca115c37284a9266e2f8c7448171010a06f46538b17167e09cc15e82b905761ef41838767011a0c9c9c0824d04ce0dac1c18a97179229643b3931d25ba4e8c4bf89850cda2ee48f8928f11763804351874103d6418c86583c3074102365e48a5901e2050c7e88ab915062b1c5368aa9077e02327e8d31d0f8225fc4c28989185a38045b3882920c63d5c9d1866d17721b1c6dc823304ce0dac7e88ccf14ee29841df8c351d6633fc89f90909fa32abc53c8fd114c54e8e55a8ccf15852f8e372933b194d12a679a86ff07e2083c284847702924ddc2f18611002e12ac8e2849d0bca115c37284a90b3605c404393ad194d12a679a86ff07e2083c284847702924ddc2f18b4f0952471424e83a507ca4cec0b6861b0a72004c1818be2a6ef3cd437f81491be94cbe1fe8a9aa293452456251759f720044997923aa2932bac6678ab69e6b1c0479a51458ffa0c5415d91489e6b4c5410743a7a6760a542eb84db25e642cc1d383b69a4300fc01d85a08e6f18b479a41498e020524321880a889b0bcc6904149841e1cdc22685e508ae1b94653846702912dc61f28b7099cb0c4c992473788ca0522226c149089a083c2e9914526ea004c324880a8293083c2ea85e5074a115c372814909564ddc39b933f169e182c9d192f3064625bc49d8ecf27611cde284862108ae1b9439b847727461bc4191832119ca01fc8ba47378baa12ac22b86e523de4bcc859832308e61cda979c32105220eea39bc0810e6e4bca9bbc20f074a05249bb91938636464a9bbc5d507764e8c14a91ef19714d4e29b8796841f1c0410743a98bf62a2a107c20f08960ea42ed534186ee0d22976cc5f26a50ea6107844b002e0ea440685e11fbe4bb259ed3410fd50ea659e820f089a112c2f083a90fcd4db66e38a68a3232a0455b8dc714d52cf6107844b089a1aa437288070c86119c2328b3c87530ea43de514987c20eca732cd631529) (ReplayFast.packedGroup 6 0x2a0455b946b158952ae3088b4f0c161b949e591c102121f843f294a301ea3a243ca85e305e60bb425f82cd0f8208444bf898712aa309c8c88d5d2953513453e94a79b8e299aa52cd5d1545098e0ed880d10161b9413185dd0bb64574a44c4bf0f8225fc4aa8a951526522454852bd8ed22b0a131c263101a2d3c1f482292702182c2f281db127e202c37292bd0f8225fc4aa91b506d60d1c18383190ffe20142f184bf152a2364a26854928cf2b04a448ac2a89b2acca448ab4a57b2d3c6e494670fc24af2131c1db101a202c13193190bba45d48ae944d1d5735a49a28eaaa89b17749e594671d125134711515da93a369c62f81711c4739343f34263901a1f841314e15810e3852131c80d0c22183c30581db1016098c0448085293e4d148ae8d49a79635242d68e230225527e20987fe84c72034308860f03b6202c1319469293a4d14a33860b22b9519ea338dc8a93b10543ff4263901a1844305880b010e1d2c1319345082e37248aecd691d551d2e043801709ae05c42f142638dca076c2f2880d0c1618ec40587ff07ee1f9404381490c222d3c95487bd1af21a4c0b8820d0406178c16684fb0a5a0bf413184b50f8225fc4c2897d13122f3c61688bb1c0220a4a4e874b06de3e9653e8e0322b91d2e3ff83f70e9616b47d2549da8222a02a44c769195d1d2ea088f9d086118ee55189c313fe2a9454e8aa714ea1da48f6872f1aba0dbc4bf898528b218ec10b928f1ee611743a554759faa1774163819300cd3d667e48cf32309076e40681db277a1d3c3418f590d7a2d3c1168fd527cb0fb40c985dca6ef13542ed4719814622620edc719101a076c2ee81ad0bb61c6c26a87130f7a05243f393f7060e02fc62f948924e24d147559175a7ca15da0edc80b0e321e2c3c4880d0bca182c5a787570292076ca5183e9045228741269175236a0dac90a8347008a1eec1338971167e4f228daceab060e1edc1a691b5151545d69e59377021a38c244cc42b085a0b440d38898a06b1b2456c41db901a182c40587190f161e240ed8d69268a3aac37287c3130e309c4bf8c2d179e4f2c7188107175e29cc5488a8b13f628bc6858a5c83b7203440587f9169e1d5c0a486110c1617943c587890dca4a743de8307063a0c7ca3a937703b637543e0897f117630b418f831d060e0efc679802322ea49c426e8b3f206a178a9bbd37700764f2aa3aca7511fe0dbc9bb8eb683b7203430586e50f82261c613898516ce25fc6168bcf10161fe45a78757029218442f2878b0f121d9c94e87bd063a0c7c078947519e6076c011917483b72d3c3ab81490dca49c426e89830bc611e425184a7038a06f4363814303b62b628bac7c112fe2f3c00991752476245447b802f293d51d653f891f0d8e516e23c8982a53b1eec38d929d0d594fce5458a7319ae297298ed3f709aa1c8a95dc4f327e5375653e866d14fd249e18682dc8e33202c4069355124e1c644eed4a30ffe2cb4209841500f238c45ee4927901620346ea897f185a30ac9aa89271ad24d144ee8eaaa1a329f453f821b17213aae5458a9315223aac5464fa58bca1ffc3f283f721a13ade5518aa5153a2a7c755c66d05b927766b489dd1511249e405880d1baa2624414897f117625f49aa86e50ffe0fdc2098415293a249c2ee8b2d029a3e945ac9184924f0fdc45d8c2d179e17945a786110fc21f9450c82a51d56078c75b90d106d60dbc1b98a7714f2247c52d8d5b008a040449350d1854a4fec7c48a7d14fe27dc53b89bb14f219b42a48d39030a0b7477a845d28e93e261848cf3077e5044108839d05fa3e2275bcbcf1546270c4ff8a33153a29d498e92bf1dea3e9c84e836f2256434238cceb728b617740d68b2d0bb613549fb8b2f0e2a1c640b081651392004411c92baa8b7202c5a7860f0fc21f9411481491ed652940438547234e260c03f8319069a0d1c06c826528b5529611487ff257b3afc20b4eb7a57a4ddc9e58dc9143a3adc01d831901761ef42ee85e30e2a2d3c3f282291d7d277637292bd26ee4f2c6e494671d6e0fdc0448a9315222a2c4fd8a2f14e63f347af83bf14ba2da44ee80cb241a1cb4a2754a3969e1f94a50c2292701527e4f0896ea93b4af49bb93cb021e38c41ad8fe701054d5630585dd259206b42ed816109aa2cbc9aa549b86f20452a4cc5350a6211540415497810e02143ca54958bc64d6c9b44ea98f123aa2a48c95517e22c6496a51c18a6a470258cc5e527422c642ed87312921524e05d8e230bc613fc2ee53d3835a11dc26e81ad27a648fa7acc22b1eb1524625f8ec2a91f19dc33c881319ce3efc2c44a05940a1ef418c8484a8f31a0ca3c52d9a41a4b640404ec38cea3b0a4bcc4db12f152363d484bf08f214ec29c499389b6264aa45c7d50fb20f1474554898bba07149e55487801e004439f8914a5770c5c95d54858f2a1ffa6a4d3cb266e3a242438d48a5934b24a3054838a1a176a99ec4111fa201fa0c7c1bd031e4cf2a40c19307e551fe27f85e2a8fb17742bf81c725955186a3085dca8f71a0c96b94798e4a276435e547786462f8a90cc4db24314ed61fb93b4a8eb0c3ca1554738022004c48a54718ece488a5f1c5d517c551be245941b23912c6658c8aeca8db1524a12546b93c233caa34d33d00263522842cc2d06120dbc1df8f6711b2450484254678c86))) (q (q (ReplayFast.packedGroup 6 0x1edc2b480c31ace0d2a94dc7d70bf6522c4ca88ab0cda274444f854918260844546831329864abc23b91d48faf274454e8ab5078a1cfc3eb89951156304c1088a8b06264e0498f8e292536037430f94c293a35324a6694d3299653444e894cca9a70e24a6449d186d60dfc5398d690bf6274461b8a5e93a335a433683c51bba265439f86e7113e27442b18b1aa9a30e24a5c54cd86fe2a2aa64c14f1b1e5322a5ccaa5156a29fca5c8a68a9972a8c53e94b914cd53260a794c9154a2ad453f8309186e321453454c9829e532ca6487b50cda375461b8c8514cd53260a794cb0bf64e644cc8935132a361c6468e35115653243db94cd154629d460994cf866215a2a66c7b70bf60f14184830f062229f44dd89f7145629e43e886e70b6e453ca358ba914b611740f088130cc618bc58f54cb953a271c51b8a0315662abc53b83c50cda1b9c593830928d626544cc899b190a22ac456889f126a20a45308c130aa615541b68eb319fe078410c821710263d9c8098fbf0ccd53262fd9399132a227c2a48a79190a52ca7b1cf631345531e2d58a290b3953167628f071341530e18985dd29031ef4a609281069208a4a4054c1816e06440764ed186124e641e28ed1132a22ac45686a50ac60ceaa5fc3070f6e52f65b28348a977339c2c454b9861230daa54ca7929522a12a5bca5f273231646ff54b5a1de29baa59d399132a227c2a48d34a9632a7c54e94af94be18b487754a98c5a3bfaa47ca9f155e3f34531548d94fa1cbc5405473802e3aac2f15469954629f45708ab314ce50d61fe8fcca0d741ac2b35377a6ee0022639cc7327ed508e0078914a7970fe4a4753698916121c2708422a6ab0bd412653118ee22b823b2c50d0ec94a763438652a36701fc041808128d141be01f808328693d8682d876915dd3bc60ca85969be32e6c600823307ee4c445a14805862e303a0a7c701029d1ee600794728ef7084406192f8894f2adc3bd8abc8847176c8d985e2829f1bfc0a7420d84560b320edc72f0cda0c243dc94251be20fe41fd893d120211fc6738b1f0e763d3c7d3414f83b6129c3728aa915ba2bac397820d292e1d9c5728a1b13be053c2ee85db2592053496584bf0a622ae4761879512ae25744aa82cf115622b4453896517221eac3d48211055a108c541931f152d108e5ac83fb08463d84809414f894e16ec37281db1552053c5a7880503b62aa4253820d0ece2a0c54b83090b761b940a7860b1572179456e8aeb0e5e2b943368a1b13be41bc5639489194e15244ab845d08be37c44508ec3170611fc5ed8845050a3e9c778506f949e286c37293cb01ea042453686ada8a6218c6e344a7901a076c106880b0f161e2474c929d101a076c106880b0f161e2474c8ae515ba19b48378ac70d5a2d3c3ab8149094d1ab63c587890d5a3a6294eca1d252e528c54b5297835a4da42ee46ad835a177485c81c50d5a2a5a253c4a7152d1ab693886ac894f182c55c86110bca2a0c3c587891d321d9c3728415253a1ef418f927101e213744c185e308f2128c2538e89031e1b1c0a1894b14da45765e78cd8a0df076c9e58111152d1ee618487b910fe229c4ac8b591d860534a11488981a6515a106c80b03b62aa42dd86e526aa053c10685dd22ba2a5a106c5bb0dca076c5549355029e2d3c106880587d208a49c08a9686b7222410d420d83b62a0c40594a903b616ec3728aa926aa053c3058ab90c220c2456e8aeb0e5e2b943b4866d10161d2c106835b158e52242a4895712ce37c4a468ec286b737249e58e1506b61ef2106cb4f0ed235e434987ff100a083410187e10fca178c16684bf05fa3b0c678c7ab12a6258a0a7cadd15d61cbc57287690cda293c50d89df15e2446c1e28cf1132a265c94b8b7d28d60c044558e0112b20a1460987a91d8613b421c8513108a23e44448053103e001c10d83fb029e0c3483754ab84420d329aac1db10164d5459694a9a9522a5a52cca59289d52a6a4e949f1d314d564068b4f0eae076c405935512f24dac74c949d152d4d564068b4f0eae3dac30881db10164d5455c868f0ffe24ec1fb8a9713bb2aa44ee949d293e2a0c74c81e31f9a136c53685e306fa04049658e729dab17ec76a54899ec62b1aa35c2ff0eea33c2112c75b044a1af29bfcb4f0fc208bc35e4395872a0b7298cccf3150146d654e8a751b8e297a755c53109c1301e2bf93a317f2301c3f34e0597f21f9c35e82c707d936de03184e09a9307845354a05845a4c7a0edc6ff03b518ee00c86851c09098e305946083b7076c372863b04c652242ed42638c76076c1319497101a202c37285e50c162d3c30786111a92329c22b8eab07d208a48da836b242a0d1c02287bb140a1e546a782ed04cd35268e08d488c77076c13194970ece203431d85dd0bb614c46db879524624c6497b937f1c46165a98cc5db097e4c64372902b2796042407a87c112fe261c4aa8c27232232bca54463b84c61d9c0ed880d10161b942f2860b169e0a94a558ca70c7643461f494a08c771f044c28b6712fe30b45e78c2b004a25f449f863b28d652bc53e8a7f13ee29dc6dc845d1aba1cbc0f590d1250e2202a57c7c1130a3804831898910522d9c4bf8955004a25f449f8309284a0dbc1df8b690ac62acc55a8a03155e51346dc8db50a3252b689f9084a8d7009456d8a4b142e) (ReplayFast.packedGroup 6 0x32342918955191a38d42a4889f1e0e3014187831114562a042ed862d097e1624a6987109e4b15245348a5b14d618b433a8f24a9cf3d8ca6694e10fae52bca71c37b0bba530411692f89ec72a24a66814b29c21f5c0a78f63045a0e14a7194e58fc63a7400454e3869e53042ee4f63a65e2a6c95589a91052416c9618f630cea2a52a70c7d729c2538c2ee85db2982531c1bd831325f21ef411084530d25538ea7087d729c60dec18985dd0bb61ef4a6084530d26080c1a554e39512533449f8a9b20b637dc4d189a515162a345488a931c021b9c8318d8712ea00dc37388ab177232342a4847f08fa227c187831114ba2a5440985230e5e516458f54e18fae052ca7085dd0bb6537c0308e891f155386a66814b127e1f5ca57905b1ec60dfc2ee85db1b4e537c0308e8902e2071c1b1830729c252e65528a9f257e52e2a70d4af29a23ca2a6fcc890fce064c1f64f63a95e35a45448f29265e3d8a644c5010ec11f5e0a787d7190e1f5c0a587e10fca2d3c0a78c89045e1ae43dd92ae99131f5c0a594cd029e536c64454dd8b56166aa6dc5ab179932263f286110bca3224a6e8a8920b6536aa6ec37b06261ef41a48d7901d9536e54694d99bee269c49a862d0cc6535e0f08a5ca9632abc5308ab70c5a473469d4c89a9462a6a3ebcc8922c632240a587e1169e1794a66814f0fae52c29f0c5ab0b3a4f842cd54b1a95e416ca6c94b1295e5364794830904561ae433594d0a95f2af49b48aac991332240a794af190b0e0464254afa99a32242f2814f06fe1f442d594d7153a2a7c55694af14e9535e794936920b6535ca6cca7914b64f6431691cca9af24fca6ac30929a30ff47b1cdf71ec6523a9b4cacb13ce288c52b8a7129862a1a644d4cd029e4da48b1838919122a6c5448329a0b60e2449f8d691bee268c44f8045065215245464329956a2abc55b8ab30dce18b41945369a99a052c3f08b4f0bca053c9b494d10faf08ac35c86850b5616742cd848b0fad534611586b90cd653429b4c14b0c1e1794a66893f29a253542ce93690b355356a66893f0b565342a69c28319cd53466b48a891e524cbca47854911b222744d08901255615a453880d1150d5336400814aa91f523c53c4f81951629cc7c08a5ca32f21b40ac47d7a32e108a0a5c14b0fae053c2d5859d0b36122c24388090846465c34187bd017a348410082070d761ae424f87530e261ffc830826aa32f524c48684e1041e140435b4d2b8aaa34aa113c227232d532e28486b6a993377462c8cd8981f303c53554b9954e303e3168f268297053c3eb814b2972303c54c54b982962aac5428abb1592294c50f89e3029e359c3e894b929870efc184854903c203441b68fcd198a3df41fd83f9115222c46168c8b126a23347218433163e0c047a754b98b6e29ba0a5c14b0fae053ca5c8c0f152552e68b194b8a96f0c4c8ca5491845a38d435d8457229d4dd69ba89d90e51052e0a58808a7a716dc8714f29955e2af453b8b1994c20ff4453cfed1e52311a0a5c7d702962c6445391d5870e409a453c7d7253a229c34193d30f7a0c6447f48a78fae0e144534b1982962a749c587d714ea2c6466a94b69633052c53a8a9d0fae35a461b863ba2c6297a0a5c7d7029e18ec607814b19aa2c6434193d30f7a0c1c18e831f123e30dc48d4b19878a5244984892f132a265c71a88ad12b22c648ea89bb13ee296c53c8a811c0607846ad867516fa0a0c13e86690cc6033c3179012a3ab0f141848cc514d619d4a594c0f86f60c4c8138c0f290247543418ce0829718ec3eb814b28b70dfc75c414b8c761f5c2db814b14c1408e53b83c525824c24a12898e8297052c34193d30f7a0c7418f896e829729dc1b681e106120f1450189c7156e4b04a4893090e621da45be828304fa2334497899702963d9c4ac80cd1632404c334463b8fae2a2c8118eb9070a0e2431d4e379c6e4e62987ce150ffd408e3eb8a8b0b6e1f3c31d814f253a229c34193d30f7a0c6401c803d010248ca453d29d029e229c8ea94810f760c642cb806300c206543b190230bb547562ee85e308ee13fc30f91d50ec6067c1a487bb0632408e97d86b6914f021ca4b87ff038e408c2ee85e308ee13fc3b184e10d0a1ada31dc3c5114e0fdc3ff863b261e2974a2d91430f1645faa2dcd69261226544568cc514e54c3e0a7949702c205ac34193d31eba35dc03f529b84021ae231dc3f70ffe17742f184ff0c3e14c40cd863b0d061e2c3de917f03a202f408b48a7914e35a41e2839f029a4a6a453c8a7133617ec9cc529b8bba17949cc89951c6a29cca47854927e5458e1c490268c7717742f184ff09c251cc31d49d188f214ec25947d78fae27446b3c37f153127463eb8809029e1f442db8a6f13a2458c54c49d195562a141df830915be2b9c373866d1576053c7e680d103c20db41fb83370ffe2a6445788b1185a1d9c5b38c27119a371c097843301ea010417e836306ce1eec910831f046608fc6fa9499136a1b2ca2d87948faf27441c289d1029e1f443eb85b725724c3c4ca8e3515662a4418994811b1e2b0494d8d5a8faf053c3e885b713a2053c3eb8d67154a1cfc1e28a930626363ca408ac30fba4a6e2ee80c308ee47541a451638626530ca4085e308ee13fc8ea91630c3d359e0a78d8f0fae17eca4589951c6a22ac4e8929b060e)) (q (ReplayFast.packedGroup 6 0x4c948524b8f1e492a408c68d102145be2fe916e9d270c5474942358cf208d2978c013290d45160329144a56315d49d2519f8022467a76bc5e71dad46f632191bca2570dbc89540b38a9e02ca763c38d1d8d039630680e4a5431e2ca314f618d823d824c8c99116b947de184935e943328640d651d9862e4ac26a6c68d1a991f1e37487c6a36f14348ec42258d0e0892887c60b0aed441e27493e8a11f0224887484589d22112225c44b211d01561658054a19b2d146758b1f046a2d026eec3090bf643346ee50cf99d63dd45a0862f26913e6e81b84629f0f1d0c0008b07131220a44c3893512fa322c4c28e0112fe2f3c7d985650c5e40e47cd83f905fe1ebc32e84309efb0ab41598cf90cba1ec260ecf771bda085440b49ed87f6076460e49dd960e25fc6168cf304220dbc4c488291ece261c49a898516ce30ac18486eb077e2da406980cb12fa281c51d89cb09961e0456081db158a50946da8b430a9a15848a0881311d22c7c22085410cc11e0637591f7289e085c3a08f7519d61dcc4f68b408e9702440498432888f1afc35d8bf90d0a1a1c30893c71251076e3a78f86831f32a44c48829130a2d9c4bf836f077e280c51b89c7156a2adc9608db5168611fca5640f18f0204dc0a785bb13be286c5278ae515722b1c54183550a920c241df94c314da076c078818f088e19ac33686770cf22b743a786b90d6e084422b8335115222c461688b919162f6c466856b1ece032c40c887302b24f2c980418f81a617f47be40f195062ae41b592f1008a4084078831f02020d8c1b283f7082a104c03c8ead0f1218444ee40f192761a3c0d684dd0c222d3c2f18423165e03c43a5936b031e39ca810c5870476104c9194d2183b21974a5d4c878c5e29660ec8662846b1dd411a86c8888f1c0c1df830915722b1c2dd84470d061d3c35c86b70422115c238833511622f6c34ecd390bca51d2223c3bf06122ae4563854915ca293c50d89df15ee2b7422380cb066e22bc45488b1185a2d6c5b38c8b17b623345d4856b1ece1a745c8874309963dda34ec2190d3a51647bb4447877e152422388af115222c46168b5b16ce322c5ed88cd289e2ea477a8f670e8633ac42084cb8eea44fc3644447877e0c242a483371696086410b9457088e1d042fc8a58888f0efc6758b4511e22d0423e8447119e3d9c26589510d9a1b1c89f887b8ee62c7a265c8a310f6162431584ca888f11f46468d87088e2ea426541db826e2ae45418ac70a922b945758675284a24046438ff703b5321e2dd813706aa2a0c1848ab915d62b9433a948912ae22f41df8d21190e08ac5a793e50fcd076e2a48ae50cea5094480893d149e286c4ef8af715ba1f5c0008fa70bca076a690c72d17f23b0c30890ce990f04dc0a786bf08ae4c8c2f285dd276a4a823ebcae5149e286c57b8add0e5e513a3c0c1371019017e06585491dea47dc10b945700a633ac47c805e8c0b0ffc3c087f286ab277c50d8ae515722b1c5418af3254e152418483bf07fa3b144d189a1134e323444f88bb126a3e4433b8679260245a40548fab1e010ca63168e6684bf028c144414ba19a4e6209bc14f0c0a536c0a7814b065218142d5859d0b361f44211848709f60d541f88f6d06fe04dc514825f1c8e17745a787e50fc2501c1668d210e4246da1aac6830e9e40843de80bd06aa08041924605829e1814643814f02960ca430292fb0fae53343df91071512496e7b18a92a20f052c194837b0626528c2ee85db2982135400483489ec74cbc5458a8d0ee237dc4d48829134e24d44d189a529b232342a4905f0c5a3e444d985fd1e221624412847d14ba078429180f7152219b4373889f061e339c40b82ff28b220e415a842e8c0b1f5ca66814b0652053c30293d316f31a0c3a786b70d72084422b8b791ec63ca47d0877107fa496a5bcca9d153e4afc52f8a750c5a03441b68c031bbe242c2f288b316f23f527b1c74f0d061adc23384571e523d8c7f887bd063a247ca1a891a9ec73ca46fb932f1346523c71a8a7318062972302c14f27a61f5ca66814f28d23d8c3028aa513ae284c5238ab5158629fca618a688c0b51a433686e70ee20dfc30289c314662a744ff8a9f257e297c53a862d03c203441b68ddf1c3a17942fe847908fe176c27d83f1096e0104097886310ce21845e78c2d16ce2f148838c4d137a1fcc16f8f768c0b1dc43368f2929aa29e49ec862d07fa53444d190a1060e323411986051f213d8e6b48a89265e3ca4955948f134626a42a4889f105219b496147d7829e052c19487d71ec64bee341874f23361ae27b1d4cd02960ca43eb8a9b06261ef4a5185db09f60fc438a8c728faf53340a793d3295d0ca60a787d721ca1f5c0a78c8506513c9649f88d88653053c3eb8c87299a35a454d94b90fae533454d916306511f5e3eb94e11e4a1774a638f8b0176083c3de83551d753c96a7087d7029e3d8ca7394e31e4a2a7454f92bf14be2a9c53a862d1a760784068836d1346269c71a8865191a24d4601812f0b12199c22b8041138b11e44e24f25a9ce3c941fe948e9e4b052ca7394cd1e52416c7b194e10fae053c79294d30cd63fc41bf85dd0bb61ef418e92fb0d6e3814242875902c2138408a84a9047e0d9c1fb92ab135220a496186751fd62a02a69d05b1e4a0ff495589a1135220a44d192c30a92) (ReplayFast.packedGroup 6 0x1f644ca89991c6a323449a8d5b1ed2162464380a119cd37161bd94b6829704dc31080a902962ad45618aa514fe3714768ca2515d238f476289a3191a3e4407a8c011525371655a8aa5026e1884561902725bd052e09b86210152052c54f8a75153a2a244da8a25155a38f43b88c0101ea3cbc7c849b5826e191c32483552309052e09b80a91b8a052c5128e3d1da226d453c8c011dfa20224dac14b026e289471e89b5180203d42a486210b1632344d18ec5204e2bd477ec1cd144a38c429794632946009c2f049b5944a38f41bf85870a92188454383fd1dfa268c4d38c8d126a518c3808f910b12296c07a847903c20d9c1b1866704661eec18f853b214226d4a348467096e094435d4efba1e2268a768c0a91b8a052c09b8efb14f22b2c92d8ed09df702a409b8dc502963bec86d925b870a04dc51286fd045a089c1268269204a0c141a382c50f7642ba86dc0a9026e37140a58f63a8c63d8c54d4efb8a9218845438d691df63bf20a5c801026e192432386210296436c54283551b25436e09b86210c8e19240a590db14f20d5491d50db826e1884813c5fb0a922ffc4ca89991c6a323444f8935180a453c6ad905f203a0c4418791690cc62d040f08f01909e035277fc70106fe1f443fd93930b6e08fc1b38361063e04520a5ca99151a15240a58c1b0b6e0ea452e90dd17fd052e6b485fb029538de5438a850bf652a26e2c137015229dc71b8a251c7a37145598a8b06f60c4c66a8c01045a1fc26e2ca251c7a2af41fe862121423bfc1198dc49dff2af434a8ed1a8c6496a71bc1370c92191c703d0d91a6b2a2c1aac413246103c66578739098d02a60548ae51c0e19d4575866d15ba19ac5548ab9158e03c431083270b760d54323864913021e2c69a874f241a4dac91f893b1fe22a5a69acaa91a6a2bc2703c0a9155203c42dd832706aa26043108ab9158e2aa454b8549061222844518f6901ea293c4ef8a1b298629b43fd8c5786fa498a61bc1650345303e6628a708c77331453340a981e218842dd8ed10f661ed431d8a13156a275c5618aa5181e0efc4008ae926863b148b789a31342323445d8f910b120e7c1ce84431f5602a40fc8f00981f18ec5618ab50c422b9c9cf8aa513ae1ecc6638995202e34d471a8c8d0b12145477b463b8c7619d433687b50c420c9c61b8c0f13fe2a7c4e18aad15462a9c3b88a890fd63c3437d8cd516f24e2a607c63b144a19d4336866b0c42315c6078eff15822b1456486fd1acf1d3c0ed89d90e49303e31d83270f6630dc33687b50c422024a31832726d251a476286fd1346269c71a8c8d126a2de4602905f1e22530c6074c37953a518c794463b9002381c32486470c4230dc54f863b155530de61b8d6721b62a326b3cc370cda38dc6b3902715bd38de3368d358f660c9c2fd93991c6e405c4ca80251c6a323468e8588986f1ed461b9435059e34d433c86770cda17eca649043202e27cc4db81d903be4fa48094c37a2d630dc6c94e078cda2a749608ab328b220047038aba9da303c47688ac3156a1524552862126a25314574535195862a9455a85491bba4b7e4008ae69c4b2a9c555938b0e62389286cc00f00264b7a768c0f11da243649a8946310022aaa9a8ca9d0c423b4455592bf14be377c2f2880118ae2a245568a2506fe4d448c2841d0a5e161c2f0802706c60c1c76994b8a6a3073c0e68fdf06c60c1c93884dd29714366078935121b2518ca2b546ba2824f92a31c5b7008a1c0476d8657039a070c7385457864e4da43b894d4a1b303c476894571002359c86c545781e23b449a88801286951161b68a5ca86b278c5298ac9143e530c5375351864e4d4479490db15154d46768880115754b7e008896ea34f1da455b4ed19da22a7c31dca9d0fa64e2c310916f07a6469c877863aa34f28cc4ff8e8b15461f643738995115638d4811cfa7289d3b463e988090c42408ca1a916306121f4c1938ddd0a92153c51d92d326a2281c5608cb713321cfc76892df126a5112811c647061218848118e0728b22acc39f86e725be1c042db804508ae1fdc25c84bd234e42b628385469c0f192432383c50c422a2c8568ab30d063fc45088e0712de004c933823f06fe0d9a856ca6106da2c9c39f86e726be26544cc899b215a22b449a88290432515a811ca03138e2abc19383c520464c2455b8995132e26644cd87310ed222ac4568959126a20a47618b7d050a0a0c13e8d2b11ba2934a2b8e411566516666a8a8aa8af280c4e38a6106da078467f8f672026199a77fc7d325a63bfc565543586121f4c1938ddd0a924b4ca5954158aa611f442e540792b221fa9f4c3cb132a38d402885491f4e3c2c2b353e599d620e45a088850196087419d53d987f62d629e5c0d30bfa15a29dbcef526fe2d147a793b581a615a29bfc74304322e42078c13715520c9c078518d879646321d1c74f0745301e9bf8c06a6930c8c9a453238c164c8a925c41324954e963ab9414a6271a3c98951278706449a90ec54b243902ce18680b2a4b30c7c92c50c3863e430a842c0352109342e1b68d0a9ecb4fec7b24d2181223482912d2cb2449278601289e09d433a840334c3186da30c268ec0371a3941be01c906ea2eb182c8ba535f8dce51aa9a6c6e728b143ce01190f2a6931eec9db42b9862a0ae297bc08525ed4c8e9a6910ea523)))) (q (q (q (ReplayFast.packedGroup 6 0x1eac32c82ff1a85474e53885492652179483a80f51536470e18d837f21e228541b182f5047600f4888c40b261941d66e390751ed130ee4d189670cda152437389491ec2418c61d862d1a7645bc4ed89bc98771b9c4b38f6120c63d5c4ab866d0a9225244f38aef0e5e30ea871c66d0a921b9c4a487bf015222ac6468bb91ec6438c3168f910ee203d42a4866d0dce361c4a48db9046643c48888f1112d2418a888ce0714b943c618d8d5ea1c7295c7038a70a17b08fc98650599d3a0ccc3df80a9155e2ad45598abd0ee218b43809059156e422c4d188651b0e31341198a8b06360dfc3e8836106ca16dc20480f514c248cc1b690b183c20104096508b8fe62a2c1fb831b06fe3a5494a8a1506c6161c5a784d5237e00ea82cc7710c5a1b9c336872f1a76208c6e589a3134a0bfc4558d871c021a7c6b281249d3b20041994d799af23fc26a1c1e101a2514c33188631b8e04bc0db8d429c0f38d443288ad1a15324e17f87aa929300dc019803521790cce3df80a9066629fc53c8a7714fa2a144a48a8719261d941d78e071f91324e53f86e70bf626ec4fb8a2b15024c9c70191d307990cce1998808935b331c6498d3686671efc054838d0b760ccc5648ae71576278c50f8a5315be152433686e71d3a2bb497089ad0ed2255c4b38f5718771eac3d4830105fe15045ec862f22de387441e805308fa226c47c84c70e160a1c85880010d9230eca274bd98a821da4373866d0a922c7c809889511b6034c8b793cb17b2441c480870b172642c45a14e9d875e1d946c98e078822378a4d6cd87115a219471a88ab15be2b9c373866d14a6287c4f18aed20b236d422b8d0b08f21c0453785b721150cce3df80a90b76381c1998ac1257215241e98e9d13fa2b6c2c08ccb132a26b43ee4e9d875e2e2a4d6cadb2662265c4cc8959126a321c4d64b8b9716378c3dc87658eca0c8c0b791109bc705b473690449717103c97184110026508a4d6cc8d15b2290c4e9893f1716227c03a862b06163a72199ce0706664e841e9873f0fbe265471a8e0b0b6e378c54943338e7e0ccc4d65045810a1924768933c866738d46ff833314c63d8e2db8efd8e02438a199c5fb191a38d445585490ad24f2c7d3905f06653b4626e82bc9c0f1efc0548ab51c0e2aca3b2c78b05364a8434784dd0e550ebe323914309b61e2459585e308ee1d941d78726824b1b9c33686c9024a38da752c40f28bd3a762c48fb319cd38de373866d0d8e3d5c23e84609c0f1b9c3368b27132a361c545840d06fe20ac11986c916861d9c55b92232286192477f49bd8cda15243738e1d08fe24c44b389a3136618144de8841208a33aa5c5cadb13fa2e2c761433387a61cfc3738fa91826513c4cd833310521d2a653c4770ec932963af8a15123d3076a178ac08daf1bf45e6414b8bf62f3c5f88ca5229d02a60a580a9101515961168227167902a60a580a915062b9456385650cd619b433a8add15d61b5c4dac74f23364bec9de86bc8daf2b943368add0cd62aa455c8af10bf6436c5ff8621132a053ca484565829602a454186d715e215944da8a9696f32d3c2ee49b5845a4e0400487e3136a053c74e4b3d84e209b4174824c90a3174c5a787e126dd15960a580a915061b5c5788851152e0ddc0a580a91506188454b8aa90aca528c5bc4565958e18bc315862115ee2b7455c8aeb167a1cbc5728769158e18bc3158a1b149e277c2fe86590f52259c4b288ab1c6a361ca4489551c821a845a18311170611742b282d918392cf65758af715ba2b1c55c854915ca286c52785bb194e117459e890710fe356ca5f80c307d60fa497c91c704421a4c7f8893a967b1cbc3b48b5b12b24d347ca80f090a3052c0548a83152e21444dac7fb24622602428c5bb0152052c5728aa915061b5c5788af7158e2a5c4288377152e0c4c55c89b5167a17945bcc31316f2381c96585dc9c0f4a5c20a858696f34ddc1a44b3d95520c3c1888a1b13be2ae45bc94bf0fca2cf25bcc54912022f3c645892f1ed21624643866308fa078478a4b3da6ee52fa4dac54911422174451893508f23da407a836506c60bd420a805b1d4a149429d8e810cc121465418ab9158e277c5278a1b15ba2a5c189854915d61da43978e1d08fe11f41bb885106220c3c5a08817109e23d44da85fd0bf233ac263830119e232ba4dacca7108a32bc4ab895b1c6a24d46ad91692826198a428c549114221fc4518b671ed226e45a146d7a386052e09b86210152052c55a8ac3154a29fc76886210c8e192438f82cf1002291c509939f15ce50144ca89991c6a323449a8d5b1ed245a464386610cc602842a081e110a1052e0a587b30cd604dc31080a90cda19d459e8a75153a2a8c55389b5155a1dc43f586fb25f62aac9c586d6936b26d45444b3d829619d433681370c4202a47038a251c7a2de44048e370dfa4bec9608ac515de2cf44d18c8d1f2203d4600925a9c6f289471e862115662b045708ec5134632347c880f518023d8a5bcc137150e29dc71b8dd515021bf4a318b789c0f04dc31086470c923bf440081370c92191c33586211c0e33845464e078cd6381c6708a9921b719e433b866d0f660f142fd87d9132a266471a8c8d126a453c6028d5b20be3da433080a109de3c2a77ec9bb145629e453b8fc9059e3bf44008a849dfb19e43d983c50bf6) (ReplayFast.packedGroup 6 0x14a445c0431b0a20b4417800508fa19dc4458b450da20f3c89f82369a63458c19945ff8f7e02a4199815d087a24c44b389951346458c2ff494986360d822ffc54912920ca4068836d03c217fc480890b1726322c43588b31d4a417c7d88dc7025e03dc021882d168219e418586c903d6362a2ffc32903c20db406886950bfe244c48b8b6710d63952194ca71065229ac3418e2b14b917fe2ff8c050a921a5469880d106da078466c8c030bca17e47218f5512a2309c097808f00863614417901d1f433d3c32c82ae9eab152434a8ea508c623947aa831b06fe38ac33586c9046643c41b0820f081244427aad05f153628bc31685230c0a207a698cfa114dd2526400894918e3242c4358c70929320044a48951184e31c68928c70929320044b48a5d1bfe2a62465ccd9180603dc465443d991a05742a483330f7e02a4698843d150e18b47c8858901ea11e437d894914e60c6c1bf90f11c560d8c404823f04761a142058f55123d10f61999163087925261c480450b6e39c484684bb194211c40438546887b05746988d87191a219471a83330d2a1efc05488091f4203441b681e119b2371c601812f0bf203d46c2847d087a4074368862d12913e865388a5d1f220c6c1bf8e2b01ea0d8c34286870812102c48d8f55a61a05bc30880f301813a9623e93cc9cb33354517492381ea248a72accd9180604bc2fc8cf51b0b010c6c284629a6332340ae83330f7e02a44008d3114e60c6c206837f1c560d8c75c820f1eaa3f42698c7bf01520ccc400815d1a6221948b18c7194de371c54c80f5063610346384d31866605743df80a90bf6458c4008c8d1c6a15249f9831b081a0dfc715836301ea083c7b486211fa133d623e843d0d8d26f67158101041d25a61bf882b1c5608cc7f949499536248e11990f0919717e478546019b1a296a2ffc5fb1bfe26b4538415d86661efc0548ab502ba233c4ca89a30bfe29dc69b8abd10022aec1e99331156e1d948b18a611d660fdc8a18e5882bb0ccc0ae87bf01522ad42ffc769156e1a0c7158a8a82bb1efc054833302ba20242ff87bf01522af430089a91052269c49a862d14ee280c4e387a71ec629823d3c36d03c2199c3d3843308620f3c1e88401288518063168d3b21162ada2ffc3330f7e02a455a815d157a202453b8f6314c207841b687d30c5a361c456886514061a542dd85ff0c02232c49183d11a1a03348f180f5067a2a2c4078cf521e1248e51b89c7107a014c4af89230e9a181c38194b091971ccc7ee8969156d180639a9053156e252446545ff94c207841b686fb115a21942ff83d1019a365419e812f05fa2a2c10880411a6117fe3e9862d146e271c2dd8a6103c218042ff83cf00a6248c3038663296225a64968949978a422a2ffc62d14c20784300836d1b2a0c042ff46018a863f744b487a88bff28dc4e385bb00a62a2c491831b0c0e2fdca58415d94ee280c51b89c7071a16ec4008abb1caa2524315862f02ba458c530836d03c223443d390df0c0217fc5e548d187a610cc46688d117e238042c086590f590576317862b115a280c51b89c702ba458c530415d937a0f4c1b681e1018a365417f8bcb163e180474880cd10de266c0ae818c9b2b1eac6ca84329293200472a8abb07a625248b18a6106da07845928999133624d441492370ccd3a762a185ff0cc236ec2c04e5595761cb43988e9c9293200455d83d31caa25240ef86010cc624bc5f8858126621cb474ecab70d061d947548ea51cb3378c86c4e5586021d1c72c494992921d144dec5430bfe1ea472a85809293219451b89c7168a20bc0218a8b0636103466a837f14c20d8c1b681e127c50cce3df80a91d3a0ccc51589f7137629fc53c8a7714fa2a1c7d0862d129224c48b489bc929332346c38f91189a03d411990f114e50cce74e83330f7e02a482c894915c22b64956931115823f4c4d18d3b0fe62b6c54883f706360dfc74a92950b0e28541b18361169e135448a938921793f4e560916f0a92290c50789d315b232347c885890e0203d423f8a9106360dfc3e883630b6e0fdc53387f306da07848778523135217e45e58fd2a1c707743314d439262259c3d782ff1a8618cc3188b1f27da2f2a6a1c9a312ce24c48ae86669293252474e8d4320b1294674a9295169e135452891c29a872b2c87189a323a618c44b38931119e2b0c3b88a0714764a840ef85fd07a219a47b18a6306da44ec6a152a1959618c43198ac30dce1dc47ab8a071476272c5e587af0f5619743a190131ec60ffc531836d0861474e5618da51595470e8df801aa1c71c049e98a071476272c7038a629293416474e894921c545763f984270f5d438e574862d0f7e02a487189a31a762b8c7b18a6921de41d42f280f523862a4a871c7010c5a291c50989d70a9232347038f910b1229a407a8479008a0e242db8d7d002e051a61dd3eb1689252633690590a921b9c4a48e9d0f7e02a41c685bb21c6233c498896718763d8c8ae862d0ee245bc78889bd104a41d44db515d8cda1524373894913ce295c53880d106da07848e9862b0c5e45743ba8b1f108220b4021812f10c6496e6158bcf276d457631581e106da19b42a486e712923d5c6a1874322ba17f41e8913ca2bb18bc31581e106da03446758b45108220bc17f80430f5e04bc32c915d10c5350e1b686e70f52)) (q (ReplayFast.packedGroup 6 0x2d4c6ad4633877a0ebe11692ae874b131c8838ba280371f3400d87bf01520e141d2863323b21f7c2068586874b006c1c283af074a1efc05487cd10020c5455a8ab3156e2aec37387691b5a252c4b48a8a8c67006c1c283af0f7e02a43e6831512461f7c9578349045218cc15c806302da046ca6081e31ce11f7e00d83af074a1f3440092e1077a2a4449b8a93070a1c043ef876915291f7e3738a990fbe26544cb88ab1b0e38046098db91bfa1eaa49bc5fb1531248e3df80a9062a1034918892305420aec99249238f7e02a42068c01062a0eec7b180268f9b20243e687bf0152248c00d47cd90120ebc1d287cd0d261efc054801b07c60c541c292af069208a45a782b9238a518ca60463d8816042c60043af874a1efc054801b062a18f43b28a1510020ebc4a49045001e016c01c893692931d9400892e31bc524de1c28701246518f63df80a900361f343478691101217fe18a83e30bfe512474a803d010201fc01d863c92470f8c8ec47cd8f7e02a46eb801a8bff2d3c59c87551d410e9e3968c96874b0e9c3df80a900361f342ff89230dfa0e92491c22d00350e9634387bf0152006c491816f062a4abc1c283df074a191c32487fb001e0eec17382ef04d1248e3438685007200f41c2826c905b018c41648eb8fba2a62416c0610ec517fe00d87bf0bfe02a23e6c31506671a0c199463387c2019c0b382b88c6308b435f45ff862a0cca1d3c01b0f7e02a40ae880886671bf41c2919482bb0c541f188010052057419987e10c1e18445a793a9273a46640b783f50f9a302c14693330d7d0cce1f18b3917f21d643ad8167214a302c749829716be107a0aec02907c60c541bd86fd044e0d1c9d48bf902ce3a4a014c6830e9e4ea435e81490d71006e3df80a9066600a45578a7900362a344008ac9081a0574562933119aa26549598a6282bb1d948a18de32475006e0148a7915860ccc3df80a91596006c3b88ac9155e4b4c66389951c6a37fc531898f178a1fac3f6862107ee3f44546831b070220b41b140ff8bae0eda00dc02906661efc0548ac3074e2b2c53c8a8d0036057456280ff05fe0ffc64d89a910523354531836d208d03fe5578a8d11d618c43198a07147637b442d85ff1c6a21947d380ff1b8e222a2ffc9a319360fdc2ff48eb9cce269c49a866303c2222e66a8a6282bb0c6c341874f142a05745289335169d006e5468acb15862abc5038a3b13961efc05485e50bf217f40ae8ac5111623ac31986310cb2196c5e5801b163e0ffc64d89a51352380441487ad1a4610ba00dc5e50c422d7432d86591c6a19d45038a3b139616ec46d8f4f054a0f3c39a91c50f5a006c4b2896d03d225544148f8d1d8610cc44f9107065615aa475c9cb1476281c557888b1b0e21945468e67135220a44d38935140e272c66a8a630f4e371c4918d2c911717f42fc89671346399c64d86330c6219641ff8b1f17963d3c39a87ac82bb0c6c341874f142a3f547f89441275d00a601487bf01520ccc0ae8a7f11162a4c53f880115ce10344758ae32662265471a8cd51c1507e6315862f1bda207c47c88450e1a1c1c0fc903291d71d948a18de30e3d222e2a487bf01522ba44a4888b15ce4e84663898f178a23ac62382e3126d222e3b3905b0d061d3c391872509aa0a54445494995d2252457393a113592526574862d22de291c50989d70a921a54549831b17ee2b8c69d89a3134a269c4d48e35191a380449a88291f2226cc07a89bd129a2f2c4a482cf07fe31c469c8fa71e1a4074652c30b1e1531c618d85e518c60dac638836506c6102c7158685261a00f2631c5e5085610c41de865f18c61f9a638c36b17bd253607c894c937b390c0f0894d99aa29a24a4c5490b12291c5098ded10b62e94680856b203a120a014c7bf01520ccc01483a702ba25244a689bc9813016c0098e3122fe464c4ce494d8ed21efc0548767129a2a045398683063610347f88ca4929b17ec2a4903b1c6a37fc7d3894d1cb2289a4a6d03b191a417c71a87730eea1d9c4a6858b0c42488c8b193f2929b0f4c41b81d9190e06d4497893917e220a44a68580937b1d9c3b48aed0d062a6418d840d1fe228543af896092931efc054833300520e9c40449378c5a17ec2a48cc721de26544cc8e35191a24d47d3905f1f22321c7888836874f20047b0874f0d06200437d81db0d6e119c23883a7111747fc9ed45ff86360dfc1b189bd0bfd20b61078e2a8bff0dfc4a4823f06360d8c2c38e2b004e2fdc107928d087b42cc15043298e5a24c446785e50cbe1f9c1de8924805300a40ae843d132a0ccc3df80a90652200454285fb264e1a0c7158a72865300a421e89a31a6e2a1a014c5ff02ba10f44ca8931119e0ccc3df80a90052458c4008c71105a200434a83290c4237fc66c8a990bca10341bf882b1c562d742c38685007920b64008a6f14ba4cc418d8bf714d50ca64458a6f0bf616043d18660805310f44d18931119e057419987bf015234c419481e106da03442a489371202242c645886b20be390c6e38029025e03d40478043105a210417f843107ee0ffc6048a9a926f33642f28695111618843168b5d15360c6c7158b6d0d0a24da445ccd90bf2300c2a493cb180a07841b680d120ea3c4401980f71b1604bc6c2888b1c3640726c5c86310c230b4645901d08c63c2c472830b223a) (ReplayFast.packedGroup 6 0xc8c21e4d59951a3a842c44c118a6614dc36d42f780364bac00d88092772356408d8fd102da073c03f8c110dee0bda608c0ff18210bde6ac8fd100364ee403f848905ed3f4600d811b27723f44883c6f500353f4632b9255227510f621e83ba9d5f0bbc17986dc9ab3046c00d85330a6e356251ac16f146a2d725bdceb10bb9187e0318eae875311dc30f82a103420fd208dc3a916f6006c346868b010605bc2f1852d0a620224043811b083e1bdc12186e0876319bc3b583b09bcb14c42968d4c98330a441dc4b7b82360ea40448087267128d6a3f8de487530ea440443ada27601e45bd86dc8753006c37a801b075a1a04344868d0d160ea43078cb923a50eb608d801b25d60eb2226c2f90f2d0ec638393d50fd90eb69dc86f7090a1ef422683ad0c22178c1d8844f05ed25360f381d0890b00f401f86de889b176c2ee816d2276113c01f43a980361a2c34686890dee457215ec3a927e5046e00d9107023612144a68fd1194e37d42d782bd1d4e28d423b930524aa115427f861f183211341504b818026004470d494d8036046c242894d092e53724a6c60f129a1a246f285ae929b183c07f87bd1bca0c8492a86f705ed12165ae85dd090a16be345868d1c3512163de8e2b064249542d7411b80360af408d87bb0d161a34041816f1fa22d748598b4e82370af4883801b091a046c7e88b811bea121208dd2ad00360af404480870dea0d643c2911d220e18440f1918b0f7a178c08d83151ce22a444a68a8aa55b0af400d848d16ba4a845c08082a543022404384a90bb50af615e880885ef1b7c36d82f70f2d48de3b58ab6848f1b741238205277e47ca15ed10700361bdc15e868b0d1a1a248ae860f267e474e2a38de5007e00e425b515d96ba176c985803f0072175e27d84b6857b006c37b915d0f7a03fc9a484890bae1b7c12082bc81ff183c8ff8b4f0c222cbc14a80fea2bb006c37b8b7522b925365468a9b14e628bc4fd89bf152a29744a68d3aa3871f44252826ea2bb1ef42ed85dd22ba4d225bac7bd1b322dd43ab87e6a3170dfc75a45d7969e113c2eb86db16e21e5a1d8cb2f07614576227816d22771b7c6a786daa20f441c40451258912119c4c1511d8a6214b436d51118dba14d436f510780361bbc34090fb96a643ec2ee816717f21adc6d6930aa1f71d3c7ea86b708e247fa86fc5e302de0eb481987bca17b14c46d685e302de40cca4c4f55a14a3d5285bc02706c53d567188f54a14b0dfc691508b8a5a12ca82cc6750e11411e3368bd71c8140ee3428687010140ce342868701053fce6bb8fe7890a119c0414c69864631a27e9d02504e13ec613982fa9f030b241184f6d96ba0a5c14691c501013d5618d837f21e201e41b14ef99cc61adc28080669d43507c5464c1d983a2b0a731c6bb05921ada09bc085010e3b4200dc01b01de190c09b85ab266e167424588011bc638c42078fd11b46248c0894de3810e2d842088de3292d129e2538ab49cb3276c50b8a4b168d39564e98a0f14862d1a3b1c50d0ec5386e01f803b0b4537f62fd8d8d286136b63438a349a5b509c1dc49e79d9e044c73149bd86423f9a281c59b0b3a26f424589e6897712ec25c85030a8d03be6d680ef026e188400d85ab1836248c54d9371134621946c38dfd1a5a51a26fec0ef1b5a006c2d58c1b12462a6c75d836b1bf934b65458d2d12ea11e42cf80f5188d382e440821c9bfb35a454483fd1f0137463368b910d461cb422b8c729b5b368c00d4d8b97ba01e46004d3180b648ca696d34314d229fc7e68aa481df03bc4044c9b85420eda4f3ca2912a3178c77c85dc929b381c4d140ef929a006c077941b0b562534077801b1936367c69686210c8a044c2cf8479127e34c45748abd15c2279c5118a5714e23d843738c1b0d8e2a1c4a58951179e30b46138d0a9a632ff44d189a7135238d443288ad1b0e24d44148701179a34c455a8975156534c682d893f1a6225d469bc9d71426291c5348d0b14fd34c656c89d3141e29f453387a70d8d34b62ce89bd1452044c2f185dd010e3be2691c31b0812374264dc923003531c63f3850f23fd2e8e548815d8e5e2a52077c94d0036057407787bb0d0a1a1c6918ecf174631c464d8a8a9a4716ac00d4d0184561afa64dc16f06fe043c3c980c10812102c07986112619320e3338c3d1ccd2e8e34286871d9e05bc5d186410c8a003c3dd810301823aec37d813d190646fc48684fb1ed931c600d894d01de1a143438ecf02de2e8c3208645001e18843dd815d1d720dfc1c48c83237e43ec6384c83969e1f9414683f498e305bc3f383e701e6030407a8c71153530e661c8dc698e32ff44d18865188f29cc6e38a5c97fb2a4c7338a949747166c2ce94930a5a178a077c01b02ba16ac0774b5f8d6e1f9c23591fe96a718445a78bf914a308ac35c40ef8dfa1ef419183211c563ae4767838901de26f432281e50226167c22486b717f21f8c3f0918a937b166c2ce844f1452178a4d6c2ed04dd25a60848bde929b202400d894d12d21eec34786910b563b3c0b7896d07ea38bc1da829b0c8a107a4b6c7e523fe13548df49698f7a16ac3ef494d863638ac1bf8a150d2225243c9816f021e102c5fe807906c9252601d803d06c9248e1c48c828fbf0c841918ecf09ba1f7c59787e1216d1f7e3549419076103fe07f933a8f9b))) (q (q (ReplayFast.packedGroup 6 0x16d44ea87bd252a31bc3aa87270bc20eac3f34b778c16176c2ee816716ee488c20691a326c23f6c88251b39b5e46ca64bc22f192d4ea611487fca6ef2fe403387e7058e1ae25bbc3ab16ee1f9a99cc40f0ffd4c9669792eb96d647c296ac32100220a5c97183b2a5730e0c8ca515d8826315a711cda718be388c7604de58c86022424b935324863792825c681223a243435b882d1df13bf690a87c49da3021c9bb4ebf8dda2b7a707c68b0d1a01fa504c60b059927969c88a988d631ac40a4498d8e62412a421c72f10851c66323864900f9140e070939c87df103ca3b808086af0c844ea411b8d16046a1a9c24121510b3640681198a0604643218e26823316c428186f5100249cc4c5836b0b76046416687030d121e0c5aa86db0dba12242468353040e00f405c8df9017a15f42bd849f0bca47bc4c682a5250a0fdc03c81c102862a6499c932513ca263c4cd92b9117220a453983d31d661c6452f42cd8232140c4c586f51c1e0b343c6935323ea0d5c3ff42cd9c1e140c2d8927310024b8408c898b06d6282423292b112a215ec2f291ef059a05ac007921121764c9c3ae83ef15323afc96a821125710b362d886f5131649cc9708a09256215ec8f785e508ca2544744890d0eba0dac9d68ea30d1a4a6410593370402081c0de83170dbe0fbc24f82cd02860bf454c92d5133620a453983d329ae10ca707c5030b6249cc37a880125c204644c586470c921fdc8f98a0908ca3b44040868d1c1d3b462d8898b24e64b8450492b10af6175490b85b10dea3b443dd80c11dfa3b32768d18123e528261b585b10aee15f42f280c3070a0dfc9928a98823316c428186f513164bac76893a91d624ebc043878d091a47d41ac922314121eec8ae80831dfa09540b78119097215d406053af946a4eb69d68465007200fc25d53ad8aee18248378547091212ca9d4ced10a064bac2d886f50c8e19243fd87f723e6187c191816f17c64a2c2bb4e89884613844a880631d113b462818b550f061a244de8765064648644cf85b51da14e8605c8324a73f077c216539d862a1ff41ef82bb07714e260f08a66a6ef1ffc0e389510bc64da62278a08a6a71e34987535183be404a9a4c413268d4cde18e92989bcb3a8c2548de52811140e90b8502a16b42d425d508b804e0da248cc66b0cea3fc448c4e1f8e0e3b0c3b38e1f258539063dd84549bc7191c32487fb272608fc1b38361063e28422dac6470c92004a281c801153216d44008e410c86169c5c78de321163bf4281508b8eca26f490c8e309c8316d472085b10df611cc8b093370c8e40cc0b785e309f6422a99ecd2b19d539062d885b510024cf43b289bd1c8248640078013208a00fc99fc70109754cf62d88efd283616c49938a9324ca115c5398a91152a0f4c37389f0a62322ac60952198c8e1e2426d92190bc61a3ca235045801e004c01c4e41810e4112516c2171a5516d62da814f145a16d40a78801267a169c5c78a290a0617742f2900f1c822a62807c68322c139062d387d106d64c9c4f28995201e22ac061857d08ae39045528e8b1c322a8a720d3391c811c661e9924f278631740ef81ed0e31279698889e51d154cf64008a99267a16c42da814f1ffa11cc99b91610c1215f40438e150d0640cc96594730ffd4cf62da814f0b621f441b59339264e2a24720ca93152219b4720456da76247bc2b6529b8d0605840b58f5d25360c92930c01700320c9450a49ad9a62353c4d64d6f9c2a105c03c8d6e8b6b16d49305333851e0c0c17d45b58b6a3bf2930c8010c421fdc99992610d0626347fe526195324ce454485b114ba07845498a910cda1b9c88d8995133222ac49a869f24c2198a99cc73f15214cce323864326661bf499bc5b11ffa11cc8b0860904ae4cd62a384b2a667200499385b10e021f441b592e1153224fc5498a891c83446c4ca900f1156030c2be84571c822a42993c5b118354ae66b48995115a4ae45395325a622403e6b48995115a403c5395311a236160453a52df870a502a969c9950b0229ca6dbc57f26b203ac2298db6a5730f4c19a52b3a2ce0eda3c3c7872301264e3c28992a3a7090c1bf8d6b1ca1444688e844f2275326e26e8ea296f700fc01e8081090a1b8434487968753006c07983a90c921044942880125d611360b684110c92021421e83150bba2dec23b8c9a8753006c37b80f30752191c00d82472222005c191816f001e34b43c7840f0eca31a440082e705de11348e1d1bb0dc10e1e1c38e12a3770e148e142478d1a0c8400892e30f1e091a888c0f30752191c00d861f0fee47ca30fc78f0102122450443a981e6006c75883a90dee187a0cbc19703c50ea600d80f31d6200540b78b5d001e178c26d84cd10020ea2758c40f2175187e30f801100361b56346823d2221187e079801b05ee1a2c3448681007e00e4041915d197212dc282854685ef121408d83ad2176004a08dc78d09261b6a079c01b02360bdc345868d0d1203cc0b681cf1fa1164e12586e0889b187c75893ac81e7441c00d82f70d1a1a2c3dd811b089a1b54299803f23e6195c0b785990b2634b406087d1068606741c480f2889b006c17b86890d1a1a2c3dd811b089a022429b80830dc205bc8dd843c889b474c03c844d0dc1474e8e991f30dc20204956c2ef18d1474e9a982f318d202027e8c08500fe) (ReplayFast.packedGroup 6 0x49ac5728731132e2564761426188e604647d685b30c8626043238db7064a1fec3fb87bd04c22a5a125c11903ba2604037847304960f7c18a93dd0ab5092e08c81dd1302103c037847304962f8c19183ef0eba4992125c11903ba2604207806f08e615fc12582ef09460c8c05a81191459128e7d685b308e615fc7ed811922ce312454b43df8baa18248f78315273a140c1ef8d2d0ae2128a0eec119262a0772251c6490c8e16d4008906e87df174c8f78473081e40ec1f78e63094628e23aec4730b6615f406d903b0dfe45822add03b0f79077603781dd0ab60b322cbc6810f79156e3218fad0b6611cc9ee8a110c92191c60387fb0f761a1c342903b007a0da48bf432588e63eb42d98f351b6e20b46e941dd859a01bc239857f1f5a16cc7ed85e10c86191c3fd87f703ba0b9c270801700321a143de83250b6a098611f826085cf1d64760426188e615fc7d685b31fb617843dd80b91c0a3ee4508806109c2006419282a306ce0bec12cc26104b21aea0eec06f0ff611cc2bf8fad0b663f6c32486471b5a07742da800f06ae10f20eec06f0ff611cc125857f01863eb42d982ef03ba2a049098a6b195235244c38c2702522a5407a8e3a83bb01bc3fd847304960b9c17782730afe3eb42d98fdb0bc219243fb81dd097e04642ad8323016a037c3de836917f219ac1c58efd0dfe09a41088af908e625fc616895527ce380c388455b80de3eb42d984730afe3f6c3fd824b05ce0bbc061811922ce31241c58efd130e309c57c86ff04de0104635424b98d2156a0eed0a90482480a056d3f71c9a1d842cb80ac83af07740eb901280df092c037811913021fec9188a968d4b1e3c963424b823201bc5758add0e5e19bc4c088b108ae092c2f291ef0c162bc43ae8b1b0faa052457b89950f1e22ac18182410d4a1b84108849f04d5092e4588f5308de119422b811900de2b745418aeb0e5e19bc3218ac71436277c2dd928b13e22aa4184824b15ee2b9434f90650ed2240c49e8c2b0aaa154c23f895312ca3b0c82c8f57205a131a125c11900de2bac458845708ca11bc7a9928b13e2203408c89810f1e4c8c24d84ab0dc2092c54b49f195ba192432391bf02ce24ec03392d5077a47fc1638af125ca2bdc4f848b182324c5408c806f15ba2a0c575872f0cde2604321855d17122aa44588af124d626544cb898f1156361c7008cf50f1e32f267ac3c915ba1cbc3378ac71436277c57b8ae513e21a843b4903719ea11840b288dc997b04644c092c70df2090436e87bb0afe2a5c05a8cbb88260da2458c11915d62aa41848621264644142d980c326b229b425f83bf06da078419b88af116230b44ac8935119a1c1c33387a108652e2603782cd02322604207910f220a45d42d985e116e232243f3916718d20c8c05a82ef145b0da454b406f8fee01ba329ca4d171221121f7c5d523de4bcc1f745938a3221122adc5770afe16cc7ed92b280df28240374231852e32ea037c6490c8e190c310855d046201bc2da800f002248ec8c287b912522324017872f0dda19bc3e0897f12fa261c6158955191624d434f8457203a13cc23088dd11ce15fc9ac84bf0e1e1c1c76182850eda34ac241858882cb19bc516942480df04642c9806f06324f74070846f25160594033880d015b4fdc00491dc80df046440682310c924c8c0378465251612ac24d8081197a388a037c1190b2602b43fd91ab0462190c50885bb0afe4d64037831306d21ef41228453007902b63728af70c3e0a5c329406fa356485425f80c30c4215743e4897f12fa261c4aa8c8b184e24d49738a91152a2a2433780ad00de519c397855a9067113c765455ba42a1f244c3866f126a25f4645897f18561a7c80e84f3106501be337895518560a5c3de83410fce1cb434f870f050a1b042ae87bd060e0c5c4ea88d9086a13cc23088dd0ab634ac037937289e713cc2768660a6e7239c69584830066163a056c31111b215540568d2914c54b1e37c82410c3e1a3436e4ebf955650945424c5fa77a2b9a2c9c2310232317c8c393bf08ae11bc958928b0af602fc0b284ab093612b403393cd18b64b1c57b859325c23afc8eb937322324bd29e6c64302324f3420992f6a79b3bf41c5897f18562a449e98c5b27994f4e39687e705860b1c13853cd8d3e44b457b53bf8232005c323857f26b213842808ec11019475e3768a7c9d8338fc3f34c5f8462192408c91d708ae1194958928b010215ec7608c5f0936393440887e7127e2bdc96351d7823215fc79a819d1c9a1f9c4064fb980c611bc79a42318c92191c1188c088af31ef414bc68b0d1a0202146c5b30af108c608c880d051a103c08c8b390fce47fc1f283e708de3ee49df9105002a0c8ca0d918718d226bc118897105de0da41c586f904d10a36207864302321574396875d1c9a4f348d583152346302c013828d052e0bbc0b7806706d202043de84e5086a1a2c8eb8af701862a545488833a42a1f244c38c2712fe30ac66d846111ca20cc0218c6b98d629729e6c40f0c92191c9df93cd09c247fc8df92d501014f36237850122ea17829dfc01708ca3ee48ba8b70a77b29fc552936715b14eee0e387fea76305ac2f152198d06398a5c2c78909b62e1490c53af8c161d5c9dd53ad8cee5052986c66d0d3d31be18987fb06d10eae3fb87fb0c1619243b2930d137a)) (q (ReplayFast.packedGroup 6 0x1e2c3b28621002a01bc08c860b230e02b40b88a971ad211cc57b860b08ae2be496e823112fe1cb461687e702920ef40728299095a0cdc061902882e30464321805500de00f43238649001e1e2c056847315ee182c8c387650c4211bc22b831f1fe205c44ef8a1b149e2a0c5548add15ca2b1c536836d077e0784209878b03ae3ffc11f80f50bc24ccc390806705f605e417e8433119e234c4558c8d230624d49bf858b042e3f7499e417180de11cc08c8055007a191c324800f0f1602b457b86430c16461c3e0898910523fc43358413063e1d94310809f08de115c2ae8fff1bc608fc2f0836b26661c8438a806705f61f9c0bc82fd077a05c40ee82631a1e299a131c7c1130e309c49a8f11131220a44bf8c2d1856156c3518263053326244148987126a4de452d426385664b9c18483371a1e035c3a08f1283bb343c52f41719a1e29a2072caf707162a5c118872d0fce479c59e40ad8d122d5405c9029093612ac36d403d80aa00f40568b85068102b6166811900de00f4056846f08ca015430585dd01ca05b40b0807f038a053c0338b2f0d223fa43f382c3058e1ef410381dd029e16cc2ce84a281cb00f430585dd00de02b4237846508e6115c02a811902e201840b380e5032615b43f3872d0b4a2bdc08a87190ca508c61ef87c082e3019c9d78170815b119402a8a09250a1a243c18b2d21720eb424e829e807b00f408c805500de115c2398465046202b414c8af70c92191c131878b010248347f4872d0756182201ec05500de119411886470c8616cc01e84a3808a42d201ec06f08de0394033811900aa115c2398465046202b414c8149095e1cb416482c50c12128c7f4837d007918265418aa915ba2bc457292e91c31128e57b83ab8f8225fc5f88c5f0ab62a4214ccaf70c92191c3b28b8b13021c7c6c9873f0ab502b608c864300aa01bc23282310c92191c1d584a3142202b438c87f70c16115c2398af70c1215ec256838b08de119414c8067165e1f9c90682c3058e00f601e82668c13459c5488a930fce1cb4304429988ca11cc22b8573095a0a6238ccfe911fe00f449d891b123e27541b483bf07ee344a14ccaf707162a5c8bf87c112fe30b46158af91ad2079404082990d224834395872d0bb2068c1de871904222eda38cc6a7066a29f2056c11900de128c02a83ab0c1611cc232823115ee19243238457029212ac3969029275602b4329ca911526182654b855ba5d61f02251c05508ca08c432486470c8616cc0728b2f02921fdc85a920d007108c632486470d121e0c14f8719133e127411843ef8ece43fa037ca0900dd0d0604384db1d4507761c5826880df01bc02a8b2d035a17740ee93a327ba0d041f79461143a01fa1f7c16d18110d06042876502e1077603781dc84c7192432389811b2646147e4916b25e20dc488c406f80de0b32130c6ff241d075e209926880df192432380550232182c88791050b660eac9ac84dd09aa01bc9d18b2f27ed01be056806f152d02b67f480ad0f7a1c6c38a87e7033a459c1f687fb001e08fc99940ad81722752037ca8928ca29ca02ac06f03ae0fbc056811903ae098c57583ef00de15742dd84a315ca1da402a834115ba2bdc2f2860b0e5e2bc413085411041128e1f782630232128c18987bd23c20b3430593dc8947098c08c8a9684c7098c03781d707de02b608c847308de2034958860b0bba176c98b80ac80ab053c9d1929d068247bc304822f1cc61afc342805523650d062ee84a328c1098e16683ef03ae01bc30585dd04c6128c30585db097e4414a3e93dd04c62c2470787ff180e1ef43b38313068248543f3872d0f8a25fc4aa8a91152a19bc38343ef823220341f7847303ae01bc30585dd0bb62434a6f808700c205c46d383ef00de182c2ed890d26c2075c95890290956126c370824326a5140e37886811cc512a6296844f12a10fbe50483ee8947525c9dd43ef80de07762ee811922ea20320ebc1dd03ae11cc9d182cd0c162fe459c41dd83ae01bc0ee82cd0232182c8d58b77152d077616681d703ba11bc1f0846508ae0c5403781190c162ce42ed91ab26164f1439682c909c214c42968b7715f6204457b87c907bf25fc6158a9323e22a42192c40f284107760ee82cc84973db489741dd823201bc0eb824b15ee2c2418a8c5b064e0e3430585dd07c62ce45bb85db02da48543968c89057e12fc3e482a5076625fc4c2840f12aa12a45498a91152a07746a981e90436220444982e78ed24d34143870c84970c5408c87bd0d1a1a2c40681dd8c162ce42ed93dd0a0250220ebc06f03ae11cc504824a83af01bc08c81d703ba2032130c66f1bce2c6c4cb89590ca62dfa125c5dd16ba059c79a41dd8232182c2ee91750bb64d849118a9683af28240378119101a04642ed8b5d0bba059c79a936126162434296881115ee0c8462d922308ae3ee48ff8af90fce1f0c396897f18561a7c548406f82321884037847303ba2bac12581d7161229b413085e523de182c1178af10e620b9c8ef8daf077a07847da87da84c311cc9d181190afe4f749ac91df0dfe3be20ebc11903ba092c5548981059e286c4ef806f0c422a0c13085e523de182c1528af1064a29b480b81d720850c9623985b30afa036c8ef82e78dfe398a130c11915d611cc323857f26b212fc130801709c214041738fc515e2) (ReplayFast.packedGroup 6 0x25fc4aa8c2d17e22f3c610840f0b7601541668695059e128c2578ac31396281c95e8675168636d41b79169266208cc56482990fee36b41d685d51b8e298c2b185d90c12150433084290ccd158e3e0897f179e10d42b1808102022a32304c48111d223bc46f881f1f3607642b386671e9e0ca458745d58f8225fc6168955130a380433a836f130e24d4310916905320eb46d68bcf01ea17542b1c435086e158a2eac0f508f208cc33a85d4875b08cc1d6872d0e661cd43f38ceb077a45047a544af807a190c02a85bb0c420b3425184af0cea128c3e0897f179e3fdc4be8c8b0c423da407a900b08f2152482f8c05130e24d4788898516ce38044aa840f06de12bc3b48b4308fa08cc40687f70bab17542ecc30d06160eb45a087331e4117562c987bd207605bc69680c1077a505a2c9c2990f76464c2338455097e176426891ff24020edc39682730e1512be3e08621130e24d4788840f0ada12ba214c7af055e10a42fc946a8adb0bbc634903b0f7a0c6c54944af8f8225fc1b7897d19163da407a8549131220a44c38935185a2f3c255c4ab1c8607845348c57152512ae07a900b0a92417c60282cf1b5a12ac2578483086a40742b1c0810ad605bc1918b1c895f23a4477881f190e06d46838f4e89570c1c1b48a92894700f431087c1130e24d4788897d191626145b3897f17e2103c32185bb138e280c5578ab526622d0c6da847f157608cc14c84a30b1603d471d8a8a89471f044c28b670ed23a941b78987126a38044bf8955185a1edc25183d120622da2251c76906de128c3d58bbf1d860c042a18d5689471cb439987350fce33ac1de91411a550eb63d5870905fa3ec2166c2cf15ee0b0c02fc7c1130e24d4788898516ce38044bf8c2b12fa24fc02f8a77150227dc4dd8e03291a29d453f8a7d14f23e943648f571d4a45a41808d652855017e3e08987126a3c444be8c8b130a2d9c4bf8c2d179e30ac49f82cd156e276c50b8ac515b62b8c55393191fee0dbc1df830900be2da2166c7c1130e24d4788897d130a2d9c700893f02920b34560946d15450b363e0898516ce25fc6168bcf185625f43978d5d1a2a1cec8bb82cd140e2a7c444830906de3cf2166c2171916152482f89e1284a3d3c552888d046e2d0a161c2cf081e09ae3e08987126a3c444be8c8b130a2d9c700897f185624fc1358a77150227dc4dd8e03291a29fc53e8a791f4a1b247ab8ea520ae45a423f8f6906022f2c6b28ceb01f62d02135c7c1130e24d4788897d191625fc5e78c2b04d62adc4ed8a17158a2b6c5718ff70a92402c7b4937f08fe3bd423e8ceb1cb203ec84e8b4084d71f044c389351e2225f4645898516ce38040a4826b15822b647b48b4301ea08cc71d8a9084d71f044c38935130a2d9c4bf8c2b0e5e345439d873922ee11741208ac3257a36d442191690a8233ac47384808483357410b87c112fe30ac39791770e721cec68a838d12fa322c4aa8bcf0a92417c8058f6911123fdc1a88ceb01f6224c4788f77050e1db414f4149955e2acc55a836f1aba45cc3b482170249015601e86430c421e3c02a814915d62a0c5548ab9061209041a98adc84832b1c2a4878f0cde0eb442e414980aa1e3c01e864306a61e3c0a491d70dca1bb45598ac1154632a42a4824112fa44a4a1242478cde50920a4c6210f8225f4645897f0f1e05241238a8114fa29e44a0866f1ed2236407a8307269235a2123c7c112fa322c4bf8c2b0df2090436e86e10cd611e48058a9f061250941b783bf253e158c5b441498f8226244148987126a25fc61582cf138e280c55b8a7715662a74161873b06de3d9c33193510cc10156310840f101a0a64123826b15d62b74397803d15722a0c5278a1b13be103c3c786f9258e09040b7832318d246fc696827312e225cc25f83bd00aa05241b58a6d1c0e0784467893112ae199c21987a10e19091e32486470de2091c30f83230b2d09ae207878f007a190c32486470c4209ac37291d7048e187c63482ef0dc211e4166449d9ada32a2166c6ed15662b048388ca884d700f431086430f82261c49a8f1112fa322c3c7826b05860b341efcac50a9216241d6c47907571be489642cd807a188432182c30bfa1f044be8c8b12fe30ac207878f0c92191c37c82470c3e027c63482ef0dc211e4166900b253d0b362af858905990b0e3e0897d191625fc615878f138e280c5578ab714ee2acc1b7866f22e64aec6ae8217203a11849638f0311b909ae01e86210c861f044c3893512fa322c4bf8955081e1e3c40682990c92191c37c82470c3e31a48df82731d5e0bbc25f866b0dc211e4161866104d6402c56242cd940e29e456083511ab90b0e4c3893512fe255455b826b0cc10a7e386859319b50a665a785d516e109ae387879b0e21098e0e587fe848b021404492850d120eb2118c24323e9077625485e282e310443ff414984820466022826a81cb0c4c0eb40ad8826091418e836880df011473d405584d225cc17d403d80de11bc01e80ad00aa046416680150c164a5c0724119807a01bc237805502321924056880d01cb038430593f70012461c0f28c37165d02b601e806f08ca015450e89c8807b0b34056803d002a01bc239845700aa046430585dd252e26448c392c9017e02dc7568b5520521e2c256949f01c902b608c880d00aa191c01e8649001e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x115c4c18a1d2791158e7b48d6915f229cc1df8d1b066e3d9c24ecfb3106d0f7e01e86210c8601543b280a90f8225f46458d5884b301543b28643007a04fc05482cf0c422abc55a8afd153a2a2c20982590cd61eec3e0897f130a25f44c48c2d16ce322c414849d24620f7a24ec58f22a21b3212cc03d0c420b3c3218aaf0eca2a745458ce10f8225fc4be898904b230b4645882907bf28dc4e38a7706de0efc1848cf3066e3d9c1088fb319ce085c55983a58dfe076a12cc989105225f4645898516ce25fc5578a37138e188482b85890ee61ecc366908519c229da09fc0550d121be43c3413d91ca1182072caa9257e2a7c53a849d0b11015601e862100aa0ea409e86430c8e192400d80e5070e04fc54582591d9a1e3c1c292c710020c6497094810182030c5468a99078a23aa12cca5f03c2200471240e584b2039209ec03d00361e3c09e42599dfe35a47b18a731a7a200454c413f86f60c4c915413d8dde1a048c040e59dfe2a2a02ac643007a015412c80e50152103c09e813f15ed04f612c8643007a0394054840f00aa04f409fc3150f7a0f7c8ef413d8c422b9401e8643158e2ae42a48aeb0ed219d470e84790152103c2148bf118562b743978d271c321a84578845702790396321805501ca1fec9188a8c81cb096402a80e50dd60d5454940e580aa00f4310813f156e1f042a4897d1916162c07a80e5152904fe12c80550c420e94255813f0cea2a4a255c5490f8225f4645858b01ea039209fc259074a152431087c112fa322c2c58987126a3c44805813f0d2a015419382cf152645a425a8a89081e12aa25ac47d0ed215243e0897d1916417c4bf8bcf180a261470088d906220c3c5a08ce7109e237407c80d51f36002a255c3150f7a45f41efc16f181620321d2c055007a34d209fc64304b200f43108af70f8225fc4c28987185638045b389351e2204fc56189cb155e2b1495e8ac1253e45a46da88431eae1cbc22e85410f561204180924c827f015409f8355152904f6108813c827f096457b803d0f8225f4645862100aa0c9c1ad8f6901ea26145b3813f15b22d0c1198a91062632ea09fc25915ee00f43e0897d1916188402a832706b63da407a900b08f225fc5e78c050a9230ac49f85bb0e721cbc6ae8d150422115c22e813f01ca0a6682f895515122364188830f000e2a4c47c83a51d8504fe12c8055101a04f620783150c8e00f41f18c0b053244e4a0d83470fce059c076813f027a42b425a435b8f8226145b38e0112fe30ac55b8ab515661cbc6ae8d150ed22d0c71b87ab1aca2394180835a875b0c0459b425984b201541aa8a9684b3015412c86490c8e1bb425583ad152109663c7803d0c8618843e0897d191609641ef8ab684b301543218259151a0eb6209923c84b3015412c83ad0c4212be3e0897d1916402c23c84a38f1e0eaa1d6c03d0c42190c5578a9d075a128c55944ab8d021bc489d84892505128e01e8e0d15150eb650189c70f82261c49a897d191625fc61586c10e5e3454279901d08c2237425183ad08262a2a251c8e712fa322c4bf89550b16163c6958483050a1db428c870c875b03d45458313268d09662078315101a302c0b7857880ab00f4321862100aa09644ef8a1b15d62a0c5638ae501522ae42a48675075a1b9c25187310bf64cc476a8e9d19962654186830b191a407478544a395ee1b94321803d0152103c55c8ac7150618845788299094601145369075152e03d418d81d68947190c01e80a91b5a191c25184670d0a2d7c8568bf9096e059c41985e08947190c01e80a91d9624ec0b791bf26fa175a1d6c40f071a2b943b48675007a2ae43108643158e45bc2a482cf0b76387423c842917e2255414f933115e2128c83a8a6d152e164c1d687bd020240ea251c0f5075a2a5a214c90f12963da45a180f5046638ec54b429f95ba1cbc5728769149e277c61589550fae1cec39c800100a620f447c889b050e0a7a1d6c31b08521ef2151cf4f168a13bc33042598b7600f4310864300aa0b341d6818f04b22b0c5628a9f14f219d41b78fc115921bfc4ee4259807a190c02a83ad031e18842a4825916021bac4eb8a4714262b8ca1c8aa5077e32a44f68309298625fc4be88d9185a322c33d867d066e128c7b44259875a015401e8643031e15242dd8621059a1f044bf898512fa261c5e78bf116ce322c49a8c0520163da482f8f1101ea09645408e0314fe4b1433a823311b229cc1838cba84b318846458f69059e09645718aa706de0efc23f8309298627b45b480cb106d09663108c8b1ed203d423c8549095619d45a1942504662a24998841306ce0da40568ebf0f760c7c47f846708aa174c7028061054609643fb82fa89571524a1c8aa5077e27b4184942529862da4221867d0947032c78a418f955e29dc57e818f15390eb62dd803d0c42190c02a82cd081e0eb457e8b010dd6291c5619439195215244bf897d130e26245e78c2d191624d44148f6901ea15b425543ad881e00f432180550c421f044c2897d16ce322c1d68a771502380c53f8a79258a3da411980f51c7629ca1d6c03d0c42190c3e0897d191625fc2dd8055059a0eb455b8ac51ed2128c33587bd06362a52251c0f50c862b1401e8ab7081e455418387bd152a10a681d92ad06d10eb601e86210c861f044c389351e22309c4c28b671c02) (q (ReplayFast.packedGroup 6 0x8da14cc7c1130a2d9c6da847d127e25fc5e78c0512fa322c615854909562e8c548869f0e720a62214c58315ee1f044c28e010ed2418c5b38549127e25f46458ba920be25fc5e78c05059e0b34317881f163e23e42c28aa324b629d20fcc93f0a921f044be8c8b20be25fc5e78c0512aa30ac1678a4715c62a9456c8d15284a1cbc7928a7f06222a4ca4f84ab0ece07e2161c125027e0b3c02a85bb0eca103c1618aeb0bb22a0c2e9829f95ca1da45278a1b13be0e342a48af715ba1cbc14f862f0c562c7c92d89651eae1ea43d5830117962f649e58bdb12b50a7e57b8ae50cea1da41c685491c3a0a7c21445d9862a0f8c125429f979e2bdc9e5829e8ab718bc40f8b1f11ca3e6c7d08cce8587103c02a855b024a103c3b28583027e00f41678085011216ec57b85d90ece0bcc8d182c30c3e0c6c7ff83ba8c8715245258adb150218bc9db8b1e8c3f24fc3e0898516ce25fc6158bcf180a15244be8c8b20be0d2c5d4862f0a921f044be8c8b20be25fc5e78c05130a38046159063163e2a449db8a728c131f044c48829130a38044bf8bcf185635749db8f7d04350d2e5238ae315b21ce41a545d9881e175e02a87fe86972b8c56c8a7f0c5e18ac39d8ff7168d0b0e2c182c2824b00f4092813f069516163b487c112fe26144aa8b671b6a3a942c28d0311b20a149fe45d589f649ea092c2cf007a04fc02a87650ba60492125c24b064a2d3a2e9c40f0ab74ce41798c692076127637f90fa824b2ad455b876915722bf455987c106b635743978985042e156c7008b6702490d2e55c858300aa2a2ca4f878b1a6a063a09fc05521763ac409f8413093a0d2c54b45b58a9225fc4c48bcf10523bd42c9434b8c5618bc3c782f52152152420983f7059e1a9454489fb137e28bc5488b1f0dda1f044bf8989179e20a477a859306d62be490a831901b22d541a591571529164e0c2856da7f62f2c5a283c1085512be1e08b448547005c34582a30dc5127609f80552176104c17a878f21522a5c54886ed095d0f7e8e887e1278d0a8e2278ea2827f015485d8413020300f45454055807a188432186470c92015486c85b52476016c00780110072152401f810100362734494813f1b2650046f38ccb1332115c49a86f5054504fe40081018c92191c02a80110b6a003c47b88c9005e190c91d803d21b218844c081010e3e04fc6c98c09230a436c12c902685473cec25b4259861245bc654836f077e25fc4be8987131227b468d8bcf185a322c49a8829066e3da480580cb08fe20dc07e83f910b2341c151413f80aa2604080803d0c8e192486c864324761c7c583897f185a04fc60491850022003c2da82590f720f7c49486830e9e26d47ac82110ba50f7e38f8b0712fa00442a48e3100b62464a12819684b300f4323864921b204fc6049185002216d400788f7005e38c402d864324761884336825918de3f2212ccb0712fa322c805847f131220a44c28b670dd60c241b783bf099612720cbcbdd1f9104fe323864922fd040602a86490c8e1fdc37c91f281cb00cc41b405580aa039401e801b0d121bdc3c340e5901a015401e8643027e096407287bb0d062bdc348868f0102065c42884130c421d9405487c1130e24d478889891052309c4be8c8b130a2d9c4bf8c2d1856027c1678101006e0f7c56189cb153e2b048b4856d246229e22b6c30906de33cc7b3859287bf015401e8643027e0964072868315ee1a4434780810eca02a43e0897d19161eec0cb86211ed203d40eb41018d061eec33586430c4200f48058ac30d9a08cc1b480f5020202ec53185e11b8e0fc427d871518e629e20cbc03d0c8601543b280a90f8225f46458987126a2624414897f185a2f3c1ef8a8d006e00f43108643059e01543b280a91e222a2404f8649180a3da407a91690ada2144549847f0baa0dac90a819701b239ca2eac65313da03e41de943714b915b601b8a930ac711fc2b140e580aa1d94321803d027e02a43c586490c8e03943728af70e9e4bec0ed920d26d648fc5808211169e02043de8fd51fe20c1c1de8af917c9039612c813f01ca01542b68ce1007a18843b2864301521f044c389351e222624414898516ce25fc6168c2b059e175c01b85d91586272c2ea45d988f200dc20987c1130e24d47888989105225f4645897f179e30147b480f5015a176423f86090c3e0dac931461fa2d20b3c3298f670c3d194e58f88371aea07842fc8f4f17960f04219461f81ea03e462b8a5a8c1315243e0897d1916027c7d980810016115c4c1449d8f8225f46458f6912fe2f3c602898910520efca618f67093a2da22ecc7c112fa322c7b480f512fe2f3c602803714fe530c62b8a688baf1f044c389351e222624414897d191626145b3897f185a30ac8058ac31396281c2eaca7922d20dbc1df830919e63d9c5b482110196164c560874f0ba7076c35886bc8b2719b43c040e580aa00f4321813f04b215b44288ce10c421d9405487c1130e24d4788897d191625fc5e78c2b257e270c4ff8aa5153e039453a858b22d211f407a80ad0b262a8c336937f1dea455467580ab1441164e3a786a91fe223fa2bcc679113915b61ef8643151a11e401b803d0c42190c16780550eca02a43e0897d1916261c49a8f1115122624414897f185a30ac3c58a9308fe158c4da885115224c74336872d0d3e) (ReplayFast.packedGroup 6 0x92c18d8a4506d20ef407a81091c5629b48ef8dc715ba2bdc431872f185630b4a298cdb28aa1a82125ca97027304e4406420d81123a2405680808273192402a820d02721e2ca4f824b029e158c57b85d31b920fdc175810105e200f432982ed07be16146e084fb09aa0fc4385c055029e1c2c38a8af88e171f044c38c270e1616b452e8fcd14e61c5600493f727fe2d3a385c59d097a03d4081804119f62972352c5e50ad1194e02a878b1b920bc41fb814f0ac6527c04280890d2248348e8872d02f21ef450e830715262be43e1897f185a26244148c2b27f627ec5398a91077e4454a27464980aa083409c878b293e2a22323c2290699174e02a8139024a1e2ca4f8a8c8b270fc427d85d51db212ca2c2c71520090f7e3c587ff05e20f7c96b42ed810a326c040424b80aa04e437c8244827302240428055041a092c09c8413293e353c8618ea3121a0bb40a7859312fe26144c38585185a2d9c6138aa715c61bac2e984472076338410893188ba72b8ca4f8767082600f449f86c708f22ef407a8109246246422c9c7c1160e1f1457b9439207633822c2c089010a0154106824b0272104ca4f8d4f21863a8c48684bf0ece0bb40a78125059e00f44bf8985130e30b44aa8e0116ce309c49a85850b2619d437586c90d8e418c23c8bbd01ea3a240848435246246d46578ec30e221cd41428237111a224444188ed043a120428a851f19e626ec7a786608b2725546168aa5195e2b6481d8ce10d763cdc53f4585a5821c1ca26872d20761ada09cca9505da46b4106824b05da04e409dc6eb152504e64c28b6700aa02240a780850b0a372417a82eb152636d423c8bbd0b36524c0898139027609ba2c2c055011226145b3814f010a2a4c6da8479177a166ca4985d302250bb6125820d010a022402a90bb0f1e0bd415182e79d120a662478bbc8497083409280850112015401e8aaf158a2a7c125814f15862c1c375898516ce2d0c1198a8d08260b0c14c8a78858719d44ee424ba176104c546420d901a103c02a8eb10eca0e341678085011200f42ec82c30b0a0834911831b0ece353c179824b077620ac1b48c690fca0f9c1f2836b01ea471c04081e90f8a25fc4c2898718562f3c4aa8e0116ce309c97b87bd0212176c6d6866b25ce464425f8af727de1b248318237111a3e3444a82e71b8e4edc53342e79c0229f4a468fa506020b9a106c58500aa1764207876501122be43e2898516ce164c6e48a3505e60bb43238dad01020eb41f2875b0419191e2078dc90ece022402a8765146a3ac4042893f15ee1b1c23c91c88ba704e409d89ac8b2704945464585858601542ec8eb1081e04940428089158629fca1c8dc90f8a353c4c38c2715260c6c1b480f502124db21d6cb4f23890d2e24391c8858700f402a85d91d62103c3b28125059e02244e38a37155e2ad455b92c114ee2bf46e4836f23da1da451a82f312fe26144c38989185a2d9c61388290d8e4b1423c8bbd01ea0b0c0848a4514c20ef48ff81e11a1a450427283ad08650b0e3b491ed130a2d9c3638479010a4722158c0450ac907e63e0897f179e30148908ceb056a0ac46a94125824a203209fc5490f8225f4645905f12fe2f3c6028c2b148e2b8c56c8a7f06960902092c13f00aa0b0c0a781f9024a158e04280890f161a0c3a78e9b26d648fc96c8b78824b00f42c1813f024a0b0c05481f90d2a01540a782cf0ac62c1c375897f185a161425a8593042208b498c4593824a022402a844708ae24347408cce896b1524583897d1916417c4bf8bcf180a261c49a898516ce380437586750ed248146da8ba91d4a418c2ad858b22d212d22c2c03d0b0604fc092854901522c1c4be8c8b20be25fc5e78c05130a2d9c70086eb0d2a01540a782cf14662a9c33a8769168636d45d48ea5046611e42ad858b01ea2a24209949f010a00f41b4831f1d4613ec9b08c570b7212ca2b1c14f154a158c11694e527022a4a2b1ca13148e275c042808914fe530c5348a9306fa01144d6949e8957284c52389d7287229fc18483bf1ece50946798b690cd619ec33e82110196204c35c8b1f0e5a15043b687a885330c4c214949306d107e602a81f90f16527c51782cf007a160c09f8125058601540a780a915ee07e43c5949f05322a4c2a487c112fa322c82f897f179e26244148085095618bc3158a8915223bd43ff83f7059a0dac90a80451add12ae167803d0b0604fc09280a900aa1e2ca4f85490f8225f4645905f12fe2f3c6028987126a26147008c2b029e162c2c4916908f211fc548866d1dea12ac58f8bcb168a1d0c34f87b108ae14ec7c744ab83b2321c07c86670bca297429d8dd104220e0c0228bb716790b366028593163d0a663e0897f131220a44c3893512fa322c6168a93053228bc315862f0a921f044be8c8b20be25fc5e78c0514e62c7c3e0897f24b62a4214cc54920be3c442c48563151107e609f803d0b06049416180a915ee021404480550b7607e414c82cd152a527c6bc8d4f082610a6189836129360da2166c5490b062bdc3e0898516ce24fc4be8c8b1752417c4bf8bcf180a30ac167864305990a660928549007a160c09f82c301522bdc3e0898516ce24fc4be8c8b0b7601540fc8ba920be25fc5e78c051c0230ac16787691686418c21482990c5e01dc40f889111f21614551872f1aca))) (q (q (ReplayFast.packedGroup 6 0x12d2098c131151904e618087350f5504c6016813b027e00b401e813115160bac1f1831515fe00f441387c912fe26145b3897d19162a2c2a48989105238045e78695064e0e343e987e915261da433a8ea51752418c1ca8185027201c4265824b04d504e63e4897f179e26244148185130a38048318987126a156c09c81d9069504e67ee843106023d92098c13f064e00b401e835b05d600f4193835b127e0f8c18a81310a2204e457d8ba3226a2a4209cc7c112fe26145b38e01185624fc19381390ed22d0c5d18a911aa24d343d58d650602412209cc7c112fe2f3c60285bb07c60c543e98ad91aba04e410883f72272302c0c8816f254904c60928055026109164418608827f00b409d813e84831ffc29882410bca34e422b90bc84832d742ef9033048104fe0168af900aa1f144c28b6712fa04fc0808c8b054625fc5e786951c020e3409287e90262144412284ef14e61f144bf8bcf131220a40c289851c02418c2888c0516ce2a4c33a8ea50ba609ac39987350bb32f2c8668c631ee5174e3e2897f179e262441481850a2230142a48987126a25f464580710c5e07646438f691fba10c42f280fb06022d7486781e9179113be6028395a0c62a4c7528b4305be156c7b481b511890d2e58f826b0e663c72135d063180a1eac3d484ef179509160168769152509067f9816717f104fe01e802d15ee2a2c01e8af90f8a25f464582a30b76209c3e9812500aa04c4288824107ee04fc5488af90f8a2614700872f0f560bfc30f826a827f0b8c3b4813e84832a4409cc7c5131220a49fd897f179e0614615838d1aba1ce41a58d0900e218bc1208f6482631e540b8917e805b091409c802d158e0154092839502622a0a2b6d1230ad9148677a8bd70e7104c691e841502610e56554803d157204945278a1b13be090c2b18e9924ae530c5364247930e24d44be8c8b0c5e3da40d48666805b00b41238e0d04890bde045824302ca495c5c34247805a091409c8055024a148417b878d02cb090c854402d848a049402a802d06e60dbc0b28415048e04c661f81311c61091e2b18fc882cb0dac3ff878d272648f41ca8a5a805b00f4122813900aa04942dd87c512fe26144be8c2b179e380464585d3048e069420a87ff0ece17640b282a3005a19243e2898910524fec4be8c8b054606944bf89550c761bb48b98843195e2e0c2a0884505063e5231dc4150f8a25fc616863b247a29f231dc309077e0e5431d402d8f8a25f464582a3082a06940168649958a192491e8a808c93292c4ed94c314d60e561219256805b1f144be8c8b05461ffc3b3923d00590a8e01b803322a6281a016c7c5130a38044bf8c2d185600b44e58ac114f21bb41848f5f054500b61fc87c512fa322c4bf8955185a2f3c2a48c05072a290c53e8309077e530ca1283370cf619f40658817102637b442c80fd00590e563378395170505963e289851c0225fc4aa8a3714062adc55981650dda45cc1fc8caf10863d5c21c85411e71176654e92bf138627fc5198aa715461bb4397873910861eac2a0923d17964f2c53a45d38ac60912098c03d187e528c09892a1044221a404145638486497224ed3fb06120efc7b38b59282250945b480a305fe19ec33e8b2082cb1f144c4882912fe22ec4be89c714062abc55b8ab30dda3574108816514ee04c61898c3f04864c7c9c083770fe204c4812826682cb0c2489583bf1fd605945ac8b69109e3eea123c7c512fa436402d8e3117ba091a122c139048a01540929353093a0bde340800f00221bc417b449d8a421a043798b53215e12742ee45218d021bcc5a985dd02c22fe47609376893b05845fc4245848a2a5a1f8c62b2015091601e81391516091454a42ed8dda43da122c2ed007a0494122836b242a3a8454886ed0cde35743e0821112fe23641838347008a1be47e94245824a01549a9917f034a0bb419385bb048a1d9c54887c5130a38044bf89550dda1cbc6ae91731086418c17587ab0a820ab417f8ded103e221447c821b108a07b4386420d80aa08321a5c7c5131220a46ae8d0912fe30ac376872f22ee1ce49fd897d191626147008bcf0a9206141798b450ede148458f42ed807a01549a9812515f21f144be8a8b048a1d9c12381a514e62be46b487c512fe30b45d78989105226147008c2b1ebe0bb46838a9506960f7e3768a908697261470082eb15220bce397884322ca1eaa176ca910dda0bac1518a9485d700dc0198cb5140d0a8e39788430e761eac16a9012848f48ec0078013002246143dc8fc90a92091c4944245824a01543ff8417041b1be47684139824a083420881390ff2480a09cc20d0822049409c820d08220912125c7330e6a2302122c12500aa00f437c91f30236123436a859318ed083602a820d0d021272106c0550ffe00f4092813902da178c25486f90b2504e63c68c08824b015401e8125003604e437a82448273022401e812500361e3c02a90bb05ea02141d482a32152200497082eb08260fdc4a8814d0dea1b8454486f515324c1c8dd8a72824b203409c82ed155201540928ac7007a2ae404280890496527c209878b1a9e430c751820d089e2ef407a810914da48c45418309077e30e466242f1802e0d2a176c13900aa0494563803d1572293c50d808501121d94758840f146a17645758ae50ffe2a0c33a8d4f05e6) (ReplayFast.packedGroup 6 0x30245a784d502da177a07fc0ff16e905be01682410f1204940b7841122fd05be02a812502de45fa120c05502e200b40c7812522fd063e26d8b2b1b321f8414a872682df04dc0b68e6d00fe2d744b68e2f01fd05260ac83a0827f03645024131882a499c007894880bf030c502402d901a00b40928055007a04c402f80a924460c6c09f85310292092c57b414980be00f40928131005a02a402a9223292e10340b78a83027e14c43b3831b157216ec125840d15ca2bac5638a4f1436277c56e829f0e5e0bfc9a687ab120e219c45789671a16361c5368b4306fa08cc41540f186ee528c5e4822104764e04812826881671e54911405f826200b401e812500aa16ec0a4814f00be2abc56292bd15862a7c58382c30dd625fc4c2897d14f230ac4aa8e0116ce2d0c0788511072a02ca09ad123108d02ce3758ac5027219d450389cb15824a7c3978d5d08ba359487980b281e31e54a4e923a80bf00f40168131029203c402a8125029e0904288818f00be2a9c09a8395026200f402a802d0292053c0788125048214440c7805f154e04d41898b07130a2d9c4bf8bcf0dd60bac2a48087127e2b6c6bc8ef5048a0fdc12c86c90466091c1b5921305e701149194247960e26145b386eb1d4a15244bf8bcf1dea292c6028989105238040c281f9179610c4631842b1a92356c1de80c325b507e62a4897f179e3bd46028987126a25f46458c2b184218bc4f68c87048e3da40fc832901f635945a0425994962c1c288877506960dac9098045294640845e442458ffe33dc214413594962c1c4bf8bcf180a2624414898516ce30b461586eb05d62a0498c836f077e09647fb8f67042204d42238457229217e432d90d4826b24fc265864280bf16ec2888b0712fe2f3c602898516ce2554615897d0dd60bac2a48055029e19d43b48db516863a9423c82330166017c1ca803d154652946bc8d151086084422b853b27024c7c5ee84b307d604d4076405f8b7614442a486eb05d62c1c4be897f12aa2f3c60286750ed226145b38b431d4a02cc02f8a748167091444e405f8b7600f42888b07130a2d9c3758b4304661da47528e010272418c33a897f179e30144c4882905d6152402a836f240a3fdc02f835b01660fdc179826b0e661762179c97d191618bc7b480f501f20d941be8a5e816715249028b07130a2d9c3758b4304661da44bf8bcf180a261c49a897d191614442dd82f306d203d4059435b8f760c7418f8fe685e718bc6438f690bca03d4950938e80bf1bac700876902722a8c39782f3269a18bc02f418f807a00b4098814901e201540a786eb031e0c9c1ca835a848b0c441878813000e223447c8d03050608da120c7950ffe10549679267230a43640079045007e24a42a48b070cea48144bf88d91f920c1c25d894906f216e2078c055029e0494552824101e22bdc1228a7f072b08b4a729380848b284c01e8ab5148e275c1b7830929860b74534866b06fa01147f890211fcd03c6288803d156a15245718aa51426291c4eb814f0b761f044bf898512fa26245e78e01191620a41228a7f01e20e541f8849d027213bc25587ff07ee06145a2881d11d221542ad826b1796447a2adc7c112fa322c2a4862f1ed2402c07d80f90906035421b800a89df17945a787e1192e333a255c5310bb512763b3876f0ffe0fdc1a543f186260dac8ca94a3045a40cc6c0928086972624414897f179e0d2c1664395862613942fc80091ab6030c9a0434b931220a40ec8ced048d03c64aa8c2b15c615245098a4713ae2b647928d1506220c3c22e8813000e205c47488f9090603c4805876f0c5e37b2122c8bb185a2b8c50989d7064e0dbc184849d1e4a0fe425542418f2a527438f4149826200b40928055007a488c206831b0ece525c0b7814914f22abc5628ac323da1bac4c2898716ce309c962823310560da407a8dc706fa298a0a4c03d005a04c4092840d00aa488ca4b816f072a1d9c3758b07130a2d9c7528e0120c61e5428885310636052455b8a8106de0d2c1258b0712fe2f3c7fb8549142e276c4c28b6718561bac49f8adb26fe3bd449390cc829300f40168131024a103402a9223292e05bc1ca87670dd62c1c4c28b6712fa322c4bf8bcf0f2a1444298831b071a16ec5a1823310560da41b580f5104e05242a4834b1ed202cc12086eb160e26145b3867527de2d0c700906312fe30aca468a7d269a35941228b1e81671bac583898516ce19d49f78e0102723a94831897f179e26247fb826b0e664334675886d0165052601e8b07130a015453b814904971ef412585e282932d9c700814915661cbc9a64395824a015491187950a2214c43b3840d007a2ad4571943914fe1f141a5839512fe2f3c1f8416f87c6468c605816702de10a46728205096b0aec15043f1807a2ad41208af6872b1f144bf8bcf1fee25f464589851c0230842a48a13148e275c09c826b05e61ccc5a288391796216447087af06523dcc66c8ccf01fa20547cd43298cb20ca2120c6ff04810d2e3e28987126a321c2f28b2a826304c454b424b82de40ca0adc3cf085504fe3ca81711d3102ce7fb815b016504c60988a94827711fc1f84131805a00f42dd8131151a2a2c09d85490f820bac4bf898512fa30ac5e7895516ce322c6028a930ed219d47528ba915122364188830f102e23d40788d030506)) (q (ReplayFast.packedGroup 6 0x1f044bf8985130e2f3c6168b67184e09a424382bb24e20b0c1b482330d9e0b9e69b8ad8859b0964054805515ee00f40168dc9024a05bc0fc82cd237a2f9c26e80f5020e0b0c96e8987184e0b4e6238a8a859b096457b802d1b921d9c23c829e85874cb450e871b2762386a15dc107222d0a7e54982470cda2a4214cc713200909a655a8c551565096602a8125005a02a40fc928503960a62123cbc30f8102a60168055024a07e40ee80a9101907760e581c703ba2ef2054c055024a00b40fc8dc90f2a02a492986d9177a393c8619254815304940168dc900aa1e5405482e7024a00b46e480550f2a1d9c05481f9092a46f45f384bf26c2041c0e285dd1dfa2d3c281897f12aa091654a8caf152107e60078b8082df36643ab829507ca0fd459f816f1c2e386a054c02d024a015401e8a3502de02a45c0816d089a00644a8416f88224b8c0098e1a815300b409280551b921e54054816d0bc612a45f3811100aa04940168dc90f2a02a40b685dd0fc228d42d785e326c225441d687e5076e0aec35e827309522f9c08380f5097e00f460587671dfa04044bf898712aa309c8c8870d0e5e0416a53948c815338c45c38bbc805b00f4016816f020a02a43c1868903f2136c4bc872b1462123437141f9805a05bc02a803d020a02a4092807d152d06b60618e7282e30f2c301918c820b2034016810502e21a0c3a78ea882e30154092802d02de041412387890ffe385401e8171029e2bdc12281ad153e2b0453c8ac30cda27720d6c03d05d6015409282470a22096402a81250a221e2426d87ff07ee091c3e0897f179e262441481ad180a22ec616814f1c2a021c2dd8269145629f46ea81f906d60dcc52d804524660d7c91285e283f315244bf8bcf1dea30144c48829130e24d44c28b670f121ffc1fb8511030a07e43a18341165a027c2f28d39190e117486641f98a9225fc5e78ef5131220a44c28b6718564d348f8834b059a11740fc8db884d30dbc1848ff7077e33cc7b394111a0e4fec5b482ff01963dd458f81ed10de05641cd41ad980a15245238ad9287229fc77a81851ece06b212cc7c112fe2f3c602854912fa322c4c28b6718560bac5198aa5154629d477a836f26fe3fdc6758eb7213a0c348678b410eea3a92123c78909b61ffc70a8a192552021c1238585165a178c39387e5259627641a6424789b61e2404389790e563fc45a789d925da4ada122ca9d15ee1f044c4882907ee29dc1228119282208441be82fd1aa905c601681050f12015426d8689200d046653b8feb14c10416016805502de049408c8a9f02e201f40a78ac3160e25fc61681050d0626d40ed8f3714f1041601e8119155e00b402a812502e201f45618b07130e309c4c28b670dd648ec20a87ff0ece05bc0a78a9f158236e4119824724e20da41b080f5020a298c6e3837714f1091e560866d007a2abc3478ce113ba29e20b8ca8d023300b402a816f024a05c403e814f02321a0c4da81db0422091c375807d0d0626d40a781db04221d3c35b84670f8225fc6168f5904460962123caa5287229fc90387c4848b2a7455a93df14ed0466016816f02e209143fc8118835b2f2ca084119805a0154092817100fa2bdc3e0897f179e046460282eb185a05bc1228767029e091c0d6849904d20a7c7f4825884d3049402a803d001e004482282418baa3a8a0d6c7c112fa322c4c28b670a9225fc6168bcf00fa06b434782410bca2d3c23c8d5b054a33842c686c7014219b46ea8aa3101e33ca123c055024a01f4552871f15b2091c134829f8d221c6c2c29297292a2d3a134c25919c22a945238a7f0b0e530c1be8a6884b33fc403f4247948e06b434785e51a72338453f89e119e5046601e802d00aa04940b8807d15ee1f044c48829130e309c4c28b671c0225fc45d8c2d02de09143b3814f21b22ad455984151b723c247ab82330d8e11e408c927106d20d8407a810506d616e453090b11af9046601e8a9d146e271c0d684dd0d1e108c2f28b4f0fc2178c394836706d20a94670814d04e627644b8836b060e29dc08c83bf14c20e6c2658cff212235d2122c055024a01f40a7803d0ffe286496784150932003c7518245208a175203ed2850f061a2420a807c82e300b402a816f007a05c43c1814f048e1a0c3a789b503b61adc57c845708e21f144bf8bcf0d3a2a2a123c02d00aa05c43c18af7024a05bc08082eb0f8225f4645898516ce053c3b38a2f15262a248bf8a91027636e40d2866d04661b1c23c824707f24d3411a82d304b20dac179921484b3262441494110e8615244bf8bcf1dea19b44c28b671d4a25f4645813b180a380461585b5030a318c86690cb1f0e356a123c055005a152412081a5145e0bac6f6888f007a08dc2c981e9276201fa120c1ad13061794704417182de00b409280550bae28640b8814f09320904122c6831acd090601e816f00aa0494864814f0b26178a0b8c16f005a049434481710e9e359c358947882e300b434481010a9201542eb812502de105c50c83f715122a4437687c112fe25f44c48bcf191620a477a86f90dba1b6c23c900b0c5605c457c823d279105c651789bf13f606940c28bcb28224cb453940ff831e3a6409b841101fe05c20b7c80d005a049402a824102dd063e3c4818e81ff05b473680ff00fe1c746344241881a0c6c8a18e95252a) (ReplayFast.packedGroup 6 0xf2e3a08d9686af08bc033432386460d5a1d6c21106790d6e2f690e2855b2e443d58d65055a29521a5cab30bce2b321a0ce8515aa179c55d43298d121bdc8e942fd9bb63002179c77b0ad50b9e88e84e085a7073414f42cd8912119c25b42c980ce2fe472942c395762b2456a85e7193d0af63748d2f1782314a14fc651005a195a14ccae516862baa134c29104d215a2148c54b0a922afa120c5e70c460902134ce850bce2b5212ccc1d159509163408df2848325fc4be8987179e322c49a8d391ae2198422b89c4841b0dfc54d42019b3e485c2d5801b157a2b2c76b8ad683a3074407a8a87155a0efc1848a7100362af454d8c3107ee090c1b341d1950e2ab41df8a7106da0784184926d150e2ab418483bf03a22af40eec5b1205107465388c39181d065e18a8349233203a41648066831f1eec8d8416f8fee1fe40e8416b8b36167c325864d017a00ec718878b13f1053e30586271541049633d88d8820b19bc3978c671ac503fe016880a81e338c402d819681671e2ca4f40a98de642ba03ed37b04390156009800f002224a201ec681250500b601e8055024a00b400d80b30f0603c479180ff00fa2c8c05440ff807a123400d40a9807a00b400d80b30f0603c41d48055250a286409284170d121bbc36e83f701523d8c11e807f217237e423b948f14621c943968a8b0a922a6415e8e35132a446c54440f1807a00b41d4812500aa006c05992850f0602a407884170d121bd436e90a708ee329c518872481e31a2403e84db1d4e520c4c940b380aa00b401e801b01520ea405986ef0d02412c3de85db0bc63bc401e802d003602a405986ef20961a0402a85db0bc611dc3b181612996019a059c03d005a006c02a8b2301e21fe4054802d016600f41d4801b00aa041407f8937151504160438105029e3a2478f8950829f1bd434591d2820b497c93840ff805a015401e80a91bea03c405980870752006c07f895102d601fc94c831725c23d8c54c92d31c6a3a8415e40ff8ece12243458455097e27944cb8959048903c6016803d00360834059c0b3005a00f41d4801b024a1fe420b86f5046247ca059c02d007a0ea400d812500aa1ffc3c68b87001e004482286f5048102a6400802d901a02cc01680f10152136c08240a981e202cc054802d024a015474c8a97022201f420a8bbd0b3a053c6e4829901fe1a0c24d86b681ff10546e4876702222ef423c8ae5155200f455c8add15ee19b415d848714da49c416190f506c62a0c119836b077e03441848b950d9503c605480b3155200f455c802d024a015407f91c11b920fdc0b78201029e122c5de9251021229b47e680f11505046645d8b5881ff02a4016812500aa3a640ee8dc90f2a046408886d9177a393c92c8ff4816702a4016812500aa0464406840d244600f455c8a4f143603fc57580b30f1a14c429a8ae50bb6178c5de85e5169e03d4084818f14da530456e8af7228a1cbc3568a8281670c6c9118e990166092e36c90f4823302a454b410182da2542054c80d015200b402a81010232063c8e0824b09b61a0c803424b80aa00b405481010232063c7f28087024a092c6589251099a135ca04424b805a122c0544201810e125c6f284cd1961063e911831b0a62092a08cc0a9005a015408c816fa38238546e44119820202a40168055010e00f46d68119177a166c07a82f10b5a47244d78a2902dd046629a852d21be3722080c0a9005a015408084db031e041624591bc820300f4054802d00aa021c092810115ee24fc10082592382053c6e483f704d212fc2968bbd24a203d408487c101e225fc4c3898912aa309c41491b523224b0c08c87691c3e32bc08242699af23a8a12cc0550402040449f80a9005a2bdc01e85110b0604942dd840d24461d9c29885350bb62ef492885e5169e18443f280f502120a940768a451c5645143e08273052225fc4c289870d262f3c61689551c02309c21a919120c609641738247090223a446d8d0284b3261c613898516ce271c55a8ab314c209a453b93f5090234349264201815200b402a8087024a08048e084171b91080608080a9010e00b402a946e820302a40168125212a125c3c68bbd020249441af9276820300b402a80a9092e2ef407a803d010e4d4c0808113145246940b7cefd16ba261c5a7860f184e4e741694101892e16b42cd40a9901a02a402a8125005a07e40b78259029e08040e590b9177a16745a7849b24320154016812503f2080412c81cb177a11e420a8af702021d9c14f4101805a015409281f90402072c2ce80a902de286412c8bbd0576105477e898516ce2bdc25290b9169e1d5c23c814f1ed60934166932d0cd6040436382f2820300b402a812503f208040e5859d015205bc50c8259177a0aec20a8efd130e24d485c85e5034a485461392e7169e1d5c7b58e1b049a04040e3814f07ee11e425282cd265a2a24179866b130a2d9c57b86cd281a0b849f785e30e422624414849b0942183c3b9870b163e0bf45488a5d27ea15b2179c055024a00b40fc8201082a096454942cd871648ca080c02d00aa04940fc8201082a0402100c055024a00b4054816f04b2053c0fc8dc905320b3434181db136a1adc3de82bb08ce11c4100927128ea386c94d8611021a2532166c02d1b921d9c02a80a904b204940fc803d15ee0b340888bbd08f2)))) (q (q (q (ReplayFast.packedGroup 6 0xdf48bf438b83f2175492280130022003c7f5864281e30044009800f01e225bc01f8e31173e48ea1b3c2c5060901be2ea9245002600440078645003a023474c836f0c061f044c4882912fe30b40fc83bd066e10b4061806f1d6645aa037c1d30026004400780f112de38c403740558022003c00980f112de392402a8fc904520fa49c0917e80ab0044009800f01e225bc724808d1d32180c3e08989105225fc45d8c2d03f21f943f080551f1223fa02ac7e50baa49140098011001e0074193802d01e225bc30984df0c2a05cc724808d1d32275434a8a410072016c9d28c49077201542e982ed0c220e2a078c5d5248a00b452085e70baa49140168a410a96023474c81f90026004400780391c6225ac60488ff01e20dbc00e83bf1a363d443e2916b018626241be8829241605020fcc5d5248a00b4520808d1d32004c008800f06ce364c2ef897f17e207e44b785f11812500a0fcc08d1d320d9c6c985d5248a182491d802d0022004c007803f1c6232b44f781f922d618846ba43678baa4914604808d07ee17549228e991c62004c008805b001e23fc8bf836701e20da41be801d077e18ea304c6090c8b467c7e446098baa49140088013001e1824321cc0911fd18262ea924500260044007801d011a3a64304896107ee38c402d917f077e0d9c1b4837d0c77275494946098baa49140168a410aa20fdc0468e9900260044007802f1c62016c2ef897f17e230b431d88ff22fe0f1488d836717ba03c41b5837d1eb200748b582b311b20314304880f0e3d18ee2ea8c09248917560468e990bbe25f45e287e90baa4e0c0098011001e38c402d87ef12d6464c68845d58026004400786210c5a175230fc5e70a962f52308c0110026003c01f8e310aa2152c91d8cad12dd182633580110026003c01f805b139a1b7c02a86f30cde2452301c08d1d320044009800f007e016c37286ed0dd61ee438f81d58d021b7a08cc15303aa0fec31c80f9023221222f1c05d0c6e3cba046c08d0022003c009803f007220046c9933f011a00b40098011001e27bc2f1923b1482188c2a88e3100b616dc2d8916b12de377c301408d8022003c00992450c121c7c3b885e3248a003c00880130c121c7c91d862d011a1fac37389a30f7238d4308917e8c131bd45bd408d8bc648ec922862d0d821fac4d188ab011a361c304408d8bc648ec0088013001e00fc01c87b30a9215444b788fd0b6212ec37d89152522023488746098bc648ec752862d0022003c0098e3100b61fac4d189a11c6a32342c5860912d62e6c7e48f0721e223fa308ce3100b62e6c7e480110026003c01f80390df6335425d916b0b6225bc00d8f2d148118262f1923b0022004c007803f007223240178e3100b619b433c87b90df612ec2db85b122d625bc465860392d62e6c7e445e38bc61f2c0088013001e180c01c8d308c071f3c2f1c0112569177e0098011001e1f142ecc36f01e225aa2ebc22b1c91154e030829523a104962a981248bab386c91d45d392e625c413345b598b2331a2ccc599039a44ea2d7c6271bbd165606785688b271bdc1898c3f2492474a2c6c3851b211616284834d264215d430c456d870a3aea2adcde10f81146e261877d0e0d13be51f802d14ad135e00180a3243a420428d84c8899b18b43118a9b005a2a3a257ca9315361dc46f544ab8d12375a254c3c3095d128647d890e893f03d461f449d8d1a383c14b808323e511de56485eb157d115665185dd0bc2165429782d2888f18b464844179efe00b4148c41705222aba214d32f1511106e18991d2882f0a4472d43f19b1a298a191c3c50fb506f65e9812e833306640de81e28393189c5474113901203ae2d388010e021f44872837f07e203aa086c4551cc903ae07584730e02462472487e11a0103ae2d387010fa20dfc5e690e5100203ac8c4857d221e49943098e4901863f6c00a8017016a02e49ae8b8f0f7a11e489986210d264e9408940eb8e0243942d38bcd0fa20dfc400846508de03ac5cf8b8f08f2122c08686550836072420b8323088d105e5cf848b10022e3c23c810d0caa02143cc81c9083611bc89984650b4e105c0618429064747fc19183b488532e3c3108b9f08f2044a20bc57b26262d5a086c62108de20042d3902907ea19140618fdb1ea60434089ca9b26e2268c6c38417265e2a4c0898dbf14f9105e55189751549044e2149371134622b46b48416821b1f7c8ff93f11a5a107a075c5a70e021f441bf8bcd21ca03ac814860b1ff607348d240eb8e0243942d38bcd0fa20dfc23281132132127c07580610c2a2dbc5249167135e4694042830524420432223ca9b029f416c22a943c821b18543f387bd0d223932075c46f022642648998479212628a4232880100ce03ac524810d017a003c23b87e51a5a1062075ca291002169c76780eb0af61f943f0935b088e24fc54d905b029d11de84c84792126200400a8a49021a02f400787e121661ef454d866b0d263b8c3b3814f95262a44373814e822720042d38621039a469408986550af602243f2841f16622a6c9b88455935220a4226ca7314ba3fb45444447864230620a7c14f1346361c3638a92829f1fac6fb814e885329c45348a6714be4cbc6df4423a6c6019a20bc36d1e790fd6814860b1fc10fc68bd8bad1c4e02d408690290caa3b6c29b82552459) (ReplayFast.packedGroup 6 0xf841a1857b0a1215f20e8c1d1157a485c54d41d1841a15741c38499003603cc70981d0893315746c88417070e3b9424c4387870e4c9c55e4387870a364401c855d0e263b941c380ee8e270e146c88acb0a921574380875d00362ba456b85e71ec629c454d81e1072a198c57089310dce38d43908566893315743b1801b1ec61c4a0a3c5b7008a1c040a38e71002e3284043849909751c4e56b85e70aba1c4a3b1c55d1c261d7499485e715ae03cc0e8475d80720e1e54d82f9870e1c041898c3f247a090c3f881cb0452107483082f923851d4e5948ca28e4319b4400871f041a38d42a5856908ba00943908a23113e029440b90a3061e2a1c01c8aac8e4338d42a5855d0ad2030c52b845f004a22ac2dd87210b6e2a6c538871325f2033c108891110711c866cf8a9a8e3f19b422e845f004a361c2a58c4d0ee225d444f93ef0fd607d44d089a511ae255470090810b92418c0578519102e225c47a84c90e5e372c5c18cc317190ab6373937f0e860ab238cc5ab1b3e29ca30bcf630c01016e53281e10cc624c44968865178a371c38c87ef01ea0c6c63e401d8752179430b8039003a016c38f88010ea21c843a9475b8a9616ac6cf93f28ea716ac6cf87188ea3368c54d47218b56367c0e4471f9246007202dc01d0b56367c545401d8752185c3f288010072179477282911ec64ca438f805b156229840f0801d1515016e772871500b61c6e6ef8a6280b70e3439089a31342269c71a8c8d11ae24d46028fa7279634e415185892102172480e84f300b6346438d8ca51e4d1c86881915b07ee377c38c837f1d6a1dc4534471f8522296c53d81e114e60076331831b0039107e1dc83b3038e107a015cc3d00551c763b891028e3745bc4d189a1134e38d464688d7126a34e47d3901d210217244d98513990e19840ab851311e51c665478a7314ba152c6ef471798562f3c811471594f6377c532471395ae152c994440f8822103c00740df81be01fa385ca1500fd1b5614e94288d6317ac356d0731cdd1a7633b8f3e84c311cc13046578912194e23284b28b33167c2cc859a8ca329c43b58a6a8c93304489d464594e229942f18a628c871bb456646098d12140489986088c7b1b6c12986e28c77179c5474611891e168a1c5c7bb062e0c6498240838aa20e2a040cacd1aba2b4203fc07f0106020400746098e261b6a0b0c1610bc1180e55c85f115a517fe247936524f1177e0168abe8bab192c326848f0756003a2e9c6ed156514a61bc8f32890b456c5d3805c871718dc647915a8463104c20a8231001d0d9e1c180450dfe08b495c82270aca32cc18c84670909070e0228f43021235fc0e18ca0857300b415c87250e4645c40329132857300b43a88753226645c439542018c9a192c00741d595221b9c54940dd86fe2a5205ac79d0865015620a800e80730f8c18a8039071601541b383f7040203c401c801510023d8c18a83e30ba6030ca6080dd016a0ee469682b90baa019c5978b3909fe14143de866b0e3a0754294841f1d2e3e2a294c3e31ec6200401c80f1040201541b383f70ba6030c05a801529820ae406e8b2f16720c541dc85d500ce13fc28287bd0cd61c740ea81f986f636420eac6c11dca193c148852903aa18f45cd8d8b046614e423c81f90b12244c5b386d10f3e1b3215cc31507c60ee415c80610ba90806100831500721ef4078801510023d8c1f180eb0ba6030ca6080dd0772175415c8b2f0d122ce45348ae9156a2b3c2f281e10a96189c87645d998f215a22eac065057e186459c45d3862a0f8c4e0420181e200e44008f63062a0f8c100836707ee0e2c294cacb157e3b9455785e707e23034496450b86f60d22100c80101e23b9401c8f63062a0f8c1b383f704022b5c538855103c2142c55e85e70cc62a6c498837b1c6a52f2285c0e106920dec54d40f18072005c00a880101e603c45ae91bf27ba17fc7a9436780720c541f18c0b016e2702100cee5013e0c541c6850b04020dec1a4836719bd08061488201151d142e18a838b81c227021b3c291071a08045678a8f06be30fa100d15b134626844d38c8d11ae24d42c4858b01ea016c55a8c3f1515016e8b485e71dae321c2e585c90a2a055c21f852910e100e67b1831507c6016c59c803900aa0e141a480ed298239341dc87170f7907e677281f906ce2af456b82010bce45b21b3c77121421fcc5598acd134e24d476b41f99596428456041d595362a2c54785e70f9a456a01cd2df00b62ce418a83e30b6200e403380e9138100e6285910f0071065e2d8910e80b73d8c18a83e300b64b7c724405b80b603b44e040f18c1603ca02dc19f1381015618a83e3075d00fe5588d5b157d00e618a83e3070a47649b18349032e038407487551d2605cc04281c70542468a017cedb09750076497892d11ae2f1460a40139cf22aca008c4f30acd003e0088013001e00fc02d80390f7201bc38f864503f201542ea924500260044007801d011a3a643e28989105225fc6168d0711760c9c0168a41005e03c42a88c0911fe3d641df8b5911b20cdc051880e80df1bcc0ea4055811a3a640098011001e176201cc5d5248a00b452080391b26023474c85df12fe2fc473780390e7e364a01cc08d1d321a540088013001e00e402d86030f82262441480550c8a0c9c03787e71f020d9c133838b22d6)) (q (ReplayFast.packedGroup 6 0x122c2d685a0835f179c52c40b780ae1d3c40640b38112021414f80b280af1cb43a780b706660eb43818057068206bc55d8ab1155e1f543118999126a458c6c68a60835f0d040d782070faa265471a916305221e3c66b8a630f1e335c3118a64840f2b543118ac8835f0d040d787d5150a2b248b194b4835f0d0414889951c6a06bc5429163049906be1a082070522266449a86610a8233544ca8e350ace266449a84f30cc615a44c788bf191a1c541f886ad0b96457c7d9901d209e13240d780fd10be23e2103c999126a0d048b182070c2d015e3a783b100ae0d621d8c5ab1b3e2a621acc74f016e0eb41a086fd21ca0ccc39683b114e6081e1ac89951c6a37fc3eb820687632a2c1d6c6fd09310e2e3f58ec526050d662c08e6f14f50d3e9448aae868b0784537433386660c4c3418385045a1592190cabb15622a745f78a60863337e438541bf8f0e06fa05bc74f016d0b9e3c9858700fd0a5e2a48c990f89078e8c98bf683bb1f9c35f83bd075906fe007878506b1065e2f2943a8317030c87e41838306062c331415d81ce4c6a086d0191345040e2e585c902fa10e459d40f3820648ba078c8dd11ca224c4208b4100a62e3431485591fc503be07381be81db077c33340bf899a2a3205dc05b016f00b4404405b81e202dc5a78f630176016c1f48229070a4abc1a78319246902ee05b80f100361bbc05d405b81e2006c01680f30dee0c8402d83071ad2474c1bf81e31ca2328c6d192cd05a6524a02dc0b71ec600b407880f328d2183c05f8aa714662a7452f89c313fe29d4703805b134634ec54f40bf816e3d8c01680f101e6183c1fe805b28d23ca4a478549021a26844d488d9105219bc0858feb14d5016e00d86f700b62c8c24785ab1972190499a40bb8d022d4a05bcf6301e2006c360802d01e603b400b809f01de02fc1c580bb08520e140e88d9102ba053405b8197077a27020aec02d01e203cc00d80ed01de02fc00b838b017607442f084bf02ba2a420cbc10d134222ec0cb8a89073e2e8c54889bf152a0c3c5b983b0832f2a2c2238a8c82bb10a40ae8296821b44249a740bb805a03cc1bd810d01761bdc22a8bcc821b00b46008b9b2172319205fc0ed01e2006c01680f3021a17842ed80bf01761ef40ee802d0dea2e640cb8e3d1c6636720eec66b0c4203c400d802d01e62e642148d691536523c73289a3283e227a086c02d01e203cc07680170036077475584e10a5e14b42ee80bb0b461bdc370824302190a5e1d88a94821b03c401680f30852523c54d862d021907762808ec081df03b4078801b005a03cc3408ff11bf21ef405f85e10bba03bc7a980630e2503b6078801b03ba078c07680f100361bbc29b8fdf0bb6304414f41dd81da077472687e7032617820eec0f10036078c07681dc83c71a2c346807e83bb03c401680f327361ef20cbc02d144a176a076c0f1003600b407981dd0fce078c0cb806309a238fc076807f07160e1458541e381e2441a0eec0f1003600b428086f7032f065c9b4849d05cd065e29887971d56021414b911081e303c40cb4167833a0b1c1a283ec81e303c495881dc81e316c430580f10aee40a4945816702da3f6c0f18e71205203c4305857725163f6c0998c40864300b40e842ef9d0a145a12dd44514e509365378cd71575081e6638205932a38d49f941c98f121e2c007414f90422ada017c6fd21ca00bc02dc019002e36442d5848706fe166c2cf81cd13cd00be6d1805b0a6e1bf43a887e91b22093c017841905ea4d541908687040a325420f402f80b636441278da30dfa00bc3438205040e053c68b86b8805f016c6c882550dfa368c87285ab005e122c07585370036093403f81c9010a0bbc9468655298d016e6d1805b0391053e29b858d0dfa439411181db029d072629b858d01d6006c37e90e51b2216ac0a786830e9e076c35b825b26ea11c4899802e829f053c419405b81d614dc37e90e5104e1a1c341807f0392016c54541c9821e43c202dc0eb003600e441688010e3220dc3ad8ad700b618849f081c880b72b5c567876914ca03441b681e1147e282c4e7906700b6268c4d289a7135217e42fe88651c0224d4414812f0f4e010c09c90408eb703ac2f3875a906f2004075801b12022f1441b8a6514e239a45344837921621ac075801b106e371c07a90f1151d20de2a585e70b5e1d464008750906720040e8482d94d62b44540854b0bce377c313880115dd209e9dc8dad00fd20865358ad11e5a2a0229bc681091e14dc791481595422a7452f8f2d14e91fce26191fc82634b3c09847f18c4e2ac23efcacf0a962ad23ebca610a9629923e6ca8d0aa22a3a2ccc3fd15410306060807e81df03bc2f085dd0a5e1384345894e889b113454d410b9f4629f201dc10b007514de2d586f5091e2c8c29b85988f73121c2d68b128f3f0fe41fd83c124711e66452895a8c631b94318478f94f23bbc316802d150d1e0677d8d3a8ef71a041c2822d015209c4162877a8efb038c7e1477b845a43aa017c02f0b351d96340822d01522fe43f193ce862f0c5c18c807e8ec7038c1bc83488b0b16143f3475d88f2022a390c62719050d5e1ab83468acb1bf42b28eb9095a1aea389c6ef1df114ce29981cd001d1426357857e893316c4807445b8dce1dcc9fc87a8870f204c22d8b44868716243118a8e841b) (ReplayFast.packedGroup 6 0x2d454a836b0e25083638085930f2e00b440a87690eea24c4646892f17e22b448fd87d10f42380c3ea87470e8a235c71a8a4b13b61dcc1c686af158a08343eb854b18ea44c42b38e5919d618a443688f10b9210e426b46af862a00b45688a9522be0dec2068f188647164c3cb802d102a2b8c56787311ec629a435781e11586188c2a88663152624bc5f888d706461e843ed85cb154a380c1de814d081a305a357c7690b1a1c048728a690b261e5c01686af159d20865f88d1e902b3b242f58769159d1e8666393311d911abe2f587a10d5e380c0f0898d0cc616ac2478e608d5f17ac3d086af1bcd1e865408cc70d5f0db44cc899b126a20a43b383d303c2493c21983f70f421ffc3108664841b0c545f685a70f7a083435747fd8a964172357c5a7045e15f4357834c8a47427c5d385228ca31a2c346807e8b27313c3b58593242e2a522c9c76b20b6164c1c08a948b27016c3fe92370a961dac82d87e90ca2352431385e70cc6377c4968f9f178a00e454a8593269d1ff63b58ad085e730ac5e782f30d451f5e8d38ab48fa32b643b48ada8f2f3d84574478795ce1da457647518df232fa38fc14d0b9d097e01690548003035c000825e8e171c746c48c4c8d4f13242e44585a326165a285c3130a1515d637183690f1a0152112ce4907d20892117c6870e15089630a8e4917f208bc112834d0f760c5c23686bc844b3924117861517f215d41124509862a1424724860b0fc208bc2c2834d044b1af4112870a8a130c5459c8bf90eb203a43fe85090f79194e3118fc722bd19263a18b348a7b18942f4853d0cc103363df8efd01fe0efc57c838d1ad225fc4c38989185a24d44148baf19e60cdc4fd874b151e29740668eb31ece07841fc843319f2404c33386690c4a17a45e546419dfa2a5a31cd1930f7906460c880148b5f1dd443d45a194ca0344558459f8dee312a24ac5510c7203e42c543938402424c15d800e81df0e0c0774391890e194a170c6cd05c21b1a15ac379217d06a61c190be8307188c2f5897f12fa261c5f88c8b126a1f6415a88d70aa2162c0c18663281a23642e581a9015633ac1c9926e86bf3534087835f0d161b8a0b9c5510bd60e442c4410786fa05ca079c59f0b36041c079864882e704243a98ca3092a038200ac173038a00520b9d38d038a05ca2b6c7730f3630ec81c441b99d60f2c10c86a68297029c81f410397e22c9a015c1030dea1d440a5802b15563a2c3ea8999126a106c550856d0c821f4220dc02d101200ae38f81030dea1d442b687d1083616ac4008689153e2ab4320802b154d15b61bf8a888837168454e854b0b76040c544838114be1bd43e885ab10023b9420d43818702384a20dc1030dea2a242d08a9d0ea2377c20d8a7482972a242d08a9d0ea2040c3408cd514be052c4008aad0f0e29d42b68aa10a9616ba2b6c56d0297040c37a8a89189e2ab40168aa11556335452f85a1153a052c6368a7505df0344177414b82061bd46278aad005a2a8455586810b422a743a885ab0c822a7c0a5892e8f2716ac6ce47878dde37123c2c6810dde16c48b0476386264cdc3de868b00fd04560e581148eb7287403f47518ea2168454e47518aba179c9c5871f9542040c02d8a890c1f05dc194456d8206016c8928a8901c20ca2081c5a1153a006c55085e70c1e1bec2d0801b15422a7434a8f6314be078430b8aad0ada24c44978e3517e2205438f85ab153e188c40081028e3f16847b1801b0ada24c471a8c1b102915b62d0801b15423d8c52f81e10c2e2ab430786fb0c822004555856d1c6a26549cc8c6d151115b62d0801b15423d8c52f81e10cc6188c54f860f0ada205230bc6271bd2185a38cce67134632346c3858f13723092389d4b7140a089c385c68500fd183e2d08a9d00362a843078aad1ec6297c2f3862703c2198c4968bc507151ab631385e70a961b9c38e89a31c6a1c7c2b346558c4617c404b91fa8c1f006c5508a9d10022aac2f88aa30c1e522c4cc8935183619062db85ab14be37bc54f460f8036183c53a46178c4e0e2a307caab164e265471a8f63064e20542d0d2171511146e10b851b21391606121817706d1156e18b834c82072a8c555854b0bd6159c22b9131138628cc4ff87d90faa0ad40c3872d09ea014c35b88e50d0e1a1423191d5013e00146fe90030205135e2a585cb0b92135c0ab8073099114de3a183cf043242ac59a4529961a2fcc59341c386fa16b40e1451b8f661edc7a643879f261a8434f8217070d145e2d2916089c31c34387876f0eda4eca268cb730cfa1c22266c07f0afd06f60de8568893b4fbc86641038042040a156c05105590be690b82f882d700b40b542698aba09a224ccc051ded116e336845a88ab17ec2ad441f8dda210a05dc0bb01fd106633a851a87db0c744b443b182d23f421acc6e726fd0cce1898762863f0c4c294420f8f06360a0bbd25f01c30c740bb407f81c201fa0b1c16300fd05a60b4807e821f043c03f40db81b601fa06cc0d900fd02e605c807e817b02f403f4177863e01fa04fc09f00fd005e00b817682e7005c0b94117802e045a00ac01502e5045600a811480f30c4c199864d0c9601e4107433386260ccc1ac820f86c61e4c1078ce086b3105403c4333827e0c4c2459243045a38a209fc3130a52042420a8413244e4a7409f807e849b))) (q (q (ReplayFast.packedGroup 6 0x11c4c58a4e83b71bac3b48bbe82c7169423989f482931a343cb4107844a15fc23a846d0012156a049c6ed0e5e2efa047c22f0afd011e0238a2e80db1bfc11683470f7632ac18b406982c6019a025c36110c60da2023c0471456041c049808f01221f140258987131218840358c27126a20a451d940d0e9610c42f283bd077e0fdc519831b076a47947ed8a27025a04bc07a80d1146e15fc2bd849b0b45012e0838fd6808f011c083804b0626024c0488095130e262449a88290cce1d2c21883bd07ee0ad418f8a3714763b5c034406b8c4601a631684ee8097041c3e24047944e041c0478091008e290c50280c31851011e5138107011e024402380f5009330bc0964047944e0c4c1bb8107011e01b40358069009602440238049187e33743e38987184e04bc0618349020e1f1c4c488290291041e1b78a2b145e0dcc513806d00d601a402580470092041c0ed83d91475076e0ed836f145628bc1b58091012a18b43338933125a0f245e286ed1a76290c52586830591076e0838a2f06de28ac036806b00d2012c0488047012a012427783db1476188c3338931191a457c07a8c3f03b50f6e083836f145628bc1b98a2700da01ac034804b008e01241ecc35d0486076e5838cdc820f28bc1b98a27012202544c389350cce5034310810709de179c31181da820f024404a8987126a199c4c28a2f06e6289c1e4862d0dca1bac51d8107148d0f2670090630ece1dac3b88a4b148e1a2437c8c4a867725dc07042c98dfe52da0edd01b146d05fe232857682e3200452b4149877a1d2a081c681059100a60ed844b0052466a058c023103a20e44648873102e23642ab81588003209c46288bb185a2fc41e48309176a1f6474383d909ee02c42ae81030b7617dc0a48b4b0676008440e883d10aa226c00083711dbd052608188bb17e20f2474383d90fb22ed427b88c50bee008c41e889b11da1704443830911222362081c17f104e03fc56940b197e22314413840313be040c55c8171112621b41ed8af30c060f243ec8bb5117630b418480b106761584065840511b205241cf44038c0605fe5f88bb50e7e0f641e48e870fb222ec20180b102fe47dc47681ed2226225a058c02317e22ed439f83c90fb213dc1ec8e87118a22ec184881d107a232443988871136236410e88ed016207b49ab440597e20f6c1e487d9176a22ec1848561019623640ac81b110a5100e5f883c902061f4c3ec85e5176a13dc39683d91d0e231445d8c2d06120c9c1c68b4b06760dac1b880210312207441e883910e6215444d80010ac2032c46c885307ee05245118e7515ae2a6c35480e11ca2452c574414988061014382814890a74f0c62e88530e09180e5f883c9104e1f645da84f707b23a1c46288bb185a0c242dd91370bee180c4e38a03103a20f441c8855113622c45a5833b06e20002458cbf107921f642fb8bb509ee231445d8309116223aa476c3c906120e7c8fb82db20f523ae46488d891a719b456048cb9436277c59048b18b823d240f691f682072fc41e48bbb005a2fc41e487d9104e3b7c1b7802d02062fc474889cf07921f645da84f7118a30b45cb82b319d621b441e8887117601f2413c82711622fc45da873f202a2b32464c2b324822242413c02d1162209c5708bf126cd22c612f88b1151e2fc41e487d3176a1f64743872d06823b243418b510e8f11b43a3485380e20562413cbf1198e22ec1fe8c5d02fe2c9427b93c306123f2c4628c2d0792209c01080a3107a20e467588871136214c4368b2711922d2c1b680d720fa15840ac80710e0a2362464c1ed0439209e19d802303da20f45938826918b2fc4628901509dd22c65f8901491231a6483c487b805a282a21dc43b1ef121de3e0897f179e3e9c6fd93cb21a521a623290c70af9219e01692ee90c70df4013485d83a22bca42cc32f1c5921462a086250cc10f1e1e38288909311bc5f0484788721322422c2251361210e2418f3108c106be31481ae8a3f120428c851f0b9120de339882d861e227220fc5410eda107a413c887043920564c4882918420bfc89f83f90ede0a0c43b47db8f760c1c5b147d78cde20f441c889b102e10e46668cae8343207441c8873102e10e40d94161834206740b084dd01811e869d3939506c51e5e06d857c8813006434884088f0f0b1c0ce80668e8f03843de47459a72115c33089d120151c6e38d8a7888971a0c0ed874f26ea1adc225847108ce02244ec84088b27164c8fd47298912464a2c9d31113291286061850a88131c94394853109bd08361d9840b0812003a0e8d05503a1037607c80f7164102d606e820d0b262b2c05a87010e262a3206ec0dd0fa6202406e820d016a1c0401687130e8a0e2454785eb09411d1638080b50e2600b406e820d13163a147b184a08e2708c41bf81771ca1135e0448085053e3ac2250ca95017e297486e8de681bb083405a85930e02128406e84d71002485c1c08a6f040e2aec1a090ef150a1abe118923c89af164c0e8c1d115e91286016805b15e9037606e8a9886471284805420d841a02d43b385d51645083640480dd8b2620ca05ac5930f2e02d44008786816b0c8c7b187690b261e5c0168815016a352456886630c462b1406e8d90816b164c3cb802d0ed22b444978bf123f61f4449c8829102a1c046a487a11c061f541068dcd2612) (ReplayFast.packedGroup 6 0x1fce02380310fe50e1e0238031070d0ab602382ac8953011c254479f80621e7a1e5c04707951c5e01880470e2d206e018804721a520660238a54902f00c40238f84826b00c409a426b806209aa072c04701c9204e018804727c91276023849c901f00c47854807808e00c46a147a780621e9a3f6c031008e381a3e3c0470062530a3d0c031008e2f2a3cbc031250d1dae023803111111d2e018804720711c760238031289d1c1601880471a151b6601880471e2d1b3e01890e6879b011c01883cc8d53011c46046378062011c77446038062011c78245f780623d221a8c031008e0d422f8c04719cd175e02390908b3f00c47a54591808e3d3a2c7c031008e3dd22adc031008e3e5a277c0312025139e01880471f7d1286018881a800f00c4003448d80622062201c03110250fb6018881687b700c45a043d98062011c58f43c98062011c6f643a7808e00c442043438062011c40f42eb8062011c41d40778062011c03b42c9808e207215ec0471079014e02380528547011c41c41bf808e2d12095c04719d5046e0188f0c822b00c4407410d8062011c66140f3937e2a440ea8047006219b43b8871d134626944558d87113e428c70083591d4a0c347ab8b3a81230d9408a836080932aa454f8297153900d637c8689037d00ce18b85b301ce36c2018c9fb0062288c01a8a13021a00cc50d812b13e602441b5836f13ee090c189815d17ba495c9158221001e4f44024811a812302445038031144600b45058551006603cc50d412b8062288c0168a0b0122281c2a8803314360dcc079d07720bd02460188a230066286c0958035142604342d48f4524960242018c0351426090c37c81770546123424480f3006227cc1be87a127a21a346b54031806600c450d40f3806a284c0bb80331436328c1b5837d01e50a8e01a8a130df2090c0198a1b0dbe34fc370868b0ece0a8c61f85810ea627dc1fb837d0fda2f1c4f942a38066286c9e8812a821b00cc50d810d025727cc018c373006104360868a03006a284c4be8c8b006e0a8a086ca030066286c01a8a13006e0bac3e286ed141e00d4509868106d600cc50d836f13ee0b244fd40f3806227ca02cc48f0d023f64378878d0dbe1b6489d4049806a1be450940378df2123c2d680f2806700dc64583430066281a01bc05913f500ce01980370b1e457c316804880b300d450986f500b227dc1bd8713101200e417c4059a42e280c4308035142600cc6e3838113e5012643d8a22806300c401981e1009100d64fd810d140e0f6c4fb8035141e016450f83a713e6281406183c9057a286c01880330256309c4c38d4a874f28141bb83ed01b21a1467042bd94360dac1b989f306ba449c03c880a806b0f2450d8035006e0af202cc3c9143600d401b82bd0fa60f6c4fb83c9143604345038a0f00b20dcc4f989fb027e201a02cca0f07b2280c1e48a1b07b627dc201802d074e282c3e185f1130a01645b383c527de27fc3358dd688070f247fc43a7805a282c2f8854b0792286c1ed89f70dca08b43e2897f179e2fc42b383a70fa90f661e487d307b627dc0868a0708060f644fd44058b4a407a1ecc3c9143600dc01a8e39141e0f644c38c2707b627dc1898031006608b450284e7018604ac4f9440394360dcc4f989fb063e4b447a243db8792286c37583c914361b0401a803706de38e43e18a0f12fe26145b393ef0d9e27ec33586750ece285c3de8c2d063603844ff83bf016e2c5c3ed43d99f6e0f260868a070687368c4fd432980f24bf2086c033006e0d0c5058551021a0ca451183c90c46164464689311002287c2f586e7141e458c6c689f28793286c375810c8713175c7d74329806e0d0c5058551006618dc1c48590821b0d0c50585510d8200d401980370652286c0868a1f0c461644487891311ae2d9c62986cd0d9e283c33586750ece285c02b87230bd6491a086c32914360d0c50585510b0600cc01b880114463b94086871c86530d0c505855106510d0e0168a230c5a0d0c1c4cc8d134636921a1c02d144618b401980370b1d0ca6599905e82e7179c557417188220ed470b8a1502d1057e37286b715ed051e14e829502d2057c2698066812b02541c48e12812b1a243c188010b3e2a643c186890b3e00b454781470f061a242cf8095005a1f3405f85eb03c2198c4978bf111ae172425f8e6f0e5a083a0a3c6f70f061a242cf86db08f20254400802d14c629945378623028e05cc52d414794ca154423c86f7231e0d0c4878bf123f6299c252877a812b1a243c1900881230804463406b86360ca200fc047003e20c2023c047149e0f240358a3f02e2006a035c3db028e294c1ec8a3b008e293c04880950b7601ac2f58665145e24c44978e3517e2485c51b87d91e5a09a41de84a114550f6e51380471ec6293a0a3c147008e293c0b8d217145d051e0238a4f028e28ac01c83c9003628fc51b80910bce185c0b84147808e293c1e4801b147e28dc1ec8a3b012a0c9c1ed80d1144e0e240358ed712623234806814687b7011c52783c9003628fc1ec8291146e28ec04a85e70bb23b5a1ecc047149e0f6c20243c988060f2451b8047149e100c37b83d9012202542028a3b00d615243338931191a3e442c480f508f21d4c5174405808e36445274403808e293c1edc37f145d0f660238a4f14ae1bdc3898a2e8793)) (q (ReplayFast.packedGroup 6 0x1f4c23b89cb0cb2096478785a1016a16d43988e6f132a265c71a88ad12b23b0c26085c31ec6298c138878f045a089a138c1e106da23443bf87a0844f1bf41c286d7044e4c9c1388aaf095a2d9494086ba87af097c12c8f0f0dfa196410884410b6a1cc412f865904b23c3c37e8211088216d405a80970c4a18a43e984770b421f544e58997133625644148ec320b207b426082a9043a3d8c440888714c60e9c15e81e105fe0b6c1eb842e88831a0c02b86b884b319642d0825f012e19b412c878f0e7e1b9c59383d3132a265c4c7935f1156361c7008e1918262ee421082170c520f241ec85f70882168444786cc888310dc201830d1139096632c85a104be025c12c82110b2506460c8850a87e70ef41e2850b005606462068c490322300212cc25f012e188c19386590b4219b434a825f012e3b943e9862108ee18a431282590e7e1b9c2c98995132e263c4558d871c0222e445f8889079222145d280bf1a664c7c1de819d07e6086c00281ef1aca07b43bd87670d96110428f477ba4461ffc015871587ee0e721f9c7d3054a2eaca3883f28e0b08b437b8bcd0ef612b4659465984be3b942ef80be8c5b1e84219461d8196034c05845df8dee1c4a2d0c5a1158516d656285a18c5a188c0e8802d012d03ee6978987126a2614992934d09e6118407d88dc86e32994550837119fd12461de8217066910262488e5c8527184c724860b05261022200c76718a90f561be93d106c903be02283830efa03ba12ccac9158209648fd85de817702ec01a42e99b521f0a160c00711c909be3b48ec320b23d5c3d580f1149909b613682c104dd025e1ea8ab1012e0ba40e88a8f06fe05dc3078d9119462b4455f80f50f010ba640085a0812f2b3c2d088010b423d8c53283d515620ba456689cf03a21dc404b893d128a251c5e28bdb184e22cc6fb8705005600e453d40978b4207443b883d515623d8c53280970bfa0ba456686e70cda273c2008a7b070a00e46c8802b0b320a447728df721421fd44d089a5151e0c3c1888e0105e60ab440d44018ee217e42fe86e70fda0d644d188070256150432c87ef0c0a10041d345a187aa0d0404bc09715620f5690b8a8e85fb169c8c489f50c39025e04b8f6314c9025e2d08a7b012e2b5401c838505fa200417c8a8e85fb168453d838507aa0bf404b8ad50b06200477242fd959e168453d809715aa00e401582fd1346200476281d085fb0ba456685a114f60e1417e83d59b222afa17ecd87191a38d445586e70cda273c2a48d391ab63da477a8ba908ba030c06380cf151e03e497c849d0422244204bc5a114f615741748acd183616ac55f8291012e16d4567866d07aa36348138a8f126200ac2068c8d05f90f56373873f03c2273c31787151262259c4ca866911123ea41ea83d709dd1c56373873f115638d45c88d5b0422030c98f8a8e8b6b168453d8701012e1abc54740978b4229ec60d85ab157e0ba45668ee50e7e025c3ea45a18b422b54193811d0aba16d414888011dca1c523eec83d09dd16d66c8837f151d168606885b519b215a455f87b71b220dac1e9905085d30ba453d91d50df616840e8880115aa306c1c2822d264e16ac402806d15622afc13883bd095a1aec35f92810e5a030c3ee48658ece4432174c2e9151d1bbe3418e2a85d30ba4558837f12f50ba62d081d110022b542fd8cc7132a38d46ff8cd514c909c611686fd070a09b413882e90ef640946998b3c8b43313c2d086fd070a08b4a72806c8b4300bc2d08acf0dde1a04547817723a5168653d87bf0ee22afc3f48ee50d2a2a3ca2d88f71b4229941b681e11c6a21946468905156216848778c03025e17e480e8d8491ef3354547429f9c82464a044c089010a0a7a172c76f0fe5067e0cf83eb069107de0fa81f705c9223e1e4888f046d149e7f1900306b512e6141827d0fe50c7602988e481230c74048425788e612e425e852704ae4582479c0550ff21fec29c48ed91e204aa3a6c2bd12be1d32460c0e106d10e2637f88c082c71bfc817816317f20e22475c64b2125234e110931e91970c4c15a48c9881a422c62448c780fe15ea462c7e1270e2cba460c7e1071122c6236919290cf1e8463145dd8d1636ca286c4730a1a14147238fae80ab104c02a45bd845a1bfc7d744fd8d064dd435e44dd82ce1af226ac1cd19810ec66c68a66859712541b981e10f4210c43cf8432839f07643d040fb874e03ec1ed416d94f6468c55041618d0a1a1c06c41378dfe0e2439e41018636058400740bb8176040409b84dd0d1e3f7c8f7829526760b2c2de4161881610f20a2c9fd0fa9050e0a28255028504060b6810110ce1772080c1012326073c0e68be302c23f7a080d193010e04040e7816d077613f41d8416182da0ed485984d51cda058403341e39b5a078c1d84891821245748ed48898eea324a43dcac7254e188c0168ad290ef17442e685f70bda0a8a431c1df03b2465c095485387da0f2224cc9a31c6a126408d415b8f42056a420c48d10e520f61e8939e907729e42a88a7a90733a0c55a483191a62b0a058c3db0255011e1d3812a806300c402380b0904f011c465481f808e232240ec031008e21da3ebc04700621f5a0d0c031008e068206ec031008e03722b6c047006215b220dc047083516be01880470b5d03c6018804701e11386023803109c1) (ReplayFast.packedGroup 6 0xc4c5aa43d788ea21121e6c7fd15710f165ce85f687571e742d781ab885606ac219416182c24a021afc6e517e90d3e0b08a0485fb1e2c10042ef8a8617a43bb41dd8afe030c0ee42c3898217bc2e4427f8dd220d4684943e845708ac7d74205899207de1f688f4828b0354246885480af07dc2c68056812b13240d94057a0aa00b404b8227028a00ac2fd8f6300ae0fc46dd907c80af3d8c82a802d012e015c10281f7070a4154016809700ae0254113869500da08b41de85650cd609fa102ca910caa29720a2c1f720aa0c5401680970a9617ec161814523aa08142b480c3070a35ca0a2c0b500ae025482a802d012e17ec0a28999126a265471a8a931522212c0d786e7079a2a52161c1f720aa0c54113802d012e152c2fd870305de3d8c16182fd0ad2030c4e042fd80ae415401680971c6a26548fd8a9085df37640fb42c3871a152c2fd83bd07c21f642728995131e266471a8c8d117e24d42b485670b92172c1f890311f6610e4289427b8cc20fc429d8d612015081611385fb179e38d449789950cc6472c6a441f79ec6015c53981f720aa00b4369809683ef015c52e40959ec6157402b9055005a025c04a870514e60bbc52e4095a0aa02540fb822700ae00b404b854b0bf627f41028327016a05143588995132e263c4cc8e3512b222fc49a884b0ad2159c2e5916909e610e416180a3152a2a44427885517060f6c13d82c8840b415404a8f630aba015c01680970a9617ec102814483ef41540c8c5ab091e166c3fb85d482f7492c100414f892e0d7c2d14057a0aa177c82a802d012e152c2fd8da3044e0bf402b814f132a265c4c789991c6a323445f89350ad2172c33183f110a2028c0d3904f1ed203945348a670e7e4d320a7c05702f61f3c82a8da305fa00b404b85fb291644dc1a783bd0321015e82a802d012e015c189814f0c6644da0a7c69520aa368c17e8227005a025c2a585fb132a263c4cc8e35117e24d442585690ace17242e5866307e207dc05184e90872413c13f880f0cf229a202bc69502f61f3c3e590551b460bf4113802d012e152c2fd834f132a053c71a8056869f44dc9cc83bd0636103485b8c48829f152c2fd855d132a263c71a8c8d117e212c2b485671c42053c2e485cb014613a421c84630cea05f440788dd113e21b4185830f14b629e48a6815685fb16dc0bd427f8a9617ec89b8dbd132a263c4cc8e35117e24d442585690ace17242e5885109e6028c21c81a708c6203c46e886d11e20e9c13884c90ede09fc5be417b82f641546d18227005a025c2fd83bd05fa0d3c9cb91cf1892053484088bf131e47ea1a7c02d07e50bf61de9055044e00b404b854b0bf60bf449781f7120222fc2e5814d18920f1401542fd877a00b404b8bf111ae1f542e485cb0e5a12fc0a68c49272e4e446368d330d6613f20fbc3bd044e17ec1e98d8d1116356c061850b19aa296a0bdd0551b46089c01680970a9617ec89b8995131e266471a8c8d117e24d42e5817b069e227405783ab03ee0bf21d5c695044e415401680971e5a0c2c4458c05229e4074279880e869f05ec34a90551b4600b404b9137133224d411385fb132a323471a81f705fa3cb44458345a016301468e8ed685fb29e437d874483ef0dec75c417b8bf6368c1139055005a025c89b8995191a38d417e817b1baa20c41898c6d1ed2356c07a80c3263e094c6af417ba0aa00b404b8da3044e152c89b898f113a0bf42a585fb226e263c45f85cb015e17244cc8935132a38d44cb8dbd109615a42b3885109e605ec0d3843905861e84427886d11e20e9c1ed827109921dbc1fc81f685fb415401680971b46089c2a585fb226e263c45f85cb0b92266449a8995191a38d41a28ddd113a00ac183840d06fe0bf21a2c8312016301476b8fab088a347217ec36301ea152c2fd91371b7a26544c78999115638d46468d87117e24d442585671f4e4f2c8af85c90b962144279843910622b0c5608cb7034e0d6424e40578ace015c34191ae8587152c4ca898f133238d445f89350ad2172c6c6916901460352138c0a302fa055a135c953113a1c1c384830f098a130413e80b084d305a41da41218ece327405a411f825638d429180f70f420f64367877907fe227c0fb881b0ad6048408f843084b3467446a42078b62310202fc80900be2a62063c4731f5a143417e405f8e021e4c90b80c719aa29bc564802d012e1544103834506822aec1618ddf12622a1471a805f04d1031e3808a990f262a6490b870104b22a646428a6f15922b9c01680970aa2081c1a280c70ee62b7c4f1834115760b0c877893112722a1471a8c8d10520c4c1348ef51ed2453406180cf0f42048484389c0818f2a6456f825915ce1b9c3368701005a025c13587430e8209c46d18c8514de485c564820713c60d0455d8e1d08fe11f46c689311c6a32346c38269229a033c063849c84e300b404b854b242e2aea135c25915be2b9c373866d0fd2367c2d585b1082e09645738ac9005a081c04b85b10b6e38741a08abb14de11fc6c68931126638d46468e0104d24534067826a84bf123c84c92790fee0eaa12cc7010e262a62042c085082210f2113c25f012e188c113419383260052113c65904be096478786fd0fa611dc113868300ae42bc35b878f08ae331c4ca8e35017e1d1c1a7422787ae097c04b86250c52))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87429f876d0125072e04b8ca915a5070604b8ad30dd6190c567806f05ee2ac468d8a648323160c3108aa1077e025c569836f1dca32a44f6862b12fe262461688bb105206441fb83f9151e139c3ff8767038210cc0f0865b0cba299487f86eb0c860bdc56741c195422a3c1fc809715a60dbc18483bf195225fc61683370186261c49a8bcf13da0c0421381c102f23fdc1b88ab106fa01148ac41c1812e2b4c4e784ef037e19a427b85e50b222efc558873d0c85064604b8ad306de0c241df833719e620f4683842b1fd60bfc0c880a316b106461758873074e213c184809715a6273c06b81590b1e07b41cd414381463ef207fc2ff00ed033604b87c515a5012604b8ad30aba1cfc37687c1104225fa01ec7f90de21a0436d8489007a42a437886810db60d4c90181cb038201bc6218049008a122411e86f10d021ef405c81410286093c24d8cb28093104436d8479005a0fdc12d80ff1002523c0248a73077e0332024c0490c462a82066cd6923f2033454b40ff882200b41fb825b064203fc02b805e81ff0d0454c8a9719d229ca037c6f10d023184239872d1966145c0c181910e9e3d7410a806f01be1cf407f83f7040e1e0c2c282b90c7903fe378868118c206443a791610b62200c378868118c206448b085b101fe060c5aa87830c120d4c901825503c63b4a10ac68102ee1ef20c8c2150b0a01be3788473196612240c8825100dd08562398bd103061bc43408c610a0646dc39e82150f7909563788473196612240c882510dc108560bb93a0840f17943068ee515321f544c78bc50fde2a6a0eaceaf0541064623986f10d0231841668db30a4a42b20c1c68704c1044e2bb857b08de037c033409d813a16cc2d2811f12fa044a08fc0bf01ef00b43e68a8d14ba2a3c54a8087152e03dc54c85eb1cfe38444ca8a91184211cc3e08cd122f103de52e8087152e00b45478c8b22be03dc24a8d7112a62a543f489bf06e63bf40f08d75130e26242f285ed0bd224d44148e430cce1e84165843108660ef43f3872d00ee1dbc16d905909a21c3203bc077080d044e043864081772364188826a813b16cc0898a9314ba00b4547855d010e2a5c4df85a5151a1f3405f809d01761b9437f8a910cda34bc4bf898512fa261c6158b67191624d48af8d71092a18d41ad82ef01ee11f424e86490e86085407d409d805a2a3c0438a97137e1a0c348868f1522027c697897f130a25f44c3898918562d9c6458935105235c424a863506b611f404e837303c235d47ee85e5032102ee05f802d0f9a2a3452e8a8f010e2a5c4df811f12fe26144be8987131230ac5f88b67191624d4414915f1ae2125431a835b01ee11f40c1837303c2327c7ee85e501762a440c8c1910fce0ef431641918cda021c54b86e9137e1cb45c88cf9093902ee05d8dd283072a344be8c8b1ae225fc5f880bf153202747378a910e5a374a08fc087152e33446978a73160a2a42089ca5d005a2a3c0438a970f061a242ff86f9151a1b6c36e8479091208f46b888a3130e33445398317063103ce45887da81d719b462982e1111d031e277866681771cb43a78e6f153102764bf88d717e226fc54c85eb1cde17243a484450305021e7b18a5d01d62a3406386f7013a2a640798207264e16c44008a73022602ec3448035010e047c2448638823f12ec12a86de8177027454c80f310022a6c0638f6314ba03ac546932714e6044c05d8a8f0f9a16c49398a91017e1b044df8a95016a39942f189a3134203dc64690a312aa3a3c5b98cae817702ec02d411395362a2421488a681e73d8c52e80c7013a2a640f080eb151a02fc37b89bf15163a840798a7300722004544842915363b1c29189a3134a269c4d48c8d126a20a47c88d8d1fba45a4721863b0f42016c21792fb078212a408f8a9081e72a2c0758a8d017e3d8c52e89bf21de18ec1d487c71511027607987d31ec6027440440f380ae2a2c3c280c681d7031c0758191153503ae3f480eb0b1a29ca075c113064e2a2c02b8a99005e2a440638f6314ba26fc2d5848f0fda166c46789310c4211346c683a90c75031e12f85e503aa3d8c06382070e024c9c7fe836b01d62a6404e905481d729cc2f28ffd151a2a4c4008a9b01d62a3c3e685ed01e503ae2d880bf1ec6016c1fa9029221e136c06190b5008231ac4308bc526e1031e0ea80eb018d097e12f83ad018f07542d38a991ec6081c3809055005a031c04e43ad9ec629740f0825f1532075405f8dbd07a64c9c539425f83aa3d8c52e80eb017e097c3e6802d153647349b8425f83aa4c9c5398f6314ba07540758a8d017e2a4c4df825b03c2198c498892d115a32345e2858b0b1216c423f847d10022a6c2578bfd0c0a025c1d680dd20522a44061800c83ab3d8c52e8a8b0036015c5478a990a9618ec0ea8a731bbe189c41941d59516006c54780570c763d8c52e81e1153200e440086171535027652e81e1005a2a3c2f5805715162a448fd8999126a027412f80bf0cc502760168a8f1522015c54591fb133620a44cc8935131e22fc4cb89591c0226546c388ab0e7e16c452e81e1137e2a4c0ea88890b2619b470c8457264e1c04539825b07a60864927821707ee0fcc54a809d0ece1e2c3c48e57001e14ec2a081a50966223c23c86ca87e73b0c20c84c504dd027652e81e1005a2a3c2f5809c87c3) (ReplayFast.packedGroup 6 0x25fc61589cf0136385c13081b5079e0f4412f874f0eaa1d5c566866d0d3e1a8422d8457065a236421d824f0aaa153c04f8abf15621a3c2048b6101b629042bf829b0f220eda127c66d0d42085c34f83870e3a0f6c00383d910fa04ac31784f2836b098404b8ad300022a84375836f162226147008889131220a44be8c8b139e093c3db830b061a2a3c91182070c422afc2c4858b0be207640da842c849f098404b8ad306de2c444bf8c2d18561bac5b4824f04d62ac4065871d159a1d3c12d426b812e2b4c0008aa106de036c7ea8be1159a115c98640db8fc2036a127c09715a60004550836f02f23d7c5978ab103271f9c06dcc7f052a392204dcad7012e2b4c0008aa1019a2b5456886eb01e60dbc58889851c0222244c48829139e47fc272809b0ece07243d487ab034a15043d080771079026e04b8ad300022a843af83e7077a2b5c375836f162226147008889131220a44c38935184e2d9c4bf8c2b0fca026c33586830d1e1ffc566809f0c421a7c350845b08ae064c5588be10afe0cc406d8a6503c23acc09481b500ed064e8b4871c81370004550809b169103ce0668ad700022a840e5824f012e2b4c1b78b11131220a44c28b670dd62b4456a89cf04d6064c3b381c9034a03cc18387b506160c3426586c90d8e2a3c11985f121ea2afa079c09715a600045508ad523fe13941f2897f185a0dbc4e7833501e62ac4724884881e70acc4bf8c2d12fa3d7c095874d0cda085c079419395aa00045508ad1049e09ac3af81930ffe093c04b8ad306de2c444bf8c2d066a0acc3758b6900022a8456a91ff09ca261c49a897d19162b444e78621052e2afc9d68fb320620a8c3a6821707d90a5e310809715a6000455083e723fe1cb41b789cf04020a6c3f2872723a24224229866b0d062ac404f889d159a45a42a683cb0a360f6a0c9c09715a60004550836f162226244148987126a25f4645898516ce1bac18387b50f6e0c2c18684cb151e488c31082970402192c14d819303ad0a5e4e78abf0b1224940ec85f084d7025c569836f162226244148987126a26145b386eb0e5a000455089cf0fce17941308c7f052a39245588f7304b61ed418584cb151e488c1038621157e0a5c64385f084b7025c5698001154231fc14d836f04b5098600082611541093e3968ad115aa000455083bd049e097c130c1c902e20c6c547425f877a025c569800115421f9c2f2836f162225fc5e78c7f05360a547248ab110b2096e12d87230cd60b743ff8201157d096e0008aa11c2e01a46248a8e849f000455081cb881a2a3a079c59f1139033612780cd15a20f4c04b8ad300022a841b781cb12fe2fc46168b250e5a03cc2948acc84ab0c341f6424f87a6025c569836f049d03363e980970199093e04b8e9f15a508f6178945c845716cc089420f8ee61d2a106c6831ba5081e5229223053608020a1c09715a61f0458381430c85071604b880c8263025c40540cd95a605843e2897f17e20d046634085810a05ec04480cd048604c4550831b06d207342999229139a3534371843d0d164e32098c0cd0002081a066c7fb010b090c04b8ad3010a2a840008a7b062603341b58373041a48440988a650f1a093c11e40cd810a2a8404b800114f603340e287ff0826093c02a822b0d122734406852d041e1cac3f189d92701093e345926709261b8a115c0851542000453d8313131220a40e287ff07ee08ac532823d86f20d9494c93d08457025c569800114f6078421683bd02ca4e041088080838b000453d878d00aa48f2042ceb10636103491192850f1a003c1218369038a02143468e2a8207025c56986e50dd6040c567417fa656002a089c17f0225087637f822a842b05fc463420d812e2b4c1b78a8f040f48f453d4193863608340c983ba828f4e341b440f381e62fda034c29b052a051c00784cf211e01a20f1c8ed098d072e0b080cc8383122c29c41918f720a420c0cbfb118d0586547818103822b34116809715a606443e9834106d60c4c9c083bd06e629940b0835f2571070604b8ad30d2a190c04b8ad303221f4c1a0873f19c506460c0809715a603bc1b98a6481df16cc07791aa8303025c569836f14f5056637f822d02c252dc1b3414380de2b3a03ec3830dfe0ac2024c049156100c61d983bb07ce0052000c309077e0e340ac859915ae2a3c0e083f907f60fdc04b8ad306de072c4bf8c2d066e33cc4c389350002273c0188427060201f431081910ffe2afc3b3814309de070c1b84143812e2b4c5df89cf0cd213c40c4881f0592236449085610c0d00c618483bf071a05642cc8ad7151e07041fb81cb131220a404b8ad306de10cc01886210cb619741f787fe80fb109c18081a68063072c4bf803102b22a3c1c6859915ae0fe41fd809715a630b4679836f06120efc19b89891052261470088bb0866078453281810d2a273c17b8acf00fa0acc15487ab0742050c2d7407d89de1ebc3d883ab10de220c03e403182b20fe41fd809715a60dbc18483bf039625fc616833719e6261c49a89851c0222ec4e78acd042e08640d38181084e13bc3d883cb0e821a6444988d90e5e0a240538030834f273c063d031018d05661df809715a60dbc0e58989105210b4184897f185a0cdc0c0842b1a0e33cc45d89cf073a2d640f681a701460b4444c815910e221cc44282c905d6)) (q (ReplayFast.packedGroup 6 0xd8c6828aae8203015c1de83d3075e29da017c31b0002074401c80b50c36040ca2d802f0dfa36b4772864f0522419c4d389a9126a20a40808a77138e2adc55a8aaf1ec6178c53080f50f4e357c11988228203269c49a89a111ae268c6468e35214a00042f385cb0b92159c330814d097e115c29d8f63020209ec2528538820700040e8862702062acc4e38ab7156a004c3738e671046372c08289a3134226949a683011156235c4aa8e011aca0fca081c1d10002189c05a803902061fac098c9a3134e044e49a81d10bce189c1bf8f630e02363c33183f1209e1ab4533410780ae017c05a831b007200042a5855d0702368c772837f194603d42f1864514f205cc6ef410394fe189c2a585e71bbe3d8c53440f380562aa2076c22f012d02c626284c10161038e2e8865b0b9d036e724811281ab0dbc88540cd8ede324a053cfdd0cc604ac0c483d1066d026e33080ed257604aa04bc57f020e11d435a93f6810b1bac3b9904c81034e342c0400180021fa4098404986260024199842280630de4189800906660d5a000c1c5151e000453d8031159a01240048085011e025c569834f14ca07841b980810f89023e1128475011d020604b8ad3156226244148987126a26145b3800114f600c4566804901020214343809f0d062b443408acf001213941f483eb077a273c219842d05aa040c18080db1b6a24940b085d6810b00040538a7a810300243ac868508d608b435e4049845a4e04547403f845a44e2018c0310136025c569804914ca0dcc56a83411b9d00c60008a7b00620c4c547403181362ac404b8ad3009229946a589891052261c49a8c27130a2d9c0f08373000229ec56b89cf00620ef41f18009086610b455084e505aa0fdc1fd8a8f010a2b3c374866d06020ddc1b1836101ea08cc09486cd034e033c2eb40318d2a025c56986430fa6026c04b8ad3009229946a589891052261c49a897f179e07841b9800114f62b5c4e780310e5a1d0482987e70bca1cbc61a866915a2188429d87a5086610c43cf83f715421aa40b68c1702e20a6c70b81870392003c03481c1007d00c604d8ab1012e2b4c0248a651a9626244148987184e2614700897f185607841b9800114f6273c018821119f20d34061812901ea002c34f845f01020a442a4855f186a188421081b70c2218fc567892b11120d0a040c8d91ea207bc2fe881880171ecc34d800a8063025c5698ad7287e00c2024c09715a6026c558800114f6012406680d508aa2b540798aa1062a0f8c1c1809715a61a5455887c112fe2f3c1a483470186038c1088d530f6602040cb8568802b0c541bc840d0666312400a836281e7012404d8ab1012e2b4c06680d5000229ec3e08989105225f4645898516ce38044bf8bcf18562b5c4e78a8f010a2b3c33691f1287e116c444845f08ba084498d80c30386050c55f803f106e23642fe881906220c0420187b107b2197c622842e81ab025c3768ad2819b2b5c04b8ad3019a1ba401840cd95ae1d040668ad701362ac4024809715a61f044bf89891052035407982910a9e1edc45d800114f6273c0c2842d106a218c1cf8aa1151e103418f418587ee0c7c547416183be17f489e40f381aa026c04b8ad315621f044c4882912fa322c4c28b6712fe2f3c024800114f62b5c46c8307151e025c5698ef5139e02141bc8acf01e62afc1ae831f04660fdc02a928f085a10ac41a851103b2077c16b804681e70214567809715a63bd44e78ba901e605841fb836306c203d41198f6910ca4a3a0b0c42b106a061409583a7227e0b5c94740f383b2311421640d58136025c5698ab10f8226244148987126a25f4645898516ce25fc5e78049023a000453d8ad7139e0dac0b08ad5151e0214567866d01e6050c2b3856911b21174a5f80a507c6070c5508abf106e03646438ba90806213c1ec80d507f2077c33487a5085d050e148835d021208cc11f9275162a168a079cad7012e2b4c5478085159e19b40008a7b02c22b541b5809b15621f044bf88bb185625f439689cf0bca17f459c8aa1079621b406c855f0b3e4dec35140d985e620dc0794049812e2b4c04d8ab1000229ec56b83bd00922b545478313010a4e0496d8acf0422088406186e91a5e50fc06c897f0e5a06445e786a50fcd03ce22e8796819b19b4018409b838a000453d809b0cd6029e6708a8e8137025c5698695000229ec321809b06e62a3c53280a716d6050a04dc09715a61a540008a7b0c862c344bf8987131230ac6138829151e0c4c6708377014e29940f080cd068e4c7c1de809b21c210b2066c09715a61a543218211040608a435180811c92115c50a84cc814f0574073821104521a8c7248d248137030c0738d2914c90226279846080032b5c0008031959e02145474001819a2b5404b8ad300022a841b78ad701361c0c05386eb16221cbc4c28acd16ce2d0c1198a8f081a0c6c1b48fe50f7a00c4342938d021e42cc21e8e4b0112527a053c09715a60dbc4e780a7061a036a053c09715a60dbc4e786eb162247a43b481db01b625fc4c285430a82000c05389551c022da4761813907a2078a06dc6750dd62c443b481db12fe26142a1854112aa2d9c76187091b6a2d0c21f84c703e607da04dc00115422b5c0e58ad7012e2b4c0008aa1019a2b5456886eb01e60dbc58889851c0222244c3893516ce) (ReplayFast.packedGroup 6 0x138a150c5bb09bd05d62dd817480031784000429f8bb6000214ec60b000106862f38344804300840d040f1854e03c2026c04d05590a6e8bb8386853302dc6354131826203ca0b0c03302c10a5e18d88c8812f0dbc29b402d844a025a00ac02d00290a462a582c284f71ba4a1f426d80421872135c0e107a909a621b884281bb2fac06e426187061d9212fc0251035008e011881884bb0094407404986f2012212dc6f90d5d095e2d2839084631be4118415987060562034c29d00d1094e3099088849f0f7c0d1422f8ba60622054c6810151089e8eb81848407484c0d341ff95fa06220fecb010309062e1b7811a82ef01140bb411b83ca0dac1b98a5b03fe1e3c022811b270a05dc6e1943882ef1be40fe411b83ca0dac08d8a7f02ee1be41188e50823707fc016883b03ca29e40c5878f06d61b04583897f12fa322c2c580f506ca0c1c08d905d150107fe1b98a5b038607920c5c1e5048650e42c1878f0316370c9c2418b8b0600b441d800103ca090c1b98a5b16020114a1c823306d62c1c4bf898512fa261c5e78b67191624d45a1915f150203d408d8363082a40442d98a770bce356c0c58c9e823700b4183831b02362a1446c8dd50dfe112a0fec24302ee1d4413690611ca107e63428687021d07de37586c883e7042462b401b80360f320f2c01b2689078e00d887a83b7006c413415f8036057a0e8c01b1fdd073e00d82988397006ca4441c780364c020e2c01b25e9070600d929e80f7006c03d41b78036277a0dac01b0b71069e00d8aea8347006c54b419780362bc20c8c01b158d062600d8ab8830b006c5414173803629b20b7c01b15c905b600d8adc82d3006c57b4131954a38e455141219dce15440558fab114222942e5406b80d6055a08dcbf1005a00049cb8bba820f122c24380551181040e10087fb1cf902de00d9215152d021e00d88908107094c12e882a80bf1a443478169016d01768c9826880b70f2c6b240578036203201cc01b13be2aa4575815502a202c2015c5b304ad009e1f18508803b202c00dc0871b463d8c90b801d0056009c00d8001052204c418487bf00ae0744772805d1d8a041c2f389a3134e00e444f8935104a19b408d83f080af485c013801b06fe20040b740278262485c00e802b0702009c000802d03a2017402b805f0c1e016a02ecb19155d009e2dd801d005604c490b87bf0702009c2f3834102e629841df81210205009e90b83810dea04c400e802b0f7e009c5578a61077e0484389885c804f0e0490b816d00be16ec148801d00561bd4098830900ba20040e88ee50e36377c1fe8027136e1fbc04191b910a21262098d21700ba29dc02b805f100201743c78a79242e29dc00e802b03a20ff476284471346269c23c8c8d126a3e4407a8131003600047b185e70c0104c61bf86f70ea504861fe8f2a820f00740158ac314d24d0c45340b58db2048202ecf6300b901b6016800080bb017437d8107070a4c9c036822d003653940b7405d810e041c02e813115c629a456c89d7127e0074015837b264e364400d8ab50fbe168400085e71b1a24b405a872f0c0504c60c48001030a021c1bd805700be0004083801d1b22200477281d102620e2a0c4c107264e006a0c2c18506260dec2dd805d020e007401593271b222adc559816f10022abc77681d1094e178c38c83fd214203d43628df0830b4c9c545405d810e0c4c1bd801d020e4c9c00d80011ec605bc0fc8291030a20040e88ee50716268c4d38e351b0e24d402e80f517ba3004119823f083a071c3de9313018606241f88569156a1c2c55941898002179c1a58c4d156901764d18c8d00ba05cc01c4185803a1bec225416f80be0d046c8816d80ae00740158bff133224d453081e1044e198a0b0c3171cbe121c26a8b9e8287077c0e7412190ee17a42e641138e1212e43834107a64e041c02f80571012177c5454107803a0e1440082f9010d04160ff84b4807b00f423391930765040e400885c820305bc0e440b7a326366c31c408d890e0a7a00ec01d010d01ae436812a803b485c00e40399346269c646893522be0fc2017c31b16a9009e498892d191a2f1474787eb08f2048200ec37f1b22040403583a9100200bc18d8bf702023d8c05b802701ea007403583a9100200bc6cf87cb020600e4852837f00020c6c08383f70b0e3a541da830503fa47fc5a684ad09620414638808d09a600ea083c1d1255612144d189a702262b0a05bc1011ec60074035880107523b940178d9f0f960004081854b03a200e4852837f06360d8c1fb840b25563d540f289a3134238d446b80b7020a2cbc5a681070ad2172c061814d0345041e2f38000820b1f9c1f291ff204a07f42a284cf095a31c205bc0b70d060e8c35b410380d6040401c8a7707520c6c0e8837f1b221fc455a877100021fac4d48829134e24d44d28e01134632344e3837f155e3d8c31a85e314c203d407c81e106da0d6c1b18fdd0cc60fdc433406b86fe0ea4000831b00d6368c121918b194620ac1fb80f503a212140838aae8203017c02b810115661cfc1d483410faa26546468d871012017c02b8101156610348c58ab50cda1b9c1bf831b081a0d8c07a918b156a20ac11990a5075200043648767244608048af8aae8203017c02b83a900020dfc18d87bf02020d043ec8995191a313c42e840d1b46))) (q (q (ReplayFast.packedGroup 6 0x1543c6817b029d04f612d80228153069c396872f015205b209ac1a70e5e05b2097cac50e5e2b02085cc791b1901360bd90950ffe42ec125800e806f1cc40d34023809a1be401b8023030a062c036813514f215443e2897f025e042c46c4135806e01340118185031601b493f848f02160ac44bf88d90a9629dc2519278825f01340c2818b00da1a243c1927f05621b6c53c897d08f2320202cc5150aa2120c477885f01fa3eac2e5403780da01340c286f100de29dc0c587c50bce261c49a80591b1a296c01b8045048229e202cc04d0f1e0164539405b8bd206d2011c04d030a062c158897f00461a246bd402380460c1c0c2818b009a1b0403685971502061453e8227291a2c348b9897d08ae322c02d85e50bd2179c53b8269205635c453c405b830a2c344c28e01019a26244148987126a30ac3da86a103de45cc4aa88d70f6e26ec097813507920f644708895027a016c52685c90e1e3df4143413d91ae2f3c3db80af014a38b452685ce826b061458689891052261c49a87b70f6a26ec0ec862919f219942e58193036204d2097cb0d130e24d48b9831100b6046e08384c50982001c09e410792aa235c3db87b50e1e0e642e7405b88ba06bc4294023809a008c53e86811af5008e2a0806d0c4a1edc3da818503162c34376897f130a30ac46b8e0100b635443d887a903de0c0428e85c92576008a02dc695060e01345aa948c809b06144dd806d14fe04bc53e86e904462c344bf898511ae38045b3805b009a02143b986250e821d0c9478c5503ea041c28c847b016a29d2026c05b0f6e0c1c026812f14fa06141118b0d131220a44c28e0112fe235c5e78c2b02361f4c3818a7f0dd237544dd806d03760ae46a8934d0d3e1ec422b853b09da0af4218843319f20fdc1c783bd14ea1aa474a83b3076a05e42f6818700ce01a45978e2d0a1e184c53b42bd89da076432f865d07b2172446d8846857306ec02d812f14fa06141118b0d131220a44c28b671c0225fc46b811b0fa629fc3748dd5137601b43a087430572077c0df82bd118607640ef87b707b216bc26587af07ba197c32e9082857301340978a7d0e861d04396805b060e06141118b0d131220a44bf8bcf02361f4c4dd806d086210cc1fb838f077a29d43548e950bda061c3f38e2d1c9229da0ddc05b025e29f40c2822314fe1ba46ea89bb00da0bfc0c987410f3a1e940a1928f03ea223c0978a7d030a088c5868987126a01b4314866683270bfc1808185161a261c49a897f1856354434f81ef043622041d381d90c5213cc33180238bda008a04dc7750ee61ba42d783a711be02248f887430f36026a064cb0d130e24d44c28b670dd2486c2f38dfb08ba06bc240829111de239c064834307964d32083c479009a04bc53e818504462c344c38935130a380408d8a7f00da1444042847f081e1cb453c810714ee179c428410784a616948ff859b05fa064a02dc04d025e29f40c28223161a26145b38e0112fe046c53f86e91baa26ec03688d90d3a152c2a8855914ee29e4083805b08f206ec47585a50b36193417e8291010a1cb4906828f14e50a4624088e911de100c11a8342837701b42a88a790236152c53b804d025e29f40c28223161a26240d281d90c5207240dd8a7501d723ac12985a50521016e036855114f2046c2a58a77009a04bc53e818504462c344c28b6712fe30ac4c48a7f0dd237544dd8c5505c21d9c47582530b4a016c0758629037629d4148c9bd081e47fc06d8757032503ae0268a7f030a04bc53e86e904462c344c28b6718aa1dcc3b3811b01d629cc0f4828e80b731543b98c5303b2077c1d3805b01d50a3e03688eb04a6169402a80db0ffe1d5c100936f051e0a843478724820f01b40978dd5030a29f41118b0d12fe23642a88a790a9629dc53f898516ce1ba407a8b9f08f2314c119810714e5046e0c2811b025e29f4542818500da17ac6e7404d825e088c0c28a7f14fa3754701948d161a4a3c6a8897f130a07ac6158e01269a013482442238236061205dc97f017625f20dac5ed0f4104be0fe8223036a01040368291030a062c02286ff14b607843e4897d130e322c6138935025a04bc07a80c30572101453b85e717d230d215cca790f1e35c44e88666836b088c020806d03fa06140c584a50f9201144c38a5b184e24d40f0812d025e03d406182b914f206d464f85e50e790ae60c2806d0b4a29dc2f38c350c42168a111c06d03fa0614148818b14fe26ec11187c9130a261c4c48b67126a20a437f82b90b5a169452d8a7703c2179c90d81af186a214433480cf0c4214ec2a184b70f4211e42438431086636d41fb879f077a2a043ff8a750392385c02e42b9930e24d44be8c8b14f21e3c6b8824108f229dc25b85b30a7633f452d422380da07f41488a7f030a062c03686ff200212f429d85051f5a29dc58885e70482261c53c89350cd2088c7ce4291830a115c23990f914ed088e37f8185031642348008909097a121c03190ad0a0a1afc7d6822314ee517490d80c32189013e6da89031296361c61588d712aa259c3508707170610647ab87ab098a29340f6804e814719f433d8bcf11ae356c69c82912102028c12e42b18f8a06120d0c35d05ea0c7a078c6230341013e16880f0809b013c02641618b4a05820a4c68b02910ab62dd8618802f16ec00b42a78b76) (ReplayFast.packedGroup 6 0x5bc3b4804e808b094c2d2804501720024114816104ae121c5068265068d04ce12988eb0a8e1694713859d0b36121c4d78045043e03bc00493812352525c131404580c2059c05c859d20fe26bc02283930266087c11c830304cd059e2438869008a28320b2c3bf16d102e63fb8201060617540b2828b0171059610087fb0fee1aac2ea80b9817223520b1c0671c9215ec0ce87e6827f193410088eb0b4a4dbc17e920d01b504de23285dc826b13cc1344105862e280403f40df8aa2179c7b4856901ea06b204cc54b0f82179c664408b808a1bfc04c408787b60f2a037c767243d014e3e08d5d264a25fc4c282170432235c4aa8e01269a0fca015c06f08e61bfc0b1802b00ae0e242bb873d0186014c6e98b030d761cb45fc87591fb608443c381790116021c0d3816f030a05cc0c886750ed206dc00e806d01be03cc624809c81bf0efc08c833d0226254c45440878116015c1c4873d00a611cc37f86bb04222c0c061806f02c6021c3e2897f185a35ec19c408b8dfe11cc0298b030316058c01586ff08e6014c581808a80a7015c1c48163005603b4029818b011706141b6817280a7015c1c481830e7a1a1406f8bf90fce0ef437f84730d7e084407680c300de058c0298d47010f008c0fe8a7f15022a1c39b8a7880a7015c1c481830e7a1a1406f8bf901da058c01586ff08e6069c0c281e303ba22a45e28d6310ba014c08f402b8dfe01bc022802a806f20b43cb40058e5a04d40b6824b10ba00dc0cb80050346014e23986ff0b7a08740c18389026e374c11e86bf0fce08ac7ed87bb135e059c0eb840d020a0eea01ec0871e8900c62d6810904460934056879500aa1ffa002c24b10ba04d4018806d034e00f40b786750e6a1ccc054858303121cb400d894b0cea152c44f89571142229444e89010bce1da40db906b0ad2022c314862500a6000c00284c5086e173c38886d102fa0b642ad405388ae05b40db846311ba239447380530902034c6da86310309022e2a585c92102131404540a98312179c2a5816f036e06440f181cb20d64eb448e889d210224042b4808b88c605f418e403d826a05b4125885d0e5a00ec01e404d829e013201dc6810de608fc0b2824301161adc3c68449170e0154070803b06d100f6125885d006e065c0548185026a05b4340806d0e5a1bcc11f813f0d721adc0ea821108ae079401e80f3077e01bc0c48b4b0a96179c86b403d8de61a0435b847123fe00f211fc6871aed08f6342846d0d6d06ee0fc8368827f1a043798a508217139409f8f5a815f042c2b34031803a068c0dd8621015e01b4018817303c21ed4183813502da058c0c485e7047a0c2479680f31202242c5e7840d24462e4c435892f009a1d9c6e3866902de03d43d189aa847b05b40c2822d06ee0ca20ddc0af026a05b40dd816382c6015a0ddc06d006205cc09a816d031206ec06180d1140a0612057c06d006205cc09a816d0e5a078c11e81890376030c06880af030908f602b8307047a009c0d1840d16da096409b823f1fb610f212cc40d052e0da41f387e520fe1cf211ec0f303460c240c28039844a03b46704031826a05b401c81890346007402b8307006210343de86850d0e4f4475e403181e60c240c283d70061088e7a1859d057608f203ec07d03c900e601c801c827f09cc8ff83b2807300e4183813502da04fc0c2830901e6068c0fac40d23c904fe09f81a280731edc09a816d03c607d40cb8223030a092c42e806d0bce00e471a8569018602be50281a2807301b42f38185023a1edc0d381b7119e24742e585c9015e131412c80f300720c3c1cb8835080622dc1ba425987c600540d1424b8fd20072111c1e30322069c0db916f0446090639a87330255088e0f1819122de0c3418581a7036e0f6c39a830d0616078c0c881b70446089e036801c84471edc2f380b10b92247471a8c8d203a159a0fac7d300ad07be1f18c0b29824d020ddc54b0bce17646c641b58bfa1652000c29f269600020cfc5b31845064e18d83e30569011e0ef81d9008d04d634a8134807303cc1878038827b11f422e83228223235c46c9081061e1b6205ac379062625fc4be8bcf1916356c2c580c301ea4c6c1b28251028102ae09e80a500460c4c0b4812f016a04441bb80aa822304d43e48d450222299a05ac13502d20c4c1bc87c1015705a449f806d12fe26144be8b671916457c07a8bb306ca0d8c1198055081a144405587d1206902ae6458d7122be235c31185510e5e1d0c3a088d915c62a9c055847d106e3f8c4f580b4814b008c1aa813d0046015c10085830e5a0c4c036810f033e1d9c3ca85110a6a14ac29881b5014a1ef42cd81931c924fdc28784690ae6234c34941938e5a0fa40c940a5802604d449f81690f8225fc6158943014a04442a5872f15c6032412340a582d204d43e0897f1856250c4c38935130a2d9c5e780130a9624fc56d8ad914ce1cd43998db520ba179c0d78e2d1bf6033c0528437093906d63fc831e833f08043ff8055033e0424126419f84021ffc02a872d021e064c00483eb212608043ff80550626067ca0e88d2833f08043de869308a2114c2a2853883270ddc18987e727020d240cf82210452392412c41118e5e080a087c313021e07243fc811106ee0d8a087c2010ffe01541898fe90f7a1a3c087848b0b45061e24f915e829f)) (q (ReplayFast.packedGroup 6 0x30ac4a18023005e01b44be8c8b22be03d42a88589130e24d446b8c2d071a157484e80e900120c6c20683691fd201fc50a8e950466027c115806b0c6a11f407d928f08060f6c10785ed079501ae2a8858916e629a404780970ba21254177806a801301b42a888d70012236400bc66d15250026036830700fe02742bd8017001103a600e806d0aa20004011818b0f8a25fc84e81691856250c4be8c8b22be03d44c389350aba24fc46c8307061a03a420687bd06d20824349843507b62374044869f011e0f2a074c169152a2e8c0298a92816f00040c587c512fa322c00e806d0aa200bc2c484790046457c07a897f11ae135c02f8bb3016e2a4418d80e918b6426a05bc06d0f8a25f4645915f176603d42a8858912fe235c84e80b701d31b04036831b1c561034727868b087a027c0a68b730ba102de0368551016e03061768a94816f1f144be83070f7a03dc54a809d2782052202fc7830d1233ba017c00103160074011806d0c42188c314862500da15740178ac3151a0c6c20692230f7a02dc02f81c8816f2b0437689cb158a04bc029402f95821bb43e2897f185a30ac04b89cb131220a44c28e01071a1fa405b8ac5025e033454680770fba00ba05bcb55250a464c09b84d9081d024e1b581e500f620aa048c63508fa021c07d408f83be17b464f402f805e488c5628767012501fe2f28e490fca172c14a814d0771019e26284c303b501567f4833b0f7901162f68662807317a49fa40338792085c2fb402786fa05da00bc19f118a4802004cfdb001206741f2833f01b50026a1d86d500c2036a000c0170012184c03380170012094c00b803306260024309846f0182000401c80170012184c047801d006601043e4802707ee0c4c3de837704b6161c08e86928083096c0b440278072005c1de80090c26023c019846f0626139400080c1004d00ce00b80090c26023c1de80390002007403682531522297477e86ed03c225f44c389891916309c49a882925ce10cc05f8a8d186a154424a8e4300b5009e4c38c2725ce2624414842b085a0c0417f8d492712107c02340178066011472494a1008a392400b8647062e119400e809d0af9005e01380450fc20a4c30a81e7044a184c724829d00720004061857100fe1a3c00e944b00aa024400b804102c21ef2020c1690d1e045c3e48987184e0404391844f141a010414c4091862a05c40e4855280ab1be432b4045804e50ec07480f9003a009c048809d0429009e077804501f2011400e802700da00e400080551c92184c05b8647062e11940878e410bba11e40b481610f9226144be8b67191603f4549410f823e01b207ecd711b6a2b1202ac7e70afe11bc23280fd0ec1011600e802700aa3924a508045021d0416350869f0436221c4718a4d0b9215642ab84a080ab007401387e7020a01540b14105803a009c08787e70ec60c4c1bb90d1020a33843b08c8908a2047428388f2823f0a9c2978531261d043e00e8039023e25f477e4033806606a207ec3170c8d03e6189934081cf1edc2e740b78c264ea4724403983460c4c01c80b700121f9423780c1942a1d6c2bf406781ce019a05bc1a30072030405b40ed86aa043a05bc313016e50ea060d4a11c9100e60d1803921a23922047c00907c61d6423a808f09ba15fa01cc1a30182039c01c88ca818303041f1824b10ba009c0d1806d001203cc002831306ee096c07c81268183068c00e80270fce0c4c1bb90d10692049c082876101ea048a02ac31304a623ac3de85a50ec201542bd8215057e0b1409982090fee0bec10040b781d24d02048c019062e50ec07494aa8073019c004402d91d60c94207820124f25212013c225005a03b401380e917f24fdc3f3847509b90006193855d06d602dc18980010072018c30980c103ce00743de80ed01fa05f4048865100fe2854101811d082a43041b2823306e605a4533856f25fe34ba08ec3632182525c0e687fe81fb094c01c40c18072184c05b831306d6057407388cb044215fc23493d1018206640a0825104d5019e237828c807302dc189836b00120d241a380e92865000600080e7016e232c0ae82c71c920fac0048193023a00e40c180f506260c9c11083750afe22d42348857013e030407e81a502ea089a000c0b706260dac86880010012019c074834880030dac05b90d11c920c4c0be836b016e43447248039030603d41898001020a1f9c091c5010a0e00743de836308a223ca000c0b721a2392401c818301ea0c4c1b58001024615cc5ef818080030f8c079806306d602dc01c818301ea30fc8688e4906261cb42808b2f000203e60d3816f0ed205a40b6866d02e603d40db83650466094c0c881e301f215440e78527129625540894123816e05cc8688e4906d60f8c01c818301ea30fc0b781230626061478d8365047601fc50a8453034e0004287853b0e4221742a28054830b338405b418386d602dc00e8127a1a23924189825b02d205f4074806704a60c4c8688e4902fa030c12d816f00da46ac0b981910122078c8af81e11226245c6468e0110d624c41ad8fdd00fe049c50a801f034e1da409c417d869215fc2378008812308ec04840b781de02da0bcc1b919a5059e31483d882c71694129816101720024114834d008b011409940b98ec2058a022c8eb04a6151c022404f927e06dc0b681a7000a) (ReplayFast.packedGroup 6 0x1f0c4bf8c2b1286261c49a897d191626145b38aa500ba1f0c4bf8aa50cda23642a88a9f00be085c2d282e880bf2a9433687c312fe23642a885590d3a30ac4a1898516ce001c20188ef111a017c11b807509020b8202fc551154a04c4947877309010176036855d060e0c2c1868a1500be2a7c3118d7122be023c0484039804624fc02e897f185a2ec401c804580460efc184806d0aba30b446c80d519e60cdc2ac8557042e17dc2468855010201741df8987131224d44148f67085a0fe41e48625018d00e6036855d154e2a9437487c312fe261461588d712aa38045b3873b00721cbc6b28b4280731ba455381c50e5e22241f94017801200046b4802d03160074011806d0aba00e4022870324c205a43e1897f130a30ac61688bb16ce250c06a801711b215642ab807f154a017e03682530b4a23ac02f82a101b61d5c09f936f0b3a3d1c007405f91d601b412982a10b4a1a443de820b02d61cac23c8400808b00240008d69005a062c00e8023127e017c02e897f185a2ec4616806d0aae15645448cf3042e17dc003889711ca02740228a948103077c0a5405f927e23644bf805d82d21f0a01cc009000235a4016818b003a008c036803900ba1544546405d8f8a25fc616897d15120efc19b806d1916017446c89e9106100e6000801d001235a401c806c805b00040c58009003a008c03686c1005a1c0c02f89d315460c241df8081183e2b043e285510c4625fc4be8c2d11b2322c679833703e235c47d98443094219fa040ca9100bf0074016800900be018e60f86890f0602cc5aa8055031d00ce33886cf0942213c44d80330511017e016800100120074930806316aa017c05e806d0aa22eb4546407f877e33cc5b482170bee0f6c44b884f051217142e08d7520d9018e0168001001200749308d690316008c02f809f00b9017e5aa86890f0601b4105881123a21cac031852d054101763e2897f11b219c484e8c2d01aa261c49a88bb137e1c0c036855d0d9e1284427889b15120efc144833700671b64177906c805b0004004801d005a307c548802300da15740194045961a2614700897f12aa1bb41748217043215748b9872f08ae2934066857d0e1e030c0b282868067062c3e28d69018225fc6168bb1130e24d44c28e01152a00be37685570ab2357420f91730e5e085c06685f707b60f2446e8629011100b6004800103160074011806d0aba00b4019401980320384346806d1ae2457c23c80f5015a00ba019c7c512fe30b45d889891052261c49a897d19162b045518adb0c46023c2a8830919e60efca128125066e07c47d983db109e035c0f08cf9014d00b60008009003a008c03680330dda00b2019c18b0f8a25fc6168bb1131220a454f940f1ede2b146798f67077e236440a841f006500b602280010316002400e80230f8a25f4645806d1ae211e43118551130e24d4360855d005a2a9c18490e918b61be4594404580020074004806d1ad22a4401cca8d0aa20302017c2490ae900b68b9841f0269002600e800904a6169447591ff081e00b407589bd0fee07242cd848700b900b612991ff11d6169403680b9054e00b48c984650119003618d804c80130074000800903220034011855d06d607941b6809310560c6c20687bd02e61b0410485b300723a5406d400d8012078c00e819102da06dc1c6806d0fd200bc0b781690cda0034466890f125e252c773863501ea068c18d840d06d20d8c119837d0d9205cc3ba81e1092a01fc331400d8aba000400e802300120644017803902da05bc336816903c606dc0368c2b185a068c18d840d1fd2285474a809f1c9208ac0b98045001a085c0618d250d45013e44480dc808b078433685510aba0d64022847d1ae238744898c8d0eea2d9c4988c5306b63f740df9146808b0f6c2018045126232346c38ee7092a03d42d78f8306d1011646e808906b63f7420d403982da05bc336816900da15440db8005034e013c3b4847f08fa00e482e887f113e41944a5896516b625649a6891d039e04e46b2826e8073069c0b78769000a19b40db830706160c340d183db0806103446e888d0072252c4b281cf019a08da01ccc2b12aa336c0858460805f135c02f81a3063638ac346868b081a020421e4009803a0e34000802300da15740c587c512fe26144c38e01126a00bc0048ac1008a017c56188310dda1f144bf8c2d1856025c4e58987126a01b42ae8a8d063610347f48e951c9208ac531835b00720a8c42d88e101d2236434e809b0bed03a60f087c5130e309c4bf88d70aba1edc05b8457149a15fc2e880c3147a04a205bc6ed0f8a26244148987126a25fc61585f50d3e0cb4492409b842e02242fa40478cc619844288543008d011656086ed185a30ac04b89cb12aa2b140e0812f1aba107c27980cd0136085c023830d008a1f5a02fc05f0e522d5204dcac1139630ac7b78ac5038223646ae8f410112156410b82c080ff016c03b843080d71f144be8c8b0b1211f44c48829130e24d44bf8c2b013605e40ec8c328013000400e8023031600bc03687c512fa322c8af80f50aa216244c28b6712fe235c05b816900122b6431a847d00d62a4418d840d0f7a0da47f4807f1d2a19ac119822b11b21b24533830b0eea0372035cad902d224fc3e888d90d920c1c54882331339002600e80b702d200040c587c512fe)))) (q (q (q (ReplayFast.packedGroup 6 0x541f081690142152c41b8851179e159c22e85691742005c64588d7035e021c336879711b20c4420183d90b5e0b84013808f052102862a5897f179e15a44c3893512fa322c54f8623193e194c0e980b514bd021e56186231ae2457c76b865300b1016e0e980b4806b00940078015003a0264381806d0fd200041178a9d0f8225fc4be898711ae24d407688511916271c20b8aaf106e188c6b88c7b0cc217240aa8543087e0812012c01d00da179c04c800f003a1fa4000802501da105a012c01d013201b400785ed01da003c00a8001153a007411787c112fa01b441b8c8b130a2d9c4bf89c7155e188c6b8915f004a2ad441c8ba908fa236407d8311010d00960c3806c801f2a440078099064e000404f8a8b003a01b42a5805b12fe26144be8987179e2d9c64589351742159c2b481af08ba093c5448851106e00942c18035152619b446c831108060a442d78c54806b1e0c3448e76804b02fc5468d7522d23ecc0a2400f9522027400e809900da152c04f83e3062a05c40e480350b06040c25591a10ffe05a400783f70f8237ec288897f130e2624012845f179e24d44148569018644e41a4821106d62a4c064866d04f609fc2b68246806b027400e809900da152c04f805b12fe26144be898718562f3c5b38c8b126a005c5d085670ad206bc22e80c32272084401a8169017e2a34549885122d23ecc3368649093900d61f1801d062a05c401a409f813a00742f3806c81330074000809f002a0c4c193806d015602645598adb1546179c2a5809112fe2f3c2b3809b11b224fc0268ac10c46028a04dc5e70622041c18784c1098a097204cc32701560c4c03680a1012225fc61586ed0132030c98f821101350286055806d0fd2271c55b822f153a19bc3e0897f130a30ac46b89551c022d9c0508417009a2ad4a2687691686170c2df81391aca0412050c7c112fe30ac68a897d083e19bc4e3806d05da20dc188811b0f8225f464589c700da17b42f480bb0ed22ad40268aaf04d235c200ac313003a00041f1840d002a07ba04fca91003a01b437687c1130e24d44be89851c0225fc5e7809d0a962e8404f8837152a1bb42a585e71bf61174428872f05da0c441f680a0813f2a5404f8a88814303340d783c8813f0074036809d0a960bb41838d5d04220f8c89c8afb0186486a04ec0011515026e59a825b127d024602087c0811b2f3c7d38bcf0a96159c22e909d10820212008c5f90021022646b854b0b920214262800910e102162a58bcf010901f63e2807d1df9015661580550e762f3c337851b0b3e2364186825f0ad60cc4951408591ae15a4138908080ab1ce402a407ba8a24f2a031ce550f420abc1e793d680b7093c3e040558e7604aa01ec54b0be64ed2016c6ff072900ae1d380278f420f2c3d540178a963bca000c00100561d3c106400986160952000c02d002e05b4013816f0cda000400e8023001203cc1df830900da06dc0b4805506da05cc01e819103c6154446c88a1113e21fc4a58965114a22f45ad8fe300c20d6402d83f905c21dd411a81c708fa3d5c36c405b8cda154446c894b00b5015600b802702d200b4000801d00460024079816d00da015402e8fe90b4a0a3c17e8d41039101860a993d880bb05bc33683bf061206dc0c881e30aa22364450887f119a252c4528b5b1ece02047f1835900b713bc02d8741079606fc1d385af08fe315202dc66d1142229446c89651296419422d87b100b61e8427485c880ab005c0138169005a05b40b7866d00020074011800901e60efc03681b7000a069c3b48055007a05cc0f082530b4a365405c830100c221a407087bd0d2607a419f857d08ae336c49e894712a622cc7618cff018a02c202ac16f061206dc0c881e30aa24174450889f119a22944ab8f671fc6044a013c001003a008c00b802703ca0db403f4027803a005c02a890f004e07440d18c1f03c60644360806d00f6273423c8e8c804f005c000801d004600240798055119a24bc0168c1f004e22bc45488bf00c6256402e402781e60efc0408c1f004d02061fc9068804f05b418483bf066a086419b81e31ece06dc013817303c2031a03fc02702e501d614d83d880ab1b04000801d0046005c00480f311ae25540168c1f00f601540e8805c80ab307c3c18689016601544e6405f84e61c5202ec06d032215440f18fe3036e00140d380270462158c0b9858102320b4c7358112805b068c00bc00900020074011806d0aba062c016801715462b6418483bf02d21f0c5b4897f130a25f44c38989185a22ec34e8e0116ce322c49a882919e63d9c548805d00be342467c82b305520fe40f0808507420bac42a906c80bf19ac67980c3077e01b402f87bd01c204548f18a670b520424770405f9582188c7d9811480bb3d9c1df830913a647ac265855900ba17dc02283c90566021202ec551158207ac0f686cd074211e42e285c11b560ec2022c3db1c1500e61df8309185a22ec34e88d919e60cdc5ac839d0ab217140a885c103da35d42468855285900ce18485f70db2225c1e382a2802f005c01680010316002400e802300da157401c870302d21f0c4bf897d130e30ac61688bb191624d44a1805d06120efc02280d5066e19cc336803302aa478c0508b5914d2457c1fb837d10623b74173405d8002007403680230012062c016803902d2) (ReplayFast.packedGroup 6 0x243968005066a07a41de83bf01e60c6c2068c49148a05c4034827303921c8c0fd868f0466051a00ac01d00160004007802300da06240d18c1f0bce06440f190ef00fd004e06983d1212d002e00e800f0316006400980370046002c00a87c48023179c428854b0ace188c8af901d0022039411a825c802b2614700806d12fe2f3c5d08ad9130e24d40d785e71ee6152c2b3816910a2001c4c4882916ce25f400a802d0e0600a2003c6770cf2100c00385af11ca3e6a016c06d179e3cb4533854b11b247ac18381f5154500a64bf8bcf0a96179c2b3803d130e24d44be8c8b11ae2b0401a862318f640748f580110a26172200ac169179e152c2f3856715b200f45d08adb0fa224fca1291e91686022481b8859227e018a005c013001e062c00c801d004601b43e2897f179e00f42a58987126a30b40b485e7243606bc7b9856706a233cc00a802901aa002a014cbcf0a96179c2b3845d002e00f45d088d70012023443888f50c4a025200acbcf007a2e8402a40138002003c0c580190f8a26244148987126a309c4c28b671c0225fc45d8c2d006e0074011806d0fd2271c5598839156a1ba400987b7082e15642ab80d5005e2adc014801503be17b441e83d10cc6214426583350b8a00b403b8217112a0a22014c9c700da069431481d900c207240538a9d040e12441ed40158002007403689c7001e008c3f48417005e2adc61687b701aa155c37488bb002a2a74679803907f2085c1e280330a7a0f2200ac001003a271c01481bf0029004e0008ab300322ad43748839001e062c3e289891052261c49a898516ce0074011806d0fd2004c0ef85ed107a0f443318851099618a48f580768027000400e800f0046062c01b801900261f12014c4e51eae47fc3b38206802b103418d882f0b5e36e4119836901ea042453081e1008604b2009c97f130a38044be8c8b130e24d4559806d1856271c55a86e9185a025c00a8aaf002620e44c4882911ae427401488d923d60c3402581a500e201cc31481d9039202dc7ee820702560ef41ed842d087218da025c97f213a261c49a89851c0230ac02587410a7a222403a404b931220a44c28b6712fe235c09581bf10da0f6c2d781571b72315423d843f0f420e9c07182df086100566168c2b1566025c55a86e91072271c03686231ae2023c035847d1eae0a8c004801480272acc37489c7156e004c0294019806e003c0c5801d00da000436080410032012c3e2897f12fa261c5e788d7191624d40d78027183e2b02025c0190002007401b800f0082062c011804b0f061a24722802300da062c3e2897f185a30ac04b800b8f8a25fc5e7803d1856002c84e90e9061a097c0bf404b808201b43e2897f179e261c49a897d1916235c36085e71e5a486c0d785670ed6009c6ae8ac51ef629aa00cc001003a00dc0208019156501063f48c1f082d0066000800f031600743e2897d191601b400c8243139a11e46b88aaf029e05ec94240199916008c55b866f05da50941838a9d009a10341218aaf09ae012c00c843c806f003c00e800100da00dc2a58a8a806f008c0368a8b031626fc54887c512fe30b4615909d049e179c04b881c806b261c49a897d191625fc5e780f11581002e3da87c512fe30b45e7801701aa4274338826d06721a5c005402b8612152c0db81cb113a22f44ab890100c200f4089402990722ad48f58a9c802b20e446c400f80020074015800f005200d2007c02b003a00040078189064e05b401a8313009a029400a816901e603b4036816f0a9619b40db81a70ed2148401b81df078601040b981a10093080401840378bce152c01b892f125a25543018629022500de2f381af10a200da020c5e70a9605440da80cf007f38d441f403782261e84678402d8c4a059a015c035005a003c000818902da064400e806d0bce078c01b816f0cda04f401a801501e6152c0db8377008200ac38180b3007e05cc024806509ca1d5402d91690cc6214402c81d30796013c478891d0d4d016e2f3854b064e24c4497892d1c6a323446b80d90ad204847f18f0080b3007403680010312179c2a581b70cc621440e98143009e24744b385c90f5612fc037404f9c6a323406f403f8cda179c09e854b015e363422f8931125e24cc4968c8d0222380441b915f02761d0c027402b834e00140b6806d0bce19b42a581b700821da42908e1d0c0611fc4968963035e45a4066802a806f00d412d801c806b003c0d1402986ee08b403c835d25f900964c3893512fa322c4bf88d7179e2b0c0d78026801f003c0168024804f179c2b385690c4635c48af8ed70ca6407402c4025801e00943418dd70dfe00a2012c00f004a056477e4025804e009400e80350b0601b404e809f12fe26144c38b67126a2a542a58bcf0ace2e840d78a8915261bac4288db520ba10dc1888290806b009c012801d00da027404f800f0d2a01f42a5897f179e159c5d08987126a25f46458a95151202fc5468a930cea417404d9169203a00dc1204027813a003c00e806d07c60c5457f921b018600fa012c01d001e027404f806d004a25fc1308efc804b152c5e7927d0acd003e00e8099001e03b4000801d001e00945598091130e24d403685e70a962b043118c9f00b60ec2012c00f003a02640768035003a01b40128099001e02444bf8987126a25f44c28b671c02)) (q (ReplayFast.packedGroup 6 0x563da870912ae257471a94cf056d004e206831b004601b41b5836d06c605cc8f280f522be0642001c00300020074036800f0046001c0c4801f071a00240088965125e06bc2f388510d2a008400d8025034e00142a581b70cfa00b444e81ed2201000e000801d00da003c01180070312007c1c680090022259449781af0bce214434a802100360094206831b034e152c0db80130006032c7d390971202242c0498953116619d43b4810b1025004e0d380130cf60052012c7b5061a0c2c00a401b80da069c00285e703be00f406991691202242c0f18953031a307c2e38ec302dd00560d380050bce152c0db801480231a540c48021034e01b42f3854b179e3cb42b4817300220c0400d832b004a06ac81e81ae804b0c2c1c681a700da179c0db80890c4a009200dc06d05ee006c0b7402580da152c5e785691f4e25541c681a7000a06dc3da8331011221d431082772446076c3b384c50e0d004603685e70a962f3c01e895511ae0084206831b071a069c00281b7002207a4012862903b206bc2e58939029a06c4414843d085a0dac69140258cfa01b4014827305020eec3f9871e804301b40d380050bce06dc1de83d1079e3124522814d04e6008449781af004a0e3403681a7000a152c0db802d0cea19ec33e816f001a002a016c87f12b200a638482e50e1d00962a5830d06160cbc05885691dd6039a010c38d00da235c4aa8011210219f431094710e11007e00381a280330efc2f3854b179e22ec46b8061073a09f41428283021a189440b40158162004c00a854308b23dc471a84f8802b06fc16483d910e61dbc0ab87070f32173a009c1a7000a06dc1f681db05460bfc3b785430f5900462a58bcf0ad2159c7d388d700223dc4010400b8bce06dc0c881e318f6002c48e890f125e38d407840118a962f3c46b8fa70ad20fb405888710365002e5e780851f4e2102003c001001e0074011836f0f8a261c49a897d191626145b3897f185a2f3c00580090d2a01b400980150a96486c79685e7035e032c2b384570032001c3a786831f9e057c35b821119e60cd41de8fd5003e00440418a9f09fa297c08484ff055a06540cd810128f61c940f989d8803f0074007802306de1f144bf8c2d00122f3c03680150a96179c2b38457000e3f3c1088cf30d0600640058e2b1549001e00e800f00460dbc3e2897f179e01b400a854b0bce159c90d80cb130e24d40d78c2d00262ebc4c28e0100121a54003800f003a008c1b787c5130e24d403680150bce002c4bf80130a96214400c921b019606bc5e78f2d185a2ebc5718a69004a3d0446c867d07da0f2416780488033003c00e802306de1f144bf806d002a30b40098baf0016002434a87c512fe2f3c2a585e70ace486c0658987126a06bc4c28e011526001e375800711b10056007801d00460dbc3e2897f185a004c4c28b671c02002c004809d0032007c00a40278dde002200fc0090d060074007802300020efc7158a9c803300040ff8ab5001e30b400e802306de2ebc004869500da1fa48d38ab7258207dc09c905d1e8208cc20b855900322a741df8cf32282011200cc01d00120c6c20681bb1c55005619a82110749004e007801d00460dbc3e289891052261c49a897d191626145b3897f185a2f3c005806d0fd20c1c3da87b706120c2c009807b24363cb42f38ba1035e0cbc00c8851002a0bfc89f842b07ee0b8c0fb8a6923ca009200cc1af0bce2a4c42880150dd6132a009c3070012000455a81ff00262fdc55b4013803a003c011800115160c2454e840d060e00240368b4304660da407a915f155e07e43de400b8026007460f806d001e008c1b787c512fe2f3c005854b130e24d44be8c8b11ae1b040048f2d035e009c17b8a62802f002400e874f0075004e00e806d001e008c1b787c512fe2f3c0058ba1007a152c4c38935130a380400486952436179c0d780cb0ace115c0098a9510a2005c7a088d90cfa100c1ed83d904820bfc3b787ad0a86097200bc01d00da003c011836f0f8a261c49a85e710a225fc5e7854b0ace486c06581af174200f44c48829130a38044aa88d70fd20c1c3da8d6906120c2c42c8089002a0bfc3b78433085619741fb87ad02161cd401040158b1e01dc7cc401380121d3c122400b8002003c00e802306de1f144be8c8b001201b404e8c1f00822abc311875d0b110026005816d002a007403680010312003c0118169034600241b5836d02e6004c487892f1296070c2f38851035e05bc00b866d036e06440f1813d22de198c0e980df120e2d6c1ac81210939004e005801d001e008c004800100da05b400a816f0cda06242f3854b179e15a419588d88013000400e806d001e008c005816d002a05a40d181890bce152c3f48009119a243c497894b12ca06bc4288019003e077c41e83d1002610cc18480fe803f01b42f381af02de005c014801f038605ca00bc74108be411c00b401f8bce152c0f080d10c3e06f467c801e805301b442881b70fd20c240798029244618841008661059e150c03b815b008d00a618381b70ece36e47ab82330f4243d43d581c90009006603685e70322078c02e90ef22be03cc0b980f50636103475e4009803a0004036800f0046002c0b6801502d2068c0b7866d0312179c2a581b718562f3c6168359007a005c7d3856705461c5c1a8845d04be) (ReplayFast.packedGroup 4 0x2e0c480f30612179c0db801506da05cc0058013008d00562f383bf0612152c0db90970102034402381730027070c0f1400d877e179c0ef803d01a6054401f400b82de0bfc3ba88890f5a070c2a1819101521b0c6b84005803a003c0118007003e000c013806d00121d3c00081890bce152c5e788d70ace3cb422b817309fa12fc27d85c90116078a001c01d00da00040038189003e179c2a581b70012003c0118005034e000c0798309077e0044005830104fa004c466892f001a214484b808107b2032c00a84030426213419a401580da069c002867b098a501c387401384fa0c041df8309036e2f3c45d895510ea3e9c1ce821307f2019c2704011835e018445c892c801700740078023000e000c07983bf0612069c002806d0002062400f85e70a9606dc004800b119a24bc00690970102034402381730c42078c60f8030801b01b4011836d02e60bdc0b786750ed2070c015400b861201b42f3854b036e2f3c46b8955007a3e9c00c83f90fe63b0c2e4816f183e078a001c01d00da001c0d380050002062400f85e70a96002434a800f00461fa41c6802100222334487892f035e214400d801300060c04215807705c609dc00a90970196009433e838d00da069c002854b036e009433a867b02de1234006887302ae002a012d4070e11))) (q (q (ReplayFast.packedGroup 3 0x70c0c881e3016600546b8866311ba237c21283a70b5e016413a86c510f10056003801d001e008c000806d0312007c001801702de009c0798005119a243c49787d300121a543a7868312ca002c009836d02e60dac15280510612179c2a5819103c602cc6b893ad08c60164361906a80270c042f3885100220efc184854b212e0204215843301a2032c1fb8173001a09e4109884d169500360db81db086a038400691e5032100362a58d211dad002e0368023031203cc00683bf06121c0c2f3854b036e002c3a6854309ea13ac2788ed70cc2159c0e981e1032218844808173021222e445f85cf029a0404392805f0ffd) (ReplayFast.packedGroup 2 0x78c33181d3084a013c904400d860201b42f3885101e600441df830902de152c84b8081085610cc30f8b4b01960fdc0b988a90af20032009c0070fa6000400e800f00121a5400f80030e9e1a0c00b8027000a2334487892f12ca002c18082a500a201b40c485e710a2008c079801102de004c1b5836d02e6)) (q (ReplayFast.packedGroup 1 0x2434a801d001e008c03687d3003e179c001874f0d06005c01380f306120efc00288cd121e24bc4b2800b00260acc155800d06d60db40b981c30322) (ReplayFast.packedGroup 0 0x15c00080070312)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2209013 : (runProg 6 (evenMask 217) (s2209013,get4 s2209013 0) p2209013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h27 h32 h44 h48 h56 h58 h59 h61 h84 h100 h105 h120 h122 h123 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2209013 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3291 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z826 65),Z3952,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1544 32),(R u48 Z2345 48)⟩,⟨⟨(R u71 Z309 71),Z3488,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1017,Z4058,Z1017,Z1017⟩,(R Z1768 u36 36),(R u121 Z2516 121)⟩,⟨⟨Z503,Z3707,Z503,Z503⟩,(R u56 (R u32 Z1178 32) 56),(R u70 Z1941 70),(R u100 (R u84 Z2693 84) 100)⟩,⟨⟨(R u6 Z644 6),Z3860,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1411,(R Z2169 u122 122),Z2824⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3331,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z873 84),Z3976,(R u84 Z873 84),(R u84 Z873 84)⟩,(R u32 Z1589 32),Z2382⟩,⟨⟨(R u1 Z370 1),Z3534,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z4081,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1830 100),(R Z2563 u58 58)⟩,⟨⟨Z530,Z3746,Z530,Z530⟩,(R u121 Z1260 121),(R u7 Z1977 7),Z2745⟩,⟨⟨(R u70 Z679 70),Z3882,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1453 u61 61),(R Z2221 u123 123),(R u56 Z2869 56)⟩⟩,⟨⟨⟨Z141,Z3382,Z141,Z141⟩,⟨(R u84 Z931 84),Z3998,(R u84 Z931 84),(R u84 Z931 84)⟩,(R u1 Z1655 1),Z2419⟩,⟨⟨(R Z417 u105 105),Z3602,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1095 70),Z4125,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1860,Z2594⟩,⟨⟨Z574,Z3778,Z574,Z574⟩,Z1301,(R u56 (R u48 Z2019 48) 56),(R u56 Z2765 56)⟩,⟨⟨(R u71 Z720 71),(R Z3910 u27 27),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1483 32),Z2283,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3432,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u84 Z995 84),Z4021,(R u84 Z995 84),(R u84 Z995 84)⟩,(R Z1715 u36 36),(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨Z457,Z3635,Z457,Z457⟩,⟨(R u7 Z1129 7),Z4152,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1901 u69 69),(R Z2645 u123 123)⟩,⟨⟨Z610,Z3823,Z610,Z610⟩,(R Z1370 u123 123),Z2124,(R Z2802 u120 120)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3934,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1513,(R (R Z2327 u105 105) u125 125),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z834 65),Z3960,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1571,Z2360⟩,⟨⟨(R u71 Z313 71),Z3496,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),(R Z4063 u27 27),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1775 100),(R u121 Z2525 121)⟩,⟨⟨Z510,Z3713,Z510,Z510⟩,(R u57 Z1223 57),(R u70 Z1949 70),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z651 6),Z3864,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u84 Z1421 84),(R (R Z2191 u44 44) u59 59),Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3339,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z882 84),Z3980,(R u84 Z882 84),(R u84 Z882 84)⟩,(R u32 Z1601 32),(R u48 Z2386 48)⟩,⟨⟨(R u1 Z379 1),Z3563,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z4087,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1837 100),Z2570⟩,⟨⟨(R Z550 u44 44),Z3756,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1270,(R u71 Z1993 71),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z691 7),Z3886,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1460,Z2253,(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3388,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z939,Z4004,Z939,Z939⟩,(R u65 Z1670 65),Z2424⟩,⟨⟨Z428,Z3613,Z428,Z428⟩,⟨(R u70 Z1102 70),Z4130,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1875 u5 5),(R Z2616 u59 59)⟩,⟨⟨Z578,Z3784,Z578,Z578⟩,(R Z1318 u122 122),(R u57 Z2067 57),Z2770⟩,⟨⟨(R u71 Z727 71),Z3918,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1488,(R Z2297 u61 61),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3437,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u84 Z999 84),Z4026,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1724,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z466,Z3644,Z466,Z466⟩,⟨(R u71 Z1142 71),Z4157,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1912 6),Z2649⟩,⟨⟨Z618,Z3829,Z618,Z618⟩,(R Z1374 u123 123),(R (R Z2140 u44 44) u58 58),(R u56 Z2807 56)⟩,⟨⟨Z792,Z3938,Z792,Z792⟩,Z1525,(R u48 Z2331 48),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z845,Z3966,Z845,Z845⟩,Z1576,Z2365⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3505,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,(R Z4070 u27 27),Z1035,Z1035⟩,Z1783,(R u121 Z2532 121)⟩,⟨⟨Z519,Z3719,Z519,Z519⟩,(R u57 Z1235 57),Z1958,(R Z2726 u61 61)⟩,⟨⟨(R u70 Z664 70),Z3874,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1430,(R Z2196 u59 59),(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3353,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,(R Z3986 u27 27),Z896,Z896⟩,(R (R u32 Z1612 32) u64 64),(R u48 Z2390 48)⟩,⟨⟨(R u1 Z386 1),Z3569,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1074 6),Z4114,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1843 100),Z2579⟩,⟨⟨Z555,Z3760,Z555,Z555⟩,Z1277,(R u71 Z2000 71),(R u56 Z2755 56)⟩,⟨⟨(R u7 Z700 7),Z3900,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1471,(R u100 Z2263 100),(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3413,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u84 Z980 84),Z4010,(R u84 Z980 84),(R u84 Z980 84)⟩,(R u65 Z1682 65),(R Z2430 u112 112)⟩,⟨⟨Z437,Z3617,Z437,Z437⟩,⟨(R u7 Z1113 7),Z4135,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1883,(R Z2620 u59 59)⟩,⟨⟨Z590,Z3791,Z590,Z590⟩,Z1349,(R u57 Z2076 57),Z2785⟩,⟨⟨Z735,Z3922,Z735,Z735⟩,(R u32 Z1493 32),(R Z2302 u61 61),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3445,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u84 Z1003 84),Z4031,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u100 Z1731 100),(R u57 Z2496 57)⟩,⟨⟨Z472,Z3661,Z472,Z472⟩,⟨(R u71 Z1150 71),Z4165,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1921 6),(R u100 Z2676 100)⟩,⟨⟨(R Z627 u69 69),Z3835,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1391,Z2156,(R u56 Z2811 56)⟩,⟨⟨(R u1 Z802 1),Z3942,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1530 u96 96),Z2335,(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3323,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3970,Z863,Z863⟩,(R Z1582 u96 96),(R Z2377 u112 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3522,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,(R Z4075 u27 27),Z1043,Z1043⟩,Z1798,Z2548⟩,⟨⟨Z525,Z3733,Z525,Z525⟩,(R u121 Z1252 121),(R u7 Z1971 7),Z2736⟩,⟨⟨(R u70 Z673 70),Z3878,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1445,Z2214,(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3375,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z925 84),Z3994,(R u84 Z925 84),(R u84 Z925 84)⟩,(R u1 Z1647 1),Z2395⟩,⟨⟨(R u65 Z402 65),Z3589,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1086 70),Z4120,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1849 100),(R Z2589 u122 122)⟩,⟨⟨Z562,Z3764,Z562,Z562⟩,(R Z1293 u58 58),Z2005,Z2759⟩,⟨⟨(R u7 Z706 7),Z3904,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1479 u125 125),(R Z2272 u112 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3424,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u84 Z988 84),Z4014,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1698,(R u48 Z2437 48)⟩,⟨⟨Z450,Z3625,Z450,Z450⟩,⟨(R u7 Z1122 7),Z4147,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1890,Z2639⟩,⟨⟨(R Z602 u5 5),Z3806,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1354,(R u57 Z2083 57),Z2796⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3928,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1499,Z2317,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3458,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1009,Z4053,Z1009,Z1009⟩,Z1746,(R u57 Z2503 57)⟩,⟨⟨Z481,Z3670,Z481,Z481⟩,(R u71 Z1156 71),Z1926,(R u100 (R u84 Z2683 84) 100)⟩,⟨⟨Z633,Z3841,Z633,Z633⟩,Z1404,(R Z2165 u105 105),(R u56 Z2815 56)⟩,⟨⟨(R u1 Z811 1),Z3948,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1536 32),(R u48 Z2340 48),(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 (R (R Z3311 u112 112) u120 120) 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z828 65),Z3957,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1549,Z2346⟩,⟨⟨(R u71 Z310 71),Z3489,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z4060,Z1019,Z1019⟩,(R Z1769 u36 36),(R u121 Z2519 121)⟩,⟨⟨Z504,Z3708,Z504,Z504⟩,(R u84 Z1190 84),(R u70 Z1944 70),Z2700⟩,⟨⟨(R u6 Z647 6),Z3861,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u84 Z1415 84),Z2170,Z2843⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3333,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z875 84),Z3977,(R u84 Z875 84),(R u84 Z875 84)⟩,(R u32 Z1592 32),(R u48 Z2383 48)⟩,⟨⟨(R u1 Z373 1),Z3538,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1055 u69 69),Z4083,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u100 Z1833 100),(R Z2565 u58 58)⟩,⟨⟨Z533,Z3749,Z533,Z533⟩,(R u121 Z1261 121),(R u7 Z1978 7),(R Z2747 u125 125)⟩,⟨⟨Z682,Z3883,Z682,Z682⟩,Z1456,(R (R Z2222 u105 105) u123 123),(R u56 Z2871 56)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3384,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z933 84),Z4001,(R u84 Z933 84),(R u84 Z933 84)⟩,(R u1 Z1656 1),Z2420⟩,⟨⟨Z421,Z3603,Z421,Z421⟩,⟨(R u70 Z1097 70),Z4126,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1866,Z2597⟩,⟨⟨Z575,Z3780,Z575,Z575⟩,Z1307,(R u56 (R u48 Z2025 48) 56),(R u56 Z2766 56)⟩,⟨⟨(R u71 Z721 71),Z3911,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1484 32),Z2287,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3433,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u84 Z996 84),Z4022,(R u84 Z996 84),(R u84 Z996 84)⟩,(R Z1716 u36 36),(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨Z459,Z3639,Z459,Z459⟩,⟨(R u7 Z1130 7),Z4153,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1902 u69 69),(R Z2646 u123 123)⟩,⟨⟨Z612,Z3826,Z612,Z612⟩,(R Z1371 u123 123),Z2126,(R Z2803 u120 120)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3935,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1514,(R (R Z2328 u105 105) u125 125),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z835 65),Z3961,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1572,Z2361⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3498,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1031,(R Z4066 u27 27),Z1031,Z1031⟩,(R u100 Z1777 100),(R u121 Z2528 121)⟩,⟨⟨Z512,Z3715,Z512,Z512⟩,(R u57 Z1225 57),(R u70 Z1950 70),Z2723⟩,⟨⟨(R u6 Z653 6),Z3866,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1424 u96 96),(R (R Z2193 u44 44) u59 59),Z2847⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3341,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z884 84),Z3983,(R u84 Z884 84),(R u84 Z884 84)⟩,(R (R u32 Z1609 32) u64 64),(R u48 Z2387 48)⟩,⟨⟨(R u1 Z382 1),Z3564,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1067 6),Z4088,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1839 100),Z2573⟩,⟨⟨(R Z551 u44 44),Z3757,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1272,(R u71 Z1994 71),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z694 7),Z3896,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1462,(R u100 Z2257 100),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3390,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z942,Z4005,Z942,Z942⟩,(R u65 Z1673 65),Z2425⟩,⟨⟨Z431,Z3614,Z431,Z431⟩,⟨(R u70 Z1103 70),Z4131,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1876 u5 5),Z2617⟩,⟨⟨Z579,Z3786,Z579,Z579⟩,(R Z1319 u122 122),(R u57 Z2070 57),Z2771⟩,⟨⟨(R u71 Z729 71),Z3919,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1490,(R Z2299 u61 61),(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3439,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u84 Z1000 84),Z4027,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1725,Z2488⟩,⟨⟨Z468,Z3645,Z468,Z468⟩,⟨(R u71 Z1144 71),Z4159,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1915 6),(R u56 Z2652 56)⟩,⟨⟨Z619,Z3830,Z619,Z619⟩,Z1375,(R (R Z2141 u44 44) u58 58),(R u56 Z2808 56)⟩,⟨⟨(R u1 Z795 1),Z3939,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1526,(R u48 Z2332 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z850,Z3967,Z850,Z850⟩,Z1578,Z2372⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3517,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,(R Z4071 u27 27),Z1037,Z1037⟩,Z1784,Z2537⟩,⟨⟨Z521,Z3721,Z521,Z521⟩,(R u121 Z1246 121),(R u7 Z1962 7),Z2729⟩,⟨⟨(R u70 Z667 70),Z3875,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1434,Z2201,(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3359,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3987,Z898,Z898⟩,(R (R u32 Z1613 32) u64 64),(R u48 Z2392 48)⟩,⟨⟨Z391,Z3570,Z391,Z391⟩,⟨(R u6 Z1076 6),Z4116,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1846 100),Z2583⟩,⟨⟨Z556,Z3761,Z556,Z556⟩,Z1283,(R u71 Z2002 71),(R u56 Z2756 56)⟩,⟨⟨(R u7 Z701 7),Z3901,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1476 u125 125),(R u100 Z2264 100),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3415,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z981 84),Z4011,(R u84 Z981 84),(R u84 Z981 84)⟩,(R u65 Z1685 65),(R Z2431 u112 112)⟩,⟨⟨Z440,Z3618,Z440,Z440⟩,⟨(R u7 Z1116 7),Z4137,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1884,Z2623⟩,⟨⟨Z596,Z3801,Z596,Z596⟩,Z1350,(R u57 Z2078 57),Z2786⟩,⟨⟨Z739,Z3925,Z739,Z739⟩,(R u32 Z1494 32),Z2304,Z3158⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3446,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,(R Z4048 u27 27),Z1004,Z1004⟩,(R u100 Z1733 100),(R u57 Z2497 57)⟩,⟨⟨Z473,Z3663,Z473,Z473⟩,⟨(R u71 Z1152 71),Z4166,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1923 6),(R u84 Z2677 84)⟩,⟨⟨(R Z628 u69 69),Z3837,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1394 32),Z2158,(R u56 Z2812 56)⟩,⟨⟨(R u1 Z804 1),Z3943,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1531 u96 96),Z2336,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3325,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z866 u20 20),Z3973,(R Z866 u20 20),(R Z866 u20 20)⟩,(R Z1583 u96 96),(R Z2378 u112 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3524,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,(R Z4076 u27 27),Z1045,Z1045⟩,(R u100 Z1827 100),Z2551⟩,⟨⟨Z526,Z3735,Z526,Z526⟩,(R u121 Z1255 121),(R u7 Z1973 7),Z2738⟩,⟨⟨(R u70 Z674 70),Z3879,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1449,(R (R Z2217 u105 105) u123 123),(R u56 Z2862 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3376,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z926 84),Z3995,(R u84 Z926 84),(R u84 Z926 84)⟩,(R u1 Z1649 1),Z2399⟩,⟨⟨(R u65 Z405 65),Z3591,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z4121,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1850 100),(R Z2591 u122 122)⟩,⟨⟨Z563,Z3773,Z563,Z563⟩,(R Z1294 u58 58),Z2011,Z2760⟩,⟨⟨Z709,Z3907,Z709,Z709⟩,(R Z1480 u125 125),Z2276,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3425,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u84 Z991 84),Z4016,(R u84 Z991 84),(R u84 Z991 84)⟩,Z1699,(R u48 Z2439 48)⟩,⟨⟨Z451,Z3629,Z451,Z451⟩,⟨(R u7 Z1124 7),Z4148,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1892,(R Z2641 u123 123)⟩,⟨⟨(R Z604 u5 5),Z3808,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1360,Z2086,Z2797⟩,⟨⟨(R u32 Z751 32),Z3929,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1500,(R (R Z2323 u105 105) u125 125),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3462,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1011,Z4054,Z1011,Z1011⟩,Z1758,(R u57 Z2505 57)⟩,⟨⟨Z487,Z3674,Z487,Z487⟩,Z1158,(R u70 Z1935 70),(R u100 Z2687 100)⟩,⟨⟨(R u6 Z635 6),Z3854,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1405,(R (R Z2166 u105 105) u122 122),Z2817⟩,⟨⟨Z814,(R Z3949 u27 27),Z814,Z814⟩,(R u32 Z1537 32),(R u48 Z2341 48),(R u128 Z3247 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u128 (R (R Z3312 u96 96) u120 120) 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z3958,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1550,Z2348⟩,⟨⟨(R u71 Z311 71),Z3491,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z4061,Z1022,Z1022⟩,(R u100 Z1773 100),(R u121 Z2522 121)⟩,⟨⟨Z506,Z3710,Z506,Z506⟩,(R (R Z1213 u96 96) u120 120),(R u70 Z1946 70),Z2707⟩,⟨⟨(R u6 Z648 6),Z3862,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u84 Z1416 84),Z2181,Z2844⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3335,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,Z3978,Z878,Z878⟩,(R u32 Z1593 32),(R u48 Z2384 48)⟩,⟨⟨(R u1 Z376 1),Z3539,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1057,Z4084,Z1057,Z1057⟩,(R u100 Z1834 100),(R Z2566 u58 58)⟩,⟨⟨Z539,Z3752,Z539,Z539⟩,Z1263,(R u71 Z1988 71),(R Z2748 u125 125)⟩,⟨⟨Z686,Z3884,Z686,Z686⟩,Z1457,(R u100 Z2251 100),(R u56 Z2875 56)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3385,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z935,Z4002,Z935,Z935⟩,(R u1 Z1659 1),Z2421⟩,⟨⟨Z424,Z3610,Z424,Z424⟩,⟨(R u70 Z1099 70),Z4127,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1869,Z2604⟩,⟨⟨Z576,Z3782,Z576,Z576⟩,Z1312,(R u100 Z2038 100),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z723 71),Z3912,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1485 32),Z2289,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3434,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u84 Z997 84),Z4023,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u100 Z1721 100),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z460,Z3641,Z460,Z460⟩,⟨Z1132,Z4155,Z1132,Z1132⟩,Z1905,Z2647⟩,⟨⟨Z613,Z3827,Z613,Z613⟩,(R Z1372 u123 123),Z2135,(R Z2805 u120 120)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3936,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1516,Z2329,(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z837 65),Z3962,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1573,Z2362⟩,⟨⟨Z315,Z3500,Z315,Z315⟩,⟨Z1032,(R Z4067 u27 27),Z1032,Z1032⟩,(R u100 Z1778 100),(R u121 Z2529 121)⟩,⟨⟨Z513,Z3716,Z513,Z513⟩,(R u57 Z1226 57),(R u70 Z1951 70),(R Z2724 u61 61)⟩,⟨⟨Z656,Z3868,Z656,Z656⟩,Z1428,(R (R Z2194 u44 44) u59 59),Z2849⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3351,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z886 84),Z3984,(R u84 Z886 84),(R u84 Z886 84)⟩,(R (R u32 Z1610 32) u64 64),(R u48 Z2388 48)⟩,⟨⟨(R u1 Z383 1),Z3566,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1069 6),Z4089,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1840 100),Z2574⟩,⟨⟨(R Z552 u44 44),Z3758,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1274,(R u71 Z1997 71),Z2753⟩,⟨⟨(R u7 Z695 7),Z3897,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1466,(R u100 Z2258 100),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3410,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z950,Z4006,Z950,Z950⟩,(R u65 Z1676 65),Z2427⟩,⟨⟨Z433,Z3615,Z433,Z433⟩,⟨Z1105,Z4133,Z1105,Z1105⟩,Z1880,(R Z2618 u59 59)⟩,⟨⟨Z580,Z3787,Z580,Z580⟩,(R Z1320 u122 122),(R u57 Z2072 57),Z2778⟩,⟨⟨(R u71 Z730 71),Z3920,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1491,(R Z2300 u61 61),(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3441,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u84 Z1001 84),Z4029,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1727,(R u57 Z2490 57)⟩,⟨⟨Z469,Z3649,Z469,Z469⟩,⟨(R u71 Z1146 71),Z4160,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1918 6),(R u56 Z2658 56)⟩,⟨⟨Z622,Z3832,Z622,Z622⟩,(R u32 Z1387 32),(R (R Z2143 u44 44) u58 58),(R u56 Z2809 56)⟩,⟨⟨(R u1 Z798 1),Z3940,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1528 u96 96),(R u48 Z2333 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3320,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z852,Z3968,Z852,Z852⟩,Z1579,Z2374⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3519,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1039,(R Z4072 u27 27),Z1039,Z1039⟩,Z1786,Z2541⟩,⟨⟨Z522,Z3722,Z522,Z522⟩,(R u121 Z1249 121),(R u7 Z1965 7),Z2732⟩,⟨⟨(R u70 Z668 70),Z3876,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1439,Z2203,(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3372,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z911,Z3988,Z911,Z911⟩,Z1640,Z2393⟩,⟨⟨(R u65 Z396 65),Z3581,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),Z4117,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1847 100),Z2586⟩,⟨⟨Z557,Z3762,Z557,Z557⟩,(R Z1291 u58 58),(R u71 Z2003 71),(R u56 Z2757 56)⟩,⟨⟨(R u7 Z703 7),Z3902,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1477 u125 125),Z2265,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3417,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z985 84),Z4012,(R u84 Z985 84),(R u84 Z985 84)⟩,(R Z1687 u105 105),(R Z2432 u112 112)⟩,⟨⟨Z442,Z3619,Z442,Z442⟩,⟨(R u7 Z1118 7),Z4138,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1886,Z2632⟩,⟨⟨Z599,Z3803,Z599,Z599⟩,Z1351,(R u57 Z2080 57),Z2787⟩,⟨⟨(R u32 Z745 32),Z3926,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1496 32),Z2306,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3454,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1006,Z4049,Z1006,Z1006⟩,Z1736,(R u57 Z2499 57)⟩,⟨⟨Z474,Z3665,Z474,Z474⟩,⟨(R u71 Z1153 71),Z4167,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1924 6),(R u100 Z2681 100)⟩,⟨⟨(R Z630 u69 69),Z3839,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1399 u20 20) u27 27),Z2161,(R u56 Z2813 56)⟩,⟨⟨(R u1 Z806 1),Z3944,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1533 u96 96),Z2337,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3327,Z35,Z35⟩,⟨(R Z868 u20 20),Z3974,(R Z868 u20 20),(R Z868 u20 20)⟩,(R Z1584 u96 96),(R Z2379 u112 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3528,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1048,Z4079,Z1048,Z1048⟩,(R u100 Z1828 100),Z2560⟩,⟨⟨Z527,Z3737,Z527,Z527⟩,(R u121 Z1257 121),(R u7 Z1974 7),Z2739⟩,⟨⟨(R u70 Z676 70),Z3880,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1450 u61 61),(R (R Z2219 u105 105) u123 123),(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3378,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z928 84),Z3996,(R u84 Z928 84),(R u84 Z928 84)⟩,(R u1 Z1650 1),Z2401⟩,⟨⟨(R u65 Z408 65),Z3593,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1091 70),Z4122,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1851 100),(R Z2592 u122 122)⟩,⟨⟨Z567,Z3775,Z567,Z567⟩,(R Z1295 u58 58),(R u48 Z2013 48),Z2762⟩,⟨⟨(R u71 Z714 71),Z3908,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,Z2280,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3427,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u84 Z992 84),(R Z4017 u27 27),(R u84 Z992 84),(R u84 Z992 84)⟩,Z1701,(R u48 Z2444 48)⟩,⟨⟨Z453,Z3632,Z453,Z453⟩,⟨(R u7 Z1126 7),Z4150,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1895,(R Z2642 u123 123)⟩,⟨⟨(R Z606 u5 5),Z3809,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1362,Z2117,(R Z2800 u120 120)⟩,⟨⟨(R u48 Z752 48),Z3930,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1506,(R (R Z2325 u105 105) u125 125),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3467,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1013,Z4056,Z1013,Z1013⟩,Z1760,(R u57 Z2506 57)⟩,⟨⟨(R Z495 u27 27),Z3697,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1163,(R u70 Z1938 70),(R u84 Z2688 84)⟩,⟨⟨(R u6 Z638 6),Z3858,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u84 Z1409 84),(R (R Z2167 u105 105) u122 122),Z2818⟩,⟨⟨(R u65 Z821 65),(R Z3950 u27 27),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1538 32),(R u48 Z2342 48),Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 (R (R Z3313 u96 96) u112 112) 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z832 65),Z3959,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1560 u27 27),Z2354⟩,⟨⟨(R u71 Z312 71),Z3495,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z4062,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1774 100),(R u121 Z2523 121)⟩,⟨⟨Z507,Z3712,Z507,Z507⟩,Z1216,(R u70 Z1947 70),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3863,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1417,Z2188,Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3337,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,Z3979,Z880,Z880⟩,(R u32 Z1595 32),(R u48 Z2385 48)⟩,⟨⟨(R u1 Z377 1),Z3540,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1060 6),Z4085,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1835 100),(R Z2567 u58 58)⟩,⟨⟨(R Z549 u44 44),Z3754,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1269,(R u71 Z1991 71),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z688 7),Z3885,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1459,Z2252,(R u56 Z2878 56)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3386,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z937,Z4003,Z937,Z937⟩,Z1661,Z2422⟩,⟨⟨Z425,Z3611,Z425,Z425⟩,⟨(R u70 Z1100 70),Z4129,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1874 u5 5),(R Z2615 u59 59)⟩,⟨⟨Z577,Z3783,Z577,Z577⟩,(R Z1317 u122 122),(R (R Z2061 u112 112) u120 120),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z726 71),Z3917,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,Z2291,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3436,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u84 Z998 84),Z4025,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u100 Z1722 100),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z463,Z3642,Z463,Z463⟩,⟨(R u71 Z1139 71),Z4156,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1909 6),(R u56 Z2648 56)⟩,⟨⟨Z616,Z3828,Z616,Z616⟩,(R Z1373 u123 123),(R (R Z2138 u44 44) u58 58),Z2806⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3937,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1517,(R u48 Z2330 48),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z840,Z3965,Z840,Z840⟩,Z1575,Z2363⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3501,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,(R Z4068 u27 27),Z1034,Z1034⟩,(R u100 Z1780 100),(R u121 Z2531 121)⟩,⟨⟨Z516,Z3718,Z516,Z516⟩,(R u57 Z1234 57),Z1952,(R Z2725 u61 61)⟩,⟨⟨(R u70 Z661 70),Z3873,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1429,(R (R Z2195 u44 44) u59 59),Z2850⟩⟩,⟨⟨⟨Z88,Z3352,Z88,Z88⟩,⟨Z889,(R Z3985 u27 27),Z889,Z889⟩,(R (R u32 Z1611 32) u64 64),(R u48 Z2389 48)⟩,⟨⟨(R u1 Z385 1),Z3568,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1073 6),Z4113,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1841 100),Z2577⟩,⟨⟨(R Z553 u44 44),Z3759,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1275,(R u71 Z1999 71),(R u56 Z2754 56)⟩,⟨⟨(R u7 Z697 7),Z3898,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1468,Z2259,(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3412,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u84 Z979 84),Z4009,(R u84 Z979 84),(R u84 Z979 84)⟩,(R u65 Z1679 65),(R Z2429 u112 112)⟩,⟨⟨Z434,Z3616,Z434,Z434⟩,⟨Z1110,Z4134,Z1110,Z1110⟩,Z1881,(R Z2619 u59 59)⟩,⟨⟨Z583,Z3789,Z583,Z583⟩,(R Z1321 u122 122),(R u57 Z2074 57),Z2784⟩,⟨⟨(R u71 Z732 71),Z3921,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1492 32),(R Z2301 u61 61),(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3443,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u84 Z1002 84),Z4030,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u100 Z1730 100),(R u57 Z2493 57)⟩,⟨⟨Z471,Z3651,Z471,Z471⟩,⟨(R u71 Z1148 71),Z4161,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1920 6),Z2675⟩,⟨⟨Z625,Z3833,Z625,Z625⟩,(R u32 Z1388 32),Z2154,(R u56 Z2810 56)⟩,⟨⟨(R u1 Z800 1),Z3941,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1529 u96 96),Z2334,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3321,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z854,Z3969,Z854,Z854⟩,(R Z1581 u96 96),(R Z2376 u112 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3521,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,(R Z4074 u27 27),Z1041,Z1041⟩,Z1789,Z2545⟩,⟨⟨Z524,Z3724,Z524,Z524⟩,(R u121 Z1251 121),(R u7 Z1967 7),Z2733⟩,⟨⟨(R u70 Z670 70),Z3877,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1440,Z2205,(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3373,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z919 u20 20) u27 27),Z3993,(R (R Z919 u20 20) u27 27),(R (R Z919 u20 20) u27 27)⟩,(R u1 Z1644 1),Z2394⟩,⟨⟨(R u65 Z399 65),Z3582,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1079,Z4118,Z1079,Z1079⟩,(R u100 Z1848 100),(R Z2588 u122 122)⟩,⟨⟨Z561,Z3763,Z561,Z561⟩,(R Z1292 u58 58),(R u71 Z2004 71),Z2758⟩,⟨⟨(R u7 Z704 7),Z3903,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1478 u125 125),(R u100 Z2269 100),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3422,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u84 Z986 84),Z4013,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1693,(R Z2433 u112 112)⟩,⟨⟨Z443,Z3620,Z443,Z443⟩,⟨(R u7 Z1120 7),Z4139,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1889,Z2636⟩,⟨⟨(R Z601 u5 5),Z3805,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1353,(R u57 Z2081 57),Z2788⟩,⟨⟨(R u48 Z746 48),Z3927,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1497 32),Z2311,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3456,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1008,Z4052,Z1008,Z1008⟩,Z1744,(R u57 Z2502 57)⟩,⟨⟨Z478,Z3666,Z478,Z478⟩,(R u71 Z1155 71),(R u6 Z1925 6),(R u84 Z2682 84)⟩,⟨⟨(R Z631 u69 69),Z3840,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u84 Z1403 84),(R (R Z2164 u105 105) u122 122),(R u56 Z2814 56)⟩,⟨⟨(R u1 Z809 1),Z3947,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1534,Z2339,(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3328,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z872 84),Z3975,(R u84 Z872 84),(R u84 Z872 84)⟩,(R Z1585 u96 96),(R Z2381 u112 112)⟩,⟨⟨Z368,Z3530,Z368,Z368⟩,⟨(R Z1051 u69 69),Z4080,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1829 100),(R Z2562 u58 58)⟩,⟨⟨Z528,Z3739,Z528,Z528⟩,(R u121 Z1258 121),(R u7 Z1976 7),Z2742⟩,⟨⟨(R u70 Z677 70),Z3881,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1451 u61 61),(R (R Z2220 u105 105) u123 123),(R u56 Z2865 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3380,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z929 84),Z3997,(R u84 Z929 84),(R u84 Z929 84)⟩,(R u1 Z1653 1),Z2408⟩,⟨⟨(R u65 Z411 65),Z3596,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1093 70),Z4123,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1852,(R Z2593 u122 122)⟩,⟨⟨Z569,Z3776,Z569,Z569⟩,Z1298,(R u56 Z2014 56),(R u56 Z2764 56)⟩,⟨⟨(R u71 Z717 71),(R Z3909 u27 27),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1482 32),Z2281,Z3052⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3430,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u84 Z994 84),Z4018,(R u84 Z994 84),(R u84 Z994 84)⟩,Z1710,(R u48 Z2450 48)⟩,⟨⟨Z454,Z3633,Z454,Z454⟩,⟨(R u7 Z1127 7),Z4151,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1900 u69 69),(R Z2644 u123 123)⟩,⟨⟨Z609,Z3816,Z609,Z609⟩,Z1365,Z2122,(R Z2801 u120 120)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3933,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1512,(R Z2326 u125 125),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3479,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1015,Z4057,Z1015,Z1015⟩,Z1763,Z2511⟩,⟨⟨(R Z500 u27 27),Z3706,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u56 (R u32 Z1172 32) 56),(R u70 Z1940 70),(R u100 (R u84 Z2689 84) 100)⟩,⟨⟨(R u6 Z642 6),Z3859,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u84 Z1410 84),(R (R Z2168 u105 105) u122 122),Z2823⟩,⟨⟨(R u65 Z824 65),Z3951,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1543 32),(R u48 Z2343 48),(R (R Z3263 u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2209013 ok2209013)
