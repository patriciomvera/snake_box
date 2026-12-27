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
private def s2209013 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 206716307046456) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 1187973) (lf 11476967587) (lf 11476967587)) (lf 516127) (lf 68725718605901)) (node (node (lf 1695889) (lf 3211535) (lf 1695889) (lf 1695889)) (node (lf 96218878664867) (lf 15301640209) (lf 96218878664867) (lf 96218878664867)) (lf 56630687883331) (lf 6778806307)) (node (node (lf 2080579607) (lf 3359035) (lf 2080579607) (lf 2080579607)) (node (lf 434227) (lf 128658162139236) (lf 434227) (lf 434227)) (lf 13758980293) (lf 1044962122311188646)) (node (node (lf 4093911069) (lf 3539297) (lf 4093911069) (lf 4093911069)) (lf 16711622837) (lf 120960776315028) (lf 130307900350669))) (node (node (node (lf 73733) (lf 2089087) (lf 73733) (lf 73733)) (node (lf 11611185315) (lf 15436128358) (lf 11611185315) (lf 11611185315)) (lf 139650795946142) (lf 139103053717661)) (node (node (lf 1712273) (lf 3277079) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 119856968712216) (lf 3288703013) (lf 3288703013)) (lf 15637995717) (lf 8634112179769926238370)) (node (node (lf 1253401) (lf 3490115) (lf 1253401) (lf 1253401)) (lf 33538661834789) (lf 6375989323) (lf 16712016101)) (node (node (lf 8117414157133615939732) (lf 3391851) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559963) (lf 122609976533143) (lf 8523735143))) (node (node (node (lf 1630343) (lf 2081020) (lf 1630343) (lf 1630343)) (node (lf 11745419427) (lf 12482723847) (lf 11745419427) (lf 11745419427)) (lf 6644342851) (lf 52232909938767)) (node (node (lf 12013756563) (lf 3391779) (lf 12013756563) (lf 12013756563)) (node (lf 15906349229) (lf 139650057355316) (lf 15906349229) (lf 15906349229)) (lf 1663051) (lf 128108474425541)) (node (node (lf 7969822190145161576596) (lf 3391821) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916265447573) (lf 1712209) (lf 131407546245323)) (node (node (lf 14966595743) (lf 3473779) (lf 14966595743) (lf 14966595743)) (lf 4094124061) (lf 1117012018962530456) (lf 140203773452495))) (node (node (node (lf 1417349) (lf 3482023) (lf 1417349) (lf 1417349)) (node (lf 828759099600830600) (lf 16912449543) (lf 828759099600830600) (lf 828759099600830600)) (lf 55531042086981) (lf 1144036915530088606)) (node (node (lf 117108257235091) (lf 3309867) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 138552693194836) (lf 12819243183) (lf 12819243183)) (lf 129207314768067) (lf 61029808365607)) (node (node (lf 102814874558611) (lf 3539287) (lf 102814874558611) (lf 102814874558611)) (lf 1396149973103820822) (lf 102157552558725185994768402) (lf 8389501035)) (node (node (lf 725166411895472272) (lf 3441021) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100906021045) (lf 122610379350171) (lf 1657385143260479568)))) (node (node (node (node (lf 9518817198302440767492) (lf 136904768684216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013854883) (lf 12080685108) (lf 12013854883) (lf 12013854883)) (lf 4228341807) (lf 6241820701)) (node (node (lf 1433759) (lf 3326223) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 15704342545) (lf 129204227498147) (lf 129204227498147)) (lf 13893165251) (lf 7181459523)) (node (node (lf 47830836371475) (lf 3244349) (lf 47830836371475) (lf 47830836371475)) (node (lf 483379) (lf 128658296356966) (lf 483379) (lf 483379)) (lf 14832771277) (lf 7047274597)) (node (node (lf 6241624093) (lf 3424613) (lf 6241624093) (lf 6241624093)) (lf 1531963) (lf 1761367) (lf 139104127590605))) (node (node (node (lf 1122437) (lf 1720444884026638398) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 16644087928) (lf 125906229436579) (lf 125906229436579)) (lf 4094107697) (lf 1135028616763637916)) (node (node (lf 3422724115) (lf 3473689) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 136349643374616) (lf 7315234853) (lf 7315234853)) (lf 14564253833) (lf 59930162520133)) (node (node (lf 10330428900450345598996) (lf 3293509) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 33538661720085) (lf 7449862223) (lf 61030211084387)) (node (node (lf 4228128799) (lf 3539307) (lf 4228128799) (lf 4228128799)) (lf 105015911276715) (lf 999917878962077846) (lf 8523735087))) (node (node (node (lf 237585) (lf 3187075) (lf 237585) (lf 237585)) (node (lf 1035923583015338118) (lf 14362001415) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6644392003) (lf 69825364418639)) (node (node (lf 46730922074131) (lf 3227941) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719399) (lf 125356808634426) (lf 3288719399) (lf 3288719399)) (lf 58829979607107) (lf 130307766132933)) (node (node (lf 1269787) (lf 3342675) (lf 1269787) (lf 1269787)) (lf 846777897163571348) (lf 663629) (lf 130307900137643)) (node (node (lf 12819095703) (lf 3375481) (lf 12819095703) (lf 12819095703)) (lf 68723570860077) (lf 51133398278219) (lf 1076488969238724782))) (node (node (node (lf 1679533) (lf 3178761) (lf 1679533) (lf 1679533)) (node (lf 1044936280432230536) (lf 10200743953) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 15369543875) (lf 6376103969)) (node (node (lf 99516339658901) (lf 3375413) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 126458199326806) (lf 16040452267) (lf 16040452267)) (lf 1679437) (lf 13208364209916567371814)) (node (node (lf 120407194820755) (lf 3490139) (lf 120407194820755) (lf 120407194820755)) (lf 1515577) (lf 46734814781461) (lf 59930565189709)) (node (node (lf 1335331) (lf 3359103) (lf 1335331) (lf 1335331)) (lf 139100905971869) (lf 122060556427418) (lf 1657384043480219696)))) (node (node (node (node (lf 1204359) (lf 208915598639164) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 14228168788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705567) (lf 68725718556701)) (node (node (lf 1187857) (lf 3178773) (lf 1187857) (lf 1187857)) (node (lf 129205167055019) (lf 16912449553) (lf 129205167055019) (lf 129205167055019)) (lf 15503843527) (lf 15772459235)) (node (node (lf 87421443301523) (lf 3375425) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959840787) (lf 136355146301546) (lf 3959840787) (lf 3959840787)) (lf 15906611405) (lf 1621361843598311524)) (node (node (lf 12684861595) (lf 3359079) (lf 12684861595) (lf 12684861595)) (lf 32439015923739) (lf 52232641372183) (lf 1067481769849749676))) (node (node (node (lf 1105927) (lf 17114718399) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 17046741118) (lf 125906229502117) (lf 125906229502117)) (lf 1441185969646010400) (lf 6376087631)) (node (node (lf 3422773267) (lf 3195163) (lf 3422773267) (lf 3422773267)) (node (lf 11611234469) (lf 116560312827956) (lf 11611234469) (lf 11611234469)) (lf 15637979273) (lf 57731139018789)) (node (node (lf 101715094462613) (lf 3227975) (lf 101715094462613) (lf 101715094462613)) (lf 11363464594523139899412) (lf 16040730831) (lf 58830516477995)) (node (node (lf 6375596059) (lf 3375473) (lf 6375596059) (lf 6375596059)) (lf 855787295844221098) (lf 119311441764505) (lf 69826438291535))) (node (node (node (lf 368669) (lf 3252619) (lf 368669) (lf 368669)) (node (lf 12416589991) (lf 15301640199) (lf 12416589991) (lf 12416589991)) (lf 15235326147) (lf 140202699612375)) (node (node (lf 29139004497941) (lf 3211559) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 138550948364346) (lf 4228243499) (lf 4228243499)) (lf 120410416455883) (lf 1062977070778040484)) (node (node (lf 50031738740763) (lf 3473749) (lf 50031738740763) (lf 50031738740763)) (lf 3825623079) (lf 6107603027) (lf 129207851638955)) (node (node (lf 1318945) (lf 3473785) (lf 1318945) (lf 1318945)) (lf 8389107765) (lf 52232909840411) (lf 7449976881))) (node (node (node (lf 647185) (lf 3326217) (lf 647185) (lf 647185)) (node (lf 58826892337187) (lf 12482723857) (lf 58826892337187) (lf 58826892337187)) (lf 14295867589) (lf 193520355475488)) (node (node (lf 6641530511650192507012) (lf 3506485) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715651750) (lf 139652339056726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436448837) (lf 128108608643271)) (node (node (lf 981871590655615122) (lf 3318163) (lf 981871590655615122) (lf 981871590655615122)) (lf 466969) (lf 1531270608053633044) (lf 7315693645)) (node (node (lf 6644080675) (lf 3473791) (lf 6644080675) (lf 6644080675)) (lf 1135011022429847708) (lf 1810525) (lf 203416228479026)))) (node (node (node (node (lf 1597587) (lf 16980484317) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 14630821978) (lf 55528894275619) (lf 55528894275619)) (lf 105015844126878) (lf 121510733455517)) (node (node (lf 663569) (lf 3326229) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 98966247473176) (lf 1417261) (lf 1417261)) (lf 127008023044291) (lf 15504007363)) (node (node (lf 711652314142883974) (lf 3522881) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12550824099) (lf 139654620758136) (lf 12550824099) (lf 12550824099)) (lf 5436465223) (lf 16712016103)) (node (node (lf 14832378013) (lf 3506535) (lf 14832378013) (lf 14832378013)) (lf 11584825526706189451290) (lf 1540282755446259734) (lf 7449960551))) (node (node (node (lf 581639) (lf 17114833145) (lf 581639) (lf 581639)) (node (lf 56628003266595) (lf 10200743943) (lf 56628003266595) (lf 56628003266595)) (lf 1597507) (lf 8523604055)) (node (node (lf 10403094675) (lf 3490077) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 126455917625396) (lf 12685025453) (lf 12685025453)) (lf 1044949476048404616) (lf 13134550210374361710628)) (node (node (lf 101715094446217) (lf 3195211) (lf 101715094446217) (lf 101715094446217)) (lf 101716973740181) (lf 14966972615) (lf 13355938164705535279146)) (node (node (lf 86441664369572614550798358) (lf 3482023) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 855786745484361882) (lf 16711885013) (lf 131407411994831))) (node (node (node (lf 1286289) (lf 3326211) (lf 1286289) (lf 1286289)) (node (lf 15637880997) (lf 15704342535) (lf 15637880997) (lf 15637880997)) (lf 1613893) (lf 140202699579599)) (node (node (lf 83417800140907063963435012) (lf 3162411) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 125358553464916) (lf 7449600047) (lf 7449600047)) (lf 129207314784459) (lf 1892455)) (node (node (lf 10404369013426501156891) (lf 3408215) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3422871575) (lf 5839151171) (lf 1062978719843958954)) (node (node (lf 2214830105) (lf 3219847) (lf 2214830105) (lf 2214830105)) (lf 68723570810909) (lf 12765570287955624935450) (lf 7315726417))) (node (node (node (lf 647215) (lf 3260685) (lf 647215) (lf 647215)) (node (lf 58827831861283) (lf 14362001425) (lf 58827831861283) (lf 58827831861283)) (lf 8412670172895966150788) (lf 1859683)) (node (node (lf 7822230220957885309060) (lf 3424567) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 401453) (lf 136354072559706) (lf 401453) (lf 401453)) (lf 7315497029) (lf 131407143526599)) (node (node (lf 1946378261) (lf 3440993) (lf 1946378261) (lf 1946378261)) (lf 8120639541) (lf 119311307415701) (lf 68726792429645)) (node (node (lf 3422904355) (lf 1089543) (lf 3422904355) (lf 3422904355)) (lf 4228341807) (lf 6241869853) (lf 25233924200))))) (node (node (node (node (node (lf 286739) (lf 16712016089) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 10200743941) (lf 12013838499) (lf 12013838499)) (lf 1040447) (lf 68725718605853)) (node (node (lf 1302663) (lf 3244303) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 15302008932) (lf 102816082665643) (lf 102816082665643)) (lf 56630687948871) (lf 7181492323)) (node (node (lf 47830836387863) (lf 3391803) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959857203) (lf 136354743648356) (lf 3959857203) (lf 3959857203)) (lf 14832738507) (lf 1071984270166769830)) (node (node (lf 6241394717) (lf 3309923) (lf 6241394717) (lf 6241394717)) (lf 136901614280857) (lf 118761551593620) (lf 130307900350637))) (node (node (node (lf 172037) (lf 210015244632158) (lf 172037) (lf 172037)) (node (lf 12148056227) (lf 15704342533) (lf 12148056227) (lf 12148056227)) (lf 4228358193) (lf 1135028616763703500)) (node (node (lf 1204243) (lf 3375385) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 125354526933016) (lf 4094042157) (lf 4094042157)) (lf 13356277897) (lf 1876069)) (node (node (lf 18143619768341) (lf 3178821) (lf 18143619768341) (lf 18143619768341)) (lf 33538661834773) (lf 7449731147) (lf 1908965)) (node (node (lf 1302559) (lf 3441003) (lf 1302559) (lf 1302559)) (lf 103916399648939) (lf 122060287959238) (lf 7449927759))) (node (node (node (lf 1122313) (lf 2081016) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 12483354682) (lf 15503515811) (lf 15503515811)) (lf 5033746499) (lf 69825364451415)) (node (node (lf 801725406134829203) (lf 3522851) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 8707709976289488486564) (lf 116560715481146) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829040083011) (lf 130307497681093)) (node (node (lf 7969822186296669536392) (lf 3440973) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973625493) (lf 5436465229) (lf 131407546245291)) (node (node (lf 10671579287) (lf 3506547) (lf 10671579287) (lf 10671579287)) (lf 8389107771) (lf 1794139) (lf 140203773452463))) (node (node (node (lf 1679493) (lf 3514795) (lf 1679493) (lf 1679493)) (node (lf 1044936280432230564) (lf 16912539772) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 11953868503918561476612) (lf 1144036915530023070)) (node (node (lf 99516339626131) (lf 3326251) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 139652204838996) (lf 16040468655) (lf 16040468655)) (lf 981897982156300482) (lf 56631493189671)) (node (node (lf 120407060603027) (lf 3359067) (lf 120407060603027) (lf 120407060603027)) (lf 1396146674166186006) (lf 1744981) (lf 7315742797)) (node (node (lf 88521290514576) (lf 3473789) (lf 88521290514576) (lf 88521290514576)) (lf 139100906021037) (lf 121510733373595) (lf 1657385143260479536)))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 12482723845) (lf 15235080355) (lf 15235080355)) (lf 4228341791) (lf 8389369933)) (node (node (lf 1695903) (lf 3391763) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 15704662122) (lf 129205167038635) (lf 129205167038635)) (lf 14430036163) (lf 7181459491)) (node (node (lf 5838659603) (lf 3277117) (lf 5838659603) (lf 5838659603)) (node (lf 417827) (lf 136354877866086) (lf 417827) (lf 417827)) (lf 15906513101) (lf 66527500755045)) (node (node (lf 85837127663781805736280084) (lf 3457381) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 34638710399027) (lf 52232641470535) (lf 139104127590573))) (node (node (node (lf 1220741) (lf 1720444884026638398) (lf 1220741) (lf 1220741)) (node (lf 12148121765) (lf 16912449541) (lf 12148121765) (lf 12148121765)) (lf 4094107681) (lf 1135028616360984732)) (node (node (lf 5570207763) (lf 3490073) (lf 5570207763) (lf 5570207763)) (node (lf 7315365933) (lf 138548666662936) (lf 7315365933) (lf 7315365933)) (lf 15638077637) (lf 59930162520101)) (node (node (lf 10330428896601853558792) (lf 3342661) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11363464596172608782372) (lf 14027448523) (lf 59930565173323)) (node (node (lf 6375612447) (lf 3309933) (lf 6375612447) (lf 6375612447)) (lf 105015911276699) (lf 122060220711062) (lf 69826438324327))) (node (node (node (lf 368657) (lf 3195139) (lf 368657) (lf 368657)) (node (lf 12416508069) (lf 14362402902) (lf 12416508069) (lf 12416508069)) (lf 97322144410151951708749891) (lf 69825364418591)) (node (node (lf 29139004465171) (lf 3309861) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228259887) (lf 126456320278586) (lf 4228259887) (lf 4228259887)) (lf 12175256455500821782594) (lf 128108474179749)) (node (node (lf 32437673631771) (lf 3375445) (lf 32437673631771) (lf 32437673631771)) (lf 828761849185206420) (lf 14027448525) (lf 131407411962059)) (node (node (lf 14966579351) (lf 3408249) (lf 14966579351) (lf 14966579351)) (lf 68723570860061) (lf 51133398278171) (lf 1144045712696787118))) (node (node (node (lf 918828892453732484) (lf 3211529) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1044936280432214152) (lf 10201735192) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 117111747289283) (lf 6376005665)) (node (node (lf 117108525703317) (lf 3391797) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 128657222615126) (lf 12819226791) (lf 12819226791)) (lf 5436448843) (lf 13208337187768711561254)) (node (node (lf 120409073901723) (lf 3342685) (lf 120409073901723) (lf 120409073901723)) (lf 466997) (lf 51132995510293) (lf 59930565189677)) (node (node (lf 2617548835) (lf 3383707) (lf 2617548835) (lf 2617548835)) (lf 851282596235411612) (lf 999920078253801626) (lf 811091)))) (node (node (node (node (lf 1335431) (lf 1711436585126035516) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 14362001413) (lf 1351717) (lf 1351717)) (lf 8523341855) (lf 105181121517887267174711324)) (node (node (lf 139273) (lf 3195157) (lf 139273) (lf 139273)) (node (lf 129205167022243) (lf 16912621692) (lf 129205167022243) (lf 129205167022243)) (lf 15503909063) (lf 15369789635)) (node (node (lf 118207768879251) (lf 3408193) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550840499) (lf 138554169589866) (lf 12550840499) (lf 12550840499)) (lf 8707854109071898132676) (lf 136904835916005)) (node (node (lf 14832345243) (lf 3408231) (lf 14832345243) (lf 14832345243)) (lf 94902964506261946789871642) (lf 1540282755446358086) (lf 1135037413930401964))) (node (node (node (lf 73735) (lf 17114587327) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 1187847) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1441185969645944864) (lf 8523604059)) (node (node (lf 5570256915) (lf 3244315) (lf 5570256915) (lf 5570256915)) (node (lf 12684992683) (lf 117659824472116) (lf 12684992683) (lf 12684992683)) (lf 15638143113) (lf 59930162274341)) (node (node (lf 101715094462601) (lf 3293511) (lf 101715094462601) (lf 101715094462601)) (lf 11363464596172608667668) (lf 13893198023) (lf 13355938164705535475786)) (node (node (lf 4228112407) (lf 3408241) (lf 4228112407) (lf 4228112407)) (lf 855787295844221082) (lf 16711885015) (lf 69826438291503))) (node (node (node (lf 630813) (lf 3260675) (lf 630813) (lf 630813)) (node (lf 12416508041) (lf 15301927012) (lf 12416508041) (lf 12416508041)) (lf 13624729795) (lf 122610245099679)) (node (node (lf 46731190542357) (lf 3227943) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468971) (lf 139650460008506) (lf 7449468971) (lf 7449468971)) (lf 129206509478091) (lf 1044961022799544484)) (node (node (lf 50031738707987) (lf 3490133) (lf 50031738707987) (lf 50031738707987)) (lf 3825524759) (lf 5704933443) (lf 1071986469458690250)) (node (node (lf 2214846489) (lf 3506553) (lf 2214846489) (lf 2214846489)) (lf 8389107757) (lf 12765570287955625001034) (lf 7449944145))) (node (node (node (lf 647175) (lf 3178765) (lf 647175) (lf 647175)) (node (lf 58827831877675) (lf 12483436602) (lf 58827831877675) (lf 58827831877675)) (lf 15369609413) (lf 1585318752055590944)) (node (node (lf 7822122132367603810436) (lf 3522869) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 125358956118106) (lf 1450033) (lf 1450033)) (lf 6241787981) (lf 128108608643239)) (node (node (lf 981886983818403986) (lf 3342687) (lf 981886983818403986) (lf 981886983818403986)) (lf 991289) (lf 1531274456545656852) (lf 7315693613)) (node (node (lf 2886000675) (lf 3506559) (lf 2886000675) (lf 2886000675)) (lf 1135011022027194524) (lf 6241869909) (lf 1859763)))) (node (node (node (node (lf 1597603) (lf 16980484285) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 15301640197) (lf 55528894341157) (lf 55528894341157)) (lf 139650796044462) (lf 139103053766861)) (node (node (lf 1187977) (lf 3162391) (lf 1187977) (lf 1187977)) (node (lf 3288703019) (lf 102264782405656) (lf 3288703019) (lf 3288703019)) (lf 127008023109831) (lf 15504007331)) (node (node (lf 963853893275631750) (lf 3547567) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12550824083) (lf 139654889193596) (lf 12550824083) (lf 12550824083)) (lf 6376005711) (lf 16712016103)) (node (node (lf 12684861589) (lf 3539303) (lf 12684861589) (lf 12684861589)) (lf 11584834533905444192282) (lf 12617996332616565440534) (lf 8523735147))) (node (node (node (lf 1122439) (lf 17047716088) (lf 1122439) (lf 1122439)) (node (lf 6912532515) (lf 10201653272) (lf 6912532515) (lf 6912532515)) (lf 4765294659) (lf 6376054815)) (node (node (lf 12013707411) (lf 3522845) (lf 12013707411) (lf 12013707411)) (node (lf 15906250925) (lf 128654940913716) (lf 15906250925) (lf 15906250925)) (lf 1044953874094915720) (lf 13134568224772871192612)) (node (node (lf 119309428007061) (lf 3244363) (lf 119309428007061) (lf 119309428007061)) (lf 103915996995749) (lf 16040714439) (lf 13355929156955920744490)) (node (node (lf 10805829787) (lf 3359091) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 14564368537) (lf 131407411994799))) (node (node (node (lf 1417361) (lf 3350935) (lf 1417361) (lf 1417361)) (node (lf 12416589961) (lf 15704580202) (lf 12416589961) (lf 12416589961)) (lf 46734412128323) (lf 140202699579551)) (node (node (lf 83418980732527781374738436) (lf 3195179) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91277957943850287122169894) (lf 126458065109076) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 120410416439491) (lf 57731273482279)) (node (node (lf 10404369013426501148690) (lf 3424599) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228177943) (lf 5839151123) (lf 1071985919098699946)) (node (node (lf 2214830105) (lf 3375485) (lf 2214830105) (lf 2214830105)) (lf 95509714816837451367415836) (lf 12765561280206010400794) (lf 7315726385))) (node (node (node (lf 9961593105864873607174) (lf 3293453) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994520702001000833058) (lf 14362484822) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1630279) (lf 6913040483)) (node (node (lf 1237015) (lf 3473719) (lf 1237015) (lf 1237015)) (node (lf 11879702701) (lf 138553095848026) (lf 11879702701) (lf 11879702701)) (lf 7315628109) (lf 127008828350631)) (node (node (lf 4093878299) (lf 3473761) (lf 4093878299) (lf 4093878299)) (lf 66524279119897) (lf 121510330671253) (lf 68726792429613)) (node (node (lf 6644129827) (lf 1106053) (lf 6644129827) (lf 6644129827)) (lf 4228341791) (lf 51133398294605) (lf 206716307046456))))) (node (node (node (node (node (lf 548883) (lf 16712016057) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 10201636888) (lf 15235063971) (lf 15235063971)) (lf 8523341871) (lf 6241820749)) (node (node (lf 1433735) (lf 3260687) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 15435874321) (lf 129204361732267) (lf 129204361732267)) (lf 12027664488512300269574) (lf 6913024067)) (node (node (lf 5838675991) (lf 3440955) (lf 5838675991) (lf 5838675991)) (node (lf 3557187619) (lf 138553766936676) (lf 3557187619) (lf 3557187619)) (lf 15906480331) (lf 1071983720075411622)) (node (node (lf 4093878293) (lf 3375461) (lf 4093878293) (lf 4093878293)) (lf 16711622809) (lf 120960574849172) (lf 139104127639757))) (node (node (node (lf 303109) (lf 210015244632126) (lf 303109) (lf 303109)) (node (lf 15369281699) (lf 15704563818) (lf 15369281699) (lf 15369281699)) (lf 4228358177) (lf 995415378645057692)) (node (node (lf 1543675923) (lf 3408153) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 126454038577176) (lf 7315267629) (lf 7315267629)) (lf 14564335815) (lf 59930430972003)) (node (node (lf 31338296188949) (lf 3195205) (lf 31338296188949) (lf 31338296188949)) (lf 29140480991253) (lf 6375989319) (lf 2040041)) (node (node (lf 2214846491) (lf 3457387) (lf 2214846491) (lf 2214846491)) (lf 103916399648923) (lf 122060287959190) (lf 7449927727))) (node (node (node (lf 1188959098322862084) (lf 2064632) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15503581351) (lf 14227767303) (lf 15503581351) (lf 15503581351)) (lf 5570617411) (lf 52232909938719)) (node (node (lf 1220629) (lf 3178789) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 117660227125306) (lf 1433647) (lf 1433647)) (lf 58829979623499) (lf 130307497681061)) (node (node (lf 7969822190145161576584) (lf 3162451) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996881045) (lf 5436465229) (lf 130307900334283)) (node (node (lf 12819095707) (lf 3539315) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 52233044189267) (lf 1144045712696983758))) (node (node (node (lf 1417373) (lf 3547567) (lf 1417373) (lf 1417373)) (node (lf 1044931881714614408) (lf 17046683655) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 11953940561512599404548) (lf 1144036915261587614)) (node (node (lf 117108525670547) (lf 3440941) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 119861129461846) (lf 11745452199) (lf 11745452199)) (lf 1053955576194228418) (lf 61029808136231)) (node (node (lf 120409073885339) (lf 3391835) (lf 120409073885339) (lf 120409073885339)) (lf 1396149973103722518) (lf 51132995625029) (lf 7315742765)) (node (node (lf 88521290481808) (lf 3506557) (lf 88521290481808) (lf 88521290481808)) (lf 139100906021021) (lf 122610245001371) (lf 1657385143260282928)))) (node (node (node (node (lf 1335429) (lf 208915598770268) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 12483338298) (lf 12013887651) (lf 12013887651)) (lf 8523341883) (lf 8389369885)) (node (node (lf 1695919) (lf 3490067) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 16643981329) (lf 102816082649251) (lf 102816082649251)) (lf 15503777987) (lf 106993846205060452603936802)) (node (node (lf 5838725143) (lf 3309885) (lf 5838725143) (lf 5838725143)) (node (lf 417811) (lf 138553901154406) (lf 417811) (lf 417811)) (lf 14832738501) (lf 8121032807)) (node (node (lf 10805813403) (lf 3506533) (lf 10805813403) (lf 10805813403)) (lf 33539064487963) (lf 52232641470487) (lf 1135037413930598604))) (node (node (node (lf 1351813) (lf 1720444884026638398) (lf 1351813) (lf 1351813)) (node (lf 15369347237) (lf 16912523388) (lf 15369347237) (lf 15369347237)) (lf 4094042145) (lf 1826911)) (node (node (lf 1812127763) (lf 3522841) (lf 1812127763) (lf 1812127763)) (node (lf 90673421238059478307651620) (lf 139648178307096) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15638143173) (lf 55531981545509)) (node (node (lf 10330428900450345598984) (lf 3162439) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11363464596172608782356) (lf 14027448519) (lf 59930565173291)) (node (node (lf 2080595991) (lf 3285391) (lf 2080595991) (lf 2080595991)) (lf 105015911211163) (lf 14564384981) (lf 61030076833871))) (node (node (node (lf 630801) (lf 3219847) (lf 630801) (lf 630801)) (node (lf 11208532105) (lf 14630469639) (lf 11208532105) (lf 11208532105)) (lf 13356277955) (lf 105785658223678075989245982)) (node (node (lf 46731190509587) (lf 3326245) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449485359) (lf 128655343566906) (lf 7449485359) (lf 7449485359)) (lf 12175328513094859710530) (lf 130307497435301)) (node (node (lf 32437539397651) (lf 3391829) (lf 32437539397651) (lf 32437539397651)) (lf 846776247694688404) (lf 114912791199888) (lf 131407411962027)) (node (node (lf 14966841503) (lf 3424633) (lf 14966841503) (lf 14966841503)) (lf 4094074925) (lf 52232909905995) (lf 1144045712428351662))) (node (node (node (lf 253969) (lf 3227913) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 12080021521) (lf 1400875) (lf 1400875)) (lf 125907840311491) (lf 6241787937)) (node (node (lf 117110136316053) (lf 3424565) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 136353804124246) (lf 16040452263) (lf 16040452263)) (lf 5167996997) (lf 13208364209916567142438)) (node (node (lf 120409073868947) (lf 3211615) (lf 120409073868947) (lf 120409073868947)) (lf 3825639449) (lf 1531274456545771588) (lf 68726792478765)) (node (node (lf 2885984291) (lf 3408255) (lf 2885984291) (lf 2885984291)) (lf 1135011022429913260) (lf 120960977551514) (lf 811059)))) (node (node (node (node (lf 1597575) (lf 1711436585126035516) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 14362386518) (lf 29140078338083) (lf 29140078338083)) (lf 140200551866543) (lf 121510733455565)) (node (node (lf 270353) (lf 3227925) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 17046683665) (lf 837765199746654370) (lf 837765199746654370)) (lf 118211393151171) (lf 15369789603)) (node (node (lf 118208171548823) (lf 3440961) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170915) (lf 139653681234026) (lf 12148170915) (lf 12148170915)) (lf 1695823) (lf 15638257893)) (node (node (lf 10805813397) (lf 3424615) (lf 10805813397) (lf 10805813397)) (lf 11584834534455804051498) (lf 1540282755446358038) (lf 1135037413527748780))) (node (node (node (lf 188423) (lf 140203773386943) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 1105937) (lf 1368103) (lf 1368103)) (lf 1441185969377509408) (lf 6376087583)) (node (node (lf 82814444134824463330082835) (lf 3277083) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906218155) (lf 119858847760436) (lf 15906218155) (lf 15906218155)) (lf 1044953874766020804) (lf 13134568226422340206660)) (node (node (lf 119307280507017) (lf 3342663) (lf 119307280507017) (lf 119307280507017)) (lf 103916265447603) (lf 14966972619) (lf 13355938164705535475754)) (node (node (lf 6375596055) (lf 3441009) (lf 6375596055) (lf 6375596055)) (lf 855787295844155546) (lf 14564384921) (lf 110621361574202983892762670))) (node (node (node (lf 630829) (lf 3293443) (lf 630829) (lf 630829)) (node (lf 15637880999) (lf 15435874311) (lf 15637880999) (lf 15637880999)) (lf 15235342531) (lf 140202699612367)) (node (node (lf 46732801155093) (lf 3260711) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 117661971955796) (lf 4228243495) (lf 4228243495)) (lf 120410282221763) (lf 1062975421309026468)) (node (node (lf 10404224882845128286226) (lf 3539285) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228276263) (lf 5704933395) (lf 1071986469458690218)) (node (node (lf 2214846489) (lf 3539321) (lf 2214846489) (lf 2214846489)) (lf 8389107741) (lf 104575551798932480008470554) (lf 7449944113))) (node (node (node (lf 385055) (lf 3195149) (lf 385055) (lf 385055)) (node (lf 32438747488291) (lf 14227767313) (lf 32438747488291) (lf 32438747488291)) (lf 15369674949) (lf 193520355377184)) (node (node (lf 7822230218758660702340) (lf 3359031) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288719405) (lf 126458467762266) (lf 3288719405) (lf 3288719405)) (lf 7315529805) (lf 131407277777095)) (node (node (lf 1286173) (lf 3375457) (lf 1286173) (lf 1286173)) (lf 8120639513) (lf 121510599237829) (lf 8389501005)) (node (node (lf 3422871587) (lf 3539327) (lf 3422871587) (lf 3422871587)) (lf 1564735) (lf 6241869901) (lf 1851570)))) (node (node (node (node (lf 873787397950718084) (lf 16980353213) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10773132750418740527108) (lf 15301910628) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 139650796044446) (lf 139103053766813)) (node (node (lf 1319057) (lf 3211543) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 116558433779736) (lf 3020251173) (lf 3020251173)) (lf 8486466157489704943750) (lf 15772442819)) (node (node (lf 963857191877664902) (lf 3391811) (lf 963857191877664902) (lf 963857191877664902)) (lf 837768498751226002) (lf 7449747535) (lf 1908967)) (node (node (lf 14832345237) (lf 3211625) (lf 14832345237) (lf 14832345237)) (lf 105016045559987) (lf 122610110881991) (lf 7449960527))) (node (node (node (lf 1237127) (lf 17047716088) (lf 1237127) (lf 1237127)) (node (lf 6912598055) (lf 12080021511) (lf 6912598055) (lf 6912598055)) (lf 5033730115) (lf 8523604047)) (node (node (lf 10403111059) (lf 3522847) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 136351522422836) (lf 12684992677) (lf 12684992677)) (lf 1044953874766020744) (lf 13134568226422339960868)) (node (node (lf 6789122479188201341064) (lf 3260747) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996995733) (lf 16040845519) (lf 13355938164155175485482)) (node (node (lf 10805829783) (lf 3391859) (lf 10805829783) (lf 10805829783)) (lf 4094124085) (lf 136903762026649) (lf 140203773485263))) (node (node (node (lf 1679505) (lf 3416479) (lf 1679505) (lf 1679505)) (node (lf 15637881009) (lf 16643981319) (lf 15637881009) (lf 15637881009)) (lf 55530505150531) (lf 1144036915530088654)) (node (node (lf 83418980840616371454885892) (lf 3244331) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702699) (lf 128657088397396) (lf 11879702699) (lf 11879702699)) (lf 129206509461699) (lf 57731273252903)) (node (node (lf 102815008792731) (lf 3473751) (lf 102815008792731) (lf 102815008792731)) (lf 11437260579666500304918) (lf 6107586627) (lf 1941613)) (node (node (lf 270365) (lf 3391869) (lf 270365) (lf 270365)) (lf 103916399665325) (lf 12765570287405265141786) (lf 7315529777))) (node (node (node (lf 1302673) (lf 3326221) (lf 1302673) (lf 1302673)) (node (lf 10994736874783114616866) (lf 14630469649) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 47834057990211) (lf 7181475939)) (node (node (lf 1677910035) (lf 3506487) (lf 1677910035) (lf 1677910035)) (node (lf 97318457409680) (lf 139652607492186) (lf 97318457409680) (lf 97318457409680)) (lf 100344827939109294114947140) (lf 1071984270166999238)) (node (node (lf 6241361947) (lf 3490145) (lf 6241361947) (lf 6241361947)) (lf 8120639513) (lf 120960776315076) (lf 110016824868412175078228012)) (node (node (lf 87650737709102135901454371) (lf 1187845) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8523341883) (lf 68725718605909) (lf 25233924152))))) (node (node (node (node (node (lf 548899) (lf 16711884985) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 12080021509) (lf 11476983971) (lf 11476983971)) (lf 8523341855) (lf 8389369941)) (node (node (lf 1695879) (lf 3293455) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 15436226662) (lf 102815948431523) (lf 102815948431523)) (lf 12027736546106338197510) (lf 6913024035)) (node (node (lf 2080563219) (lf 3522875) (lf 2080563219) (lf 2080563219)) (node (lf 3557187603) (lf 139653278580836) (lf 3557187603) (lf 3557187603)) (lf 14027432133) (lf 1908841)) (node (node (lf 6241361941) (lf 3391845) (lf 6241361941) (lf 6241361941)) (lf 136351858458776) (lf 990910679573102740) (lf 139104127639725))) (node (node (node (lf 565253) (lf 210015244501054) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 16643981317) (lf 125905692565667) (lf 125905692565667)) (lf 4228259873) (lf 1135028616763703452)) (node (node (lf 1812111379) (lf 3424537) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 128653061865496) (lf 4094009381) (lf 4094009381)) (lf 15638143175) (lf 57731139264549)) (node (node (lf 10330320810210796666888) (lf 3227973) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 31339638464533) (lf 7449731143) (lf 1925227)) (node (node (lf 2214846487) (lf 3506539) (lf 2214846487) (lf 2214846487)) (lf 103916399583387) (lf 118761685827734) (lf 8523735119))) (node (node (node (lf 1253513) (lf 3162371) (lf 1253513) (lf 1253513)) (node (lf 127005338427555) (lf 14228185172) (lf 127005338427555) (lf 127005338427555)) (lf 6644359235) (lf 69825364451359)) (node (node (lf 29138736029715) (lf 3195173) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719403) (lf 119859250413626) (lf 3288719403) (lf 3288719403)) (lf 58829979639883) (lf 125909316706469)) (node (node (lf 7969822190145161560200) (lf 3195219) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163571364) (lf 663631) (lf 130307900334251)) (node (node (lf 14966579355) (lf 3252619) (lf 14966579355) (lf 14966579355)) (lf 68723570860085) (lf 52233044189259) (lf 1144045712696983726))) (node (node (node (lf 1679517) (lf 3383707) (lf 1679517) (lf 1679517)) (node (lf 1044936279761125512) (lf 17046757502) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 14295802051) (lf 6376104017)) (node (node (lf 117110136283283) (lf 3457327) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 125358687682646) (lf 12819226795) (lf 12819226795)) (lf 1053962173398221003) (lf 13208364209916567371846)) (node (node (lf 102815008776339) (lf 3440987) (lf 102815008776339) (lf 102815008776339)) (lf 1396149972701069334) (lf 51132995624981) (lf 68726792478821)) (node (node (lf 88521156264080) (lf 3539325) (lf 88521156264080) (lf 88521156264080)) (lf 139100905971885) (lf 122060556427466) (lf 1657385142991847472)))) (node (node (node (node (lf 1597573) (lf 208915598770236) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 14227767301) (lf 15235113123) (lf 15235113123)) (lf 69823216705583) (lf 68725718556749)) (node (node (lf 927837191354318982) (lf 3522835) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361715875) (lf 16644186232) (lf 129204361715875) (lf 129204361715875)) (lf 14430101703) (lf 15504023779)) (node (node (lf 84023517438318590189256710) (lf 3350935) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959840803) (lf 139653412798566) (lf 3959840803) (lf 3959840803)) (lf 15906480325) (lf 8121032805)) (node (node (lf 10537361557) (lf 3539301) (lf 10537361557) (lf 10537361557)) (lf 33539064422427) (lf 47834326425623) (lf 1135037413930598572))) (node (node (node (lf 1613957) (lf 17114718431) (lf 1613957) (lf 1613957)) (node (lf 15369412773) (lf 17046683653) (lf 15369412773) (lf 15369412773)) (lf 1441185969646010416) (lf 6376087639)) (node (node (lf 5570224147) (lf 3162395) (lf 5570224147) (lf 5570224147)) (node (lf 11879686315) (lf 102266661453876) (lf 11879686315) (lf 11879686315)) (lf 14564237449) (lf 59930430971973)) (node (node (lf 10330428900450345582600) (lf 3211591) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11363446580124630417428) (lf 14966989007) (lf 61030076801099)) (node (node (lf 4228112411) (lf 3342703) (lf 4228112411) (lf 4228112411)) (lf 102816351084699) (lf 136903762043093) (lf 61030076833839))) (node (node (node (lf 368645) (lf 3227907) (lf 368645) (lf 368645)) (node (lf 15637733541) (lf 14630838362) (lf 15637733541) (lf 15637733541)) (lf 13624713411) (lf 122610245099727)) (node (node (lf 46732801122323) (lf 3162407) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 136351925076026) (lf 3154468903) (lf 3154468903)) (lf 12175328519692063703115) (lf 1062977070778040516)) (node (node (lf 50031738724379) (lf 3424597) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163456660) (lf 5839167571) (lf 131407411765419)) (node (node (lf 8191210140627843104918) (lf 3449251) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094074909) (lf 52232909905947) (lf 7449976913))) (node (node (node (lf 385041) (lf 3293449) (lf 385041) (lf 385041)) (node (lf 58827026571307) (lf 12080783412) (lf 58827026571307) (lf 58827026571307)) (lf 125908377182403) (lf 193520355475536)) (node (node (lf 117110136348821) (lf 3473717) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 138552827412566) (lf 16040583343) (lf 16040583343)) (lf 7315497035) (lf 13208364209366475784230)) (node (node (lf 837756402579759250) (lf 3277151) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120639541) (lf 1531274456545771540) (lf 8389501029)) (node (node (lf 3422855203) (lf 3441023) (lf 3422855203) (lf 3422855203)) (lf 1135011022429913244) (lf 122060489179290) (lf 679987)))) (node (node (node (node (lf 1335443) (lf 1711436585126035516) (lf 1335443) (lf 1335443)) (node (lf 55528357404707) (lf 14630469637) (lf 55528357404707) (lf 55528357404707)) (lf 140200551866527) (lf 139103053766869)) (node (node (lf 401425) (lf 3277077) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 17046839422) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007486173379) (lf 15772475619)) (node (node (lf 118208171532435) (lf 3473729) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170899) (lf 138555109113976) (lf 12148170899) (lf 12148170899)) (lf 5436465227) (lf 15638257893)) (node (node (lf 12684894365) (lf 3457383) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051482) (lf 1540278906820018198) (lf 1957999))) (node (node (node (lf 319495) (lf 140203706269886) (lf 319495) (lf 319495)) (node (lf 3154436131) (lf 1187975) (lf 3154436131) (lf 3154436131)) (lf 1441184869865881632) (lf 6376054863)) (node (node (lf 10134659219) (lf 3391773) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 125356405981236) (lf 11879686309) (lf 11879686309)) (lf 972891882010476680) (lf 13134568226422340206628)) (node (node (lf 119309428007063) (lf 3162443) (lf 119309428007063) (lf 119309428007063)) (lf 101716973740197) (lf 16040714443) (lf 109411845445267746617638954)) (node (node (lf 6375858207) (lf 3457393) (lf 6375858207) (lf 6375858207)) (lf 846779546229620890) (lf 136903762043033) (lf 140203773485287))) (node (node (node (lf 9887797121271134814212) (lf 3318163) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12416491657) (lf 15436144742) (lf 12416491657) (lf 12416491657)) (lf 1017924579749298371) (lf 140202699612319)) (node (node (lf 46732801187861) (lf 3309863) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 119860995244116) (lf 7449468967) (lf 7449468967)) (lf 129206375243971) (lf 1062977070777794724)) (node (node (lf 10404368998033204142098) (lf 3359063) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228276247) (lf 6107619411) (lf 1071986469458493610)) (node (node (lf 270367) (lf 3187075) (lf 270367) (lf 270367)) (lf 68723570810925) (lf 12765570287955625000986) (lf 7449747505))) (node (node (node (lf 647199) (lf 3244301) (lf 647199) (lf 647199)) (node (lf 58827831894059) (lf 14228267092) (lf 58827831894059) (lf 58827831894059)) (lf 125908377247941) (lf 193520221159456)) (node (node (lf 7822230220957683957892) (lf 3408183) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 401455) (lf 128657491050586) (lf 401455) (lf 401455)) (lf 6241755205) (lf 131407277777063)) (node (node (lf 2214830107) (lf 3408225) (lf 2214830107) (lf 2214830107)) (lf 3825639449) (lf 121510599237781) (lf 8389500973)) (node (node (lf 6644097059) (lf 1105925) (lf 6644097059) (lf 6644097059)) (lf 516155) (lf 8389369947) (lf 2039929)))) (node (node (node (node (lf 1089541) (lf 139104060407996) (lf 1089541) (lf 1089541)) (node (lf 10773348923200854310916) (lf 15435874309) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1144019321196232862) (lf 139103053717709)) (node (node (lf 1450129) (lf 3227927) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 117657945423896) (lf 7315234859) (lf 7315234859)) (lf 14564253893) (lf 15772442787)) (node (node (lf 963857191810515078) (lf 3424579) (lf 963857191810515078) (lf 963857191810515078)) (lf 1482805) (lf 5302214727) (lf 16712016101)) (node (node (lf 14832607389) (lf 3359083) (lf 14832607389) (lf 14832607389)) (lf 105016045559979) (lf 122610110881943) (lf 7449960495))) (node (node (node (lf 1368199) (lf 17047716088) (lf 1368199) (lf 1368199)) (node (lf 10847144907794593103878) (lf 12080701492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 5570601027) (lf 8523603999)) (node (node (lf 12013723795) (lf 3359011) (lf 12013723795) (lf 12013723795)) (node (lf 15906218149) (lf 138550545711156) (lf 15906218149) (lf 15906218149)) (lf 1044953874766004360) (lf 130307766132963)) (node (node (lf 7969714099905612644488) (lf 3342667) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 99517816152213) (lf 8781650092566125297862) (lf 131407546245347)) (node (node (lf 12819112095) (lf 3424627) (lf 12819112095) (lf 12819112095)) (lf 4094124077) (lf 16711884953) (lf 140203773485231))) (node (node (node (lf 1286277) (lf 3449251) (lf 1286277) (lf 1286277)) (node (lf 15637880969) (lf 16644104312) (lf 15637880969) (lf 15637880969)) (lf 55531042021443) (lf 1004422578034032798)) (node (node (lf 99516071190675) (lf 3260715) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 136353669906516) (lf 11879702695) (lf 11879702695)) (lf 129207314800843) (lf 61029808365639)) (node (node (lf 120407194837147) (lf 3490135) (lf 120407194837147) (lf 120407194837147)) (lf 1396149973103820838) (lf 6107586579) (lf 7315742821)) (node (node (lf 270361) (lf 3416479) (lf 270361) (lf 270361)) (lf 103916399665309) (lf 122610379350219) (lf 7047094321))) (node (node (node (lf 1433745) (lf 3162383) (lf 1433745) (lf 1433745)) (node (lf 10994736881380318609451) (lf 14630920282) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 56630151012419) (lf 6778806339)) (node (node (lf 47830433718291) (lf 3522871) (lf 47830433718291) (lf 47830433718291)) (node (lf 1466419) (lf 126459138850916) (lf 1466419) (lf 1466419)) (lf 14027432139) (lf 1071984270166999206)) (node (node (lf 2214830101) (lf 3514795) (lf 2214830101) (lf 2214830101)) (lf 12416622745) (lf 990910679573102740) (lf 139104127639781)) (node (node (lf 11208532131) (lf 1089553) (lf 11208532131) (lf 11208532131)) (lf 516143) (lf 51133398294557) (lf 206716307046456))))))
set_option maxRecDepth 524288 in
private def p2209013 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ec5074ce3846a0d7a670c40d18e5337e6108a030b6a284a66ecc07139533664a987fb10c6274a66accd5195e308450180fb13fa007c3fe89c913962734433885d10be27a44a689dd12f2336461a8a0f01da05042c185810be214340cc806b04560d3c1dd83e7102228aa66dc0470285336607d8a1319b2283c5ea8a170b4a19443168cbf145d33666108a0301f603b40a085810b4a074466bc5f10c5a19c266acc2106fe280a669c4031049334633c82350dfd333e34b86fc9997219c4ab8592995f32bc513872519953336664880c99970da46108cb1140533265fd89da998716dc4044cb58eba1f92657ca271986308450185bf199232d4503802500460c0419788e911da219c42f89e913c2331c5178839145620245a58cae999330841c28a02998f18e465f4cc3944e330c5094cc593d62612661cc21140616dc65a8a0701f600940118301065e23a4476886710be27a44f085a50c5a32fc51788390ca228ac50b8cc187a22fba65fc403104d32f65ef85929977273c4ad4cb996ee164a65bc9eb12ad32d665a8803188932d66108a0319670e0c658c5bf101132be3908a1a995b16dc655c725101132a65e48984994f287c5f68a1a98b71a443fa4c2b82da030a60bc02500460c0460b4c219842316c5134889804e008c615485b80f6216c4444ca59056328e21a87d70ce930860828c2099430f1c1cb4c9f9916208a64ec5570c5e175a64dc7f30ea932660b685ee98430dc46104c6798ce15ca64bc94d13be25da64ac7ef0ae1308650980fb004e008c0108c21145e20e451581df025e2294453885d10be25344bc8c95178630ac5074c958c5a194433885f7142d30862018c2099271ec44114c21942616cc0118021184228bc41c8a2b03be04bc453885f122a10c41e88c45140d308650980fb1841324631686749843008c01081df025e228c43389e918421692647c1df025d32360b683b899172fec4c24c89990a20425f6c027004a2fb2643c4750d9d321659c88ec990719e43fa4c819672253a63fc7a118fb19ec3734c7b8cf61baa63cc80b18ef20844204c758cf61e8438486e898e718e44134c5b83be316a638c4930df9316e1be80230042316a637c82318db2fec4ba4c6b98be2292634c2eb011d319e4a7867718cb217c4bc4c6398be244a630c8ab10c6274c3fe4c5f93be23aa62ec9df130d316e3fe8c59825e315e4e98c5592fe22aa629c5af188931463d08824989f11c42be4c4d91ea312e4f589109893217c4e648af93ae22ba623c9cd139e2452622c7251809310e41385291049310618983b2916327644584c3f8ede1c245e34c3d89c217b261dc86713d2209a61cc3e1076530de1a286d4986b009c0118c338a9e15c2618c3c3102130be32784df0bdd30b63c5806a9857181c2b94c299396309e4ef89dc984b17dc42e89dd1021308e2d7880897ab009c0118bd4984318b44134c1f96b623a260ec62d0b49306e32985aa9833305419548f390ca23ca609cc131299305e1978c1591d6304e42e89cb0ff930464318952981f15c44c5c98b13722542606c32f1817254c604c97f11e1301e4ef894c980b0e044044c0390c223ba600c7a110022ffe4128bfd93922fee4f589e897f31b9c5fbcbc913912fd65cc87fe97e727344e789b497e319442d54bef8bee20425f6c67b0d71234e4e388d297d7219c4804be986062f9e0128023065d2f962498bd297c711d425f4be18906164c29486e697bf256c4e789ee97bb271c4984bdb8aae1904241859297b311ec3734bd78be2174a5eac5510ae12f4e2d685a697a31c543804b97972e23aa5e7c551141d2f3624985b30b4d237e45a89ad11bd2f2e18183c706552f264f58990978f19ec35b4bc5833e18a428185110eb12f0e2d785a497830c044f489ef10ce217c474891111f20cb4218812306c12efe163827a977b10f427684cb08ca2eee49b89d712452ea629d8ba897731f0c29d808e976f0a4c3ad4bb58cfa1d7c39a4bb384862ec638d8700975f19f43b38732975b276c5d5c9eb133d2ea6177808e974f1a6c00e4ba58a0a0ad40354ba18d262e825d1c3a50bd12e8634a801c973f0a0c1da4b9d88b215b25cdc56d08f6116422b4b99930e2e5e4ef89ca972b04340858b4297270d7c3748b9191f62e3e4dc8996971b03142b74b8b8656084c36a4b89882e196c41b4b87833e0eca5c2c3b3170707342f44b8182da17a2430c86113152dfe082836096ef2ddc4ab4b7d90321d4a5bdc6970fe92de6425800896ef219c4a54b758e421b3a5aec00904362d725b9c61b00d52dc61f28b5296df0c6418d801c96db1d543ad82c10a0a01aa5b5c88116d3015c426887496cf1e643744b65908e00225b1c69d09c21d625b0c69d0d3e00725afc00916bb015c42389d710e52d6e4f588f496b31c3c35b4b5792ae219c4e487f896ab11ec2c94b538f0e1e140354b5189be2d3e32a85e6969b10344124b4b8ede2d261e8880e968f124c2d14b458912136c22b4b43847608f45a0c00900f6212c4ec8880967f220403d4b3d818a030a59dc80d1673217c4f04b3788a2113c3a94b358e1a1fea599c8190b092cc638787fa965f088c1a54b2d81da160a595c3730ff92ca638687f8964f08bc3694b258e1a2ae2591c70d15b52c8658f8b030e122c2a58fc70f0e1a2bfa58ec02b0172063c0b7807d00d5) (ReplayFast.packedGroup 6 0x3706050809b010228dc25f84b70e3a12726dfc07d146e047a6deccb7139136ee06280d5069229ba6dcc1050b2936de4a5810510ce255c2ca4db59b6a0cb264fca9715161bcc64f4d898a9e15b268bc8031a2e2a2c3af88391b122a4a6daccb711d136ce41c8a929a2f16e453b8a8b152e18e468b8db18f36208a68bc54f0142026c4f489ef10ce217c4a5895b1a2d36be23d84b8993f18e433e875f0f36327c35b4829905229ac2df8a8f15161bcc6d6c70f0cfa36a63fc89cb10ba261c6d2c75f0d6d36561dd881e905303143798d9510522a4c6d28a8f1b1336a42d98a7b101a278442f894f1b1236ae2a7856e9b53181c6c44da780ae132c49b88729b4b2a2c33e870f1b4733cc35b48299b2a1bcc545867d105220e4547837d1b431c3c4008b990d6d364641c8a8e90533644351805d00b601644148791103e15dc312482995162a5c6c881210d46020403f805d00b6016450087910f36207c0ef85f10aee03e4079801700320c5c05c829709ca0edc2f78a730c5a19c463688289b3f0df43fe4d9d89ca17ba6c8ca8b0ebe36426cdc3fd1b2f077c2184d919b222a3c1dd80c50de6365c537837b1b3330541994d97951619f41a283411b2e1adc4c3885d13960df43ff4d97813e026c383826a9b2b1d7c5454d938d421fd248cc9f50862219643289189b23048404f809b00b2280440388030b7209ac1a280f89b1f1eac3734d8d877603141b48341066629ba6c5c79b1b0536262dc8a769b0f2a5c6c1c639104520562a78607102a15ba379ca8b0cfa084c379885d132634a45478d871b05205664088149b0f34a44038a8e9b0b0c241b04d83813e026c130826b046a1c1c38d8b67150d3606401826a96732ce44c44d298de621744e58d289aff1c2c3fc4d7d8f561ba2694c213013e026c3fc87071a5135ee2ac8b649af318b42f34d7783be04a26bac1051ae70fdc1b04d718ece181c4064d6f8eba35b62f8881e9ad71d7440f4d698ece203a6b3c5530aaa2d7a6b2c315062e00723b4c67d0ed2118435a4d6386c204b46b0c8f513d6228a6afc3090fe1215e1dd83468de7084c04f809b10ae2a1c3798a8f0e363576403826a8de71bcc54589871a7f19f43af870f0d691bce42b8a8b0d46017402d879108b22a1c69f86f29ab70024468884b93b2212a69fc0a101361c7424984b899af29ac648c1df086d2de606881db02511bce5438213013e026c3798235109b1c7413246f38426027c04d86f306d2356a379ca7b0426116435986b10ff2272443388f512ae1bcc0828a6b021604344e6885f136a25e448a89a10cfa28cc4fe80911a7e0d7c1fa8d5d06fe29bc10c821b08060ffc54b8cd71abe109c64887e10a8e01ec2dd888114ee213422f8b7899231e5c3eb8c91106d357e3f187e9086e1e7427881dd16d72dac03d4cd787ea0eec21183d1084a1f8c5498797103e335c41b4d5d813e026c6adc71d04d534fe51989fd06020d5c69f8d59854e1bde150842e8de729ec6ac8a6b1ab616543168639152e1bcc1b4837f06c60c0453746f3813e026c130826b0dee1bcc41b87f507ea0bfc1b34d5b8fde0dcc1b14d5994f6028404d837506c61c7425c87ef1aaf11ec2cb4d55820a165a69fc1ef06120c3410e88c51092211c46c8009087a1ccc68ccd190e7522ae15382a1086d218e082836290af2a2c33e875f0f321c244c38213146627f404f809b01221ad469f8a8f0ff227244e689d310ce217c4318991136a22ac37486e70fc21f8c11a81eb087613c428c82a104c235541b48a6f043a0dfc46288c7119629ac424884d10ae3504423886b125200240228463019204aa69fc4590db2028404f809b010201fc51b85b30e4a099469f84b89aab25344758a3313fa027c04d80910ff227244e6886710be23d44c889b50dd21b9c3f087e3046a10ec278851904c20da46aa884d109621d4492800900ae118c18380cd0aaa0cb40c4856e9aab0b245198091110224bc03d8485080204346a9c30106c1354639e873509de132a6a7c1d7080210d26a6c38104d5352e068832c986703546194d4983be19d26a3c3bd0861351607d85aa9a87077c0964d41946627f404880fd02022d0a69fc2490036127269ec37906060ef41954d3b8ebe2f1a69cc71d0df934de43980569a3718b43198d1a9a6b0f441bc88111a6730a43fe4d318ec234be59d89cc9a5b272c695c85d13ba3442694c26b06d21ff2693c5b30b7e29ec5358d258a9e348e06a856e9a4333cc35a4d1f93961fe268ec37b0ff9346e2f38a7e9a330b4c13d4c0f981e1ad268bc5930ae211ec22c84b896cb21245b24d139a26274a68ac9e51a2730442b74d1187a22042687c0d50659343613982790bae174c0a78153099213145af482987fa20a249bc9d7126d0fbe227850108f10fb61f7806507d9342e05f81189a13091c3804d07848e1bfa682c50d08f1340e573870915d134065108a1d19ff1a3c3694cfd8bde179c2d580bd0c3a05ba5b9c61d16e5267e40a89db10ce267c4dd87330b9a1fc267dc4910df933e62d885a699ef11a43694cf586f21ff2679cb990ff133c6120826699df27bc676cc490ff133566768cd497ff2ffc3fc4ced86e632ba66accaf19aa305c5034ceb8eba1b3a674c2350e09339e66c8c3499cb18bc3384cdf88f61c1266accd5195e30845018cdf0ffa272c42e894d186a)) (q (ReplayFast.packedGroup 6 0x5c41da82970e9e1edc5438b351392219c4c88e4b08de393639186ce9c972a3c543870d150619ec373847b08ce115a37ac31314de0dbc18c8a3714022dbc3f98849010201fc02d87fd139621744c38e4715161f2414b83b50bc61bd45418d3f08b2392624684568deb11a437a4e4789c22d8c1d785ee9c870c4c537836f146e28045b788490be2017402c8a930c5618a472187b709c22a1c2f78b35075e272c5b1885d0eba39164ee880c9c872a4c1898a6f06de0c6451b8a0116de1fcc2f8808100fe017402d87c90f260a5c1da8e1f0bc62a0c720c46f0deb1b3c37a84569c57016c02c881d1c560c4c1f94e318d1e2a0a715c81d1092020402e80590c5220dc3fa8dfb003205b42f783b91c431d3c2724dfb810201fc51b8a01174e2d843e448eb8e9a0a5a424c8491c622a3c7108dfb11d629ec31685f1010201f4419865f0bc22a4c7208e4312ee21744ee8e2a9c23027404d8e109c87027404d867103be29ac708c5b907063842720ca930142027404d8a6f07a20c041b587251022276c4ee89e110ce217442f895712ee23b4338832d03be031453585b9097a04fc23d80fb0b3138fe644832a9c7b077c6dc8e230ce138ee2f888109c730e8c3ac4b1f963e04fa71bc3c7102138c671889dd10ba38d64e58b2a9c67017402c86289c63388454985f1186229cc4068d110ede1d845378a83151638be1898c5a9c5b0c4c3fa4e2b986229cc7138c409c5334445374e2787762042712c7070ff1388e65b89749c4323ac424808100fa185c32f4e1f96621dbc6974e1d9792276a70dc7ed0dd138664f388f30655385e4f48e1593d626c2709ca9700fe01f42108cbf13d2219c4ed881107760f441e18a6f188229ca708c0ed028d383e66488109c1b1ff45474e0b9992208a704c0a101361c1c25f4e0799de208a475c8eb1bf737ec4204e059516380e5bd8a869c0319c44088dff984e25da6fdc849010201f430b866291d7016402e86510c5218b42f88839151e23ac6fd88490b5a028404e809b028a051c2d08b1f8af612da475c36911d62c7a6fec7990d061b9a58fc5f11092016402e86510c5220e4547862d0142026c2d684bf097a116423a847b09262a0c5438b1f166219ec4e489cb139a219c42e885f1322261c4bc86e70d6a1f3c33748eb909216b42f8862d00b20174328862910722a3c4758dfb9b8a29aa475c84900b20174328862910722a3c1b487070ff6272c42e89870142026c0408a37140223ac5e984b70226116423a8467003a2a0c2718d3f15161a7c3fa820d10321d62475ca8f06d21c1c3fd89cb10ba23ac4e488671322194404e809b010228dc02e8a0108f616842458493027e138c06280ed01c229bc00e8301065a1c8c5438707150619ec37387970f320ef45458a73176f1a7c5db4df986020caa6fac0c51be937de073834c9beb11642c14df39b8e1fd2662ccc511e9375e22c84b69093017402c88491bae19443124df18e9a0ee26f7c22f04d5375e42485f11bad37b63d08822932b265442f8deb93de208a6ebca9714ee18b46eb4de78eba1ad26f2c493150d375e6eb8a871bca2a3c2498de71bd337844e44de78142026c3fc87fd0e0e0dd425e85b514d537966eb8de39bbe2a1a6f0c86713d232fa6efc0a10136124c38c85b30979375e3d0882313d2219c4e48dd716522a3c6eec7251bb716cc4044dd78f42208c4f4886712ea27241b48dd714de376c59a8a8e9bb70e0c5358dd983be19c26ebc3690f42208c4f48867139223a404f809b06022cd454787251ba608d41c2826514d6084c6eac0d5065d374e2018cbf06be37464f788f9939e23e26e7c9ef1b9b273c4ca4b9b93e630442b647ff81aa344c3ff49018d2e1d4a428c05d00b218aa424c08100fa199402e80590c5601f4040865f0bbe170c53b8a7b0c5a17c451b8a0110921fcc41c8a8f1202214418b801d17362caa428ca6f151e1fcc17f862d0be228dc500836f0ffa2e6c5b788509737153c4e489cb10ce21744ab894d1736164a428ca8f14de0dbc2a7862d0be2028404d807f00b629cc14a87fd1392272c428886710ba255c4c889bb129a164c2b6847b08b212e43838dcd15161d643bf8a830eb61e5c3db8a870cf608ec3744dcd8d16357a480ca77151e0bfc03e80810cbe170c53d862d0be207a418c831514e629bc1b787fd10a329bc2a78a3313fa27244e5886710ba24044ab894d0b2a164c2b68dab014a043421d80d70012213c42888b302ae29bc1fb8dcb877a0e5a6dfc95f12fe23f2424c07d0102197c2f08dbf0c5a17c44244dc9827604dc0614dc7802e00643504dc192b2277c4de48498fea21246c84d3b8142026c0408a3700ba280424e84790971212653b8a7b1656153c050809b146e28044e489cb139a219c42e885f12ae25344c389790b2a164c6d5856d0cde19c407d80a508f6031422c843b09e2077406184b916c21c1c5458ba7150e212400e8693150634a469d4849951628cc4fe809103d21a540048a83108e34a44248bc710e61dac02b4ba7946e280434c8ba69b7f29dc53d8dc1151e36fc31685f1013a026c6e28a6b028a04fc1b480c50ffa33746d54dc586fa077c3fe867118cb31944e64dc1810201f402e80590cca20e43154cb9997236aa6dfca770c5a17c407d8a7b0a9e16544ab8867129615b422c8dbf003237026e1c22f0695) (ReplayFast.packedGroup 6 0x2f6658f857510a21ffc71889cd139e27bc4e889b9132e272c4ef89871d3e19e4424807d1d4a2a5c41b86f50f2e39ac541870f1a521a5c3a58a8717b233f2752cea110493a8e3a883b89c631fe4594870f1c613a863d0879b150e1a5c5454e9f9c0e3a723ffc7ff0fea21242d58b1f00fa28dc2da8d0a9d3b100c54b47ff89261ffa74dc07d00b23a66060816e8fff29dc58f85f1150e2ca44e889b9132e1fd424587fe9d2f1e6437347ff950e1c3423d87f70b6a129c53583751d321fac3ff8e969d33027c04d86eb046a09a41328337070d2e866948ba09cff1f5c21a4e29950638163b7880c963f2c7c5498de5109217c47028e29150e1fe42d18499139627244ef89eb13ba23d47068a8b0d2e39fc1b78e979cb229ba73fce0d15161a5c07d8a01146e20441dd8e5914de38dc1808a7306c22dbc1fa83b11c660a4c089801c9cb3280451b8d650fe938a670280fb163e2a4c6f288490be2168c72c8a9706e61fec4e48e2913d61e5c47a883707ea0d841848e7590be29ca714c47b00fa28dc4e589d113be26e44ee89970dce1bb433c867b046a2a0c7148d0b0fe938a604f809b1cea0dfc7144e758e4609a272cc7a10ff227344e789ef19a5381642485a4963f212458f85a4980319e45d38e7f150d2c7e58f8a971bca1fe44e689cf139227ac47a89ef06e603ec201836105fe2094600879b1c0938ce03e8a370232342c6f1c0bd07652c7e2f888490aea185c53b8de50ff227344e78979139227ac47a891513a226e44cb89cb13be25342d185a501f62c7c08983731bc60d84703c3f507ee1bd45394de3940228dc17f87ef06020c242b78a6f14e603141f087f5069a1154102801c963f01f451b808100ba29ac08c8d0b06ea006405e85ef09ca11ec0ef867709262a1c3fa86790e961b9c41b87d712630fd421a48838f322a2a42ec1df0ced15d602c805d0c4a39d4541857514fe028404e809b0be2378c547870f10ba29ec2ab862f0ff239644e48a6b13d6255c2c98b1f0b292176424857510ba2d1c543485d909215d42f88a7f1cea2a0c7198de3151e220c54b85a308f60dcc387867b166a27444dc89970dce1e5c41b881d10b9220e387863311062a1c3d08e0691071b645a38a7b0aae18cc51980911c0e1fe43d487a7139627344e489df139e27ac4b2897913de255c3388827035201ec44189c71262164c2e98443090d3a562c986e71d272e3c4ae4e918142026c51b8081097a12fc233849c97fb2ff44114e8f863a1fd2746ce71122d3a261b4843103be0e145354de39c6639d4541857514fe212441c8a970c663a2453d84030b4611ec6f18e8b8e1231fc6e788269d1338cc53f8839152e18cc2ba8557198e27bc4e7895b16aa028404d8e878e4a12f2742c71b10113a0e09f8a6a9d03090c37f4e7f8f421b9a73ec82308f632f273dc9cf12b6164a73cc71f17c539de3838be29bcb028404d87070e1a379425e4e758aea016402e86250e462f8a739c22f14dd2f8e050809b17c539c64dc89b69cdf2dbc14a4e6d86d2051c5354e6b80fe0204348868f0f9139a63fc8cdd0ad9399e23a8e4c9ccb0c5c3fa4c098d1e08bc38b86d292a7254c604832c9cc704141b88db9080636fc1b04e6186c22d6c4a54d2995161d7c6948e5f8cfa1ada72ec7170d9d396e1b08b9506bd3956441807a9ca3383461487f88aeb29fc02c805d0c4a16ec2ba85b9151d15d653585750be216b453d85570c5e39444e78e549cb327344e789791caf18bc6ec4e5592f23762728c0a10136256c4e6859308f6389425c4e4198da19c2632c1df0ce23194400497d8b7629aa433c97f12f921761b983f510921ff44e489cb10ce217447a8957130e390453d85a501f60d8417f87ed06021fd45378e510b060d3422c82130d8e2a0c38786b89ca301f451b80ed01ce0462720c5f10142027404d85570c5e37142ca859314d62c7e07d847b163d217e02e805910be18a2718ce31150d38363b0880c90bf2a4c37a83f5109217c451b805d00b228043158e410fea0bfc5b78313075629bc2f783d106d6113c40889dd13c2217442f8913139623b4218832d03be031453585830b7a3832720c6f507ea1fcc02c805d0c562a4c42485f1146e016c50088451bf62d84348816d150617bc3b78751076e0eec1f988171c222774535885d06e2077c48984309bf721242f8808100ba37ec715c01902da36726fdc679146e28045d38a871bf62e865d08a829bf72a2c3cc87610142026c384880d13b62784433885f1322262437385b90d6a11ec6eb46f59092020403f805d00b6016471586f510722a4c41b86290c5639443c987c91c821fcc6fd83b29c832a2c3b085f100fe28dc02d8a010fea0bfc5b7831906260a5c537836b076a0f442f1881713c2217c476832d065603147208a830de6394e23385829ca32a4c42485f1146e017402d8a011ca20ec417f87f316de0c4c7238a6f06d61d743ca83d108de205c4f0885f11da0cb419580c50426160c40186d29ca328dc500874d0e861fd47238b6e9c9f217c06288ed0659392e5d687349c8b217472248eb845e0d3237ace2b109201fc03e805b00b220dc37a83b1076637ec0b8801711d61fd26fdc16d1bf61fd2721cc29102d1bd6547831314de0dbc18d8319146e28045b787f3109220dc3cb8e2b00fe01f402e805b00b2390c40c86f50c4a))) (q (q (ReplayFast.packedGroup 6 0x18e454b8873096e04fc23d895a91032a1c050809b0b2611ec43ac71d097121ce2ba8851151e01fc02d8a01146e34a434b87b71639217e1a185750c2e29dc2a78851151e2a0c519809113fa17c4385867b10e635fc73489d11392117c4dc89eb10bd21ce4288a8f15061c2c5ab85f1068621442ba86170b1229dc2a78849151e253c2e08a830e1639a42308d7f1396277c4a6856f1d4a2a5c4e489eb11ea27344e7897913a226e44cb89870902120c33d8e070b2a18ec43a86e9110221cc519809113fa0dfc53780cf168521ce11a867b0e1628cc04f809b012227f413082130d6e1dcc02b887313ae21fc11e807a910328cc04889fd019a2d0a43acd7f139a273c4bc891513a226e44db89cb13be261c3858a33012227f43cb87a500f622044ec88751d4e19dc3e787d7178e3abc02b818506e610da757c2a708663aa61fa88369d4f02444fe866b03ba015c3b982f90fd1381e06283430902120c519809d013602444fe85f101f61644052813d0ce20da41bf81d714de0c045a18e0706bd3a965478a831afe27444dc89970902120c33d870b146602444fe86390b2a1e845ca86e89d130c0c1954b6f8ada262c35c494f9506253c53b495b81f6165a4a7c67b0e16153c519809113fa35fc73489d11392116422f89b913d638cc42fc99712ae2f843758b950b2d214642f8a8712b6253c1a1857510a2185c5418a7716de349e41c8a9696df1c2433d854f0142026c31c87a11d2a27a623d8e8692b7253c1a1885f0b12028404d8a370102349a4a7c851107217c41a188510aea185c53b854f152e18e44018e8913de27a45b789cf13d611644a7895b12ea15cc2df85950ce2048c5354e8990be2a1c3d08d83068539e61808b7e98a32a2c59dc7671019214642f8a87109201fc03e88510f2e1e847588a9690a317c41a1885f150e2a4c4288c510b1239e46fd8a830cf61dbc7448e3308b2262635a8b3b13113a26549876f10be2a1c33d85f10686214462885891cf239f675386e69cf31c1c7484e338142026c23d84b69c271c2435a4d878fce351621686769a4f1c7c25f84bd08d212725b7c0a1013627bc4e7895b1b5e164a42fc57516de185c6a2871910be1a5c1a188490be21fd469384e10bde3a6c40c8e469a4f29dc500805d08f23594537854f0142026c25f84b90b7e349c23d8a6b129604144f589570b2d35965008a371ac92dbe6a2885f0d2e15d41a18849140228dc2f88a930fea361c5b78e9b1c662a5c31c8e129b0f016c02e84e10bde3a6c3ca8e469a8b217c38c86970aea0d0c03f805b140228dc2f88e791526185c3bf8a770d9e153c22c856d129627ac4f48d450f2e1edc6c34d458d2e351273cc05900ba202c6fd862a9c67217c424807f00fa1edc7584dfb8b7239e26ddcc810ad933364e7894e96c315b459d894e91ff1f8472289b290bf1c6c54588ff16c22a4c3b083430be22024666885f14e60f0c40989dd13be244c1fb8e88999b2a4c3b08a970c7233346d84b61868615d4050809b0c2e29dc2a78839152e1e6c31c882313de273c4ad859308f612f247fc3430aea21245b087f311fe1a3c541882918a2345c2ba861714ee027404d881d100e04f46dd8a6a98a3017402c8c5096c3016402e8b6118a316e43154c2b939e26225b0c3430aea185c53b88030a9e2a2c03f808110722a5c3e586390f3639f437e48ff810201745d3869717410d0e53d8343151e16cc47f4b1d9032351247fc343151e2d8441c88fe914f273c45348ff952e21242ba8a7b06862a3c5b085a308f6169430b809d013601fc03e805b00b2280451b805d0842100c40e88ff10121c1c58e87f50cf21bc47528ea1150e30ac4f84b1d817e342c0a380f706260c5458e801d08a617ba47fca9701f60da46fd836111fe246c4fa8ddf18a22a1a6fdc301061229bc53983831c652d865b08343151e29ec02c805d0b5e18aa5b0ca9314f621242f885a501f63abc5378b611bf629cc1fb8e6e9bf717c42ba884914f6169407d85a3140228dc5b784530bde0eac37a8a97080639ba5b0c57506862a3c549884914f616944288eaf0b4601f402c8a01146e020402e8eb302261fd47548b611bf605ba754cea90fe93ace2d2809f013601fc03e805b140228dc040805d023202dc2c185a5002e168c3fa8ba10d221a5c119824909420992757c57510a20d0c547884914f6169403f807d146e020402e8e1114d6046468580bd1d5e2a5c3fa8ba10bde1d2c758c83710be1062757c5a5017a020402e8eb107ea10347578a729d63169405e80fb1526208403f807d0102017421081df06e23abc53983c3061210c462683609d5f38ac1dc87f51d5b1d442f74e6f860234441b58e6e9d571fbc2b74ea996c211546ce4ea79c3a203274fc5ad168d39d60c086709cdf278447c83609c63246c47f4d458fea1d4c3aa84e1041a39ba1a1c34314f530ae5c786e697b311ec6a24ba1803202f46ce4b1f8ff2272c4ef89dd0be21ffe6188e7486870d0c2d68b1e868715d458f884900fe01f4040805d0ffe38c44e589df130e2f641a18ba11c5610625d0ca01146e2e9c543870d17410d0e5ec8b1f10a21ffc34f8a3700fe1a5c1248a0116c21fcc3fb85751092027c04d807d1d3e16ac2da84a704d209941c383431856106274fca01146e2d843f98575109201fc03e80bd0bde10643a8881d076d) (ReplayFast.packedGroup 6 0x257e529801c9293290c00e4947949e00724a2ca370039250e51a801c810b021400e408381060072020c041003900fe01f801c807700ec00e403180620072487c9f70039021e043801c807b00f400e4057921e015a004c90f0011238e48788e2919b243c4664871921e21c244cc90f113101ee4b8807a90ab25c442a493392e224ca437c97110dd21e64d6887890b326b442c4853935a214a49ec9ad127923564d688d4909f271c42748c9938e232244fc9c7113d22564e3889490db271c436456193b2158249cc9d91271236e4ec88da918f2764463489393b2224a45fc9d7117d23664eb88d8919f275c467489b93ae226a472c9cf11c922e64e788b89283277c4de44fd93be13f2225c9df089507f64ef81fc8317277c0c540b593be02d2490c9df12c9240e4ef8902918727ac461488d93d6223248dc9eb12c5223e48d888e8373246c0dc488b9236222a442c91b1109241e48d8906915b246c45648b792fe22da443c97f110d21f64bf887c923f25fc4b4491d92fe257a16dc9b905b51fc64e287f091cf270c3f848e5937e1fc2461c9bb0fe123064e087f08d1b260c3464561928e158245fc9450ac122f64a4856089fb250427e48bb928613f2225c91d089522e648f844a916f248422542db91ce0b6a156c8e5055907f646081fc911f230c0fe488d917e07f20dcc8bd0371062e45b818a911722ec0c548879172062a05ac88b0169221644780b490fb223405a407b910e01ea43cc88500f5015e43e805690ef21dc02b485990f2015a004c8590011215642a800890a7214c004484f909e00225e0c36d1781253e33d894e972b00d45ca4b43806e2d0a6f9c0c11be5211e01288469d7719ec75d4f358d223cd25bcc37716f13bb61c28eec98730c4c61c4d098d36342260bc36f182d2ee60208bb8821f00d408740db8046036a06ec02301b90876012821c843f009410f423f806e08fa242c0390909121e01c848688cb009c2324bbd804e2ef2231c02708c52ece34d8bb2808b008402240d9804603627adc71f1bb53bd61588ef49ea7027c7a94d05805e3412685c03d1a151276020849c8a9b02842a640f1805603c207ac02b01e903ce01580f281ef00ac07b41e5813a07920f3c09d03cd2efe14d8bbe975301045d44119807a046208ec03d0239046e01e811a823f00f408f40f9805603e217ec09f05f9078e04e81e2849300fc1244479805e11e2119c02d0465063604e818c9def00ac77b49878a02261a1f7c02f07dd3d6639088089aaf0d941b082350fde355c3814f57844608ac14b48478cf61a143438009043e211c4eb88c49eab1fb4185821d0d6d3d4e15782fc9ea3077c1bb84309e9f067c3158f4d80d20fca7a5c4df0bcd3d2626f87529e8f1c0411a8f4586be37444124f4389be1a5c3dc87529e8331b433a49a59372269279fc46919fd3cf602381469e771d242f648ed939e23b279cc7611e6526864ef89a09e6f11cc36b4f358f021d4c28086ce9e671ff44eec9dd13953cc60e383b29e5f031c0944f2d85160ec243fc87f00f53cae15a82969e5318341ec88109e4f0b6416b835e9e4b104c31f88269e4703441ec832c9e4335b433b487b80ae25c443d4f1f8c86155c2c94f1d8fd61ad278dcced13693c663b0880e9e2f17dc56b49b785e609aa4bdc9b7137225ea78ac301020a0db41b18dbf0b313c4e6d88cc91c193c4611a8f0f81f60d8a786c67b15b1212e4258008925325c44944f0b8be2179a784c5f71c19326e64d83b09e0f015c2318877124f271c4934f058926333a781c2cb05920d7a780c29107613bfe1dd83b09dfb0eec062832c9df71fbc6dc492593b2249277cc75f15b93bde05c818f01ed3bd610082329de7011c09e4ef18412081c1d84eef852e0ec270bce170fc53bb602385bf02893bae2fb880c9dd317c43384ee7820a2a72772c23504c53b8e5ef8db893bb277c4ee880e9dc30ac41d84edf8f2e20da76ec23b0d0e1ba276dc6330f56208a76cc29307613b5e24585a69bc70c6c6f14ed58c5a168a769c48b0b453856328883683c30bcc11a8260831b06ec0c681e0932338544c84ed189ba115a767c55715ad3b363f1880f1d97309c4d94ec988e61b3a763c3b9076206445b6478f8eba1fa23c6c78d00d21e3a496c9d712593b16184840d072d312e03380650f2110760e481cd1785106e20e80890835255e1b881df1b7210c462589569ceb27844bc860d1cea2042761cb9706553b06310861f00d5096612c8257097d3afe31b86750a32164a75ec06700d20faa75dc70b0ff62fdc3754eb986960d1c0cd80f29d6f0f0c5664eb5805e1b4a759c3091d630fdc1af4eaf85fe1fd24dec9bd0fe12e4e3418b929d4f08943684c69807e31a2752c02b005e160a703cc6b065937062d785809abf297c0474b1f839216aa58ec01900363a3a4e6c67b0cfa2c224cbcd5f1b8236e243fc9d710fd261e22784e492b716e457c494f8dce32a435a494d8fe237042c948f5805600bc2c2487391ea21cc54b885f1526214458f8a8e91eb2a0c42888818e1e2a3a439c85f10a2208441f485f90a22a3c541885f0e1e21445478575150e0d0c30b8a770a9e1624050809b0be239a443984590b821c7425f4873950e0d0c2ba861714ee153c4288a8f0142027404d85f10ff239a44e589c908b2277c4f58987129a255c2b780c51102)) (q (ReplayFast.packedGroup 6 0x1fd285cc3bb1ad542de0a785d6a16b42bc2f650b3838e17b2858c67509e619c2857c18f017203c2853d0a70ff942b60c78584a157240c48950a98e2a31c2853c9d310ce3f22852c77f103d428e27d8b68a1430dec68e80d51396317c7fd4d4b8efe1b521e2c303078a352a84fc48b0b5541261819048a13b0f24407829f07293f7e1848fdea13713d45b550998786365a84bca6f002200540098968a12b048c3384f178c0e3c5a849c68f190d42460cc8146a11f3324413508d835a02b40ab508b9a6638da844c1b70c6e2cfa60acc150659421e0098982a10b3f2c06d508393ca219c3385081814a156c2ca472d8e5a09f2610c02300423084095507f88ea1b5a83ec8f118aa04aa83dc4750af941e62ad80ad0b2941de237857ca0eb06a433850738aaa033c2b75071971e2302837c5270b2541b63248cbd1925417e43f905f167d41ae33e8abaa0d31e8455c506781a604ba832c1df1531418e43f8b3f2012415c7d1856d08c2117c69b80cd1095418643f8b3f2012418482b8fa2a0c3034c064905f9a6e40d4425505d8d0219fc425505b8c72408a82cd0091a46415e2a98555109541562d985a4a0a71a44368505190fe2cfc72a884f1a6e402481a504f840e0a52826c84f035a22cc0ab504b91ee27b41b0882701f63072824c3bd204d411e2a78af0a08b254c6d550438b6a124c2d350398ffa272c6039038a08311044a0503f8ffa272c6038fa30ae640142308d36a07b0eec0a48396a07721fc59f8d37201211842b9503990fe395459f8d37201240d442790378aaa033c7d150358aa6116c2b64fad86c23c9c7d6810ea067033c2b850318d2e1d5246fc15711be09f2817c67d15d540b62a48672a05716cc25f50298aa61a24472502781aa3d44631cc630659409634f82890ea9408e2a78594a0430ef480fc1d7086140762a788e4a0370c0c1e2901981ae0cb280bc015002200fa80ac73509de1cf2809c6910f061b52808c7710a921f82807c89301b5403629a89869f47344c3fe45fb8bf63e8a805c90713e94026304860516d1401e19787eb0ad21ae2606c0d5181a348a802c5530aaa2d92801c55f109d40065428a5516d537d662e8c5f0d7237d41974fff8d123ff62ae89409ff70ef41964ff98a8219ba7fbc87f12453fd63d58bfd97fa1fea7f9c92d12453fc62af855d02a22d027f7c9371a6d3f0e2a789ef13e6333465d8fc311c9332e66589c89fdb219c3374feb920a259c68683949fd3119406c88991255228642988a09fcf2f7c4114fe58be615ba7f1cbc118e53f8643289f49fbf10341b04fdd8d061eac4a089ed10453f6e44880da9fb31dfc3674fd78d1e1c4c37e4fd58eca34da7e9c46f08ad3f463b28b689f9f036c42988969f9b054c5af4fcb912a21da7e4c099012a19d27e3c67b0cfa2b2c3db8acc9f8b2b9c3178af294ff29fc00a80110026251a7e1c8670b263ebc3374fc188ca00244954faf888e14642b7856d019e13c47d74fbf8cf619f456d87b715b93ef633d867d15ea1edc57b4fbb860625027dccc350a9e17cc2e9851f1f4d3ede2c985951f6206b44a08155060a3ed642788b29f67069c056817702a93ec633d86811f513ebe2328923125a2d9434384869f5b227c72a4fab928227b27d3c6810cfe19ec01c8dab019e3e9a7d4c0390a3e3e9e243800912693e963028fa388c215b27d0c84f12753e7e55a862f15653e7656b862f15a93e6e4588b3e9f332cfc44980d89f2f2cfc49c84cc9f2b155c2ca4f919f223e4e319863915c93e46578862f15f93e3e184835e9f1b0a143ab4f8b8bee2be27c4c6590cb600527c3c52f0a7212f27c2cf6f08aa169a7c1c3f7078610ba763c2931d8d3e062a4854716d53dfe1fb83969efb2bac57487990e693dee08285989ef3071c0b84f77848e1c127bac08d0a6a3dce3ad89c505293dc604180870cbd3dbe020803d0b4d3db60e5811c9ed7077c3394f698a7212726bec6831af93d9e2fb8af69ec33d8458a8767160d3d963cc87329ec7071c0b74f61962a3bd45834f5f90522a0a7aec9cd0ece1ad27aac3c31ad13d4e4b8895f1deb19f435a4eb5805a3ad2694c40d104d31fe29e87cd14cf02243324a63805a00ac1a54a5f8d3e198618a87f48cbb1984045865c94b7021c041866494af1a743fa4a5388ce12da527c1cb023d292e34c86fc948f0c54521c7f5040a0d1a51fc7610ede2c0251dc5f715e528de0828aa0946b006c10684e30eb528b64ec86290af927662c1819d0af92126424861513b128962fb894693bf113c23589de943338dc406876f156d2806642880e93f7019c0b749f7805a00ac1a749eb808200fc38249df8ea627143ca49d98bbe18644e2806a93af16e474249cf89c2115a4e3c5b91eb127163a982b50eb5270e1808f5493831c3c69449bf8e1231fa00eca15003926e650889b8935b28b44d649839452260a4bfca3112fd25c6512897092d328244b44965940a25924b1ca2112c5257e50e895e929328344a449479432251a047ca01011d25165008944928727fc4a1403b805200ea018c9f90061243e00f890e937b00b477a49bb85ba3d4a022c09300660112047c9fb011d005600a808e8027004c04740118022023a00eca4b003926e6523801c935b298c00e498394be00724bfca67003925c652d801c92d328fc00e4965947600724b1ca570039) (ReplayFast.packedGroup 6 0x3ad450e51f3839a071c1da51f1801e0034005852f1306077c21889151892367a8f7d00523db231410e51c3984e470a8f5c05f005600a40a38143022a078a8f0c67f0d022d92297d1e10a5d47a6403880300c200a401691e784ce09ac16f82fca3c316cc39291e0a3cb0e1450251e38c0e38da8eec68116bd475e2db91d3870a20227dcc3d106592806500832c9b6b153c06a8db51b7114be50a805f005e00ac014800f001a002c7dc85f123a626b48eb91e30a5e160c40e8a1113ee25a45bb8a0523b3051c0a181bd03c514be8f18a1523b228c4005800d001e474c4d68fb90be2017c03185b9142218942978a2123ae17c4007800d001643744b2881d13ee2ddc4b4452f801e00340058a1123ae16fc4b2852f0e3e287433d91dca3c7201c40291e1805e00a403190d38976434c25f51df992e19c28eec54f05fe25044ac8db88a5f1fcc75a8a1d0cf6153c02f802f0052018c00587a10e123a5423d84b90a821534295866f011614bc4bc85ef199a05bc69291db862628228ecc00b001a003c8e988391359475e31c91d5907228c28e9cfb900be018c405862b23a316e475251cf87a219dc6ff8816a39b16fc6554c0b981615b28e5d0730436086406b91c988c2471e22f8b5e9f73002c006800f1f7226b450a88f51422181c2a782ff0fe6018403191c313c2276c5fd8cc711ca28c48e38a1d0f2a19ec33e8a2112e21c643db86ff0ea61d5437e82e50a66023c14a84e3082e195c41b51c78fe600bc01691c58e421b4a8e1c00f001a002c6188949062634444b451bf8eba1dbc36a8a1c9f87230c4ed4b778a9e36e45bb8d229f7320e45188a15001e00340058fc31f7225a27e1c8f51422153c31c82ff1cc6281402f802b0052003c006800b070632fc4f789f31976219c81180fb027a07447e186710be6251a7dcc8391462285447a8a110a9e18e417f8e63140a017c0158029001e00340058fb9128e3f0c8df91c1827a201c09f51bf949e047c0e185e89f87078c0dd91b50bd13ee631c854f13f2007c2f98cc71f8627bc4f68ccd197623944908fb90b2546f629a85eca377071420c51b994120c4c4a451b78b5e3a928dac1c103c546ce3bd91b187a6205a72fc21b1cbd46be3c1878100d546b607683489d27165c74986eaa35712042418b40a3530f9c1f4806aa34f0fdc1b091a59c621fc28d1c1650bd946860628580a33f18b42c949538a9e03544a98570a33b113424e519b8c6e3dea8ccc3b305660ee28cbc7e1232b2fcc3fd5193859e07cc13d519198820edc1738f2aa31f08bc368518d8cf2462e8ae86b4a3131fd405d83190081461e1b0916b080221fa8c2c7ed0655460e2768462a30344e435a4b5d84322d728bfc3d70ef6203a8bec681060a25028bcc76f0cf61c243d0917d104a45e437389931b9a309c4da880f08461f8a8bcc7a122fa209441187090cf61dbc01c852522f226d44d98c2b1b9a309c5e386b517da31d4406843b230224bc242858b22fd460627b81eb124a212c231855522ff0d54472516f807245ba8bcc7a122fa208c2928039104a45e40db87090cf61dbc89b87e110b624d48bf86b510c2278c333880ca2ff149421d8639090945f63d087090cf61dbc4f789ed13e230ac6e68c271ce22f1c35a8bed18ea20344079137054e07ac27b818910f6232c5a4821ca2f716bc2d1516f96d245ba8bcc7a10e121dbc16a82cb18ea26443f15177878e17f48bac32d181615ba8b9c6590f8220da8b8c1c3023145be292916d836e2cfa8b5c36105aa0d8a8b4c0c7060e0cb28b3c72322cb011c25d4b678d062d9a7b9c7f31ee5458e2389104a2c3004c00a803ca2bf15644254587805600bc2c3515d88b215f28adc5510bad456605b80f0a2af454c1ca515581aa34745cbcb970659454e0f6829d04f945460f8821ea29f36f43fe507d804600846578be720fa280a8a6c8ad12c1452e3b787e0a29322bc846514793b6246c2e951458a9e332a8a1c90713cd45060a9814f01b544fe60888e6a27b0bdc2174d0f86ee343a89dc8231b621e84584513990c2230289bc099012e1f9a616c789185944d601c80350b2d44ce3418940a26319f4897c75f0d6942a634790a8a25b1b9c3f58592a257202c4205129879244a469b860b0eea2032894c60d079620421e4c3c9224f1ddc4075095999a32ec4338dab212a408a892cdff1019448e2f88d94a2430c441cb511f83be10d288ec7730fc5424e38a9092a237420c71b51198b7243c288bc86d10ed44560ef80daa22721944c051118cde06ac33b510f8a9213e43f0510d8d12213a885c1dd030e19c2884c4752209441e0628584a20b16b42be5103814a043a880c6170b011cb60fd872ca1ff23b419650fd8b7e3d6287dc06b21f314042f650f78e3e1b4287acc851c6d43ce642832ca1e311d42c150ef8ab2164a876cc27209543ae65d859aa1d338dc6ff866ea1cf17dc71b50e581323e02824c3772091438e2a78592a1c31c6463850df925e121286ec5bf1d09436e48a90bea1b31d4c86bc8190bcd2d1e2d98b46a1ab246c4ba4b5591ca19e45aa8700a1a714b42a650d19ec617b2867c5b920f543366e090af0bd142ce85985e6a197202c41f50c9912a036a845c6072115431e30480d71b5543162a4866ea187236413e50b78bf242da860cb110cfa2c0a85fc3fd217b0ef47a850bb8d3e)))) (q (q (q (ReplayFast.packedGroup 6 0x15442a7921e9d6b16ec5024de987ea2876316883693ef0fec8104181886a060421744f389e213cc6c4487d8a5e10c40c1817f1b5514be0c481851b550cd68f882ff001e0034005920f23ee27245ad8de906c203ec1af833513f2007c297884d10fa43940868101003a3cbc502487d9bd2003c006800b241e47dc4ea886503ba10c41e083cf2371213611a8061005200b4162823d05fa2134510452f9bd2483c8fb89d510ca274473889f71d6a28742f8852f0fd242e4217452f943a483c8fb89d310ce46fc50889ff003e47c4804889d13922d6c17f8de906be08d41b08cb713ee21f44fc8029005a0bcc78182650a5e19d40eb81df167e043c904859309061c74510452f943a17c4007800d001614bc4c1920f23ee274c43391bf142227fc00f91f120120bfc4e48b5b1bd20d844ea886513ee3ad44fc81b50cd22cfc2188529077635ac8cb4a1d801e0034005852f1306483c8fb89d310ce46fc50891f105fe27245ad8de906c203ec1af89cb18be301c43e8eb50fe627fc4fc802f005600a400f802d0cee19bc0e881ab03be0774502813d24163c0c216837f12d20cac0f5905f0a5218dc8cb810f0eba287444e520ba41e47dc4e48b5b13a239c475a82ff0fe627fc4fc802f003e00b43f387e91e4e14a43ae8b3f143b1b545b48771143947c66f4920f23ee275443282f9243210ba8dfc9f7005e00ac007800d00163a942c286170be2251c33b866f03be18bc90b4de9801a002c00783f712920c4c4b4840107fe483c8fb89cb18be31744e487f3005e00b48df8a1123e2151c6f48a1d23f31c8c36951f1880628c419a83f5106e1e5c90791f713a6219c4e88e711d6a1f9c8f884270be2486c33a4de993fe27e459f887f1bd147c64e9886713a239c43f384270ced46fe2018a3113ee0cd41fa8837001e0034005920f23ee272417f8ea523f228748df88c3241216b400e51bf801e0034005867d0cf625c43db8a209bd321f417f89ff13f2007c6f4905d0ee61dc44618d3720ae035c10c832e9bd321f475a82ff13f2007c82e88c30d6e086482b4335866a28c4316920f1bd247da19ad20f001e003400587f3005e00b48df875d0daa28743af833512e128361d18294866b482c1dd920f001e003400587f300be00ac0148063105e46d43aa8753074614d42718a0d063a195c32883f7066a047c8f8813d1409482e4fb87f3001e018c40f882f0ea614d42ef84e2a37f003c006800b23ee274c433862d237e077433885f10c12482a8dfc2ff001e00340058eb523ee274473889c916b6487402f91b513aa219465b89cb1242317c603862d10fa27fc4fc801f237e0be43f48547243210bc21b83f70cda252418992210802077c4b48947167e3954196832b1162224c06d821502aa154442785d5087a15b2910c00b00aa18b44fb887d05fe27fc4fc802b0052007c32b8651142a047c9048db90b2a164c502810d027e2cfc72a85bb11262494508856f0ada036421d832b109e085c2325219801e003400583bf079a46e28dfc2ff001e00340058eb523ee274473889c916b648744e988670c5a488433785f1243223d44a38a110ca246fc2a78a14a443003c006800b23ee274c43389c916b618b417f89ff13f2007c2a3854921ca34dc0eb91870ce2043490c921f803a19444a3521d85ee3c9c3f15219801e003400585f10be6482a8dfc00f001a002c297898323ee274c43389c9196e18b475a89ff13f2007c32b86550ca2023c50a82c50b2a164c0868f81232e19bc29385f1167e23d48048a1093ef002c007800d135a27dc4a4831312d214bc4c1836f23ee272c61391bf169127de4fb921913c231248fb5219a37e48461e1880e93ef46fc1b492111396309c40783bb078e27da90ac7c3011d470e1e38f3290fb003c006800b0a5e260c1b9800f001a002c43e810b01fa007450291c323b726e42d88ea4a387003c006800b0a5e260c43e80fd140a042c00e80a5015e03ec90a8a311f4617cc4a386511e5f16d42d24d2f9a5e1ff243ec87d1d6b003c006800b0a5e260c3f987070e1e3ad243ecf2f1422155417f800f001a002c8fb89c916b60d8465b89d3242a28c490c921d0b2a00748e185f3128e19442f4814907ee21f44a480cf23b5487617f91f713922d6c1b08f2f2432284490a8a312386486e1fa862d106e1e5c007800d001614bc4c185f30c0e199c4a389ad232e1d7440f83f7174625228e1cf2f14220bfc007800d001614bc4c191f713922d6c8e18360a4332844007800d001614bc4c185f1238740dc504831307ee2832797c2ff001e0034005852f130647dc4e48b5b06c2274c62a8cb7005e00ac75285850be247e450e870f238626b430b894707ee157c4a4831312d24864317801d0b6225940ef8f2ea433003c006800b18ca165490bca050b6200728e1d1f72386272a8fcc02f005616142f891f71396309c007800d00161fcc01686d50eba20648fc51bf8fe600bc01691bea42b2084297884293ef27dc504521384360f341955211a3ee483e007800d001614bc1b98982a41b003c006800b0be2181c905c8f513714826017802b001e003400585570a9e251c4dc92078c2e1612902c40306bd480e61391fd1019480680288c30d5a15c28ffc56b065d47f660389410d5215b28fdc1db0ced47e640689aca3ef003c006800b0a5e47d63fe89829d6b) (ReplayFast.packedGroup 6 0x1bba0acc36b0602340450a87fd1396317c80c854f13922d6c91989d510ca32dc60389ff13f2007c1b190230b2e18bc8448637116239540ac8bdd23ca486c6c4843b1686121a90dc9ff003e19a480483cd23eb22ac19551e5819e221275ac1e11d6946d691d8e549ef30fcc317921b128d3a960e881e3037e06ec7bc4a29879e077491841bd83c22814007800d001606f44dc85bb0016003c00681bd1d4a26e20decd0103c228148da81bd23ca0e1451451e5863e018402f838907d60ef41fb8d01142a0784502836b005600a43fe9231139207445ad91b7027d46d60f08a05236a478e67a85bf1451476e33c86fea36b003c006800b1396309c8da883923c626b28dac36b077a272c62f8e891a0228541fb89c916b63e3c0f5823524660c0480c89d510ca32dc2a789ff13f200a4007800d003e002c0168983085e0bcc1508f03207218dc13285930e3a120c4b14d0183c228142da81e1140a340408a805f005600a484dc13f236a1692810c33500c2017c007800d00160ee41d9829707e61edc41c91f512c53de61b58335001e003400584311a8e0eec84d4d0183c22814007800d001634048ed4f258c0e3442680cd011462100c0f08a0506020dac4ff89f9001e003400f800b204216dc7bc89830ffa27244ea8bfb16b621947928827104a310c3348f2708622cfc1e69008a043002c006800f1a0228c4201805f03c60784502830106d600ac01491e49ef31624502830113fe27e4007800d001616dc4c187fd206e27245fd8b5b1e4a20946218fac9a0307845028d010016003c006830106d60cd43fa86791ef216dc2d8898314221ff481090b89ef30cd40f08a0500be078c68087f5005e00ac014813f0b0603ec2d08f79142148b61d991d590720fca7bcc00b001e00346808651128e17cc81086790cb2023c02f8f7906020cd48ea922d1292105491b83b90d420ba4172870312821c1c38d89cb0ff2260a916c30106d6469a8eac6790016003c006830106d634b434789e112c634443f88941135a38c44e5836123aa47d659a89829a5b19e44724d019a5a017c0f18d01077648b492281e1140a0c041b5802b00521ff44e48b5b24820d828f5c8c9043d3406696805f03c60784502830106d627e4007800d003e002c8f583f507fe10048ea922d106e260c40e8797242a258c6808b351396274462f8e71171e0cac1968edd0b6a161c5089019019e47d43f187e7055243928facb3513a6219c4e88b8f13fe27e400f842705f23e0481c88470cea149437351eb83c22814180836b23d6490c1b051eb801e00340058e3113aa47d42db838523d5491641c8a28a4870784502802b0052490607d85b5027d34b602f81e303c2281418f8061001e003400589ad07e648b492085b70b62260c5088b2b0c0e34b2920c1e1140a0c041b5802b0052003c006800b23cb47ac09f80fb23ca260c1b0923f9c62275459551e583c2479290ac7c1242948b619a8061001e003400583f507ee25241d8922d106d48f66958912a477234c11f523985de108291bc291082a0ee291ac3d1085d48ce180836b080204341b05019879e4062918c7fd188e10c2917c1d1027d351e1b583f71a8d48b6174808f0f7a0a5a915c79b104946de2c4830106d60cd4007800d001603ec08f81c306c207241fb909b876625220dec02b0052002c0a18147037a047a710c67b12c523d622f884e83c3003c006800b236e260c18f8121070e0c041b58029005a077c68e89c913aa2d6c43288f506be078421a48f580160034007909b135a46dc4c188f51b8a38844dc921b128e18bc00e85ad1d4938861ff89ff13f21004007800d001646dc4c188f51b8a077c68e89d310ce19dc28d887912de100c4e58c072456348c2a8864c91eb002c006800f07ee25242018a3108020ffc1fa91b713060c041b5833513fe27e400f80630be223d4508922b22aa17cc3028609003a0eec1e6894716d219441d88b3f0bce20dc28a8e20a3a318bc6dc509b801e003400591b7130634744ea886513a6219c4e58c5f184e077c180836b07a23c8c1958f5111560ffc200920d03be27fc4fc801f1b8a205c33b851b213546de180836b001e003400591b7135a47a48e889b8a3d30f4406a8607245146de8f4836b0016003c006922d003a46dc50891d50602409c1e783cd107228c406a81df245e03ec08080fd246248cc60e8670a4670c041b589ff13f2007c4bc89751302333447688f917f62194197835f188610d40f582f720bd48c64ff89f9001e003400f800b0be640244a385a70b4a14e43168653011e0b147c08b3f0cea31b4621522f8016003c006922d003a46dc50880d503be0c041b5812911462d6c1b091d588064752916c301001e0034005922b1372486c4a385570c5e398c8ea522b820a077c180836b13fe007c06a854f025222944518c0718be2d6c65b8d25065a0d848b590230b2e181430483cd22dd48a619688ed244f278468852258ede205a911c0a702a9449e1eb9126a443104c0808360a43f1ff46decdbd0b2d486e017802b240d242e42c890aa4331c5c67f52178cf6253260fc361183e0cb2907c523241710f4265520997ba121a8fbc723097145de2a89176a0eb18ec83a51f1821a16528dfcb5b06c53406383802f005a1c3c3868d00a37319e44a0517781aa45da85cc8c313914086007800d0016)) (q (ReplayFast.packedGroup 6 0xcb292dc00b0106021c42186650b5e3dba92cc5e91746495e0c8816ea4ab1dbc5e35253833a18942bd8577096d493e1588294a49b1c044b14ec386de0c0476187faa2db146c8b652498016493c3bf895f2492260c4a28b5307d2494c9268b30a4a31a5c3db8704a49b002c4e48b5b13a239c44e58c5d0efe257c92489830e1e25145a981750eba00c44a1890f24a2465c3f190110a8e0bdc17c8d3710f6493446589c3230d494e1b4837d069203a44b252518016493c92489830efe257c4a28b530eba002c1b98b3113aa21944e98c551396301c62e879707d21c3c0ba803f008200c44a1890f248e258c5e387a304260d3406280e901de25944dc81df11561e9409481012075493e0059249130625145a9877f12be1e143ae87f306262524927897f081a0dcc59889c917f620943cb87a113d6258a927c00b0626252417f87f30e1e020c04280870062250c487841907ee0dcc59889cb13a2272462e8e7116b632dc90e835f06c249343cb8f7313d620dc27189630c5a194433d87a30dca007435a8593087e396a926c00b06e62cc44e88e710e1e05d401e803b0062243c8cb87e305f24394080810d12ca00741bf80e90b6a050a925c38106914926005803f0f0e021401d82fd07021c9413452478d2e1c12325c64b080e20aa922c6390cdd490e1e8881696bb118422f8b5c9dfb185c40f8efd0b0949065f08481099e22da917c5970a4a1652916c219060a0cba90dc1050251337666e8570a1eb43d45e5520d87ea3d428fac9e11691323e0228c8ea3c70f3410d8332a3ab155c3178592a383040c8e041b982a20fec0dc51c18c8a408a8dbc5510be639a27f2c0d50aa23f92649c3d901a20cca324c64919253ad62ab8eb4a0431eac4124fcb8c5e42027bcc54109713b7e179842e9d6b190c2ca4e278c0e389a752c2f721c9389e8f487ef1a45356e32188269aaf28946884d4b8aae18bc2ca4d018c0e3622508c54f128128262a78596940b179c4ffc53d0ea527763de8655106d26460d481ab104d161e17082fc866b34cc5a442d593221f9a0f0cc27122500b64ee87fa805717c4406401f85aa007a014c1f503d60caa00fc2c9085d003e3488d4a801b0c342aa89408017003c006800b03c2260c19a8587003e28240158029005a2cac4e489d516b6219450883bb085e10c417981d103be28141bf813d04c203ec11a8364866b002c007800d07ee252400f8a0913fe07844c189ad1656272c6138335005600b41a6920d1c4d298e33b8a4f8fba10da518c1052045288647c8cbb1aad28561fa84309423007c5048335005600b41a649ff866a00ac01689f987c20d32426c45f0ad9161e00f8a09066a0da453141e1803e282419a802b005a0e041a541bd8bfa20420accfcb01b101860ef8964805f15442fe856e803f007c5188403005e01840ac89f510ca2842030cd01142a007c0308a30805f0784502802f23c505666808a15003e331c518402f803e28c4680802f1429018647c805f93de331a017c9c917f6331a00fcd0103c2281418f802b0052003c006800b037a252400f802f00be105c030405f863e002c007800d037a252400f802f03c22814015802923820564044805f1c622754005800f001a06f44a48d0106d60c7c52781c3204220da0acc31f0016003c00681bd1292007c0178d0103c22814015802900c3047c8e0405f863e002c007800d037a252400f802f03c2281401580292382007c6808a15063e018402f91d5236d00be19a806100be078c0df81bb2459007e005800f001a06f44a48d01142a0784502836b063e0cd4030805f005600a44c187fd1392274c4ea8b5b10ce21940178a1107ea007c4dc85870be2056409f81d103c606ec3388f7907650566017800b001e003400f89b90b0e260c6808a1506d61ff44e48b5b063e018402f91b7103a0fca00fc00b001e00340de898306d61ff44e48b5b13aa21940178a11109a05646808a150a9e002c007800d037a25244c1836b0ffa27245ad89d510ca00bc50883f5109a48cc4e98867196e272c62f81e1140a0c0419a89ff13f2017c0158029003e03ec085835b027e3b7c0e881e303763afc33883b3167e0eec8fa900894230784502830106d6017c015802906c203ec752813e909b0784502830106d600ac01483ff1e0645ac21a80fb245d00be007800d0016260c1b587fd13922d6c180802f07fe21341af402f86d60c046808a15001e003400589830ffa272c62f8eb5142240644e48b5b2466275443281bd12920cd40308029005a00bc1b0835f021608d40318d5b03d608ec1958a2107761c7413289bb05fa485620a83b09ab7153c3fe89c9196e27fc4fc801f207218dc2c991ab111f11f437bcd5b047d018e1e686f7065500be6808eb506d60c0450a800f001a002c4c187fd1422153c4e48b5b2466274c4338cb7037a25244ff89f9003e0fd40ac810b06b63b7c2c9847b005e258c03191aa811f223c1e6827e80c7003c006800b13061ff44e5854f0d0e2502017c02f0052003c006806300161c7425c85410cde17cc4a3921b0cae195490a808f24770914381521b906e1f042a64edf87ea1ff44ea886513a22e3c4e58c5f180e0cd44ff89f900c2003c006800b0c5a18bc2c89089128e486c6c48edf144220dc90a87c30f6e05ac14b83b89dbf27e400f8edf0d0e11044254edf9dbe) (ReplayFast.packedGroup 6 0x4b1e390868f0d2a028404f809b00fe12fc36392c584920992961c94111ee2dfa83ac5571f56356a788c0bf0fe91bd62c492bd06d2027404d807f00fa02042a786071f46031409f80fb023e16546a580bd0c5a17a453f46b1a0ea2a5c040807f00fa162495e837f212e0da43588e7707a22a4c1de8a73079e0f341dd87fb13922d6c919830100b6017437a92c30eba1e4434b8f10a58721cc40f46f587760da43478f110eba1b4440f824b0dea20c437f4f118ff627245ad89d11ce228cc4fe921d21ca465c3f487970846338c37f4e778ff627245ad89cb18be0c0404f809d01363b0c1968213018a0994788813e8d63020403f807d0b124af41bf909706020da404e809b258603ec09f80c50d6229dc3878e7715051ac63fe89cb180e317c741832f08b21ac41098cff15054af604e809b00fa4af2961c0a101360da43878a8317c612f453b847b0a9e487a960c71517c54afe22c86ce9d07027404d854f0ae2031406a8e82a57b051c0a280b7023d4aee22c8ceb10194ad636c80a10136020438392b4a0eb1fdc41088429ceb17cc3bdc5e714fd192631c8a33012227f46bf89cb1392274c6248c2717f6219c73a880d1b061924639877b0ef21ecc83a8b6aa57303b42c052b78486099295ac4bd233a12fa959c49d08aa114c3a94e3388b238ca958c3e106260ec2957c75f0e654ab61498758a5570c4c1a392a987ba0f7c03552a7862a1a54952c34b068e1b44369819b0a1e0b0403549af90b626ba951c41525431efc41b529f8e36301294ec80d10221dd41e58d36a25b2f2465b912ca53705940d05299923e27ca94bc5af0af94a56288819f00d5400e2ae9002a52724842e9915b104e148c0d780a702f20b6443c8e55167e22d4427905d02aa4a4618789409887091437f49919d3e2f940e58118859b20946218991059a2cfa947ceb115a14a3601380250d794a2e006830b109d4a263559184a50f20dc2d581c902314a165989283973234fa674c40d169a0d7c3cb8ce8a37b46f42f4528181ae49ec64b8daa927b133449e88b492cb29ac00980150022259290bc301242d49fe180836b06bd49f62a48605248949ee0ee86090ce149e60cd80f0a4ef1e6455d52758d46217c1be81df166227544328d95086149ce17c8b6aa4db11642c281df0ffa274c62a926ca1df10ec877527188b2158c883843b1002274c62a81df025204bc2c88c6509ee118c4958871008949a622c9104a3531d743e8881f077610da8cfc3690e0e20044e98c551396317c603924d14d616d49348a7a99af1a8c1b4831f013e026c02d8cd7233e2a1c33d870b1afe3aec4e589d1046a31745c782650dce084c11989bd0f2e2f1c102875d0eaa27028cfc3690fee0c7c59889cb139231745ad8cb713821a5c3db8c710dfe29ec11a838706020d7c2dd83f514ee20dc2a7919e99af0da423d8cd7150e2cc44e58c5d13821a5c3db86fc99af026c050847b09721164351885f06d2027c02e867b0e1635fc4e589d113aa31745c788650d6a1ae43ae82130de6099411a86e90f2e1f4459b8479103e16ec1dd8cd68017002c8d4516180164582616c00b185946be00591aea313002c8c450178016405a763c00b1d8d0216005808494b7002c52d484980162122041c00b010500f6005803c810f002c043403f801600fa7b7c00b1edd0106005804093d7002c4f54f8580163e12760c00b1d813ae60058eb896e7002c5b94ba580162e92035c00b00d52db60058b6c96a7002c5a94b7180162dc2934ccf513920c042a7871d150e19ec461524d946602444fe91cb81aa077c91691e3025e41647b8c86b00893c1e38e8a869d0f067c0c983b497a31fcc5e84e21a39636aa506cc2712822034794843f0c16181c783406180163dc44af803f00821fcc506870112c649a42dc89830e1601843ae803b1afe272c62e8e210972142c9264a0da4d2200c005803d0082283493489830e0e1fe44e98c551d0e16ec25689650b0a49be0ef837d24db031490d526980160184743857d0a1e3dc422c895f0eba010401d924d097a1c1c934926b90c227443fc8725130549a638386b50cf61c744b1524d8016021c2a64f719d0e3dc486789829ee3002c04380610efe1e242728945185a3a1c01e8041249a2f4c23a8585031e17b47b8524d80163a1c0308789010e1dfc2728971007a01042d585e7003a251c2ab800b249a0bfc020803b010e11d42a684b90ff21c544e5913312c5499e3218822a4cb141427252638cfa498685c87f8a4b316ec07852538e3a1c02710c00b0fe600fc0208459095a1ad43808e209d0f2064030c00b007a01040308a0d97a60072030c00b1d0e260c9268a0d0ff2274c43380870c3e153430b89470be200f4020803b0c5e19c40e8925300c243462dd813e9d0f002c506861f010e1534020803b0b723a1a506c81f141a002c041803d0b7216040cd833d03c63bb40784a0d8016260c40f924d0ff2272c62e92590b0a11640428a0d0fe6021c868925f0eb225c469f847512bd497e28084e2941b0acc506525b85720bf2926c00b0fe600fc02087070e1a493292cc33d24be25a487dcc5f139633d2868c00b0106207c92c87f3128a496c41c882f130627ac4b1870d0ff2272c62f925f0b0a43ec18e91a907d2140486850fb80160f8c1d283e521f5497e1dd82ff018a0cf44b4925d86f2))) (q (q (ReplayFast.packedGroup 6 0x2a3c02e92cf1c1231442b78ced980e347a628c6fb151e1bd409281590c0e01742b192cf1506382467689e100fe01f40408551101a29fc3b385e915164b1c77b46f582b21bec54787f30cf201742c08a770c0e1bd45358c5106d20dec537834906960eec109822f15064b3c7048811258e27845458c2b1abb1d9c35b4c5182b2160453b86070df62a3c3fe89cb184e35723b6c4590142026c22a84b68deb049404e81590b0229dc30386fb151e026c0a3813f06d203ec37a87fd1396309c3b68a7b0b4611544a286950d3e3144541476d8df62a3c3fe89cb180e153c90f8e331b111bd60ac86fb151e044c53d914f0de90566092807f00fa020402e8de50d221a4c34a84e5128a179c53f912914f638a4535815914ee0384297c4750b0905662ab86930d2a2514051869115161bec547868f150e02444fe85fd06e61ff47d189cb180e309c8998d89037a203427c852f06461db40ac4e299bca1bec547809f0136432c03e807f0102049402e8de50d221a4c27285e714fe44a453d85570df62a3c3478a870d2a251402d82971516202c3f980590ffa38a44e58a77226611d42c280b901ce425c1818a7307e60eda894c07d00fe0204092805d1bca1a4434984e50bce29fc2da8a6b225238a42d68a76a2531bec547809f0136432e1b4837b14de3d7e117872304d538a62a885fd0df62a3c3f987fd1f46272c06280d5184e29bc0de83bb11d5379609286fb151e01fc03e80811506379471486970d3e1a7454389451afe028c4e58c0718be3d7c1b490cb212e4b7453b912914f616d453580d5005e29fc5c08a7306060f1c19651298df62a3c6bf89cb180e317c613917f238e035c519809113fa4b2c5ae9128a597317433c92caa38f153c519809113fa48b46d585710c22183c8e352dd810201fc03e90cb212e38a434f92dd0df62a3c5418697150e35fc4e5869d128a04942c280b90bd229fc2d68a7b0cf2155c96fc30112814b7654186fb151e38a434b8a871afe272c62e8de525a719e496950cb95061bec5478e290d2e2a1c6bf89cb180e317434e869f128a379433c90cb258e1614969c45925971dbc35a52c78d3a1a7c4a28a830d2e2a1c53b86fb151e35fc4e58c072196309c092880b0fe601fc03e805b00b202048948213069a0eec1f88b81037a29fa894c6fb151e35fc4e58c5d24a93d7e54186fb151e1a5c5438d7f1396301c62e869d0d3e25143f98f5f21960d2c1099254a197049403f807d0102031405c80e70bd229dc0178a7e9ebf2a0c34f807f00fa016c040909704661dbc37d8a8f0d2e2a1c6bf89d1171e272c6138c5d0d3a1a7c4a280a3024a19e4519809f0136024403f807d13fa02044068da30d6a086c10c845909ee098411a86eb08762d9469b86110c0629dc53f8585017217a2714cde515061bec547867915161bcc3b38da29bcb2a0c37d8880824b1bec09290ca9a431fe454741259a421bec54780a1013604942be8a770c0e35744f08c49097e12dc3788b29150d35767068a8b0d2238a2092c08100ba04946f28a830d221a4c34a84e51ab9379637d8a8f024a29ec31686790e1e1dbc3fc89cb139231746138cb713821ad434f869d21de251440684f7012201fc03e89fd0102181c3068a7708c61614073892b212e45fc02b41258c5a1bec54780a1013601fc03e8081220a19442da859d14ee29fc53584b90c0e1c1c6f28a830ede20344f089e5199a3124433802f100204943384de58c0e1bec547868f0d222a1c5458d319a622ca2690c07f00fa020402e84591a42194453f85f71bca16b453b92cf0aa21a445b08a8a9bcb17dc22c86fb151e19e46f2898915061b045f18a771b4b154473449898ede2622690cda515061bec54784590cf21c3c3b78d209b4b114404086910d2a261c6aec94501461a44545868f150e29ec316807d0102197c96586fb151e19e4519809113fa1e643b0870d0ff2272c4e48c27134244b48948735090209e45b249e98c0e2d8237dc6fb15061a3c38f80a101361a4c04089e90b66127425c86c7013e35725b0c76116c134ee316862f0ef5300665b91d48df71a8c4f480a1013e026c02e8c010e0e1c2454386971bbe16fc2dc8a7b14d629dc96784b91a2e1bec06a8269070229ba600d2c718021a8c4f480a1013601742dc92cf1b4a34ec22a84b89b4b200c4f44c9f870209a2600d2c714f6300453786a313d21fcc33c869715163d7c92583bb193e369443089e31ad236ca963c5b313d136064038d809b4b2a2c3798da498031a8c4f485b914ee16cc2df8a7b14d6035468b86970d3a200c69d4ba787760cca4f4c8510142027c04d805b25a629dc2c092c713d21a6c5d3871901ce12f411986fb04c927a642892d314ee15f422892c71506160422c86790142026c03f807d01022a1c3848c010d3e2514073909725ba2a5c9668ea113de37344f489bea5bb20e4549876f0d6a4b6e43089e3169530069638a83150e1c2442892d314ee15f422c8a8b1b8e300454b883915263d7443089e3169631145374c01a58e2a0c38488510142026c9668db113de37344f48c00a5b3078421852d783be390296ac6071c194b4e02e8563258e4b3c050809b25a31c9425f52cf88a211e2750cea110454b3603f807d01020174316863914f6168c2d286331a36115453f84e50bd21a7c05e8944a59729cc964c16d0bd9) (ReplayFast.packedGroup 6 0x16d47048a6b125e25b47198485167e11143d9856d0be61932093c15915061bec547870b0c9229dc3fc89d310ce27445c7862d1a36162433c88291b46118422f81270dd61ba423d8525090a168c704892e824f056433c86fb151e2a0c3858da30eba192453b882908be11846a087f913aa21944e9886718aa27445c789cb180e18b468d8589146602444fe8de50dce11ec29284850b4624d45ee85b510e229ac7198e550472002402280c903be049a719c1251526056442f881f07761bec54781b703560df42184de585ae37940db81ab024a2a4c0ac885f0eba207c1dd8e298fa210ca6f2c5290f2e0494549815910be1d7440f83bb0c5a16243248a771466027404d8091167e21e44b78e09259a2a5c32688370aa217cc1fa856f0fa2379421780c51cd938262da8de514d5365e1be8d969bcb192453b8159150602444fe87cf0ee640248fd8b689a83056454186fb151e1c2c3248a770ff227445c7862d1a3619e407d85a50b5611ec25386e70dd616d42948a6b1bca20a422f8d409bcb08d404f809b0426099268dc0810db2347c0ac864900ba4b3c050809b1a3612da68fc4550939346e68d86fb06e62a3a68dc15915061bec547870b0c9229dc53d87f913aa21944e88b8f1396301c0928a9310be19e404889fd18a2346c3ae881f0776347c53783e114e60fdc43e842f054a37946c4882909f621dc46487ff0dd207ac10e4de59a360494549815910be1d7440f83bb15061bec547870b0c9229dc53d87f913aa21941f08a7307ee10bc15289cb180e21f433c854f1bca0c444a04de58c9229dc0ac8a8308be11840928a9310be1d7440f83e114e61bec547870b14f61fe44e5854f0cf228cc04889fd10ee4a444274d1f824a2a4c0ac885f0eba207c1dd8a830df62a3c3858d1f1d853696152842e9a3f056454186fb151e1c2c3248a770ff2272465b89d1171e272c60389d30a9e19e4519809113fa1bcc35982a904321c9c6c4857109f6035c06788771a6e213c49b85f32481346e0ac8a830df62a3c385864914ee29ec3fc89cb18be301c62e86791466024403f807d13fa020435a8bc70de61a7c34e89450146346c84b8e2116ba0c042b581890659346e109809f0136098432486fb06fe1702628c6d900fe082c12447ff8eba1f4440f83bb085d192637d8a8f02b22a0c0928a9310be19e403f807d0102192422c84510ffe16040628c510d2e1a7c54389450e1603840738a6b212e0dec3fd89cb18ba317c35a875d103e0eec676c3010659323e3af894e98a32a2c0ac8a830df62a3c387864908b24a0c3fc47ff82b2192422c86fb151e2a0c33c87ff0de61c3c414c7f917321ae23ffc1251526056442f8a830df62a3c34b8a870e16192422c86791afe272c62e86b50d72084c4ea886513a22e3c2dd8a6b095a027c04d837d03be46a437486c3846a0992324c07d00fe02043248a7f024a2a4c0ac885f0b0a2a0c2be88290d3e1a744a280e7212e038453586fb151e0dec0628697150e35fc4e58c5f245a272465b80a3146627f42d68a7b0aae18bc2c9848116ca21a40ac8a830df62a3c5438d7f13a631546474649824a2a4c0ac885f0b0a2a0c2be88290d3e1a744a280e114d61bec547808100fe01f4073909706f61a5c5438d7f13aa21944e58c5f01721fcc2f687450ea23bf440f8303077629cc90683b88aeb185c2ba41598d1e2a1c3488a8b024a2a4c391879902b201f403f808100ba1a4c27287ff0be219242f38a7f0df62a3c33c80a1013617cc53b83730ff627446288b8f103e1b9c3618dae8c931c8c34786930102192424e8a7b0c5a1bec5478a870d222a2c33c80a1013602444fe81590f3212e423a8a770ff2153c4e889c91d2a2e3c65b848109061ba4362cb952045192631687ff0be219244f786fb151e1a3c5438691151604945498679013e026c03f807d01021c8c0ac87991d422a5c3288a7f0be629dc1b987fb13a22e3c374823518a2207c362826498a319e40ac868f150e1bec547869115161e643fd89d1171e1ba411a89cb18be1ffc2f8809f013609a413282130d8e36342c247ff8c9227bc39187ff0686314454b8a7b02b21bec54780a1013601fc03e808119da18b43288dc514fe29ac2da8be3097e29dc22c8da499db1ffc53d868f150e1a44545879902b21bec54786950d26251433c8ced0b46169423d81130dce29ac5c789d11b3d33b632489ef024a2a4c34786910e461ffc1a18c51152e39ac41b83f514f62a1c545879902b2245437d8a8f0cf2028404d85b50ff229ac4e8837d03be2e3c21886e7077611ec40f86c30971314602e80810d221a4c2728a8b1a3636c23ffc68f0d2602042c4849d0e46056437d8a8f0142026c3fc89cb180e12e422c84751b1229da324cc490df62a3c3fc81598d1e2a1c37d870d151d0496092864902b2017402c880b0c551926347887282b304941a1858901022a1c0ac8a830d2612743488a8b0df62a3c2f880a1013611d425c87071ca1056637d8a8f024a0d0c2f886491afe2a5c4e58c2702b11bd60b683b682b304942f8880b0ffd04960ac86fb151e049453b907b15061c3c37d8a8f19e605640928a770afa41ec9698a82824b1bd40628159024a1bec547807f00fa020402e8c510d1e1a443498695150e251427280b70bce169453f92b519da00ba628c1590c0e158c37a80c50df6)) (q (ReplayFast.packedGroup 6 0x4b9459889c9196e46d4974ca7b24a7124c92952e78ebe1f8a8dac1eb146602442a79023245e18ec8da52e394ee04948658a971bbe1c6453d86ff0e02153c3db847b1516165c33e915d928225623bdc12521962a5c1b083f50ef6084c9738a8f1662272465b92e31662272c62e86a310e62a2c4e0915d25094b9e04f809b0e3209923bdc12521962a5c35188730142026c03f807d010201749728a8f1bbe16e438c8a7b097e1bfc417883908b2119c3db8a93151613943b7867d0d76261465b8d4b0ef54b9609290cb152e2cc44e48cb71b5a2a2c971c7b7106e1c14316847b09263dec53d52e181f604145f28a7aa5bb317435a52d3803203c26e7cdcf10554b3625e844d08f14b2e8928670a58f0a94155843689eb13ec27a8676a57b1c7463852b58cf61ba2713c3771c4d4a463b3867d1ad21adc1dd8213068d4a0e3b98d36a4e7049472c41ff813e026c13581ff04d1487e03e8059243e005c149816ea43f01fc02d894502da0a52906c633197d47ee3038c30a197208442190cb23f6483453583850b6e31140a3520da3f6432c53b8403146602444fe81df06e2483431e863f24e624544bc8431086a0a8c17b8b3f201219dc7c083cf243d49ce1b888ed114e3334926921f8e4a16cc6028a6ea41b0dc40ef8403012227f465f89ef13e627d461588f910ce219493d8675086210d42a4854705461f7472887df10ee488446489c2994b100c4b08cbb10ca25e44f78ca4a3f7432c53b8a7b0c72153c8fd8a6b1b72017e65d805ea3f70e142df92bca38f1c6c37e517f84920982865c85108060494050809b00fe01f402c80810b7231143929097097a20241b5830108f60e1453590cb14f63704894c0f101761fd2865c63916fe36fc7bd506f818a0cb40768a6e9e670f446764efd824a1fd24efc46f13bd3bde3e687549d4306cc2ca4e9b8a9e39a273ac3d51cdb18444084147813a026c02c8147028a02dc07b4e6b86e60d92728ca33012227f4719c2f724e538263bb8de585f21f8a6d4c3d30eee3cca6c6c52920dd35ae4f789ed199a309c95d856c9a8317f406a8d1b9a2232040174c95824a17a43fa83131d3525b628d85290fc11bee1098bc68c93100c5bf445589c2179a0acc045025d049e1f08d6a824b049c0928a8700ba056432492cf0142026c25f86f1096d049e0928a870d2e056454186f315161bec54786790e1e36a2092c1251526056442f8a830df62a3c38581270ff2274c4ea886710ca25b43ae881f0776115453581df06fa314222ac4550b6a346a628ca4f0ce925b60ac8a830df62a3c385864914ee11543fc89d510ca274c4338c55139631740938d1b0cf202444fe86b5178e11842da8a6b24f6077c1be8dc50ad622ac097886d90ee21b4022488386f6455406a8c9488ab1bec547864902b22a0c38587f913aa21944e9886713a22e3c4e58c5f180e220c0938d1b00ba4b3c0928a9310be19e4050809f013612dc23d85a10dce1bac11a8455103e0eec4b68a6b18a20dd413082131b463b0c3e88a6f0776049454983e114e60fdc2174c5194d60eec0928a930df60da40ef843107ee29cc1f0838692db0eec3248a7702b22a0c519809d0136024403f807d00b227f40408145027e0da40628d8d0682425c07b927b065a028c3f78b5d0ae1115633c815915061bec547870b0c9229dc3fc89d1171e017496780a1013612dc23d86eb0dce220c68d85a108aa272c62f8c5d14660274048807f00fa27f4040875d0d6a2f1c22f81eb12da29ac0a2813f06d231444a280a301be2d9484b88c504362d744e1901898a3056402d805d18a125b60ac805b00ba25b4628c69f0f2125b60ac8a830df62a3c3248a770e161fe44e58c5d0eba2f1c0f582130cf21ad422f82d7046a274c62a8a33013e026c04889fd128a028c42587a304c221ac59f8369008a04040ea812c9107346c2d185a508aa25b433c815915061bec547870b1a36168c23d87f913a22e3c37384550b4a044c4a2869f110525b6535896d14d60494549815910be049c37d8a8f0c9229dc03f807d010201744a2869f09ca39d46e2496d824a2a4c0ac885f0df62a3c3248a77024e2a0c385807f00fa020405e85e906ea29fc3b6c5f318c9049e6a0815915061bec547870b0c9229dc3fc89c916b627445c789cb18ba19e404f809b024e084c4b686b508be37943b68e0903d607bc628826106d20d8a3b6c5290f2e192453b81591506117c31686fb151e1c2c02e92cf024a2a4c42f86790142026c048807f00fa27f404084b7259a1db423d8a970dd620dc3cc8a8b0d3e10644a28b81014629fc31a8b429c1327445c78de50a522754432862d1a3616240ac8a830df62a3c38581251526217c33c8a33012201fc03e89fd010216d43798a6b0d3e1a744a280a31096213c49784850dd60b5c72a86351c6629fc3a285e69bcb18b468d858902b22a0c37d8a8f0e1619e451989fd0dce1ba423d8525090a07ac2d1892f0de6212c34f869d014625124b6c12702b22a0c37d8a8f0e16192453b87f913aa21944e88b8f1396301c3168d1b0cf228cc04889fd0eba0aa44b686e70dd211ec29281eb0b4616d45358e3306ea08f4830496d82b22a0c3b88529024e056454186b30eba1bec547870b0c9229dc3fc89d510ca274c43389d1171e272c603862d1a36162433c8a3301223794375847b0b46) (q (ReplayFast.packedGroup 6 0x2a3c44087f913922d6c4e58c5f02b229ac04e809b00fe01f4040836900ba29cc18483f706c203ec1bf9097077a0cb4062813f12fa056453585bb14ed01760ac8a6b00ba0dfc537425592160f6a02ec369151e22043fc89cb18be301c4e486a30602095453b901912fa017438e8a871b0a34ec6904d858cf60c0454788810ff2272c62f901913922d6c4e88b8f180e05645358a33013a026c04889fd0ee21dcc69088771a6e0314067813f01f60d8c8c3823b0f46213c66bc47f0dcd0176050809b00ba487a4bed0cb152e2114547919f19ad0956422830106d22a3c44087f91396317c351885f02b229ac12a83bb20de360212ac84506020da454788810ff227245ad89d11ce2272c62e86a310be05645358a3313fa207c3ae921d12fa361411a825524fe39dc20083cd079e108c87287e892fb05644be4d858d46211442f881f00b6432c54b884500ba1a8c3c8875d10be2204092857d0b02116435a867b150e1edc382848d231136062dd85809aff03b42c24d799692425a6b2c0fb17e134ee62e8a33012227f40678d3b0ef6118422f8b5d1d86368c1e691dc8ef7301c62e877a9a77033c519809113fa18142b586bd0d6a086c10c867f16bd348680c8a33012227f491691e3065e40fc30292011a6d27061fb8d848de70dfc2dd80ed1e7905660ac886113a21bcc8658a970d46270441c8b211a4127060ac886113c601fc03e808115261dbc4e08b4b212d270609289c10fe93316241919a943b287433849c183be0c4c53983c306e20fdc96c880e866b425c1bd833482b31bcc543867b02b22a4c3b787090d6a116492a82130142026c42292d1013e026c6c0476d813e026c03f8725258905668658a971b220df43798a871afe275443289d1171e1a8c42f87090cf605643b681df13821b9c662875d103e0eec1f0843107ee29ca662c6f3150e19ec69d86b4938305643798a871afe275443286a310be1c2433d81df23521ad422c89c08edb1bcc5438d7f13aa2194351885f00fe01f404090970eda33140ef91a8998b05643798a870e1219ec66286b49a7749c49348a7a998b1164351885f138344149368a7a8edb05642b186f3150e35fc4e98c5513a22e3c73887090cf628cc04889fd256a1b9c808876d178e1ad43f087e3135e086c21d85470592118c491892b16ca21fc02b810716f11db63798a870e1235fc4e88e7120222e3c33d86e7256a275443289d310ce3154351885f012227f43ae8773103e0eec0ef8c51003e3d448b7835b16f1056603f807d010229dc3b687971382425c0ac875d198905663798a870e1235fc4e88b8f256a39c43f087e30a8e0b240ac4cc58de62a1c6bf89cb18be301c351885f1b2a035444186b3066527063798a870e1235fc4e88e710eda1e5c8088b8f0cf61b9c95a8a7713aa21944e988670d46217c04889fd063e27043ae8773103e0eec0ef8c51003e49d421b916f0fba182433b49c18de62a1c3848d7f13a22e3c33d86e708f64ad453b8e710fee0484050809b178e1ad43f087e3135e116422f85470542087425b88c50b8224b42c484848edb29dc3798a870fee432c54b87090cf6048409280a1013601fc03e8081198a34ec5378d790d6a116425b85c11382297c3fa8d65062e0c4c7b984e1250e29fc316876c9af31a8c42f875d103e0f8453983f724e934ee53b86f3150e35fc4e98c551396317c603924c998b29dc3798a871afe272465b89d1171e432c54b86a310be1c2433d812500fe01f4040805d08f61bac37382d70f461e645458cc5091634ec84b81590eba1d546bc875282b31bcc5438d7f1396317c06a922d13a631546038a33012227f45e3821b20b2418443581d502b1331653d854f198934ee0928d1789163962662c47b00fe01f40408a7b093a164c2298d3a8de71c74379477b9e3a15b2379c6f3151e36cc8658a9702421a8c050809b06ea4b343db8a8b1662272c62e89c1236a34fa379c77b06e21bca3bdc2ff1df91bce8658a9725c21edc545867d193e377c53d87191a2e29bc3bd80a10136311472286f30972041422c8363198a1aea970c719024a1bf4722d0cb152e327c6d98a771bbe29ec2a7810510724b8c54989590c0e391268bcdb314ee1dec8658a97024a345c3db92e1151e377c38c8a7b0dfa153c1b8810506020d8c6df92e2a5c3432c54b8d170f6e36cc09086a30fee1c74966c1250142026c02e86fd18e212342e08479097d345e6d98a7701aa028404d8a8b0cfa345c547837b0e3a1c3c598875f1396317435a89c12369345e35180a1013601746ef871914f6345c90fd2cd097d36ce6d98a8f0ef604941b892e11b3e27245ad8eaf06c5375e18083629b67432c54b88391526275c1b4877b00fe01f40408381212e4b845a5830113c223e41b14d7989c6194490f85e8935f1a040f586b68f6b26bc3da4c9fa1962a5c3b78db290e71c6c37f477b824a432c54b82350d4621cc03f807d010201741b88c9f0ef623f4718891d13aa2cc45478ddf0e3229ec37f87011a961edc23d848d14fe3dec2728d78993f049411a810525d11dee8658a9706e2049411a80a101361dec3f7830114de327c5478b311396272462e8cb725c61c143db8a8b1382375c94252e388f6124c2cb8a7a993f1c6464f51b588b212fa64fc09f0136327a3bdc125046a1b648b583610ef60fd453b92e3151e) (ReplayFast.packedGroup 6 0x1f419b909706d6016c54180a1013612fc25e8be308b229dc3fe89cb180e01642498a7b0d6204747414059828e016c5418be30142026c25f808100fe01f419b909706d62a3c3fe89cb18be11a425e8301013e027402c919d03fe0e1c3b6813f018a03dc197801704264b123b6c1250226251469d87f4828f0cdc02d8a831bf61db40a38a6a94e704a4428c8ad12a91db602d8a8300562a4c6fd8a77010201fc03e8337212e0dac3b68ca514f51db6092805b1506214410986d100562a4c040807f00fa0cdc84b8dfb14ee027c04d8ddf0eda20e440d82651a76081c54b84210762100c8248a7290a3016c541802b1526020403f807d066e425c6fd8a7706020dac09280a10136304c48a885114d603540ef8dd51a8e23c45398c550252041453d85b30fea12fc18d831908d22512609c08100fe01f419b909700b62a0c6fd8a7706020dac04e809b11da23e41978dd5018a29ac2df813f01f620e474e836090a30cdc02d8a831bf6051e2df81468057020403f807d066e425c02d8a83024a00ac1e8875d10a21b4453b82130c0e2a2e6448d4c83ff016c5418723013e026c03f826903fe0922428c05b150604946434337866e0da402d8a83013e026c7af433f982615b219bc05b15061c8c19b8a7b024a028404d8d271a2e12e219bc05b150604944288a93190a0cdc53b84751dfa15d4369833f0b090cde4288a93190a0cdc547805b15060494050809b0a9e1ff44e48cb71a4e1b3c25c847b0b2620645454d2780b636545414851866e2a3c02d8a830ffa272c603872300561d7402d8a83024a1b3c6c8847514ed0cde02d8a8310a237ec38f8a771b6629ec2a7833721fa29ac6938a93151636dc6c8433794f60e0c535805b15061c7c0928d27152600ac3ae86d1066e3bf2693c05b150637ec53b8ca59a4e04140ef8639194a416a6d9c05b15061c7c050809b0b6612fc6cac46924e5364602d8a83024a00ac303875d257e36226c2c01704523ae26bcc3d11a9b0dac6fc4d339b2a0caa697c3190fe9327e38b86d0950f1bf45434c959e361f82545c07f00fa0204316862f192a29fa537c3a30fe90d0e0158a93010201fc03e90971396301c6c484590a9e016c54181250142026c1a18a731a66327c3bf8a8b0d06321454387f514de34ba64fc9cb180e362422c805b150634cc3bf8c9f151534ce02d8a83024a393264fc9cb180e362422c805b15060494050809b190a1b4c1128c9f150e1fd4697c31b128a123425c4c9f9396301c6c4845913a22e3c050809b0e1a36bc74b4c8580b61c8c541434398be0c0c1de89410606116402d8a83024a0cac10986d30daa1dfc54586830e2e2a1a19ac9e1212a2792015cefd005629dc303807f00fa020419a8a8f0686425c1b78d2e868700ac53b860700b62a0c04f809b101a278462487fd0ff20da43838dee866b020403f807d0686425c02d8a830e420bfc0158a7707a22d244f088ed066a0da41c291e914d50cd617f809f013609ac109836b065500ae02d8a8300562a3c4288d33066a16142378c9f14d6020403f807d0686425c3908125013e026c3fa836d1a762514124831b04ca29cc1098bcb190a2d2269dc05b1506027c04d822504120992695cd2b12b134ce0158a8f193e0d0c09280592251327e02d8a8312fb1c843c745b188062f0465f434380b62a0c390809f0136242a015c3731a66020403f807d005635e219cc0ed06fe0d2a015d273066a016c5418125013e026c03f80590032006c237802b0b120d0c2be85850b6203c411787f5067245fa015c05b150611bc092802b045e47e2015c05b150611bc01585850afa006402c92588057016c541846f066a049439186d31d2216ec5358e73005625f44f04a6f80b62a0c38b809f0136089495b497d98923472485c22f1a9922061e3880e90bf370405b8bc28f1f16f48e9433580b62a0c03f807d010237ec9608475151e16ec604833514d50566201927e80bb08243fa405b80ba2784615805b1102217c3c7885102b229ac1c288090e0e1c6c543867b23150176040807f00fa0564535805b1102384402e90969103016c42f815914d622041c18caa9103016c42f815914d6051e1c2814690bf016c0ac85bf14d51e3e64f805a80bb432c54b883916962a4a02dc845151e0dcc02e88810ff227245ad89cb18ba25f4539805b046a1e3c1af927f05fe34ec537821307c20d1a3c7c97d14e6017442283f50f1e29bc1f083131b0a0d1a3c7c84508020ffc02d8235151e0dcc02e88810ff227245ad89d11ce2272c62f86a310be05645358a33013a026c04889fd06020d8c07d813d018a478c19683bb079e108c7c0878f103d016e4be8a7300ba2a3c44087f913963174351809f013601fc03e805b010209841098d3b12160fd46c29097046626f476183191dfd36161098a8f110221143fc89cb18ba1a8c42f807f00b60f8418982232562207c14b875d178e380a69dc8450d46217c44087ed06021adc0938a6e9a430f8440f490b8136027c02e8261042609a44be8a73108a2a3c1b988810ff227245ad89cb18be3174351885f02b229ac04e836101f604f4062832f14de0f84485497d908a2a3c1b9805d11021fe44e48b5b1396317c62e86a310be0564535809f013a026c1fb830906be0d8411a80fb04d2098409e82131a7a29bc1a2890b903e1d745e38f0680bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46ba763c02b1d8d004e0158012802300ac0084015805600527c4c02b1f113b060158ec096e700ac5b94bb980562ee25d2c02b17492ea60158ba880d700ac0354b6d80562db25a9c02b16a52dc60158b70a603153c85cd0b90ff94bfe2a9855516854bf6385821b178e0aac19552fb89221c0a97ccafb1ab62c6a97bc02b00b2004400a801300821c0a97ac67b0e161ad2979c02b0c321854035419983321602978c37916694bbe181837925db42e459a52eb90ee052c72a4d5d8cfa3572974c2bd04654b96349869513054b8e15f834ca10f00ac00a90869abf00ac32a86571abd4b860158ec10f254b4628785110b094a96015822f25494b363f68362a58b100c1b0506f86e641bc3fd52a980564aa2960c19f07e14afe16082bf069d4ade0eb863b21054abe0158b530ea94ab62d185ab0b6a0462945c02b07ca0f8c1d0806b16e613642f552879016211293bc53724eb17bc5f885e724e7064c73c52718b4a49b605b8118a4d310541d882e9106d3cc60e68f309b9f1e846e78c74a4ab18542f6524f880620aa731c6391cc549360158011002a4922911c7590ea60ba414a511d85f2447290fc02b0026004400a8948a3c71d4c8f18756a42f0fdc900c3731cb547a6449889ca3c71a7c8eec2e7052946d6015847520f61b3c36989d90a220afc03551ab8a66114c27148858036137414b414d96d2212c066814d110946a618d831912d1467e3e188369cf3070c73c518b839a460a8c4c7150dfd460e0e285e8a2ff05941db517785e6447a8b8c48f0b450e361c685d6a2db1eac55d516186e62af28aac3c3037944a65f08e5aa20f19f485c50cb8a8e1f82467c8cf1189430e11d821ca12b0f4c17c842ea0e334dc43b887f1192270c90e506f93aa21944e48b5b1396240c61383c3061230c490883c91f1e0e5c1ca84fb02fa1d8469b801f03e6430a830c0470b8141662ed85d30362488a827c26d058540fe2a783092171405e08b8082a0030e1479e4fd3820a2a62088c1110105382e705880c9f6f195c84b4fb18a9e1544559865115693ebe0eb90e49f5309b439a48878486099a416c94113da20b21e5c6071676278c4d28bb5175e276c48d8e7113c230ac4f287670cfa26243b486b70fc21f8c22f81ed053a151c16390e5167e236c49c905710962efc2658153019a42dc1e5866b110d3e060518b649eef33246944f759a522aba7afc309155d3d7628184e49e3b18bc3374f1b86d635ca783c67b0c0e1dbc77fc54f1dfb3f0c4064eb98392106274ec5ef0bce064c0b74e9780ca18aa748c76f15913a0e0ef8371025939e605e816e9cef2a645578e7386e20fdc84c4e5f9a222ada72cc02b00224582722ce4515b5394633d8e129c8b2ae47138aa49c231c244c44e03a4ee2ae26fdc213046a0bcc1314df989fe17bc2f381930a1218aa27fc52b09fe15326f7c3ef0bde179c0c9850d0c55377e6c48db788be396a6dac1d11dd936ce8388dfc9b2b077c8ef8d229b2303541bb8d7699b7078c0f2819519b5363e0cd83f2811f0dac180854f0e1219ec90b87f1118225046998483090223cc5c7895907ee0ffc20090231caa01ec0858b95109e238495a82190f32023c1954d3b9b722aaa699c54f129a1fc424184811c62396a693c36b0602041406a81df16fe35840944d178056004c00a8011135933ee170826899d3084c61f4ca5808e09aa644c04704d13216176805898d3251454f405980560162632cf1710192a4e89a8a9298270c246744be38fd63eba5aec37b22a919261b8864894d70c045354a978e4e3d723e3c36d1cf11dae3b58e5e8f8b00ac0c7806a8c4f1f1404687c68c47188c0338626952741e47db4a8f8fda4a2a543c76f1d992a0e0128b5c94f700e48d54a77860645da535c36d1b69277e22889de946b1fcc51a4a33943e40024fec37d18c9254e33e92ae928b0ddc8f4476d88863ea2396c4491f611ac629e8f748aeb1a0c6c74343813245b219bc69b1eed0a7e34f92ac83ff10f48c14147853e1cb2092c6931fa50286172904e813f0804927409d817a45c204dc4bb0a5a12fa048c02b0026004400a8962810333ec03e407f86ee254a03ec02b0022005400989ea80b700ac63440598026405a015c05b15061c8c0158a93010201fc03e8337212e016c5418125013e026c1b58301028e2a3c02c87fd139627444e489d313aa301c62f8e7116b632dc433886503fe29dc80c809d0b6a29ec2a792330142116424f85711b1217c430283430da21d7404883290aea19b4132823524fe109c3f487e50e1a1e5c54345759d7e394421b4091810201fc03e8337212e0dac3fe89c916b648cc2a783011396317c4e98867196e28cc04f809b012227f419583cd2012099411a927f07fe109475f8b3e8687020403f807d066e425c02d8a8304261b3469940a1810201fc03e8337212e0dac0a38a8f00b21ff44e48b5b03fe29dc04e85b514f648cc2a783011396317c80c89d510ca32dc02d8a83024a28cc050809b012227f436986cf0972084c3ae847b06560d0c2c983cd0c0a402431b86691ca22cfc1ff843483ff020403f807d066e425c1b58147151e1ff44e58c5f060200ac549805b1506049423a85750da6084c883832e813b0cdc0a3838714d6020403f807d212e0dac54787fd1396317c180809f01363754109826a80b3051c547808100fe) (ReplayFast.packedGroup 6 0xdbc56053db802a00447b753d5959a2b249428acea7970dfc1a453a9a7524e3c0e293b7a79a4f2a9d4d3a907de4f6c9db4a5b9ede296a9dbd3d519161c949db53df87561fd29dbd3df07de0fd422c8707276e179a9efc3ef27a211643838b4f002a004468b897112be1d9c7a9886113a21fe43929086a7ab4ea41f78c8b0bda05b41d593d3810a11443fa53a987de4f449d4841f07de4f445a793d313f7005400889fb08f14ede31693b7104e27bc4f68c49184e1fe456f8b03162235c458b53cfa4ae207a9d4c08907de17b49d485e7106612b404684a10cca169c73c8191103d4f3605c93cca7530fbc2f3883310814e7e35a918110c24fb49df49e995be2c5c576854f13d144be582912f16253d8651f880e99174e7c8c58013279e3d849ef8c8a9ec31a5436593e699174f3c9cf918b002610549c783a1103e261c2f3862d06320fd422c8c8b273a4f549d787071ec22c1458d8b13104e1d7c9d44f61947e3d8441389ef13da30ac61386b5101e4fbe1e88ab69ec32c1c56092db1ec14f564028a4699174f3c9c783a1103e4e7c4c385e70c5a462c009841507ea116438393ef19164f546778b1aa7ab0dcc9ee93d5139230ec7b053efa79e4fae18c939ca79f4e7c8c5801327be4f3c04484ad002e4faa9f6c9e324214fae2c093cd271d4f8651f93e116094fa64078ac9078e2ada9efc69f27ad4f3e9cf93cf27be1a5436593e327ce004c0b581cd0bd6261c14987550e2a1f329f3c31905d64f961468210a7c7105420b8012a7bf4f3c9cf83ef0bce1c949ef53e18ebe2c4a9efc1cd0026105442153dd86e61fea9edc81f074217b29e7c723279d4f6641388250f424ec25aecacf15862d7454d53d785de0b9c3aa53cf803611e41f793d100ce4f3a645cc8b16314f564c2886117f6274441387fb16314f4e41985eaa7a307340e285eaa79f005c0b785eca79b063c0b753b9844608429cfd3b9273e022c00b91bd02de063c9e5c4ad0b014f269e48b0499430c0c65053c99a7e2c4a02ec05d0e09337666e87f88287050c0a2819501ed4f1e8248abca78b1a0c37453c395962ae485e8aa4a7832b743418adaa74b181c9d253bf958a153c56153bd895a12842d153b98e464e7c046808b0036005c23c83ef00ce05bc9dc841ea777181c56c53b98caa17aa645cb1116062c2c58b902119162a5a9dbcb1916361fe45cc8f60a73f1c949cf4a438702290a9dac381068d4ece31c8ae6a76318e457453af939a2c043418afe93d32c444f48adea75b181c73453ab8c722bb2677ccef104d4ea664586b4a73f4e7c42153a7868e0d341bf80f2a74b39a45b08b10a7472bb45738d3f15d54e7e32a939f27431c94422539fa73e1344988539f8bd60e8440f539d8d361fd29cdc8f713961fe455487c715d94e5e9cb8abca7332c4c582837925094e5e55d8ab706e64a129cac3e500d54e4e5a1835ea72345e44af517f8a221d4a5fbd2a922fd047e0e180bd023d102e38592b517ee1fea204c40908162cfa9a9c01326a536ce3418db293f30c4c4fc538fa37a261c2f64c158b0a031460a48878446221a9c6c31111854e2e3db8836a7131fd418a831700814e1e3f9834aa70b1a3c38b86fca7072eac45153818d2e1edc638537f88b230229bec317062a4d729bdc22b069d3ebe7d78434a6f317c43ff51898d1e46227e6c14f1f994cde2499336a6ef0fbc25c53738cb64dca9bace9f17ca196c32c8e58a6e7196402c53138d1e4c4a9b8c0eb103606829b7c68f0e2a46d29b6c3c71102450e8a18396a6d717cc6915369878e3c628b8c5ad22e14d9e2c189d901e14d9638e92faa6c7005424a8f88a6c34124552535f8be6365297dc7c125f54d7624c8040a6b70f44218535997ba21da9abc4990e09477e8ef856ea6ab13042e95353802200544bf506783b2419a9a8c8c910ed4d3e06990e4a69b1384911534b802a0044009801ca6930f0487253478fbe10da9a2c87f268721a40224c25878642646128912a6830674079533f84d2099c15b82fca67b1ef441b533b8d361a6401e5339984e3baa99bc71d0e054cd63e087c31cb13e267c485aa859b07ac167829d05994cce6378672a66308241018264a65f0c5c18a897ea65b153c4a64dbd8a9e36f43fc532b8bfa176a994c5510be63e8a851cdc1252e066c287806a919f17a42f3816509b201aa166c23f119e087a0c1c3d1122a27844f7923508622d2468882a5059a060c8514f2d87c63cb2993c37d154d4c965768aa915f22b3c1fb862f12ad35f611286d2932b1eac4ca8d7ca647366c7f0920ca0df0fdc837532187ee0e5298fc28f00254c7638e86fea5db1a0c976531b93922ca298cc68325dd4c5e1db81c502e14c561d883b7082e05c2989c71501014c4640f930f87ca4c361f1806aa61713145b553098ede3baa983c107230d1bce55c8adb0de62a926d2c2ab1b4948c62dd857d08e216043e28299252a119c4b4907b156e03ac22c8149155e05cc0b78f630116179c4c3869f16a60a2440f875507761e5c9188abd10724c1c56052318f2e07a45368a07260e2b043db8ab9164a19ec3fc882906e60fdc4e8821d246239c446581dd202221ea983cb4d13da240c762530582e201ac0e283e3050e0ec2981c3ad23b94a560708d80805700ac94a52ab80564aaa953c02b254d002e015800a985b00ac61651af8056)) (q (ReplayFast.packedGroup 6 0x872918ccdd030e39a219bc30912810a5603e833713d505164218845285e0a5485983ef095a4404062808b130e136440f83bb0962002c25081a3083e1c1c32b9451284617a4a1f81bb038605a485787970e96020c91881450fea07a41b482ff0566289c5468acf16062c2c576867b065a23bc4748b8f16b61ba43738f1b1fa708f45cbc10b14f50ace5cb87fa852b49ac422942f083e1c1c38e84ad0962128414a881f08e244049db83bb001603149e6819b10860fac8de8651105e0ae415994431ebe3f4c5678abd13060dac94a83f7065a317c9cd4fd3a8d24a54008837305e2200411a89cb1392317c5ad8373065a0d8c7e98ab2a8d3258c4b492f106e62e5a4fdc0b700790a56a17847907de019c2f385ed287239e431682950292195432889fb0f7e1d5c40f826d0776078c09f9469159e2bb456f8aa90a9e0fdc4ab54698ff2272465b89cb12064fd418483f70725519e0ef8c50a4d72114a17942b0e3a12b4a1d847907de49aa535ca6b1551519656c928515b9518e3a982e90eb151863d08d2915954e460088d170122004c9c89352852b341423c83ef00ce01a42f690b31cf23d8c00b85a718fe19943ab808d0529517e6af8cf399e6516aa2ec7bf1f19497692e8ab6a8b7004468b80910026257c3b792f4a8b302243e654578f7e0a143aa545582d2020aa29c76f110151469c586971e86195c41792510eaa0b9403e53e9967222029e4d3e10ff2272c62e8c2727921ad49f4544f8f86091438253a5906e51242f349e9a7c211644f48f4b0ff2272c62e93c927761ad477a87eb274a2b72a26c22b068d512e1b59396a89314dc4c35447878e0e62a22c5a7016e3dbaa21c69f263e1d52a20c69f05121d62a1ec15f02d250f403554398bce50e42f6543f8bd24edc3e280b9287b40940414f5f86023d7aa18caeb286231caa1dd38f220250e60e393cca86f12042c954358b1a2502a15c5e728560fbaa19c3fd159550c61fe8acca85f185c68253a98caa195c9d4542d802205baa15c5e7276e502e0458986a4d717b4033926aa8134f444088b3b1d6d44c63d0879b1611326664c8086883f1c9420f50f985ce0b84161441fa1f2107c8988451089e1d649eb8b37075a17bc0e69408a26312ac20f844d089e43e48c68843082a005432a940a9e97322c7a58ad915be34fc56e4f4b99164e8c7a58e9b22622c42677cad919de2b9aa14c36f156d509e1458758a84b10848c6c1cd2319507e3fa831b06323dba817d02f15cd4fc63f9869f27e1107e20f9407283d508e32885a28d630c4c3585421a7ae0a2c3aa875909be1f32a0fc41f0e463412a0ec01d13063a6c4dc4cd999b226e2a0dc7f514be0c5c0414bff803213845ff541795c62b046ca8aaca7ef505c9fb880ca8330c5418b8f6ea3c702148f154179c6e50567068abaa8272b7c5678b1115da2c2c55e854f1b121a0c181913ea82306740cf834ca81f2b140828a9aa1f31c8c87c540d95864efc73442118422021266cccd91b11502e418853ea81314f400a54078c2e21129f8c0c301054f466188ac8a75b185c42053a99a2e357c00a8013002225c44af876719e63bd29d0c6790e0a4eba87cd0f9083e185c9d0526b9be605ba8c6c08b038a261c2f750f9883e0fbc6828019107a17bc419841a9e972b64677ce9b1605322e4c68861182227443fc8adf1b122bb25ffc5ef107b064c0e2816e906b1d541d48c5a883f1c8c20f46b1a5520d3220fc41f0d62207c1f183e5074243e403546b1907a20d48c5841f17fe1ac4a028c8b07ea1c1c233895f010e25fc4d68cef0e3249aa677c97f010e18b4677483d90662ffa358c835083e4ea464582ef082a0b9c9eb86b11e961fcc0b684d9076e12b42c080e500d60f8c392883c97ff20d48c5841f2752322c22a8b81119e17a4042895f010e0a2c1d0881f1a2e46344bf8bff0eaa1a5c935d17901212ffe4bf8085010e0fd43838797275a2ffc843518d99164ea420f8b8108aa0214043918b0bd20e8440f8d17095a233c145870727a249ac383876f23194f464188754906b107c9d48c8b07ea0fbc9e892c90bce1ac47a588350a7a00543168707010e501c9d6c7190f993d2e3ab83ad0bd91ac61778b370109107e358918b27521b049eb841f23164ea435886c1191620cc9eb85e91e9605bc03291dd0eaa20c420f51e38022421c00a89b90ca2478a7a5cf4b0021478e9d6801c8d63478c8c586b1083d33be67790868d63322c9d486b1231620cc9dbd3b70bd1478e64593a90d62462c04682ef166e021425684a10b024f3405b85e917a620cc33246b187de4f449ef89fb0bce1ac429e92cf00d2478a4fdc3ef13f617b29efc2ef1f1a478a9d4d3a927e21b049ef938ea80f260c677897ea80b004429a92c8a75b153c9d6540397024fb42f35369959e2c4458b9369157937de18b8df6a80320443038f1915b94ffe2d585a30b6e02729fec7cb00f94fc69f8841aa7f72b3c55e8303072d4fe66108a02a7ef1d8456653f190664fc29fad3bf158a36e454d4dcb8606372a5f4cbe914154fce0468418a7e34ea43608c8b0fea17a42f380c127d94f4e11593b4a7534ea4645938f02da4fb41d0881f0756462c22c93f127a610829f8c5e70e0e10545a780151a2e25c44af867d0ece1ad443089d10fea1a843fc871b1abd4fb64c3844f010d45b68b68ab8a7cf) (ReplayFast.packedGroup 6 0x17c422c87070956508c3138e7902de02240dd8f4b166e2d8c13682af05621fd417f879700fe0c7c124826106d20dfc07b8adf15da2aa456783f71b12041473040f799de322c3cb940d27ba28144e589d10cf62fb497a840b120639c435c877103d644dca1f83c1073101fe6778c8b01ee04fc8508adf157a2bb45548acf077a01fa850d40d0ff2272c4e889d518be39c45c78865226e4044502867b17da1b9c95a823504c20da48508e9b15622a741de89fd1ea20f1400f916ea1432b5455990a1153d281656d8e9b15d1189e38394271e9512ae5cf872307de00b42868479028a3fd42f7861d003212b496784a10be2116438384ab0b4605bc045949d1e9512ae5cf872307de00b42868479028a3fd42f78b7309564b3c250841f07c6509c0b586270a7e005417d8a049feb2e7c39181451bdd3bde1fe947e9db323b46bc4b9f8e4a2e7a66cc6b106260ac49514b9fa80e00b252dd4270516178c26f8ea323323bdc1da45a9808200f42d449ff8bde3a8c8cc831b27d91b2e31c8ff4828b1c940a28651108511461748ed8828b00b436584510be211643838f4b08d205124b4c3e3173d1b2e233814488a30514228802d0bbe27fca3180150cae210a0a2c02d0bc217c420f84590e0e051436584ad19b225a4a178b730c2e5254751831b1372260c7b794a492d3143431684590e0e296c23c94950e2a0c6c18c89690106478a52dc5e1095a116438392f31d46466418d847514b53a8e18c82870771296e04293a914b53366016841f028a12b436585df0be211643838ea3279e1fcc18d91a90eb2260c7b7836f051600749798cd8a79f17841dc949505164bcc682483f8a7a1f2a016c725005a113c2f3802d089e006441f88450bda42cc9e7486390c62a72a25c3f7159120fe41f802d08a2113c2f6944b103d4c3640f846b261927a655d8add1b222a9a41fc02d089e11444bf8707107e1944234846713d1512e1d287f4a5474aa41d84ed985ca1c12502c28329560b0a4bfd0b3140a518c00a420f841e1fd2016c725005908461d78758805b00b438e81450d96107c38382110e463a8c76c897f17fa4b242f68085010e0e9c3ab882f0f9925fe22c92a30a024c3c751897f110633ca76cc71d0e46107c0a2802d04223a8c22c87071db22ff440f92c919e53b6638e802d0422281476c949d105e1d4a76cc02d0e3a1c8c20f814504223a8c22c87070bca207c1d9831b19e53a8e14f85e51dc12ff63f985e51d4529ae18c8ed892ff4a8c2f28ee1140a18b477b83b905160a44035819b12d229aca024969930625a44b1897f06de1e845fe4ef786360e8c0428ef6a54717b41d387589dc30c647704a6b8396030a441c657063605b491b9404842300b438e81450d96107c22c8b810bce17a446794b309be05ac145872304220ec418c91a913060214441896284230a2c0b58b8117460af453582110d3e526a535c16b2546421c048909711070de4a2d8b9916691b0612082f0805b210c0a2947902ca05aca5b8319002e1b0438e86cb083e116438384ad09621284a1193a50c5a1954009828d07620eec01683e300d6078c23880f7023e4e5ca25813f11062b7c5358aec91071fec4e58c0728ca220c5539285154500b618c947902d64e9432a8013051a0ec41dd824102ca11644f4847100d6088417d826106d24e5c016939996222c5c59c8b02805b4f840169398a96f05143609403201a4b244c186cb12d20dbca01900d2592260c4b8895f08b24a12360c1450d8234bca5b54bb8bce17a4280816500d552e61ff887ea96f0514a01900d2592260c365896906de25c438e89630c5a1c1ca5b8ff512fd52de0a2940308b21c1ca3c865702da059423a847323c652c403554b582d60ee2a59c145119e52c61f1881ea95f0c6c3fa515f967e156c8af4e179b621e6c70b53e586321a6c9f254ad86324ff2725c7611c963c62a55c24f05e14ff6042808701064ff2a54d10d1ca9339e6738a0e94e70414539549f87a23c62770c29307711b2e0a2841f06261b2ca4f850d0af64bcc9548ee10d61529e456898ea7cb090c9f2541d86820982365c1450626107c22c8707293e17c428684ad1a0a4aa436584a10e3e0ec4620834d068e50440b685e10f8a03cc09882870b525072a52ce9b0039527e392949ea947181c56e4b39952e2ce46b44cf393060214043808319e5528656d8b09291e2d82a4fc1451a4221129f2d3e5002552763a994630f99299e0468a66a93702140438083272152668bc8ac8a92f50e49c7898701164f32a4ac6c10fe905163928144a927153c5b75491a91e2b6aa28d45115dd523e3038b0ca91b0d341a3838301e5522e2f690b31d313dde7bb8c30a91320441e18d11155d521e1e183d1155d46fe8df894aa90b204440687611d6d41be041906ea90703140945481817a00f2a3fc3f715a551f6568860715854eae9d58b18a08f411c5715461a8c2208aa3dc0eb0b01281626f8a0493ff137c4ff42118eaa321410887cca8f317a42f68655130d51de1cc9475872a06bc0ab41458e460512a39cae91b722a92152c7e7054a1f82a38c399072e0b4413e546f958a514471b546d8022058ca2b806aa0df421c009921f1a2e243c4a1906ea8d72f9c5034f7f86123dfaa34c309129951463038ad4a3c719548f189ac96bb2d74557543f90521ad43b9926ba6a2))) (q (q (ReplayFast.packedGroup 6 0x413e1818d3d077a53bc109839505e6413a9dcceb92a8a17a422a8b510bce1364a688b530e8a1d240af81632492004c12093b8aa8b210c5b9861b10322074115802d204a566c045854d2566273c0418317069a0d1c06f825f2a89566e1158837277b43e420c4eb9a77a421ca328e1514be3ae401e8317017a1fd42f485ef0e8a2dcc40e822b21f15666a328e1501f60fd41b055978c2e17a49db84550bce057c26c8b532879565629d853708ae021aac9c08b01121f22ac8c5ef288251527a4c7bd1e9149de29d9276ab1f02f45d085ef0a0617a2a52c45508f2138422a94a52699404e1169012ab1b1a14343884b14f642242c9558b82920e6aa36d44328da02127b2c6831ec9271626f89c4ab13387495a55878fc2130423d85410a7d56162408b94a42f0c2490b5583901a20441e18e90ab0317a40e19464aaff0044009876f12bd4ee618a93b8aafb2bfca488e04a2ff13648bf557b8f9220da6ced465284639e42458d9ca76f4edcaaa5579882e398404143f183220fc2abbc54f226555d628185eeaae717a42c281c527995556aaa85e8aae31a449eb8755013e1b52ab7c31b0c4d2a5e62e8c2713422a5aa87c4df2a1d36de585867b15da2b7c2a78acf061225044c9895911ee2a3452e8a2728262f846db556d8c762d0a9d4c3f5275140fe56e8aeb0ff240fc566520f861e540a6b4cad51ae22bba6aec013002a257a54bcb3b152e35a43b38d5d004e13dc1dd8189054e0ec469b826d126e1cd4907873a8c4f1784313556b891e55a66e392acaacf1bac1ac88c2a947528c589556595ce556c551556395de556c555555daaba2baaab0c54f29f550b6a1680151b39457e62f830306f20ef44fb89410052457aaafd2111591502632881c928c93d56a04947d27763d54a51555d954e556e0ef921aaab30ef41bc83031829555e20a8ec70109554e00880152aa555569e6858492ff1a74270897e9d5b05b475686f4a14301948505553a9c226b2aa8cb5b06c9553e577945118622b12aa6c6572305552e20b93e3002a00444dc554995de42645625547822600f2aa2c5c1096d550e1dd88111a2d4c0e41993030bdd550632885b50b52044ca32553f81d63602a9ecb8f1ce21e9495a82c90fc549069208b64a2231e943e79111167d54ee919887eaa73033c5414fa19f42132a48cc919204154de1bb8c5d180e317c3bd8bc71a4641cc54195358fde4062a99c67b178e2a0c35a487190e224aaa98d0af0b0154be2f49465017a495aa96c4ff0a9a14c43a9499585161bd237dc75f2276265470b89ef046a0bcc61586fb04c154ae1728207049154a60b68086aa4f49ec5415525880a4392a91c2bd05720982a90c4d9261d547e33d8da2aa3b2d4c40f551b86f22ae2a8cc78713760bec95787590a6e1f3279dc1651e762fdaa8bc81f279654560748b52aa270fd495855118a9a12daa87c9c5119d28366138a0d101d4afe95f92f2aa1b00345a1541986de354a0cbc195032e0d22769ced32831542e54d8c31155554268bc8aeeaa0f02ac06d55058b764ae2a81cd37271b40149c68b64a8ef000c18781ed28ed540618c83b6a9ff1ae46018d4ca9fb0b9c1d954fb8606230aa7cc4c10bd53ea65d58fa8a9ef0a0c1d8500798ba317c8038940a9eb005c0794dc79b8e52baa79cb730bbe1784a78c3e30516509c3f983b6a9df0ef41bc842ea9db026404a8676a9d715cc2b680d71acd53a61ee822b06260d1aa73c08709c94d3600d869d2699539611082890585538e6188acaa9c330c44a4429f89b20a7aa6fc60713712fde1898bf700d5537611582c2a9b70a2c5b954d981a604a2763c69f06323b1a730c31b1cc11ec63d884830dcd233e97988cea10f1a742709086a9af0c4453d54d5812a025c21a54d38a321b9a9cad4cd1e5a4e52a68c00b103d53361d983b102ca533227ac9d310ce272c62e81df09ea19dc27892f4939f1a744e754cf89f61ad2a66c28b00d5532e01c80370dd539b65b988ce9bcf136428943d987b239b203fc70708b2379c03f501f96d2095480f8b3e8ef311843bc86b4a9934024a63c1dd0ced5316290920aa52331746139290a98714942c584450909530630b8585103e03145d354bf8b0a16ec8574a0d86422832a5ec0e70b0952dea5b823116e64292a5bc2bd0efe1a44114800b09b2488aa59cb73103d52ae1848dcb1e3606b40568b428c2326944f8460f8c22183c69b54a58bde064c8d7549d8b762cb2a4dc0e9069d525634286e6a8cb16ac25385a4a14303bc850545b82c617a2a06c8b1211950161e3830307294f3e364807ea75305249fd52cfa2622092951d2f30bd1496627292c8a3c750145c044b189622d3a52dc691057a508452d90a48deb0c6c37a516f9a4208c45b950a1a5e6161220fc31302da107c5c050878916115a7fac5e90bce059426a806a9d2f13042f34e6182da2e048cc83b30bde4bcc0cf85030c5533be9798b9f8b0a49642be4b45968a021a502c011210d0f5e1eb88108c4f466497944b189b6021a255c4db002911e60348e96883f17bc28192a9028b31041db82e7052d03de3498695007900b603f871b00fe051401685f1083e116438388432716211430b80f7277a3d2a157c01502d617ba07bc71700ff1c945cf872307de00b42868479028a3fd42f7814916e60a6430e801b003212c425692cf0942) (ReplayFast.packedGroup 6 0x1ad45e39539065944a61948acf108621141fb83090292565c56f8b0b160619ec3a288372306207c1dd952f21b356ec75cc905072d322e64595329bbf21145b98787204a0a6430e85f10652210cacb8adf16162c0c33d8acf151a297451387070b86377c86c89c5255e515c270826d140a260ca0480a31d722bb418483f7157a0dac2a783bd208a035c89c8a83225144e61de83f70612322c6c486b512961dc45ad8beb1a6e3c6c8a483929bbf21145b98787204a17c419488432b2e2b7c5858b030cf62b3c5468a5d0e0e1a7441b898307ea028c75c8309157a0dac1de904915525504576854f1bbe411406b91392a65377e56f869d204a0fd45678abd20922aa4aa08aed0a9e0dac184867b151a2974513808f23fa230c31b88f71296377a75cc8432b2e3ae4aa251299a9a524c47788e908be2e3c5ad8cb722513bfe3038efea2870c241e1921107ee450aaddd01d15d956de17b87a5150d089e3c582270da956d65b9881904621b52ad9cd3d157556b65618aaf1b222a6a907c53709c930de2c290a1185a30dc40f503f985a207c36a82bd07d53a3e5758b7f154d38860ef8aa686531c8c1944d9d80361a4c74745258c2e5552194c5250652564c3838d9d0bd2179c2608537107a4edc81f4d9d8a4a0ca4ac9884510861c1c2f8861716e6186c30e829928563d2c6ce8373241d36763fc89cb180e3d2c6ce8e20a85749dc5d0515f803e457a831cd91154520f6a328e79017a019c956848b09c912ce6d68ac88653149442288430e0e0ca441e85e72b7213043fc89cb1392274c4d08b5b18aa12cc81fc37320c61fe44e589a1275e40fcacd93bd06124c02831c7f91396268462e93af15922b2c566875f1a7e36b43cc837320c60a7439b44b38bce17a4a15831f275e158c9db857d0b0a541404481bb096603141b9955d2b4256b440f83450682496c13082351d6556b6260875d0e6656ac7b2955b0de556ae3cc8ae8ab432b14aad8a9a907b0ca44228b7307ce08ac14c86170be214949d788430e0e15ac7a587f9139626849078369068e0bfc18b8837107a17bc260903f12824ef42a7959b95ce56ac57453bd95b256ac56d520f863e4ebc831903f06121fe44e48b5b13a22e3c4e580272b42250421f920f0a9e2b9c5748a4906be36b411d91eea41f2b6c56a95b72b5d418e3fc89c9196e27445c789cb180e009c9d78ac914822b2c5388ac3159a2b149df875f08be1e6476e953d16ce2f848318b950c7616522b5cb731c2a502440c93bc865314949d7884510861c1c907942b0bd20524a5f8f5f06e656e42b583bb103e1d7419483bd2b590ca63fd89cb18be31747af93af15922abc56293bf2b663684194810b016915ae1b987fb1396317c6038c5d1ebe566c5618aaf27aa56d42b582b2ab371fec4e589031ebe566a81fd3af207d36767af83732b423672ad9cac914822b2c5388ac3159a2abc3af95b2ab7317a4a3294091cf254bcad8cc4b103d483e4228819241d56be56d8a4514ea396c56a4d9d8ff227544328f4b275e0dccad694ef05ee009c1de8d9ca7e7022c9f9520f908a187430d8b730c2e17c429288430e0e483c046808906e62e84ad755ad95624c045594d9d8ff62754432843129aa27445c789cb1206317c4e493af1a7a0acc0bf95ad29f60e541cb8569015609e40d28adb15aa29ec6fe4ba1a8ca36742da8ba10231483e422861d0c36185c2f8852510861c1cad8942d06e650247a585f10c2e2dcc40e920eab6f120c6fe5409a8123852adacac914822b2c5388ac3159a2abc3af90732b674064a9955b1908a2dcc30b85f10a4a210c383808b06e6106470a95af903a3d2c907c7fb1396301c71089d510ca240c62f89c91ebe483aad6cb0114b254e456e4e21804e2b245208a7115862b345578ac51c4236b2973cab71c064b9aad5c79912a5404e85285e9057a06440354525908a14949e7877f0d22404c36a8b73045e4294ad4c3eb032217a2ad2c4d90bcd389605388de8a4b389442287070a4a17a42f381490e9613643a087f5005a207ca6882ff01820eec92b958106e61fec4e58903297e5674acdd5a1072d52fea5f857c8a4b210c71287bf0f7a211438385f10c2e2dcc14c8787005a569452f85252b461fe44e5890306e60c24ad0959b09c22d8c2f7958b84da562aacdca5f2b4e0044048934b12be566c4dc55a7a8361d2cac855a3a8ca568c08b8e588a4b1e5c5648a0b14822b2c5388ac31f8e487c3fc81a306e6272c4e889d30816301c5c78867047608f437390630a8e149433748df885e10c416381a511bd56964228b730f0e0a6430b85f110863894383881d1ebe0dcc3fd89cb139227546038c5f12062194ad295a7241f568490755a78e0e1fec4e48b5b28ca03ec6b955a59ebe1fec4e58c5f28d627445c78e71180e1e5c5648a41159629c45618fc7155e401c808907320323b7454194eaab47421c01e9464ab3f5344accc4d90ea5533e27b94cea7732adc33d8ab89c4b210c42295972772210c4228e2513aa21944e48b5b1396240c62f8c072b2e3d7c1b995992b3a5684acf85e90292372c55b8ab91562566c559559f96e61e1cacf55a187ee5672acfc5f1106e20741fa920eab3b2b245658ac3158a566e33d9300ab333d7cacc520f853253548278ab7157228f45588a07156619ec2a78d8910fa4c047d2845f241d)) (q (ReplayFast.packedGroup 6 0x1c2433d86072b06262477f89e108be0c3418588a71ee3212c7b8812c99d3052c6ed880f0c0e560c4f08ccd18560f14ad382ff0fde15bc0628ce90695569e40786072b06279c43289e10cf623942a794999ce62a7a407cac3153a0f0c3b7880f1963279c4328e72878b0f14a4c95bf1962569cadc9498ab7f0e141e255b98c0e0da4adc8aaf1cee078450c55b99ebe181cadc95bd928a2a6aadccf5f0cf60f0c71b89e10ede1c244728a010ad22622ad3c3852a8952665618ad915622d2c1c289e707ee526454e43c58296376c1e2554595962b6c55c9545154932c65648ab72a8a2a8a1e2c14b078a2b2c56d8ab9060625146588aa4878b052c1e295a70fda19ec9dc894519622a8aad3c14b078a181ca4489e510ce27846e68cbb199a30acad387ef2b722b245578c3f064a15baadcc7ef0c0e0f0c181830f06222adc5038a3d14da2acc40487090b7e3404adb8be11532117c0ef884b0ce218ec59f43c59586283c53a8a4515b22b5455883c30cf61c245a583032b6e27844f289e7196230ac47688e510ce219454e8c3f0ab2156c1bb8f51078a077c10d8219109627dc87290890ce9569e303948913c223942a78ab3196254ba80ed01d13dd56961c28aaaa1ff16cc04e85a4830743fc0c155a39a523eec4f643f18fea565c9c3834904560fc2acbc0b9031e03caac3c30329120f0c77e89e1185623b435d85690661560653d8592aa8b0c0c4a255119566544455f554196ee2aaaa97d48913c223942a78c68aa472ab48248ac0aa2318e47bb54f9958a2b548248a9ea9574124551549990ca42f2a49cab70ebe2aeaa32cdf328b3006490785eea8ab2b2455b8b0715b22a8c1fe9048a87b44fc2b6542dab4a002a6f3cde729a150ae1fb94aaa81300444af536d87f25632939c48f0916139441e51838f422c1a8b6c08b28b144e62888794a10f1a543304a478106021c042942c84170c5452387f50416548a838c041010e544272dd1310f322c526dbc1931d31361618a8d8482971c940a54d5da9322b4a5d0c0111ab910362068ac2939f45b456047ab95ba1eac571414d861219ec2a788c10fe246045c7846108be1b9c3748edd090608f45ca814d167d20f62f392730bdd052e391814a885308b416143298ebe19ec1818ba129f636cc1fc83fb130a252c2418a7b167e1dac804907282970ca44e78acf16062c443af84292b262c2c33d814b0bd2179c9db84c10a6e2b7c7b289a3107a0c24add414b9086273c2e1870706522b3c0a58b0316221d7c21495930f2e2c2c33d85f10c2e2dcc30d861d15be0a646db831f285644e26dbc5c30e0e0ca456789cf0296185c30e861b0be2210c214959316062af4a15836b07ee36da4e7c845065210a442187bf0f7a28145858b030cf62b3c4e78a5f2732185c5b9881915be569c01684e1210e2d8c18483f70bde56ec1368149120a0e6a4e7c9cf108a0ca421488430f7e1ef450281a316162c0c33d8acf151a29745138707157a0c0c72d8aed2306185c5b98adf0532153cadd88e70fe225044619181136a24744798e3113262614230836b20362f848385183957a0ef418187bf0f7a28140d187970cf62a3452e8a270e0e17a42f3939902be13643a081e900d600b41b58299297e0fdc8c18adf183e29ec4a786e708be11844c9884f18be406c43b49cf908a0ca421488430f7e1ef4502879716162c0c33d8acf0e0e1d74016936d14be568c57693990c2e2dcc56f95a70a9e273c184894108f6264c373539988aa51542f4536d8eba00b442283290852210c3df87bd140a2c2c581867b159e2af41818e5b26da17a40a494bf15be56ec1fb89051b954db6194842910861efc3de8a05108a2af472d8b0b15da2b3c1de830316061dcc39387970cf61c1c2e185f10c2e2b7c1b595bb0a9e47f41fb9045120a24544c98dcb072a307c06b8edd11bd460e17b823d085e4ad45e48910a293301c6924e5b86522b3cac09465022a185c5548adf1bbf0fdc8244ba186061fc44608907134a372c7b2814929f115ae06b95388853210c1948acf0b861c1c6ef814b1d522c0c588875f16161e645468a5d144e15ac2f485e7029213047b289a31352268447c8dcd120e26cc3f087e30a8e56e45768dfd061212041cb84291cb515ae42185c30e0e0ca45678ddf02962c0c588875f16161e6433d85f10c2e2dcc5d08adf05320f9c18f822b0ad644e61848aed1e9656ec2a78461134626d44618db31eca2ed43f089850a32482c13c8bc7225324fc86cc8cd04392e861948b03157a210c2e18707159e377c0a585f10c2e186c30e90d906d60fdc6db94091741436619485c30e0e2b3c6ef814b0c2e2b7c1818b0316221d7c58587990cf6210c5438aed2b76153c4d189b51b66561c7b24a87a7e638520a5cb0316221d7c58587990cf62a3452e8a27162e48441e18a8713c2278c9cc8e4b2b6e0be46158e71134a09e461f87e11eca13c421e8517241624fc466805710b6002410e83fb02960c1c9b64c1f8216033c60f4ddf9086377c2f384d9108a17a45a88455065244a48a48b531036058c4c190d9031e0c54111834ca1b30ca44218ddf16a221142f48acf07ee0c240a484552b2e2b7c5858b030cf62a3452e8abd06d60ef48248aa9227243628a4d43d28da281289cc67b0e0e5024a329541288603ec73c875d06c205d447b8c5d18be) (q (ReplayFast.packedGroup 6 0x170c7af8ee52bb6023caf185c31dca570437d4db591f23d7c5588f1b1a8e03ec6da4ee59ebe2bc45718b0f15a628bc5328a95162a411ca3f8ac10d060dac1de8d3329f61fc431b863b12962444483887d1a8e0e5c3348f9a811f023c80e8ee4a1ff11ec7bc4ee5abc63b94afb8ad29dcb578c772808f1dee43fc9ec89f510ca57b4a7c95f5077608bc1c095eeabdb578c1e28ee5011e052caf6822f070257bc79bc81b1e6e002aaf7c34f2b2e17a2af6cef721fe4f644f788f92be2153c4fa886519763d7c9e195eb0f8e5762af5ca99020a416a87fcaf1161e2ab458a90470d0657aa772c08f1dca407687f85e89dcb0f14af1901d275e023c0a595ed226257dc5a695ef13de01a447c94d12be20afc15d8ee5154635d45734ee5969a27bc6e695f315d231d41c08ee4abef2b149df8a9b159a18e47718d8aabdf578c9d795ed22622d344f789f511f22194af783bb2be257ccafaca9f06e2366aaf9c54f06122392af8cad51aea2a72af7c3c5203a023c40f8c4b0ef6522c2f59597249557b65788ad3155a411caf5c3092bd346946ba501d811e0f1480e85e90bce57940328e7920a94076af193af24e644c480e55db95962b149df95daabcb1dec40f819107d540769398f5f1cc6573477b901c8ef714143c8408f8296023c659808f078a206440e8b7302961dec11886d10fe64ed23bdc08f078a578c0a592450ef54f4e2d985a2a48b16cc602477b903a2dcc2f887f72bca1dec73182ff27a51dee89892d71dee2d344f789ed11f237344d0924515d2284c53c8a491a062bac54f8ae7256a26fc3af895306120dc411d8361020203f411e877b0a3e10f45a05245969a27cc43389ef1b9a32ec2a7863920b649147e486710b2632bc2a381df2bcf2a9455187092b0a4ad296bcad5153a2b7431c92d71b1557969d78b7305322c1c5788ae3161e2b4c5178a65152a2ab458a90471cb61c243af814d0c76265a939cae319862b4a8c6c30307fa40765a6901d29f1330e5788a2f14ca2a5455695d51581023e1e28b730532578c0a5918d2b820e1466192730df6282c5388acb158629045648ac5155e18e404746fba2620e149d78f5f169a27bc472804722622d344fa886513da26844f78dcd2bca153c5748a1314f2340c5758ab315ce566c95a86fb06d627dc29092feabcb2b6c56a8add15b21c2431c86faa4e74ebc7af8b0715e22b8c5878ad3145e299454a8b15158251fc72d87090ebe0dac699863b02994636af183c510322dcc2f8814b24e6579411686d10d2616cc2d285a3091e4632af2c22d0da219e4af25273878a186c2f895e3275e5794af385a524e6168aaf3d5e3275e16ccaf2cf5f1cc6573477b94f90a9e250446189ed12964f642b78aad01aa2b02731cac5277e2b4c7318a9aabc720e41e254f9a9f22acaaf0cad515622a74ad2d0bd189a1f1a953c8af02ad3b9e7738ad4a31b4a9c41e491995c2569455f458783be24621e2d18d078a052c2d985a50b46123c2458841107a4a9c34887f5017e16a410182090da61b4425187830e8220dc2c38264a54f563c4c384e501ee4a9a4dbc9b708654a9e28286ce9af7156c6bd422984524a9aaefc50d0d9d577671b8c811a495766aec8aa6a00316fc80055db959a576631c8fdcaa8b0dac1b88a98a31b052c1e2918d2a8a2bbc56895d712170fdc0ef810506e235d447e88f918aa2454096843500860bcc48555d7a94a2aaaaa2d18d15a22afc5708aef15222984515814b2b4a2024aea95449f37411421780cf1f3557561de83030a9e077c06a83772092343c82283fb07f223a44788c5f196e219c4898ebf086e2cfc17c9008aa8b16fc5554f9b82ae0bdc7cd518da31a5244a7189e111f22ba456583c52a8a35d4a528aa4aa8b5704aa255d3845e333436984591a015746a31809f0eb146368c68840ab9f16fc8e955cd95aa2b8c55892c1953a0ff485f8fe118e546361e292c12b9a4634a52c38321f946361e29087231a1a44a5287f5062e25228c6c3c507024632ae6d2c1155e2b0c1e28f5f128a572eae08a9aab932ac41e193c1280253ec4ed55c5a1ca19da960c3c52b864b047ac8381070a57126ddcdbb29114fb69f98836a5830f14ae185bf100e57140a59087231a1a44a5287f5062e00ec01f8085267d4636843814b231a4b041f887f3062e3a64033806503261e4c9f685e6a58317a42f784790a0618ac9608793033a0d243f9831727db4fb4367518d8116564c41b81c5231a17a42f784790a061e4c27286930d9d57161fb95c4ab8f080c36855c5ab8e3d7c1e1839702925712ae3c90713ce181ca4455c59ebe0f0c2e185e90bde17c4281862b291205d44f089db13ce33345f58865072a0e5c73b94f920e6153c47286830d0e0dac84a88deab874264ae0c38521f942661fb8a9d06e22b5454e90992b7f31346bac30906e235d2adcc47b0a8212d21e2c3c515c256e4ad28381157d56965688ddf2b4956e61e28b0515c22b440a588090b7e2aacabe814b1bb555f61b883f70612077c5488a2b15de153c5bf93d1820a23dc47e88f9180e315448a8fa5025a10c443e8045077e445a407cad1157e377c57043c5878a0e040a58809101e16fc9dd93d113ce21945648ce99ce62a8a407c14b101216fc4078acb2afa32c4552480f901e052c6748a9b1bb6569e5628e911482282c1b8810503be) (ReplayFast.packedGroup 6 0x2b24408870913c230ac666939fa0e654ca959c80b108218b4959952f2b820c0c405831f1f86153c2aa8a7928a251bc5248ae71a0627943b79587273e219ca9352b38caa0c0cae490992b862b643b78709273e1c942df804708b220bc25d84bf2566142e285854cab9329145078ad5063e0f0cae4940115ba27844f187610f3230ac4d28f651c9609e46bd892303fe384cae18ad8abeb439433a4f77901651447bb8af0aa5f0c0c405831f1f86153ca28952eabe71564240894cabdf375c3718596ab6f2324adb884eabdb22cc46e908d28e1578e1e489e1199a01542a790731f8215b2aedcd3710ee2d9446495b7819e087c19855b587f6372aad7c0d70c1215baad4cfa52b022da4804958d81ae15baac0c77304362f1a194c08f159e0c7c19452938aa24a4a506c025141955fe3f5958ca53b0f2494e5305802e4c1261bd5b5186d52b618d94aca877185ca1d54f18f0e53c29f8c69d27e14cae2a8932aa3cb0c1c8f250a38056428a9c9c361021a042c9c951cb86ee472a80fd4d5203d4a4e0119292a1ef025487b5557941e56ba79dcf3b00d5409e1bb902697c700e45f1553f96c65642838c03b20e14c169828172a0db120c83649c3a51a270aa5fc617297d54f638495b6aa731c24a9e51ef804a47baa56c7f3295905161898144a87750ec9d85391802a4e4202ec69b00b94a063049280a3230c4c8c842398d0e08e2a72c0152afd33660348cd8a92f15eca4b524d8026493278ec5f31e3949d632892749e370c0478d4a2986f228a28f2c55523c9531630c953ea88f1efcaab4e5b8db2396a441c8831701504e181944697ff2ffc22a4a43862a290a851c2c121454b8628892e09def0e2477b42278d2a089a9d8c6170af94ea627694c4910b0234442520b89da482a8d4c3132351497e227925e80570b0401553a596d234dc59f823916c93f0e18186071f8638da9b6d10f08c94bf615082a9115619ac3f452419652272c62f8d3d04260de44ea886513ee274c43389d1171e3174181870d077a0acc06b80cf1392292453c8a131916335c57387af15d653ec6fe8b670aa6159c014884b125e2cfca6185470cdd335e38692fd2a6608643b890391a6e1e8c66b8b64a2bf025404b8436a0a71b5c3698c2d0d261a5430e945b12e11ebe3bf90528d6733d44ea886513a22e3c4e58379077a291453a8a0f15b62b749e08dfd16ce120c8af43298f5e023c0a585c3144e29745468b0b15be2bb455e854f06060ef41949241248a1acc33c867b0d0a1a1c581877f0da21b3c1098459065623a44788c5f17d632dc60889130ae227dc0678853116a055c9b693faa48b035c3049044a4830dac55e50f783ae19acac0501d8c763b8e0eb867084731e9411c86e88d671c9c1de830315be2bb42e186b30d221dfc36886cf04261164239832b11e2304445ccd890be2404a359c3bd06062b7c576854f16162a3452e8a2716422c0c45c80cf065a23bc47488f118be21845c78cb71822244c5f0857113ee1acc5e38773191640ea359c21b0d6654f481d48b9877a153c45c88ef11d223c462f8861171e32dc60889132a662f847d289f70ee634dc43f8c8b8f4a007c37448b9877a0c0c2a7832d1d12086c10c953911721dc43028c8a91730ef469b8b69126e2d9424088b9122a27dc45b89990dd61b9c00f8e978f462cfa45bc91d116e164c31b84ce9173120465d8dcd11722f842674329811e2b7c55e8aed0a9e2c2c588868329f6252c74b90c706513a5e2e1808f078a2af41818adf16222c2c34195bb134624141de8e971dc608b45b995a9103d0ca62a78b0b0d0653ec4a58985151a29745138b2116061ecc00190730be20ca274bc75d185a3d9430e8e969dc7023c0a586d708b2504c2f885e927524e923d9cb0b151a29745908b030ebe54ca3d7c08f10891bee067854f1f4a4bf410c953900ae34dc49f92408b5310143d9882a878b289c52e8b0b15be2bb455e8b192756153c18183bd07fa34a44f789ed13e632ec472890310ce416c342868727f649ec84690791f69096e3d7823d278904ce0539470811f052c37d924502960f1404786fb0b6616942d18809107a122c27f8ee307de40ac099809d04b609642f48b73103a2064a7282c30b521d447884ee38d221dfc87b87f5017e080c18e46fb82964074659814b078a023c80e92730df6578c3fb936115962b149df8a9b0f4218e4771924ea6c33bdc6b393d915b62ba49d889ef0a9e32eca394d678f422d344f789f113ea23e46e68e7110ca57c49b08a1314f229246818ae72bea0c2476e90110cf60efc1e08d6711c94d863d08b4d13e6219c4f78cbb0a9e373447c87a10c72416c7e48593195e120c6ba95e6a03b1becaf183c5011e052c80e95cf174f1a443bf86cf0da2084c22c8ba72bb6573483487a107fa4d825d3cac3158a4efc54d8aaf0c7203541bb8c331b2a25542f888f3174e4292aedc77f0d221b4410995cd169a3bdc4f794f911da32ecaf593d1877a353280ec14b2b9e1becaf194551ebe398c77b95cd27b253e44f789f50a9e2394432867b27851bee0a583c5011e1bec9398cb3203949ce348877f296e1b4280ed5e3155a411c5718af120172c1c0ef8a95145e2b4ca3f8d7506e24f4237dd5e30296573c939408f8296023c8eb86fa9f370ff45a6900b1b953b969d789408df7052c0478cb32bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x36d6585867b160619e45678adf162e181c8e68c310c5a27840a595d2829b24641948abd15be36d40a64dbb96e617a26dac723159e0c24576854f1b6a57a45544db5845e359e1bf8229008e0b7e135826705be09225d3c1df06e235d46b0921a936f177c5b9881928b9053648c8329157a2b7c5d38b1716422c0c5768d670c5a052c31d862d0a9e2b3c5858a5d151a289c18483f711ce1fc44608c111c6221944d28d7515520dfc0a68b111b6a0314074856f16a617c4334881f07760d1402389b69b6b36d418b8315130611545b9881d26f536d61a4881d1b6905363cc875f176a09cc0a64d6792322b7c5678b2116062c2c52e8a8d144e359c5764db5a85a0d226b3c54f0612239c46095f3129a304448e886710c22e3c2418fa5204649ec086810b172a4e9495a87730f4a2f1c10b8a7a974f24649434a678a8219da48cc08f0c5a0ca42e189190fd62e9c52a8adb143e2a145748acb1572359c5878d2913de27b44f98cbb1206219c82d859324fa49ec223810b1ad6299c57f4d6b8d0247844278d3711660efc8468ec49acf18b432a865701220b1441c8a8514aa523c58694e313c227946668cbb10ce36ac811927b203a19bc33880a50a8e077c7cc4ba792321fac33c808f0c5a0ca433d8683174e2b145578ac315922b346b38ad30f42208c38f927315a251f46b54d67811e18b47ba4ba792321a0c33d808f065236d45d38a6715b2359c5734ba7811e2b045588dbb27722aec39081c1174d36d6047862d0caa195c7d38839011e195c32a867b0c5a36d45738aef2a9e279c4328e7307023d642df8a9e9b6b36d480587eb239a41e4aeb51cd8d0e1a1433d87eb0786181c40889e113ca333465d88671a0230d46d59135204619bc05284f31f81402eae18ae09b6b19ec56c8b051502286c6da82c517413e9e5038a6d15662ac484b82c51b6a20e455f4db58d0e1fac1e18607102227844f28ccd1976219c6d590230b2640740528a7a9233023c316832912322b6c5748acb0a9e36d45878f779a520cdc4f64db595b62b2c047862d15d23e9c9654919865224645578ac5277e023c3168db515a61e84201882b13de32ec6dc81c1153536d6047862d158a4efc6da8f75907251f471e94a5153536d65618ac9188a20e42df8ad12b4e2a6a48cc32912323ddc0478f7515662bc45338db49eeb0ca404789191eee3dd48058a678702023c5338721045e08a4124826324b60bf41a382bb0fe6463a805c329011e24647bb8d678a9e07046b3900b15593dd62a7862d15823d7c7d58f749eef20e47bb50fda0f22a8a84ccb9516cd41e66dc8dbf1ae93e9e303854f186227844f28ccd197623944338c351a0236ac89a90ef06220c3c93d867116ca077c44880d89eef3ddc55f8aef0e4a31142df8aab121655f45824f779eee2accaa78c4513ce16fc43294989eef153c18488c313b647ea6ddcac1157e181ca884919811e18b41948ab112322b8c69489ef1b762b6447c94a52be136ee57186a31b6b07049b04919ab0e42642df8c44878b254c3b484ca865324645858db50d062c4433d8b030cf22b3c1818adf15da153c52e8a8d144e0ca4316831f0b860f141de86550cae357c3df82c51b761dfca219457269a260c051836b07ee3ddc48888e900c6211c6a64dbb959e36ec58b4f7796b632dc919927f0b2608ec53d4db592320ca43168adf15da2c2c567830314ba2a34513836b07ee34ca63fc163034131a66878aa292330ca431685c31b6a1fac3f6891914aa2b6c50f8ae9159631a41de8839161e50cc694928113de27b465d890320b6164c1cb8395088e41e484681fb1f6931a648c8ae915b618b4586948f1596287c3f58d1113c243a46dd8ccd1976164c28c8fa6923324643f5862d18d22b148e68ad298d3246453386830cf619e43168c7f18d23ddc5738aeb15de1c84661c77f0f5e027c3aa4c6992320c7c3f58c690cf61fb4316884103820c7c66194551a521c844f789f3199a32ec4338ba7186a44d47e495d52bb131a656181c12b99246641c95a30cae19543168919158a51bc56849198d0e1a14341867b0fda170c48c8a131492553c1de89e113b6279c47688f917d621946a68f1b1a8e0fdc1b58d5903ba56dcaf6491998d219ec18f9489123243f458254898cf636ee3f5831f0c0e52246dd90e913c2009c6668cbb17c6164a634c7ed2bf257241628c690d0e1a1433d86072bba446c8748a391406075c0ee95e321c957e64b289451a2d568e33d8ac315b2570cac3552f90723f0e84c8ae09b6b0ca46da8ae915b6153c565862d1f86568c5874fc395d22b2c56d854f1f864b2e41c8b0ca5672b34568947d0ec24b2a731c011002a54ba6dac329256636d4731918d038147363d08a7114160c04201836b249e27bc47c8cbb24660d7c1b08593047a08ec5cb518d90722b42731d2b315a220e41808e629b6b0ca46da91cd03824632ae5c0292bb507062df80470e4a3e1c33281cb03823bb28c6c31f19861e848c651cd86524acc8e695caabef20e457751cd863e20e448c91ccab970ca49598db5107257265158a9115de2984aea8aaa9b6b18b418f95c915c634a4ae689ef13ea21946da55c9a566561e41c8ae0aa5f004c4dc4fcf86d6353419682191f9d549e3cc8adca5674acc562946f9586202ca3e862d25020f44a378b772b9551be5388a411d22) (ReplayFast.packedGroup 6 0x101ca924327853e1fdc0a68adb02b62b8c4208ab129122a740ef8377101618e445386a30b860c9c4bd8c6f122e29d4507887b00ae26ac4b5877d0c261c9c96b4c6f98de42c24bdd2c712f62442193ca9d114e0c9c48bc10516f10c9e405863914ea283c2e18a9d03be245c19383cd00ae25ac3098c6f0ce125ee5fd924e864f18e454e81df122e0ddc74682f9064d245e2a490b112f61f82193c6390d463b320adcab1148a29d450783890b8620e45708deb064e18dc31d815b2b822a741bb81df11161f7c8e7860d0c1638ca445c3d1086e244c48b8c271ce2490c33387e482b718ec31b88ed148a29d4507815b0c97570454e415b8c960f441bb81df22d23a3417b8e33167e183479480d11162279c0ad888a9d1b1f8c7468436864f20e46f58ae107a20c9cae08a9d06ee077c5a489e513ce219c43293470ce93d262a4860b0cde37fc9214ecd94ea283c42c889710f6232c65d88f911da0c041b58d4d065a087c840823b01b604844314deb95c21d743b08ecc864f20e457083d11bd60c9c0ee860d0ce225dc6139243293e1d74766cadd0d22511c7a492bb1d9750247314deb85f21ddc766432787a20c9c3d8c7750c97152430587e11d96490a193ca75141e1a8c43d88cb1b9a23b46a68edd043d0a7e193829f14da28f45038ab915662ac455b93b915821c242a790690c723a543d8897924f6192a3d8c4810906281c5368cbb1b9a416c5ca8c74853f0c9c3d8829f160e2bfc9d991831bd62b9c2a78a8114362bfc47c8cbb2293164c2419508949f1824415c1db0ce110164bc89b50fce0bdc202863f0c7a2cfca648e32880b27bc4da8979105619d214fd149064e10143d8401d89b20a7c00e440595e2553c4f795790c7a26d44bc891515d21e845248a79080a077430483cf0cee522454f8377149e4ada202caf10c7a18fc57487090f4240445248a79142638cc3f387e30cd61dcc8729489080a2a7c1bb8434aaf32ba46f68af0803b4b2400e554f8e4a573c5248a791426423c54f51498f620c9c8a4954e905720ac21387e6aa9f2c3c31c94892a962a92a9bcc3513162fb2a63d4c716d1452633d87b10a9e1c2466483270fee54dc48a8979136a52248a486390f424a047e4864b195e54ec50151498cf6153c3848cc9145e2a5455680d506ee077caa786370c7645243d28b3f10fe21a4022812f114a55b662e8c072b51452631b81df06ee19ec2a787091992404495b8773229218241e78a62a29318ec31b81df06ee035469b8b6910fe21ac17b80450fce04bc333914911494ade1bb87090fc21f8c33382f7256d553e556954b820a54ee6c8914d204554de33d854f0e1233246158cbb17da5224a9b863920b61e842a78cbb0cf61c246e68be119921b9ca9d8fc912f644daa9dcdcd211e579aa9bca95211e2ab23d8c32715aa2b6c56c8ae30f4218e4384867b14ea283c92789ef11f237344df87b12a131204a845511808604b2a84c30108060dac9c9432790720c9a9ddc40121c929ce0ef901d21ca034c5398daaa75304142a78c2b114e32ec6e686b5243636e491792b508be0324ab652b783be0354a9b8671114a364409781b52689423e66688a711da472a749c2f70fc5332601c8035006e3a4a193c7f7029a0c9c55c8ab315622adc55f917915823324a23913923ea425a664cab90e12181c5038a3d14da2aeca0a8e03256e0f2a193c327108132a66888cc91b050c9e3fb814d0712170c1938aef161a2b845158a6115222c142a7867b0e124eec58993e1211e1e644d189b520221f8c3f082f905ee151c607863b25023a5443d80570902238449f84cb0e6e09ec8c980030dd232a4a994c0f8a8e1e64384867b0a9e2cfc87288db1272035c94095af181e4ea44a587371792464c5b353bba272511c68b91f5882e5022847cdcd11da229c6668c2b160a2c34384867b152229845158b13225e37f422c91cb08f61c9455585bf22c90c9e3fb814d0b86423c1938ae72776153c1e89509147e2c049218b6113c247d440a5509a272538a8facb01293e278c4f289a510ce40748fa54e3a50e50245d09447a88e0c6c0b69236a81305ac7709498a50f10549f18417002a50228faccbb15fe2a0450d93af23f6239403c8637060a4a1a193d08f064e29545428ae929220f443b7881713c233344768d011b5615ac6a643278ede0c9c8fa54998112195ca379578864f33347138327153e52262df91d38e4a474a193c60719763334615854f0ade56bc8399135064d51be27082aea11f2b6c8478ad8a88f1efc14894470d3a50b6270875aa27319544ee84df0f7a2d3c2f7847922724f3e1d68756a6c31c2433d86e7223a120ca9d8922a5771054aa552878b26420453d511d8e1219ec37390110902118a847c70907a219ec56a8a4514ea283c5a5953d13c230ac61f8219211d192e33d854f0e123a542418979136a27bc93e85a90c9621fc88e8d36a3f72c0451f8bbd1ec90c9e1e8876f0e12489461f953313ce0c9c432915ea39b11e489c508f9b9a23e4180923311ca15642ad8a7b109e1b9c3d18e549fa70dac47c8cbb246649fc1b08fd30b25402e2b5832a9f4f423c5a44f99aa122b9a5cbc10d172d36d63908c049233181c6038c2725763402194c22f04520b7a0a6c91906522af45858aed029a19e433d868316062c446da8f758efe52dc93993cf0da9)) (q (ReplayFast.packedGroup 6 0xa7e40287f7029a007414f8a5b1f6e1c8420f4fb7845e007220fc6950fee053400e8fb702da0c4c9da838107ba107c32a8657106600441dc82dd05ca098a7dbc6950d2600ec01f838104cd3b3603380650f25296e00e87f714b6053214fc3130d220a7a6f4c54f0c0e38f25fbd2a900d605940a24b83845e1b5a52dc313053d201600e87f7029a056c420429f8e420e04952415b86260f8441c80ff02b6206430d861d16e645bca4692ab02da1bd44028c390506509436b415b87c2348461687890f1605945fb8c3923220a345c1842081ff1a443bf916f0daa00b4368401d853e03fc56a8ab3003a20e45778301128a056a00ec0ff15662ba4578801d0f422bbca288d1113b62fec669401d81fe2bc414f8ad515662ba45248a7914261fdc0a6838914b6100c180836b003a2bac341902113de27b44fa88ed11f240a44d0800d10ca406493f8063047a08ec42788dd10ee09ec80a401d8d221dfc00e881d16e60a2ca1394211843178c1da401d8efe42944bf801d261d056eae08a9e81ff03fc14f815b1572308441c8b0d29220f4440889e1199a340422c88ed0a9e0c046a688e5042634b633c91c4995318dc31d8e5510b624fc90587390e6607ec8864c218fee05345878ca9184234b45864c218f2e44c4348877f0ea61d5426c828b184132a65878de9161a52446544de9961e18e49408a8514aa287c2a78d8308060c041b589ef13e227cc4fa8ccd11da23e465d8e7110ce2194919927f06c2164c93e8063021621dc6f4823705ee213c637843b1b1137a65428a1f10ee164c52a8a3321ca11f475f866f109e31bc2168028996b0c147e04c6f8be210bc21a83bb0cda32d440f40ff8fee053414f80ff14b6056c7668de90fee05343cb86a30f32411455d8691288e31bc32a8fb698df511c41b841718de425a822c7a30f4a181c3cb83d106d6489c66688f91976411404c809522be444c33b50458a9e44d49198d0106020f44303836b208a033c01192451caa249c83e862d106e0fd493f823b20be1ddc84a81e1248541f6877846509f23d226f4c7971bd22afa834c3cd21c937a66f495c1155537a60828d271bd254ea766c7f7029a0a7c07f8a5b108134b631c86071a2237844ed4a5b9072296c72d4c6f938a137c5db8c33a6061d6a52dc77f0d2220e438f87af0d9e11a42398a5b18434c3ca594871a3320a5a435c7db21c91f663ae8979122a17c4336881f0776314207fc0ff140e28f40ad8c6f13c225e448a829f0fb220e4ae08abf1532181c0ef86772a8a1f6c539877723611f6e1ff82f708691f6607f8c6f13de360c56040ff81fe056c63789e112f2245414f886b2b8220e43fb830106d61ec483e8a3914d22aac1e886072486491480e87d90fb61ddc3ba866f085e2da431b83ff167d21ae07f8c6f13de056c4358d2d0f63077c1bb80d50a9e041490d953b11462d6c65b87b10b2d21aeae0829e8f631b742c88dd681ff0a7c0ad8c6f12f226d44f089ef2b82153c3d88d2d01aa0ddc0ef886b129625545e48cb7115a23cc8a491351842364409780ff008a21a45b28687060a1ba40f58dd490d734b40ef837701aa1a8c435895d12c22e3c456906890d730d43518d2d01aa0ddc0ef8d2518661814766899918aa04bc049804510e221ac8778f71a012199c1524ecd83be0ddc06a86a3229221c4232812f125622944668c5f06ee0c0476e8d0f1baa0f3410f4d2d9b062ab23d8c6a310723b344ac895d12c2301c5c788ad1a5a389c51c87b09d9b20e47668955115a3dc2766c8391d9a266462a8f719e4a34b2766c8390a9e44d435191490f620ddc71381df186634b45488ebf26da228c180810512462d6c8c347b1a29230d455587b10c0e340476e90731f8131be65d815b0a9e0a7c6378ecd158218e482d859301f611ec38f8f712bd53b3614f95c11d993dc61c280470b7e3bb48b384bd19b611cc045854c9d9b056c7668c6f0a9e32ec89a830106d6460c54a8f711559460e65d88f90c72481436e8592a2931204a4a4ecd853e056c63794891b9a229c66686a31d9a03541bb81df20d33494619812f0c0a37ac438c04510e21192766cccd186a32ec47c854f155a29a431c914898df056c14f8c6f14da28f476695c115323dc60ef8cbb11f2229c2a79545020a36e42cb922f025a18ec36e804506ca52e44344ecd9b9a333441c8abf1a0237ac3038dab2b82281c51e8a9903be0324765cdcd114e551476e81051ee131be14f883902b631bc45395c11a5b2aac06a83772ac531be14f815b199a340422c8c6f0e0e153c1e888ed060235341098d2d0da531be66686071a02389c44483d118dd37ae24084410dcd31be22c8ccd20e6153cae0872114d2373465d88f911da48cc6a682130da619e437386e917c212045a148639bb22a62193c30111c9056e14f87f7029a2b6c558815b122a27844f783270f461e84571883910c62b84921860b0c1a0f44ae08a4514ea283c54e837703be3d4421b84011c65218e41c8dea864f2ac46c18ae310722b841e8949f15ba511cae08a9d1ea20fd44ee8eca82b70a7c55888f91976056c56d87a115c657043cb8a9d06ee0c9c1808de916fd0c9e54e83011ef61b94431415b8fee053414f8adb02b60c9c5718d8313ea21944f988670c722ac45228a0f122e25eea448a9c922f0ddc0ef86750fbe10dc21a83cd079e) (ReplayFast.packedGroup 6 0x1a4c34a8086a5373a9c5a28469010d323618d8c8c9de34cfc12482251de2496c135529184da0bc2932cb81051a0a0c7fa8084a49f489c367850500d53e667cc8ae8a44f1b4c15f86cea3f70c041b59228a39f0224045946e811f0e147ac401d803a056c328808f0b66508c2d2848f107246c472c84151cc229cc08c51c5ab2e0d328d8c08b1712105ca049592985f316c4ee83ab185d464e55c8ac1157e45e455b5183944629645448b6aa2df286c5288a8116d51e4e2888792a27f010401e85aaa273181c6ec950aa2531a54697510da9fa0eda85dc5a50b46044c24580f71a5e3dba814c6930d2a26e276bcf6f02323b5a6eac3bb29fd332618c90ba949f2a8c5278ab698d7035409748e38b461694664848f11c5293e18089448a0f077c33a87df0869103625e84bb0a0e15320adc15b011e18b400e85b30e4a3114539902b28c227bc4fa88f91b9a21945279455081a0da44044a4f82b600742d98c4514e640ac392808f0c5a3d6c1b48a4f108110367af840d18d626fc23d85a701f64b12527d46113ea21944f9886713da240c4f785c3221a10345278c6a881b103454e8ab1217a2b0a527d129149e3f2445393f911f23d7c0ef90b10cea151c6ea83fd217e10d451e92211c6537560ef86750a8e42c45278fc9114e4fe46e688f911da3d7c5208aaf159a56b46ea891720521a0c201922101fa35649d25129914e4fe447c8f5f15362a6451c8aa707fa0ef47628f8f1e3649ec8148fdd211a02cc11d8fb4a21b1a443d78e1b042642941dd8f5f13de27d4476886506562abc6cd8a989bcf19ec5e386b90eba11646f3507d86e22a72815cad328fe548c5714fb793421d7c5da8bc704e647bc4a04f5d8b0e2ac26a9c059267d31aea198aa515724124565415b82b621025fbc2970769238e04e87ab8bde3d742f4415b97ee00740ad8dc70b662fdc0ad801d0f56238c31686530232169c23d93af18d62c3c5718b07145e299454a8aad1cb61c2462286e71582264c4cc8c0718be31548e54c6ba27627bc4f989f5199a229c4768dcd10ce21943928c0518d6340e56d89bf15b131ae89893af18d626fc50f8a55150a2a948e58ab898d72bfc50d8a51156e2a8c48b86e691c71694664809d023217bc2f4808b1eb91eae539801c83f31f8c3f082f90a2e132c49f88e323262efc0fc83668b0f0dac6a9415b97ee00740ad8d030d261a5483e8f6f2056161c0b68adb15c61eac7db862d104627d4432816d1f6e193c3298e6315622a74635840325923d4427283bb0f12207a83ec5b30039411611686d6a0571a4c34a8f6f02da3edc327865300221fcc08980c31eb61c7c09c8c6b2592261c27f902a8b0f00745fb8d030d261a547b7816d1f6e193c32980110c5a1fcc0ad87211eb20da41c28c6b259249942c34c6b96e6207414186f48b0f05b4964881f130e0eec1f286d701f2084c06180fb0b0e2b045568d4d18d636422c3d13b13de40541808ab915762a642018586a02b23e49624fb78b461694ac785330bdd340e00e815b0b66340a746c6cf103e11b49874e1b8c3a2dcc6168dfb845a1b42681c7210fea0c6c18c8f591ede0e1407a8cc90ca6079408c85a7089a1b3c616881b10324a6a664c5a30b4a114c04e85ee995b0b8c1344bf7908200745fb87f30d3a1a7c2d98f6f02da308437a8ead07660a4432984209843207498784d925912fde3fa85b3100929ce1c28cac900b0c6418d8f6f09c220145a98819234520164bf94f31c8d0a7e6109426838344fc691401d8fee05342e1801d063e201456a8ae903820a7c6818ae70cf629cc575883927c256aca288aef1ad223fc4f089e3131215242a38c2b1ce2269422f8c3f1c123d945da84cb03da44a2539d447107244e47db94992695296e11793b4942b084c35d499586e2043a47acccd11ca15b4186830b11e9205e70d835e900b00744ca8817100a290a4cac01d0702265414f87f7029a070441c93e106262b6c56c8add15c21c243cc8725188a4a442df88a5132626cc54e8b670fc6077c11a82f304d23b9c1b89510902f00741c089950fee05341898805276a0d241158bf7028a019c0b5811f2b2e078c77648058b8600744ca829f275e070441c93e10776201452d854f102e287c52a8a8516122c34a508b3b08be27844f289e71dfe32ec4338865061a0c2c62285bf28e640744278aa50c6e39541b881df0fb5205e2a783810e4a31142df8a730f2e1e645898aa71c42205c1b88e3d13ce18b44328a15106d29ce3848a73102e27844f18c2b1b9a39c461f92b51bf61f8a539c54f0e123324a9b8a9115560dc40ef8e8d27520bdc17c897914e619da52dc54f291e528c3848799188a16fca9b8cc914b53cee186884e94b71c24303860915222aac1b881df1d1a4ea417b82f9122a26d421893bb0fc120162a793e115fe2c145808607102e2d8462289e30b7e26945518f6523f6148471e41c1908207043fb814d14b600720e0c841132a0a7c40286a10fee053400e83e106260e049da834904562dcc0a28ff50382565a65cc54f1971265614f87f7029a00741898995288e295c41c91391f6e5264008805900763cea7dbd44700264f8ca044f3b87021c9499f49958fee053400e88050d3a1a7c420841f86260f8420f89951e5a0214041842094b70f8452148058fee0534716801c883f2dcc69087851e75))) (q (q (ReplayFast.packedGroup 6 0x32b40449593267e297c1244cad906e052c64289dd0a6e17bc6f98e9c990b354c6428cac99f72b1454d8aaf020a077ca9d420b82960e046748089038a4cfc951820b049133a69f9841900b633ea309c96b0c252cb614282fb05e125ae2de91d2870716f495c80ed07064afc2de8383165a00b44044613907218b4328882f1d96184c3488849219d184e2b185c319d22b445558aef07ee077c6ba957920f22e9c47e831f0ab6219c33890b12216184c06e889912d533a6adf8cb1141629045388ac515962a6c564837103be19ec3849587155e3d245a589e113ce3ee4a918c2b1976219406880c71156086435a90ef16bd32c62dc8cb1154a2a8c33d95872a8a33a2adfce910ede2a8cabe8ae69d9719543288ecb0e4256de2dc90cf08ea46d430a8d1f2b4f153425a4ecb907218b432895870b721c94404836927c23b2cad1cad124230fdcabc4ecba75e3d7c7658aa515d22b2c55c810503be0fdca9d4ecb9ebe33a45058a41158a2b3454d8aaf15921e640ef83d11402527c38495f3018e3b2c4f04ce9a42227844f38fb918562194062858308b2384c67455878b723112abed5bf1ce532c66589210aa473d7c4f089e711da2194a918e76a46b48d473b557995a22aac55f95a515dd55d6aa78fb99ebe27844f388ed10ca3ee473b554fa422490c55754e9870253a2a9dc361189a4d6aa9bcaa315922e9c5735525954a2ba45d38acaaa470f441955511a4f20ed2a84c7bb18855236a478453292150ce2708e9c98d3010401f80851a5e1c0c34b87ca8c57007408f862b0cae105c9c5883927d62fde0b584170cae022443883130bd250cc23c8bf68c57007438d862a8df331a455b462b823e18ac32a801d040e523400c831b02da004488687c3082a511c646883905ba0b9437c94a10e0553261c190dca9472baca518cb8a9430e04a5042078d360c6400993e30f86081aa46c11f0c56195400e883f105e4bda41fc7c3010a1234525462b823e007492c862b0e3620fa0cbc19703c518ae00e811f24b2005c0b68b81002217bc26f84d1107218aa92cc415233d20fe41f8013003a3d3e34d8243291920fe08f801d05de1a6434b868f008200ec04394951a0a12e4284854c85df34bc17682af233e0052176c7c1092e1bf208fc01d023e0bb434c869b0d2e0bbc0b581cd26b91be67a68f4f24b10bbea7f82ee8a7323e42c342ef803a0bb434d86990fe6047c17786f90a72010497b866502da16842ce910d018620241a0819b070a03e2177c01d05da1a5c34d86990fe6047c177808d010e05b4210887085df20fc02d82ef0e0520fe41f92f70e0602141728c8c907f20fc1748c8d01094d760448083063621c2707ce0f104530f629c853d0df90bb600e93eb003a2104a5794c9023e4d740b581cd010630f438d82ec987b0a7c61e42eda9924d7400e94af01061234176535d803a047ca57935d29ff1c6400e535d8cca4d74a48487190e20ee2a7ec2e505d21bfaa64c11f003a14e429e91c6a9732adca5acae70f8e2a8aa56caf115821f1c556432598561aec19288e498d32b64a598c689c5705b47158b80a8673d3c2f44f4d80ce3d32315c4790c560a5c0cf86f49e87137c7a151bf8cfa1e6c3084f438f722eda123c287076d047e08f82471c8f023404584209c5755d47154247848e21025d4c4a904c90abea48805b17521bfa123c01d0e320074157868f0d2e1a6c34c82470c363414a5642af823e00749f582ae85df0bbc3e546118e66184441242afa95e1c6c69787f5055e0eac30e85ef1c8e114c1764e6183ce073a697c03f00821c02157c5e70bd205aca4884530081091e00e86990d361a5c38d9494823f0074a19811f048e46fc73091cd1bde2d141578f431a5e11e49fe935d08ae140c3158e8708a20a5a9e9c015002644fa8dfc01d023e091c8df849b27a546fe30d91bf0d2e38ac5a251bf8c360a7c3fa8e2b06324d7438d82ec848f2e042f48247168b1a6434d913e848f1fd418c935d27fd047e00e82af023e1fcc34c869b010e05b47308b8123322dca08fc2af28660074248811f1cc22ecc6f78b44823f52d42f8801d055e0234045871901021e5ca468235291e124430e81e317661fd42f7811f05fe0c6c1898eed168a11641238ae315e22ab46c49545020a46fa123d545048d52d6157801d09222e04a5a8bb3010d52d6046808b0956179aa59c301156d0abe157884085db1c0437e82ed0f9550be3cd8adc848f100c7a242078dfe091c10394b525ed0abea19801d0e360abc34c869b0d2e525430d942f295b15347158041007612e2a4acb810bce500c020803b0bc713fc25c42af803a1c6ca4a87f5053e52b424685e30e020914157429f8c364c3c5b9861d16a60a2c14f5495803a1c6c5d194949b0718e46c154a1901212a413454958fea179c2f4949529592e8e3fa8e6d17461e1c40f45e396e6114c2f186fd12d21f2a6c1ccbd1b05391e5a98e46a92b114c0b594918e02321437e5433a8662102a47c5370a661bf2a46c6ff0a761c02a19c01d0e2650caa11d423103d50ce34794259c3650942f48165185a1b3c8949402a84b1dfc85286cf284711cc98754218bde05b41d592b70fe9502629b91290bde05b495b959499131c941c28c88a77714cc25a53b38d061cd29a3c4d50a253eae1808faaa6071a4c34a8084a5af2ae4a4f8b08a56f) (ReplayFast.packedGroup 6 0x56fc18f950506264ac461c818d05060a340b6806b010a1fd42748373087219e434c92d11642031440089d318aa5574ab288cd86e620044e98c550de60dcc40089d1171e39c44e58c5d1dea368c231892b119a556e3cc8b670fc60a8486146f38de6556c57455bf882a195c32a95bf2b86139498792c9294e0212ae1c4710a0a52fc2f655bf8032119c67794bf12d147d68fa8a04ab6f2ae4565945315fd56c60e28836ab4705a42f755759192430aab7c691244d38963de84df176e3892a58c6170f0e52c29cac6852be5478e33d86b497fb0f240f09094874f20bc41986170cae511c8f18cc9041601843fa939517fa1e143ab85ed074e207aab1c401168542ae55e93fb21563d42523cdf7148d557e11586b0aa632ae46e58acaaa5330b4035881f057a1b425d2c3a7174a207aa87c415106d2e665cc92f4aa1719540b2819b0bda443410584e4a94f0c64009828d27c60ec2a4cc37f254952566f992572b623d8aa42c68f291e261c3678ecd249d47ee04591faa8df1c3c58254598d321a6c04153f78c2e07e29f5d4852a1635d457746c98d9200b275bd3e1184e268497d8f611d6e2ebcaaf52fb9626254c582525d8ec2449264ac75f192948d632a865700f943e607393429d031054ab7808494330c6403042ed8d320bb2485cb0527de49721f6c245231107e642281bb83f206ec3288e9e837716e40fc871910724dbc4eb83690b864bec0dd87270d2e1edc5bd86fd0dfe12342488209007e02ec73280bf0b06160425185f125e6212414c938b07ea016c0df813f2af256fcaba890b13b6279ca918beb10ca39dc1e88f5114322a6a0ddd2fb03f23a048cd8e8103f216e49b7871910724f8497d89d706d24fac23394970f5639e42c085f125e606ec0b4801103321f0c8cf805b0e06128c09f958707ea1e341f6957921f24fdc1099522837716e438c89d726de4f849f594970b024bcc2f884670f5639e44c3878d06d2526474e869b273a0834101820903760c5438083ed09460b0c09f82f32b464fdc4f388651cee48d41e8843703be0fdc54d4e8183f216e49b7871910724f8497d89d70caa195c41792f727d6119ca2c80850d363a02a2cc5b90e32275c9b793e127d6525c2c085e10b721c64a2c87f30186474c7b6545998864bda9f5c3690b7215f42c185f10c2a03142a684bf070204e4aba95a2a5f716e40fc871913ae4faca2c946f24b2529c04587c109224bec0408a4b0fe6525404391d304a605b408e84bb0af6030aa53ce2b29335264233803b00821032a4cc57d0c2a41c42a6848d096951bea2c81f927d616e438c86550cae20cc41792f7107e0c6c0b68627271e15f273cc83d09ca1eac0338e78a8b307e45bd87b70d2e3324a23831b1c4a27ac105946e863b02ec18e53f3a69625945d3921ea7770774218534386261ac41ee82b1076d4a8e0ef8aa2a3f720dc0e287ab0bde46c62298a4aa3371f049f64cfb83ba4392656c30107a232b24b1d19d0819238e3f984568417195432b801483f320e410581f919f6258c32885af11c5258e41c820b03f233ec2dc89630b722bbc5868b130f321a0c5488a2b27c2371c58287092b0e474c55f954526ce2aac22c912f129e26144c6848109062f245ad8c55256a48ccab180c7168533eea238cc919f6389468b41f9841620e40fc86510b5e2f0c8d8919b11c7474c471519ba88e33247128e58a1e70f448fd41f9841607e42dc89638e3e11d48da95b70caa4adc0b685ef09fe4eea0fcc5b9041620e40fc9447199233ec7128011002a384c02083258e4a10320fcc5b923a6371c3c693e1275e16e41c485c32b0e4d9c22c8467005a20241b481f9143e29545528ae915fe2ae496b896303be04141e8830113c207a450088a7064a04b46bd934283f34f849b38459275e07e450d8a8116022a8c57393ef156e52cc4af879903be041478c8a0103d2392ca9d89e1018e0b4420088f91976239453d90f306c507e6728898d10c231544f181f9154e2bac7108abb2436490c06285f10b0107e67288c5d136621844f1898516b62eac5e487090f32527c59c8dfd16ce3d943f19011176a44dc5598a07084612042418b9503f143ce2ac919b16853ee66158c3e9c4b19543de84df2a1e17bc34e95289c27004400a803a8333078c0ca819899f7022ca4c4cada1e6490a309c2191af5082e309814b0f1e184c0a588390b86082c2d78bc322f6202407d809d08f6238c1b485e9254617c414c8cb1195a2b445868aab160a0c241fb81df0e120d8447d88f9171e245463d8d47086a08d455f82f3294132c634891b4995b1c9c2d7880906d2561c48589e113b6279c7dc952318562fac43280c50b0611646568acb1d2239445644cad9cee0fdc50cc3d126b6501465081dd03da3892485d54f14323a42105c613029620e46588ad115562bbc1fb81df06e235d4082957911fa242c62a812d0086082c6564cb1996216e4309814b219e11d4adb91b50c2a160c04593f30d224adc9e69459106d32c6309814b0b7220241b495bf2b0e4afc0348cb107ea20dc67d8ecb13ba12742a6840d096a010c22c83f7158a2b2c54d8ac9020a077c33d8e13294e04b2a32c3f7243d33ee95f80692b26519474e944926cd32c66588f5f19f54afe95192f32a614ae6348815f02d246bcae3831c9d97006400d831d14ad32b641b814b0702)) (q (ReplayFast.packedGroup 6 0x161445f85bb018a42bc1368aa90bda1304146831b05ba443458583bb0f3206ec3288aed0c5a0ddc0ef921b114a229c4d0891512f2314439c428da0f616ec23a8585215e17b426081bb1552357c20a88bf05ca0a3413680c5157a19445768b11173e33bc4c192792a16114c5e88b0b06da1a0c3cc81f9103e1d740ef87372706486a2efc6930d2a1a3c9818091135a34c44b843dd8bc218549798313268643e41ee910d0aee177a095c1bb280e04aa2efc6570caa082c0099070824b177c9798475082a4c0c6839227094e049259cc4750b76160c07093030e4646d20edd3030fe904ae039812b03b607e21bad34b12ca0dd40ef8b2b18ae486a16ec68f0fe9076e328907b0b7611d4a5e90a10b0a031432b8655186e30b49818d2127e504ae0fc807308ea161483d85bb215e17b432a812b03b6139400c8d9c83b71e2492b412b80e620cc23a858520f616ec85786570caa44a4095820b00222864438412b80e611d42c280c520f616ec328812b15764c9c67a89d318aa5572095c073106611d445f82dd05ca09b42c2907b0b7642bc2f68657105e076c26081bb02560c6c07287f5185a19e41c38b2b0e46098c109837308ea272c62f89a1298223c6701873c825701cc328907b0b7611d42c28833117e0b7417280c503762e7c677950b05fe0e1c59589d318aa272c62f83730e46098c134821300860cbc5598a99020a04aa45fcc8d117d076e8c48245262501ce0dd80731622357c581867d11e2076c22c8b390be24bcc30b8b170f1a26240168b210f86091411582fb1bd61c0a59cc1db201a11c4233845911e206ec0398b110cae4e3c59c9497108a0a0ea688c4b0f223a6433041db91e206ec0398d5f058a2c0c5888a5d144e18b4a4e8aa9050617c4979861705322c5c59d89e510ce19bc33881d583b60754872428391e2527403981bb1552357ca5e8585018a342414181bb152f2b3c3288ba715d90a0e0dd8b1116161e645908585018a5274a5e8aa921422c0c3af867d1abe2a342e184150626381c58b878d152e26cc3f0854105060ee41d885e50a264aa2141c283051a01ac9a389829c0f06ec6af84150ca22bb4958826d03be0dc490d88a513424eca684c7c3279123c60dd807316222c0c3af867d1abe23c422c8d090be24bcc30b8b170f1a2624406802d164227843e18c2b05f6091435d8703042637ae25182649a1306ec0398b1111e211642338471201a4e3c59c81bb159e525c9c78149157a360455483bd07ee42aa59ccb030cae19549648165130601aca5383bb261e0af458b93e516422ce2478c1bb280e06ec0398b03157a2c443af867d1abe19442b18d09159e23c458b936913c2278c4ed8c2b197637347388deb0f86381a6f5c3c716061d7c33e8aed14ba289c5908b0b16721adc3cc910f1bd6118c1b789229c0f06ec3288aed1abe18b49e4871d048a56fc3818aa908f63dea478c1bb16222b3c181862d2876481c2dd80c528722aa426083bd06ee077c19688ef11e2317c4d2886712261ccc33a87d7086d342603981f90376357c20a8abd0ca22bb49d89207297e16ec06285ed12d22aa43bd837703be207c1dd83011c0e486a039c82f00e52eee0ff8bbb2415341e2f092f31d463a02506c51f241522fe2be85850b7642bca884073a7ee01ca309d5c31a0d01ce32b86550ca218b42b18a0d00e6082c00880132696487c5d08971121e00c43af870f0cfa1fe44e589c913a631744d08cb710ce1ad422c90ef09ee118c491892d0b0a50e4260873b0e663d9413c879d1af6121c2c9436f8cfa184ca7d407383760dbc0398317297a039c238938f02c601ac4228661a9a2002c9714073837621145068657287601cc233938f095a127c0428d09292901ce0dd836f0cc2541432b8a0d03ca19442e1858500e650e2330c707164220fcae1866080e754141b984c1018a0c7c31685631002272c4e489d3134232dc62a886727f25594aae95a10cfa4f54039959b0ebe22fa466c4531ed122fe1b9880113a619f443389c9196e272c62e86b521de13dc46640738cfa268462e95c30fea0cf440f875d0d6a1cec13c86d90ac61fd417f831500c2250421c84f708c6248c45f8d7b00e651ba27bc4f709e219baa37c92d1af6121c01a8598a7ab0c444a0855b015e35dc54f53c98e3a091441f869b0dfd4e5e589867d16093d8eadb8b0c86df28340dd8f63252a572422c8471292e4e3c2c080c102c612b424f84af00d64e5c64193c927c251bc937836f23864f529cbc65103762cac1c393971396272462e8b5b296a575464195d2abab1d7440f82b9057a09aaae9c6b524762c82a5ad44b296957260dd80190caa1614a1c84e50a0a495c422526f8e1e2ada92bcebd103d3d8e5068657037649bc22c8467292e4e3c04285811ec6495c24f8c4b00ba207c9d78b21279149be0dd8585173e066c625881f108933be0338471173d283632b86550ca233bc105801100264d2c5d089710e1e1d7c6d687f91396274c62e8c551ea6116450695050b0a49bc4b24a0d88b2317432b86550026004410589710cfa250c84b876b141a345c50c9207173e019ca8555c78fea570e34c869b010956fe070857f8b7615fa677c1bb108a56fc20a81bb1a42207c98783e307ca11c467780171b8e4a54646823313760b941c3871d04c556fe20a86510376158c3ae878d1896) (q (ReplayFast.packedGroup 6 0x5be14186170bce17a4095828f08e211d422c8073037605bc0328165298a064495f881f0eba1d042d68b21052a2af45818b0b1d5227aa14ac7f91396272462e8b5b052a4bd45748aa515722b2c0828f1a852b52d455b416f80d652c40b7428f88ce01cc9fb938b0d2e1edc5a8918b055e128414a4283837604ac23a807308ce184c590845905060a3c1d38cf30cae195434f80130f7e2122147c1bb00e604ac22c847508ce184c141828f1642195c32a833d0f7e0214a21875d0af21fe44e58c5d184e3d8c97a8ab715922c14a1491c2874f01cc09584670c26195432885bb1b0203141d38737808e258a1d3c12b037601cc22c847508ce184c141828f005a1d741d38579957a2b3c5818b1716164fa472843a796423d7c3fc89cb184e317c7b188bf12150a3e59086570caa511ca718d5f0122345c3b788be850706ec32880730256119c30986570caa0e9c39b88ff105e185c22c847516420a0c2c084af070e11c4233828f00d62d4c40f944305720af401f82608507031493c95372a4a207c3ae8282851f119c23a84590af212bc5908387051e2af45678b031616260ca2183f70eba27ae9cd8c5d1ca10a3e7af87f906e627245ad828f26962594a328b7e851f1fe44e58c5f18ba0dcc7af81e5010a0a3c34f94430eb61d742f281a1077627ac1098cf093d71af41958ab691ff06ec328812b0e6e01cc1d3847508ce184c5908459005a12b43ae9101018a54dca928283850622fe5cc87f88e6f01cc23386130cae195432885bb298a2d4c016882f12c6510c01d46138cae195434b87b7052a48d44f584a10c2518563b7867b1cf914965828c7d161912ae70e8c7a82574fdc09543758116137c74e418d870e098a095c12b00e62d4422a85e9031a541485094bd220a161406284ab06ea555452f808286eb06ec0b58375140912ae044944702dd0636095818c894f0dac8b0433d8cae19546af8d17243e425c4b294e506f6470a095c12b03f1076e3918d7c8257195c32a865100e606ec30b93b1240e16ec1d3943909c2136409581db21422d4ca6841db83b61a4481f819b2149076e0628b2103b60a0e5678aed174e2aa20edc7f913a631541b995a12ab22a641468ab282572dec34b87b70176018403e8295094e184a039c0730256076c14181bb02560cf458881db00e6158c2e1861516161e6429284ab16062c842f886170ebe2c5c39b854711fd18560ed8073067a04ac0dd8acf293a2aa474f8aed108a481c0628ba6867b0cf4039812b03b60a0e0dd847508e22114a4b86170bd2179ca0582828a4b052c850908709564bcc30a8231244e1b5c349802b148d12ae2f484ab2aa90cf60fc81db025601cc30b85e90a4a12ac30b85e70982481c06291052ae652f4292949d28b220dc61b87f50f2e0cf41b9881f0eba1ff44e589d313423154ab2955d0cfa1cca0edc1bb108a076c23a812b00e6185c2f485e7130e5794045806502de37cc0ed80730c2e179c4c3812b2335204e38a868f244d1bce29984530f55076e9fb81da8957564cad841db80e606362f481bb297e2112095c18d025611d485081f90c2e30b4690418d825601cc0c681db03f211c422c81bb16222c0c3af83131906185c2f39505280652eca248987155219848b88533018a2bb402e828d16424b7445241db831a04ac03981f9037652745548b1116061d7c18986170bd20f846909105240e179ca5e828702d6141457680c5098212ac9078a05051a260c29988a500ba26847b28b0a831b07e409581db08e2119c22c8313063e01cc0dd85630c2e17a469085e72a0a500ca5d818d0eba139429b85330cc20dcc8b8805d018a2c8440089cb13a6317462a86f325ea55923bdc41529ed076e0ed81f8850f499490a41db837601cc0958287164252741898c83063e0e242b186170bd20f846909105240e179c0b5818d06e61d743bd82b5018a130440082990762272c4e889d3082a268462a84ab0de65594aae81db1b4607a410e88c511b21e64a9c827b0e710a1e18981bb0fea1a6c34c884503b7185c69085e7297a1414a73412b80e604ac23a93f7050d04ae03981bb0256076c42247378cfa38344c489e3134a2eec5d742878bd22e040b28b9e83b706ec5818abd16221d7c33e8a8d144e185c2f494bf0bce2e04677816508b2119ca01898728922e949878a190a2a45c429983b115da01741b583f516422c2c18086b50f3226144a78b5b09024e4a095d3f7025507563998bad1ec104ae03981bb108a06ec2f38b810bd205945cf94492806261c299805d16420c6464191710a2a52ec143845919de4c3c1b983b1103e1fec1fa875d139627444e48c5d171e2d6c35a93a31602286c5408a51024b52cc57f92010f324522039c1bb0c5a01cc23a812b162204940ea949d1552076c2f892f30c2e08c458b87610e6e4b946fb83bb03be420c40941db88ea42840dd8585297a50e49728723249d07560dd812b024a2b3c6af82c514ba289c039862d157a076c2f892f30c2e0a6458b88bf155243a40ea911a917f11d42dd858301c24b9439bc723244d0f763b089e3134a3d920edc4750b0a06ec83d85bb1552031454b4125837604ac6af807308ea04941ee8313297a076a146c1df06e2486a092c1bb0256357c20a807308ea0a34313831b024a2ce49b3428d837604ac55e8d5f082a2c44039847520f6) (ReplayFast.packedGroup 6 0xa94302842d2bb5258e21c843b12c52a5e1628485125e24d411d885b020e212a523c2350df61d743b18765103e34dc1dd8029200925a603986510256170c31681bb11fe1fe44e58c07139232dc316902321c630d44e988671f9227445c7857912d1283618383050df62d943b18fd492d31fe44e58379180e431c4e48cb70c5a408c871854f226a30d44e988671f92275443289d11ce2317c3518301036625a42a3879d1d7e11f433789eb8fce0a9421686052b9525a63fc89cb06f2272465b90230a9e275443289d310ce2d6c4e88e7118be301c18081b30a8e1e7475f87e7084e0d7a0d9c0fb21c6153c89a8c35058a44a418081b3090e10e48778963810a15c40b6831b167906ce497893510b640740d98063201123fe039862d0ff2274c4338fc9139232dc4e88b8f1396309c20a86510b86283c5228ad515b6527c3cc8b671bfa120c5709149074e23fc485cb950b2923fe3fc89d1171e1e648a4837913a6219c73889cb1342317c3f788ff079e442c15948ff8f320de447f87e3232e3d9417c85491b4d23fe3ae87630eca207c69b83bb005235ea37dc7e30e6a0bcc94841bb858a2c8441f87f913a6219c7e489d1171e39c44e58c5d13924ebc0dd8ab1157628f45038e0329262abc55c8ab715664b9c3749011229249ec17c89af2a0506ee3fc89d310ce3f244e48cb713a22e3c4e58c5f180e31749d781bb15ba288c52c8aeb16022c2456695b3218e0de41de83030df60aca0ddc7f913a6219c7e489c916b627445c78e71275e06ec47f8ae72ac22b2247fc7f91396317c6038c5d139236b469f88ff14922b142b5830306f23fea47fccb70a9e44d481195af02162a0a41fc2c50e6f1fe44e988671f92272465b89d1171e39c44e58c5d275e1cdc5588abb147a281c701949315722adc55992e70dd240448a4912d24f6120c81182f91c6626bc69b810916c91cde3fc89d310ce3f244e48cb71396301c62e873715ba288c52c8aeb16022c24863854f21c6408cac084831f4a120469b9183021245f45b247378ff2274c4338fc9139232dc5ad89d1171e39c40dd84ad14362b9c57f90e3204615e65b384832b0912b63fc89d310ce27445c789cb18ba1d7c69f876b0ed24a3422f837515d256ac6fe8c9524f6151c69b892d09090dd66d682190ff2272c62e875f251a1da43b58d3f0712272465b89a1180e153c89a90e3204615ac8638a831a6e042446c8937207609ec3ce84a08377291456a8ad915b60de4942879926c104ae03986510c5a1f0c09581bb16222af45678adf06060dd41f68b0286eb2bb42a787c30cfa0b9639b894c837704ac3e180730ca20fb43e181bb24de1c1c3878ad915ce2b2467a854f048a27248ed94fa840f19f4a7d41bb8c5a1fe44e587c30376081c55d8ab71f6219f47af8940840f1fe44e48cb71396317438e82450dfe1c0c33c847b21c62b1418194fb06f20ef49d18569056506ee3fc89d510ca274c43389cb18ba0b145078a4515ba2ac456c8ac3095a1dac1bc89f70ce233ec337412b8c5a105442283a7040e0b945888b030ebe01cc56f8abd151a297451384150f861c749e4824502da0c6c64692c9221a09b44dd89bd09820eec09581bb06d22aa484781df122a25e44d18675086e1f5c39c42078cae195438a8207107e0c6c16e42e5882a1f0c03986510cae195431683750e0e49bc103883f191a0b94381847b0e1e2b64573914519e90dd6039862d0ca21fe44e988671f92272465b87c306ea12b42bc888395d621262a785930e6f11ec309c71d247515e6039862d0ca212b430487f9139232dc4e58c5d082a1f0c32b86550e3a081c41f80a3191a0b94381847b0af2438c9d145798aca164c2bc44ad8ff2272465b89cb18ba1f0c5078a4515aa2b745588ad906f219f494294cf1b5a0864877846327923e04491437580e618b432887f913a6219c4e48cb71396268420a87c3108a0e9c32b86550e3a081c41f8c8d259209b4a7e82e5098219e4381847b095a19bc1ba90e315d515e65248ab315ce2a0c6d644ad93a6219c4e589a115ba0dd433744a18e72283477a43a796e617844b443758e761f3c39e433d839220da178c089011a4e2c34b82ae852b04b453442838de617ba104c417106d07e62dd9164837709140c6c04704c905be02390d08257098c4de82f080e704ac238816f031a01cc0dd81f9002e185c9cc8282831b04ac0b7807308ce11c40c681f8837705bc095847100e606ec32b8209108a0a0e073861729a2002c94a81e518fe2d4a104c6570caa05bc095847108ce11d422c80730376184c590818d28be01cc095846702de297c042418d8c2e534452f924882df07e40c6816f002e04ac23a845900e606ec30b85e92732220c94a93b7018202e45bd91010b5a12bc104418d83762114039865502de195c00887bf288e19443168017025606ec30b9295031a0a0c7af84751642185c22c837327ba0a544e5875d18be207c01683bb04120cf4257832d018a440219ec9d510ca274c433946715310a3e6488a9a84132c841c3820905072af45678aed15520fdcad24209852a1d7440f92e905bd063634b8b7b0176440424f84ad0df905be039828302de38941ba416f83f206ec0958283051e11c423380730c2e17a40b7816b02be020c0e1814b00d62d4c34f881f05720af43fa8209031a052c2dd85a50e6d))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x274c43389c9196e2744738854f063e51cc93d89690a8e1e743f382f3045e1c8c1bf8ca492d3153c3fc89c9196e1654085810d1b7244d48718b3f1caa224c5ee80d9090e43bc66e4963836601cc3168adb0f32220c24184810ff229d450789d113922e3c5ad8cb716ce242c53a8a0f11ff156c3f783732ac64e4a441d12d26350cde32881b300e618b459087f9139627444e98c5d1ce22e3c4338fc9066e2ba45098ad515d656ac57393a324f637f464a90110ebe117c2a387e3090a0be49ac433780e618b40d98b210ff2274c4338fc9139232dc4e88b8f1396301c9d7812b063e0b142f1854f186a438c8119135066e2c24580927b17c23e943ecc481021a042c9d28a7b0ee6085c6d14139842604e219bc1b3164201cc3fc89c9196e18b4095831f0bc6408c87189cb180e30d42a789d310ce3f244e88b8f275e0cdc57f83a797c2120484c433783662c8403987f9139232dc316812b063e178c81190e308f6272c6038c350a9e274c4338fc913a22e3c62e93af1b5a34fc109845908be0e9c19b813b82762b2a1d3c1b3025604e4422413b97c2426209cc4150626195403983e118720e9c4fc8dc7068e207c0b280f3027604e428584b68bc71fe44e88b8f1ce2272c62e8add15b62b643af8dad1a7e1e645b3911d0fc626bc49582f921b106ce09581b30cae195447f41b380e6178c328812b03662b3c5888b030cfa2b7c57687c30c5a0b962a7830905c9178e09581b30ca2195c32a85e30fb21c3c47f8ae68fb31f642a787070cae1954316870f11fe1f0c56482450c261bfc23d867928d11f6632b865500e61c3c47f8ad88bc71f0c03986510c5a1fe44e48cb70bc6220c56e45e3825606cc3e186510ff227245ad85e312c62b144b4868f0fb125a652487f913aa21944e48b5b13960c7c573902f0ebe36b462e837306120fdc4a0835f1ab226bc8f74963825606cc2f1862d0ff2272465b90e308f623363e186128bc701cc31686510ff227245ad8ad51586178c4668ad891ff1a3c38a9491091a4e22466c68f00e62b0c3e187d98fea0fdc17f837306be1ece11a91888bc7291450787f913a6219c4e48cb716b6272c62e86d90ebe34fc27b90ef08c6248c4958447125a272465b89cb134216542cc8d7b090e09e43ce851f0e71111e1b9830907ee042c1af89af001106ce20a8313108a30e40b695c6825701cc328862d025606cc5138a5d16222af45768b0b029a2b7c2a78683088e1c242f187610c0e527c77f8f4916c227841838305197643bc7e045e396162c84383865100e6053420a8adf15da2af458b83a70bc6011c3d88aa88bc71944039814d225219542f184690d263a342858c2d0972059446685ec8bc71944039814d1ed2260c0b692c928f2178a223c41507122c2c3cc868300e62b7c316865115da4a042a78a8d14ba289c16285c31d2a12043598c0713421284351882f088e16544ae89611ce22e3c7188b67046a2834362c4810906153c1b59187047648cc4918a7b26da40ca223c6a3180e1e642a786831d2a12042418a8d14ba289c1628301172a04340858b6714f62cfc4cc899b1b9a24944338e31136a4db42238d8904e24022359c7990a9e1a0c74a848109062a3451389591326426481144a196061d7c5858799151a289c62e89a10f661dac3b4800300ae21ec49f88e104f61282223c483180e4a04919810b14f62cfc0fe821520122da4279866e8367170c039862d0ca204ac0dd81b30d66111c5748aeb158a2acc341837921162bbc3919240888f01cc328812b03661acc2e1862d03761a8c2a78447164a1c3450f8a551612546c56583bd19ea0c0c4e589d51282317c43286890d16461419680cf16ca231410f83f700c5111e0d9812b00e61944359854f0c5a1fe44e589d11392274c6038903171e32dc4338c3521c6408c89a8fc9088e2aec7018ab922924f142418b94888f2d6c863844716122b342bcc4830902485a223c62d196e408c2e185790a9e546c56583bd060653ec15984470d16033c42788b3211a0fdca9846b395aa2ac459186b3158506ce2e180730c5a194409581bb082a1b143838b23164a1c3450f8a8515d22954584951b19ea153c94089cb13a227244e989d5180e309c62f8e7116b632dc433886525ae438c8118b0d01f60e9c89481b30602258c2a3879d1d7e19bc302810b0fb2018c1af8c6f1a6e10b40148b648fb310942138d4d0fca084c3ae94230dad1b160398651025618b43fc89d11392274c5c78cb710ce3f243ec8ab11576281c7018ab91566452489693c509061b123ecc0730c5a19443fc89d310ce3f244e48cb716b6272c09582c50fb22b745118a5915d62c24871902306f223fc3f686e306be48cc085957e91ff1944575807315ba0c0450847d980e618b432887f913a6219c7e48c5513a22e3c73889cb1342317c6138c07189210542e1812b03761a8c16288ff12d22ba45098a492b561a0c5b38dfd06f249eca4f823515de0e9c4179129148e2a5c6c88a9f167228343ec85470cde27ac33a4b3988f61fe44e58c07082a10e44b18085017a378c05f94790776459c7618723008e372410982de8fb312144978935124a216c9b681d70ada19d480487d91bc92a5e3fc89cb18be26844e88e710d060de44e988670c5a49ec1d38a47225208d460386a301f6258c5068a970a8e08ec33786750fce) (ReplayFast.packedGroup 6 0x82c4e589c90c7618dc5ad8b3f06c24174a1a420b86e60c245228a0f0d461c3c59889cb13922d6c1b0820b066e11ec2c7925127422502105c75d0ebe40c456e412b80e618b432886550cae04ac731820b2696016400880130076153c02085e5003a49444b887d91a2e537c7068b6113ca1164433871916a11f6641c85e58cae1954095801304160044328934b00e618b46af85e51672345ca6f80730fb2398a5a8cff909711f660488013002201044a1890f0062153c01d837316563e8c4e589d11392274c6038b8f196e219c680902321c6420493d866f203a116487784f70906150425c87070fb23f0423282391fed2ce60958d5f0bca195432b80910416195c32a801100261c340398e63165227445c78943121e19449a5862d139232dc811810b21c6120c240810d16862d9c4b889d310ce2d6c018927b242e487c3ec8ba10d221dfca79881f261e20bcacc47d98216120c240810d16862ca44e88b8f1396301c386854f0cf63e943ec87a52569179609586570caa20bc38e92f6825704ac2f28073003a2a5e34b871b2a1128365948aca92c72ca44e48cb721c612042a789d1171e1c345f090230fb2258a4dbc54f139627244a08cb70d0e438c5cb90228bcb17944224969952e2b522f2c12b141a2ce44b486790fe61a44590869f0d3a0214039862d0ca20b140959447029a1fe44e48cb713a6219c7e48b3d13aa21945ad89d1171e39c44e5890318be301c62e80a316a200e42f28ae914262b9c93d837307ee0c241b08eb104761b948088ba5287e2e6421d877316bd179601c80730c5a1944162812b288e05347e48b3d01461efc2a78c35204603ec93d8b9f136e15e4316947307ee0c2406f80c3029217940b18b53103e1d5c1dd826d07252e7e81180391ebe0dcc2bc8ab907ee04344478eb096a301cc3168651058a04aca23814d0ff2272465b89d310ce3f2459e89d510ca2d6c4e88b8f1396317c62e90e315d2284c5248ae706e60fdc18483611d621b9c93d823b174a2e7a4b4c12b288e19440398a0d029a25a43838b210efe49cc3d79457164a084c5b987f5214a0bfc1dd8373183125a65068b3916a200e4039862d0ca20b140959447029a1fe44e48cb713a6219c7e48b3d13aa21945ad89d1171e272c62f8c5d0f7e25a45748a1324f60dcc1fb83091f1e0d8411d86e3174a2acc7ba89b715ce567c3ae8b98974b0c241b98a13077a353419689f72482029466b872315cd25a601c80730c5a1944162812b288e05343fc89c9196e274c4338fc9167a2d6c4e58c07186a15e43fc89d310ce18b493d89c9196e408c4e58c07186a27544328b5b18be1efc162837307ee0c247c7810b021a223c55c89b72b3e1d744b485470a4e465a447c039077a018c014888f20712d46039862d0ca20b140959447029a1fe44e48cb713a6219c7e48b3d13aa21945ad89d1171e272c62f8c5d21c62ba45098a4906e60fdc1848f8f06c249ec11d8b5115663dd4573867b0dce2e7e5cc89b70ffd2e665e38e511ab213dc9354b5186120fdc1b983bd1a9a0cb44fb8063014a40e442387a30dcd2cf69df8a0b15962b142c9859506e6042c0868a7b0d0e0c2c9804b398256511c3288073141a0534162862d15aa2b6c54bcb2314222b0a523c7230f5d28465228a75141e0fdc1b98309100227245ad8cb71f1e0d8411d810b021a29ec89685930f46156490b4a0d8256111e34b871d2a110fc611a931c866f272465b85930ab21fac2cc89d310ce2d6c4e58c5d0d6a111c27b81b39256118a09ccfc3158504ae039862d025618ac0d98651003a04e4a648337141a3db43e183812792184c41c831708f60fc464180c3018a54dca518a11153e35a41fb837103c25522508c54f28d1283654d81df10724aca19bd52f158504e619b8139158506ce039801d0f8606ca19bc3370c5a1f0c122887329123d7c33c861308f60fdc99694f8866f2abc562862d2a96522454d41b38e261a3c621413987ee5224af0412b8ca201cc09581b3066e053420a8139074e2c8209cc1b30ca201cc19b814d082a04ac09c83a786261fd450692e4827318b458580730ca22bb456f854f16221e643418e9508f605343598c2718ba2c0c3af8d711ca21adc58b845902710cde32881b3025601cc3168337074e2ba456a8aeb2b562ca438689cb13a2274c6138b8f10ce2d9c6fe927b046a2844419882f0df72ba459489d310ce27445c78e7113962684603870d15d61a0c5248a7914261a8c76e822f054a1c8c79b86fb08b213dc21d86d31f82028c98146fb8ada17c440f875d0df52846a288e0d15dd0a962aa855320ae213c49784850a8e19bc152860510ed0e9e19b8651036604ac039862d074e2c8c2a787070e1a27ae11783730ffa272465b8d6728e50e9e09583370d4606cc18f8073058a18b41d38add0ff229645448b090a9e27244e98cb710ce1654871927b090612044b1c7f913a6219c4e48cb71b7204340858b3f1126249406c8cdd09ee11921d3c3370ca206cc09582c50c5a258c3fc89d310ce3f241d3868313d50e9e32881b312c618b43fc89d310ce3f2419b812b058a0e9a081c4810f32153c3fc89c9196e44d44e58c07186a2744738894106220c3c5b28a7b1122248c08180d926da3372506c16d187221121d3c7f9139232dc871854f0b2a272c6038c3513a22e3c1d389eb8ff2)) (q (ReplayFast.packedGroup 6 0x452489b8b970b2a49ec081413b80e6162410582050a9e053459489c9196e44d44e58c07186a27445c78e710e1a1a8c1628a71159a1a0c3cc8be122922e5c09d85948af3153c1628a1f14aa2c2456583730ffa12ce4e48b5b13960dcc1fb83091d620d844a0810b0d121a2c37b41bb80e6162410584a1029a2c843fc89d510ca274c43389d11ce206ec04c8095012e44dc53887e90cee0dcc1fb93788377170c16280730b12082c10284a10256052c0a68b2103761c9c2bc85270a9e1fe44e48cb7226a272c6038c3516b6274c259863b0c6e216c72a893f111e1f6631b83f7242e00143ec488f980e30d42a78589159219ec7d283732b3a0034359c30b151e29ec22f88b689670b140398589041608140a6854f0ff2272465b91351396301c61a8b5b0965149e2a787f9139232dc89a89d510ca2d6c4e88e711396301c5428acb15fe3e941b983f7061235d47588361154a08d4086810b0fb2164c32a85470a4e1f9c179804706fe09a232acc3516a22cfa2bcc7f91396301c61a89d510ca274c43389c9196e2d6c62f82330af2195404a8a6d1a8e29c232ac6370c760dcc7af854f0ff2272465b91351396301c61a8589167e567432a86b3156d19563fc89d510ca27245ad89d11ce2272c62f901b1a7a4bf481c823b1d6115e62a791350b123f24259c5930af22cf2119c3731ebe153c5428acb15720fdc7589233077a406c60f87d9111e164a0ddc20b275e01cc2c482050a9e12840a68b210ff2272465b913513a22e3c4e58c07058a170c32a8be104662a245668b011f4a06ec259863b167e272c6038c3506e61ace1fb8b9889670c7c544854f139232dc89a89cb180e30d44e98867058a49ec4b141bb8a9e162459087f913a22e3c9d789c9196e2f8489a89cb180e30d462e82c5183206ea119c2050a9e01cc2c4820b0942053459087f913a22e3c9d789c9196e170c32a8be1226a272c6038c351ce20b143cc91370d660c7c5cf863b00f6216c465893f04662b24259875f2ab52e7e3fc89d11ce21e6489b8b8f1bfa2d9c4e58c07186a272465b8b5b05c91ace2c48b210ff227447388799226e2e3c2a793af139232dc5f091351396301c61a82c5037618ec42d8b3f127e08cc564956d155d19562a787f913962b2c1848ee48943081410582c50256170ca23865516220a1c55e8b9f16161e645468a5d144e0e242a78b2116061d7c250863b0c6e2cfcab689b320221f843f182f91c66303cad78c11134d12865908b0b0d061e641c4854f1d2a1284359428786260f8414344a1980e2c84ad784a0972f18ec42d8b3f12564db47b88e9a8cab10540958b97040a1054a23854f041601cc16285c316424ebc3fc89cb13a2272462e8c07171e32dc61a913517761e5c17492b10caa20fc5f085911833153c5448b01157618ecad48b3e8b234ebc3fc89d1171e272c62e8c07186a153c4e48cb7226a20fc37486e717c218ec1b9854f0ff2272465b913513a239c489b807b167e395446587f913a239c489b8591171e45242a789c9196e44d44e58c07186a2d6c76e8a8f17a21b1455b4bd18ff2275443289d11ce2272c6038c5d1b5a56a497e821c907f2a145848aff0ed220fa5ddc415174f04ac41b483f96122bfc55c863b0c6e1dac8638b6a8cab162441f420580e62e9c105812b0296195431b8adf164608145dd8073158649cc3d78ab104260ef47614bbb80e62b7c5918ac315b6291453a8a0f15ba1e642c5c373100227444e48b8f16b6452490b42338f321fe44e589d113422e3c6fe91490b1635444a0827929ad08160398adf04162c8c5d38ac30256052c32a863714ea0b145228adb141e1624044808d0ff2220c4e487bf16b657c41b9921706123ac421c8235093a011c5d6883705c20b9c67493df04ca1d6c1bf8787040a08ca5d6c4ff26ed2e9e1628073041604aca238b9f11050a1e143877b16e52e7e20a8b97aa1e0ba4646890ba60622fe391942491072b6c56e879915be2c8c5228a7515b21fe42f1875f13a2272445f8e71171e2d6c9b046558caa082c0398adb15be162416289688cab082c0398adb15be2c8ca238add0f32220c53a8a0f15be1fe44e889c9171e2d6c65b8b6705cb120424188ff1215082e04687c30256467c175808924b2111c8c4820b0a9e0b9c1fa82c505ca18ec31b8b97144e29745468acf16062cfc1848d090146417432a958f0f564f340b188c31282078c4a5891111ee3e945a88d7506d23bcc5544b998a9e272c4ea8c0710ca3e945a84b978f860bac8c483f5058a170c68480a30fb12d4643e88488fb318dc31d854f06e61ff44e589c913aa301c4818b5b196e219461a913510fa535443c8b3f10fe22d40ab87d906123e3c1c98d75167234da1c9c3bf085e0a6c1c94b3990f2225c3fe89cb18be301c02a86051f46417c06c81eb1a792126a6a8e3316d20efc21747d98ffa275443289d11ce2272c6038ac90e1e3e9482e8b6925fa1dcc6d14657877e2da2223c0190d32179438242e5841604ac8cf82eb0f8649648c48657159e111c23d925127420b92223d19f24b22b3c18487c305d64624581854f0fb2111c58847d98cfa253232bc7c306e61ff44e48cb71091195634b87550ca34abc40c945a8bcb114c74e420b8256467c17382eb07ea1f0c92c8073058a2b7c5078a75148a2b0c18483731a12028c8c48ad90ffa) (ReplayFast.packedGroup 6 0x37f4554899313360dc48248c5d1c620d7c11d8fb6858b006437b42878112023459e418b80e604ec56f812b050e2af40818415106e0b8c174944715da0234715836b06020b144a888a911de40640c5925900e62b7c585944716221e640468e2b151a2974513808916062c843af91cb0dee4ab455487ab010a11ec2da8149294e37f44a785a50776266c07d8d4d23ca2a0a162c12b24b204ec0818415106e0b8c1748b0b288e2bb40468e2b171e242c0c5d1290852260a09dc8450ad204ac2bc818b0f7e0f140a5813b16420b1470a83f505d60b8447585e50ca21d149ef84d90256052c1b987f913922d6c5064b9f80165344a6e8b7297330dcc506c30906c203ec5f882690b4923ae09587bf1c2a0b8417583f502961a7c3fa82ff04060dcc3fd89c916b60d8407d8bf1175216922b4c12b0af2062c3df83c5029604ec59082c51c2a0bac1708bff00e62b2c5648a0d06e619ec4e98c550ad2179432887f30e8a4f7c27f84d907de23ac5f880fb017a27ec08985e92b5a20745b98b5184560d32475c14b04d2169425f80fb0226010c6a18a9a84d316d4254826904ca0e1c1158b7329a115a65648089011a1a7ca21875d1b461fd452f82132662098c0238386894b01cc0a58adb15862b64184837327ba272c4e48c5d16b60d8407d8bf10b4a16d425284a904d209941c3821304562dcc6f342c5825615e40c581030f7e01cc1e2814b02762c8456a8ac515ce2ba43fc89cb18ba317c4e88b8f13aa21941b983f7061227245ad836106be0b142f28569254219443a293df116f0fbc27f8bad20c212d23a2c74521ad19463df883705ce19449eb45e5811250cc04242c587ee19ec1b98a4914f2284c1628089011a1a7c98f9443255e1d740ba8e511b4611846ac8ba52aea21da2b4c089011a179424e43c58256062c38e82f0831715e41e2812b16a2052c044808d00e6062c56e8acd16120dcc1848b2907ee27244ea8b5b10ca0d7c1b0823501f62fc42d285e50f5616d42548aa71c42412421a8abb05e6099411782231be602120c5cb2b0af20f140958b5103162c843868acb07ee23aa0c5c9d1171e272c4d0812b011a052c044818b0ad22e644758dfd08f633f45f884c1130e22da475c9c916b6272c4818089011a0c241b9836101f62fc42f287ab02924f34a98839727120eec3f988ea8bcb00642f24b9993a22e3c5658dfd06e611ec5cc8bf105fe563c07b87f48ad327445c783f5106e0fdc2b448b7ab1e03dc6758f648ad3052c044808d116e2b2a0c5c9d1171e04ac0468b9f02960b1404485c3275e2eec60c8e1507ea0bac170818b1bfa11ec5f885a32b1e046409a813704d1062e4ea886513922d6c4e58c5d143e2a1452a8aff181e0c241b9800d1b5a4a143b4879d12820d7c6ac81eb08be15a42b29005109e34dc97581dd0782062a60cc12b011a2e7c5dd93af13a22e3c0a580890b861e5c1fb8c0f116f37f423d8bf10b46563c45b8118981f27245ad89cb1342317450f8a5515fe0c241b9800d1b5a3254942876912a60d7c0f5854708be3e825ddc9d1171e02240468acb1bfa11ec5f8958f25592e7e0398adb15860fdc591830906e620045ccc9d113922e3c5ad8dfd06c211ec6b24b51878a15e4044808d02562cf68cf87c305d6111c4b1ce790dbf124c5f843c58af2040c0958ac50dbe052c1e246fb8d0649021e2cae915d61c340398ad5165227445c78b67046a37f44ea886513a6219c62a8e711396268462e86832b56292450985c306123b74006894120ae154c497884f12760f141fb837324822acc11782a505e60b8c170818129861bea152ca131492415c4978a7904c609941bf8043153e419ca6182a4878b2ba438695ab15ce566c64a851707891b7e5628aeb00e62b545248a7914260224046919f0f860fd4175844706e60c248c487fd205e2b9c4e589c913aa1c3c3af8dad250a31744818b5b10ca3564230845f1f1e1eac4d78149271a0e5c1e08d368af3211436f812b082a511c04683730ffa27445c785791c2a38ac17482e3121644a40428429907e0f8c3c584289217105470a8797011a04aca238e2b24b202249d78b210dce11ec95648b7826a04dc642457982560a1c1b985790206496436f87fd1396317c20a9447058a170c53c8a4915d62accad583012032543c1748c8d095a242c57344ad8e1a1ff44e58c5d0ebe3254a9984ad0cce40da36fc57902560a1c92c8415288e040c5748ab92a3638543fe8797139627444e48c5d18be39c45ad808d1c562c2416280890602406436f91290dee021241fcb731fe91bde24592ac8dbf0c0452a8a85143e2c8457f8dad1a7e1dac64a9011150634dc2a3930721c915e6039812b050e4964a238103011a2b5456d8add27822ac45918e2b0f324bc44e88b8f0dce11ec04492ac894318dc38686850d0e212c0858dbd0dbe2e5a105cb9705c9081631d91f08207040c42241bb8a9e1fe44e48cb7226a272c6038c3518ba2a145848aff157220fc1ba4103841604ac250814b0376040c09dc089011a1efc348877f1e6a515c9a6946d1b75040e039858904160814250814d03761a8c095814b058a15e4594870d1396317c09d81030dee084c11795b28def0814046812b20a611644c38f0b1d35040e2a78b29139232dc89a89cb180e30d44e9886713a22e3c738870d0d061e6498c8dfd17c2))) (q (q (ReplayFast.packedGroup 6 0x2ae46fe914916ce08f410545798ffa272c60389d510ca27447388515139232dc5ad8c5f10fa44dc61a854f040a0c0493f842900c61d8c5b48e3300ae2cfc3f3843518de24ac11b866b29d643bc9b64569a26e30d42a78205088e1824ad78dab15720334279d14916862d9a223d137186a153c10283ff167e10a43b18fd0885344dc61a87e30fc213cc71943758256040c09d83730ffa272c60389d11ce22e3c4e48b5b196e049435181bb055e0b6428a8c3513aa21944e9886718be1e5c3cc879f1c062a141809233218e2cfc72a88d306ea20dc1fa927f00c608fc80490e5005219dc21687e887df4a6c0b28c2c86eb1ca498042d9986a153c3e482090026004400a8091212e250c18087990d0637f48a48b6717c208f41ba41bb80e6283c53a8adb15622c8c3cc8dfd22922d9c91984831686028c81488be824b01cc1b987fd13a22e3c09d8b2107de01cc1b987fd139232dc15785c319ce2d6c4e88b8f1ce2272c6038c5d1016040c09584290a2a04940dd913705b22bfca598ab71bfa45245b383ff06eb2e5436242d986e61ff44e88e710ebe1f8c17b85910e6d06ee16c8799037504963fe89d510ca27245ad89d1171e535409282e18ffa275443294d51396301c43e8c5d071236b43b482e11ab201d431d8375203d10a63e482090a9e2e840489097040a1dac3cc90c705e10fbe5908adb15b2220c3cc83c5847a4ad2177c18110910abe01c803514122922143d4d506060ef44fb8dcb29de53ec15980a705ee1a243458b4082c721fc5b2810b245d04ee09d81630256040c8cd82870d1e0044009871505dd0a1e157868f0e2e386c8c782870bd10abe34787171c3617a40af8c2d24ae54a2143c15f1859058e039813b0256466c36c81030b86058c5138a5d151a281456f8aed16222c0c56781a30a9e0c2433e875f07ee1fc447388e51c62304448e89a31aea3e9455482af06d20a1c023871d0f2e4cfc39a8733046a09dc13c84c106ce042c859876d0be2438c6548d88855f0c242a788e51346239c48e8c110fe2219471883f706c20dbc08587350e6609dc13c876d0caa081e31b90e282c701cc09d810302c6081c1578acd06e60fdc18487fd13922d6c1af8e8f046a011c38e837f267d0dbe18483f70a9e3c9c6c68654866f1c3c93142af86e6040c095919b055e068c0b1831f0db2170c3fe89cb13922754603890316b621941b78797078a2b9c5648a511436512c19b43c58ffa274473889cb13421c3c3af8dad250a325489b82e90fc6151c15082f71caa216c464893f043a482c0f6873886df040c095919b05c60aba19bc54f10fa0c241b0835f09664c040858277046e1a24826839a85c704ac14342e18ffa27544328dad1ab2272c62e870f0ebe4a343b494d5139232dc4e88e71180e153c43e82f116d21e7c6c68b3e855f4d2c00880150026487c5d0830906e61ff42a7910712e1081e5078a4515aa2b0c56e83f715b20c241b9870f166219f43af89c911862d6c1b0858d0b1e0cda0b1c0730256466c36c810306e61ff44e4816305c21e5c10381a3055e1c7417142af86e63d7c4e58c5f28d627245ad89d11ce22acc5579493157628f4937854f055d0b8e1b98f5f0ffa272c62f946b13aa21944e48b5b13a239c462e901905c6018c1b78acd1d1e56cca778f8f008e084c17986c286df275443283c50e1e2b9c5648a5106dd0f164ea886513a239c417482f115ce2b241b7c54f29de0bdc25942f18ebe325475287e285c7512c38782e905c60bae1fb8acc85d300e401a8dbd14910b8e3af8c950ed61f8c16590e4840f4d2c00880150026487c5d090970a9e081c4b842e1820604ac41b828708310abe90e84b2850f1c748fd416386e63d7c3fe89cb18be51ac4e48b5b148a2b545618add07ee2b645588d7514520d843878dad077a0dbc0858fdb056504ee0818163082e04ec41893128277058c20b8103050e1f04008813a850f058c20b8103025601cc38e92f705da12447a788b71931062e4fc8347018a0dfc1468a9c82c704ac0b1868f117d058e09588370f8238ac0398103027605ac2f786f30e3a22da09dc7c10f2e28145dc801500262e84709837312e21d7c942870f232e11642a088748207040c095813b00e62d1c00e413b825601cc081801d02761c64178413b811a01cc081801d0f8604ac8cf82eb011218ac223918910724f8417083f50f56052438c82af0e0619e423d813b0e3232248a194a12af104ee9df8ac515a251f477e8f551ebe2784a648cbb1aaa2a6a081c845020604ec57681630f7e38540c586910efe4f5a0c5c10302762bb40b187bf1c2a0b9c170812b03162b3c1fb807315be02241438cfd0b464ab426c85b50ca22aa43a29049173e2af2143c12b0276040c576818b159e0c241fb8163050e052c03982e30b4a03ec41e84ff07de12fc02180471552077c1b88d6285c7062c095813b02062bb456783f702c60a1c0a587bf1c2a2ffc17382e105d601cc56f85b51552412455e8a5f130619443a2875709b209a2143c7bf1c2a0bac249925082c704ec0c58acf07ee04ac0818aed00e62b7c044808d050e0b8c0a582c51cf21eac5f885a5093e16d45549049157a4e249728163185a2e0a171d19f0f860bac8c44287959e2c441fb830900e62b7c52e8089011a2c0c33e828716162c843cc82c51cf22fc42d2847b0b6a) (ReplayFast.packedGroup 6 0xc041058955199a23cc80c82870e0e2c843d88aa9008e0dd41fa927f2726018c11e90e5167e40245b4876308b6130c45d4375906e14dc29d853107de12e45b98e1b13fe0a960b692b6850f1e640c5825b21ca2cfc3f0876316d1082e2a782050a2a04acad7820b0e0e2c842b483f524fe161c11e823b0216414417c83cd085d082e2a795af060208143cc8447050d081e28a8073029a2c2c5768c5d180e081c55e831307c20a944ae896119762e3c456886512f2082c170cb21045e27e41a380c506fe0a34554420b871201cc56f8a5d144e202c105825b0c76075c200927b06e90a9655e83e1062601cc56f854f161608141058b21045e27e41a380c506fe2aa4acb8105051a30e42cb88a307ea1b74aa8420b957a1e640398adf151a297451382a511f639c45c7818b04b6452472a8b3f124e4024105936d1b110b66117837f068d0a9655e838900e62b7c5468a5d144e202c1058b03074e0fd415281750c1230b46d58d21018a2dcc11889f8854b1e64143830d061613cc4cd8dcd10ca26d40c5842920a21d8c17b8255085d0a1e3cc939306be00140039149047a41446e689b50315082e1f083130f321a0c5468a5d144e1d7c35b821313f20d1c062837f1b562aa430481df275226d4214420780e62c2c5768adf060255da0c6c7c904122812092c13b00e6049456e8aeb06e62c243fe89c9196e06340ddc483040d06360398add0ffa27245ad89d1171e2c2438685c3031a3b748a481bb047a0ffc40b41bb8a9e272465b820513a239c44e989cb16122a2452c8a23167e395449c884b151e06ec00689b70d4612820c6c07315ba153c3fe89c9196e08144e58b090e1a2a2452c8a2302561e5c3d28b3f1caa224c0c6883707ea0b8437286e10b2e0d644a041bb980e153c5848a8914b2288c9d78b01128200347d286b2831b1ff44e88e711396301c62e870d0a9e0c04ad49301094226da092c13b00e604ac2e18125029606345098a4915aa2b14ad58ae90df60c241b9870d16521a0c55992ed139627444e9855318ba39c45c78c5510ce3b746fe8b671f6e415c11a8ae7125e08bc15282f30fce151c242418d831a153c0dd870d143e295456583f706120dcc98087fd0d121a2c4e589c913aa12cc603890316b6219403a827722d621f41cd810b1f6a055a0ddc2e903761fe44e88e710f3244dc2a78683139232dc5c78be122922d9c4e58c07186a081411e8b95167e408c4638b970ebe36b4ab6955a83771fe44e58c07186a275443289c913a239c448182e90a9e2b2c25983f706120dcc03c879f05ee1f6c1438ee50fce19ac4f58ab8831b283c53a8a4515b62b0c59187990b1601e431b8a10824b04ec0398103025604945098a7914922b54ad58ae906e61c3459489cb13a2274c62e8e71171e31545b38235047a062c0dd8515031a2acc18983e1041608bc4fc8347018a0dfc54f81df0252040459f92ff20123e8a105c70d1bfa2b9c9d1875f1b5a117caad84851266232a0c6d5ab15d21c340398ad516522744738818b171e3b744e58c5f06e6292453c8a13020604ac2e18301203212b481c818d15cd06ee3e482092695063659489d510ca274c43389c916b60dcc0d181d70802353c9a5941905e604040da8a9f0ce217c4391818d17020894258418b85f21d943f141258276049418983e103162c8438683730ffa08bc4e989f9068e3154062837f051a2a920c5c125027601cc10583731002274c62a818b05d20dcc0398ce7100227445c789c9196e274c62a818b0a9e2d6c73882d90d062f840dd4375a16210d417c901e85b30dcc0398ce71002272c4e889c9196e274c62a818b0a9e27544328e71180e0c7c1c4880b020604ac54282d9040a14541ba857910fa10a43b1876504aa38cc217457987c20c4c1fa8447187205d40b6822f274d0dd62a78801139232dc1028a8516b601cc67383e106260c7c09587970f3e2cfc72a889311a620dc1fa82e1047e08bc185834716fe0dfc55242e19002272c60389d510ca21f42a789c9196e08145ad89d11ce20d7c1b2830d151e041406c8fa319ba17c430290ef0ffe38cc33387e883170f84189822f0315082e092831f027601cc2f182e900e60c7c2f1820b0a2a0dcc3fc89cb180e30d44e48cb716b627445c78e7105c206ee3cc913716ce45246fe854f040a3b7411e82e5167e06ec5cb42e18ff2272c6038c350b860f84189880b15fe36b4170821307ea27e461c818f02da4e9a105c7f91396301c61a89c9196e2d6c4e88b8f1ce2153c2e193af1016040c09587c905b208243cc8dfd16ce2f845d0913705ca0dcc76e823d05c242240ddc8c717a1049609d837302561ff44e88b8f13922d6c09281bb196e0abc4e58c07186a153c35189d510ca39c44d08c5f0206170c10587070e1a2c94863820506020b6428a83750ad20fd493f80630af20bdc00f82cf18de0eec6c48459177a1ce43ae881f0dae08b45b94579950a1ff44e9886713a239c44e58c5f167e40e451990e5201200a43b18d450fc915a641b853707de17c46c4845928110fbe5c085eb256e0fba1bac51506022a1461a812b0f2e1e7c41b8b3f07ea349c0318aa52012011c6c48459284213fc29984b885b31f241048090841704ec1b9812b0ffa27445c789c916b604940dd8cb7055e272c6038c350d4639c408182d90a2a0dd489b85690af2)) (q (ReplayFast.packedGroup 6 0x4f0a1e2cac9159619ec17843a78e82435a1cccadb18fa2b621bac12b020601e403e814d06df4e2c0e486de85e32fe43fc407d80f204ac081814d050601f44224283839207141418bf080fb040c03c8e1502561f2403e896306de040c03c8e1502561f243cb807d029a068c24c869924ea306ca2480fb022a070c2f4837316562dcc40989d11392274c14c87f51ce22d6c62a82ff1ae64fe45208acd15362b240ef870f29b20bc21b7c10300f2385409587c900fa05340398ac307ee0dcc4b1807315860c2456e8797093249d460d84c1289203ec0e185e906c22dcc47b88131342254c56c414d80224f4a092ce6d0f0e0a2c1f186f516c60494535913e80fb01e4081812b00e638ac092807d27a605ac5fb801b0f55049620b93e3002a44fa03ec12b020601e470a87c9024a05ac2f488191c562d142f794490f5620fc40e83b505621b5413686f31836045407d84c100e630e43cb8b2b00fa272c4e989a118aa27a439c875f20c6524a092ce5917722fc203ec12b00f238ac0818e150f922d140398e6306e605ac3fe85ef0de627243fa8c1b16b60bfc07d8363046a494a03cc073024a01f403c814d0f6e1a5c1b784df138a1d6c05084910e090dbe092807d025601cc03c814d0206211434b938b140a07145ff83f50f6e2b3c0398adf0bde13041cc941b157a0c2434b8aed0a9e0dac1de924506de307c1ba439987de2c0a1bac3bd18be0cac1968c070d2e2a3452e8a271f4a0ba410d82190ad617c469b939916ca47841218cdf08950dbe18488f7074d0ba66038c5f201615b2152c3c90c1e4a7214fc7a5078901e6422812b024a01f403c87bd27d906ee55890bd153901e603c807d158a0494095830903761a441b987fd1396272462f8b5b1d6208d414f814b1eea1ebc559821327a10a7e3db9188837701e4573812b024a01f4081934b00e61c3c3fc89c916b60a7c574867b0296272c4818ac506122b541fb82a5093a490445b8ab328361d140dd90b2854b11542708b730bde1e1cac5953e853f2b1418487b70d2e0dcc1d34233975a3a720ddd59116e501e6092812b00fa01cc08183f10f2e1edc0a580790d221dfc3d786cf06e6027c22c919d08d211cc3fe8759053e272c4e881a3180e2e3c45c8adb16463b741524079824a04ac1f887b7164201cc03e84a105d2052c3cb87270b861fe44e58c07186a06ec184854f139232dc10289d510ca2d6c4e88e7118be0dcc1fb8eb129aa21f41cc8aff1f4a08cc03c823706ea0dba119c52704650dd661a8429099e1dcc7f741bb8a9e1fe44e48cb7040a2d6c4e88b8f13a6272c5388acb159206ec8a492b506ea2d0c1869200894301cc3fc89d1171e1edc3cb8a0f14ea29145618adb15b23efc37384830b150fc603e8125020604ac5d38bff07e2052c24e84a10d22330a250c07300fa04ac08191bb029622dc2f743f1824a04ac5d3810300fa10645ff83f50d2e0dcc3fe89c916b61c7437f823524fe3e3c1f844478cd61f9a1f8d41b155d0fbe3bf95710d92330a1d3c3f11d610e661b987f9139232dc0dd89cb180e30d45ad89d306ea3e3c2c5823d0dca1f64871437587ee0ffc59f8e551272223a1b7cc07186a2a1456583f715fe0dcc603887d1206153c7d2836f06ea19fc22f8d89089631bc23e8e3286eb0c241b0810b10a6058c45a815707250a962608a0f14ea2b6c5618b2306e60fdc1848801139627245ad8f8f06c208f4085896914f618dc2c695570d0a112c22c8fd9116d0a7ea32921f1cc6004400980910612153c487803112860dcc595870d139627244ea8c0716b632dc432887d1aea3ac41b081bb040a08f4085858b16720dba03ec125020604ac039807d041247d43de84df176e2d3c2f7847902ca05b403582a5130508261708a05239e105c14f8208854b1a748bf407d908a0494081812b05c201f49a5841705490b863de8374854b277441b934b239e0a7e0b58ee1053e020c3a68c8c80fb04ac092839900fa1a44418829f853e2e8a03ec12507321ef43cb82a50256040c03e8b210ff2272c4e889c9171e32dc170841707de0242170c12b020601f41d382e107df45246038c350a9e004400a8013174206ec10289430cf6543495a43a785c202421ccc12b024a0e6441b86910efe4a2c3aa94db21490e660958209024a0a94081807d16421fe44e58c0713aa21944e482e9106e0e641ba812b25160fd461a8cb70a9e202c1c48103250e4f8c00880150cf63e940dd8373040a250c461887d060238cc84b842f249a095440f829916e50e66104807d01220dd626f8b4f1cda20641458756854b040c0958073054a1ef495d8e6305c3473c0b58ee101062e046108ead053d0a96095810300e6082441b8e6309be2d3c2f78819279d01f69c587b70d2e105c03e84df1e862714619416390ee34dc4278163021645aa143c157073104960928844841706047d742078fea0a942f7413b85620a5a092c13b00e604940a6810302560634103836906d60dc455e8aa906260f849e580df068e08ac1118b730961081e095810302760494039814d031a14545768adf0a9e2c2c5888a8d14ba289c10388a511ee244c4ac8993136608141058abd06260f8417083e106261e646fe825b1dba45241438a7b02ea028c18693a727263d5ca89420b96222c2c0398adf0a9e08140958103031a14545468a5d144e) (ReplayFast.packedGroup 6 0x92656094ad155a23e448a8f50846701cc56342098aae4742103c82f1062073a01ec5a30b4e196432d80bf007a39643df8a348353185c3198ac6834f06a40d38360840701cc421418d86e22aa20b4c2310da104e638b918e826f51dc10f4135802a0044009897082572504668835e81431a3c9c4407984f20e52039c073025601e400e8b470141040eade8aae814301cc03c801d026e1edc09c862b02564e2c5ff810308321a5c38986ff046a0fd409a94890486020c8c58e650be211e405087550eba55e47af954506be23dc613954e827301cc03c862b020604ac00e813727161edc09a84190d2e1c6437f954d08f247340508754826f04ac03c8073003a04d431581370e261a3ca4287f50bce17bc09c8db682973b644f0413980e601e400e8135026e1c4ca42868f0256179c2f784790f26057caef806a826f01cc03c801d02562d1c0a58797026a01e409b80730c5605a42f890b309823adc47b948928fa514409c86071aea2aaa0b4c079025601cc09a8df91bde052c09b808b0c56007410187ab029205a4041939d05fe0c549f09489027206348a1921084071e5c38c93e1091a1a6422b84b5098216fc75b87f5027223dc48982ff031a4fac4f189a525f639cc5538baf154506365628ac915a23f1c77f414b80f201cc00e82e3026f04dc03c80730c56040c20c413780f201cc315801d020604ac41b87c1177200440098e130e3208ca09ac83900f101f61ee92d480f3211409a8079026e01f426f837480fb04dc09a807d00f2040c0958a05159e01cc56f814b17e249d408a81c909c22aa470a844b1bbe2af20a5cacf031a052c502807315be0fdc1019273157a0fc48248aa884072b3c1fb8a0500e62b7c10183f109162aa422593c684072b3c0c68b2108f62c0c585867b00e60fdc0a58a0503462b7c5468a271c2a07248c58bff0b4a17c45b9861b103220742da902509522aa44c18249267e0dc40ef8269070e0bcc15b8317086a0d3448a80c5199a23e46e6856f1f1e1284373418d86de281209bc13500f204ac1f7807d025601e40818a05050638543e48797162204d409b8b0309262fc493a8115013a261c2f4881316e504de0d1807315be297451383f109262aa45f8927506e2077c07d809d098217a44a985f116e6268c4d389a90532229c4338865025219dc3ed934e826b211403e807315be01e4081812b0412080c894818d07322fc407d813509a2136c29b930f29ce27ec70a86f502da044c1fa829715524d0c55e85871ac2364209ad12905de0e642d18bf10bde5084103816d013a38543f98135026e0e9caca418da25204ac081807d04122814715818d02d6260c2f7883f130e204a101c20916222c0c3af83c517e21154ab48a0501f601cc56f917304060fd4554809d24da0dc42f785e909a22dcc9a18abd060236444518b5b06c1115607d807315be105c5c4816b022a1e5c2f785e918722aa4260881d157a0ed46c8826d114a268439c43c584120f14247818c878b126c24c8a0505c305ac3d5407d908a0b8403e807902560fbc61783c487df49dc54343c585c201f403c812b0116040c039912905de0e645f885a301f60b142da92ad13f602746858b810bde1fd44388b730c362074260867907ea4d0c37a8b2b04da272c4e489d313422d6c62a89e9283223c21d3c6c91de10e6629d853328423852177c49b0f824e12170c07d00f204ac17784df05c20dd6247927485df01f403c812b0116040c177927708323852177c2ef00fa022c03c812b2ad50bbe03c812b00fa126c5f880fb22e60fd4039808b2336080c08c809d1a1649b45958b810bde272c4e489d316e6186c40e84c113422d6c62a9343076e320c4f4826d2832524c39d4203893604962da85a280fb211403e812b020601e40a6812506ea052c10181c923162fc42d28b73093e55bc09580790206053403e812504062ffc1ba81c917e20fc423d807316422cac4e889d5171e2194177879708960fba177c0790256040c0a682030392169403e812517fe0dd45f883f1165627445c78b210952462c5b9878708f6052c81282490732506c33c82ef078a1b9c22a42ef80f204ac081814d040607242d2807d024a2ffc1ba8bf107e22cac4e98867231617c40d1837318aa4fe45b98787204a092417781c502960fd423d84a90732506c9f880c51f4627245ad83a708aa19e44e88b8f16421baca7684a18f464bfa22ac9d510ca27245ad812b020601e40a6820300fa04941ba83f106e6462c5b987870c360fd40a58aa522ee2e621d3c7ef14e22b2c3d192ff06bd0e661c3933e85df01e40958103029a080c0e4807d024a0dd45f883f106e601cc59589d318aa4fe44ea886513922d6c4e88b8f164211ec8c585f107ea068c53a8a4515862b6c56c8399094a2a741848f270f4613d417982ef167d080e095810300f201f409283750296053470a83a708aa1a443d78f750d9e1fd41f8846908e6080c809913f2572187408b8e6088ab0dd403e812b164201cc03c8e15020604940a6845524ea306c27080fb022a112c1b993dd1ebe27244e98b5b18aa35ccad6449187ee06ea22ac37500fa04ac590807300f238543cb8103024a053423d848b07e2112c9ee89d113aa2e3c43283ef87de0e62225d41b14be1d2cad1913e87e3045479743ef878a0f24178867b2772512ca5543c987ee)))) (q (q (q (ReplayFast.packedGroup 6 0x345c192807f00e60054009801110064d2c53f862f0b7e16e44b28de9137101fe0098011002a4d4c45480910f42200c9a98011002600544548091269618e4020803b111e208c38389ef081a30ac65d85bf00fe220a454c71918d1223e401934b26a618e436c882313de30ac03f8dcd111d01fe401934b00260054008804100761fac2a785571372251c2dc840d0e3e257c9c8807f2761223e401934b229218e40098011002a250c487882320da27bc65d8595111e2e54374488f90064d2c00980150022010401d867b17421c7c20685bf110736e44b248039106200c00980150022223c01d8d52911f201c441c01327b5017e082805f20b51afe3178e3c845b15445cd920c8307100c1b58301030503c61168ec0807f021c042808308ea010401d888f269600fc2f886170c3e29fc2a690710c5e12e42dc85bb0e0e220c502403f915211d40208087007641ec2c285bb007e153425c86bf103e534493c403f810a00ec01f80670f1203c440f925b068a5072454c8a900ce01a445bc723094122a60438475008200ec2a691f6911f44142d6861f20e1220e4fe896490fb019414592ae90eb44fc9a5485f9a9e1f6c834843690a3160c2868dc0907f26f44dd8260907b4a3c1848ad09057320468845a18b42072ca4848178c663652402c0d30add1ffe94988228fb30e046ee47c98a1a0d34a08857b0c491ec65788aad20f22b4a3d6c3811eb51eae72187f88f27131c3d687328e9729f40398a948e8b0014053932b22b6148426647379fda27ca394c0650c511bee34b8e2c8def082455146f584ee0e5232bc3c10cad1bce58d863315f51b96636920c8dbf1a6ca2c95c3010e4bda364caef0bee2b92362cac50d8718e466389ef11f232ec33246b3862a4e72332cefb0c91197e54e8ae315864c8c56b461da08e01cc22ac61d08aa2b5232ac40328fd194e7c7940f06c9194651b8ae48c3b1154767460f9bb22a7a2f5cef71f1d178e428812e8b1f46646c783b28a7332fc201853913dd162e18092c48ad3210408bc5af10721c9440491d70b16045a251cf5f1ba5071e4f788f92409045e08b8475038d09468988cd313de23e432841c78e4a4a5c76088192089045e2d7872510120da460291d71072045c94b858327624d9c30f8ec1018a42bc00b8019016e02eca228bc30fea11ec8d5862d0d4253c47af85e3155a2b0456981df077a318c6a341178e4a475c2d78c05101220e41b4846708e2045c5e98bc308f6123c31684a30cc610740e382510a62183c2b48cbf0bd6178c4f980c50246219c77485808ad311645838b0f162a1c2472d8c8e84a32f4c2478839178611ec251866301121f340e3841d08e246ac23385af0ad203141288531a61e14c41d94251978618b45e9847b0bc609422b4c58127e22df2128cf5f1786071c5608ad328fe09441de856927e2393c48a44a38c5a11c441c85af2202163c32980c5215e40342518f5f0bc62b04569947f077a318c2b445e3a8c227bc4fa8dcd10ca187477b83c90bc63a2c55b461d959226fc56545e38bd651844f788ed1ebe178a251c805261e53340d4d10d0841045e2d78725180a475c08b91010c2e43340e5926c822f1c948eb85af180a202423383690c3a45ec251811700ca18846e0885f24f227ec936808905fa4cc40d4460f9ebe17bc898860f19a506a6310881f0fea1a7c625411788e218748bd91ab22e20274233883900d606a442f8117017e004432a881d221a106a0d4c09d01f620e42d78f6f01e2160440e88192882091c2f791310ca223e44f781a9227519568b880fb1072005c42f8117017e004440c91990fea17bc3508f8d0f2e194447c89ef035232fa328cf5f2589187607d88390b5e18b40e5926d0232198c2c0808d103a10846f18f5f0bde5184307d01513dd17be5608ad328fe3c6c6268568848f0c6412341a9969a06a22f5caad154a2a8c54d8ef71d1517963198af48bc70ddc7fd45919fc242f22c7d1010c2e42d22c5c99117ca3a7c05b81172202198c7c3853d04a64cda2bcc7712505094639285b908ce1fd49978ac105fe2b4c23a8b0708b220241b4947f077a15a448a8913185623b4481832b065a084c06294890b020924760881d0c4220641ca826d058609449298b0f2a3239443af8b148ad342f4a448aac8a630c6c50c452784260cca27ac3cd06ee22ac6a644f38bf220aa26fcbc70fc626bc150926a89b72b642f98af289a33c5c57d85f315c1133e55b8af30aa24d7a261c68b1281060e1e8818289671f1c6b0828c8963523c27244ad839611f2252c48d08d212e2250c06b185a3b2224dcc811dd511f632f80730cc911e65858b67162111562a8854f15c90f762f9862f07b9112e7cc8af087df1a3c72e43dd939627244e98c07196e219c6c491d50cde116487f43c5878a0e041c283a6878b0e041c2836915fa2b8c2a88398874f047c815439995820c045568ae314ca28bc0ef85f31fca505c6068955180e18d4479886512ee40643ed88ab2b890dd62dc910086df2b4c5608589077a0fdc12442e3955a0dc40ef8105152a29941718ad31aea41e447e88f90c6e18ec62a8915025a1f6c9a242e387c2047c30b881f05c60e04177c31306924aac07782bf00d50b8e08f83e10c2e207c28785b90af90ade2fb8e3c850717cc71e4269847e234446b884b00f6156431b847d0b25) (ReplayFast.packedGroup 6 0x74400a8013002206ac4dc8e5902dd018603f8a050026004400a88830ff2275443281ab1372018401d8e59212e04d41dd82fd12ca0dfc076819702790bf603f8a05029a365a09ad09709de0bf41ef807f140a004c008801510ea4d4c44187f913aa21944e48b5b139631740d589b900c21a8c0a68073128600ec4878059103e1d7492681351e56312c3c88dad262a13a41098949067209844b2836903be35647c78431135e0f0493544ef87be01fc50280130022005443a935311061fe44e58c5d035626e403086a300e601a4032822b07ce1984a688171067203143ae924d1ea6464422c910527e50f7e03f8a050026004400a887526a6220c3fc89c9196e06ac4dc806100e629fc76083df212e08ac1f38339069a25942bb82091ede4d2a1efc013002a00440d589b91d8201fc50288830ff2275443289cb1206317c0a6881d10320f7c827894887bf207443a9353002a004c0088301063e01cc0d589b90c3e138c31081711d8201fc50280610d4629fc01d805929e20edc09a883f066e22a41c341ab90ea4d4c0398a7f0be60054008801307be2524184887526a601cc53f807f140a0dcc0d58551029a250c48780310ffa272c4e48c07184e24844a08b5b0ada554c2eb85d30cf2223c2208f8f098213b404881f70cf61a0c7e68ba1026a0a643bf922287bf01fc5028373035621d49a9807314fe154400a80130022243c018838907be0c04186830b1f461ff44e589d3180e248462a856d0bae174c0bc843d151e214c5b288b3112e21a40aa80d9008a074c0d6812c87bf00541ef91a9212e01fc5028373035621d49a9807314fe154400980111f461ff406289cb184e13bc4af8601135a0f849e58dc512c918062a8920289df00548d49097045e27e4aa1834c87bf01fc50283df1a6a345a1efc07f140a0dcc43a935300e629fc2a888b9101621d49a9838900fe28141b981ab00e629fc2a8814d002a004c0088943121e00c4300901925e2220c4e589d51cd224844a088650ba61104343867b00c613b427795da8357004c00a801110ea4d4c0398a7f0aa201fc502814d1286243c1b98fa30ffa272c4e48c0716b615b40d5894913820c247c781b5014a25044478441012218c45a141ab80fe28141b987fd13aa21944e48b5b1396317c43a935300e629fc2a88fa3018a004c00a801107be26b40a68389117e10c4217817f03561cac6ac8d4d212e46a41f088708e5721d49a9807314fe154403f8a05180e15b44908373029a005400980111286243c01888d30e5634dc43b88af10fe4164781843d151d234e43a935300e618c453f48bf871201fc50283730ffa2754432887526a601cc53f85511f46031445f887526a601cc53f855100fe28141b98fa3030a1ff44e589c916b60f7c0a68015002600444a1890f006213bc318872a917f0eec0a68015079a0a8c84b91a9086a21c69e581df12c91cae2a88c070ada248481a84ed0bb6416405381b1116622c44278b3f151e08dc1af44ef86e63e8c0c287fd1396301c2b689c916b6250c487803104aa34dc180927f206e25040fb844116c90f7e43a935300e629fc2a8807f140a005400980111286243c0188b2b1396301c6138921005e15b473a8c31101a204415584f91a6e21dc457893720b210f42908a8f099a1cac4a0414d90ea4d4c0398a7f00fe281400a80130022250c487803107ea0f7c68b8b2b1396301c6138921029a26e42a885fd037a39d469a94e1101a15b41dd83d3212e13e46208d3707fe10040a4887f22b61484995414d80fe28141ef8d1710ea4d4c277934b00e6004c00a80110082396467c8a25029a25943168dc487bf13bc9a58013002a00440208e5907be2f4c4dc43df80fe281443a935328ca0dcc1fa807307be1ff44ea886513a6219c4e58c5f002a004c008830114fe243c01890190be621c4212842310be19da438c87526a601cc53f855100fe2814a32837307ea0f7c3fe89cb180e17cc2b684590ade317c00a801300220c044a1803106560ba41098ba110e222ec8dc86d4917730b43c5877f07ca3bba438c7f323f113be1fa887526a601cc00a8013002213bc4d6887128ca0f7e84b8015002600441ef8c39249205c40c98d2090e30ffc200887526a60c0403f8a0506f201cc53f855710e222e6048888f217121c643a9353002a004c008830100fe28141bc807314fe155c4a1890f00621ff44e589c912822d6c65b86850d0e2f6c59f884b021657ba300c07f21f62812277d46500fe281459589cb184e21d49a9807307ea0054009801107fe10042778d5707bf00540098011212e46a4438817100ca0f7c77744ef80fe281443a935306e62cac4e48cb71396248462f8c2700e629fc2ab8013002a00440208943121e00c402c925101222f6c43f88b9212e22ec1dd83d307aa310469b81490c02176c277880c91770044009801500fe281443a935300e629fc59589cb184e250c48788110c0618046d48d369173250c4878d1106020f445a486030c020cac1548d3690eb01fc5028b2b13922fec65f801500260044316863910e922a600980150022010472c85570aa24d2c67c89b8911f19e400980150022010402c92510e0204d438b867d12bd220e03f8a0500260054008804100b21c1c387870d17420244401c68f0e010c9675a86431fcd01fe03f801300220054020803b1072)) (q (ReplayFast.packedGroup 6 0x2adc560855110722afc98489e113ca279c666886710ca52246ee8a9906d215bc7d282af03be034c31886350cee1f6c71990e507a610da07bc6e501ee00ec41c8ac081ef1c848eb86e50c5637741c08ab5157e2b042a885b301ee52bc0ed808309163b5c32d85a283b715440ed822508b21b442b6875d093503de5038a3d0d4619e4348868f01ee505455d8ab9014627845b0807d11ca13b421e830b1f811b96410862b0dca18cc4878ab48dcb2084372890f80762102030c62b0be2188c01d883900c22ad456088638c661b964a882afa912218a030c2af00c218ac3118839007617c43728399121e250c4b2caa103be258e33889519bc225d24a1c62b0be2188c01d8061055e1b9441c8399121e250c450c5511a4628e450185891bba0da465f83010a7227bc4f68dd311ca24840fb85d30bae11240d680ad1142043a4a1cde112950e6657e8aad0aa20ddc1cc490f8c5a18cc550890f168e2bd2487c0d50c660ddc0ef8a4d14fa285c31f863d0f42100c1809027079e0f34487856f12aa301c43289770fb65712487d2ff1e891b965398060855f0184539862b15ae188c41c8ae30be21b9454e837703be18cc5078a75148a3dac2a485470806483429c89f5020221947a8890f086901863158623107200ec2f88f9108aa5224a0b896300c22b5471e8a9c80c33e444a180611b2a2a7a030c38912ca27bc4f689f3199a32ec4908867186a41ccad78d89055e164c8ad85d321de13dc0308a9312a232d47ee49658806356a4b1cab11532017c559495f8f42499a4a8d28113de27b44f98ccd197624844338d8920e643bc49ed15b0ba649f428bd01d0cde055428b893c899f133c551494991ee2564a1b9392928f3174603939e92872ad46ca8aa092672bf42a89416923b105c20a8010921f0f3c719490b8c66382a072c0e5010523f6149950091f717dc8a38eea91e31a147fe48eb88ea076a469c48d096b119c25a45a18b4e16842d148bf955a1e6c55348b98d1e1c54454cc3d2921223e3878af290071a5c28291ab1005220e583863315e521d69468a1a849f1bf4127870490e3124c2d5483f839a2c7a19cc7f3062a0c5c9fe40878aae0ce2042caf31b5a2bda041c083010e02140084807939627246138bfb101a4be457748038e821bf20afc15f0bd91e0e56f85fd15f103de34a80f71f091e060398ae48e572b2c6ba8aa48c034c2472f45df8cb2196c2498613002113be3878ad888430c24562441f8f2e3d1a1efcd5b17be3ad219cc643197a356a17ec50d033e18a2177c219000648b4195818521090a0e1bf80470e4608bca4c8229065233fc18b84691a5d06ae03981ab0eaa1d4c8ee8069235506ae03987810f0646ac8ee875a832f196c32c801081c700d401b8dd6816f2b9c87e8ac880b3143c2be403b87c20c4c01d82ef00b20bf41fa80e3012200ec41c948906260f8419c9597016e44340cb84211e6241520cbc6d9032e0a0a071c1ab062600ec3fa8091002e20e4a4483e1022e0ce4062959701c60edc1ef814516a61a5c6908aa5161e2b6c57a85f103be154431991de87bf01a415a86251a410ce618983e1249506ae048803b1072522418983e103560bf41fa82ef05072bc45728f9115aa17cc3078c3b12e906ae41c80911f2200eca44831307c20bf41fa81ab15fa2ab42ab833905062b8a19cc0e70692201c2c085f11c79024601d8019002e20e408f809117024b24a5e841f20190bf601d831307c230e405c924a83573e44051838905fa11540d58aa100be2b5a17ec31305df039c9254267954e2bdc2ab8e3c8357356c4f789ed13e632ec49088670b2616547738061a4f617cc78e901d0bae174c28c815508864824459403ba9120c4c1f080611a4200ec02c8381069203ccacb8c4b076e1d1c3fa4197832e3e4422a81ab15c62bf41418aac835706ac56b8ee70f420c920d5c05f15462a846e7867b20ea1e841ac8324832f2a945878ae900be2b6a01dd4e900c2348418983e10b7200ec03580ef249500ee28793b1007505be2dc93b0829b15f42c0850f0f890186a44831307c20184a748ec080c30184079924a8123185c08f4061833a492a01fc31307c200fa02cc31307c2296a020cad71b562b9201fd317256100ee18983e10702290ca26834905de039c0778785232205c404481c5052e4ac2018cf870819005677c8ad8802713dc2b6401180260054008804100b200c45d081350122018403f8a050ffa05bc4e48b5b007601fc502814d24fe08ec11e9419196e21d49a98015002600440398a7f1286243c919810b14f6475201dc013002a00440188ba1035626e401d803f135900ee0098015002200c45d0887526a601cc03f8a0510162cac01d870720de46a43fa8c5b144a177a01dc9d510ca00c45d09097045e018400980150022053401d805904ce09941bf82f3223e259209ac7171005018603f8373140900c643a935300e629fc0188d1700fe281459589cb184e3bac018876f1a2d00c603f8a0500260054008814d10ea4d4c0398a7f1286243c01888830ff2272c4e889c918ba39c45ad8cb707be01841bc8301026a207c3ae816f0c5e352c8ea927f243a48cc08589af05ca09a20b7c013002a00440d589b9008239645e9934a826b0184180807f140a0de444187f913aa21944e58c5f029a0eec1968431018a04d47a88964826b) (ReplayFast.packedGroup 6 0x219433e89c5217a2a9a061c01d0e36076c5a384930b66341432795a681831a3c70d40bda912024400e8073023e03cc00c80c1067219541c082e31bba02f40a480b906ea0eec92540bd80e6024408f801d01e6056c06080190672195417183811bba06444f788f9017a17b406184c1018a05bca9b4375832227b44818ec506df2b0c124ca9b00be2b120b7c6551306128c3af816e832348aca1840bd8122007407980c1017a17a47b6859f253d030607982490bda179c06080bd0fea19e43168091003a01cc08f8bcd0caa3d7c0c894f9197e27bc4fa8cbb11ca21949fa854f092109260398091023e056ca2a80f3003213041ba920f09ca14d429985e9017a16ac32a824929f20eec40f875d06de128e8df816f15b90926048801d00e6047c32a94f904921c6c38182350c72551425143758a0a495a0adc0f301220074039811f0d1e39943fa80c10bda17a40ad900d00ce25420c8c61d0f6103ce048801d032212c40798091003a1c4c51490b30bce30f423e419181e60dd4625881f032217b21bac091003a12c4079837489631a6434d808286eb0244039811f29161fd21a2c067189653420b7caeb00be2a9a079c091003a01cc08f8345103e0dd40b7806709aa3af4079808306720e045974375812253fa1a2c091003a01cc282871b02df05bc8d886df09610af624c8a4a82df14dc3e5920f0112570ca464091812205ba0f1c19b057a0d141f540918122525c1ba40918b72185c048857d22024e3c0b2816b215e078c77691010122185c2be938f215e04c465548a180e60b8a40bc6751c4636e2407c3b7221a0a5a32fcf171a35162e5558d2315c115d64078aaa8a0f0f4454543998f7a1efc0084251946e2b72030c72123ae01840edc01b003216cc24585a30b4e072c76b406180c228a43ec81db022e007439091d71bba16cc12886910efe1ebc36782572ba211cc8d5803084a3045c41c8655151e00746ee83690b663d7c1288a87259e03ec4f789f313ea16942d38dcd10ce2194316847b27863f742ba85071409076e39091d7022e41f4514801d1562197c4108a8e80c3045c514801d0e42475c030803b14b61a4441c839915b641f45588a0f14ea291454e8add15ae2b8c1808403241a2f040ed8dd313da0eec1e683cf0a7208f44d0881f020228643ae8f648733045c00e803b150e20e4549881707322a8457e88a10c5a0ddc82a80fb1b2235842c548a195fa2bd43cc8aa101aa0ddc0ef8a7d149a285c89d896513de27c44f989f50c0a18244538e7110ce21940978917008a062c88b4399822e00742f983990c66228240bc839022e00744a58bfb102e2a845568edb15492a4e55a85f301ed205e4a58bfb107200ec08b801d102e2bd457e84032041205e2a885f3102e0e6608b883907312a3e41c82e2950f2a9c57b8abb0aa217cc6ca863310722c5252dd4af2252020a51bcaa715ee3f9455d4a35954a2bd49b58ab8945f090c9294a298d1e124c2d08fd6944b2b1c5618a9b1fca2aba50cc4c726152846453812c941b0fdc2984a098c662b5a502ca9d0aa22a824ffcaf10aae2bf22c8c655158a2a7c5598591197d08b62f9822c899f195426786f90cbe15448248ac68cbf2b0c1de865e8df32ad42a88ab0899f133c37c8ab5155e27143198f768df33d7c4ff83bd140a1be433e88e917f626fa502c8e521b527fe5638acd0c6619f425949eb956a356c55949e98186020a0adc15b0bda17a429a84e50d322c7237cc9c50df219f45538d0f15b927765598f9f20f22a624e2d06b156d133e44184cf15b126fe9068af6932f2b0c56a93c1132d16862d9871909262d1c29e85a0807f0c4c1f089f9076e02e40c7803e937b0fe41fd83bf269126ee1bf949a935b1c1c5c147378e6e34a215dcab31f3e18e40398ac084d71a3c1c0822f027209ac15d89ac937303a484849ad845e479a018c0310b4526a624c80a0934f11b436a4991a532174a4c3c68f045e04e4616881b29350c5618a831701051f263e4881e8f1701cc31241698f1605a2194c72106523d6425786d293072b0ca6483811bba57c24b8c061103d25a638d91d692a31c4c927431b8636020a124c5890491250e3638584926716e465840dd825a04bc05280dc921f1c243d194d30fc11176425845d16d117be18983b68a630c248d28f8e89eb1d543ad850509c512ce7d58cbe878b164c2cb862f146d0d0695483410b020e9e286858285c71c941d38ae30b7220241718ac1074e2b8c2dc811715e20e1455681050bde0f149d8910108e2119c06290af09660fd429843c583be2bc4082836b060229945178afd1f22155c1048e3d12b2258465d85f918be38c4432897922d648cc27a95f4874f158c1e2856305c60e9c00e811f21ba40aa1d3c5631bba18741718f91074d0b8e171958715c50b8e1c08ddd15e2158c2a7890f1f22056c86e82e2921f0e046ee8af10a9e00eca4487b0874f158c1d3801d2912243a0a1c5bf008e1c940a18eed0032336c045849d0819243e57e85f30ac624ca1d3c56321ba243ca0b85f3074e2bf2487d0dd1bba00ec3d844df8cf6117c23080271b9a154463a87a1137e2394a65882303ea27b44f88921134239c48ad85d3226e02c428f884f11ba24ec266875f1c2e2ed46868bbe89371c24ac0877309bd076e41c863315c503de07b86e50c5628f45038a6d156a))) (q (q (ReplayFast.packedGroup 6 0xb2eae78a9b049208cc16595cf15360dc414781e10b66124c41c803115a60e041298a2924a61a5c06184ce8597573c147880910722b4c2d9836e851f078414782b98d1e1c4c2dc91b4851f16fc2fe8ad1290e2abc56482b915360ddc12481e11416290468889e113ca279c476886710ca0a3c7a882cb1ebe2a2c32a84011e46086c0398ac70d7e43945628f6b0c5a3a7a2fec2b91536092408b823384662b1228ec51d086a1f6c21b8403167e0f4c3da8b6909e23bd22dfc3810b7d08ce36186bf046516fe4eb81e089ab297c04143eb8b7a4b4a124c3eb04922b4a1f5c0730b7e2b1a124c82104922b0c1f58a9b0ad21b121f5c24915860ae608f81e08493158c2f9947d158e52240398ad303c2024434b824901e71c6407941e183c22b0c00e8ac70be60ae438f81e1003a2b1c56186a329122a6c0ef85fd15a60fac4bc8977199a309c51287ad0b662b14317883909a91eb60f09489003a0fac4bc8ccd188a28921f5c1e1003a2b1c56194891536077c2fe8ad305721c7c5058a4107d619c433b88090c6a0da441c8ad10f5a2554666886513c239d40de83d310d51eb60f0801d158e522454d81df0ce218bc56282b90f5a28922fec6331c822ce22d0c71f190d07862d08381155e17f4562811715a2521c15c838515362b2c0f08073158e17dc8798665818a44620f0cad30caa1e840f045fd8b420e1454d86c315a601cc56385570c5e38f42dfc5f7231916864e382b887071a4c04142b985720e0c5648839163a561c55742b995a62b2c6ae8ad10b422b1c1c182b9022e1b1454d45a195a618cc56587a1104627bc65d88f91aba2b441c194891536045c3328ac487072b0c00e8ac707062b4ca448a9b0be618cc0ef867112ea2feca3044df8c6617cc2a8870912be27bc66684df0ad912c631785fd066a4c221c1c01d158e2b0c41c8ad10bfa2b241c1958313ca219c62283eb8b7e16cc54d8e5715890e0e58e8aae857301cc00e8383108200b62de85a1070a024425893b122022d4c0f183eb005a0ae465243838706007259ec7ed0dc60d8a59cc63328c12c7656586a315a23a441e88b4b2a7a27844f189e7185623b46e68e7110ca522448083d1063e1c245058a7114822a6c1bb8f5122d23d7c2008f23121e2c5459f474584322c748be423384662b4a27cc315069913565648ad10aa217dc2b68459005e282c5388a411022203415581850eba13e402b86cf12561a543498465294a028c003913921aa135203bc5510bae174c3a2815500ee1332597c773079a086c8c28b5896532cc46148b4a963f0c1c067832e963b1fac3f7900691af235c11f4b15a0ba1adc35a821908b92b8e2d691b48deb1ce439d879f0f3a52a2204c309109e212c72a84090de9178e2f1856e955b00d46b54a93a9964e9226ac02309a9126e02a849a922f115448b40bd863e02f22c8c8210b2123fe2ac88fe83ab1c9c0ea4a8baa8a548a01ec07300790f261e48aca94970c04a9d490f8cf6243a3d5c6070f5528163878c9492cb030c10147938d061e4a499c16726b924063849580853f1c2414f416d8f6e2402073c0731f79020e073808282c30584041416782ce020a070c0e10105037e06f808281eb05b404140bb8176020a05fc0bf010502e605c80828147028c0414019803203d20b9c01902e505c600c81708237006408d4017802e05c208cc0170231162e1b880d5195912462f98ee283c32f0441240f78d221d743bf87cb12ca24cc07b84d103c22b8456b8ad5101a18bc4f288672b82376454e41e189a20784157880d13c23334ae084550576348c54f82bb1a4618bc55042af95f618bc57741e189a207844068abf15de5704aa041e189a211544f08ccd03c22afcae0858a83c3279443384d12b82281415740f792661c844b287cb235e05d43bf91d701ee13445158a6115222afc57d8ae1155615447f28955180e22b44328977146e0ddc6c88d950cee06d431885491c66217a07bc77f0f9624cc268872123ae25943ae86910922281455a80f71dd6078473b4a058e42292c4f08ccd1c4e28142838213173a1b4a248c72123ae1d743e589651266076c56b8eeb13ce219424886df15852a1e2fb86bf8aae1afa499c7211265296e51a8ada9497490c7758ab482972ad457d814b248528de0ef8aaa93073c4408d49658d220e04117832892a30fdc612491795de2b9456a8d151dd5242e5708ad71586309454e48a1aa1202023e5c77f01811ec62a78ccb0ff91b7e18d8c5a867f153c19f431b86320c6a293c81f0dae0eec293408180221ee4040464f8aca1ad230dc92d090d179e2f8951c8b4303ac30c85808b3f43ac4f744e58bee242a26ac5d70ba605e421e8b5e896316f40488617220203aca8e411382264cea20fc7190926107c63844a3924624ac46c887f16ca015c5df86350abe42da1bac0ed23b10ce60ee8674862f100c7d3419188062b020b7ca990d862aca0adc0911081047e2de83851d0903ce2d08c7081870244060c073108102f65a483d12a8a3862048c091017a2dcca4480c101860f9c1158381276a0d3c18b9340818302f4048801d0e260302061c09100e6047c4508f5f017a52240398091023e515430d80f3159a29c45618a9b14162904557908f018627bc6c58ac481e702f4a4480730122047c30d83fd01865154ae694f90a9e06444f689f51282) (ReplayFast.packedGroup 6 0x13442d785bd0d9255f45504b8398be309c1e3880b06061c844048369110220445e5832d0eba17c410980c50da21a3c2c0801d09a12e0603a815696fb309c688890307fa32840be8b4909f65014181909d16ee317c1e38b7d0046029c43d88771a6e232c4708895115e2d2c5c08e8906ee036c8aa856702ae01d40a38940970307b410f4b7d866200940f6887b1696245a5bbcc2718f2439c3a54b73984e439a355c6ab22a12d7e0398a4c887f10fc8204b598882174c87184ed0e5a147c5a7c4651fe6121a59cc7f91396301c8398e692b5e472258dc07300ed2c3e23392d30b052bc603993ac95a701dc58c432386463aaa568c5470c6219ba511c4711829288621e84cc943b1fe45f987e8940b089c6bf47b38f2e1eca501c4871fe6118a248c635092127fe340830f118525a62a3879d1409245e465821e917f1fcc17f8b8a910719f443d887711c2213c21e8d1912a5057e0cf819b02be13844f447d381c2160a3cdc01b0d3e0b8a3bbc6910b411bce07a85ed2a422a2a363c8830c661bcc8bc8af4813f1a443d7877f2ba21b3c92f847308d2023404f82e28a3b147498446c5891a0c6a28ecfb913c111f62c0857d01d62d4c986434181c21602171c7550eb214dc2714077a2560b8a017c3410f3601dc57895f7068201dc3cd802f29122bc40398ae50bee2bac3b0880b1492284c53c86d9153e077c1b8847d2b0e187456a8c6516c227844f289e7122e1164615886710ca034c60486770c1e2b9c3eb87d30c6a147223ec07315ca17dc55988bf137d01de03b880b10821c94017807708fa0e041c2836900e61e5c36286c70be23c5c7b385f70b721d8455a83d10602468450046c5954e2a8454c87610c5e1b1223ec725005e01cc03b83410db21e6c3cb89d70c3a3c5ca44847d0c5e2a84363c3710d8d1cbe49284648d8b0c0436246c780e604140ef86bf15ee38344f089e50d8e288223ec2671c7a1d84501877715410ae6046808908fa496203bc79b057201da171c2e316350ae60398091163501de1a0879b00ee27fc2ab883915f501de03b8797005e0d045898a2b14c22bec15789690d463f5c23d82b915c213442c98cb912b2301c4908d890bae174c27680a709921cbc7e0830b129925a61a082af005e4e5c4b48a1d06022504a4489591a752876ac38abe92d32bec57084d112d22afca6486bf155525a65bb8963a9122aaa3bbc62f1dd61b1447d89e1061a0c2c65d876d0b250d061a0802f0f2e1dd62ef8b468683210403bc79b151d00be3cd8ad3005e20e4568402f92d21e6c5698073143a00bc3cc896329122a9a017c7990e4a00bc6598aa6805f1e6c5698073143a0484017958703be01cc3cb86770ce21f5c3e7862d18ca20dc4f383f510ca0dc421a402f8f3226044328aa7005e39cc0f0402f8e4a1e6c5698073143a1e643d2897912ee309c57b9309161e26fc701880d0eee1dd44908ccd1512288c3d18389169e2bac1a08b390aa239d4017856d230634dc31a88af126e174c21e8076969f01cc57b862f04cd25a63cd8ad300e628745848af529122a944b486bf15d125a63cc87d90e4a475c552879b15a601cc4b48af4968b309c6324a1d9ece17dc3cc8af4937f3444a4f8f6692d317dc4b189691c06077c92e86710b66124c76a49698bee258c45f8e0c92c72aec68888bf86ee27944f3886710ca1e5c1e881df26b610dc1fa87d7106e18b433946c787ea219c50e43418626308c2d787f506821b1a3d4c55122651b1e2d782310b061b1c1a647a78d321a6c041479b98ee1e6c41087a70f5222fc41086c30ad22baa3d4d131023e1e9e0488b450f4e1ea43cd942f12c62bac2f986330aa22a2452c89bf080627bc4f689f3045a0f7c65d892110ce13dc877810d1f2e174a4b1d13112d202445a2942f0f36388431985f312c52d163cd8af69673549c56d4b1d956a2a641048dbf16fd2c3e57f879916012b4e72d8b0e95a32c343cc8b1295172a2c88685e90bda14d40084a8b82d62e124a1c79b12a51f26039912a8c8b42bc2c7413381b6000c09946418c82191472a438386360b72113cec107ce089a118c6950705089e3108ec1185a08c4113834d0fe60c5423786d4844f3b041188621185a15ec11345438626150c7608617103208c43e4834d044f1b5411383828a870c4c6908c2d0f1203bc35889430fe90f5e2fb83d6870f18c42fa85430cdd038e3fb8b2b0406272c62f8d3d04260dcc4e48b5b01c60e247af83bd065a51ac4ea88650fee0e1c1fb8f1b1a8e3acca7780a502fe048c11a82f31542098c38e872327862a8c33d92ef11e215447e748b9a08616d408a88b90b4528a618d87f4944b0c0420190ed1691282e0cd83b491531e9474b486b8aae4b0a3d6caa101aa2b5a362c5f70aae23ec3978efc8cbf065c8b883f100210dd61bf8374896b122c25a45fd86fe46b22dfd2d91021162e2ab85f71a56164a267cdd119c1130e06a85e283870c2c26141138b4e168c08a81131151005e26781c3002d133ea4081c302e10dbe3d187cf298e4442165c0ab22290a3e6138b4a84931ab48ff423381aa197a0f0c1e10e360b2c420823305962b44ae78a9b051e2b0c124836f1d22162c3ec8aae86df0a3c5618073158e154411982cb15a2573c0f09381051e2b0c54d824903c22b343b08b610b1611646048aae8467573c54d82490465)) (q (ReplayFast.packedGroup 6 0xd401c82d5149a155c152833114ca0f1c317859b197625e441c8a610bee1c2452895c11bb228e21e3ca5d0e1a0a92078c0f120fd0cc601c82d5149a155c01a86430662166a152c2d5149a155c36c8037006a00e41528a5d078e2984317859b12b225744908b8f18f61bac3768a510cf21a0c3cb8a5901ee1d4c2fb9354878f0a9452e82d5149a155c2c48035007220e45328f910b3e257a152c2d5149a155c15242d580e6299431c82d5066332ec4f78dec85ab01cc5328639006a00e42cc42a596ae44d214ac6950d261f4a122c30b1e75051e2f98ad48133105c1d98a6b14ae059a04bc7070d9e2c82049c2930516059c0ae84d700d501b60368081870a4372036c71b0d2e1edc41c86ff00da08d437e847b00e6024c0408aef15f60abc2ab807120f22afc71681e08103024c38d87b70d2e1bf423d86ff046a01b4039808115ca1944abe81e1012e38b455a409783be3c5402680958c5a0fd49c5408181260dc438d8697152e01b42fb86bf012a183c316938b07ea020420b8c2503c102562fb86bf0e3625dc4c08c2710ca34447398ab303c20e0418992a526122b9a049c71b0f6e1a5c37e847b00da20e40398a9f15422aac31780930b162a62049caa10aae11ec38d929f078a25646139309154612a413540718c5e3c52037cafb15561afc577406d8d2e1edc870402180920084436404b809200840198b6a809301b43a5804900961b0c53c406d8092012c53c80950132155c1e38816809329a402494891519012e0258049151a01b41b48381070a29b4534806f1522045c00e833114f901be0248a8d00da0e045368301070a29a41b483d1054a245448988ed184e0cb468780c514ea38ec6e0404d86d6292a025c04d18ee012a026c04b00922a34026806f14da00ec53883fd00e2377453c4071812a02641e38f4118e501be0248a8d00de0ddca448a6880df01340258095013201b453c83c70cea26044328a4480db01246ee8a8c809b012c0248a8d012e024c04a836907020e145368a6908060c0421a8915114e23e43248a79022e31ac53a404b80922a3454a804b10722a42025c74b0bee012c0248a8d06d20e04536923d0549012e3a58049151a17dc0258a751bba29e435f814714d21dbcae08a80809701244eb8a8c8093012c026806d00de01c402482d522de09143858a8506e6024c04a840f14f2124c3fe83d913a618b462a85a30b5616d414a424586e6012c026806d00de01c402482d522de1fec4ea88650f061e5c27d8a85048a2c1c54a4245940a09141b98097012a24c4502883726e6220216aca0506e601c4037806d009a0124025841116fa28cc38682d515121a4459a89d11ce244dc3cb952b0ea90b56036806f009601c4024804d16fa28cc3868a05046a025c04c879905aa2d9a5bec68f082204e45368373012602548498a7516fa29a468e80d518b12df645c888088230dcc04b80990eba104454287fd13a239c43f287972152220245cc493117110463ae8373012e02642084b778e1a1e648cb4b198b5a11d44ec4b0786e6291604b8095080610d227cc2270b0a11dc237800b09f12816038806f00da0134024804b09f62a14502916f081e29e499b87970f05281627d8a850d1e494c440c40f14f11e0e1b9870f16622fcc89b46ab8e1e1d7c8cb46038462161227dc70d06e6025c04c84fb166a0fd420189d113a62a5473888670fce1e5c41b862d1f91159e391822f068e1fcc67b831489f70dcc9ee8c4729a9130e0b0806a88231c348ca87e8881f0f1c1ecc373214d0f1e31786390e950dee630812c852b03ec14a43318126025453a85510be6130a152c3d122bd0a3e2268382850f11bc502417d88ce15f20a3c607224a53b207fc7af013e03fca5b413789c20c6a099d4810b5502ce5838b771206317c61383c7060622044088f19224e13ec0598563026e170c30181471d120cc4011885910f6225c470813306f63e2a0a3c1371206309c1e38f19224e204444084fb16ee180c012887b11c22e142e588cb06061aac4a0413782fa2c1c1018af88167309c5bb8b07050e289c09b8adf054a236445783d916320a3c1e388111102240c62f830301660cc42b380cf081e25040a38396850f0a3c0becc2711021dbc89383c71e3220444818287016605f4a098b8503da47ac46e40b3804a309c440876f078e204427d91271e322ddc481830310b221ec5be88b5119623844a0821f170a02cc0f69474881f309c1ec83c71022220448183030ace033c4a08157035e1e0a143cc27078e04dc408888109f6449c78c8b771206317c181831f1d120cc41bd8023030e216443d88b5112e23840998567019e25043c193e7028f103c2088147050d1e0ea028ca11702051a147cc27078e2c1c408888109f6449c78c8b771206317c18185c3037a180c3c18a0f148a216443d8877112e23841478e8906620dec099428f984e0f1c4088603110213ec5bb890306060a3c5c14b85878e0c0c1cb941305a2454a5c1cb7d12812dce33d8ae6968329745138b40851f172c80181ed282504de61383c717de01cc61383c710222c1c7c5837900e60a3c6138f29142e0f1c408888109f62ddc62f8bcb055234dc457887b1196240c09b4b07960e2dcc61388810ede439c5794b7d85524d443554b0780e62dcc5be8b07184e514a5b9c7c9184e38dc5b98b831016) (q (ReplayFast.packedGroup 6 0x159c56b8ae505be0eec25786d30dae4e1c3ae80c510290b8e1718aa10b422b94047c5b7011d16862d08b9d00ee20e457d83d10cca27844768d4d042633342c48301173e2b5c22a8d8911ca11646964b9f85c625f455045a185c62a845ce807710721682332c2e315422e7403b883915f60f4440885a192fa1342171c301173a01dc41c8afb0242251456b82e30ca219944df8b490d221d742d04665973a01dc0ef830106d620e457d83d113c2279c45388ed11f221940968d4d06c610dc0218213046a0bcc390826485c72e7403b883915f60c044a28ad706d60b8c4f088ed0cca3cca171c5af07a220444df8b490be21a443ae857d1b8241dc3fa847705c6083405d42df845e1c841c0826b05bd2e7663b806115ca1b0cae08aa09737238c18d419d833a0fa41a44aad8fde2f2465b8aac973342dc86a84f2972f09dc1398a188a5b015c49544bb88ea12ec25f852d1a3e46d25cac69101ee1b7cae886d0950f2a1c26649ab926e12aa3bec59913561df25c5d1f30cc52e162d685a296d31c8c5b44b198e46442458c8c2d01e12e0e0768ec1103a2dca5c0c65922e11ca6034872896e70dfc9bd46f18de22dca5bec0830b012dce9be87f496d72064a3d8b528587207c1618ec08def1bdc5794b69903203c25b2c46f06352d7e34c8e4895e3195c3c14a8792721e0a4b2c6c30d7e01dc0398af28c4f1b0c71e8ac10bee01cc55a45e9954a2a1c57a41c7838e483212cc4750a22142412c907e83c7078c36a44e181d6068226cc1cb1a150b860eb8a4a821304243d8420f956a4ac456341cd8d261a5406f415f92ca057c8e784e10d3a42cc979828b284e0b048f9416b947e203209fc14104a604fa0afc16b02be2bc42f4415f841e0c6c0e681cb0c4e057c859420f8636022c17081cd02d60ee4107893282bf05ac1d9919909b23b840af806a96af44a436f893296871e9474945ed81ea17b25a0c37b11852cfe57693ab0c5e01cc57c4b398bba17644af85f90b152c560ee81d7254e12aa583cedd110231f2556d5670b2d2a5e4238774828701dc7c88cbf13de23e465d8455199a2a540a18594952b01dc5728ad515663f942018587153e050e07d838502851cae3958ae895273b0440f4a9190a622d2546c3cf27752a26559855715692a167868ada95072dcc5744a818f6212aa36ec74b0955091636e90c30d7100ce0198244809301245a04a7d8066012459c4883809200cc441464180660124320436f809200cc1b748a98066012445444a38066012425144098066012420446f5809200cc37a4a19809200cc50c4a7b809200cc58a449b8092126a32bc0490cad26f601989bc8af301242bc4947806601244a3445d809200cc22e42ef80920bba4a4c04912911ffe01980490ffd1ed602480330f69217e019885e94f300cc02491c884d300cc0248268830700cc0248182936f01244db4a75809249aa47fc04911fd0b9602482e482c700cc0248162909300cc4244a718066012482842e9809200cc174420b8066082a214c033085129b6024939294d300cc6bd4a6580923f4a530c0330092576a52ec0331f9d29660248aac94ab01245494a5180663f02202c04900661012526c0330092423a47ac03311e9292e01980491c652926019938c8ad70124019856a948b0124019953294830124019957e947b00cc02491ca94730124a154a33806601247e64a1180664782502c049006634ca1e5c04900660f2a12ac04904a9257e0199002926300cc0248a82868700cc1a148a1809200cc8c34881809229ea43fc033200921ee019905c90f300cc024903890ef00cc024905e90db00cc872485b806601247d6485580662152004c0330011214e0198852909700cc4254859809200cc7f5484f806601247f848478066213a3d8c03316c91e0e0198049167d1dd601980491ca91d2e024803310fd1bb6019804910b51926019804910f101ee019804900f5167e02488588b33012443d40578092015a2c5c04910ed13ee0248b688957012469b44118066211a207c033009234321ecc04917290f1e0248b4286f70c245674331959e2b143d88ac2854b1c7434b88a08227064c1a240f38d321a6c80b4017802e169a01bc395073605ec8464035862a16ec0768e52806700cc52e837301e600cc52e8373006a29940398a4d054a29540898039149100d60198a5d006e00d4201923f1cd5044e2ab803314ba453c89a40f3866228e201cc71d092616d40894033806632dc0798039149100ce45189db01e629241528a55006e00d40198a39299228f4180836b06c623e44f7837b198e29921bdc073107229346608a60807300d401c85991a9618e41bd4033806600d4741437b96be2992079c37b054a29541e38a4d01221a5c07943c786f620e453280350c661f6429c8a3c86f716cc1528a550e36124c08985a71766076c80b8841266a1dd2198c033006a077c1bd42a5854a297438682a514ba0dcc1528a5d006e00d43fd89d113922e3c5ad92cd29950b562d690f0854b00dc1528a5105aa29941988c75133638c40ac4331947a0b5453282a514a200dc8bc87a118ea29845c7803b13e22d3452042d5854a294401b803900e620e45268a610e1212ac98442a5854a29240308a6122560a94524872123ae28e40308a61006600d40398a4d0bee077c3ec8a3d1a220ddc50889e0854b) (ReplayFast.packedGroup 6 0x824180936f12b24e5c4a04071957e1c94039804d0dfe1bf411a847b00e10d2e039806e85bf01cc35f804c85a30ddc039804d09a22b842a88d9501aa3f9431886350bc62554022886510d21f6c3a542cd892e4e12114c693089e1b3a0eac7c9009a18bc0ea87c9059a3f14390880b0d920b44114869101ee463c28382ba84530b443e4804d0c6218d440586c9142607541668fc50a4200bc20287611dd627844f18ccd11da26947b284c50b9a522454f82df057608bc11442df83be0ddc4458c93149508a639083811b6a08a4ac382df15aa12bc5c693870da50b463e482cd1f8a1c840ea8213064e10143b087c903aa0b347e2872104260c9c202802f009a18c431a880b0d9214844068a1313c6279c4d288651eca4ecc0f684c5053a087ca4488c511962a7c3a5859903be0bdc16883d508650c9e34880f70da10b360ea85210f92013433d82cd05761dbc3848b4b07a227844f1953d185639c461f8bed12da086431a877512be0c9a166c7c9009a18bc18f87c9009a18c431a8f910ede075429087090d46202c0e589e31ce22d0c3ba88c9113e279c43289e11b9a23e4615851d0cf618b41668797106e0fd41a583d305421fa43358432869708744e190c300060d9c4ca835e859b1ba470490c283ab1f24166826b03aa3f12135c22f04d507563e4804d03aa17342e382cd07023e440368405005e1a8c3b38b3b078627840f08ccd0626143c1a58b8d2b0e3e72287c7c91f2201b42028767009a19f401781d50b8e2cec4f189a50e6a09b44f2886713c230ac35183c303c2202c3c684c1059a0e04109822304561aec22c850f255218bcac394890c4616a42a085128b53217454f450f862605142d4834883ab0b343e48f9100da1014017804d1016143c111822b045e3f149f083c30cfa07840ea82b906260eec7ab924b101e16a61d8818f0172105c0b8450f859a0e043e48f9100da1014017804d101609ac7e293e1078619f40f081d50626215a135c71b180a09ac2578cfe859b1f247c8806d080a00bc38d86d905761d841e889bf13c2278c47688f9134a0dac6bc8f3306022f9c28789530e661ce416686890d160a741b1821f014a1ec4462450f842610143e4802f009a202c26385c70992267c33c867d0d163f1467f86d11d9a143c0358299043e23143d880a51141168606780d7150114861e28ae888bb215446b43c387863f1433e91430ba20752225c7cb0eed101657583c58c7218bc03b807300990dd612d888082cb272c4e488f116b629b209bc6172a3a05948d1813715150cd63d085e485c7125476842478c3e3b0430b930f260a091a144c61f1d82185c144879a84a71e5c63e4217808e0dfc4dc837483972bbc573844b26121e020c1c219029707fc05ec0091255017e3cc8f65276640443f184a303fd013605e807729122a840a5871b009a2b5c02f8ae50b66377424985a70062168c0e582530cc614f499b40bd907202f20a5caf5017a20e405e94891542013456b82e315e6285c03b87a1029626144c6898f17f6304462a88f3169a28f40f0803b1569052e03b804d15ae5224550814b05c62bcc50b8183156a0e046ee833483071e8430286090e12293448089ef080a12ac2a38667104e16a4203874a817b0134268814a809b0f140269587156901360268af503062b9418082e315e604840a58a170d8601dc41c806d15f62bdc51f89bf0c16183405e867d13c2086c10c88e514d212aa026c18315ca052c1718af30d8601dc41c8afb0c1618341e8837703be1c245728121142e194402683ff0802085c48a89b5086e0be4525886d0f46452a10bcc2b114e32ec480812d198a012a0c1c14b0be2045c2d792971b822bec22c80c503062bd41718af30ede4b6c7284183942e3a141b481831e6601dc476806d13c226fa0a5c21715ae052c57d811710722b9403b86c3078b2a841c288148297085c56b83c5156a0b8c22e8af50b42279c43289e510ce278c4d289e111da047c5508af30ede202c50b83d106ee077c4208f51086e01b417b82f915ee00bc0a5867d1c962ebc1808e730802086413d8f2310da23847b5852100f511761718af30ede0f1455a821715ae1fdc50b870907a2490c4f089e313ce30ac4768dcd1ce221944808c3f1ca22d0c10c895b102a474c1b48aa11e6645a47a880d108ba10044878782902b1fdc4ad8caa8ccb16bc94b89d90c510f1610b958715ad085e10b948915410cd63618ae4842f199455a8381078a0cd410b8afb0b121de641c8f90866b199455a821715f600ec0f0833513de20e46948076866b199455a8381066a0f166ee8ae4866b32ec51842178cca2ad42b182e315e631142d98ae508aa0cd457a8de90e121dbc0ef8a170c76085c4bc89b513c219dc5a1922523660f5443642178c6e18ec384867b0ede048450b8c2b199a32ec6e68e51178e1de46d5845f0192034c52a83c5042e0a7c44043358cca2ad4622833503be158c2d9845515ca0b8c5798a1700da2bdc0b5867d13c2279c1b88e3d11ea219431d86370fb61dd219ac665156a31142d98ae505c62bcc7c8876f066a2032332c3770cca2bec1718af3142e2a3c52681df080624544bc89ef0cee39fc412466581aa20ac692856f15ca1fbc6ee836907a248a22d0c2e31c0a2bca171c2e3156a529438f8b9d00ee20e457d8c45070208bcac385b31b0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3545534233908e24ea0b5c0a506c101f6017958902d500c601887d9225601cc02681d500fa078430394890466183c6ff9154846752248958073009a08cc0ea807d03c2154412880b709620c247838aa484a300c41c0912b00e6013411981d50d46159c11783bb065219e413a407d806244ac1898073009a1544303825104ae529403e856f018a0e046e14257805e08cc0ea912b00e60134a44860702d6279443389e1197633342a8947304d6183c44484910e120f2c1334251806244ac18981d500e601342a886070e4e095ca44825104e215bc062924a84e344ac039804d1296333465b89e1261209aa12bce2f006109461c485510c0e0eec954881109d227844ed89e5199a32ec48d88670ade15b42e985d70c1e442c840843d0a2d076e2199597039e046c4fd40f78cde183c2a08daf21c501f60ea8607180e33344bb89e10ce24b54710403184e2094404784af04662ae450382710d4609448958073009a1544303803115765054341807d16c2276c46184c509920c2c1868a508063076c7ad871f0b6601cc07b8691064e1b3c12b8473006246ac5ca44af84e2094404784af04e23c944f08721060208cc8958073009a154466688ed11ca3f946bc868304260c9c55344af84e209441198301128a023c5524271a25601cc026823304a21624138850f0c0e148450f830126121dbc1e8836b21e6251428e89e113ca38fc06280d7019e2a94340867f185623e443386a70436400453d85a103a212bc8164521a25601cc026823304a21624138850f0cf60c0428ed12b00e601342a886070ede3bf2287c5510c0e2bfc50d94b30c020dac879894513c2276c4f380cf11f2239448d88650d0a1a1c4258847113a22cc25785d70a1e069c200935a8a1f043c78d8506895f227431886350f06043c8b5427184a21624119912b00e6013455c8a0727722adc2a8860726121dbc384851d13c2278c6138efd131207bc6e68e712a720c3422f84610012212c4878377127e1e0c3cc8635099a23ea128d48903aa09441388de9156509c6128912b00e63504026426b8dee2b9a128c233225601cc0268551154a2a641808251154619ec47289e12611094654c8301046607548958073009a181c35187212a8a34441e88e3f0a420942119d4890ac616a40ea912b00e601342a886070e3609c4351868f04d612bc1198d11153e27844f28301199a32ec433852511c909c6895806d291216a40ea8073009a15443038a3f0ad60c7c017816b11f627844f189db13ca333465d89a51236219c444856f0ada175c307927b09ee10f428780a704ce1bdc4488897176a1ec4138859e8ad744ac03694890b520754039804d0aa2181c527816b13c2279466688ed10ce15bc2b68dd9153215ac6bc45a9a25613b62d984930b460c3e41785de84a31544303856313c2276c6668cbb123622242b7856d1c8a09442e985d7014e13b421e84650d0605e4528892311ca22bc182830f15322acc8e0815484eb154430381bd1c0227844ed89e5199a246c43388890ade15b42e985d715a213dc053843d034a11945288923115e24dc3a58507099a1e7c13a8e4a8a4b438c61a8be31e39148610983268a1f15444f089db13ca333448d88670ade175c6ec927b014e0362283c0a702f20552279c15711621e0a267c3810acd12be54c8ab31232256451844978c6639046944433832a079a202c9591976301c4f78d890ade117c3ff43d582ce0eca1e9c797199e00ba1e1c9ed124227bc66685ff0ade05e42eb42df899e3f7a168c4630d710abe2dc8caa8297029c2eb406f908201cc026806f02960abc577855705a2570471e8aaa85a317c486784d0829701bc39280731bb616cc0a5847520f60964332414b8b66474c3ec8aab146e0b4455f407189c61d5a037c07329122aac1e19489155601c458682df0f461e5c0a5872500e60134515880906d228dc6028abf05a20c0403783d303c2351c48a891311f2240c4788a39107901be51b8aab14560abc577806f0aae08242fc881712c21f5c432885e87a701cc0ed8b8117120c6c6648011082a0a441e9923685bf0b7c4b143d3876202e40b08f4d0c52370216fc2df0242052c51b8071160a2c3438487251bb60e0455f82d106d201cc0268a2b07aa11ec29289931332266c6e68c5d18aa219c43289b512021f6c1e990110c5a18c431a90550f0603ec5bc84fa87a701cc0268a2b09e619d4436810121620f4a1eac5b30242168c5e980310cb6065c07d809d1a16010c91b812d03c2228c5ad89c085bf2c140388b0d0e1201cc02682af15de0824082895912ba258465d8c5d1ce222b44bc901109e60b7c1e9c121160a01c45869587157e551451b8901004204b20a5c07329122aac0a583c38b6616e457782df89a20b7a0a5d48915562c4c5828071161a1c94039804d1456202401793e106d228dc1c08abf05a20c042b183670aba157c0a5855715dd052e2b18301160a1c249f08b130cf628ac2c4837718ba26846fa912f1eca2ed40f6814a86ef1c244c989b318fa3b74487884b21bd0d9e384867b128223046d988e72302264c4d989a52a7210ec48f8edd121e062c02f4071a91201c4ac380710fb201cc268806e80e328dc5558abf00e20b441a5c49322f64dd4417861280e32aac577834b0d2e1edc038434b80e60d2c26885b9009a2bbc2ab8abf1556) (ReplayFast.packedGroup 6 0x429460a8af308b2478a24fc819093d18660268af9014e2b1c1bc817520322d4c56b8575903e127e64d828b1d81032e0268af9014e2b1c3868379166a27447388b43171e285c3cb87bd07321f843f18619034602642a48547149610e43c182ff079e0acc0658edd10950aa657e804d15f2029c563833115f62bdc386815706f22cd44e88e7116862e3c4e58c5f18ba285c1dd930f09d20aa43cb83990fc21f8c0d1854705f2292c3c188c7124a12bc1808edd043e406433d86b5087e118a154c04d15f2029c5638ec707ca0eec57e870d06f22cd44e988671396317440e82a90cf21a4434e883715e6028c31686b508b2127c56b83011829127e93d8a448553029c5638a6f16d9055e1988afd009a2be40538ac706f2285c3868b3513a227244ea8b8f16b6219424f815707ea105420b8f51151a10bc2188da514fe0bdc3e881d70a2a0c0476e85870f0621e415980a5201d055e24f804d15f20de459a8af715f6055c180804d15f2029c5638afb261e13a41f189cb18be0de450b832b05522b5c7608a2285530aa44e58c5f13924064255877d0cf608642ba4157809a2be41bc8b350e1a1d740538ac7103e055c64d828b1d822b5c1808597814e2b1c31c8c9a82af013457c80a7158e272465b8b5b13a22e3c4e58c5f06f2285c3cb882f0f7a0e6430c809905fe0acc19582a90a1e191457281570ab602949308b3d0b2d19161f8848b170a1eb224fc04d15f20de459a89d310ce27245ad89d11ce21c343ae8af715f6029c5638a1707760f341e7849f103e17c419187970732068c04c82ff0a1e21b46c343238776013457c80a7158e207c2f88379166a272c6038c9b05163b0456b83230c73013457c80a7158e0a441bc8b3513922d6c50b88370c5a065c28789b715c9127e1e783cd0776013457c8379166a275443289d310ce27245ad875d15ee2bec0538ac707ea0c042c3850f1ada127a2bac87f1185127e20a841714fe145450b849f09f61e0c0da81d71a9e1f74339449f882e0e643ae877115e61a4441a43318c7215d457b83d1009a2be40538ac706f20cc44e58c2718be2d243ae849f16522bca31cc3d1009a2be41bc86388aeb202c02685748c73013479c8af88c4700e43d6461994d60c6c1d983b102ce0a4453f460d8c9a19244b7460b8d22399a2a2ccb716b62dfc1b287ed0fde0c2c1868aad047a081444041338d3e1a743a885350a6604cc2f742478c42091a00dc69f0036297c55a80a70a89181e02688448ba344a456345c78a7a45b4331459f809a210a2bacaf905061ff44e58c2709a234422b8c1d3020204a22b5c67f14b105f60be85d08a8b28a456344f382fa2df2261d59713f112960268af90e1a223c57a868f24a5127e2e38c5a81270a4414580930022134c44284c286db26ac26543318506080a18ec48f0a7d0a0e026837315f1085e2dd82172a09073611781cd0505093e0858880849b08646d0424b88021e0a0d2c9af06160d7a09ec13d15ad012e436804b299e19da0abc4110dd21b9c0f592331101029e1fb83bd009a2be41bc824b13aa219421883031396317c196817f085e018c69e8903142e0e546e581ed034a029c16388df02ae22cc45a88c90b3e192410f85450f3a1aaa125c04d19ea2be20d8c3bd0606245448988ed12060cb41ca8dcb05a606c4053817909e5090e3438846840701343fe8af8837b117c3568033118504f60268af90ac61dbc38787f9168a272a081c57124620362050c8310141038eaa2890b0aea00c40de40a18e2a1a3c37e848d0142462438a868f0dfa0fb498981c9037e06ac63880e3008e123412187150d1e1fd405d813d027e092c24f8cfe81c7105c37e847b1042187403983f52a8a040c41c94f9040627741de80e284070cc43178ac681c73d7c5ae80e32649040e20b88210c3a01cc1fa8102837b55147af948706da2d743fe89cb184e02cc0de8ab4820755144858103006201ba081c4d11ebe15d4081836d1a6a27720d5c7150d1e321c23a875d19fe2b8c8da85b90b7630242f1831d0efe46bc12680e50a5e080c1fa856b0f6e0e0c0d5824e84071c543478c87063a1dfc8da85b910761c543478c87063a46d42dc82030bc62dec3db880307da4c4c3038b571ee50c7618e8383049b1c5423a8cff091a12941268134863b11d460485e30e2a1a3c643881325c214bc18e87f48c0f1c5423a8cff091a129412687028bcb1794724456b8be218647c888070ad62034300c9e113b623e45fd882729591796a4784e68a5753f414b44a588ea1c543478c87094a3924295850a8bc71a5447545d18afa160423880e500d504de30b813706361bca2e3cb65117d16c61df886d0ced04de30b8137103625fa2d4cf650f26132402f456b962e367c555452791ca2162290c37f1e7a3bcc2da80fb1a962bb228ec7a915bd145e5e7895e8a1f08f41ff835e8963275443289c916b610040d38430895f1c34761436d95522b3c56f8af9157a0db453b41cd839a4e1a21ec3730602272c62f832d13aa21944e48b5b00c650647a8858b014a43220c4c66d086e062442f44338f7e065a1e5cadb00624b2a194c30122d50c9e2a485f510b90bf62c280c50a4d09d63858da51ab2547a12bc6450b02095c2c14271803a2a7450485b084cf004433185a524da02742c0858305fa443212bc50d0c52064c5c342519576)) (q (ReplayFast.packedGroup 6 0x2bc06586b9087e03ac218843507761f7479040eb8ee21dcc0ee8b150af20e6c0f987b081972cc44e48b5b138202bc07d8eb307ee275443289d310ce272c4818563042607ac0ab84390f6203ac2bc80cb03ba1f6a0abc31501060d3481e89e881d7002445e40cb815e1564534810d0b1a212c2bc87830a8e0ce2025c04d15f200a455a8b31139625044ea886513922d6c4e88e7118ba1a8c4478a17243a368435a8213087e012c56383f7138235640d280af01571ec48f640a789ee118a025c04d15f22cc44e98c5513a22e3c7388563062627e406280ed1542077c2b8828d025202bc3fa85610f4e1e0c4878af480532bf40268af9142e029c1bc8ac706622bec0558af5060200a4351888f01962cc456b89c901d6230c0258157049903ae0268af906f22cc44e58c5f18ba2cbc4e9886718aa27245ad89d11ce22bf457a8301014e2b1c33c867d01ce2bdc43e8a291d82055c90e846715ee0c040268af906f2285c2c28c15018a0eec1e7951d01d62a840ef857110da465c33a85290f69012e0268af906f2029c5638301166227245ad89d11ce2272c62e8a170d46223c0658ad70fd6055c90e86b5087e012c57b82490d361a640518009108e22f491989690ee909260268af90d46223c1bc8b31139631743f586b508b2285c18080cb15ae029c56387f50636092430f871d0bc909260268af9014e2b1c18d86a3111e0de459889cb18ba1fac35a8459142e032c56b831f0b0a15f460a83bb103e312c2dd92d28097013457c83791662272c62e86b508b22744738830113922d6c90e8c5f165e274c4338c55014e2b1c50b86970f6e21f47608585182a03141dd83cf2a3a03ac55081df025e15c4025886d12da19d20abc75d0ebe2bdc34b87b716f621f43aa83a31525032e1bc87fd1396317462f9019165e055c3a280cb10fe15e20abc3790ffa272c62f901918ba1c3c597874501961fac2aa8a790d69032e3a28c5f180e25047d28a7d0cfe09242d08cdc80532bf40558af506622bec0538af304b6032c2e88af303562bcc61681750efe2bdc0268af906f2029c563820313aa21944e9886713922d6c4e88e711396317c603830115ae0a3c6a684b1042600a40ab806306460fd415c88bb0e2e3cfc18d4029809a2be41808379065a033c02a85490c0a19bc33b862d005249fc1fa8427106e1e5c3f24029809a2be41bc8a17046a00a400f8a710c6e25b42528ae4851f013457c8ad706f22bcc10189d310ce27245ad89d11ce20f340ab85490c0a19dc212842d24fe1ecc3f2415795ae013457c837915e6080c4e48b5b1396317c3478301142e12ac2c582b1119210e40ab87b10386115424c8135289e08d47878f8882af0de4001821f163d032e0268af906f202ac57a8af315fa0cc457d82031396317c1808a1706da0a3c274829715ae0fb41e6815701950fb60268af906f2080c4e58c5f0d1e3534154c213193d0a5e0348ec108ee207c1dd8c14851f013457c80a7158e0de410182a9051e272c62f930f103e0a5c0d5878a852f207c7438193082a20c41db829706350db605385d115e50c8e0268af906f20f34311832c84b702ac57a8af315fa029c1988afb0eba096c1548af70eca1d8c2e880cb809a2be40538ac705520de410189cb18be0a3c06582b107da0a5e14b93848563029c1c18ac6852f0b34226801105ba22fc20b83bb23e620da065caf7009a2be41bc820313a631544e58c5f0602029c5638a170f821f0c0088417126610e40658ad72032162c42381c308aa12640cb85ab01f604546c88aa0851f1a3c1588297051e01a403283e30f82207c00888310f16032c5ab42b18572496422884990b3a507a147c68f270a0a5c158828f0da90aa63db816d270a46ac38b8f3484b71d740538ac715e61a3c12d8af70f6e05b43aa82930146114c9c2425b95e61d74180804d15f2029c5638379142e1d943b182031396317c0ab8ad701960e0a0abc00500060de480c903722462982065c68f08de3972055c04d15f20de450b80cb02ae1c3459a87990eca1d7c3b189d1139239c45c78b5b1bfa0c04976844504b63b7411980af0156161c1598401079e108c43687e684671ec446284ab043e0f3c2574157809a2be41bc8a1704660c1c0ab4233809a2be41bc8a170e1a2cd4976879916ee055c4e589d10a92151c00280ab134239c41598f6503160f3c1b641578d061c3459a879916ee272c4e885490a8e26845c78f650e6a37f45b38443099607cc11940cb809a2be40538ac706f22bf450b8af702ae1c3459a89cb13a227244e989d518be39c45ad886710ca2d0c06583f5082a105c5468a7f0a2a0c042c3927f00c603ec11d82a90642250447f8ae526c60c6c1918c5b15e50c8e4a08c5d0d6a10fc30c43218d0a1b843d887e10a9212aa154cb3513921c340578107118621b4370919681972bf40268af9014e2b1c1988afb15ee1c340ab8379166a27447388b4313a6219c5c789cb18ba285c1548a6b0196165c1e683cf06461dfc3c2878715e619ec35a86b7121e11641908941087e18642ad855501462b9456b869d05c62e2424f8a7f0b0a0a443e283b48c3319ec35b82190d6a29ec52287b100121e0c45e84ab0c7613da2cbc3010196013457c8379166a272c62f8c5d0e1a0acc30c863915ae033c5228af30efe165a31cc04d15f2029c5638379093e) (ReplayFast.packedGroup 6 0x292c1b584370fb60f3436e416d83c22b3a0b5c2310095055e26484c5150104f62ee86690bb504ae18489cb139227547ff894116b621942ab855f06be2704425889d11a208fc03a8f03223e043a093cec102f9040e109800e81d70de490940e98f3e3a4a073d0b10ce212ac0c380cb879e0cb2026c66f0672533c255404b8b0a13e423b86cd29a100fe38687a3219500a60148891006e03640c293ba806f02a40b5402991361d2c88182d706c9006e00d88210b3d006e303801b15e600a455a804d15f2285c01b8ac7007e0eec00584e9009502be11384770c05012e1b98b2b06120fdc4e589c913aa240c5ad886513820e541cb8431085e0a6c0568b14808b1fcc18a833b134d00fe57e803f0fe60c540228aa103be013457c83f706e6285c59589c913a627545ad886710ca270421a87db086203ec328810105f20f0443686750c5a427a022c287045e26ec616881f0daa11b43c5403f807e013457c837d03be08bc1a680c507ee080c4e489d313aa2d6c62a88651d6604bc21a823500860bcc3918264806f00a455a801b15e60f841898037007f0b645504037809a2be400d8af300522ad41f0854315ae2cac4ea886506e60e244058a170242077c01f8037054610d41fa8c412b2e010611789f8807f077c090804d15f22cac4ea886506260dcc21883f5188208bc8e24037806e18243028254806f2cac4ea886503be1f6c4e9886718aa272c60386770a8e152412a81850ae63aac2b8843f0e5e1e0a00dc0370036013457c803f15420df457d84d11c3d00de0268af9007e2a846cf89d510ca274c43389c916b6077c1be8029156a202c0208313158e0fdc75989c11aea10c421a82c902020efc01b8dd90cee146c3064041809a2be401f8aa11b3e275443281df06fa00a455a804107760f84022843080831a8c0268af9111e202c00d804d15f200fc5508d9f13aa21944e988671396301c0ef837d00522ad457e8a1700961d743b892c7103e17c43af89fd0cee2bdc31685410fba10dc21a89bd07ea2b1c12a820f188202641488a6b030a0e640088093063a0102025c01b15ae013457c803f1542367c4ea886513a631544e88e71139631740ef837d00522ad450b804b042622ac1a680c5025203ec04286b508c202bc22a854f0aca27f4316896d036a21c43268af512e62d0c37640af92823e8c0f7860914e902163f586ad19b9012e0268af9007e2a846cf89c916b6272c1be86a315fa547c6d1808515ea1fac3f680e70e3a0a940958099008b0fdc563403f809a2be400d8ad700522ad401f804500961eac57d80af158e0c4c1f0837f009a2be43518ad70ff2272c6038349068e031407482131b461fac04285e70add02be01f801b15ae013457c804500961fe44ea886513922d6c4e5890318ba285c1b9830907ee2704218842f072e0e540d281dd015a0a6c46f87691629012e026870f15f1011600d8ad700522ad40268af90eba011438586af0d4a2bd401c8ae506e64c0419f83090be213446908ac6808b2bf40148ab50ee21d7401f804d15f2006c56b87f91396240c02286790fd61fb433e80e723fa2bdc2f884d11a421d54563826d2641011600d8ad7007e013457c87f913a6219c4ea88650506011422a804b0aa6153c2aa87ef13922d6c0908a1709621dcc2c5889f108e043c1b1823b00722bd2025c1dd0c12298a022c2830036013457c8ad70ff2275443289d310ce272c603803f024200a450b8fa512820034185804b07fe1dcc02281dd24f61824918867708be212c1a1404b9f4a10c46d281dd008b162c53c8895020500fe0268af906e600a400d813d15f62ad41dd804d15f21a8c02285f1103e00dc1df82a7007e54540424037809a2be43518afb00520eec2f8888f103e1d7400d8ad70c0a18243fe89cb18ba272450b8255095600dc4ff86810c9d00de46c88af009a2be43fe89c916b6274473889cb1206317450b80370d6a117c52440378fda19f41fb89c1243a09f401b404580362b5c0268af90ffa272c6038029156a04f41dd812115fa02bc02280551f4a11842aa857301b2225448483db15ae013457c87fd1396301c2b980c508aa012c18a93ca815f274c43389cb180e0eec56b83c1030a49ec56380410c5a0c4c93485b507e2168c2478010808b006c0268af90ffa27245ad8029156a04f41dd8121142e011412a858b0956225405780d9014a2702057cad7009a2be43fe89cb180e285c2b7804110fe07a4025831501be4f2a025c5b5009a2be43fe89c916b6122c2d380fb1381011600d8ad7009a2be43fe89cb180e00a41dd83bf054e0aac01f80c50ade1fac6d0403f956a2b1c18993ca8037181c0268af90d462bf40148ab5111e006c33c87ed0cf619f40738af515ee1fd437d837327ba0c5456389c907ee2d6c7c78361046a4d5c928865108a611340768b3302d9006e0268af906e6013457c8029156a2cc44e98c5500360c2c1848ac7007e0fd41ab804513f233641098ec1024e3682022c0c501da35dc550403f956a013457c8b3113aa21944e98c55007e36841098d5913f203140768aa1043a077c09788cb10de011201fc75d0ebe348401f8af68037013457c8029156a1a8c4478a1700961d743af8af7003602bc5638d21007f3b04145822b007d02be3ae8b31139625044ea886513a6219c4e48b5b120631741fb8eb31382))) (q (q (ReplayFast.packedGroup 6 0x155c03787f7104627bc4f68e0b1c1e32ec472892105564fbc2cd85d70d0232bc085817b1501071634e83b50eb22f14227857c82bf057c5b1419f802e295c1898ab300e216f40a6806f0d9243ca0a6c47d103a3b0414583b4826f16e40388111033e05f202cc2070731005e08880711992005c02c816102f901662d7819e802f0164664811100e2005c03582b1026e05340bec31b1be228a20a6ccc900b2005c03582b1026e044452b869d08d6135c1898b9b05c6518c92a92d30932004408a8bc30866171a09bc0b914ae1a7426b8210802f016466485af00e20a2c00b857d1b82071408ec7f30636113ca13401780e216bc02c801707c60a2c034811d23320c6c5b18628823b01c42d78059002e0f8c145806919920e9409b8628802f0a2c1d883b50fe60c6ca138b6308a6005a02cc5af022201c439f80590e861d0485187f514520ed408e806b16a605340be819589162e6a0bec5af089a168c2f08728829b16bc2be844d0b4610cc420411d80ca3a1c0a64111823a0a2c08887f3063605f42d7819500b201ac0cfc46713b101662888058832b1d4c59b84d713b201aa0bec11d02220c6c3f9828b02fa1d4c59b84d700d616e44ec417d823a04441d783a306361fcc0388ec702be0a440e4807f033e11340be8839093e2d4c32e858504fa06544c181ce82fb044418d819f089a04743f980711d8e057c2dc817c84fb16f423e419f823a1d24088819f0635072608e874902220c6c244819f88ce238a0bec57d145a14442818752822301c4763811d051604442dc817c822301c40e483b307763b1c52b811d02be006c148828b0be2067c760806b00de0a0c03f828713d20ac407d8111095a075441b807704fa2042147c55722ba1652143c11d00e20a2c76081c914ae0a1a141c0711d8e04741458ec103920ecc0cf806b14ae022c141828789aa163a141c2c913d1072608e80711d8e295c1458161017201ac0e4850d04cf16e42c141c980e23b1c52b8177817205da0afc2910516057c46792f3002214d48de85ed075e295a08ec0711d8e047409b87f3285a0c6a09bca5701ea0ee208ec0711d8e047409b81c594ae02e41dc4137826e047403887f306260c6c3ad844f0afa16f496990af141504de08e80711d0e04dc0e28b530c5107167638c9b0eaa4aa498787f30d3a02e42c7411d82ee047409bc5110a061d5a08ec07102ee3a1c08e8a29255e277c3148584823b01c403587f31e5a18a40bb4071823a0eac1d681c514ae332407a80b902c20a8c0bb813710722d4c30f8e4700e104de08e83ad19920eac52b80b9038a0a8c0bb816101ea04dc31484d325a21d5a0bbc5b90b0104de08e83ad0756295c66480f5017205840e282a300de1fd434b8c5b074206a403b81370eae1d74968806b057e0d348c986c7062d04de271925f0a06161208eccc9026e047452b869d075205dc20e82a30eb6114c26e917b0352198a0bbc11d14ae0ea41ce82ff0d3a0a5c09b801b07ea072441c8f9100ee391c41389ed12420a1c0bb85f110324f5c3aa87590f9a130422985d315120dac0e38235176105de41c8077104e27cc43389ed124227bc47c88ed14ae0bfc34e84390712547485281a109c20314aa2826702de0cb419782a705061d6c3cb81770c1d0a0e26082830ba50a1e0df81990b7a0792133c175034213840629545297251ac1b0816f0bea0cb4916832f054e162c423810b01fa2a7a0e4c11d14ae0ea434e8137003601bc0e4875b0eb21e5c151875d082e139403b41c980de047452b83a90d3a0a5c09b801b07ea113c26e81a900ee07242be85830be20314260801b21e62acc54486431322356a0e4c07700de0e242de81d52a8a209c30089f31dd6219c3ae87550bee05bc3cb860f07ae05da0d4c417082a01fa08ec297026e006c1fa831b0dbe28a434b81c90ea20edc133828700de06a47a6841709c614d408e4287877628a434b8839261e207403b8501050e4f642c2954513de03140b788ed19d9099e18d8a2903921d441db8267261e2074280929684cf16bc18d8a2903921d441db8297026e06a47a68415032e46ac2d141c994521a5c36f831b052e04dc00d83f50392105c20a8011107201bc419811d8bee01bc08e80c513f603848798bc315660aec544862715310476037867913d203ec5c0811d0b7a1f4c22c8e6f1572384455b41c985ae28a418d8e47035253c47608267002207249f880e516a654741cf875684cf0b9c8868b710ead06a6723831b052e04dc1fa806f03520a3c2d7841d04cd0a3e00d807703aa18042fb8d1102dd06a618d80e1050e27a439481c9051e06a216bca290d2e0a8c20b916c85930ac408e85bd074e0a1a158c5af10a10a5e1898a57199238b426a89e903920a5c15182b1073e492a158c5ef0eae4b4495442a3873248e214bc7510bde4aa428185010b0904de0398cc9026e2102147c19f07e50a1e2de834082ef18cc2ab926713e6247c2e985d710ce27bc453832527f219c433781771f6613ac45784aa8507155c307427d93c2279465d88671d6a183a07bc0f70be6183a132c97912ea32ec5fd8f1f1046096e23d83d2849b1a743a38161076d03de2f9926713de27cc6668cbb10ce362422c80f6849352245524231860605444728eb8841f286c3848bec8407075c203843083d3008c0128332836b15f41f58584830f) (ReplayFast.packedGroup 6 0x139205cc0b913f60b5205cc0b9063616bc4f480e5138e1c7c08b80c120f6096431440b9a25202e416a40f586022972036c06d2b0e03e4420806d0696005c061813500da047c07c801700de006c51f8eeb13ca219c4f081d501ea006c5448ab3056e2a6207ac3011976006c2fb826b0c1e32ec07a4135835601b207cc06d023e045c0d580a1aa8a20e403b8017005e024466989ef11f205bc180920513ea21944f689a1197623b400d826b014203d62ab820911ca19f455340a186022f9c5758a9f176a250c2018063151a48841678a1880db01b4018806f107201dc38d806d010f18ac018806f0076005c0178403104a27cc433801b0aa20e243fb85f30c66376407a80cb23ae2a62036c62b0036005c5078add00da01bc01d802f15620c041b5808700ee100c504920d038e27bc4f689f5046a23b44d0886500c62a340508ad9002a19f48df8bb5096613140f985170b150286030813508aa2b5423d8d82810f01b4038c83900dd01b6315880b00da13442768455010d01b6405801715ba18ac03b84d114123c4a00cc0a108d20c6c1d84017802e1f6407c4017802e0064037803100e203e42c48a0f0c56006c268838915620c0468883d106d643cc4f089e313b627944f38e3f11f23734738891b10ce21940368adb0a1e047409b83f5028e18b431888370eea1e0c3cb88c917ba22c4283814b029a1fac2ae83c729861bba0a6c8e50bb607c42248846829723e41b583010006157c05288e51bae19ec36d8e09043d051e0a3855f0295051e1b5814d028e3dac0ef85490a8e061a0a3c14701b505360ee81790ce610dc2eb85470fae1f7c3f5855d078e1ba20a3c89115a21d2a09bcab106d63d7454680371ea2036c8f4810e823b069c20085be81f3005c3158455003213440378031010f075456a8e3d12f501c64208019802e00644b8811d002e01c441c8077010e332400c803b07760f9409b8a290d2e29cc65f89ed124218ac00d80f90292456c1388ab081f30c6c07c89e901f614e43724137a61e1a7426b8e390fe904763fb807f002e18ac319801a810f01c42c480190076005c315801b0be2207c1dd83e5261e20e427480770806021c41388250f2e0cd434b87f507464aba043c9f510ca27bc47c88ed080617e42f98a0f15623d74180836b00c62f04196820309f622748814071803200ec00b862b00e2021c2f8881f077620e4088c01b028e115403b8cbf13de32ec47c8595021604343fb8caf13ea219447685f315620c046a6836b0966056402d81f1003e09a207ac62b08aa006c1c487f70196218a043c839010e01c400b862b08aa006c1c487f700ee032e180836b197e14e42598dd313de27b465781f711da24842eb85d3015a06b422488471166141c0658154810f01c400b862b08aa00ec00d872707122ac4559883900ee06444f5808707be08b44f689f30786042c21d892110ce24f203fc83915a501c600b862b0ef1016e36c801b00ee03d44788070805721cc24e401999922dc45a9815f02ea1dfc3ae803b002e18ac00d883900ee059c17f831b0032016c088814d092a191c20991c7197e16cc4f789ed13e227d42d388f9124239c443280fb023a3d7200cc167063610e417f80170c56006c41c807716a605d43bf8b710eba00ec3cb874302ee2e2c00c8b4722da04dc015864708f6208c4f789ed13e227d46e689211ce2219408e8d028033005c315803b1072059c18d843902ee1d0c17f881916e22d4c07a87bb00fe05741da81bf0342522400c417785fe022c29e853b0f7200ac07a416799922dc45a981618fea057e3f9824c80b72d4c0ba877f0eba005c02d829100fe068c514814d907200ec31581110fea0bfc09b8499238d04de00d80770c6632fc4f789ed13e227d461588f9124239c4432811d141e2ac456c8adb06d6143c38489010f4221b43f0411d999a23b4615801b0aa223949dc811d14e6296a08ec01b0d0e083c33d84db080614e41b58dd30bae018c05686db0641044621c80770036044407a830129662ac455984df1571044624691c681eb3e4422a8077028632fcaa289ef199a229c47c8cbb14b64fe454a92050b2a41b41ec405b802e18ac00d883900ee20645a98b71007613d45c5875b0982114c3fa805b076a05249ff84551f221774490807193da32fa02dc62b0756016c0df883f034200648e3814280b7016c382802b0286079400c81a08057168c2d585b71a15005e00b81110f2e01c4664802b023a0c6c514816101ea059c3a68399076204dc2f883bb00ee3e440a6861f1c1e01ba0a6d30f0c5104de664811d02ee00aa08ec02b00e2295c34e83af023a1d6422781371d0e42b209bc02b14ae0ebc34e811d0eb2113c26b84c11992057c1898149036a006c00b81110f2e17c4314883900ee3e442ec929910450476038802b14ae0ebc08e8e8716a614443ae801702221e5c03785f103aa18a47058b1a823b295c189802b08ce16142be818f07d500ae088807102fa295c189811d0e860ed4160802b16e204dc235846f0f2904de2c2857d03360faa08ec071022205f452b8137029a099c235811d00d505366648071022205f40af801b026e295c18982ff0d3a10e400b8797018a4b4c2de814d00de07540cf81c505161d3c03584e908d62e6c2be8b7508f617c40bd87b721e62adc55c87090c2905ee23d879700ee)) (q (ReplayFast.packedGroup 6 0xac5398077003a02dc071806128a901de015801700ee29ccaa286550b663d7c20f84930cf21a5c2d385a32096250407d862d02b614e437c40b7802e00ac03b81e10caa3d7c00e801b0c6651844fa8865079206ec3d0867b0aa220b2050d2c115a9027e1fe8fe280ff28cc03e402ba91200aa017c073003500ae017871f00560e04ac38567045e007479b80a0805f01fc05b801b013e00c4037802f0aa200ac9d7801703c20c2447289ef10722d3403b40b78056561c00e409f8b8601fc01580170702561c6ee8a9d08aa3e744cb407f8056005c0f094892b0e007400d830900fe027c05b80b9153a0fdc542886b0fb22b5205cc02b2b0e007400d80b7291201fc2a885f3002e0784184883900ee19543198f77092e209c4f789f3199a23e4433856f17aa15b42f58fdf034e2b4401b812308820f1c55240b78056561c00e948900fe027c00d801703c20da483e85f30aa2377441c80771f223ddc05b8a83080a19eca39407f80de01fc018907c813f005c38f809e814301bc2688ddd0062005c0f08c3113ca219c54e81df03aa19c2047c3151da6122c26c8bd2810f0774170407d967217d42ec402b8fb200aa036c735172e1cca015c06d00fa005c0f08a1307021c6c41c80772b0e2b54a648a9f0842106c0ef8371010e18b47c9863d0c7e024434b9273054a2b9c045802b0fb6366c04787830776152430284610ee2290c33b8c6703b625e4064834f185621ec50a402b80ee005c0f08915122223e45fd85eb19a6304c11a8797091a00aa047c37103be1f6c5788d9a810f0dc40ef8cbf13de27cc4fa88f910ce2194910867521621f6c6cd854715e101fe0378031002e07841fb890a80fb1f64a64806f006201b400b81e115aa2a7c4eb8369108201cc4a8801a80db005c0f085892b0e01b403e806f09a200c461889e111f25324af8407d80fa1c4c347816909420fa4267407d8b12561ca64806d08aa0f1400b81e100fa41e454e407dab0e1c646028589002e0784036801b08aa0f1436c87f70be601fc03e84a907a620e403b84051d6a208c657810b13da3ddc116892116b101fe036801b0be653241e287f715463764132807e80fb01b400d85892b0e532422a87f700fe17cc38c83c50b12101413280f704b6164a036d4c900e601dc1e2801703c234a44f9886713da240c4f78cbb11f233342c4958700e601dc2e183c5002e0784af88031186a153c8118a3124fa49ec0378f77021615ac0488aa30e2603fa02dc0b300e100ee100813a802f005c018806f010e02e200bc0870c56006c047845500b61a8c0368017141e2b7456d807d007600bc558801506020d9a03ec08f010e01b456d801715ba283c315801b08aa016c4e686a300de28fc01787091f3a1344784933911f60d9c4c4807d13c6276c48989b3098e1324185835506a208f44d2891b212a017a043c05b0d46021c01d808f0b72474c0504087811e032c509801715d6016c04386a301861c24060801b005e158c03689cd00de072c364933913c2278c4ed807d131226cc61589a52a72246c4d78e090b51032e02d8087002e030c060801b005e158c03689cd019601bcac385570e123bac4f089e313b630ac6e688e51ce22694a9c891b17da39448a48edd06023824487805f1575032e02d86a3291200ec04780a08183016c351801727c2021c04787f70ebe2bac060807e810f1fdc0658ad300e601b40478ae90b72474c41c8086819701b40478ae90d860922043c5e900dd016e3fb805b15a601cc043883900de032c39085b9219e271c23a82591459032e0478ae7147625944b58aa2810f1fdc02d8ad3010e00c403840878fee016c5698ad91072023c0398f9d15aa11542688e3d0c95016e036808f002e20842018c7900de024401d93d91f2227bc66688f91976032c22a8a950b2a021c0a1805b146a3b9a043c0cb18f201bc01d830129662ac438f80868197023c036801718f2100c03793d913ea21944f788f9012220847c8801b005e1fdc068830124fe161c657836b01962ba45738aeb0a1e08ec3418a8d12fa2a7c7a8922103be03f41dd83cd02ae21b43088d6f2665032e63c806f01a2023c036840327b227bc47c87c7019601b457f897d1549032e3fb8389002e31e40378091003601b4047840327b227b44108f910aae034406585f1060244cc8678b0081a300ec55b8b69219d030601d80170eba0304a4990cf0e3e03c2060c0170122006c2ab808f00da100c9ec89ef11f220847c887f7060249fc2c3823b195e2992047c0d1022e01bc04780170186006c01780c1147e158c0368eeb13c2278c4ed8c2b1b9a39c44d2891b01f2281c55d8ab715720a7c72887091c12047e76e85a881f3314c06840c1811e005c061801b01a2045c0378301063e28fc2d7836b07a2030450080c50b06034408b85af1702522423381a90636095a068c0d1011e2b640368adb002e2b74507862b0036162401780150e1216cc6228ab106020d9c2ae855f06ee31744d08e51178e060c9de40d1806201bc05cc83900ee1c94043408f811e02e4315801b00da005c7ad836900c21f640378031141e2b749e08ab1153a0c041e884d1280238fc87981df005e279406885bf1c961d84433840107fe0a744cf886d1ed502e64be85af017211bc2c189d90d2638b496940b9a25202e2060c06d00ee16bc00b8a25139e) (q (ReplayFast.packedGroup 6 0xdc08380b4813717e4525404382be026c0698043005e0804071814d008e1c8c54c81df100227244e98cb718aa219c096812f01f6031408b82d5156217cc60e89fc822f2acc15d91d52b7219d2069c09b008600bc0af80e3029a12a4400804713a62a6462a886703be04b409780fb018a034c559811719ca17c429740d381c600bc2d68ab10be627f431685aa813700bc0af80e30402053455c8a07013620044e889d313aa2e3c43388650e46083c2da85ad15322ac40ef85f3265212444fe8ad10cee034c31685410a9212e4525847b091610d421b8dfd07ea26f41dd8abb106e2abc1cc8a6b00e5083e4e98867139232dc55982bb23aa0f7423d8ab1097216ec2a08d491531080e8408fe8813700bc0af82011572038c0a6802f0e46434c25f85410a1241ec5588b350be60f744e98ab310ce19dc04d90648403038c22c8475236e2ac204dc72301c605348b390d3013612fc24580670a16142436b907b044a2ac4aa39329018a426a028cdfd129e264c6e68c5d124226844da86b70e662ed43c990110fc613240ff81ed00a107c63fe80e2839303dc0b681410aae14c2048c7eb0121071e31781c880a30b1c0e3404f80a2013a000c305000107a6040956483cb0204ad041e18fda2ab2047c5ad011d076e034866083ab1f0416641cf8b8618920b9c5c302e505c62e18170839b170c27341cb8b86138a00dc617003502463f68090839317cc29241c78536128a0e2c67b0489013e027849a8003000417741bf85d245d20ddc5b5217506d69468a7a811f00d4047410d821a093a0d8c379165d012e113804a835b1c2ca8f4023804616820d4c43b1405069e1bf89868343009c53c4025804a29d20cfc069268506460138a50816f196405b418f8b5a12d20c6c37f0399024e14980928307305c08e417d8c3e458a0bdc319048d05de34d8a2e82df13bc07841398d1e04e20b4d26f01c5059e1b9811082cb2c8c078415f964a038a0adc42b0ce102ae07780aa802f005c2904159802e14720a6c017094d052e00b8b3e828f005c5a04143802e0dea024c0170091025e00b80968283005c860413b802e11e209bc0172b7504d600b8f4a824b005c9fd4123802e4e8a08ec017144d045e00b85c08223005c58840f9802e2c5a07bc01715d903c600b8ade81c7005c55e40d1802e2aa2065c0171615030e00b8b028183005c59040b9899a176a05bc48f024902ce0ef9482815716b42c040a1928223c42af80aa813f065c4198f00812319fc34081628103005c1b9818c80ef272c36c830102ca2a0c4a0407386360f52038c29f160d01be00b884480c3005c5138acf1622054c0a7815680b716ec25d403187c2150a016c017108500ae18491a6803b4e542f9867b051e25044738a05287a04341a98993123e118414f8b67150e174a00bc0610fee0074569802b002e0e1441c806f00620abc56a40178056018400b81e10fee007456980b9077a0fdc54f805b1ea100ae05c836b002e078401688f900561fdc00e8ad300e6006c1fb8f5f0f8e155c1b0810b00e201dc552883900de17dc5fe90f50822239203bc071002e07841fb80b906d600b447c8f8f0fee007456980730036155c0158f5f070a01dc47286e3055e0f2a03bc3c51cf501c600b81e107ee02e41b5802d11f23e3c11a87f7003a2b4c039801b0aae0f1465d802b1ebe1c6c5aa402d802e07843fb801d15a601cc00d80b9077a27845f78070803b02e400b81e107ee018400e891513de42fc9ec8c7301022a7a00ec0b906d6005c0f083bd07ee018400e80910c6618f40168a9f1ea22f0403b402d80c202440ea806f10423e4431f863d0c66007400b81e107ee23e405c836b00563d7c1de88ed065a00dc7ef8121005a216c8818ad51f36227480c940c8123018400e802b002e52242c8401d817202441b5801703c20ef44768e8904320fdc47c802b1ebe0cb401b920503d201841e2809f19c227b44fa8865151a0074050856314ba156433f8fba803b02e41b5801703c20fdc1de8ce113ea219421782f31a8e074447681e901223a2410d88f9246600ac7af9205003e2a3443683c5046a3f7c07d8213065a03144108061070a050413185bd0e361cdc00e8110812302440308ae70d8652245514091802e07841fb80b3012234a405b89ee81230184410802b002e07547c8806f01225224a7c40b781720dac01580171ebe23e4902823511da02cc0f083bd07ee0184694859113ea03044328ede816702e41b5801703c20ef41fb806100563d7c3fb83c519c20b7c4f789ed13ea32bc086810b1ba623b448180b310ca08d400f839500de10bc0f982f301820284048801b0aae32ec05b40a199c227d4432836b077a007c4f78cbb05be042c08683f70142153c05b40c18e42005c0f0838504c6084c74440b9805602e4a449544817300ac0308ab3002e07841fb8f5f0fee02e4569807329122c7205cc02b00c252240b740918896024205bca6504d1016e02d891280ef06c45a64061802e07840308073003620842c4802b1ebe2a3c0378031290e17dc5f789e113ce23b447c886500ee0fdc558836b065a047409b4077802e01844108a8f005601bca43807300362fbc4f3886513c223e447687250b663d7c0f082af0f1e0da473b8bcb065a084c1fb927f1e363e0c062823501f60bcc2c18deb17a501862b480170caa) (ReplayFast.packedGroup 6 0x32c34187650ec604dc2c480f10eba05644c986830aa223944d188e7123e230c4a585f30f320474a1e856f03ea18d43188057000a001c264843b0bb61cf43778179059e21da02bc459018604742328923125624b402b848501ae37f44d680e283eb15442e9915b099207d209bc0f10be61544065811d01ee052c09b943d272a259c461915b129615bc0fac46502f214b206cc5d321aa19c200cc1c515a6026c07c80d901c6034c061868f005e1d7438b820b03ea1b44367852b042611640a6801902da0ef40d580f11d1215442f98c0a80331c5c34786cf08e64c3c00c420b8d2a3a9a0fac68f0e2e37ea03fc27900fd07c61dd83d1103e03e2058c0b10ad906be01681af05fe034c061875d02860c04071822f013603e40188d2107c227e4a08878b2b2e53d4034814483df2c6403741af835e034c06180f903de0c0407141ef85fe050c1f082d8838b208401641b38eca1d8c25541af901601ba0d4c5ef221a00ea0c2c0d110e203ec6c841698c122012097c5bb189d04b60ee81d70db904261ca839b0cae05443c140d38d46034a06cc1110eba1d7c09c80c281a704443af80c2816b2bac3af8ae68163325c6ec40a99a962a7a04dc7610221010e2ab88c511921d2c320859521de042201fc03f0e3a026c02180e3029a00bc0588ab30aae1ff44e580a9138a2502058c09b007e010c0a6802f2702124c4e281f1139625042a88ab1119a4dd2054c03f029a00bc34b87b7270207c437e8ab3139211ec600409b805e00fc071871503562ac40a687fd0be6274c433809b1bb22a6401c804707ba2aca04dc03f0d1e1c54071814d0ffa27245ad80430c5a0aec2498701046a0d8c07d8870812717d404d4087890e036444c8934808700fc0a681f11396010c34b8eae8087010c17f814d007e1b6401782dd1576038c55b816929262cc494289c908b232dc04385f10bea17cc55881a9220a4754559408781c62cc44e88e7101d2275443289d310ce31743f686b703de4a144d089210fde281c04980b50eea1e0c49388db0152021c0ff85d30e764bf413d40a99242301c3f780b101523aac0ff85da816b038c59889d510ca274c43387ef0fda281c0eb8635115619cc2eb8211035e082a049cb3113a6219c9428311010e024c26484c5001206ca049c9a112421fbc3f6873b0722176a043c45f09222a5a021c03f00862adc3478eae8087151c01786310fde1fb4071814d16621c3c4e589d118ba248473880431b421fa43f081ef05f2148c2e994cf041d010e35182ff007e2deca49403f81c6281c0178ab900862adc385814d1662272c4e889211ce22e3c0968087007e1e8c31887710ee6102c63e81f5025e147c23f807f155d021e09687ef05fe02d40218ab701c6053459889d510ca274473889cb1242301c62e80d310161c9c55c870b2772281c0178087038a3684a9c86b50fd211642a084f1043e10d421b88ab07ea0e2c1dd8aaf04aa3cb41d883b302ea17e40c2806b01262d4c75585130c3e2ac210fc4f103ae19b433587830ba624e451041c5810e04b40218ab701c6053459889d510ca27445c78e7113962484069880b15721c2c9dc8a07005e1dc43b981c503ba13ec2cc890d03ae07743f787831152322c3f383db0cda19ac1c641c5816a010c55b87730ee21d7409682ff01c6053459889d510ca272c60380d31016281c0178435086e0fd41c583bb155e095479685f9030a207c7558ec11561021e0968043156e038c0a68b3113a22e3c4e58c5d15721c2c9dc8a07005e0be417b82110ee21f443ee8087081631f410f877511920c341e3843b0389087e0218ab701c6053459889d310ce00bc31a867484230bdc17c80e31662274c43389cb18ba368435a81ef043a23143a581d70c6a13dc338820f8bf20092026c7a50f461c2c454874b124a029c97a87730f9e01320dccb3113a6219c4e88b8f0e164ca42f98e6908be12442428201126a24b406686ed0af254e2097c47b016a010c55b80e3029a2cc44e9886713a239c40698ab9005e145401f8483123a1d74559812f156217cc568412f82fa16b498785a3086615d2096c0b500862adc071814d166227445c78e711396034c55c870b2772281c017894111e215442ab855f15622acc096812f08f606e45c085ad0b46065c32d8433040200fc3d1875d0816510c11a8127165a0fd40504201890a24bc49a884b04721bb20dcc02f0aae2acc0698551156202d40218ab701c6053459889d50346075c31a839903722abc0f5cb8102fa16b4100412f805e155c55980d30aa22ac42af80b500862adc071814d166227445c789d515721c2c5038c7d0f2e2e040be85ad025e07ac31a81b9155e0806664891d261e049c3c3857483d72ae40718043156e1c2c0a68b3113a22e3c63e87a318f6281c1e3412f98fa1e8c63d81d7078d04b601780432772038c55b814d1662272c4a08557156615445588ab913a22e3c3858a0701f62f4c23d8c7b022f0d6c050cb31139625042af855111e2275443289c916b63174385835f04761ec449180a1178e1ae43b8846281430d7c11d8d590141034e0a68043156e2afc071802f0bee387a05ac02f0086053455d80e315722adc9dc8a071c06524c598840b1b42272c4e889c903d631744d08e712a722d6c0278953176a1e4c10e84c9118a23643a587b104f605441fd855f061a))))) (q (q (q (ReplayFast.packedGroup 6 0xc0447892610abe0804046408f805e02a45bd938b011e0c6a054c30115ce1c3c50987fd13922d6c4e88e71139640bc57580b524c236b47ff921d0abe086454b408f826e137448e4065a466042c026807080b307742fc8ce4809717e433840358d3a135c3a9401b825e2dac988400b8036002c30f80ed0069010e217843103a6076201ac01b0016187c05784e907c20eec025820b005a00bc0be80431656272465b803480872cac4e489d313aa2d6c65b8c5510ca4fe4217843105f2077c0eb81dd25462a7c05480910e1e194c2ab835924c100d61fb80aa803700d400d40318a9a13fc3de8756803700c402188190c42079c113861f1d82006c2f8804b04160194aaf8b510fe60bfc18a808f087205cc016811b00b24abc3a9826d050a13742298011034634e40608801139627244e9890316b632dc62a88670e564fe456880ab1d660fdc4e083c7015a0e6a055ca9b04122b12041c67b01dd0196018804310320a24113861f1d82006c025820b063e03142bb80830d3a00b4a9680650156058404787f482c30304108880116b6274c62a93f903d21cac0f2867b061203be1fb80a081570c4c04c839910f9019638e88d2808700c4a8e80ef103e1d74852804b04160584055858508b2119c18a834d16f6084c06080431002286c5518ae728962bfc4e481050a89010e5fa86bc8063085c021802d006200bc025820b00ca3b0430f81c516a20c54233811711c62d7c23d80c1011e20044e889c9171e2d6c65b81310e55045e08b802e826347546fe8aea823f04dc38e948f0399019640f858508e2119c1078790808700b401880431d82019401680431d820a6430f80c5006200bc025820b0ac608445e48bab16b6246c09893af018220044e589d113a631747388c5527f207a4114875f0d6a05ac3958b430f32047a0b5cec1053217c4077856302f6020c189802f1002272c62e8b5b17560c7c6d186b502d60fd420b81a502e208741db88cb04da24a40ff873a82d74ac4620826d02920892098c02f0f4e1acc3fa80830626045c09b4043805a00c40988043103d045e0e685350a6e4fb2021c02d009600c4017820b0ac6010c38e816b062a04dc17685050399010e062821116b62f243ae802f063e4ebc0608801139627444e989d518ba39c462a886510ea07a46d1822900861cac0f28b670612045a021c02f018a4ebc060875d18ba21d465b82290d6a2d6c5d5831f04420fd448e81a50a2a356410e88cb125207fcacd873b0e660b4c021422197561d74062831f2562310413682b502921f1427482290e7608942e481c3044108a6553828d15d5089648d8bab193a3df2110c5f9004a0a84455866d0fd108464e48b2a806b00d42fe420f862a2d420f1c3c706bd045e08b89c0838b187caaf8ec0811b0f1c75d4089805e0234044910d294e05c435040ed81da0842057c00b07c21e2423b80af03c61612025c04b17065412025c04b005a00bc06881c50be23b0440e86bf01ee023c1158a5709aa0d320e2c04b005a00bc0b0816d038a16b452f84f2838b034407b8557029641e20b0c3e106263484a8e878501de1ac411181608097012c76081c501da083a0e2c04b0be20714569802f0062034435f813101ed076e5c0877b123a065c9ba957a82d71e9c3fa404b80620d1402580ed006a08440ed806a809700c40e28ad3068a00bc068804b01ee052c104855712c241e4456816d051a0c4c06281db00d611c42c2404b838a2b4c0988031844e012c0b5803101de30b4a68881f08ee078a108c4710afd083e1f38b728417085c04041b7836e3a820ecc1d9149507be01b80da835f18d43c141ab87fe092a0cdc37913aa2194546843c831f32dc5ad862f05c905e6184811101960fdc3cc8b92826316b40be808f0176002c115834d00cb019409840bb8f2205e2032cb8102fa15340324051a75e04740618111000a032c3cc805080cb05f42d680650176002c115808f031e122c529825f068d04c60be8b810a9a16b474f85a500ca085c938959306790196032819b017616948ac89fb008e197c098822104820bec130419b89162c3c0238a52817720bc0cb82fb0bbe066c14080ba8337065c419882f0d82177c05dc0bb1b2505e60358ec10b02066c40f415f8cb6065c5c085ad28ba10cca218126826f119c5af406182da0444002873504ee1ccc08e806d098e01841e09121009103e6349924f0452019c3a081cc81cb03c456c8a851b450076241801c81c70a443df875481a715443fc85f31a25016e0f7805b00de2da429780c501a6034407b814b005a00bc2ab8db9229a0a32069c0e500de2da429780d308ea1c8c3698213164e03140d581ef01c61ff44e58c5f1d5e0cba072c72308ea034c593814c81a701bc5b4816b029a01bc5b485e30a5e1a4c0728c2d103e0eec39184750dae084c0b580c5035607bc0698d9901c700fc0af8ab915762b043658ab281a701bc5b485e30a5e1a4c0728c2d02d607bc02d872308ea044407180d101ee052c17e88e917f632dc6d88ad3041200ba02dc7230356011c02d409b8d32126422b4057ab2e53d40a2400582221d7406980c3038a2b4c017809b01f21d9400284751cce015c2dd829480af03445b481df023a207c88483bb01ee052c2ab86bf102e255c2fc840107fe21b200cc91b11d100160e28ad301a606bc01781110032) (ReplayFast.packedGroup 6 0x7c0a6802d007e00bc2b1804b00be1c9c76580c10ff6272c4e889d518ba317c4818b8f10ca329c07580651282157c2ae80ab007a2b2a032c67b0cfe2b2c1e483f7077a04845468076807b00bc0be85ad170200f40e581270f0e057ca2e85a5202e004201ecb81005e05f40e585ad0d3e1fd4106803d0eb611ec129405f8036002c7af801f029a00b401f80a700ca272c62f8be918be00bc2ae855f0ac62754432805f077a34f4196821910a6225c6a381dd0595017e4e48b5b13a22e3c7388c5f01d626844908c5d005e15742b18acd1596143c3858d3f0ebe1e643c98edd00bd029e9d789411396019606087fa8097006c0058f5f003e0534016803f005e1ff40c189cb13a227244e98c5d18be240c5c7886700ca1c9c060804b077a34f405382190aae257c57488dd00e60fdc8ab40a78ffa272c62f8183139231744e88b8f13a6219c060804b077a0cb40178cb7014e25047e58a82809732dc5ad802f0ac62b14565862f23aa352c33d804a80cb002c016803f00363d7c0a6802f0ac60192045c8550d19007e005802d007e007c00d8ac9077a022c34b814d005e158c765944b0152286c57387fd0c5e274c0cd886700cf17d4862401f8116002c00d802d1d96019c5bd805d017e00bc2ae85570abe1b640a6803f1662272c4e489d518be2d6c4328be5003d02ae1de8d3d056608644af87b111ba2244a3885cf0b9637148a0401f97d22b141de8d3d1d66086400f40678116002c00d802d1d961a5c03380a98fea017405f8be480cf022c005801b005a3b2c7af814d007e017405180a680bb2dec34b87b7005e083402e92af0eb6019c29981ca814f1ff44e589410cfe45f462f80eb13a6219c48181830e4e00bc2b18a1110aa224447080a7077a51c41968a33064e4502053c7fd1396250433f818322fa214c45a8a1118be03ac4e98867139232dc5ad8921005e2b1431791d500b248cc073872d02aa04f200fc01f08b9022e36c800b029a006c016803f005e158c7af808b14362b24a258b01077a1ff404689cb0fd6240c03c812a811b0ef43fe89cb1392274c258819b18be240c0e18fff16b6219c1c3832d0b0e0294204408b807e00bc2b1814d0ffa3d7c045855d0abe272c62f8be913aa21944e9886713a239c40478acd05d60ef4046408f8e1e15742af8dad12d24a143af821901d2257c3d88775124618d4053408d951a3d4407a408b8ffa272c62f8be913aa21944818941066e19fc56682eb077a2a347a880779b96054c07a40658e1e1ff44e58c5f17d2272465b892100ca155c93083370cfe18bc6a58acd1b72042c85b83bd01e901963fe89d510ca2b14575896913ee02a2025c48100c9006e016804b0035014609686770cea17e40284073853e2e44287405189f606ba025c17d0b5a2e04987891d009607ac664882f0732168c2458072809705f49878b810b5a00bc05d81cd03b60c6c2338194806318d4318808c8037002c0a6804b029600b407b80c3001600fc017856300ee032c06080510602006c2ab89590b2612045ed8f95132625dc47b867b023a158c4a492330a1e0824085810d07ea06ac03880d1043224943cb85bb16d6029c6ea85748037158c005802d007e012c07b807700a2030c06580c10296002c01f8c5d12020c0433d802f0aae047400d91d51d2a258465d87a50f4638c44bc9233015e1e0c2fa85f909f5006e005803f18ba240433d811d005e11ec241808b01a216ec5b5801b1bea3b04310861f103a084c023828b00620b0c25e84b704ba15ec8ec408b8aae38f46dc81050bea17e44b084ab1c622282028c0c3019619ec060802f0aae0474002811100a21e642418481060244cc46088e52302264c4d98861134a54e44b3813b031626bc02f4077801600fc0558141060200bc07b855702960a3c4a680fb020a11ec068871d008e16ec0fc840d08ce022c7a7936501c2066409f404b805a0e24005803f005e158c0a687fd139627444e98e7110ce023c03b8ae7009602ac5748a83142600bc2b180b58e1e1ff44e58c5f18ba06c44e9886713922d6c49083010a1e250447880af0bea17e42e485cb0b1601f44938219014e20a2057c6710cde2b442a4812c80972b9c3878c5f18ba06c450989a115d6048c05a8dad12d213dc07480af043204b4183804b110502ae05586c516f502be5738a1318ba40bc5758123128236b47ff80a70abe086405e404d8ffa272465b85930902275443289d310ce272c62e804d036e075c6514077801600b401f814d005e1ff44e48cb71a96272c62e80af0182329c0778aff139232dc5ed855716b6272ca59850f2466042c03b8a41128103be01680af0182002c0a687fd13963174653808f005e272465b8d4b0aae164c077802f0aae248408d89410cf651cc08585bb0e5a2f5c00d411b860200fa077c02d005e155c005803f029a1ff44e593af25bd02be005814d0ffa272465b802d005e155c047859308f600fc6a589d310ce2d6c4e583890db202ac66a80af160201642ab8921296648cc08580ed83863ffc3b688470bba22cc0aa40af8ffa272c62f8c5d036200bc4e9886700b2155c8be870f139232dc6a58cd516b60c0493086790cfe320c18d923302c613a408f40ab8f6e1a5c69c408f80160534016803f005e18b431786350c622b9c509802f011e2ba4541808d8e1e1ff44e88b8f1396)) (q (ReplayFast.packedGroup 6 0x5a422d8a4b0869009e2f985510ada0dcc9948ae70c5e082402c90ef0026080a012c025005a00540178551009a0f8418980990732014404f86fb24d220dc060801107ea1fe473489cb13a227244e9802708be301c5c78b5b10ce15bc2488313018a0d241b48515013e00dc02e867b078e1bac5ec8e6a80bb0c4c04f848f1c5a02dc0998aa50a7e077c53340578d6e1fb443d80a080a300940168015005e1544026831307c21c9c4108b2b139627444e489d318ba301c73888670ade03144fc834904260da402880c10aa215b422f8bd500b632dc5ad80570d5201740348ad10ee606e41b782f080d332dc8ea8f1d031e1f3c205405d95d22b443b9862f23aa186c07040578182124435b81ad0fda2a0c90e805915a21ed4214405187c200b4189809905490136012802d0be600ba012c3e1005a005418980991042002c012861d00990096005802d002a05bc3fc89d310ce00bc0128ad113aa21944e48b5b13a22e3c4e58c5d06e6283c1f0831301320e6418f809f106e0fd437d8adb053e09d405786350e96231402b87710af201443ee818080af03940d2821c809b05bc3fc89c9196e27445c78373141e00bc56a862f040a352c08582a515b62a140268070804b002c016801502de1fe44e48cb7104217c4012861d00ad00962f88d210eba0f8400a800b005a00bc2fa85f902de1fe44ea886513922d6c4e58c5d06e60c4c04c8399063e027c41b83f5034a1bec56d80e504ea009202bc3e1001600b4189802f15aa18bc6dc951715390056016802f0016005450d8ad916022cac2a885f306e6272c4e489d313aa3e8c6038903124226840e18b5b10ce21942b6849115a2015ca258ac9020a3e3c01b830922663ffc086884b0f620efc3c181b302ae1e7c13b873880af00bc2f983730aa23e8c0628b0107c20c4c4fc81a90292176c8ad84c5099218b4934803b25620fd401b8190802b00b4017870f0ff2274c43389c916b6274473889cb180e00542a88bd500ae0e244ff85f315a201a40b382eb09220c2402e91fd014348743c140698e1e15442f98e6908be2b443af83370622211c01e4057805a00bc38787f91396301c00a8bd500b615444e9886713922d6c4e88e711242015c0b38acd01a612442f983e1062603147348ad113f2117c0d481490bb6133449f893b0dda00cc8fe921c80af00b4017870f0ff2272c603801517aa15444e9886713a239c462e89c91b5a1d7c69f8969037a00f607484910ee90056005802d005e0c7c38787f913922d6c4e58c5d141e2b7400a867d1b5a0dcc109803d15860fdc18480a1034a04aa01ec00b005a0f8418989f9068e00f469094110f1601a41bf8056807b002c625803c821b0c24054839702a61172082c1dd078210c2019c7ef109a00ca009c605002503f62a88c0701f900364e5894113a22e3c4e481e1001a070c1ba40fd924215bc283915a81eb0c0485c40db8ed2036a077d5352b5d039e0c18a0681c349ec25586052189036e3b584aa818f15442ff958c817f132402440bd8876080205dc493248d02ae3838f050181029e3c1874b09f615e42308e50811b117c904403d87c20c4c4fc834706fe00f203cc3ff0e9501961b98eb280bf292c2bc87e280bb154459889d510ca272c603805b0cae212421885ff02fe3e8a02dc5510bf500f6a7a95972321002e005803d00b5012e1fb83bd0ffa02344e589d30962066c2af855d1206219c1c38079081100f63bf860a8057031c07e8128803f047400281110f3201b200dc1512b69002e00f805d0196002c016803f003605b4061802f0ac60534060805f005603dc765804b132600f2025c16d07ee19ec1de8303023a317462f89031282240419581250432012a015c0cb02da0c0c03983f70cf60ef408e85572586051c2988941005608c448888e90476264c086810b151a0cb463e80db112622a202fc111000a0fdc06180cb0cf60ef4181811d018205e403987990476017c4898993136627dc2178a8d121e4044525405f920626844a0879300bd0176005814d005a006c00f80c30016019447b8913014e0504340867f02da00fc1de80a90db204747658eb308ba017405140a987f244f2053c01f001600b401f801b02da019448989f712b223dc1de8303005e0fdc6a38f51085e2a340e880d105ee029c3db8697015223a45f58125072a05241368755255e20649b840a981a21b6418180c30ac60cb41958219007203dc2ab853103de08fc46a8896814f0bdc17c816d07ee0ef4061811d000a044405388ef11d221844d28beb00da04943ce87d502a606d43c140a78db205b41de830301860cb41958219007205b41fb811d01ee072401b826880ef01d43cf806c80cb002c016803f003e030c00d816d06060ef462f832b0432086c481802f023a0fdc092839504da019433c81410cfe4a2435687b714661d6c2fa8549098213f2032c903001600b401f801f003605b41de802f06060fdc0928c5f018604742b189410097053c0a983f7077a15742e785cb146603d42a490bd22263daa00fc01b001600b401f802f0ac6053400f804b15922bfc18183bd01821fec15989cb139227545ad88651592317c69e83031436512c0328063006e1042032c3bd0606317c48188f1128234f41968dcb072a157c2e7814f0b9607b46e28853112e541a02fc84f1efd012e00d800b1ebe) (ReplayFast.packedGroup 6 0x1c9c060802902da050c1fb88c1287a23944a088c310c22e3c230845f120a24544bc895912960a7c2488ad10ade1bb403d87830212031401d893511c2195c00b848522a6074463e8e29178d00a6016802706260f8404c80150732027c93480110a2a20dc1fa8389003a030400680c3019619ec017800b01e217cc2a8811d063e202c01a80d10102077c162848f005228a42d58133013a27ec29f819f13f215042a582130cee01ac5b78979130205d4615846110ca2f1c021877304a900a61f088fd0446130a013c00d01860074065867b005a00bc00580f10be6154408880270286051c0ac88c10fe250f44c289751362264c4d2890708be1244014403b823a034404080c9078e2832014c16d07ee044406180cb0cf6030409d87990476013c0304027801a00b400e8005002a009c18983e10fea00ec0148197221a044c0444029a4d200a201dd593171100a616280110d42123c08c85aa803b00b400a8057001a05040888005005a002c07880c3002a007401440378c6206ba014c16d07ee050c01785f30aa2047401c80d103be00a40588b991bb203642308977098e240c49089a1081e01dc084402980720204249802f0aa218b431a887101f600a40798d3924a61e5c11a835d11ee301c4d0816900d900a699a88370c26106200ec02d07c20c4c249803902ee1fd434c801d061e16aa00ec09d13f6067c0a24015805a00bc00680f7002a002c07885f30aa2052c71e818d01a1005600680c301ee00b4017800b01e217cc2a8814b1c7a034408e8015019619ec01480c1006a05b40a183f7003a51a201ac37f005a00bc00583e10626009c04c951727960d1c3ae8399033a073c111803501bd00a600680c3019619ec016802f001603c42f985511c7a034408e80050222009c0b68143028e0fdc293897502b62812013c00d01960dfc061802d005e002c07885f30aa20f8418993cb068e030406282130ade262c5e34015805a00543db8697054a34e4246941a802b003407b802d005e002c07885f30aa2052c71e80d1008e0dfc38e8887028200540b6814328d22504a1e847b12ee11647bc8f1c802b0dfc1f0831305724f2c1a380df00760bb448e92b0801b005400680218d2238b439180fe801b2cac020804d005a00342c4802f004e00844e589d11392274c4ea8b8f16b6219c4328551180e15bc2b68bd50052059c56682eb161212445688eb3061200dc21f83c680531544603856d17aa12441b9802922660c343868ad1017a37f2014cacb07ee0194082802880670094016802f0aa215b422c82dd062a026c08b87890a06011440f400d808200b4017802700420054351831f1656274c43384911396301c5ea89d510ca272465b8b5b13a22e3c1b98033001a2bac566870d0262063c032400d9396301c5ea855122661084386800c8083009c00a802d005e0dcc99480c5008101360168015004e00840178e350aa2301c9bf856c80671544603856f0ada2f5401983f706123acc0828037128210fc0fb8029011500ce562862f15a243bc0284027804200b400a802f1042002c56e83730ffa272c4e889c913a639c45c78b5b18aa219c013803315b601348998fff0a1e157c02ecadb15ba283c0b2952715a22d9c0c583c70c6a02ba026c00b15b60bfc1848ac307c205945b38359045e0b644fc80b3153900ce016800b0d1e00945618eb3138208d407d89a90b561c143e1819680530c247ff89a11242240c0e18941021a0efc014815302a228cc1c781570ec61bd2014c5db0e620e6a013c3730ffa275443289d310ce272465b89cb12423124507861d15aa070c317820523aa352c02c8c9d0cde174c08585190992055c42588530f0606ac6d28d5904de22d417a82ad077e0552010c02d005e17cc010400d8d060032010c015005a002c017831f141e2b742fc85f506e61ff44e589d11392274c4ea8e7116b63154432802702ca2b6c3cc818b0042162c44a818d153a077c06e40279242240c005802d005e0dcc2fa8a0f0db2009456183f706123acc7ff80270b8a172c2e4839300fe0e6a013c02d005e0c247ff890306e6070c08683bf0cae28cc468839b04ee08fa012c31305b9005601680150e4e00bc0058025004e286c56c944b15922cac2a885f306e60c244e589c913a64ca44a08c0716b6219c01b856d1f1e1244568804d087e07dc0454027804a00b400a800b005200cc01340578f6e1a5c95e4033805a00bc2a88b2b1396301c2b689d310ce12442b78bd513aa21944e48b5b13a239c4481872700ae2b4402e867b006501761b9845f16b61544565806513820fdc08289ff021a02941df81a080af0dcc016802f09221544603856f0ada2f5402d8c5d0e4e208436c870f15a200cc3f686a90d5a487402b874b0f6a033402f40338aa2301c2b6845f0ade2f5402d892112820c2401988b31276141c05c4051841247546a580590216021a014c025005a0054017800b0be6009e18f802f141e05bc56187f906e60c244e4808316b632dc56d80650f6e1a5c11a92510dfe11ec8ea86f115a900960168015063e00bc00583e1062602641cc802514362b642f98b2b0aa20dcc4e589d11392274c4ea9329180e2e3c5ad8cb710ce21942b6849115a2009c2c4809f0df620dc0608aff07ea00dc02680bd005101363f6844103c500a61b9803705e21bac01483c703be))) (q (q (ReplayFast.packedGroup 6 0x21b433b81df03762a72018c16515b61c9c8998fff0f32157c02e818b1dba17d4119402b801a046c0164027913a1e0c0878328802f00b4017800d007e0de43fe89cb180e005c2a880010be615b422c802b2652033c3fe89cb13a6219c4e48cb716b61a8c00f8026805700043bf83ee804f1ff44e58c070aa2274c4339329139232dc36c86a304a200a401c8aea803f0c0424885f3180e3f945ea85511ffe070c4a0884b108e071c44e88b3021e3c6c8b5803701f9005e005800d005a00fc1bc87fd1396317c000868f0602005c0118add003e05d41e78c2d05520caa011c001005a1edc854401f807e0c0450783790d1e00bc0258ac300461fd41c181d509322474013801f03461c54a48402789321c1c15e846901f22e6a00fc7eb005e0c0450787fd13a6219c4e48b5b13a239c44e589a11242007c3188ad10a8e131c3ce85cb0cea062c3f3873d00fa109c0f9835e803f0c0450787fd13aa21944e48b5b13a239c44e589a1005e007c01389fd11722a72013c3010ffa275443289c916b6274473885f50126061c0c48a1d0fce1d94793812c803f1fac017862d0b9a007c41b874b0f2e06cc399402386020de43fe89cb1ffe283c4e48b5b0db2070c011807508023d741af810708b9008e3fe89cb03860c047ff8a0f13aa21944e9886718aa007401c8a9c803f3c0c3ed8f27088d00760ef802b0fb6211c4258775006e151c33a4017805a003401f83010016283c1bc87fd13a6219c4e48cb716b6272c49080010d1e1b6401788210c3a2b5431780592466352c2c9810b08f61c5437e87010f6e08d456e806501d9000600080c3002e00b4017800b001a00fc06080cb01e217cc2a8811d029a0c040398021003e25dc2488ad10e96007425580a71316016a00ec9011806007200fc0f10aa20c0401080730cf6047462e8c0702b206fc4a3890120e615b41de8579034224c446c823b04fe07f200bc00d029a00b4000800b001a00fc0788017114a23dc4ac8977136600bc07885f30aa2030c1808021003e1c1c011803901a206143168dd8804715442f983010042124408e80f7029628c478e859301a215042a4847b008e12e422c8d8912aa23cc00e80912879008606b83cf22e9007e01780f10be62b44248801f06021b64061811d005e208401087270f6e0094808805f0e9602ec1ff8ce280430c042a880c3023a00140888141243a1d2c461898501b5007e180802f01e217cc56884910db2030c08e882101ee052c78e90e30a9211ec00f872724a2009411a805f00f249fa00fc0f10be62b440618005022204d4046803c802f00bc2f98551180e031c839856d0186317c0178551003a45f40d040098d0a1a1c4258009115224ac9b64001801a00b4005801f029a00fc01787fd01ce272c4e489d316b6219c00080170aa20084a598aff0be61244568850f206e1dd447882431281008600b85510041005e3fe89cb15b22a1456d8301128202d42ab8030800305343fe89d510ca274c43389d11ce2272c4908c5f18ba2724073803f005e208436c87b70d2e005c2a88ad902de00040ee85f9151a025433840018aba157c2a887ef0fd62d6c393802315a200042a490110cde18d40124001803a2d6c25584fb0f6222840d580010432040401381a4804700742ae85510fd617142e585c9299e01f42c58219124e0b4200bc7b7007e00bc4108023002d00a62f98ad10ada18bc8ea90ef00262d3a013c75d0eaa2b44136874b046e2232011c14d0db2008c3fe89cb180e031c4ea886513a6219c4e48b5b124227440738727004252cc2f98491128240dc2b68ad1004a02ac2208e71221e292c0c387e70322087c0fb81fb07fe0b6a012cf270f6900863fe89cb00424b7a011c7fd01ea00844e98867139232dc4e58c07038e2b9a010c7ed0ffa272c62f8c0700b603ac8be867f00460cbc3538084802f05340738ad9007e0c0436c87fd13aa21944e48b5b1396240c017894122fa19fc010801715850086017803f0ffa27245ad8cb713a6219c4e58c5f060203ac0108ad50f6e2e2415240218c5e48cc02c80670121007e016802f0042007c2c4800d007e053407383010ffa274c43389c916b6272c6038551004a2c042f993291fca12447ff81c315a240dc423884b0eea22748818328804b1ff44e585511282317c60386810cfe016c07580232651007e006814d005a00fc017800b141e2b7456c801f0ffa27444e98e7110ce023a010c00d029a00b401f802f1042002c30e801f01ea40bc0a687fd01ce272c4e489d318ba301c62f8b5b196e219c06381c700b608140d88090803f2b7456c867d01e9007610d83cd1a99005e1de83f7021a3aca00ac459020500360068021002d00360068015019600b4017801d02da050c00580f1002e17cc3518551000a04443418159118650f4460897712962694248856f0f32007c7b2873500a6033426482790321005600b80150efe04e200ac00d005a005c017800b01e217cc00a803300160034078802d002e00bc603897709222554432801d02da0fdc2f9811d0272069c61680d1010205d40ef84310fb616c200ec00d002e0c4c01280cb18b6003400281110d061e64016802f06260f84005800d01e2005c2f98551045e0b644fc80c52b2e15bc2f78fa91295005e016802f0016003407885f3018600542c48551023a0074065867b004e) (ReplayFast.packedGroup 5 0x7c41e683bb0aa20c04010811d0d460074839895511e62c7c109802b001e1ebc27485490e0e073c33b8193085a23f43f3803501450076004802d005e002c07885f315a212440008727001a00fc2a8830100421a8c405801b0046032c36f850f0872012200dc5f3023a03dc0a58f1d015e15247818f270a1e13ec3be87e3133a1c4200bc02d00120014017800b01e215442f98c070ada116400086910efe3932002c02d001a00fc017800b001203c42a88301029a17cc010811d022200140b683bd07ee45d481380cf002e23dc489897713ee02a42178ad10eea1d2c17c889f01c218bc0878f1a802f0ef42f98551180e240c490801b072a09cc13c8277081e18c45384005801200b4006803f005e002c078814d00020e24002401380060c0427d8187113a06ac3c181df021e08dc1ae40058222154418085f3023a1a8c00b917501aa033c00286830d121a2c0658847109622cc00e88f712ee12445688507004e1624009401d8aa2301c62f856d1a9a11641099218802717cc08e80f70296327400f896712b225dc66681c6800b0c042a885f30222005c8ba80cf000a047446088e50fe2004c4d2891512f223cc2488ad11a9a018c14e821507fe02fc37a40178aa20c042f98021023a0f3400986890d1600942c48029114a23dc489897709222b4400e801720e6252c4aa891b11e62c7c0158549098a19dc2ed8425015a0d82015c599122d00a62a88c07124241cc2b7884702ae22cc82c40258aa20c042f98021023a03dc0a580250922388c10240258be60c042a8801f11ee25644bb81630a923c7200fcc0701fa41cc54840138aa20c042f98021023a239447387f1287a07044b38979182238c42488ad120e615bc0098589004e22c427d84c520b1004e2f985510ade04740a5801303e9005e425802680130034016803f06f21ff44e58c07005e00c42a885f30ada116499480cf13a6219c2488c5f01de00aca3589d11ce2005c00086a31042007c393877f0d22003c04b821306560f3400487fd13a6219c2f98ad11396301c2a8856d2652033c7f289c9196e2d6c4e88e7100520094013910f09f5007e3fe89cb180e15442f9856d2652033c4e988670922272465b8b5b13a239c400f870d001300244a0401f803e2c22018c001001600b4017800d007e1a8c00b83790ffa272c4e88e71171e274c433802b18be51ac4e48b5b15b6143c0188add00660cac1098a46806b1e5c59b4033805a003401f800b077a2b0c000800b005a00bc006803f0d46005c1bc87fd139627447388b8f13a6219c0158c5f28d627245ad8adb0a1e00c456e83bb079e0f3485285f1015e18b4317863515aa)) (q (ReplayFast.packedGroup 3 0x20dc0088115040e057445b401380aa00bc2f98ad10e4e154408e80f702963c74871847b0026032c87b8481042a13346a680190ba9004e34887b71a71003e004802d005e002c07885f315a21244393800d007e1544180802100021a8c405801b0b12008c065850f0eea227c00e810f0476375a003c02d005e002c00480f10aa20004006803f180e317c2b680151a99000e002800d029a005c47b891312ee26cc004802d005e002c07885f315a21244006803f079a1c9c2a883010042047400086a31016003c0018007003616240118013019615241e38677084a49fa007c009005a00bc00580f10be60004006803f0efe) (q (ReplayFast.packedGroup 2 0x23dc4898977138227dc054842f15a21dd43a582f9113e038431791028003001400086910efe00b4006803f005e002c00480f10aa20c040a685f3004204741c480e3000645d406a80cf01a2001c47b891312b225dc4d9849115a2003c02a829905f2061c21781d107ea0ffc0d588b1127205540098197267a) (ReplayFast.packedGroup 1 0xde0024016802f001603c42a8811d001a00fc0a683010be60014000816d077a0fdc8ba8007204e))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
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
  have u91 := (R u27 Z1322 27)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2209013 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3078 u44 44) u58 58) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z824 65),Z3902,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 (R u27 Z1540 27) 32),Z2337⟩,⟨⟨(R u71 Z303 71),Z3384,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1031,Z4001,Z1031,Z1031⟩,Z1760,(R u57 Z2497 57)⟩,⟨⟨(R u27 Z480 27),Z3589,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4148,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1938 70),(R Z2644 u123 123)⟩,⟨⟨(R u6 Z647 6),Z3764,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u84 Z1416 84),(R (R Z2166 u105 105) u122 122),Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3211,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z872 84),Z3928,(R u84 Z872 84),(R u84 Z872 84)⟩,(R (R Z1585 u91 91) u96 96),Z2374⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3427,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z4023,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1828 100),Z2537⟩,⟨⟨Z527,Z3629,Z527,Z527⟩,Z1274,(R u7 Z1973 7),(R u84 Z2688 84)⟩,⟨⟨Z682,Z3803,Z682,Z682⟩,Z1457,Z2214,(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z925 84),Z3951,(R u84 Z925 84),(R u84 Z925 84)⟩,(R u1 Z1650 1),Z2393⟩,⟨⟨(R u65 Z411 65),Z3479,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1103 70),Z4062,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1852,Z2570⟩,⟨⟨Z576,Z3672,Z576,Z576⟩,Z1307,Z2011,Z2729⟩,⟨⟨(R u71 Z721 71),Z3839,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1484 32),(R Z2272 u112 112),Z2849⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3335,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u84 Z998 84),Z3975,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1710,(R Z2431 u112 112)⟩,⟨⟨Z451,Z3524,Z451,Z451⟩,⟨(R u71 Z1144 71),Z4121,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1895,Z2607⟩,⟨⟨Z612,Z3724,Z612,Z612⟩,(R (R u27 Z1345 27) u59 59),Z2086,(R u56 Z2755 56)⟩,⟨⟨(R Z787 u112 112),Z3876,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1514,Z2306,(R (R u56 Z2880 56) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3102 u122 122) u123 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z832 65),Z3908,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1545 27),(R u48 Z2342 48)⟩,⟨⟨(R u71 Z311 71),Z3390,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,Z4005,Z1037,Z1037⟩,(R u100 Z1773 100),(R u57 Z2505 57)⟩,⟨⟨Z487,Z3601,Z487,Z487⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4153,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1946 70),(R u56 Z2648 56)⟩,⟨⟨(R u6 Z653 6),Z3778,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1428,Z2170,Z2796⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3235 u61 61) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,Z3934,Z880,Z880⟩,(R u32 Z1598 32),(R Z2379 u112 112)⟩,⟨⟨(R u1 Z376 1),Z3436,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),Z4029,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1834 100),Z2547⟩,⟨⟨(R Z550 u44 44),Z3639,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1286,(R u7 Z1978 7),Z2701⟩,⟨⟨(R u7 Z694 7),Z3809,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1465,(R Z2221 u123 123),(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3318,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z950 u91 91),Z3959,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u1 Z1659 1),Z2399⟩,⟨⟨Z425,Z3491,Z425,Z425⟩,⟨(R u7 Z1116 7),Z4083,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1869,Z2579⟩,⟨⟨Z580,Z3706,Z580,Z580⟩,(R Z1318 u122 122),(R u56 (R u48 Z2025 48) 56),Z2736⟩,⟨⟨(R u71 Z729 71),Z3858,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1490,Z2281,(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3351,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u84 Z1002 84),Z3979,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u100 Z1722 100),(R u48 Z2439 48)⟩,⟨⟨Z459,Z3563,Z459,Z459⟩,⟨(R u71 Z1152 71),Z4126,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1905,(R Z2616 u59 59)⟩,⟨⟨Z619,Z3739,Z619,Z619⟩,Z1375,Z2126,Z2759⟩,⟨⟨Z792,Z3880,Z792,Z792⟩,Z1526,(R (R Z2325 u105 105) u125 125),(R (R u56 Z2885 56) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z840,Z3918,Z840,Z840⟩,Z1550,Z2348⟩,⟨⟨Z315,Z3412,Z315,Z315⟩,⟨Z1045,Z4011,Z1045,Z1045⟩,(R u100 Z1778 100),(R u121 Z2519 121)⟩,⟨⟨Z501,Z3614,Z501,Z501⟩,⟨(R u57 Z1235 57),Z4159,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1951 70),(R (R Z2671 u20 20) u36 36)⟩,⟨⟨(R u70 Z667 70),Z3784,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1445,Z2188,(R Z2802 u120 120)⟩⟩,⟨⟨⟨Z88,(R u128 Z3246 128),Z88,Z88⟩,⟨Z889,Z3938,Z889,Z889⟩,(R (R u32 Z1610 32) u64 64),(R u48 Z2384 48)⟩,⟨⟨(R u1 Z385 1),Z3443,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1089 70),Z4052,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1841 100),Z2557⟩,⟨⟨Z556,Z3645,Z556,Z556⟩,(R Z1294 u58 58),(R u71 Z1994 71),Z2719⟩,⟨⟨(R u7 Z701 7),Z3826,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1476 u125 125),Z2253,Z2823⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3322,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u84 Z982 84),Z3965,(R u84 Z982 84),(R u84 Z982 84)⟩,(R u65 Z1676 65),Z2420⟩,⟨⟨Z433,Z3500,Z433,Z433⟩,⟨(R u7 Z1124 7),Z4088,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1880,(R Z2589 u122 122)⟩,⟨⟨Z596,Z3712,Z596,Z596⟩,(R u27 Z1324 27),(R u57 Z2070 57),Z2745⟩,⟨⟨Z739,Z3862,Z739,Z739⟩,(R u32 Z1494 32),Z2291,(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3359,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1011,Z3987,Z1011,Z1011⟩,(R u100 Z1730 100),(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨Z468,Z3569,Z468,Z468⟩,⟨Z1158,Z4131,Z1158,Z1158⟩,(R u6 Z1918 6),Z2623⟩,⟨⟨(R Z628 u69 69),Z3756,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 (R u27 Z1381 27) 32),(R (R Z2141 u44 44) u58 58),(R u56 Z2765 56)⟩,⟨⟨(R u1 Z802 1),Z3884,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1531 u96 96),Z2329,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 Z3198 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z854,Z3922,Z854,Z854⟩,(R (R Z1581 u91 91) u96 96),Z2362⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3420,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z4016,Z1057,Z1057⟩,Z1786,(R u121 Z2528 121)⟩,⟨⟨(R Z521 u91 91),Z3619,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u121 Z1260 121),Z4166,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1965 7),(R u100 Z2681 100)⟩,⟨⟨(R u70 Z674 70),Z3791,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1453 u61 61),(R (R Z2195 u44 44) u59 59),(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 Z3291 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z911,Z3943,Z911,Z911⟩,Z1640,(R u48 Z2388 48)⟩,⟨⟨(R u65 Z399 65),Z3456,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),Z4057,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1848 100),(R Z2565 u58 58)⟩,⟨⟨Z567,Z3663,Z567,Z567⟩,Z1298,(R u71 Z2002 71),(R Z2724 u61 61)⟩,⟨⟨Z709,Z3830,Z709,Z709⟩,(R Z1480 u125 125),(R u100 Z2263 100),Z2844⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3327,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z992 84),Z3969,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1693,Z2425⟩,⟨⟨Z442,Z3517,Z442,Z442⟩,⟨(R u7 Z1130 7),Z4116,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1886,Z2594⟩,⟨⟨(R Z604 u5 5),Z3718,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u27 Z1336 27),(R u57 Z2078 57),(R Z2751 u125 125)⟩,⟨⟨(R u32 Z751 32),Z3868,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1500,(R Z2300 u61 61),(R u56 Z2871 56)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3376,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1022,Z3995,Z1022,Z1022⟩,Z1744,Z2488⟩,⟨⟨Z473,Z3575,Z473,Z473⟩,⟨(R u56 (R u32 Z1178 32) 56),Z4137,(R u56 (R u32 Z1178 32) 56),(R u56 (R u32 Z1178 32) 56)⟩,(R u6 Z1924 6),Z2632⟩,⟨⟨(R u6 Z638 6),Z3760,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1388 32),Z2158,Z2770⟩,⟨⟨(R u1 Z809 1),Z3897,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1536 32),(R u48 Z2333 48),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3095 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z826 65),Z3903,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 (R u27 Z1541 27) 32),Z2339⟩,⟨⟨(R u71 Z308 71),Z3385,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,Z4002,Z1032,Z1032⟩,Z1763,(R u57 Z2499 57)⟩,⟨⟨Z481,Z3591,Z481,Z481⟩,⟨(R u57 Z1223 57),Z4150,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1940 70),(R Z2645 u123 123)⟩,⟨⟨(R u6 Z648 6),Z3773,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1417,(R (R Z2167 u105 105) u122 122),Z2786⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z873 84),Z3929,(R u84 Z873 84),(R u84 Z873 84)⟩,(R u32 Z1589 32),(R Z2376 u112 112)⟩,⟨⟨Z368,Z3432,Z368,Z368⟩,⟨(R u6 Z1071 6),Z4025,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1829 100),Z2541⟩,⟨⟨Z528,Z3632,Z528,Z528⟩,Z1275,(R u7 Z1974 7),(R u100 (R u84 Z2689 84) 100)⟩,⟨⟨Z686,Z3805,Z686,Z686⟩,Z1459,(R (R Z2217 u105 105) u123 123),(R u56 Z2812 56)⟩⟩,⟨⟨⟨Z141,(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128),Z141,Z141⟩,⟨(R u84 Z928 84),Z3952,(R u84 Z928 84),(R u84 Z928 84)⟩,(R u1 Z1653 1),Z2394⟩,⟨⟨(R Z417 u105 105),Z3486,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1105,Z4079,Z1105,Z1105⟩,Z1858,Z2573⟩,⟨⟨Z577,Z3674,Z577,Z577⟩,Z1309,(R u48 Z2013 48),Z2730⟩,⟨⟨(R u71 Z723 71),Z3840,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1485 32),Z2276,Z2850⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3337,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u84 Z999 84),Z3976,(R u84 Z999 84),(R u84 Z999 84)⟩,(R Z1715 u36 36),(R Z2432 u112 112)⟩,⟨⟨Z453,Z3525,Z453,Z453⟩,⟨(R u71 Z1146 71),Z4122,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1900 u69 69),Z2610⟩,⟨⟨Z613,Z3733,Z613,Z613⟩,(R (R u27 Z1346 27) u59 59),Z2117,(R u56 Z2756 56)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3877,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1516,Z2311,(R (R u56 Z2881 56) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z834 65),Z3911,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u27 Z1546 27),(R u48 Z2343 48)⟩,⟨⟨(R u71 Z312 71),Z3403,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,Z4006,Z1039,Z1039⟩,(R u100 Z1774 100),(R u57 Z2506 57)⟩,⟨⟨(R u27 Z490 27),Z3602,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4155,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1947 70),Z2649⟩,⟨⟨Z656,Z3780,Z656,Z656⟩,Z1429,Z2181,Z2797⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3236 u59 59) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z882 84),Z3935,(R u84 Z882 84),(R u84 Z882 84)⟩,(R u32 Z1599 32),(R Z2381 u112 112)⟩,⟨⟨(R u1 Z377 1),Z3437,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1077 6),Z4030,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1837 100),Z2548⟩,⟨⟨(R Z551 u44 44),Z3641,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1291 u58 58),(R u71 Z1988 71),Z2706⟩,⟨⟨(R u7 Z695 7),Z3816,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1466,(R (R Z2222 u105 105) u123 123),Z2817⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3319,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z979 84),Z3960,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1661,Z2401⟩,⟨⟨Z427,Z3495,Z427,Z427⟩,⟨(R u7 Z1118 7),Z4084,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1874 u5 5),Z2583⟩,⟨⟨Z583,Z3707,Z583,Z583⟩,(R Z1319 u122 122),(R u100 Z2038 100),Z2738⟩,⟨⟨(R u71 Z730 71),Z3859,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1491,Z2283,(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3352,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u84 Z1003 84),Z3980,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1724,(R u48 Z2444 48)⟩,⟨⟨Z460,Z3564,Z460,Z460⟩,⟨(R u71 Z1153 71),Z4127,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1909 6),(R Z2618 u59 59)⟩,⟨⟨Z622,Z3749,Z622,Z622⟩,(R u32 (R u27 Z1376 27) 32),Z2135,Z2760⟩,⟨⟨(R u1 Z795 1),Z3881,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1528 u96 96),(R Z2326 u125 125),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3182 u61 61) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z845,Z3919,Z845,Z845⟩,(R u27 Z1553 27),Z2354⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3413,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1048,Z4012,Z1048,Z1048⟩,(R u100 Z1780 100),(R u121 Z2522 121)⟩,⟨⟨Z504,Z3615,Z504,Z504⟩,⟨(R u121 Z1249 121),Z4160,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1952,Z2675⟩,⟨⟨(R u70 Z668 70),Z3786,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1449,(R (R Z2191 u44 44) u59 59),(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 Z3247 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,Z3940,Z896,Z896⟩,(R (R u32 Z1611 32) u64 64),(R u48 Z2385 48)⟩,⟨⟨(R u1 Z386 1),Z3445,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1091 70),Z4053,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1845 100),Z2560⟩,⟨⟨Z561,Z3649,Z561,Z561⟩,(R Z1295 u58 58),(R u71 Z1997 71),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z703 7),Z3827,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1477 u125 125),(R u100 Z2257 100),Z2824⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3323,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u84 Z985 84),Z3966,(R u84 Z985 84),(R u84 Z985 84)⟩,(R u65 Z1679 65),Z2421⟩,⟨⟨Z434,Z3501,Z434,Z434⟩,⟨(R u7 Z1126 7),Z4089,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1881,(R Z2591 u122 122)⟩,⟨⟨Z599,Z3713,Z599,Z599⟩,(R u27 Z1330 27),(R u57 Z2072 57),(R Z2747 u125 125)⟩,⟨⟨(R u32 Z745 32),Z3863,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1496 32),(R Z2297 u61 61),(R u56 Z2865 56)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3372,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1013,Z3988,Z1013,Z1013⟩,(R u100 Z1731 100),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z469,Z3570,Z469,Z469⟩,⟨Z1163,Z4133,Z1163,Z1163⟩,(R u6 Z1920 6),Z2624⟩,⟨⟨(R Z631 u69 69),Z3757,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 (R u27 Z1382 27) 32),(R (R Z2143 u44 44) u58 58),(R u56 Z2766 56)⟩,⟨⟨(R u1 Z804 1),Z3885,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1533 u96 96),(R u48 Z2330 48),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u128 Z3199 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3925,Z863,Z863⟩,(R (R Z1582 u91 91) u96 96),Z2363⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3422,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1060 6),Z4018,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1789,(R u121 Z2529 121)⟩,⟨⟨(R Z524 u91 91),Z3620,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u121 Z1261 121),Z4167,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1967 7),(R u84 Z2682 84)⟩,⟨⟨(R u70 Z676 70),Z3792,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1454 u61 61),(R Z2196 u59 59),(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 (R (R Z3311 u112 112) u120 120) 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z913 27),Z3944,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u1 Z1644 1),(R u48 Z2389 48)⟩,⟨⟨(R u65 Z402 65),Z3458,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1099 70),Z4058,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1849 100),(R Z2566 u58 58)⟩,⟨⟨Z569,Z3665,Z569,Z569⟩,Z1300,(R u71 Z2003 71),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z714 71),Z3833,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,(R u100 Z2264 100),Z2845⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3328,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u84 Z994 84),Z3970,(R u84 Z994 84),(R u84 Z994 84)⟩,Z1698,Z2427⟩,⟨⟨Z443,Z3519,Z443,Z443⟩,⟨Z1132,Z4117,Z1132,Z1132⟩,Z1889,Z2598⟩,⟨⟨(R Z606 u5 5),Z3719,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u27 Z1339 27),(R u57 Z2080 57),(R Z2752 u125 125)⟩,⟨⟨(R u48 Z752 48),Z3873,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1506,(R Z2301 u61 61),(R u56 Z2872 56)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3378,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1025 u5 5),Z3996,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1746,(R u57 Z2490 57)⟩,⟨⟨Z474,Z3577,Z474,Z474⟩,⟨(R u84 Z1190 84),Z4138,(R u84 Z1190 84),(R u84 Z1190 84)⟩,(R u6 Z1925 6),Z2636⟩,⟨⟨(R u6 Z641 6),Z3761,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1391,Z2161,Z2771⟩,⟨⟨(R u1 Z811 1),Z3898,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1537 32),Z2334,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3096 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z828 65),Z3904,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1543 32),(R u48 Z2340 48)⟩,⟨⟨(R u71 Z309 71),Z3386,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1034,Z4003,Z1034,Z1034⟩,(R Z1768 u36 36),(R u57 Z2502 57)⟩,⟨⟨(R u27 Z484 27),Z3593,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u57 Z1225 57),Z4151,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1941 70),(R Z2646 u123 123)⟩,⟨⟨(R u6 Z650 6),Z3775,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u84 Z1421 84),(R (R Z2168 u105 105) u122 122),Z2787⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z875 84),Z3930,(R u84 Z875 84),(R u84 Z875 84)⟩,(R u32 Z1590 32),(R Z2377 u112 112)⟩,⟨⟨(R u1 Z370 1),Z3433,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z4026,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1830 100),Z2542⟩,⟨⟨Z539,Z3633,Z539,Z539⟩,Z1277,(R u7 Z1976 7),(R u100 (R u84 Z2693 84) 100)⟩,⟨⟨(R u7 Z688 7),Z3806,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1460,(R (R Z2219 u105 105) u123 123),(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z931 84),Z3957,(R u84 Z931 84),(R u84 Z931 84)⟩,(R u1 Z1655 1),Z2395⟩,⟨⟨Z421,Z3488,Z421,Z421⟩,⟨Z1110,Z4080,Z1110,Z1110⟩,Z1860,Z2574⟩,⟨⟨Z578,Z3697,Z578,Z578⟩,Z1312,(R u56 Z2014 56),Z2732⟩,⟨⟨(R u71 Z726 71),Z3841,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,Z2277,(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3339,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u84 Z1000 84),Z3977,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R Z1716 u36 36),(R Z2433 u112 112)⟩,⟨⟨Z454,Z3530,Z454,Z454⟩,⟨(R u71 Z1148 71),Z4123,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1901 u69 69),Z2613⟩,⟨⟨Z616,Z3735,Z616,Z616⟩,(R (R u27 Z1347 27) u59 59),Z2122,(R u56 Z2757 56)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3878,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1517,Z2317,(R (R u56 Z2883 56) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z835 65),Z3912,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1547 27),(R u48 Z2345 48)⟩,⟨⟨(R u71 Z313 71),Z3408,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z4009,Z1041,Z1041⟩,(R u100 Z1775 100),Z2511⟩,⟨⟨(R u27 Z493 27),Z3603,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4156,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1949 70),(R u56 Z2652 56)⟩,⟨⟨(R u70 Z661 70),Z3782,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1434,Z2183,(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3237 u59 59) u61 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z884 84),Z3936,(R u84 Z884 84),(R u84 Z884 84)⟩,(R u32 Z1601 32),Z2382⟩,⟨⟨(R u1 Z379 1),Z3439,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1079,Z4031,Z1079,Z1079⟩,(R u100 Z1839 100),Z2551⟩,⟨⟨(R Z552 u44 44),Z3642,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1292 u58 58),(R u71 Z1991 71),Z2707⟩,⟨⟨(R u7 Z697 7),Z3823,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1468,(R u100 Z2251 100),Z2818⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3320,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z980 84),Z3961,(R u84 Z980 84),(R u84 Z980 84)⟩,(R u65 Z1670 65),Z2408⟩,⟨⟨Z428,Z3496,Z428,Z428⟩,⟨(R u7 Z1120 7),Z4085,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1875 u5 5),Z2586⟩,⟨⟨Z586,Z3708,Z586,Z586⟩,(R Z1320 u122 122),(R (R Z2061 u112 112) u120 120),Z2739⟩,⟨⟨(R u71 Z732 71),Z3860,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1492 32),Z2287,(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3353,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z3983,Z1004,Z1004⟩,Z1725,(R u48 Z2450 48)⟩,⟨⟨Z463,Z3566,Z463,Z463⟩,⟨(R u71 Z1155 71),Z4129,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1912 6),(R Z2619 u59 59)⟩,⟨⟨Z625,Z3752,Z625,Z625⟩,(R u27 Z1378 27),(R (R Z2138 u44 44) u58 58),Z2762⟩,⟨⟨(R u1 Z798 1),Z3882,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1529 u96 96),(R (R Z2327 u105 105) u125 125),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3183 u58 58) u61 61),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z850,Z3920,Z850,Z850⟩,Z1575,Z2360⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3415,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),Z4013,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1783,(R u121 Z2523 121)⟩,⟨⟨Z507,Z3616,Z507,Z507⟩,⟨(R u121 Z1251 121),Z4161,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1958,(R u100 Z2676 100)⟩,⟨⟨(R u70 Z670 70),Z3787,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1450 u61 61),(R (R Z2193 u44 44) u59 59),(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3257,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3941,Z898,Z898⟩,(R (R u32 Z1612 32) u64 64),(R u48 Z2386 48)⟩,⟨⟨Z391,Z3446,Z391,Z391⟩,⟨(R u70 Z1093 70),Z4054,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1846 100),(R Z2562 u58 58)⟩,⟨⟨Z562,Z3651,Z562,Z562⟩,Z1296,(R u71 Z1999 71),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z704 7),Z3828,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1478 u125 125),(R u100 Z2258 100),Z2832⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3325,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u84 Z986 84),Z3967,(R u84 Z986 84),(R u84 Z986 84)⟩,(R u65 Z1682 65),Z2422⟩,⟨⟨Z437,Z3503,Z437,Z437⟩,⟨(R u7 Z1127 7),Z4113,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1883,(R Z2592 u122 122)⟩,⟨⟨(R Z601 u5 5),Z3715,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1333 27),(R u57 Z2074 57),(R Z2748 u125 125)⟩,⟨⟨(R u48 Z746 48),Z3864,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1497 32),Z2298,(R u56 Z2866 56)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3373,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1015,Z3993,Z1015,Z1015⟩,(R u100 Z1733 100),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z471,Z3572,Z471,Z471⟩,⟨(R u32 Z1165 32),Z4134,(R u32 Z1165 32),(R u32 Z1165 32)⟩,(R u6 Z1921 6),Z2626⟩,⟨⟨Z633,Z3758,Z633,Z633⟩,(R u27 Z1385 27),Z2154,(R u56 Z2767 56)⟩,⟨⟨(R u1 Z806 1),Z3886,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1534,(R u48 Z2331 48),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u128 Z3200 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z866 u20 20),Z3926,(R Z866 u20 20),(R Z866 u20 20)⟩,(R (R Z1583 u91 91) u96 96),Z2365⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3424,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z4021,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1798,(R u121 Z2531 121)⟩,⟨⟨(R Z525 u91 91),Z3623,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1263 u91 91),(R u7 Z1968 7),(R u100 (R u84 Z2683 84) 100)⟩,⟨⟨(R u70 Z677 70),Z3794,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1455,Z2201,(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 (R (R Z3312 u96 96) u120 120) 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z916 27),Z3947,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u1 Z1647 1),(R u48 Z2390 48)⟩,⟨⟨(R u65 Z405 65),Z3467,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),Z4060,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1850 100),(R Z2567 u58 58)⟩,⟨⟨Z574,Z3666,Z574,Z574⟩,Z1301,(R u71 Z2004 71),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z717 71),Z3835,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1482 32),Z2265,Z2846⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3331,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u84 Z995 84),Z3973,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1699,(R Z2429 u112 112)⟩,⟨⟨Z446,Z3521,Z446,Z446⟩,⟨(R u71 Z1139 71),Z4118,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1890,Z2604⟩,⟨⟨Z609,Z3721,Z609,Z609⟩,(R u27 Z1343 27),(R u57 Z2081 57),Z2753⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3874,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1512,(R Z2302 u61 61),(R u56 Z2875 56)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3380,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1027 u5 5),Z3997,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1757,(R u57 Z2493 57)⟩,⟨⟨(R u27 Z477 27),Z3578,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R (R Z1213 u96 96) u120 120),Z4139,(R (R Z1213 u96 96) u120 120),(R (R Z1213 u96 96) u120 120)⟩,Z1926,(R Z2641 u123 123)⟩,⟨⟨(R u6 Z642 6),Z3762,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1394 32),(R (R Z2164 u105 105) u122 122),Z2778⟩,⟨⟨Z814,Z3900,Z814,Z814⟩,(R u32 Z1538 32),Z2335,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3097 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z3907,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1544 32),(R u48 Z2341 48)⟩,⟨⟨(R u71 Z310 71),Z3388,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,Z4004,Z1035,Z1035⟩,(R Z1769 u36 36),(R u57 Z2503 57)⟩,⟨⟨(R u27 Z486 27),Z3596,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u57 Z1226 57),Z4152,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1944 70),Z2647⟩,⟨⟨(R u6 Z651 6),Z3776,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1424 u91 91) u96 96),(R Z2169 u122 122),Z2788⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,Z3933,Z878,Z878⟩,(R u32 Z1595 32),(R Z2378 u112 112)⟩,⟨⟨(R u1 Z373 1),Z3434,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z4027,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1833 100),Z2545⟩,⟨⟨(R Z549 u44 44),Z3635,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1283,(R u7 Z1977 7),Z2700⟩,⟨⟨(R u7 Z691 7),Z3808,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1462,(R (R Z2220 u105 105) u123 123),(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3317,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z937,Z3958,Z937,Z937⟩,(R u1 Z1656 1),Z2398⟩,⟨⟨Z424,Z3489,Z424,Z424⟩,⟨(R u7 Z1113 7),Z4081,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1866,Z2577⟩,⟨⟨Z579,Z3699,Z579,Z579⟩,(R Z1317 u122 122),(R u56 (R u48 Z2019 48) 56),Z2733⟩,⟨⟨(R u71 Z727 71),Z3854,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1488,Z2278,(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3341,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u84 Z1001 84),Z3978,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u100 Z1721 100),(R u48 Z2437 48)⟩,⟨⟨Z457,Z3540,Z457,Z457⟩,⟨(R u71 Z1150 71),Z4125,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1902 u69 69),(R Z2615 u59 59)⟩,⟨⟨Z618,Z3737,Z618,Z618⟩,(R (R u27 Z1348 27) u59 59),Z2124,Z2758⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3879,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1525,(R (R Z2323 u105 105) u125 125),(R (R u56 Z2884 56) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z837 65),Z3917,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1549,Z2346⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3410,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1043,Z4010,Z1043,Z1043⟩,(R u100 Z1777 100),(R u121 Z2516 121)⟩,⟨⟨Z496,Z3613,Z496,Z496⟩,⟨(R u57 Z1234 57),Z4157,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1950 70),(R u56 Z2658 56)⟩,⟨⟨(R u70 Z664 70),Z3783,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1436,Z2185,(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 Z3245 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z886 84),Z3937,(R u84 Z886 84),(R u84 Z886 84)⟩,(R (R u32 Z1609 32) u64 64),(R u48 Z2383 48)⟩,⟨⟨(R u1 Z383 1),Z3441,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1086 70),Z4049,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1840 100),Z2553⟩,⟨⟨(R Z553 u44 44),Z3644,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1293 u58 58),(R u71 Z1993 71),Z2712⟩,⟨⟨(R u7 Z700 7),Z3825,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1471,Z2252,Z2819⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3321,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u84 Z981 84),Z3962,(R u84 Z981 84),(R u84 Z981 84)⟩,(R u65 Z1673 65),Z2419⟩,⟨⟨Z431,Z3498,Z431,Z431⟩,⟨(R u7 Z1122 7),Z4087,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1876 u5 5),(R Z2588 u122 122)⟩,⟨⟨Z590,Z3710,Z590,Z590⟩,(R Z1321 u122 122),(R u57 Z2067 57),Z2742⟩,⟨⟨Z735,Z3861,Z735,Z735⟩,(R u32 Z1493 32),Z2289,(R u56 Z2862 56)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3357,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1008,Z3984,Z1008,Z1008⟩,Z1727,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨Z466,Z3568,Z466,Z466⟩,⟨(R u71 Z1156 71),Z4130,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1915 6),(R Z2620 u59 59)⟩,⟨⟨(R Z627 u69 69),Z3754,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1379 27),(R (R Z2140 u44 44) u58 58),(R u56 Z2764 56)⟩,⟨⟨(R u1 Z800 1),Z3883,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1530 u96 96),(R (R Z2328 u105 105) u125 125),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3184 u58 58) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z852,Z3921,Z852,Z852⟩,Z1576,Z2361⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3417,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),Z4014,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1784,(R u121 Z2525 121)⟩,⟨⟨Z513,Z3617,Z513,Z513⟩,⟨(R u121 Z1252 121),Z4165,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1962 7),(R u84 Z2677 84)⟩,⟨⟨(R u70 Z673 70),Z3789,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1451 u61 61),(R (R Z2194 u44 44) u59 59),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z909 27),Z3942,(R u27 Z909 27),(R u27 Z909 27)⟩,(R (R u32 Z1613 32) u64 64),(R u48 Z2387 48)⟩,⟨⟨(R u65 Z396 65),Z3452,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z4056,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1847 100),(R Z2563 u58 58)⟩,⟨⟨Z563,Z3661,Z563,Z563⟩,Z1297,(R u71 Z2000 71),Z2723⟩,⟨⟨(R u7 Z706 7),Z3829,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1479 u125 125),Z2259,Z2843⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3326,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z991 84),Z3968,(R u84 Z991 84),(R u84 Z991 84)⟩,(R Z1687 u105 105),Z2424⟩,⟨⟨Z440,Z3505,Z440,Z440⟩,⟨(R u7 Z1129 7),Z4114,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1884,(R Z2593 u122 122)⟩,⟨⟨(R Z602 u5 5),Z3716,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1334 27),(R u57 Z2076 57),(R Z2750 u125 125)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3866,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1499,(R Z2299 u61 61),(R u56 Z2869 56)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3375,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1019,Z3994,Z1019,Z1019⟩,Z1736,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z472,Z3574,Z472,Z472⟩,⟨(R u56 (R u32 Z1172 32) 56),Z4135,(R u56 (R u32 Z1172 32) 56),(R u56 (R u32 Z1172 32) 56)⟩,(R u6 Z1923 6),Z2627⟩,⟨⟨(R u6 Z635 6),Z3759,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1387 32),Z2156,(R u56 Z2768 56)⟩,⟨⟨(R u1 Z808 1),Z3896,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 (R u27 Z1535 27) 32),(R u48 Z2332 48),Z3052⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3209 u122 122) u125 125),Z35,Z35⟩,⟨(R Z868 u20 20),Z3927,(R Z868 u20 20),(R Z868 u20 20)⟩,(R Z1584 u96 96),Z2372⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3425,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),Z4022,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1827 100),(R u121 Z2532 121)⟩,⟨⟨(R Z526 u91 91),Z3625,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1269,(R u7 Z1971 7),(R u100 Z2687 100)⟩,⟨⟨(R u70 Z679 70),Z3801,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1456,Z2203,(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z921 u20 20),Z3948,(R Z921 u20 20),(R Z921 u20 20)⟩,(R u1 Z1649 1),(R u48 Z2392 48)⟩,⟨⟨(R u65 Z408 65),Z3477,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1102 70),Z4061,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1851 100),Z2568⟩,⟨⟨Z575,Z3670,Z575,Z575⟩,Z1303,Z2005,Z2727⟩,⟨⟨(R u71 Z720 71),Z3837,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1483 32),(R u100 Z2269 100),Z2847⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3333,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u84 Z997 84),Z3974,(R u84 Z997 84),(R u84 Z997 84)⟩,Z1701,(R Z2430 u112 112)⟩,⟨⟨Z450,Z3522,Z450,Z450⟩,⟨(R u71 Z1142 71),Z4120,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1892,Z2606⟩,⟨⟨Z610,Z3722,Z610,Z610⟩,(R (R u27 Z1344 27) u59 59),(R u57 Z2083 57),(R u56 Z2754 56)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3875,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1513,Z2304,(R u56 Z2878 56)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3382,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1028 u5 5),Z3998,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1758,(R u57 Z2496 57)⟩,⟨⟨Z478,Z3579,Z478,Z478⟩,⟨Z1216,Z4147,Z1216,Z1216⟩,(R u70 Z1935 70),(R Z2642 u123 123)⟩,⟨⟨(R u6 Z644 6),Z3763,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u84 Z1415 84),(R Z2165 u105 105),Z2784⟩,⟨⟨(R u65 Z821 65),Z3901,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 (R u27 Z1539 27) 32),Z2336,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2209013 ok2209013)
