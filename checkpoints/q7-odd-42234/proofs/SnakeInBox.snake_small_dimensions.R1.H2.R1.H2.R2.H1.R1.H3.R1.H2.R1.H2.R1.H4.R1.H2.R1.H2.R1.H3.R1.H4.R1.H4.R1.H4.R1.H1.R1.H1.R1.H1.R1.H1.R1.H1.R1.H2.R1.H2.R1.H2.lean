import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2477597 : Store4 := (node (node (node (node (node (lf 155655) (lf 101167217803412) (lf 122060556427466) (lf 14630469637)) (node (lf 1812127763) (lf 104466222637210) (lf 531485236082032678) (lf 835601)) (node (lf 6241394717) (lf 140200551833759) (lf 8121147447) (lf 138550679928886)) (node (lf 8560081976655523119240) (lf 7449747535) (lf 141304359002305) (lf 17046683760))) (node (node (lf 319495) (lf 31339772813353) (lf 68725718556749) (lf 10201653272)) (node (lf 117110136283283) (lf 68723570810909) (lf 62129722712141) (lf 105563317338136)) (node (lf 3468267126628559306774) (lf 141300197728433) (lf 141303956054201) (lf 119859653066816)) (node (lf 15906250925) (lf 5839151171) (lf 3244301) (lf 15906250925))) (node (node (lf 1679505) (lf 66524816023593) (lf 6376054863) (lf 14630469639)) (node (lf 100615582834835) (lf 139100905971869) (lf 69826572574799) (lf 116559507521576)) (node (lf 4362346525) (lf 43435608825923) (lf 8255135803) (lf 14227783764)) (node (lf 12819226791) (lf 4353854988144777773126) (lf 3211553) (lf 12819226791))) (node (node (lf 1433735) (lf 101716973658265) (lf 51683221241888) (lf 11275477032)) (node (lf 7969714099905612644488) (lf 69823216705591) (lf 1007735) (lf 12080431156)) (node (lf 56628540153895) (lf 58829979623499) (lf 2089087) (lf 14630600794)) (node (lf 3557187619) (lf 5973385289) (lf 10200743941) (lf 3557187619)))) (node (node (node (lf 9798992004) (lf 31339772796951) (lf 1810525) (lf 868357)) (node (lf 10403111059) (lf 1548349) (lf 62129454243881) (lf 917521)) (node (lf 14832345243) (lf 1581121) (lf 7986798679) (lf 116560715481146)) (node (lf 58827831877675) (lf 16040714443) (lf 141304291852480) (lf 58827831877675))) (node (node (lf 1368199) (lf 35737953558553) (lf 139103053766861) (lf 12080701492)) (node (lf 117110136348821) (lf 139101174472891) (lf 68727060930637) (lf 119856968712216)) (node (lf 14966595743) (lf 9445602264933595480224) (lf 140754200232120) (lf 136352327729216)) (node (lf 8707709976289488486564) (lf 3394597273064513765396) (lf 3211535) (lf 8707709976289488486564))) (node (node (lf 1417373) (lf 101717107974313) (lf 8523603999) (lf 868359)) (node (lf 819742003734659206) (lf 9298023808194401632412) (lf 16040706222) (lf 11275157544)) (node (lf 725166411895472272) (lf 56630151028807) (lf 563017031415988284) (lf 14227996756)) (node (lf 1450033) (lf 4353854988144777674774) (lf 3350935) (lf 1450033))) (node (node (lf 1695919) (lf 136902151184553) (lf 1941737) (lf 12215001142)) (node (lf 50031738724379) (lf 69823216672799) (lf 1007667) (lf 138550545711156)) (node (lf 95668787273862) (lf 1679437) (lf 572024230268092478) (lf 139652607492186)) (node (lf 3691405331) (lf 66526426865689) (lf 12080021509) (lf 3691405331)))) (node (node (node (lf 303109) (lf 4353683833214512447510) (lf 6241869853) (lf 16643981317)) (node (lf 46732801122323) (lf 33539064504349) (lf 66528037642313) (lf 16912449553)) (node (lf 12684861589) (lf 292766964886405152) (lf 545000433883349080) (lf 12483117114)) (node (lf 102816082665643) (lf 5436448841) (lf 3195139) (lf 102816082665643))) (node (node (lf 684626317392527492) (lf 66524279136281) (lf 1135028616763703500) (lf 12885426183)) (node (lf 47830433718291) (lf 139100906021037) (lf 16980484269) (lf 136349643374616)) (node (lf 12819095703) (lf 1613893) (lf 8389615723) (lf 704584)) (node (lf 7449600047) (lf 121510599237829) (lf 3277077) (lf 7449600047))) (node (node (lf 253969) (lf 106115288719513) (lf 140202699612319) (lf 16644104312)) (node (lf 3246879176145877778452) (lf 35738356244527) (lf 508967238281003056) (lf 139649252048936)) (node (lf 29139809902627) (lf 56630687948871) (lf 141304224653533) (lf 14630469718)) (node (lf 106114751783085) (lf 66526426882133) (lf 3285391) (lf 106114751783085))) (node (node (lf 401425) (lf 9150449853405433495704) (lf 1613989) (lf 589841)) (node (lf 120407060603027) (lf 140200686117047) (lf 8121131093) (lf 12214403126)) (node (lf 57727649128487) (lf 13758980293) (lf 141304358887615) (lf 16912449638)) (node (lf 4279914871868140961828) (lf 66526426767385) (lf 12885426181) (lf 4279914871868140961828)))) (node (node (node (lf 1351813) (lf 855785096552431766) (lf 8389369941) (lf 17046683653)) (node (lf 83417800140907063963435012) (lf 35738221977645) (lf 16712016041) (lf 92369177608216)) (node (lf 6375612447) (lf 141300197744825) (lf 545000433077911608) (lf 139650460008506)) (node (lf 12684992683) (lf 6107603027) (lf 3227913) (lf 12684992683))) (node (node (lf 630801) (lf 31339638497305) (lf 1135028616360984732) (lf 14227767303)) (node (lf 47832447049751) (lf 139101174472885) (lf 69826572574827) (lf 100066832859176)) (node (lf 2214846489) (lf 11953832472922519257092) (lf 8523833435) (lf 917576)) (node (lf 16040468655) (lf 120960776315028) (lf 3277079) (lf 16040468655))) (node (node (lf 1302673) (lf 136901614297241) (lf 6376104017) (lf 17046757502)) (node (lf 119307817394327) (lf 35738356211743) (lf 974965) (lf 12080185396)) (node (lf 12148088997) (lf 3837319128084159971396) (lf 140754468831452) (lf 16643981398)) (node (lf 864788446912544912) (lf 5973401625) (lf 1089543) (lf 864788446912544912))) (node (node (lf 1450129) (lf 4501275802401721630746) (lf 531485236149411910) (lf 704529)) (node (lf 120409073868947) (lf 140200551866551) (lf 7852433461) (lf 12214648886)) (node (lf 128104984289445) (lf 15906480325) (lf 140754602934462) (lf 16912449642)) (node (lf 103916265447573) (lf 1794139) (lf 14227767301) (lf 103916265447573))))) (node (node (node (node (lf 9518817198302440767492) (lf 103366241058964) (lf 122060556427418) (lf 14630821978)) (node (lf 5570224147) (lf 855787295844155546) (lf 1908841) (lf 1187942)) (node (lf 10805813403) (lf 7084410014100092207262) (lf 8523800679) (lf 139650191573046)) (node (lf 8560118005452542083208) (lf 7449731143) (lf 141304358969537) (lf 138555109113976))) (node (node (lf 581639) (lf 31339772813337) (lf 121510733455565) (lf 11274616839)) (node (lf 99516339658901) (lf 106115557187765) (lf 62129722712109) (lf 10201137176)) (node (lf 10805829787) (lf 141300197695665) (lf 136904835801273) (lf 12885737536)) (node (lf 12684992677) (lf 5839151123) (lf 3260685) (lf 12684992677))) (node (node (lf 1286277) (lf 66524816023577) (lf 8523604055) (lf 14630838362)) (node (lf 100615985504407) (lf 7084401006900703232156) (lf 69826572574767) (lf 11274993704)) (node (lf 4362346521) (lf 47833655337027) (lf 2072701) (lf 119860995244116)) (node (lf 16040452263) (lf 3468384250458863616022) (lf 3277089) (lf 16040452263))) (node (node (lf 1695879) (lf 136901614280873) (lf 51683221176352) (lf 12080021521)) (node (lf 7969822186296669536392) (lf 69823216705583) (lf 974931) (lf 12080463924)) (node (lf 56628540137507) (lf 58829979607107) (lf 572024230805094494) (lf 14630649946)) (node (lf 3557187603) (lf 8120901717) (lf 10201636888) (lf 3557187603)))) (node (node (node (lf 1089541) (lf 30239992635415) (lf 6241869909) (lf 1089642)) (node (lf 84672462880915) (lf 35738222026805) (lf 66527500755017) (lf 1187952)) (node (lf 10805813397) (lf 292768064666533936) (lf 7986798647) (lf 12482953274)) (node (lf 58827831894059) (lf 16040845519) (lf 141304157634752) (lf 58827831894059))) (node (node (lf 40134926082057) (lf 66524816023607) (lf 139103053766813) (lf 12214255623)) (node (lf 6641530511650192507012) (lf 103916399665325) (lf 68727060930605) (lf 10201382936)) (node (lf 10671579287) (lf 9445602264933327044768) (lf 136904768684216) (lf 138551351017536)) (node (lf 1433647) (lf 4280059004650550607892) (lf 3244303) (lf 1433647))) (node (node (lf 1679517) (lf 101717107974297) (lf 69825364451415) (lf 1106026)) (node (lf 1253401) (lf 9298023808193998979228) (lf 62129856946281) (lf 11275206696)) (node (lf 864779649745649808) (lf 56630687899719) (lf 563017030879117372) (lf 136353669906516)) (node (lf 62126769446959) (lf 1777753) (lf 3227973) (lf 62126769446959))) (node (node (lf 927837191354318982) (lf 136902151184537) (lf 1908933) (lf 12483436602)) (node (lf 50031738740763) (lf 106115691405495) (lf 679987) (lf 139650057355316)) (node (lf 100067236438150) (lf 6241787981) (lf 572022031244836926) (lf 868454)) (node (lf 3959840803) (lf 8120901705) (lf 12080685108) (lf 3959840803)))) (node (node (node (lf 565253) (lf 104465954168998) (lf 68725718605909) (lf 16644087928)) (node (lf 29139004497941) (lf 68723570860085) (lf 66528037642281) (lf 16912621692)) (node (lf 14832345237) (lf 106115691421881) (lf 545000433883349048) (lf 12483166266)) (node (lf 11678351531) (lf 7583965261) (lf 3219847) (lf 11678351531))) (node (node (lf 756683911430455428) (lf 35737953542185) (lf 995415378645057692) (lf 12886007872)) (node (lf 47830836387863) (lf 139100906021021) (lf 138554371571884) (lf 138548666662936)) (node (lf 14966579351) (lf 46734143692867) (lf 8389615707) (lf 14630469704)) (node (lf 11879702699) (lf 121510599237781) (lf 3162391) (lf 11879702699))) (node (node (lf 385041) (lf 136902151184567) (lf 122610177917086) (lf 16912449543)) (node (lf 3246879176145877778440) (lf 35738356244511) (lf 508967238280806448) (lf 100067638165556)) (node (lf 29140078370853) (lf 57729259987013) (lf 141304224653501) (lf 835670)) (node (lf 106114751783081) (lf 48934106603545) (lf 3252619) (lf 106114751783081))) (node (node (lf 663569) (lf 1531963) (lf 15906709669) (lf 1187912)) (node (lf 120409073885339) (lf 140200686117039) (lf 8121131061) (lf 116560447045686)) (node (lf 31338833158153) (lf 14832738507) (lf 141304358756543) (lf 17046683750)) (node (lf 4279914871868140961812) (lf 136903762026649) (lf 12885991488) (lf 4279914871868140961812)))) (node (node (node (lf 1613957) (lf 104465886920854) (lf 6241820701) (lf 17046741118)) (node (lf 83418980732527781374738436) (lf 68723839311925) (lf 16644907176) (lf 98966247473176)) (node (lf 4228112407) (lf 106115691323553) (lf 544999333566283832) (lf 12885491776)) (node (lf 15906218155) (lf 5704933443) (lf 3326217) (lf 15906218155))) (node (node (lf 9887797121271134814212) (lf 66524279119913) (lf 1826911) (lf 14228185172)) (node (lf 84022336846697872777953286) (lf 139101174472877) (lf 69826572574823) (lf 102265856147496)) (node (lf 4362346527) (lf 11953868503918561476612) (lf 8523833403) (lf 16643981384)) (node (lf 11745452199) (lf 118761551593620) (lf 3195163) (lf 11745452199))) (node (node (lf 1433745) (lf 106115288703145) (lf 6376103969) (lf 10200743953)) (node (lf 119307817394325) (lf 69823350956087) (lf 1007733) (lf 116560312827956)) (node (lf 12148121765) (lf 3246987285079943315464) (lf 140754468831420) (lf 16912449622)) (node (lf 864788446912512144) (lf 66526426882121) (lf 1106053) (lf 864788446912512144))) (node (node (lf 1543675923) (lf 105016045559963) (lf 531485236149411878) (lf 1187926)) (node (lf 837756402579759250) (lf 140200551866543) (lf 8523817079) (lf 12214681654)) (node (lf 128105521225897) (lf 15906611405) (lf 1153061708313116862) (lf 17046683754)) (node (lf 103915996881045) (lf 4501428942933745877066) (lf 14228168788) (lf 103915996881045))))) (node (node (node (node (lf 1204357) (lf 846777897163456660) (lf 120960977551514) (lf 835589)) (node (lf 10134659219) (lf 103366643761306) (lf 66528037642343) (lf 868369)) (node (lf 10537361557) (lf 9371810785588751483038) (lf 8523800663) (lf 105565599039546)) (node (lf 8560118009301034107016) (lf 7449862223) (lf 141304224751809) (lf 139654620758136))) (node (node (lf 1122439) (lf 66524279136309) (lf 139103053766869) (lf 11275395112)) (node (lf 117108525703317) (lf 106115557187757) (lf 68726792478797) (lf 116558433779736)) (node (lf 10805829783) (lf 9445602264933595545776) (lf 140754200363224) (lf 12885770304)) (node (lf 15906218149) (lf 1744981) (lf 3326221) (lf 15906218149))) (node (node (lf 1417349) (lf 66524279021593) (lf 6376054815) (lf 835591)) (node (lf 711652314142883974) (lf 9298023808194401697964) (lf 69826438324327) (lf 119858042454056)) (node (lf 87045020344130017658339344) (lf 56629748359235) (lf 563017031416119388) (lf 14227914836)) (node (lf 16040583343) (lf 4353854988144777773078) (lf 3162411) (lf 16040583343))) (node (node (lf 1433759) (lf 136901614280857) (lf 51682952740896) (lf 12080783412)) (node (lf 7969822190145161560200) (lf 69823216705567) (lf 974899) (lf 12080513076)) (node (lf 56628540203047) (lf 120410416455883) (lf 572024230805094462) (lf 136354072559706)) (node (lf 3959873587) (lf 5973385241) (lf 11274616837) (lf 3959873587)))) (node (node (node (lf 73733) (lf 4353710855362368127014) (lf 6241869901) (lf 917509)) (node (lf 1220629) (lf 68723839311931) (lf 66527500754985) (lf 16643981329)) (node (lf 12684894365) (lf 292768064666533920) (lf 7986667575) (lf 119859250413626)) (node (lf 58827831861283) (lf 5436465225) (lf 3162371) (lf 58827831861283))) (node (node (lf 79791760533807327459983364) (lf 31339772715033) (lf 139103053717709) (lf 12214919222)) (node (lf 7822122132367603810436) (lf 103916399665309) (lf 13429788193594314162220) (lf 10201415704)) (node (lf 12819095707) (lf 9445602263833815416992) (lf 1153058409375531192) (lf 139650862661696)) (node (lf 7449468971) (lf 4280040988602572242964) (lf 3260687) (lf 7449468971))) (node (node (lf 1679533) (lf 136901614297269) (lf 69825364418591) (lf 1106032)) (node (lf 18143619768329) (lf 1564735) (lf 62129856913489) (lf 136350717116456)) (node (lf 2617548835) (lf 56630151012419) (lf 4612235521360850026556) (lf 138552693194836)) (node (lf 62126769446957) (lf 5973401685) (lf 3342661) (lf 62126769446957))) (node (node (lf 139273) (lf 136901614182553) (lf 1908901) (lf 12885426193)) (node (lf 50031738707987) (lf 140200686117051) (lf 549504033510539314) (lf 102266795671606)) (node (lf 1384489) (lf 7315497029) (lf 4686022498755334094910) (lf 917606)) (node (lf 3959840787) (lf 5973286937) (lf 12214902838) (lf 3959840787)))) (node (node (node (lf 1122437) (lf 104465954168982) (lf 68725718605853) (lf 16912449541)) (node (lf 46732801155093) (lf 68723570860077) (lf 62129453998121) (lf 17046683665)) (node (lf 14832607389) (lf 106115691421873) (lf 545000433883217976) (lf 136351925076026)) (node (lf 12483674283) (lf 7583965257) (lf 3326211) (lf 12483674283))) (node (node (lf 237585) (lf 35737953542169) (lf 1135028616763703452) (lf 589831)) (node (lf 47832447000599) (lf 106115557138605) (lf 1957999) (lf 139648178307096)) (node (lf 14966841503) (lf 46734412128323) (lf 8389615675) (lf 835656)) (node (lf 11879702695) (lf 121510330671253) (lf 3211543) (lf 11879702695))) (node (node (lf 647185) (lf 101717107875993) (lf 139652943691934) (lf 16912539772)) (node (lf 3246879176145877762056) (lf 69823350956091) (lf 508967238012370992) (lf 102266661453876)) (node (lf 99517413531813) (lf 40136939708425) (lf 141304224522429) (lf 868438)) (node (lf 106114751766697) (lf 5973401673) (lf 3187075) (lf 106114751766697))) (node (node (lf 1187977) (lf 4501284810151336230954) (lf 15906414757) (lf 14227767313)) (node (lf 102815008776339) (lf 140200686117023) (lf 8389566549) (lf 12214517814)) (node (lf 3837174995301750325256) (lf 15906480331) (lf 140754603065566) (lf 917610)) (node (lf 4279896855820162596884) (lf 14564360344) (lf 589829) (lf 4279896855820162596884)))) (node (node (node (lf 73735) (lf 1515577) (lf 8389369933) (lf 1187975)) (node (lf 99516071190675) (lf 68723839311917) (lf 1941613) (lf 100065759117336)) (node (lf 6375596055) (lf 141300197744801) (lf 141303956185305) (lf 116561118134336)) (node (lf 11879686309) (lf 5704933395) (lf 3178765) (lf 11879686309))) (node (node (lf 1286289) (lf 66524279119897) (lf 6376087639) (lf 704519)) (node (lf 84023517438318590189256710) (lf 139101174472861) (lf 62129856897103) (lf 105564391079976)) (node (lf 35736342732825) (lf 14295867589) (lf 8255266907) (lf 16912449608)) (node (lf 12819226795) (lf 120960574849172) (lf 3277083) (lf 12819226795))) (node (node (lf 1695889) (lf 106115288703129) (lf 51683221241936) (lf 10201735192)) (node (lf 119307280490633) (lf 69823350956079) (lf 958547) (lf 12080300084)) (node (lf 1368103) (lf 3837319128084159971336) (lf 140754468700348) (lf 17046683734)) (node (lf 3691421747) (lf 48934106505241) (lf 1089553) (lf 3691421747))) (node (node (lf 1812111379) (lf 103916399583387) (lf 531481937547149350) (lf 14630469649)) (node (lf 981871590655615122) (lf 140200551866527) (lf 8121147495) (lf 12214730806)) (node (lf 6789194545579406164104) (lf 1695823) (lf 140203706269886) (lf 16643981424)) (node (lf 103366442524836) (lf 4501428942933745877018) (lf 704517) (lf 103366442524836))))) (node (node (node (node (lf 1204359) (lf 1499191) (lf 122060489179290) (lf 1089638)) (node (lf 10403094675) (lf 104466155389082) (lf 62129454243913) (lf 1187946)) (node (lf 12684861595) (lf 9371810785588483047582) (lf 8523800631) (lf 12482838586)) (node (lf 1400875) (lf 14966972619) (lf 141304291885248) (lf 139654889193596))) (node (node (lf 1237127) (lf 35737953558569) (lf 121510733455517) (lf 12080021511)) (node (lf 117110136316053) (lf 106115557187741) (lf 68726792478765) (lf 10201251864)) (node (lf 12819112095) (lf 9445602264933595545760) (lf 140754200363192) (lf 12885819456)) (node (lf 15906349229) (lf 4280059004650550607940) (lf 3162383) (lf 15906349229))) (node (node (lf 1679493) (lf 106115288719541) (lf 8523604047) (lf 1106022)) (node (lf 819742003801809030) (lf 9298023808194401697948) (lf 69826438324303) (lf 11275124776)) (node (lf 106113677910169) (lf 47834058006599) (lf 563017031416119356) (lf 14227947604)) (node (lf 8781505959783715651750) (lf 4353827965996922093590) (lf 3195179) (lf 8781505959783715651750))) (node (node (lf 1695903) (lf 106115288604825) (lf 50583441113120) (lf 12214255633)) (node (lf 1269787) (lf 69823216672815) (lf 1007699) (lf 136351522422836)) (node (lf 100617059377319) (lf 13826097355) (lf 572024230804963390) (lf 138553095848026)) (node (lf 3691405347) (lf 66526426865737) (lf 11275378728) (lf 3691405347)))) (node (node (node (lf 172037) (lf 4353710855362368126998) (lf 8389369947) (lf 1089648)) (node (lf 29138736029715) (lf 33539064504365) (lf 57731273269289) (lf 16644186232)) (node (lf 14832378013) (lf 292768064398032928) (lf 2039929) (lf 12483084346)) (node (lf 10994736874783114616866) (lf 7583965263) (lf 3187075) (lf 10994736874783114616866))) (node (node (lf 79791760605864921497911300) (lf 66524279136297) (lf 139103053717661) (lf 12483354682)) (node (lf 1237015) (lf 139100906021045) (lf 16980484301) (lf 10201464856)) (node (lf 14966579355) (lf 4765294659) (lf 8523849851) (lf 14227767368)) (node (lf 7449468967) (lf 4280059004650550493204) (lf 3195157) (lf 7449468967))) (node (node (lf 918828892453732484) (lf 106115288719529) (lf 140202699612367) (lf 16643981319)) (node (lf 48930482233367) (lf 35738356244535) (lf 508967238281003088) (lf 138549740404776)) (node (lf 1351717) (lf 56630687883331) (lf 563013732344234044) (lf 139652204838996)) (node (lf 62126769446953) (lf 48934106603593) (lf 3342701) (lf 62126769446953))) (node (node (lf 270353) (lf 7084382990303170461848) (lf 1941701) (lf 12886089792)) (node (lf 10404368998033204142098) (lf 106115691372703) (lf 8389599349) (lf 105565330604086)) (node (lf 22542605918217) (lf 7315628109) (lf 141304358887647) (lf 16643981414)) (node (lf 1482805) (lf 8120901657) (lf 12483338298) (lf 1482805)))) (node (node (node (lf 1220741) (lf 101167352037526) (lf 6241820749) (lf 16912523388)) (node (lf 46732801187861) (lf 68723570860061) (lf 66527500509225) (lf 17046839422)) (node (lf 2214846487) (lf 106115691421857) (lf 4464643554372395663416) (lf 138550948364346)) (node (lf 11611234469) (lf 5839167571) (lf 3178761) (lf 11611234469))) (node (node (lf 368657) (lf 66524816023605) (lf 1135028616763637916) (lf 1105992)) (node (lf 47832446984211) (lf 106115557138589) (lf 62129856929895) (lf 98967321215016)) (node (lf 1318945) (lf 46734412161093) (lf 8523833451) (lf 868424)) (node (lf 12819243183) (lf 120960776315076) (lf 3227927) (lf 12819243183))) (node (node (lf 9961593105864873607174) (lf 136901614297257) (lf 6376104025) (lf 17046683655)) (node (lf 119307280507029) (lf 35738356211759) (lf 508966138500743216) (lf 105565196386356)) (node (lf 11611218085) (lf 48933703852103) (lf 139104127525053) (lf 917590)) (node (lf 797232803100295312) (lf 8120901719) (lf 3219847) (lf 797232803100295312))) (node (node (lf 1319057) (lf 4501284810151336230938) (lf 129757942939812) (lf 14228267092)) (node (lf 120409073901723) (lf 105015911309487) (lf 8389566517) (lf 119858981978166)) (node (lf 3837174995301750308872) (lf 14832738501) (lf 140754603065534) (lf 16643981418)) (node (lf 4279914870218672078868) (lf 16644776088) (lf 1089608) (lf 4279914870218672078868)))) (node (node (node (lf 188423) (lf 35737953558581) (lf 8389369885) (lf 10200743943)) (node (lf 117108257235091) (lf 68723570810925) (lf 68727060930667) (lf 102264782405656)) (node (lf 6375858207) (lf 141300197728441) (lf 141303956185273) (lf 12885606464)) (node (lf 12685025453) (lf 6107619411) (lf 3195149) (lf 12685025453))) (node (node (lf 1417361) (lf 35737953443865) (lf 8523604059) (lf 1106006)) (node (lf 84023517546408279781031942) (lf 139100905971885) (lf 62129856897071) (lf 11274879016)) (node (lf 2214830105) (lf 116561924366468) (lf 8255266875) (lf 17046683720)) (node (lf 16040452267) (lf 48934106488855) (lf 3178785) (lf 16040452267))) (node (node (lf 1302663) (lf 136902151184565) (lf 423388948413939744) (lf 11274616849)) (node (lf 6789122479188201341064) (lf 69823350956063) (lf 958515) (lf 119858847760436)) (node (lf 56627600613411) (lf 3837319128084159954952) (lf 139104060407996) (lf 14630568026)) (node (lf 3959857203) (lf 66526426882073) (lf 1187973) (lf 3959857203))) (node (node (lf 5570207763) (lf 104466222637226) (lf 4353927054535982366758) (lf 14630920282)) (node (lf 2214830101) (lf 140200551833775) (lf 8121147479) (lf 136351656640566)) (node (lf 8560118009301034123428) (lf 6376005711) (lf 141304359002361) (lf 16912449648)) (node (lf 103366442524820) (lf 122610379350171) (lf 1089622) (lf 103366442524820))))))
set_option maxRecDepth 524288 in
private def p2477597 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5c00d83bc8cdf0f443f0466b8afa15d4176858a8ccb13fc46a45b980ae02ec2d685d10b71135e0ef81f080b714241e0403f807e19ec450868b0d06142402d805d0d0e132425b87bf0d2e14dc453403f807e1a2a066c52f114d01660e784d6807f1a4c4508683118e24b425d869711e619ac29a805b0b06016425a857d060619bc01e803f0592033420488e112261992463c6830cf619cc1a587b50d06121c33940cd8d26102406684dd11e21a1a066c683118e19cc243867b06960e541f9865d07961424204835d078e0334233492d896a12ec2ba86968a970a342a5492b89ea1512494c443097214dc2828562924f050c18649258a761ee2491c5830a51248629788e0915b0224456491f8a6e1592469c4fd11a5247627e851092370224140491987d6146245cc3eb0a21226603c8077059a226445c832a913301e403b8898922f050c0e78310919b0f54466491587e21462489c24d0a56244623681fc921f0e7c21e83d7078124361a5839506b1242e24883e70fc1242627d8907887e158a482c2d50ac916ae2d5805692071244288456d859a15b2480c523065523fe1cf83c491fb13142b148fb85c2159a47cc58110d923de28688f5873e10f41e248f3808200f421b88a100ba0104475861d8c3a177c004454f853613dc2a748f18a620b1a477c19304fd23b61f1851491d703e445648e98a621522450c8e90d1610ec20488a108b923a633d83d50ce5239e299854891cb14cc2a248838a6a220a401c5351005238e05380e491c30a6c46fc4f70a91237625b847891b70e541f5845c91b3077c14581f091af028410148d587c61f8245dc5371175234e27883e30f7523461f288c4919f0f84466c39508b9232e0ee84ec9193073c185487d89e20fa443e48c7808200f421c487b8a1221ea462c14308c1230e284839710f51f2e28687ca9183073c0ba488187a613e444048bf839e134245ec397074d22ee25c85629173094c33448b784ae085a45ac4190a8922ce131852691630e5c1d548af872e13b2419c143106522b61b384068ff70b543fd48ab85aa2052454c4c508f1229e2218562914b0e5c20c83aa9147050c06848a1872a19ca44fc24d03f9227625b889091370e5426b4899859a0b8419482a90cd5225e262847a912b091428c48938a7e1eba09ec13d012603422c8c5d70b211f1e3e3805691230e54267488f8a6e131416d87de911b024c0f9488b85160c32444c4fd0a2d221e0ae847a8b3b167401d467f887610fc33f488585121522441c2930a9122061cb887f812a0eaa43ec2430a2919fe200867e8b1f0b3413f458d8b1e163243dc34b078121e604a81f2858f127c2a242c5858e012416248778a5e15223fbc2bd0fed21d61bb833e90e721cc36586bf090e1b1a439c873092a123c3b648738e72122439a42bb857612bc25887c9009e21c615e855c857715642ad82bb0f9121be11c802b01a91f2621587c890db0bc42bc486b857207fa434c2410a31219e2798237101521961eb851490c713f4245851090c314ec2b3485f89e620da42ec4f30a25216e245851290b310f42304857892e146242ac2e11029214e1e5851490a3124c289484f84ca149a423c507108d213616d881490970f2c294484984ca14a2423c2db0acd211616a8566908713fc2428841869611e241fc0a101f2022a1c0c23d10310dfe1bf8380907b121428c43a98026003c1d4483b854607f241cc4910a3120de2808514906b0a4c13b4833872a11923f2c4f70fc920c6157855e905f03e4143482d85721572415c503105312ec2b14827857207f23fcc2f10ff12096175821490470be41404821838201aa1c0c3810ac5207e12f8528875310641d4481d8976159240dc1e504190ebe007800d01a90e162b383850ac90ea61d484dd075d16ee2eb85ba903313cc28a481785520a0240ac4430a0a159a409c4ef0a2920462608562901f0ae41238326901b0abc140480b89fe1452403c013001e201a404c33d009d201e1cb83ac900b093410a4803851a1522400c4b1009d1ffe13485268ffb097c29347bd85da1ef23fdc43f0acd1fe612382148fef0aec02747f58b0a14a2008c011001e07d23f9c40f0a911fc62c287ef84a6149a3f6c5810ab11fae12985288fd30d441e0838508f11f9e2c082b90ab51f960ef829303e11f8e15a804e8fb70dcc3ed47e189e214423efc4fb0ac91ede27b87b686eb0dd40cd804e8fbb058423d47db86ea15623ecc19105051f5e0b181650f671ecc00147d5811a0eaa3e9c11505011f4607c84028f9f02d410747cd82c208323e5c0b507891f26214804e8f8f16a42c9c03b0b26167a3e2c4b708f51f0e2c780910b1b163400147c1800600ec2c685d50b391efe2bf85748f7b0a8c14047bb890a14423dcc50705c215923dbc29b0a8d1ed628484788f67015c2c885d70b511ec62d480568f5f079427647ad8a02144428a84850a3708ac39345198a36136428c47ab890a13f428947a9814e0eea3d3c48b0e711e9624287a389221cd23cac7950f251e6e11b86ee8f2b1e543cd81590f431bbc12086b88f3f1d143cec4850e911e6e3ca822f0456056435e479987ae0fac39847978de20f6c37a4795843a07f43c9c7910dde08dc3694791844a08ac36b478d8f1a1e3e1f183d70e811e363a5878b879a1d623c4c017010e041407d8059009d) (q (ReplayFast.packedGroup 6 0x1f024ecc6c911761b2a4e5c3f31395275e039806f08c9000e01680030b99275612c852693a714ec2a0876893a30b8c2dc49cf8b6616aa4e6c3f50a51272e1358528939316542e149c78dbe10f436e49c58e8610f43a049c38b7e05124e0c9c1048208dc35b49c18d7a08ec36b49bf937e08bc11d86d2937f1adc11286b8937b08ec28a49bb8a7614e438649b7936e26e621f84430ea126de3ae843d0ed104fe207876482731844327868d0efa1ac4230845d027e04e41c7c393071e1f1a4dac0a9056e07fa4d9c0b5079126c64d886b9048a1a724d8c231045e1a624d7c3eb0d7d26b62078768935704a403b49a98dfe1c544cb8784934f14d42988710929b253428849a58d5e1aac49e86a2934704cc06349a18a6614c43b048978a06225a4cfc40f0ec1267616a82e10ddd266e4cb86fd11761bea4ccc12f01f5265e28388fa932b0e54015835c9327019422a49918032005c100498f8a6a14bc38c498d826603123e6c9870f9901d609980c8806701d4019498b806603924c4c9890d7208a434c4989847e089c34e46439312190c2a285470526103c36f49898a6614d4386498787ae0fbc35348e587ae18ba40bc40f0b6d1f363ac83d90d61196636e83d70dcd19561ea848f069614241e480af08fa05740b082190df9190e32188e50e19194616782270615193628586468c97050c11f83108c8f079416782270f99190e207870c8c7f089c0b08175001a18ee1ec87ca8c6f0f344524633879e230a004c60f001118be2ff86368c5b17ec31946298be618ba312c5ed0c59185e30b86288c43184c31246038c3618822ebc60b0bad17562fb85d48ba717ac2e945d18bc617422e4c6070b91171e2f385c68b8b17bc2e245b78c0616da2edc2eb102d01ae2ef806a804b00540124033802a00ca018c01500610036036800c805f01b4017400d803a0032017c01d005d01ae2ed806a800f001c03540098c9a002231bc63f001118ce31d80088c5f18cc004462d8c5a0022314c6550011189632880088c43196400445d78c9600222eac6370011174e31480088ba3188400445c98c8e00222e3c6250011171631780088b6f190c004406180c2002202fc05f001100a60148008804b0094004406380c60022013c027001100ee2e4803a80071724001459b8b92166a02bc5d100ad16562e885948b67174c2db45998ba616622d7c5d70b8d16b62eb85ae8b4b17542e245a38baa16ca02bc5ad00ad00ee2d2803a8b43168401d45958b4600ea001c59500051e9e24287a6914b13d445247e98a121fa23ebc0210fad024e27b809285d3141c174498589ee26024a2c50d1289033628280cc827b08d409e48558a762152421c4b71085220e27d851281870944061486789ee220a42fc22510bd0ce61eb8866817b007c05e414580de051204dc00f013502fe00f80be8177007c05d402d80260ce2006c00d005900be006802e8133003c04c49558b0a25aa43ac25f1075076e12d895483af006c43a4033804a00ca055c017015502b600b80ac80f301e40eb414980f2076a018c025006101de03b8148818b009c06240c7804e031a064c02701910cfe00d833e83b301e40ec414b80ee052a0b5c02902d505a60148168820701dc081495986e20d9a42dc143046a0c321f8c2cd0ac9099e42d874b0f3e0fc410e82670d4a24761f7851887e3216c3a5895907e20bb43a782eb0de624744c2485b90b625e24c1c8150e81216e1f8831905d61bcc176874f0a0e1d144c1874b12b2247442d872e930b141c3cf851293071d141f882eb0de60bb43a78507059a16143a4874d0976257e297856487e31cbc3a2895f07e125fe225856292f309a44b14957890e1cba48ec21d044a255a2d4c3ef0701167e2978981098e015c2d485d70b3e25fc25384a50075169e2d380568fff066c0c943f1923a1bcc3ff874b0a021cbc1f887ff0e9625644bc433b86ba0d7c197833a9303107c150c2a10a9125fe2a3854505420a7c20e803a835f06c40d7820c85d30ba44bec4490acd0fc6133825b0d4a1b6c1f883808127024c15081f292f70e7c1e04979923a1bcc28088b90e5d25de2988975893e151a4a8c40f0e851ffe24c87ff123a1bcc3a0850d12a125a60ee850d016a25a24b9c43f117525c624c852a8b231644001496f881e23c22e5c5d30b9525b604681f292d70aa42ad4969844608424b3c53312cb103c2a249618a16058c23d495d844a144a081c1230206052248ec741049e209448e874b0cee18ec109816712ba1d3c3a2896112c7126429349618a0625424afc4870e9125762c1895c923b143c3c6891c92bb15dc2bc838b026601aa4adc39f0e85247612789590f3b1d143ce891c92b313cc4abc6db12ab056441d4953815e08624a8c5850b061d243a6874f019a12ec3a247b98f72159416a86ee929f253c283850d0eb9253e37a85050e05253627f85010de9252e3b985050ea52526212855d128f100c20081a7020e1f6c0274945816a0f741e34943837e064a4a0c42f085a013a49fc04b009a0b0a182c135060924f61ca84b7090e24ee24f84ce927308040fe81110159030e17780c3042924de28584ec926b1c4414687249267079428587cc904300a44104931802e006c1dd492f83be0774376492d8ca201aa489c39f09d9224e28688928b4f17542d348f38696231e21e805a9143) (ReplayFast.packedGroup 6 0x76139803d131e0b94171801d0d862614311865f06821ec42f2865f0526219c2a3841d01750d06221856309821b2a04dca250526219c2a3841d0ac6261451286230bca197c361809b0177164c25586ca813716d43d8838301070f241e08083017501fe4d78812803b2914139803d131e007410e83410746212c170823900fe26744e5869c80ff0b541ad89dd07e6293403f86a280f707dc03d809a80ff110c2f0865b05aa0b8c172829310ce26142a3841d0b3e164c03f459f89561aba1d1c01d0472167c3a0407b80f60e8c1e2459f88860b5433a85f906b60b8c172829310ce26142a3841d0b82164c3d8859f0ac517062558748868300f4139898f148a007411d83410b4b1d641c6c3d50e750d0601e8273131e291400e818f84e6263c11d89cf05aa0b8c17281df0526219c4c2841d047208ec346864f0c221cec03f85ad0b26292c0bac15303ed01fe2e087b1028a0e34232401d85aa0b84015801d079601fc33687eb0ccd01fe015801d0796077c14981f3011a01fc1f6872f01a70ee42048866803b007433c80218886275a00ec2d505c20b341fc807f00fa007c00e80210c6218ac0698253026e0cac29381c9090605d203ec29303be024c51484d700220b8c1728867083a01f413c8011012610742ce85a7088e16940a88341031d29361f986a680ff0a4c0ef81f3145200444338985083a16542d8807e8b3f13043a4435b8c6218e44e5861e8057077c1498867130a102420e8a49002228a40f98595011a16c401583cb06b60fbc03fc09b00fe13b21adc3b90e950d062cf8562805729240ef8011145216542d8829303e602342c982e305ca204c3a5864f0f62111c1de83310e760e34525808f00561f041a0835a9497026c03f807b078a1d62524c68d1026291e1f586708f83135c51481510f8102061d18081078901f60ef8a2903e6165403e85bd01dd06b62b281df052606b413a439b82a20e6a1cec39d01220eaa522c03d14871064433437f888e0dfa4efc5a713be1ec251fc3e3102500f601e8a3f0dd51f6e21285590aba1f6c4224a418dc612e43724a278aba289c2ad4a3f8a7628f637286e3097228ee2b18a3788861b724efc59d066a164201ec03d0cc319843c349d385aa216a1cdc39b073a16424e8c3e50701232617289d090a720543ad46618a76277a0d7c53b102905be05783c4807b00f44e98853035e1b440b782330cc21cb242dc28b10b505be0b786d10cc21cb414588c90f0127061cb875c82df05bc46cc3cd0eb9226639682cf0e0505be0ef816f0d6a0254330872d051607ca0b7c6d1142a1e143ae86610e5a0b3c38182590a4e120c39f88d90f021dcc1ca834b06ba05bc23e46618d2e186c15d41af913206bc51b86cd0cc2270251cc4431439198633085e7057528de0d788990476273c5178562946b28743ac4a2f8efa12e43bb49cf88861d620d7c899035e23b4309868f05750cd61cd8335074d06be44c8a2f088628d205ec1df03e60244327868d041e06bc4e780bc946b0e943c685150eb128be2b382d511da1ca21bfc37f08b9226644c8a2f1466110c3ab84b90ea928ce2b382d514631c9445d8726945f28bc15d868b09721a1a517c60b0972183a516c72509721c9a515c26b04a61a7244cc5630886159451588990bfe0aea515c56505aa1c7a514c28f02a6135a513c4b10f91289622186c2943b0e5c1e24999816a1a62432c1df0522025c0f9403d807a214e29d87898a7e1dea01ec9d3007a1e2443245bb800e00a22d7c5bb0b5e063c13c807d01dd0d7e015835e8f1309cc3c4861b0d2e1d3c212855d0ab221140d382bb143a0b0a3c4c78910a61d2a4a4c393099d214e50986c08f1310944508a250f1208ec119868f05761ca23c4c4250aba15640d388a104e6214c21d894908061004020805d0f1225641de4853884a2284139856705aa214c15d868711761a2a429c4250aba15640d387290586044442983b88fb70af43fb87db06f210144cc83bc944b10944508661108a10ec4ec4a2383e6145404683cb077100f64e9803d14431e1c4efc9df0cef110c3ad403d807a1a5c50f874e807b00f433b894788861d02422c55d128e156233bc5fb0cee0aec422871c807b00f450fc4250aba15640d388a1129212bc0278a1d820e044420283bd14370e1c4ac403d884a15742ac81a704e600f433d82c3113220524ccc0871331286625c8924942f106c20b8592942b08ec4764a138476144c508c4970e5d283e25d8924941b102c1cc887e94170e541f6845c90ff0f9443f4a0987d61b62503c9bf0a25191634086450f8d103632586510d6a09643814391881a0e4422e4a0587d61ce2501c1cf0c9528060b0889693ff1c0c326872c93db27f41ca89ed0df927f638d82530de127ee3ba83950e6d27e625c8737119e1dd24fbc1df09d927d63ab88cf0e6127ce08a843293e30f341ea872e93c7102c46749df8efe20a43b849d393a6277c3ae876913c61baa4efc9b713be1b7c36e89f107aa1b624f8c39f0dc221ec36c49e1839e08cc18549df936e27844e989e313bd27be170820e93db094c39349eb8ac612ec3b548658f061d6c43286ce93d31e14368875d10cb08ec43249e78eee22ec3be49e585ca0b8c3e349e383be244a4f0c75511761d5a4efc76111761d8a4eec52904a6096435049db87e6096429440ed81da))) (q (ReplayFast.packedGroup 6 0xe3a05ec409083a0ee42fe808d0136164a02bc53b132e28ac02b88bb13d5015e02b875680f70fe40158011017a18f4015801107f202f429d85630eae130445d85670cf201ea05ec53b0ac6265c2b380bd0dfa199c31588bb098201ea05ec3d904a602f4011801f079102f629d85670ac6015c45d84c109761a0403dc2390fca0544514829303be07cc17182e50a7626142d7803c80af14ec2b382cd0e7219543b640118056007400886cf144a161403f86bc802300ac00e807b00221d3402b872b0cee01fe16a886080af19dc3bf83090c2a1a44329853b0ace158c17282e30982015c2e1873d07c20d7c05e875a80231614008807f0202110c1b5871e820314ec2b3856305ca0b8c16a84c10e3a19b4318871b0b4e0f842df871f017b0e542328101028901fe29d872705aa20543ab401180fe08e429d81df02ea159c2b283850892130c514884b0022216c38e866d0c621c6c1f285a70b3a0e3c24a80bc82eb0b5438e85f10cda18c438d83e5072a12541af844702e90d7e24a839507ca14ec2b184c102eb00f41c680bd866e0d7a03fc9d30e4d01ee03f80bd0ece05d43bf843f0c2a1a4432983a50a761d6c1cf807b0e7905d63bf843f0c2a1a44329853b0ace158c260803d0e7a05d41c6c239109628a42c9417587da0e4205ec01d005616140ba80bd06d70b54147c28b13c102f600e802b0b0a05d405e83a50a761c842f8866d0c6210fc38f871b073e01ee1ea839b00f505d629d87630ff61c9a05ec01d0056161405e853b0ace10fc4e98720817b161429d82d50e4219b43188727087e158c260803d0e360fb421f866d0be208e44258a290722164a03fc07f017a05d20c7c39506bd05d629d8852817b01fc015853b04e602f421288a10ace205421d8a4d08060ee409c80a5013e017c07d40bd803a00ac2c2853b10b6205438f407f805601fc00e40bb8066039204dc1df051e05d203fc2d500fe110c38f85850eb501fe51885850efe22ec3bc402b817a01fc04d807f0eb20e3403f80bd0d9a00ac29d89cf0ace0e940c7402b8056026e521874a805700ac366407f80fe02f411d8a25047a089429d856705c60b9436183d7013501fe05e80bb00fd0d6e22b8866817702f451f80bb017a00ae29d8985074a14ec015835a8683106c04b88b0822f118422e8117028a0e4c4e44101872a23340808464817b02f41b589e680f714ec2b38563098200f42d681df06820a3c0a9807a8737104407483fc86830b9417180570b860b541a0436b86d61b2c36183d70a22124435f436b847621441b54381828a015c2e1436b940a26f2148c46506d6118209cc105010e02aa05ec9cf017a04e41f5873d07d60f2c21f843b0e6609cc21283b70772100c20081f5820a021c07d837100ce0d9a09cc9bd144902f605e813903ea1b3436083e308361b2c1c0853b0ac6197c2b382e305ca188c26080570b860f8c16a81450fc2133423241f5852216a411c853b0ace0b8c172856313a21844327868d0efa13040fa4291852225421a0c145071e1192148c53b0ac6159c17182e5132e077c50a86110c9e1a341d1877d09821ec450b828f02a61d641cb81f70122232209cc44302721b0a0fac7b11452285a09cc4570b6902f629d8273027202f44cb89a90d72285437940bd817a1b3436083e3068102f605e85a90472111c22481df07ca02542de89d10c22193c37f89250efa130c1cd87b0817b02ec05e807300de1a341f18466817b110c2238449142a184432786ff05c2088449280bd05160a44147877d0986169c1c785bf028a1e2c23341398b8207d444685a9047214ec2b382e313a228a41f280cb027107d60fa888d8d9a274436041f583ea16a62d4874a9097077c148888c83eb08e422384490a76077c1f280950b7a212c2b289d10c22193c3be84c3073a28a443281f502a2277a425c0950472111c0ef89d10c22193c01e839b90fe0e6c0fa45c18b821b3442586c0919323241e2484b8d7e242c36545c18b82212c4a8c74b04761d24249888290970e8c4eb853b0ac6159c10389bd0c9e1df4260839d119228d22e0c78d0b6916f6039806f08cd16d64de89ce87470f8c3c5403d85ca0b8c3d8401d803a00f4139898f147a1baa1c1c1e513dd0d064df851480fb0a34493401d807a007403e89ad10cd01f600e803d068201f411c8221003a00f41c183a3035a1bdc4ed86a8874701f411d803d003a0e8a2cfc41912a10e8e09f886680fb007401e807d068306b4362407d803a09cc01e898f00fa06b433e86410c020d0203ec383074606b403e40ff93ae0dfc23085a701fe270a03ec2e10c8219f437b89db00fa1aa21d1c383035a1d94433840903be0a4c511438394861d0c0d6c40f10cd0076522801d0da21d3c0d68221047608e4381878513b61ad20d6ca45003a1b4401e874f01de1e1414981df03e60234139898f130a1a5432b861910ce102420e83b90eba0fcc35a808f0f820e844fb411f823e11043d840ef90ce1024149874f03be288a00eca45007a09cc4c7801d01de28942b340ef84e6263c4c180ef043a08ec11c85670886273c526852881df0fe42b38001888617f433c886708920a4c514841d130a077c0d68595000216f4077827686b729242b384430bfa219c22b81ad0a2a193a1a0c9850ace06b6223844910ce10745148593035a1ec205dca130e95) (q (ReplayFast.packedGroup 6 0xe442f189cb0bbe10cc18b855c8ca717b43218315000a199c2e984f30a0207742c0857705da0bcc17a85ef00d6113c2ff85b70a82244a321c3150bda190c2ba464f879a17fa321c0050c9e174c2c085830c2e188400484f70a02198c321464f802e006410082030c9e0c4c2bd464f802e0064100831f0405192e00486438a2618c624286068bbf005c00a826b01bd0c5618a851780ca019c26443158bda0c5403481bf05e6177c00285c9001217b432186210cc6121426e80050a2e18b431889308c8700142c189790b8e05842fb83430bfd177e30580050b92192c2bc86430c9e00142e4850b0bbe13b432986170cce174c27c862d143e114a321c0050a6214fc30b866d0b89145e00283970c5d0efe285822f10a10c562f6804500d60e2c1c4816b0326190c00280090b92145c30584b5008a011c325864f062a12cc33383bf0ba5145e00284870ba90efe00285c90af2142c25a8005059a19dc2f389790c42198c279820f08f2145c1df862e8cef142c0b08659041919b617682a904fd199e00b80190572080a331c21d044a195232cc21d044219564c885ea862b142c00d8015000a006423b84830ca6185c2ad8579062a0c4c0be87dd0b8d194e2858017003214c4329861309da13dc2f5825f0401194e28584ef09d9193e00281e50c9e0bb42e2464b8a16182c00285810b0615c430b86210c9e13bc29884ec8c87182c002800909ba190c2c086170c9623c2321c043000a190a328c2ed0af1190e2bc864305da03ea327c00503ca07742e285eb054609fa325c0050812100440b4643800a101c2db839f0c5d18c61e588888c5706e403c4627859a10ec2be4623887a233230ac00508121064450862c819f04dc0578017002a0f2c06780e10bc50e3e29d8904825304a41c7814a8c0308ac41b40bb839e02ea2f8c045002a00640c18185036a07622f4c559093a133a2e1c1610a1611ea2e0c26d0a5107ce14d81f28b7f073c328438586960e121e9c3d30f9516f607280e3024a052a2dac409000a002446685f68b5f0e7c43d45ad8286119a2d4c2ed0b0615e22d1c34b0f69135e1a58994899b10642a4445b89ea115e20c880288230f341cb87ca881b00141d7c87b0b910e8e1c38404874308a41c8c50d0f9d0e3e0938578871b15fc00b8015000a0e3403a80df025304a40a5438d8f7e15e40e283030262049c06f4385896e1ed21b5c0a703fd0d0e284834286bf0d2c4a24351869e0d443d9435b857e0b04027434386960cee247847c807b0e5c1e9803c861f0f6422089b283330a040cc828685c70a0414281bd0ffd0b4617c827e852f0934109429587420d0c1e3423f811e078c0f9423987720eec08a880883ef26d43f1418f815e28720afc4bb02bd05d611a887882bf01cc03884d482a312bc40040ef8046007c1e3403d812a0eb200ec01d007a1bac29d86630c4e17a437281510892111c0af80ef02e7130c2b2415f888e112429d86630c4e17a417180ef8b4e03bc0af859d083a12a42a2415f883e0a5c2a44151807a1bac29d8563007a046652086ea81df0a54049c4ab0a8d007601e86eb003a1ba40498585146e034e03f86d6817708fc0a1830e8137057c23d4093807a1b9c3728659007a1adc2498510810704e41de403d8002020c36880bb0f0a00f4521874f0f021cfc04983d50eb9024e11c86b507e61cfc43383a5092a0e5414986950c32077c20e841f01de023404d81f70b4205cc2e5833a807b00f4521874e807b024c1ad86d101761e1414981df03e602343c080d307e61ad443381df052607cc046873f092a102401e83bc81270a4c0ef81f3011a046436880bb0f0a0a4c0ef81f30e7e1a5432b861902a20fcc3ae86b50126023c433841d02ea1f020a8c08d01a504661e580d281df10241dc40bb847628fc0774083800200743c3818f0da216143968781039e08cc14581df03e6023405d86d10b0a1cb4119828b09ae05440ef81f3011a28a4041878106be1d3c43280910da2073c34a86570c320c44185811908b60b443ae844113bd0d7e368835f084a26da041c6d10b0a1cb43c081cf04660a2c0ef81f3011a020c05dc3cb06d5020e2c2872d01761d3c3c086d1039e020c467873e81071b44119828b09ae05440ef81f3012205144328a290d2a195c30c84170b3a1944188813b0e7e020c3ae436b8da21a5c3258311081a1ad409b898a81771614396828b03be1b4411981f3011a1e040e7864b0622103435a813707e602ea1afc1cf07720fcc32586b485cb0e4c1b684ce831f00044f44175868600aa041c5a30b1a0d0c041403d8662063c39f4011884a0ee2000c001144a2762000c011000200f4521894710c1051611c8878807b00f422180bd90ce015e20c8740807b14ec4c2829310ce151c20e84190bf219d431c8749095620444f240018022150c00e80010b0d00ae1d083c0800300ac0088057000200f403d8867088618f433c8447089214ec20e841f0aca0a4c29d84c309761ec42a384ab0c0a164a03dc4430ead00f62218a4d0c7a219c221841f0cf2111c05e803c800310fc29d82390002219c11c8443088e107422b845b075e19e431e838d0079015e008805700f606b4320407b80f614ec2b184c10ace004402b853b04e6219c4c28643083a103c25586010cfa279203dc01100ae06b43b14057805601ec02b410180e6) (ReplayFast.packedGroup 6 0x2415c861d00920c34196825f04b6091c31085c70c4a1404249882d12822354316430d8572043c2ae429982160ca2137c10f00ed08ee10e85188383001403085d70ffe163c48f4171849e08620a6c0b501a1031609580c4824303ac1698120823f070c2bb40cf8832047c275887e80d70be42bb4047873e231a022c5830a4d006e2828a38803310644904017902a18ba005c3d1101500163078005019e184c2e480170c16006c00c84b7008a11dc24e800b0a4e16142f985f100d5002e00c801b008a11dc24e860b000a033c30985c9096e002c12b82530b8e011c2f940458bee0014241860b008a1722094c1cf09a903660e0816880d7171c023c1cf09121342022c3850bfd010e06c8076802f00140678613002e174c005861709ee010c30d8009008a01ac24184990b8e172428184bb003a22fc2e2862904a60bac44382128087183c0218005019e184c02285c9090604a42e3861700d6002c30584b7117e18a41298583042615dc0e18168802f002c00b8019049a0802022c0450036011c00c84b308ed04a6005825712c612642c185f08087001430b806b00160114021801700320bc417c85f3059217bc10185350f6e174a067c5f7000a033c2e38643025224620a5c5350a8d051e42e85d28253087411d8654819f00142e480cf09fa174c2798129001218c42884129800a2392067c00b002e006400ac2490401002e30780050016188400a83cb019e18c428c406b800a04a2005c0cf001617ac03585f3002e001400c82010406098c13282890b8e174448b8008802b183c00a85ed0a02184c002800b0bd6005c00c820104c6171c13285d104060a240358a030be50056002800b0bd617b400a81e50b8a051c30b84df09d2005c00c82030c2a22120a3c017003204c61578202802b002c2f5806b0be617b400b80050032005416785c504060a241578617126218542fd84f50a9214c42eb4129893e175a00ac015019f002c2f5821d132101d627a841311cd005600585eb00d617cc00b80050032005430982010406099414489270ba100562f6820f041a002c2f5806b0be6005c00c820305120c3418580cf02e21462005c00b0bda01ac2f980750c360b6c14c400b80d6010c09480170016178c00a85ed03ba17fc28685f3043e01d430d82db041e02bc0a380de82530f2c2ff806b0be617b4286821f000a0c5c2ff80750c3601ac2f985ed05b6143400585e303ba087c002826d0262171a091c1cf01c30e5426a407580d607bc002838d0b8a176409180170016178c00a807501be038413685c70bee0fcc29083cb0bda17cc2ff850d03ba087c09482cd026309bc10641298bf60e5c002857908760eba03ac5d9000a17fc0f7806b008a010c064807502620534206857882470114021814b024e048c2da8128853317b42ff850d0016178c0ee806b0be6087c0218017002a083c057814701c107c614c815303e117662f685ff0a1a001431083d700d617cc27985d8828f04dc0a581270246051a1c6c5ed0bfe143400585e300d617cc10f8005071a18b42ee83cb07e60c5a2eec005071a24c431645d9843e14521c6c00b0bc617fc03585f30672184c2f682cf04e6143410f8043000a206c5218617071a09b42e3826f82c2181a0a3c06b0be617b410f8005061a09bc14481468b6b0a04206c57f05950d1e29e84ec862f2064310431383260a120e4c50d03ba087c16c80b9041d05c60e4815d002a006424181710302179a137c21f059e222a11fc4b9123d05362f6850d03ba01ac2f9821f000a02bc064812b041e04c4167814785021712005c5ed03ba01ac2f9821f000a051c30b811f001618b208fc29b09ee21e2005c5ed00d617cc13782d905ae00140a38617053613dc10f8931079617fc2fb80b50a1a07742ee85d9001608fc0f88211052a05342c8811f0f620d1c4d9426f80d617cc00281470c2e0a6c0a185ed043e0c320a3c005028e18ba0bec1bf050d051e2f680050a1a0f6405a81470c5a103447a85b6828f17b405a83d900d617cc0a1821f012a034207fc5290a4a1264137406b800a03fc30b83170c2601ac30d85ed02fa051c2e885ff07b20c4a0bec0050c5e0f2c18985e307e617ec0be85f68627110c2838005016a0c4c316840d11fe16da07fc00500d6186c07f862d114217fc22185b481ff193c07f465382c225a207fc00501fe17442f6806b0c3618bc189c443082103fe002801906260c5c30988750ba613dc035861b0a5e17b428383090bb2032c20c85ff072e110c174881505ce03fc1d5464b89ee151a18bc313002e006418b85eb0546080a321c48d0c0d177e0dd819281270a7c049440d8036005c18dc42507790c5e2f6822509e601ac30d8005001218c4441431589f22832189c5ed00d6186c2f7853b05c220542ff417d872e110c2064147802e0054002826b01ca038c0a380c880d717b400b80050032190c0be8617062a0bb417982f500d60c5c2f582010626080a18bc005089e16dc2ff839f0a1a17bc29a84f70f5d0c56002817d0c2e0c542f683170c42140433184ef0c950c5e2c1857682fb0c542c085770c86001403a85ed062e198c30986670ba6088c2f185df0cb2179c10e801500320bcc0b5831b02f90c5e2f683150c86001403a83170ca6188218bc0050cce174c0ee85ff0b02010c0238577059a0bcc17a806b089e)))) (q (q (ReplayFast.packedGroup 6 0x2764286850b0ea5276637a85090df1275e3ac834b11b9274e37886fd0df624f437c49d187a21bfc2868758841b1f5c10648ed87a223b24e4c15904b608124e1c3a312b210124b6c4f312da0ef215bc04f056a0ada4dfc9bf0a3126f64b5851881db03a407649b5881e23824cac6b3132a1dfa4d9c029043526be3f6855d057a05424d6c85b0d550f9e1f386a293530bac140499b860215f24cbc0070c5d034604680d0932325d43b5498b8492059a4c2c8030e1506760ce807889ff162c2ba44fd8a1e1e3428c43d189fa13fc3a941b385f215f2081c37b0b0a06cc1948325021e09ac027819b02060a0a0d9c37b0342013c1e881b300f1260e1348325064e0754087804e856f028c0ff42b5856e0ad4027497f8492180a4b5c9690d4208ac34e4969848608c437749518d5a090c392463b887a18ea4a2c53f0a7a1c324a0c55b0ab210b41ad48538816214a49cc56309761d5a499c2bf040524c60a8855e854f0a9c152804e925b157c495c2b30562013a493c55d0ab20acc0a8491d853625d248cc2eb0425245e282838e920b15dc2bc81bf0716001a481c21d040226fa2fbc40b0ec900fe01f85f68c0700fc30142ad807e0ab21adc03f06b5054601f8150847300fc11c45b7807e16da2dac03f0b6923f601f8a1e8a0300fc2804007807e001a259c03f09650aee01f82ba881b00fc20643e3807e0f8a1bac03f06e900c601f8030809f00fc02748f38b0225aa213c03f084e108c02748e7821a0daa3d5c4f3046e1eaa002c24b014e0012472c03f089e114449645918b22164c0f081f0919315dc400821a918f1e0416d8726903b136426d881c918b142c46e42ab807e0aaa002c03f06d6080400281a3022a0b2245ec1a7034a0812454c2430a31228e478876a8257042409547bb89fa1eea450c6f90dfe234c37e488d85f609fc0df857c91170f5443d48898a0615aa273c4e708861f2a442c8850f0e14cc3b448858a5e14e43b34883879a230c399487f84d225c241cc44310510cee0b0833a825704ac41c430b826a04b4201429d84621b4a0e6c29d039a0c2a43cc2530425219647886e290c31b540f286d290a70f3421e845c9097101c200810901f5211602484389073022407d483784520b3c03e482d807e001c01345dd8dca1774370416782ce084a410c095046a228a40dc1110595205e099880090230714264480b8a7e13b2404c03f000e185a400c1c30b1f00fc2c747ff8b3e1512000c1ef00011fde28187f6819f13e406744358a0622a2218c431009610d208bc9d7022d1fee298804086a3008c1a840018ac200023fbc53711f90fbe1f788c48c8b14ec4cd403d89f200f21c0c06f0701181630286448f7314ec3dc44fb89f6158a049c4f7012507c611981f0861f143418747e389f221fa1cdc5410735051627c81448c0f1314303400b89e2002a1cec4f907391f6e29d89968f9300fc00385c88f8300fc0038628818b022406247af807e20823c5c2a90ab91a5e27f849111711a4e21f868f881e117230ec3eb0c391a2e25b84ce8d0f0be410945bf851a16fa336c4990cd91a0e13082008cff029c1fb467b87d620e233bc1590ce7096c0fe466d87e609b4295466989760332333c5831395198e1eb88f48cbb0bb42bb46598b0220b2108c1dd04211956121891481bf063c06f40cf846a033a00dc3cd003510862778510866f127c45f411b8ace046c1e241f789ea108419b83a68397072c0fb464f85f20852321c4f5117918c625c838e8c3b13ec48144138402021420946158112100a2f4c0f9050900fe33d803f0d1e1a0c343867310861a2a02ec24f042900fe01f86728083127c495403f80821a5c34583950d061a1c25b8487007e24f4349857f0bd1010634586830d0e12dc020805d06ce00fc28185370c29186e27a88b48c2b19fc2b1461381f21012307c41911e1182e157827e81b3085c06c82148c0f140c48f4603840207f40888602855b07f4155c2ab055a013a301c1a7009d17fe3d1876c8bf70f7443d45f786f6045402745f38562156a2f8c669000e18921d1c3a3080517be1e685ea8ba3197400385d08bdb077410f820c8bd7050420d84608bcf044405545e38db221ec36e45dd896e1b8a2ecc32f0a1a08341078161016a1aaa2ddc6b70dc21b4c36b864d0da90cbe3a989330e1507de0e687c680570cbc0154005800a07da1adc00506b5054600281508473001411c45b7800a21122dac005144d163e00285ba8a0300143ed4061800a018202fc00500bd009e002802680c700140314029800a00a2259c0051281104e00289388577001415d440d800a1fda1f1c0050f910dd60028374809f001402743d1822a042414143af873e23ca1c6c5c9070b121c1c243178a7225fa0ecc19f03b1070608380fa802f00140148027075e085c18b85810c06002431280170b8a28642eb4017875e0c5c2c086030b0a188400482b9107607fc00284fb00be18740e0855f02260f441668017000a13ec30e84db0a7216dc3e4842502aa18b42e383e307190f46002880d04fe03f40cb87c88383070425c85d6875f0c5c2c286210012087412d825d0b8e1744249891c862f001415c8061062e0ebc12d80790342156a1d7c005062e0ae4030861d105a156c0d0837b00f2013c089815904090e361178514862f001415c861d062e05442ad4317800a) (q (ReplayFast.packedGroup 6 0x13bc36782450d6519fe1db867f07792cd607c87d101422cc4211815b14f12cce07c8280908b01344224b31880e0dcc15581bd85020a140de8192965f1ca414d86e6965b1d04420872e9657267444c488f8e221c643878705111e1bb2594c6c30ea61f7437a4b27872a1cba1afc9c106bd2c9636081610de52c3653c819716191f164a787c496471d2437284f900011f163b986d10ef61f143814b218d961db437e816114092c7e2f186e0963b1cdc3b588c30e8d2c6e383870911861c3a58cc4f515a9191e38386bf0e6a1bc4323871a962f0fa43c785108fb30ac43ec4b1587fe06642134b138b060ca4315c62b0aed2c4652c8a7494cb29943924b0f93d22ac2416c82d0ac52c36155827e8f431e84115822f0d792c2e37d82db0e492c263bb877d12ee1e0a583c0270052087411282190c49286650c876c86bf1dcc39f875d0e060d7c35a4b0583ba24da41cc8390ee92c0e46386fc96031c8c16d86f895ff2b643a44afd8a621c8c48e876c95ef2bdc0044afb8546288a49dc395096e24ea57cc5d50b9200243178af79086175a57ac4190e8d23561e888d495e7284c5398af1952e0332564cac90dfd264e034899295df2afc06c4aed93ee1d5a500ca010f0d07d655581f513852bae03380fa95d31c9437d876b0c9a1b224ffc7190ee627fc3684ae78d961c9c32386fc95c31c1c3878ae10e25294e52986e495cb219c3704ae38e6e1f1435f4ae18e160e1438849f193e21cc41f0874095bf21a43a2405780ae1d6a56cc4190efd21a620c8770815b080c0fe8265015919be434866e8a93152453f86d511c21c12486c7710eb61dfc486873c95ab15242a28935093e1c4c40187268cdf1b0c33786c094bb297428c4a9b8a7628ca416c56715aa2a6a2c7c58f105a086256ac4c515b119ce15a8672953b10ec322c64515aa1c4240ec4ef0efe1dc454e881c80031c4c00086e495bb0224013489991321c6256dc71708321c2256cc70f05aa1c8a56bc9cf0f0927064e0874e95ab22ec3894ad38f0a13bc3c34ad18e2a249437f4171804e00a40b84acf849207f2566c80104312b2e2018405089e25623c8c7910a312a7e3a987cb0d550f9e35286c114061c721efca9f07ce1d041ef86a4817b02f43854ac98de21bf437c86fb10861bd22c8c5910f6120661e88818865f1c2c37a871f059e0cba563c6f110f61be2562c7450e82222c397429982220a62526ca4d14d61e0a561c959155e113c2bd4abd957a1bca560c1e50dfd0d460b280b706a12afe0428026957b0b3c38e423d844a08f434e4abb957612ec37e87db0e252aee38787db0df119863308716957314ec41c4ab78e26219c3724ab58afa2abc2004ab383a60c92558ca970ac52abe1c48958955b1c1416d86ec95571004551840495531d6c3b8892f90f61cf2430c92f10c12a9e3aa8a9b10292a964e18011154704bc07d4aa1869e0f0254fc6b107ca1d2a3c8c7910f361b4a54ec71705c21c0254dc71105aa1c9254cc565152f2a5c25d84b90ed52a5e3b684c50ee90c4e0de81b703510bde17b8312860f0c1c53dc13514f52a5637d849f0df92a4e18c8588952312dc45f46538dda1aec36a870f0e16194c34f481f8b06207a547c5850575298e38c874f14c61baa546c7310eaa1d4c49e875690cb219c43286e49517080c0fe824b01592a26089811504052a1e4788710950b0d2c46243e989e613c436d43e787d20f9a541c58105752a060f2893694ff0a4c14686d694fb1c5c380872b0ee219343674a7b80ce04b44ac840694f30aac1014a778a161f12500c7790e021dc450086ce94eb152420c89758e8e25d43a44a738ef61e1c39f8781127a1dca538ca710e9a13e43744a7189ee13d436d433f86e20cfa197c6f5065e1b0a537c2b50405190e1e684190c8529b61e8851294d713c4277874c94d31dec24f878094cf1d1c3a0872f0e8a0e143a44a658e3e1c6c39183850e4d298e27c801c94c301a41814a5f8e021cf43b886cf068705841a1481387a2204a3e2c1610f891e6e3cd86ff043e1ca23cdc7910f35297638e822b0de51e263c4853b0a6e1c423c4c7890e31296e1e8876f0a061e1207dc08701f529664d387170a7e1de24f5c9eb0f05295e3a7873f0ee618cc3ae4a558e0a22fc35d4a538eda1b2c37e86af0ca61d5a528ca450ef9293e52784ef09ee1b9a527c78309e61ba2512c73d0ef21dc43ad88430efd27be4f78a24931f263c29d8716949b13bc27a874a944b28943c340fb820a03ea21ac9e9090612645098a3f09ee007438387190e161c3c21a8710947f28fc37245a58f321692525c3d10a2129260ef8834948b1dbc39d8777070a1d6251fc6e10dba1b8c1c286d8947b1c3c39189ad0dc128e63a9871f0f561b72513c3d1144e1d6251bc85b0d5d28d63a483970ead28c6277894c89ff0bc427f4a2b856a28a612381fc944f0f44284876e886b0d2c21a49e993d2252c3ae4a258a5e14dc3bc4a2384ba0daa50fc3d10841284e39e8a130efd01ee03d878094331dcc3a98a1592521daa509c75b0ef20e143b84a0d8eda27dc02d4a058f021db444b8774934b269435649f78eda0d2c39c494b8a06252a46cc8d90e9d27be29785310ef527ae3be877713ba1d2a4f4c5091295279e2af8559055216224f2c9e5079a0f6435249e58e820f9435349e18eaa277620c87fa93b3) (ReplayFast.packedGroup 6 0x155602f8483093227642ba84b50aaa2a3423d89d302c22b8c3eec3850d911e5e3a387970e5d1e461ab805f0932120c21086478c8e1e4425b849f127a1afc45f871a8f2f0e143a0479194b21d1c49a84f514e9191e52c874915fe2c622bdcae90e210d5e5098a5914e615c42bd8a9706ae13d4066874086af0d5c478457b93d220e43aa457193e21d5c51a807b1419155636587dd0df910862c1886c84e31ce403d8632847714ec27641c19082191a0bdc4250b6d052625787968257145c2bd40fb880204ac203405f80be1cec3bb876f0efa120c51389d680bf126c00b842108d6017c28b8a871506120c3c781490b6e100c200857101f60e24264817b0f2205643c7827082f70f444c58b1682931084235805f0a2e2a1c24183e30852055c0bd840701f624cc0a4417b87120d9a02fc01700be05ec0e084030f3215f418580fb047511a6573876c8477120c23689030a3107060bd842100be100c00b87990906266c234855f0382022411d80d882f7005c02f8421080611ac241817b0afa120c00b8a830f321e440ac830b01f609c21c8c75507221ab2138c683137906560a186ac82f7266c54380fb029200560ac801482930f4458b405f8842005c54183e3096205ec0a48195057e056c488857d040609c44c2809d00bd065600b842102f60524212878d090626fa0a4c3e309622a0c52d857502921554236819482f70f8c258842507a2120c0ab85750afa1554189819502f6244458b4a87884a209a53fc753096e1d5a530c06714c1296e17f857c931f1bcc36987e30d392616189830282ab0f8c2aa8155159d223e25b849f117e1c12210c7990842284a1abcaff06ae015c56f8385111d25764328a87156d13fe27f857c832b06540d448b985e60bd440448ad85fa045402f437386e6101a210c3d109061082450c403077a04b407d46818d0201b4338488f95ea1de20a5ca7f0295209e20180fb07791f7e0248b3086331cf41ab83188af70bd4228857a8f731d6c02b89850e3d045e08b8a1c8b37166c2e647ab8a76158a3cbc4290ab1185e39182370dc11856391838f0e1d042e085810d03fd144e4e182b086bb22bc3ac40d381a61b52036c07300da19e41a5835c8a23018c1b343238e1e200c39143198e0e200c38d42f786b615720eac0070b8d051e1ad855e820b09041218698802f185c0828147057219dc00b8617020a051c0ea87030ee61dec3c084b714b6120c3ee86d0828f005c3c28a5b09061bac27988b90e7d041600b87810f0a185c2358a5b0e7e051c082815109622cc418c42b181420ef20a3c01700bb1cb43c087850ee61eac37540178562005c3c48a5b15ae2ac200bc0170c2e01740a381d5848e0ae40fe847302b60f8c2af4147802e017430b846b0906051c0a884af08e612c45988603043a092c0b8c3df0a31051e02e8617020b0c8c1ad84290b12156202ec01705621e2430b8a5b09360bdc15d846b09061f7c55882cd087601740a885510b4a0414288405d8906051c0b8861500b9051e15d842907c615540ab81d5035201740a3819500d222b217bc6170906296c17b851107d2162447e42f78b1223f43c7410587d20ef40828402802f2a5c1588ad10562185c17b801702b2144c12d88268a272a5c3dc43238b1216d200bc2f70562185c2358a5b0906005c0a8847309620b0459887970a2613c419187088f2f08745a089b086472a5c49288a10de5005e54b8a5b002e157c15c8796802f296c21483e306b6056c2da858914de07f400b8323010e06a40ca806906ce2a7420342f78c2e296c24182f7111e25362798a3e911f11ac241888f076e0f2c4a6488f89061e3c4a647b994b61e5e3dc888e85ef109458b42b18c2e0ac40a884af08e603cc15985b505ee0ab4549880c85ef185c1588151056610ac07984b1093a120c3cb82f705011e5e54b8a5b0f2e1df4448873a8f2f257426d879692bb1e5c29b86e312ba1bea3cbcab10876100a30bc6170e7e0f6e3c08ad30f0a1dcc3ae83db0f75185e30b8a5b160e1dbc3be84bb131e2b5c2b14617967e1e5c5998a6b09de126c0ac80150142185a577c0c1004d207657782008f2f2c1c40e87969683028c1024797960e120c52d8843152e1444492879690871c1c38787130e22210c3854b3394b6120c5994b3f94b6120c5278b32877f0efc2138082967b1b6411286f096771b6c11286f2966302a45984b338f32144243bc29310ed2c1e23482b093530a9c4d44a078ace158c58184bb16011f7e54b87de923f0a940cd827e90772c1437f43bf884e100a1abc73d08321cba158c3570562279c39f87810f0a296c212831992161d3a158c35714b62a5c15887770c4203e44f383e303320b3448f42b186ae296c241831913ce0f8c21282b10f1e16d42c487e104cd051e2e98b07028d0c66236835714b6120c4f383e3084a0ac42da8589077e005c41d80f9063206621dfc3e9077e0bac50343bf96660efa1f8c83102b60f8a1abc3f10f0e2b4c52d87850ef61dcc3c084b714d2120c23c84cf0a220d5c39f4b31884e0ef221cc0f916621f421f8c9ef14b610e454b89ef14b62cec1f8862096772a5c4f78af907e30fc408a443988762ac21dfc3bf0c41045607c87d103320a042038427022a0dcc21c43bf804e00242e480290b8e086c1df8624856f097415b4b39800e188259bc5110a32))) (q (ReplayFast.packedGroup 6 0xa2407f871f020305d435340ff8afe077c07f86a108221bbc52a81450d7903fe2bf81df01fe2954539817509f2077c30f85e10ba21a6435685ef035612240e784b7051e0b4c26a81f1020129ce0ef81750d5d03fe0f783f501fd29a611a869c91471cac45186b287cf10ec3a483e715361d3a1f3c0bd0e9a1c742bf83e7164e1cbc24388770d82073c53184d490ef09b44b143e78afe1c7414581ef10ee29541f34a63896e1d1a52ac257139921de55e8876817b02f4499c70b06331c241e6843b163502f621d8933017a13dc2a18633063124ce0f78543126529263198706946b150c02b88030e3d283603f874e915f14d40ef84f7115d28063c484ec93af13e404b841b0755081607d871503de0812451c4f9114521761f68832841b109442e41038206255205cc48914ed02de284820f017202dc1064117879a045a31fc88b0c7d274e0d38a98937f14144144321848e0c823eac4df0fa926f627c88b0935b158458749a789ee2bf2337c3d10cdd266e4d38ad486830f341a0494b8a1211ea48ec3d1166d243e298891c90bb2a9430a455787a22172081c5570205242e1e8890a82eb13e40ba4821809a2c320fac3b503e90cee285833a87cb0f9441044e787b2139a428c3d110a123b629a8a4891430f44487487d89e223b21c1c3d5075d0c762838382861b0c74186486b87a221f228ac3d10a291f861e887e084e709cc595479b8612228230ac425076d0d760f7879a8623091c43541a78ac2252a01fc1a7007d01c6037807106210d0627c83408277111409d8460840b03ec3a586e709f21ddc29f8a2703be0d720ebc7410e3a0ce436d40fb81f6075c1028585133a2a5c4f48615040a075c07d8585133a2a5c4f4899b14ca0e3c3858711070a1c1a19fc401067e11dc2578602933b1d743b9877b0f020e1439f499b8eea01ec3fb4661953e1be22dbc70f13361c2a06bc0d701b1075e102805f0b6e10ac1f185b502a2068c0eb847681f708142bf866100be275407d4995851e1a6243bc71d0db6216c3524661840a017c2bf85250a4e265440e432182b22b3c190818486470c8c24784870d950c8e39c84890d7d081602f82050646097c02289e90cc22a34578805f0646081412f804514e51fbe0ac8ace840b0c8c02f82050fde160c4f4866110ee02f436e48778646017c10287ef0b062bc44ce8718840b218453882050ee21d343ad8701072e296449b4205840a21dc38589ad0e3121de1028a7110ee08144ce89ad88862aec066499d8e9e290c375499b926a1c4245aca6911690816191805f0b0608124cac26b07e926463a987570d8612244cd4985926e1aaa49ac4430fed21de02b86dd10ee1d72450c8a104521a6a451c28b11450c8e50989350e8a2b7c27a8322926b261438389350e2526163cb84190a6a2c623cbc7970e9124ce38e8a71051a2c4248bc24d0a4d228e0ef817487430b3c1d048a1843e088c35043a183ca0e8242ac1a3009d1f5627587d503fd210642a871e8ae3200c38e42058a4e09ac07dc3f50a49017e02f820501f623f4212851d08d60eda07dc20500be15c407d857f0b6d03ee02f8571040a15fc4628499150615e416687bf096a120c2048811103a0e2407d80d904b2228442088a30e1d210648b85091081245e48b870a90832cb44888841122f1c7c42d86a69083220442086a292231c2c420870691431b8436e87c58b461b62234c4690e25191e32386e48ae3081402f8555951e126424189e90aaa24442b887450dc213e4450457194c612ec2b886bb0e0e048c3824571803a2ae436e84f90e8115564f48a8f0932120c2aa87890ae21f1448b8b011531245e54b89e9038123162da814906b5228e4d687229143007438748898a7620a221aca97071d0ece25d891686af1cb438f8a2d133a110c444420586ae1c3c3b687710a6a081437084f705262642102c05f06ae0ecc23587710eda126436384350e1e155437c82050b7e1c8a102c58304be15e44508423084e056c102488f849a11b221ac3570ee21dcc54b80cd0ea50ece1ab87710e8a13d43b68adf11450d5e02f8483093210d41ab888f07661cf4367875b06960f5453e866713290ece1d9888f10c2017c2358357086a12642418a59147e2614462857b1266127c25b8a54918b017c24185830af215d416688110712101c07388350e161bb4383834b1189261602f84830eae1ce448185831379223e509805f08d60d5c21a842109320ecc2418a5912661c4c35d888f0e2124ce241805f130a26fc49987dd8d7e1f74361493389ee017c4e982cd126615e24e9c28f14c926fe27b84830eae1ce44de89338a3a24ca4dec5090aea12d442049858dca17744c2499b93b22ca24c2c6b70dc60cdc36b4935927a1c4222bc4570dad10d602f83b308692316462871092670edc204854892232c8c3c048398efe12ec3c346478eae1d2444086ae8767017c1ab846b10720ecc41c864700be244428f825f103924461ab842700be056c21188390932191c2418205120615ec4ec84b703830704594490393b22b9c389483980be120c323849916421e44500894f1072274c49e8ae290731dec066875487670edc450851d0af1081649182b50766081240ec5790aea29844084791952e12dc3bd464780be1556126849908db11b440e435794260d5c3c8805f0932120c2aa85830c8d) (q (ReplayFast.packedGroup 6 0x14241e680ef09f2201c4eb82c70d7e00f43408233039e026c20b8095001a1f0c1d6400d8b2e1674006815302ed025628482c7005a0d442e681e303e200ea01ec3970a120f3407784f9100e0e9c1ce82c705ca0d42017c3970a120f3407784f9100e025411a814311020f9401e80d5082e02c4163802f0c6621bc22186d0805f00bc04d80028037168c0d7811d02d61cfc00d894b015e0a5a0b5c1af023a1bc41cb8509079a13e440381dd12c21a0439f844305b605aa017c02f0b3600b208ec205023a1f1424386d8823b143c0208149040a04740b7c16f090e1cf20b7c5a30e79047610281af0a1e010428483cd019e106408e848706460524538839702de09b413883190de109c60ee84ed0a621cda0b7c14914e20e5c0b7898f05f2095c10a80af004e287421d811482df077427685310d5904761e68419073a0e5c28480ef0c86033c1d4850f00820524538827102de0b1c1a78351069601b408e847f05a6057412c868686a3000c04d86be869f0b1c28486990136168c00142c78a120d3c23c4271879a0e742878041072e0b1c136868104e20b4c18cc2f915de0852169c5a30de10b1e284865b04e2263c12b88870d0d09c628481c908f211ec3f4834f0fad08161028270852f057445b4205843206bc287804102921b941918a710a120e5c102826d13e21a243bf8ad913ee1ce432183c7066602bc08e864f0df904762848397078211041e3811d073a201c3eb848084e309c40d7421993ee1ed2102c77f019e1aba0d7c749035e298c3a241af8e8a1d244ab85a30e5d06ae1c9841d08b905d60a0841f08c105262bf85b5029224aa0b7c4a9129105160a2876c80b3016426784b70d9105ae10f81c90bda083c1a883c0823f24843ad40ff82b2010a020c04114a103ee2b9898a808706140c181b502d5010602180ff00821d143878a8f0ee214d43b6861b093e1daa020c16f151e010407d854d0e1503ee547804113d203ec21d811f01f627a421d853502ea24e43ae417581f610ec5788a56823f1e1c41c87aa80832a3c07d843b089e11443cb80410e261c5c27a82c68083047c40f879702ea1d543ab875b00ae14fc020417587960e5c55484f5072e14d43198a810de1047e2c1825f05e20a5c08f858e82df03ec36e83e70db503fe07d843b008603fc387872302ea1d14391870f0dc2116c10c877081ff03fc385831901f503fe07d843b008608140b789e901fe0b4c0b780fb13260c144f481ab100a02bc1cb89e908760f341e2417f8a7622aa07fc043040a05bc4f480fb087603fc22b875c81ff03fc02180fb040a05bc21d84d506ae0ecc4ff40ff808603ec102816f035e03fc13180fb132615540ac816b02fe07640fe44d593d21e0422bc53b140d06be4f481ab887606ba07fc16f13d203ec21d80fe82df03ec21d81ab02dd104e17f898a835715fc0d543e7872e10ec1e685e2835706ac46286dc8357231431986d882df03ec228844f087606ac1f3875b0dd220242848397079a05ba1f3c0fb087606ac27a87b901f61144227843b0a120f9c1cb83cd08b61f040b7c2ff02de20121f3c4f508ad06ae0d585d10eb506ae4ec84f50f7213d429a839709da07940d541af81a61baa07fc27301fe1d6c0d7878681ff13d407f8a34840b03ec21d80430e3a1d0436d8509040a283211dc15908250816102874d043315fc462420581f610ec10284dd1589081638e828d0a6a25d2021c0430e961d64102876f087618cc39d4129890e168a05ec8290e91010e10280bd0e8a1d4c38784f9072e077c021877313d208ea021c129089e11442c187c905e615dc40081b907ce276412987eb04320c94195810d00850f9e09487530e8a1c3c4578a8f0ee104a6387843b0e4604a40bac77313d201fa094c7230e1e1d4c3a2844f08a21f241f389d905fe1db40ba84d50afe27542bb8483096a1cd41ca887702521b1a26ac4f910d2200c3b841758e1e1c8c14581df0e8a05d435543e78e1e1d143b581df072e13e440540bd840a10ec05e83e713d21354385875d11121d5a26ac3e709aa16de2db87188a9b1c4c38c84bb019a1c5a26ac4d5072e13e41f389e903be280226ac3e713d210ec384874911121d3a1f3c44f08a2160c1f389d904a60bc42bb880104250f9e21d83e709aa292438542c78e22296438b8adb058d1356227845107ce160c21d84d504d617844cb82f30aee06e41928289151e1d5429f875709f21d6c02b849f0a9917865478397079a22bc49744d588a2113c21d8a8f13ca13543ad805710cd135627c8583072e290c45c857710021de44498701143a094c4a943e78e122a3c3a3874903de29c43a6829312ed0406003862c817b081405e84d909ca27a44ec8509089e1144385871f132e0a2c17f875702021ee42bf857713aa21dc25a87310906048c36141018e3e04043a040bd840a24cc10283e7087602f407f82d395361d7207fca9b0c661cfa05ec20507ce02f421d844f08a203fc16987570eb61c7c4cb857f10ee1cc43618323072a073c32686f505fe15dc25a84d485a70b4c319871a85a70e5c2f0825913e2187c2bf8633051e0bfc2bb880105a5187e4f88aa88bc30e5c2e8857f10ee27c443d86f10c9a1afa2e8c397079a2aa2169c18f04310a3e00385d4835718cc37841458c661ce207fc205017a114422783e703be10ec451857f0b6a) (ReplayFast.packedGroup 6 0xfcc09581c1813e018206dc065096a071440081b9037e036c030414b95c2284c05c814a81b720bc06d416389ee15220a7cacb0779036e47e803101b6024424c8963030203fc5708a13029308740a787e5147d036e05c88fd0af210ec43980bf040e2324109808502560f2c06d87710e7a168c3ad40db90e6036c0a4876c8257149423583ba81b721cc06d849f099e22444f688bf0d7d02fe5708a13017e043204dc72301361c7a086c9030ed902fe4398ae9093e02fc36388bf0e4502fe4ec8873038102e605f85830172113c2d4886d0af215d402f82cd096a0e243fe804514b2101c13480e7132221cc52f8861021a1c3c41a86e0821b218451f89d9106a244205cc0b9017e04ac3338583000e0bcc0868577120a12d440081b9105e21e452c887314262b840b187fd14a607e43b58735040b127c44841f994a621cc4ec8a3f09ee0a4c0fc8ae30de107e62a3849f152a1d540eac3430d91058e5098a5908d6075414c80a100ee0cac194852305120edc20488df147d02e609585830172113c2d481f8817304ac333816300c202e205fc583017e140205cc58312f202e20fcc5750712212a0eac46b077a0eec137890083a70f6424484d682c704ac2c1842105e2094c2bb898d15990436134858305e6058c0e98579065604344d540b983aa1f242f880090172175a095c583025507de38287130d761c4419b871683e3019400d41db8eba1e04466873e8037006c14341cd8e7212e439b41c981f21f441b988ea835f1cc439c89290e6d06ae2c2878a83231e6c5344177880e03e4031416b8dc2269c3b5404b804e03e4025861282c709a45594153932e0a3c3e48009070a175a025c3670332012a0a4c2190ead04ee1c286fa804f009c4d9411f84da25c2025c04b0595047630486490d0a1f1a081c58502061e2a07fc49904c603fa06dc0570e49035629d882a8123095c4b14057832a27ec2324029843e089c35b401981222c0404887f71615003e0138029042d0036007800d151e1d0402b8a8f003102fe176858305521e2c21480959306040a007c00d001e097c2878041054607fc43a815b03b602542c1881f05da2c4c06d89cc812b299c0068a8f0a1e0104007825f054607fc06a808d0c6d003e006850f0082003c2c182ed025625e42bc8577089e200408f80bf001a2a3c04a876d0ed627743b84095801a2a3c538800f0b06143c02082ed0af210ec2bb83cd012a0e5c095844f1002047c4ec811d0a6204ec30788cb0dc904ee20c87fb0df9047e1298686823b0f3458e409591861cf2007c00d0a1e0104007809504ce1d243a386c10e9e122444b815d164a0bac43c4095801a2a3c4f489ef14e2025445a878681df233c39a402593d2158a006c0250e82003402b80198eb613d43aa88f10ead003628780410032003206ac9ef13d22882067c4891521025654b88a680e301c43b94091952e15aa045c451115900962878041001a0064048808b004a12644f88a67015a0254100808d114a284a045c091001a056404580bf8e8a1d243a386f3016302e436040258a1e01040068019004a02c404ac265012a013442286130fa20e1c1b340b1840214ac04e83f4804b009401480ad04c6060a045c091001a056404580ad8c4a00242eb85c701721722045c3cd02b62764287804101f210e40de843b03f6063c04540918a1e01040068091049a0be43438805004e2afc07c88210bbe0a1a04dc3850e35025621c80f9134606f40fc808a8123143c020800d00322bca038c7810ef61c0c05c86d0805f02ec368402d84ca0aac15681ff02b6028c0274019918a0abc0a4802d00321544214842b07c60fc405682ad01f217a428f880d03220c1c23b4019855e0064418402d855e09340fe83f10033054407982e2801b143c020800d0e821c7c36e84f90032052402b875b053623a43aa4019801a1b7438f875d0032015c08f4019801a1d7438f875300320b6c30387548033003428780410ea600bc3ae86dd0e3e27c400c8755005a1d0438f87570dea1fdc22384490c7a19e42d585b3073a02fc1f286a704b21cc4243889702ba2bbc10b40198eae1d743a987410c7a19e42fe841708361d543fb8449088e072c00c87b1005b0b74303401988b219e42fe8a170946134a006c50f008206bc00687230dc213e400781490ee22b7c14d88e90ed5003e3b98a150ed90036006800f0e4e12dc392400f8a1e0104006802f14e206bc00c803d001e1b9414d841911d21dd2007c50f008200bc53884b7012a1b8c25e84bf096a0a6c10f8071072e14241e680ef0392190c20c821f137a024400783410b56172c016843b0afa0b342f68163039a277a016c3cd0a1218cc01581ab0059025625b850f00821b8c20c83cd072e033c1ce80950a9e132c34040958a1203bc25e84bf096a02541e283c708760d2c0d986f0812b04ec2dc403d8efe12dc3bc4019835e143c020800d005e29c401e80950f02006452040958a1e0104006802f107100f625f84bd0976161c41c86eb019e1ad41e68419073a190c1cb89d70d2a195c30c873f0c6607dc1998877088a1644368402f829200bc54b8780805f05243c8401b8332064a006c00d00361c6c24387268037168c38d400d835e0e5c08e800d0dd6110c44586d8801b08140068487023a1cfc22187f70e6d00360d78205023a006c2d1802f072e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c07d86650e9103ee33280fa822b03e4417880d0b16241207dc09f001e1e3438e87450cde1eec28c8a4d0456231407d86f2821b016c26e87ba81ef1bcc115851881e30ce437240c791a61d4a060cb270e91027e007878d14a2027c05fc7a70bfd02b61f183ff0fb1027e1f48a4a81170bf42be408586ba1e4c3734083847a0a7434d40678a2e019a03ec42502a220c2033c12d0af9018e041840280c3137443d40578182092c10a404b89161462013c7a71495003e013800f14a1009e02580570846009c09e8426804f009c02b842508120434512404b801e015c2128a4f004e102442188651449009e00785a500ae10942118427004e0bb4152804b15f609fc0cb867310e62472025c00f0096015c2138027084a0bb408a82a500c213fc44680630991009e0078057084a012c2c5806705f2009c59a866b00c62042033c04b0af1009e527802680af012c200800f00ae021403e80bf03ea2abc1b884ff07720fdc03082b5144501862d280ac80af01840258401001e019c2c5808b00ae2abc5618a7b09fe0c0a02bc08b001e015a045c04b00fb1f440474067801e1694030804b080610041e8807d00ae07d4557895906e2004403383f70afa0c0c031846f0112051c4a68a4b10e6095410b815d0f4a031a03ec04b00c2100c20087d101e603dc045807d04f624c203ec27f12560d9403e408b84fa0dd42af406180961004034895900ca209c025806903920182042c58102f5015e33f83bd076e0fdc04f85c50c5202142e940278b4a009a025c00f0876022c204842708461094528804b00ae294408e80f1027b0ad408fc15b11ae023a08eca51021b13bc4cd40f189de2572025c44f01161144047804b000d02b6527811e8117003c04580bf03ea270c073833d066202b452885a508a2113c04780f10112001c027847108de04341798a6f03a2293c08e81a9029a232408fcac9027a047a0a6ca4f05e629442d28a270ade071c18f815d042a2b24063813d8f76217c370411d908629640c381bb0436218408e811f8eda1ce43bf848b1461047613c811d090a24341498a3e823b1b841498770821b022c056800f017e270c04781f507720fdc19e8a510b4a1144227858b01e20224003804f08e211bc08e831305fe043208ec0070aee241446481b90352043616282010d0608744098a7c817f0ef400783b707ee027c04740ad801e2944007808b150608341fb80ad13860cf405f814715f203c40a840bf801e2a0c2d2843b017e13742798b1e818f1db43ab873913ee122c23e40bf8b4a02e651f8a65046e1452056c67f077a2aac052809f02a2157c49f85108117022c50d8613011f175c004862f071a1752045c3bd001e0edc1fb809f011e022c472408f877a003c1db81c107ed022e228844f00fb1f2403e8996810b077c145823712d901f657b828e80af1dfc46d873c80970bec58a40278f261452007c07d0afe284c02b807d0afe02e4013804b049a003c050820103fe056c23887df0591012e03e8057011e02fc01380ad0a42022c22784510ae6163c51f84f700c2036406280850096053a05fc07d147e13dc02b8027011e00c402f80ad0a42031c05f80d9018a012c20140c7817201f404780270afe296405683cb147e299419883b1156a0b340638a370e25031e51f8a650f6e127c3b587550e6e27ec1a5848706b102fe1df8157030a068423b40ad947e13dc05681f500960ee2056c4f7076e012e204895c804f015c03e857f01720be401380f9022a208c2278b150a26012a047c05700fa0fcc12c852b08d60eec04f802700be113c228857300c2163a013c2f9004d022e22784510ae6059c2c7405780fa15fc50980b9011605ac0458a3f017229944ec810d043e0774056866d011e02fc24f84ab09521d5439b86ad07aa02d402b820f0882111416b813d023902fe10f811e811f077410f86890c1a1d5c39c89f70d5e050c05a820f05b20f540a6808f016a0f5414a80b5061e1f5c10840ad821a02e45328873015a02fc24f875503aa1cda05fc7dd039e2a4444d8736815b1d5c39c89f706761b2a045c0bf00fa15fc0c0803101fe022c05680c7107d04ee16685ec823f0a6c08f87370a62192a08fc487072a1a2c356875507da121c0ee8385112202d402b84b50c4e083a086c6f102761bd205fc07d0afe02e405f83f30302047c08686d70e0a219c20483b703ea0ee208fc3f3023e29f20c8c09f077504360c083f3147e13dc086811f121e15ea0c0c3f304ca1ea40b1c46b0a5504361f9811f021904ee09d86fc8297050c37886f5072a0f7423240bf80fa15fc05c8a1314ca01f40b180b90afe02fc43089d915c228fc27b819102962a5424f82cf0d5a1f3c3aa40bf817e054e01880fe817f2b84509810d017e2ba425b81530e45058e35786fd106e1c4a0a9c6c70e1e16fc37c412b84c6258a03ec07d089e15d41c48177025505261f985c0825701f4227817b017215d41c4840701ce15e425a82cd103a017c48b852704ae21cc0fb8a1311da28fa03ec07d099215d422880db800e054a04dc7230e3e1c6c35e83430ddd01f603280b901b615dc17d82ff0f5e23f452c807d07e61704424812b0b7607d453e83b70812058a03ec2cd05f60bfc0db88fd0172284c5708149017e043457484b701361aac4c4807c829300c424c896301fe05240c040db81b6) (q (ReplayFast.packedGroup 6 0x136407580e901da16742d3834d11b90ade3a282f30e8e131438e8a6b07d2136415b8831058d0ade3a28747098a0c02026c2f30c5a053438e8a6b07d20134024815b057e051c101809d0d4a0c0c15b874e8607001c21942b78812251c1f7414d85e629ac1f482b9056e156c2af87490b021d3c3a38303009a056c0a643038e8a12ec180c2f314d6136c1f189090e850ade17983e914d6143c25884af056e1a9411383df05fa056444a86c085fb1d243a382b9029b28ac0fe86f304b60532091c49502450bee21f874285eb136445d42f385a61d2a172c57f05c715e416ec5770a2e0b661c5816a85af10fc3fb42d38e821cbc006874307061d120d2c1a503f901e6193832d036e01e2163c38f0e110b1623883bc84332a3c3b4873f07061dca0e3c24f1049038e1f98265014e038a017c1c70eba086401789b6854f03bc3b64177801a10c4153857f08120b14163817685971c7c38d86330e4505de006876302ee1d5a163c9b713d20b1c4fa88830c661cfc25d8316858f1d7c3a986230e690b161648748854f21dc16582c7054e0034218801908120b4c16287e307321c8439981f70ec50b4e35788cf0d450b3e31986a2816f2a8405b42cb801a1d2420482c98e5e1d0c3118740858f00344e2800d086200642048167138e1f8c43b86a9087a1a9a162c6e50d361b5c0fb86d8854f003421882690b0a258a04ac2a70b0a0252158c281123e042402740c18e9e03043a1410b821601da060c0c10d250ab621f873e8227044c4e442ab8dfa08c435742a58b0a1ff214ec98714950a661f58514852f1cb400387208363158c0d88566852b1264022428f80fa1ff2142c44b00b5036e18080da84f3298c3a441bd94c215dc1c585788337097c3fa401984f60a3c0cd827b051e08d413c857f13d226dc157808f0b0a021c0ff824d00320d7a0cdc2af050a06f4024804d033610cc4184293849a07fa147c08f046a0abc05088d703fe056c29084b3077109ee047800d04f61f443098a1b056109fe355876d10661cd213dc425001909e6157826504e707fc138c09d011d09062b584e10ad108d6157855b0aba05442588109037901f62bf825f00fa0ae432c8235057201f412f823d82a211cc5a04235846a0c9c2bc810f135508d617a82f304de0cb40d08078846710fc03f41db8a72076a115c43d0c6508a61f58a4a844f13c43cf421f86ee080c54483b508650866381875d0e9e0f4c35a41f787da07da10bc25712e1084633e80070d29083e29981f8841b110c21e81f98e06001c37b41f7872a16b20edc44b137d075e1cf85fa832b065439241d58a0a0f220e8c75b081e1d420e3c9c1000e059e0e381670e81072644c82731559071e0b3895a838b141c2b241c18332206c14041b98a6e14e43b041a9816a14341ec88f483230fcc0c841a582b6013a0cbc34506921eca0c3c5f70e9505ee2cf876708161d320bbc43d028904ce099816b88a6001c22a4017800e005a0b3c399072e1d420abc73f070a1dca0aac769081626dc0ed414f8cda00cc072c0a904ca0fcc47380e481a326dc467407d857216142ad402f8e061cb435a8229016a01f401783a10e3100be3c086b502860abc00684250abe03440a78263005d053e0ff82ad0152069402740d1801a0abc212855f0d6a0de406883bc80fb0b3444c880d001a03cc03e414d829a1d14363849311a9053646980b0821b08a4358410185f215e207dc6bd048a1a82078c77712ee1df2056c7490e4e21ac357400f8fc61a82003c00f001a001a04fc7230e6a048c363408b95ca1dc2013c78f1495001e0138007001e27aa013c007001e29343c6879d004e0432020c3d10efe121423d40098dfa08943724007950602b4007809f0012010400381b301160e240bb40ad815a1c9c3ab8009015a1db400780070f1a03ec02f80f1029a123408086ca829b003c3f0874881f702b4004800f013e0be407d80f0820323140aa814c815b003c3c6810111a602b20a6c249029902b6007878d001202b4080800700be1c740eb88c5107a087412086c102aa05360ac833e82031e8c00787e10e8902b6004809f001e0be407d8a39001e027c00482f901f60fa43c687bb001e02b43a240fb855e182c40680f301f22a2c0cb8192801300243be80091489031e0ac826103f9022e264808b1671002600780c70e821bd4004871e818f031c37e80fb0a36002a07dc00f0e91031e007878d018e03ec3f0848502021c8a063c0c70e8104f624884930d7d04b60a186a2813f003c006809e823b0f84233410d8eda1dc4307876a8203047437c40ad8c2e002a04fca51017e027c00780ac813f003c3a5878d013e043438e409f801e1d2c3c683090f3e03ec17f81d7131619ba004c22b10f9001e007800d013e113c22880070012027c227845111ca1f2400788d302010476115800a822b007c2dc40fb8f3e2972056c78d0fc1027e007800d013e003c07d8041015a27aa07dc00f01f60472056c58105e60aa4056855c821b003c3a48745150629343dd40fb801e1e3421d80fb028a13c43dd890b0e6903ee3a487450e5e0d2c086409f813e003c006409f88a2003c04f80fb00820bec08a862081f7003c07d811d8ea61d04469875681f7027c007878d01f61e7c278811d0eda123436584130eda13c43d686fc823b121424987230d8e104c30086f881f7) (ReplayFast.packedGroup 6 0x1d7c119872281c70cb4071832682df10644674163907205bc3ad41618e3219a438541578d96125c39c404f86f60c9c192810f0342013a092c65906f6156a071c1b703390326053865904ba250445e84b280f71ce44fb80010efa1db424583d700f6287c3bf407b80021df43b680c90b0201ec24583d710f6137452540c980021df415d88a10ec500060648001001a1d8c39c876d075e1d5a064c0010e920f8439c400181c611ac1f980010dfa1db428580c90dca049439381b90ec6001c58181570b0e17b4296816104da1b2a0abc1b900221d8a072c0e50ed9049607183f304d6058a072c3830ead038e1f987390eda038c3bf86150ec6039433387810eae0d2c1cf83d505090396071877f0cda032437280010e4e1bf4365876d02c2142c23485ed047a231a071c3f301c602341dd40e381921b9427b80010dfa19b4365822103ba038c33381f30e4d038e000876d0cda0c8c59040c98002032413283f312e10326053826500660394064833d06d6215410040c981c609941f988e3024a0644064400187e607ec00087a90dc900063ab81ef07e6096429584830eda14240ab8781033e1fd43bf84f709320004175821302ba28120cfc15703f60fcc4ed876d0e72161c30a819e82af276c12c83f3000e15fc49187630efe1c9c299815711c107ee1f9825902c507d63b181b98eda068e3ab83830e71067e1c1876283270fcc2954157800e103c3b1411182762ac2083c57f0a49031605385bc8157083437a4063865a0c94093826e80230034003813b084a004430a831b07e6018c2af8151096202a41df843b00e326b44ce406380221854031831b11fa14742c2855308ee04440d181fb05850046055806311fa1614212800703ea270c00883f30a3a14840628031067a27a40ab835b020e0b0c0d1819f030a03640384157884a11bc2af407180e210d432940ab91fa161400387270e4a1cb4494871e80c709ec212800702ae0fcc13b831b00c604e44c983a308aa0c2c0dc80ab0bce01240c98282837310940dc4277884a09da0abc425051d04ee09d8007056214dc3c081570eb90ac63ba877b0eaa1dac39b8a9702510a3e1db8277938603cc19e81511259086639285370e5906e600380f90fa20e8c4c984550616006a09dc13b031b26840c68778827706e40a284e1003215fc04a808904321dac37d872504ee03f409d428184561d5213bc145037208f62bf82748433051429e81b90afe022410c86f7047a1d7a04ac57f0f162554176837b012909d649384b3096217ca11ec7510e66121c54240fd82ee249a044c2f9020215dc1c58517099223240df82d1050e0acc04480fc837306e43bd853d0ed104ee439800d0372086411e86c90dc61dec0b0857f0276170a11ec00d047904ee25a813b0aed08f629e84b70e66048c36242278b3e238210fc85b132908663b1853d0ee9063629e87668317127c4b24189862a1b920c3c169042501362ad893f009905c639983990e5d055638f86f50d861d4c326870a829b1bd41cf86f6826b15dc09a8574828b251438885410ec104c62c1865c8187085440781250215021e1bd803f056100be2c088f901860b642bb4017802e13c40178131000e1d943ac8187010e188c39d4131805e005c2788777005e005c2788785005e005c27889cf05ea021a096c4890b85039e07383fc808f1b744e38443000e1baa017c01709f200bc36e808709b6011c3758443137e1b82023c01709f200bc4f884dd000e271c58f402f802e13d401787710e7a1d6c1e7834b002e13d40068767008e1dc206bc27f0e45028e096871a805f028c017856101ae006426c84db001a26dc41640d7849a161418887eb12f2035c1fa40f785721614152823d0ab5028e01785610032136c05180f70392205207bc02f00322a3c2b089b709b21912051c6f500321c2c01782e109b6274a017c02f0eba028c2bf812b01d31d5453f8990805f006400b80a301d200bc172812b051e06f4075c8110f7e04d40b5402f91b208640388877005d03a600680e88147003407580910afe028a075c00d002e02f4074c57f02a902f6126846d122d028e4db8a56810f021c04ec0a3013a1d8a051c00700f5027621e8756810f005c0a28756809b15644f9855a802f0bcc043874f0a1e013400b8743087e1d1426c84db0179021e04382f3009a120c53583e9013a028c0ac8acf0f2a13f2051c2f30a1e126c026409d8b02156c257847305f9021e179878f14d60fa415c871d0a1e0134241849b01ee0bcc1f4872f14d60ae438e804d0906021c32a86a4810f005404e862c80af028c075404d829a1c7402687490e8e12743a28057019e1b0202bc14d05e6143c535804d07d212bc1ad822702b225fc301879504c205c2026c2f30f3e0bcc1f48a6b029a013407482cd0e8a09e402b8abd010e1c2202bc14d0c5a015c16680e880af0bcc1f480570e3a143c35283df1151021e31682af0c160a0448d88ef010e06ec098821b02b21bcc076c5c30d8103a60a6804d056e1d3c003874305e61d1c53583e901da0a241ad836901d20abc38440e989be136c13b8275031203a2076c2f30e8a09e43cf8749029a013415b874f000e18b438e8a6b07d2157c076821f08ed03b63a282f307d2056436080bb0b861a94379809d01d7092c0ff40e983160634179879f0e921d142fc86750c72))) (q (ReplayFast.packedGroup 6 0x181401083830ce1008610880210d2219e40288053006e015401a80390c0a19a4344402180421a3403680110cf901b633c806d0cb60f64045406d80de0084346868900da197c13683f3023a1a5403984830a550476010868d00de0fcc036865f0afe1702039c05100a600dc02a80350072057c302406f80421a3433a800d0cfa102c338806f00e60472043c0870ab500865238020811701bc039808a832b14dc2b340218cf2008403780730422022c33c4193857228a2036c68900a2014c01b8055006a00e430284890ce219e41ea806c82b71274269414f8a121c8a095c78102161cfa02ec73f00ba0f6a085c491045101762c487850f02017439f810b12161d3c08f808f0779049e08f80a70779042e485874f023e0cf417b40f5814e056a072c80302c1038e0068884818b0b6c0e240bb84c625c203bc58504be0ae4192832d024e0c3403b408b887a1192031c49f01e900f607180e5017612dc54b81fd096a022c01e828f059a03142bf85270eaa042c15287f104d2018a085c0e5152e07f405d84b701c6065435684b5011600f43df843b13f60a12071c0bb152e03940fe808b018a00f42bf8525000e0fcc085814e81772a5c07281fd096a022c01e87bf087603142bf8525000e1d7c05d83f30342278c0a740bb952e03940fe808b018a00f42bf84b5051e0b3429386ab01c6074c0958263017504ae3558a9701ca07f4003875f011600f42bf812b01121be40d4875282572a5c07281fd096a0314045803d0afe149c071828f059a28f2071c21d051e0b3415281310fe209a437c88610bb21b1a045c0e5152e07f400380c5096a150c071812b03ea04c4022808b02c104ae09580e5096e031454b81fd0406064c00382208327064c333826d04b215ea095c0e5152e07f400380e3096a04ec09881d302562a5c07281fd096e001c06281ff0d5a09940c9822182161cda0ffc4b5152e03940fe813103a6001c25b80e303fd080e07284b70d5a2a5c0fe800701c6080c0ff81d284072a5c07281fd000e038c06284b50262011414b816083eb074c0728a9703fa001c071875f03ea1aac0a1875307b221620fac0e503a62a5c0fe800701c604ec47080e50ed6127c54b81fd000e031409d85dd04ca064c0f84135802e25ba095c8e10bb9038e4cf840f096e1d7a022c25f0089035e3a4840b0c8d031654b80c5096a080c2bf87bf051e04d406b816b02561db40fa8a6104ea038a0fac12b0ea6031406b86f9040615fc4ec809500fa2184008875f073e04ec0d486ab1396005c276412b81ae031400881f5024101f62bf812b00f907d606284b70eaa00443b08383029d074e3938725096e1c8a05dc0bb0d8d068613c8744829f08e439c412184de1d8c3ab81a90df9018e37186c90df608840ee8390807f12cc01f81a100c5035e10180c50afe035c00089db01c703140088239072a038c085c4b704f20a043b040e38ebe1d4c429874481af12d4062857f051e1efc178843b0022038c12b85290796042c11c814f01ad02ce0598120829f12dc3b085af0ea9042e39c876d0ec616bc3ab40e3818a12d414782f902c20bc41668011111e17740fa823901c612dc0e986c881c7087c39140c38186038c177810a818b04ec54b803d01ca08e424c803303fa001c15f814f0ed61d7c391849f081e07dc11682c3018a1aaa0a7c033027612dc3b08725133e07dc35688e10dc60b04062c3f304ca053c06242bf81ca08e401e82bf0ed61d7c207862314fd0b0e24f81f0857f126411c84b70ec20afc160c2810e8d0afe3c884b70d9208e433381d38d5a074c3aa429790ce177211cc735096e1cda072c739152e1e0400380e50ec500f601e877084071e040fec7910ee5070603d875681c70ae407181fc827304e40e041ff83ee1cda0adc20102b608e40ff4147887a110c14b40a98152047e25982bf023d02a60a3815101520b041de84750405051e04783bd067a051a15dc2bb023f047c25942bb9062054425780a9058a29e215bc6b90de2048c37742b38a0e00720c4c763031209ba067c49f019d0a8616f897c84ef1054150421387aa25ea08dc44d0235076e2798a4a82c31c1c0b08709001a1c34387822b0e15058638781db0d76058438982bb0d3e0b8438341618e0a1c4c383870f0e160b1c38c816105661c5a0edc70b0e0e084c37683d503b6001c386866d04ed076e389870f0e32076c38282b705861a7a109c66d0e0e1c2c10985b6842f023c00a42138122085c1e58257000e0a542bf870d04261c4a170c1d30e150b1e00383830e19061e4c98305030d0b0e273884c85771c3c15d8709001a1c34385822b0e0d0aee389870f0cce076e38c870b02c21c5c0ed8a8f0e190ade15b870d0e1e1c1c1c1870a856f19b400642b380221c34387830913760ac621f8503105905160a280070f110a3e2bf8576816f142c05b4089800e0222142c3d908c9075622181d480cf04bc03341f1802e1ffa07ac5350a95028607a81f0811f028404740f581ea023a07cc0f9011d0a0e00b851484f71cc4284873484ef0e7c21e81f2842710f41ca862308ca103c109426f80021aba116c6e10a9e1c8a109c72b02861aca106c5830fd507ee39986a30c761bc20f9c9d90cc22b1c1e2887b016a1a8a0f7c9890d421af411686ee836f0fd440f419f8e621a8c3e586f0833b07244e941918e1e) (q (ReplayFast.packedGroup 6 0x960128135942600b43a4800d005a1d1c09a820e804b00f409d800d011226744db8024831306243a441f9936e07de4f4813b15622672044c57f011106960b08714816f0d8c1b080b680af092c1ad8057034907c61388aef037b092c14a41b980ca296a0cfc4f30531066e279810a832f16040cb81938b0226ba0b7c0171495055656e8286829b12442ab414b87d6218a09cc7991025049e0168a12822f293c5978b08820b1bc401186ff022e1a7437e8491020a008c37f81270215045e1e58116824f008c37f84ef024d045e37880230dfe045c35c849710ae28c452587a1024f08a4380411780461bfc37882010da613cc08586fc820f103c46d410592d22452070c1bd01d502ae1fa819a80471be408280230dfa02ac37a81070e022a3c0a680e0820f103c33481f88047008c0a5410580461a7437e86f10156282a070c6f5052e008e08380e10da6008c37781170dfa199c38181050a3e0fcc3fa870104c21be2070c181020d008e08284990612045c37e86f9004615fc070402386121c042c38023000e26d437b4105820e0fcc082852a822f041c4e581490dfa00f415b41098696084a083c6f30de202ac37a86330df1041608282650da609ac37781070e02008c37b829b04f21fca083c3f3020e1c0c37e826b04da143c0fe82b6820b0fcc292826b000e00442c340e18e061bbc35c84bb039e122407086f081f70cf409340ef820a03ea071c181034e00343a2875f005a10fc3b8801900fe1c3a04fc0070ebe1d1420581d9054d022e391876d013e1d1401687710afe00f404586ab10ee1b1c09187348117001c3af840b0115027e391876d013e1aac39a83ed072a050c0ec8464813f19b43b68873007a027a045c76d03ee1cd203dc13907720eec1bb843702121f4a029c0530e5a01d6003820f0e461c7c1c1871a80a71c9c39186690e3d00c6281852f156100b604580e300f601d40c1802d00a60584018815501de05bc39a40ef8c66116c38d408b811601d40718045090613d4003820f0a6601ec0168161073200f404b822b0325025e3788a810e69022e071807b03062784029c007041e0e643ab86fd00020f4c357402d80f6038c003812100ea038c02981830596060c20c802d0ea6233439a402d830605bc04b8873074a27c403a80e300f6060c003820f0a660e6439886f10bea1afc0cf81cf005a0da404584ab03e1022e1cc863f0bd61664045409780ea038c029803080eb06e400089e10372060c20c807501de000203ac24f037201ec4ec818301c6001c10783830002032c0718007041e089c2fa83cd0732106427a83ab0832025c08b829f00e9089e2998226849f038c003820f0dc208361c186d8837301ec0c181b904a606e40718007062a083a0dcc6a70d56060c167407b80f60e941fa81b880f7038c1498731041a093c38d807b0526277439b424f849e0a6c36c4293830605bc000420d81c6001c03a820e829f053c38f41b981c6001c107807501c608341448183083213d40dc88cf05260a6c38d42938e620f34458808d05261b620dcc26f11a21c9a071c183133a150c1d280e30832003410781b9034e27e42b142b5919e0622129c6dd08221b4a098c1310b06094c0808919104a0e2c40b4227874a089a14bc69d0de217ec37c416382c61dfa14ac01501b10a36178858305c50a16032857c849f0a24146816105f2208c56e880483b305cc3a941b582e61b0a0c1c183013a05cc3a98185927a1cc20c1c75502e7110c21e899d02b3001c10740538b061ef432880530261037626081468177141403f404385ce05ca018c1590176010c01880dd0d05010e0ac849904c6060c0c281b503b2227c021420f8ebe1d443b18761070a1cca096c2f105c50196034806502d5013e2c0855d0ab6013c17682f100a227443bb80070eca14f43ac839f041e13b2027c581009e1ddc3be876f096e093c373824704b61bfc09686cc849f160402780070eca1ddc29e820f02a212c4217810f0e960ca41cc8285049e18aa142c83b0edd04fe3c1813f07f50816134829483271db4102876a82f3048c3ab40c39536058203bc24d0326161403b81790185095e2c289ca83e7095c0f9828187aa1a8a13cc70109ee1b4a130c6690de9095e1ec81f281d703ac17242398eda188c3a9422d87aa0182114c581041f005c1078151085e21c2064c6590b02032401f4037806e1a9a0a5c6ef0dfa1a74055814a838b07142684221877a0cf415a4211807a158a100c0a704c2056410040ff8cda00c44bc832101fd036e17f80da841f005c101c5810fda156c216840c83ff124436c41fd807a28ba0fac7770dc6089437d41d5894e129403741d38eb22b5c21e80070ec9072e36e839f0dbd065e21684b3081a12c42ad40b782be01ba010c021016d007e00f8021032d045601081148007007c00141c5803e00840e541a1803e0e020afc01f0b19051e00f80210f6104be010801f0b4d047601085948077008401d408b80421682039c0210b2501be010859c80db051c38f40558fee2672029c12f05b10146560871480731bcc38482fb0fb5002e00b800b0d8621443ab400b802e002c5368a110d81008e297820e803f18d431e801f00460f5401c8657000e19041cf843d078500e631e83d5003e008c0ea403783ee1cc201ac3ed0e61008633c805100a600dc02a80350072) (ReplayFast.packedGroup 6 0x9436e850d008e0064069400f8032058400e899d0002008c420801902c200744ce853b004a0004011800f008e211a007c01d001e13dc5098011041e00640b08001003a26744a78232803b009400c8001000e083c00e8a130b7613dc0728052803b0004014400f8002008c0128019018a0582000c03705a6003c0008259006e0034012802d142600744f4814f013e15fc2848527007e120c398849d072a024402c401d806e00640b0801d0e46076404f80ea803b00b45098037001a083c205800f000201343988395003a02442bf80d0803b00640b0871f005a284c00b8025003a1b0c2bf81cf007e00f40ad404d806e0034107801902c2059c02f81df002e08ac1a38736801f00dc00c8161001a003c4ce89e9136e2a6a007c037001a017c00780910afe03b2007c04d005a284c00c8161001a059c012820f0816035c17282cd043e003a026c025001a083c06b871d0d4a0134360405f806e009436d86dd0dca017c003820f0816188c36c405f804a011c36e86d70032058405d899c806f009403a80370dba1b9436c805b133a2904094405b804a1b7402380070396222a01bc0750032058401b87270e721d5c0bf8071133900de00c816100be00dc0a4805b133a27a42c3801113722a6a02dc05f006e018c0a4403780be00dc02d8090806f00dc0618011041d016e01a8007041e15fc02d8a1280eb0094370805f016200640b0814903b20254031c01902c2001c107857f0135017e02f89db00c601d4003820f0afe022c509840f003205844018a13004a13dc050407580be276c0318019019e0582031c02500320584391871f029e01b40298a130afe028a02fc05f00c601d40a7872302e6009400c816101470074116871a80c7017c0b9802500c600640b08095933a27a454d404d803201340b0405f804a00640b086dd0d4e1c7c04a86c2806b038401a86a680b7060c20780a2806f27a44ce8a13030600640b0807f00a5009601b800d041e009420587450e5e01564f881670e82271443d4025806e0034012800100aa213c164802d142615fc0804055893200dc0068017004a099409d801902c201543978171012e09ec39889f102e6063c06c4055806e015402d8025013e038c4ce405b806e003401280010592015424c820f007a08ac0bc4055801a083c391871d04561c7a01bc181004b04ec00c8025133a27a44168031830626e40088a12804b001c1078055004a284c0c1840f134a050c23083d900690096012803d000e083c02a803104c60b942bf80db116614a41be848307960fd44a0849d00b605cc01b827e80b700f439888910ead00de00c816102e60e7c02d8aed06961a8c2fa8143073602cc14881c48063054c012c103017a00dc2c38019142600941268031122e061c02f4103943200de01b80b183b202c201bc007041e068c05e8a13081e040c01b8054820702f4509810307060f6435140bd817a00a400c8109017b004400c80bd0afe267409089e903210486008820f017a15fc09d801905622672076c017003203b40b0410982c2267429d819c816302c43914103881e060c1c180a30e7100964ce8019039207bc0124101841e030e4f4899d087e006406140fd804624944ce40e59426103c00c80e481db284c0bd802d0ae103ae03f899c81c30f6414040cf933a14ec16a89d2818b0acc4ce406380c60764058c7350d5621743b6409b835a284a031c01902c2018c36186dd0d4e02561458a030ead018e003820f087a142403181090e7101c60038383041d018e003820f003205841c186bf0d461b64026c28b140500fe00c804c804b00640b0802303ca176418e8999065d00860108755000e081c00c81610eae009438f8029142607440314029803215fc0704025840a1b0a010c16d040e00f44c840198042284c0c18019027601c2010c019004200944ec813b00220254081803d133a26dc2b640198042009400c809a80430064532802102ee099c0d581268043006401289d90042284c029802902622672010c02107e60064008820f00aa09a42c281ab007e255202ac71f00da1c8c35081d70e3500860128023003227640588a130022083c062871f00da015413680210d41015600c80c50e461c9403685290afe0152062c2690fe902c600c887f00a501c603880298b060bb4171402187b2066200cc309018a26740458019018a267411e8a1300421d540c28756804303144ce8007041e006411e8a1303060094010866d073e276408481fa804303144ce8007041e009401181a904de0e0c35f80c5133a006411e8a13019e1cda00cc0c5133a0c2404580b1005a284c00c8025000e0b94166812101d60df42bf803d02ce083c184813b004603f401480ed005a284c00c8025004606d436186b70bca0f340ee802081630c24062899d0116009401187470e9204042bf80fd016104060038747002e083c09d818b142503b62448101073203b2080c017160a0402076c0ed0e89066605a88fe826304ec50981830421028e22e8461072a028a062c13b007a009406280228247001c4b3820e82031b5c36c81230d6d028610686dc804b0094044c0070022284c0c181f680f72b7400d402583f20be40128add050e066400d8943050900960fc802501120be40988805042a096403d8521020215dc05082d882f31b0c0bc873080632674107843f0061)))) (q (q (ReplayFast.packedGroup 6 0x78c0f0804500aa057c01284a3007d00960f181e100ca139426f8055005e0564012803b06de0cd201dc03b0b9e12b2017c4eb09d2102c05e402580ca22ec4ce401380ca00cc002805309be13a40228055094e12940ba81d5023a16c4009829b0999004e20c84df02ea032c009804103d20264458401388b606942a184e509d20114007899d019a131c0124005818a001404f8051034a077c0188251057209ca002c0c5000a01040ee8031054609741394005808a01940028159133a13940674005818a0014009899d03fa0302002c00505e6102c06289f100ca00cc10380cb09ca13ac274800f133a008450e81b106fe00bc08a4005818a13ac274804500aa12740028081014e2bec01881e103c60194069855f007a129c20780d081a7031400280a70552027a053c1a500a2077c128803106d6029c110408182b201f605a899c800b0314069807700fa001457d8031010207740204005834a014400281df0061034e06981a503be035c01840d38812031427584e9008a015457d803103ba07840f1804100ca034c2ed803d094e0342069c065081213ac27480e6818b031402081dd0062034c06a80d7823e027a06ac0c500a201040ee8031093a20c404f40d38052031402082f30066019420840c5818a027e04f803c810301f404089a881a302f401e84df09d209da062c49d0189033e45d803e818b03140d281df0062091c15c855f0812047c17989e50fa90316154855b0b0226740fe80c1018702042ed40c189ca13a448340bd816e0fea044c0891546022a05dca1b12b22bac04240b5808a00cc49a802681670f8401c40b18146287a055ca4b014704f40ab40a18066188c01c409f808a127c01f409b87a2198a025c6e1013e00c4023809b00961b6204fc031012e1b9408586d881372824018408790c20aa404340978452018a04ac145154d01c62c0807081230fe4219408b880a083a044c401041d0216201820e810303e4107407d8846083a03dc0f3041d01de212820e80eb13dc2a18011130100be282811a80270bc401740038026000a038c2b9024901ae59e803880d32cec179406192a20112023c047046e13cc393810b0e35011e36c86dd008e1e6403480610c2d01a608586e4800300040fa406780020212032c00103a5013e000804e80bb000402e405180020142031c001149d017e0008a2680b700044f3405980021b3202ac0010c21014e0008728809b00042c4404580021dda020c0010dfd00fe000877c807b00043c1403980021cea01bc00107ed00ce000875880630004373402980021ac2013c0010edd009615081b1025d008e0a0846080430e7c04083fc803b00044b586ff021a1ca200dc017004d001e0008007041e1d641cf81d3002204fa007c2f9003a086c00d82d1037605a4000801d05f2085410e800f049209540e381170f9a204a00dc2f9003a086c01081bb04fa006a010c00105f20a2400e8215043a003c010824904aa293c3e68001102603c2010c2f9050e007410d802100ce20040b581b2804301a40b4401d85f2055417c807b037e007200cc0010b49003e00c81b300ca006417c8021001e01aa010c2f900f6006400ec0650365006617c801915ba05f400d4019800212d43c182f90436057402087708023063400389ee801f000410d8169038e162a006c2af057500060008089041d0006000800d003205840078a1304ae0094014803d01f9003e00e8023001e00840088a13091e1d5c49d87548047008c0074011801a00440008585005b0ae408f855c80470084247803d0b450086011802d0042001c107839f0d85008601686cb0046138c09d899d004220a2016c001002200b400640238046003400880010d8600b624c80fe804300040108a8f136d00a6000801100ee0a92012c011000201f40224023801e05cc445400d801a04d4000801104be03da006c0010022003401680ab142500360088001001a06dc4ce400d8022000400c800d14262a3c1528077007100362b089e5001a0302008c011000e267409d89ad0022000454780218306284a008c01100421d1402a800e80430004012899d032e083c509840f001e00640b080210706008a012c1a7041e10fc088402390ce1b72010c20f003b103c11c800e80230e940c4800f072a00b4509801d000216141d28017041e0e6400c8205025a008c430802100220094000826b074a005c1cc800f00660f8420580e90756023422f813701bd009601183a5002e04ec4c2841101d100860168a13000200742c2812d13b10076107840b001e267421f82b4801f000400c8161001e1cbc0168a13151e1ce4107801d133a0ab406a8734803b003c397802d14260004547801902c200741038171002e04ec04b401d801e1cbc0168a1300020c2401189fd05e223e4147838b02660852008c01902c2079409d893703b1003e3988001001e00442c2812d035e2672008c001001e0a3450987390e6a19a44ce400f82e6000409d801902c2008c28680110cce003a008c0230a1a00640b081730276038435180b511ee083c003800f91f62672000c001004600744ce8021000200744ce8007041e05cc1cf81f30032000401180110a1a00744ce8007041e0e7c012800f10c204ec276801709ee05242bf8a12803b0004011801902c200c43ed4011804a00444ce86d900b61b82008c0010046) (q (ReplayFast.packedGroup 5 0x8c49480068047051404e8a330e25007e4b986e28027013400180170f3208d405c400580ba28b410c806d0ac5000e0028039007e000c0228027090e2272002c0a9000a012c0238010800b001438d800501521b5c023819e80231e6440c40058152011c02e804d04ea004416a800480231b54389814d0e0d003603d800d077a0edc0528036801f206428c81ff0dc9002600483b8801b022c50d8084800b001402e4009811202ec1db40078c621c2a002c00507a2159c26d8195048207340858774800b0f44221809d047e1d52000c013129e26740038009007200fc0078067004e007c0d282a9000201a402d8009006201540068409002100060048027001e157c002800080230f8425d8487073a233c2248010803f00240138a0f0019004e0038009001e019c01388f302b200240d28541000e003c033820300d20e6404b800d160a00c2003c007001200640ac401192c211ec23c8165003d001e4a7899d0012004401f800d0062001c03380130046112422380250086051a012c009006200f4008803f00aa00a420f841d004900a60048031007a018c008803f00aa151425484ab00ea01ca011c03f00720e5401e801100aa01d4231841d004600960498072804700fc008804305d203742b14013807a01d401e803f01960c240098449088e068426182e712bd004e008803f01960c2402182e90ac613040d040098012004c006400980d60034112804b0dd600241e886dd0d2e136c51d4007801a020c003803080430e5401f4019807a00e401f806500320e543474013844a1772007c49d001a019c007804b044a004c006804b044a00f403380970245004e0a882bd009d003e007803f129e267400088bb00ca003e24e800d044a00240358491072a0464267400d8dfa01ac020819b0da5001e1118028800700e405a899d0006011401381590a7a017c0198065045a244c019400585ae01da001c003005200cc03284eb004e17ec01c4003800a014c022805500060bcc006801302b20194010803d001e129c20781a5000e07b40f580b70032008a010c02105f22bbc10a821b04aa05a40e181b88027003400182f3000a027c0098021834a077c01880fb00ad004e0268274801b000c179804100a20774018800d013d000e059800500a6139427584df09d200cc0328013007a0094018802f133a056420583ab074e0f041e28021011a0db401580af037a010402881e70412082c1578003018e0d4c1aa8059118200fa017c013004a00c40028561007a00bc032805309ca01fc0d2402f809a08d2012c06500660014029804500aa17bc012803f09461284037402580ca001402980330bde) (ReplayFast.packedGroup 4 0x1caa008c0010d65002e000877e801300043b8400780021cf2002c0010eb5000e367800180be000c0008033000e26740ac8193000a08a4027839f0012004415481a50a8213b2003c0010169001600080030572013a000c0130006001c0008071057219642c08159000a0244024810f00f2087400540058006001c00085810009004e0018007000201c432c815904b6004c0488003000e000432c82b90225004e00180c90fcd0046001858110c20bb40434001800e0004004c00311f2160417882dc8003000400380110095001e0038009002e04aa004c0a9000e1bac279812a800f00240548007001f028c00d4007800e0024006c201001d00260048775152e14dc1e8809d0ac500260048017021606ba004c01300ee003400483cb003f02fc0ed8a3e801b01dc02d800d02a1003e3c7800e8027000c00381c107a2004c279801e802710fc29c84fb0c3a0732003c00713ca003e05f816e800f001c00780130186000a009c00f00ee00dc004400f887e14e41e88ab0800f001c4d880130152001c4d8800e800f001c000800f806a003a009c9e50505001e00182b90ced00160168003800e00e4003800502b2000c17980330042214a003c00700061e3a003c0070006005c3a2814b0e5d001e05f87e0800b017405a83d1000a004c1e8805d012a))) (q (ReplayFast.packedGroup 3 0x564003821d01ea005c0118105045e1b0c21e81070d95005e0f88018800b026c002400b800e00840128017001a002c15589e50f75009600c8021000e0804012402180320024003821d0ff20034010823a80471afc11786f08013009c0118008804f009c3cc80b0804f001c0068027004b009427780bf0539009e00680bf006a05bc010c2170031003600680188007000c1178020804b00841188010803f000c122801080171aac11886f8800f04e4003867b0015006e00c824b15de036200cc019007e007c0ac801b081e028200fc07d00331e6400f400180020062011c00102c5008600087008037000401e40138002) (q (ReplayFast.packedGroup 2 0x2002c159133a02d4001c019000e000c00280ef003a002427780150fde0a24030800b12ee02b2005c08f003100260028003000e004c1218010800b001c001800d00361e82001c00b000e000c00f84ef006a02aa001c019001600240ac8007001e000c3fc80af0009003e00b800b001d005e00c800b0012) (ReplayFast.packedGroup 0 0x50006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477597 : (runProg 6 (evenMask 217) (s2477597,get4 s2477597 0) p2477597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h48 h64 h100 h107 h112 h113 h114 h120 h122 h123 h125 h181
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u49 := (R u113 Z2488 113)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u115 := (R u121 (R u114 (R u113 Z2516 113) 114) 121)
  have u117 := (R u121 (R u114 (R u113 Z2519 113) 114) 121)
  have u97 := (R u121 (R u114 (R u113 Z2522 113) 114) 121)
  have u81 := (R u121 (R u114 (R u113 Z2523 113) 114) 121)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2477597 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1319 u89 89) u122 122),(R (R Z2323 u105 105) u125 125),Z3921⟩,⟨(R u1 Z379 1),(R (R Z1477 u89 89) u125 125),(R (R Z2620 u49 49) u179 179),(R Z4003 u115 115)⟩,⟨(R u6 Z648 6),Z1579,(R u57 Z3003 57),Z4075⟩,⟨Z1000,(R u7 Z1968 7),Z3294,(R Z4164 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1377,Z2346,Z3944⟩,⟨Z457,Z1500,Z2756,Z4019⟩,⟨(R Z709 u143 143),Z1628,Z3097,Z4093⟩,⟨(R u70 Z1099 70),(R u57 Z2078 57),Z3375,(R u70 Z1099 70)⟩⟩,⟨⟨(R u70 Z273 70),Z1393,(R u48 Z2387 48),Z3961⟩,⟨Z503,Z1526,Z2814,Z4037⟩,⟨(R u48 Z755 48),Z1747,(R u57 Z3124 57),(R Z4113 u107 107)⟩,⟨(R u71 Z1153 71),(R Z2191 u171 171),Z3470,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 Z309 71),Z1415,(R (R (R u48 Z2458 48) u64 64) u176 176),Z3982⟩,⟨Z575,Z1547,(R u57 Z2919 57),(R Z4057 u115 115)⟩,⟨Z907,Z1860,Z3211,(R Z4135 u117 117)⟩,⟨(R u57 Z1225 57),(R u48 Z2234 48),Z3903,(R u57 Z1225 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1325,Z2329,(R Z3929 u117 117)⟩,⟨(R u65 Z405 65),Z1481,Z2654,(R Z4007 u120 120)⟩,⟨(R u70 Z668 70),Z1587,(R u57 Z3013 57),Z4079⟩,⟨Z1013,(R u71 Z2000 71),(R (R Z3315 u112 112) u120 120),Z1013⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1381,Z2363,Z3948⟩,⟨Z466,Z1511,Z2767,Z4023⟩,⟨(R u71 Z721 71),Z1637,(R (R Z3101 u122 122) u123 123),Z4099⟩,⟨Z1105,(R Z2139 u170 170),Z3384,Z1105⟩⟩,⟨⟨(R u70 Z277 70),Z1403,(R u48 Z2392 48),(R Z3969 u117 117)⟩,⟨(R Z526 u107 107),Z1531,(R (R (R Z2855 u115 115) u117 117) u120 120),(R Z4043 u117 117)⟩,⟨(R Z787 u112 112),Z1752,(R (R Z3181 u64 64) u190 190),(R Z4119 u120 120)⟩,⟨Z1163,(R Z2195 u171 171),Z3613,Z1163⟩⟩,⟨⟨(R u71 Z313 71),Z1419,(R u114 (R u113 Z2568 113) 114),Z3986⟩,⟨Z590,Z1553,(R u57 Z2925 57),Z4061⟩,⟨(R (R Z947 u81 81) u115 115),Z1905,(R (R Z3235 u64 64) u191 191),Z4139⟩,⟨(R u57 Z1232 57),Z2239,Z3907,(R u57 Z1232 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1346 u155 155),(R u48 Z2333 48),Z3933⟩,⟨Z431,Z1487,Z2664,Z4011⟩,⟨(R u70 Z676 70),(R (R Z1613 u64 64) u160 160),(R (R Z3073 u64 64) u188 188),(R Z4085 u117 117)⟩,⟨Z1032,(R u48 Z2022 48),Z3319,Z1032⟩⟩,⟨⟨(R Z189 u100 100),Z1385,(R Z2376 u112 112),Z3953⟩,⟨Z478,Z1516,(R u114 Z2797 114),Z4029⟩,⟨(R u71 Z729 71),Z1693,(R u57 Z3110 57),(R (R Z4103 u100 100) u107 107)⟩,⟨(R u7 Z1130 7),Z2154,Z3417,(R u7 Z1130 7)⟩⟩,⟨⟨(R u7 Z285 7),Z1407,Z2424,Z3974⟩,⟨(R Z550 u140 140),Z1536,(R (R Z2881 u64 64) u184 184),Z4047⟩,⟨Z847,Z1763,Z3198,(R Z4123 u107 107)⟩,⟨Z1191,Z2226,Z3823,Z1191⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1426,(R u114 (R u113 Z2577 113) 114),(R Z3991 u100 100)⟩,⟨Z613,Z1567,(R u57 Z2949 57),(R Z4065 u100 100)⟩,⟨Z958,(R u70 Z1938 70),Z3246,(R Z4156 u115 115)⟩,⟨(R Z1291 u154 154),Z2243,Z3913,(R Z1291 u154 154)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z1373 u123 123),(R u48 Z2341 48),Z3937⟩,⟨Z442,Z1492,(R u114 Z2688 114),Z4015⟩,⟨(R u7 Z695 7),Z1620,(R (R Z3077 u64 64) u188 188),Z4089⟩,⟨(R u70 Z1091 70),(R u57 Z2070 57),Z3353,(R u70 Z1091 70)⟩⟩,⟨⟨(R u6 Z257 6),Z1389,(R Z2381 u112 112),Z3957⟩,⟨Z493,Z1520,Z2808,Z4033⟩,⟨(R u48 Z746 48),(R Z1716 u50 50),(R u57 Z3117 57),(R (R Z4109 u100 100) u120 120)⟩,⟨(R u71 Z1146 71),(R (R Z2166 u105 105) u122 122),Z3427,(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 Z301 71),Z1411,(R u48 Z2437 48),Z3978⟩,⟨Z560,Z1540,(R u57 Z2914 57),(R Z4051 u100 100)⟩,⟨(R u114 Z886 114),(R Z1820 u164 164),(R (R Z3205 u122 122) u125 125),(R Z4129 u107 107)⟩,⟨(R Z1213 u120 120),(R u48 Z2230 48),Z3897,(R Z1213 u120 120)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z1453 u157 157),(R (R Z2615 u49 49) u179 179),(R Z3995 u107 107)⟩,⟨Z625,Z1573,(R u57 Z2956 57),(R Z4071 u115 115)⟩,⟨Z990,(R u70 Z1950 70),(R (R Z3260 u123 123) u125 125),(R Z4160 u117 117)⟩,⟨Z1307,Z2276,Z3917,Z1307⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1320 u89 89) u122 122),(R (R Z2325 u105 105) u125 125),Z3922⟩,⟨(R u1 Z383 1),(R Z1478 u125 125),Z2647,(R Z4004 u115 115)⟩,⟨(R u70 Z661 70),Z1581,(R u57 Z3010 57),Z4076⟩,⟨Z1001,(R u7 Z1977 7),Z3297,Z4165⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1378,Z2360,Z3945⟩,⟨Z459,Z1508,Z2757,(R Z4020 u100 100)⟩,⟨(R u71 Z714 71),Z1631,Z3098,(R Z4096 u115 115)⟩,⟨(R u70 Z1100 70),(R u57 Z2080 57),Z3376,(R u70 Z1100 70)⟩⟩,⟨⟨(R u70 Z274 70),Z1394,(R u48 Z2388 48),Z3962⟩,⟨Z506,Z1528,Z2815,(R Z4038 u107 107)⟩,⟨(R u48 Z758 48),Z1748,Z3158,Z4114⟩,⟨(R u71 Z1155 71),(R Z2192 u171 171),Z3472,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 Z310 71),Z1416,(R (R (R u48 Z2459 48) u64 64) u176 176),Z3983⟩,⟨Z577,Z1549,(R u57 Z2921 57),(R Z4058 u117 117)⟩,⟨Z913,Z1869,(R (R Z3232 u64 64) u191 191),(R Z4136 u120 120)⟩,⟨(R u57 Z1226 57),(R u48 Z2235 48),Z3904,(R u57 Z1226 57)⟩⟩⟩,⟨⟨⟨Z35,Z1336,(R u48 Z2330 48),(R Z3930 u117 117)⟩,⟨(R (R Z417 u89 89) u105 105),Z1482,Z2655,(R Z4008 u120 120)⟩,⟨(R u70 Z670 70),(R (R Z1609 u64 64) u160 160),(R u57 Z3014 57),(R Z4080 u107 107)⟩,⟨Z1019,(R u71 Z2004 71),(R (R Z3316 u112 112) u120 120),Z1019⟩⟩,⟨⟨Z161,Z1382,Z2365,Z3949⟩,⟨Z468,Z1512,Z2768,(R Z4026 u115 115)⟩,⟨(R u71 Z723 71),Z1638,(R (R Z3102 u122 122) u123 123),Z4100⟩,⟨Z1110,(R Z2140 u170 170),Z3385,Z1110⟩⟩,⟨⟨(R u70 Z278 70),Z1404,Z2394,(R Z3970 u117 117)⟩,⟨Z527,Z1533,Z2860,(R Z4044 u120 120)⟩,⟨(R Z789 u112 112),Z1754,(R (R Z3182 u64 64) u190 190),Z4120⟩,⟨Z1172,Z2223,Z3635,Z1172⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1420,(R u114 (R u113 Z2570 113) 114),Z3988⟩,⟨Z596,Z1561,(R u57 Z2928 57),Z4062⟩,⟨(R (R Z950 u81 81) u115 115),(R u6 Z1920 6),(R (R Z3236 u64 64) u191 191),(R (R Z4153 u115 115) u117 117)⟩,⟨(R u57 Z1234 57),(R u48 Z2240 48),Z3908,(R u57 Z1234 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z1370 u89 89) u123 123),Z2335,Z3934⟩,⟨Z433,Z1488,Z2665,Z4012⟩,⟨(R u70 Z677 70),Z1614,(R (R Z3074 u64 64) u188 188),(R Z4086 u120 120)⟩,⟨(R (R (R Z1053 u69 69) u81 81) u117 117),(R u48 Z2025 48),Z3320,(R (R (R Z1053 u69 69) u81 81) u117 117)⟩⟩,⟨⟨(R Z190 u100 100),Z1386,(R Z2377 u112 112),Z3954⟩,⟨Z481,Z1517,(R (R Z2803 u117 117) u120 120),Z4030⟩,⟨(R u71 Z730 71),Z1695,(R u57 Z3111 57),(R Z4104 u100 100)⟩,⟨(R u71 Z1139 71),Z2156,Z3422,(R u71 Z1139 71)⟩⟩,⟨⟨(R u7 Z286 7),Z1408,(R (R Z2430 u107 107) u112 112),Z3975⟩,⟨(R Z552 u140 140),Z1537,(R (R Z2883 u64 64) u184 184),Z4048⟩,⟨Z856,Z1802,Z3199,(R (R Z4126 u107 107) u115 115)⟩,⟨Z1194,Z2227,Z3854,Z1194⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1428,(R u114 Z2580 114),(R Z3992 u100 100)⟩,⟨Z616,Z1569,(R u57 Z2950 57),Z4066⟩,⟨Z965,(R u70 Z1940 70),Z3247,(R Z4157 u115 115)⟩,⟨(R Z1292 u154 154),Z2265,Z3914,(R Z1292 u154 154)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1374 u89 89) u123 123),(R u48 Z2342 48),Z3938⟩,⟨Z443,Z1494,(R (R (R Z2698 u100 100) u115 115) u120 120),Z4016⟩,⟨(R u7 Z703 7),Z1621,(R (R Z3078 u64 64) u188 188),(R Z4090 u100 100)⟩,⟨(R u70 Z1093 70),(R u57 Z2072 57),Z3359,(R u70 Z1093 70)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1390,Z2382,Z3958⟩,⟨Z495,Z1522,Z2811,Z4034⟩,⟨(R u48 Z749 48),(R Z1718 u50 50),(R u57 Z3118 57),(R Z4110 u100 100)⟩,⟨(R u71 Z1148 71),(R (R Z2167 u105 105) u122 122),Z3443,(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 Z302 71),Z1412,(R u48 Z2439 48),Z3979⟩,⟨Z566,Z1541,(R u57 Z2915 57),Z4052⟩,⟨(R u114 Z889 114),(R Z1821 u164 164),(R (R Z3206 u122 122) u125 125),(R Z4130 u107 107)⟩,⟨(R Z1214 u120 120),Z2231,Z3898,(R Z1214 u120 120)⟩⟩,⟨⟨(R u1 Z370 1),Z1457,(R (R Z2616 u49 49) u179 179),(R Z3996 u107 107)⟩,⟨(R Z627 u69 69),Z1575,(R u57 Z3000 57),(R Z4072 u117 117)⟩,⟨Z995,(R u70 Z1951 70),(R Z3262 u123 123),(R Z4161 u117 117)⟩,⟨Z1312,(R Z2297 u173 173),Z3918,Z1312⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1321 u122 122),(R (R Z2327 u105 105) u125 125),(R Z3927 u115 115)⟩,⟨(R u65 Z396 65),(R (R Z1479 u89 89) u125 125),Z2652,(R Z4005 u117 117)⟩,⟨(R u70 Z664 70),Z1584,(R u57 Z3011 57),Z4077⟩,⟨Z1003,(R u7 Z1978 7),Z3303,Z4166⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1379,Z2361,Z3946⟩,⟨Z460,Z1509,Z2761,Z4021⟩,⟨(R u71 Z717 71),Z1635,(R (R Z3099 u122 122) u123 123),(R Z4097 u117 117)⟩,⟨(R u70 Z1102 70),Z2117,Z3380,(R u70 Z1102 70)⟩⟩,⟨⟨(R u70 Z275 70),Z1395,(R u48 Z2389 48),(R Z3967 u115 115)⟩,⟨(R Z522 u107 107),Z1529,Z2817,Z4039⟩,⟨Z760,Z1749,(R (R Z3179 u64 64) u190 190),(R Z4117 u115 115)⟩,⟨(R u71 Z1156 71),(R Z2193 u171 171),Z3517,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 Z311 71),Z1417,(R (R (R u48 Z2460 48) u64 64) u176 176),Z3984⟩,⟨Z579,Z1550,(R u57 Z2922 57),(R Z4059 u120 120)⟩,⟨Z916,Z1880,(R (R Z3233 u64 64) u191 191),Z4137⟩,⟨(R u57 Z1229 57),(R u48 Z2236 48),Z3905,(R u57 Z1229 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z1344 u155 155),(R u48 Z2331 48),(R Z3931 u120 120)⟩,⟨Z421,Z1485,Z2656,Z4009⟩,⟨(R u70 Z673 70),(R (R Z1610 u64 64) u160 160),(R u57 Z3015 57),Z4081⟩,⟨Z1022,(R u48 Z2016 48),Z3317,Z1022⟩⟩,⟨⟨Z163,Z1383,Z2372,Z3950⟩,⟨Z469,Z1513,(R Z2779 u50 50),(R Z4027 u117 117)⟩,⟨(R u71 Z726 71),Z1639,(R Z3104 u122 122),Z4101⟩,⟨(R u7 Z1126 7),(R Z2141 u170 170),Z3386,(R u7 Z1126 7)⟩⟩,⟨⟨(R u70 Z279 70),Z1405,Z2401,(R Z3972 u120 120)⟩,⟨Z532,Z1534,Z2865,Z4045⟩,⟨(R u1 Z795 1),Z1758,(R Z3183 u190 190),Z4121⟩,⟨Z1178,(R u48 Z2224 48),Z3641,Z1178⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1421,(R u114 (R u113 Z2571 113) 114),Z3989⟩,⟨Z599,Z1564,(R (R u57 (R Z2929 u49 49) 57) u185 185),Z4063⟩,⟨Z951,(R u6 Z1924 6),(R Z3237 u191 191),(R (R Z4154 u115 115) u120 120)⟩,⟨(R u57 Z1235 57),(R u48 Z2241 48),Z3910,(R u57 Z1235 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z1371 u89 89) u123 123),Z2339,Z3935⟩,⟨Z437,Z1490,Z2666,Z4013⟩,⟨(R u70 Z679 70),Z1615,(R (R Z3075 u64 64) u188 188),Z4087⟩,⟨(R (R (R Z1056 u69 69) u81 81) u117 117),(R u48 Z2028 48),Z3327,(R (R (R Z1056 u69 69) u81 81) u117 117)⟩⟩,⟨⟨(R u6 Z255 6),Z1387,(R Z2378 u112 112),(R Z3955 u100 100)⟩,⟨Z484,Z1518,Z2806,Z4031⟩,⟨(R u71 Z732 71),Z1698,(R u57 Z3112 57),(R (R Z4107 u100 100) u115 115)⟩,⟨(R u71 Z1142 71),Z2161,Z3424,(R u71 Z1142 71)⟩⟩,⟨⟨(R u7 Z287 7),Z1409,(R (R Z2433 u107 107) u112 112),Z3976⟩,⟨(R Z553 u140 140),Z1538,(R (R Z2884 u64 64) u184 184),Z4049⟩,⟨Z882,Z1803,Z3200,(R (R Z4127 u107 107) u117 117)⟩,⟨Z1200,(R u48 Z2228 48),Z3866,Z1200⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z1450 u157 157),(R u114 Z2586 114),Z3993⟩,⟨Z618,Z1570,(R u57 Z2952 57),(R Z4067 u107 107)⟩,⟨(R Z976 u148 148),(R u70 Z1941 70),(R (R Z3258 u123 123) u125 125),(R (R Z4158 u117 117) u120 120)⟩,⟨(R Z1293 u154 154),(R (R (R Z2271 u100 100) u107 107) u112 112),(R Z3915 u100 100),(R Z1293 u154 154)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1375,(R u48 Z2343 48),Z3942⟩,⟨Z450,Z1496,Z2753,Z4017⟩,⟨(R u7 Z704 7),Z1623,Z3095,Z4091⟩,⟨(R u70 Z1095 70),(R u57 Z2074 57),Z3372,(R u70 Z1095 70)⟩⟩,⟨⟨(R u70 Z271 70),Z1391,(R u48 Z2383 48),(R Z3959 u107 107)⟩,⟨Z496,Z1523,Z2812,Z4035⟩,⟨Z751,(R u114 Z1736 114),(R u57 Z3122 57),(R Z4111 u100 100)⟩,⟨(R u71 Z1150 71),(R (R Z2168 u105 105) u122 122),Z3446,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 Z303 71),Z1413,(R (R (R u48 Z2456 48) u64 64) u176 176),Z3980⟩,⟨Z568,Z1543,(R u57 Z2917 57),(R Z4053 u107 107)⟩,⟨Z898,(R Z1824 u164 164),(R (R Z3207 u122 122) u125 125),(R Z4131 u107 107)⟩,⟨(R u57 Z1220 57),Z2232,Z3901,(R u57 Z1220 57)⟩⟩,⟨⟨(R u1 Z373 1),Z1462,(R (R Z2618 u49 49) u179 179),Z3997⟩,⟨(R Z628 u69 69),Z1576,(R u57 Z3001 57),(R Z4073 u120 120)⟩,⟨Z998,Z1958,(R (R Z3263 u123 123) u125 125),(R Z4162 u120 120)⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z2299 u173 173),(R Z3919 u107 107),(R (R Z1317 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1322,(R (R Z2328 u105 105) u125 125),(R Z3928 u115 115)⟩,⟨(R u65 Z399 65),(R (R Z1480 u89 89) u125 125),Z2653,(R Z4006 u117 117)⟩,⟨(R u70 Z667 70),Z1585,(R u57 Z3012 57),(R Z4078 u100 100)⟩,⟨Z1004,(R u71 Z1999 71),(R (R Z3314 u112 112) u120 120),Z4167⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1380,Z2362,Z3947⟩,⟨Z463,Z1510,Z2762,(R Z4022 u107 107)⟩,⟨(R u71 Z720 71),Z1636,(R (R Z3100 u122 122) u123 123),(R Z4098 u120 120)⟩,⟨(R u70 Z1103 70),(R Z2138 u170 170),Z3382,(R u70 Z1103 70)⟩⟩,⟨⟨(R u70 Z276 70),Z1402,(R u48 Z2390 48),(R Z3968 u115 115)⟩,⟨(R Z525 u107 107),Z1530,Z2820,(R Z4042 u115 115)⟩,⟨Z771,Z1751,(R (R Z3180 u64 64) u190 190),(R Z4118 u117 117)⟩,⟨Z1158,(R Z2194 u171 171),Z3519,Z1158⟩⟩,⟨⟨(R u71 Z312 71),Z1418,(R (R (R u48 Z2461 48) u64 64) u176 176),Z3985⟩,⟨Z580,Z1552,(R u57 Z2924 57),Z4060⟩,⟨Z929,(R (R (R Z1901 u69 69) u97 97) u117 117),(R (R Z3234 u64 64) u191 191),Z4138⟩,⟨(R u57 Z1231 57),Z2237,Z3906,(R u57 Z1231 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1345 u155 155),(R u48 Z2332 48),(R Z3932 u120 120)⟩,⟨Z424,Z1486,Z2657,Z4010⟩,⟨(R u70 Z674 70),(R (R Z1612 u64 64) u160 160),Z3052,(R Z4084 u115 115)⟩,⟨(R Z1027 u5 5),(R u48 Z2019 48),Z3318,(R Z1027 u5 5)⟩⟩,⟨⟨Z164,Z1384,Z2374,Z3952⟩,⟨Z474,Z1514,(R u114 Z2796 114),(R Z4028 u120 120)⟩,⟨(R u71 Z727 71),(R u1 Z1644 1),(R u57 Z3106 57),(R Z4102 u100 100)⟩,⟨(R u7 Z1129 7),(R Z2143 u170 170),Z3413,(R u7 Z1129 7)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1406,Z2422,Z3973⟩,⟨Z534,Z1535,(R (R Z2880 u64 64) u184 184),Z4046⟩,⟨Z845,Z1760,(R (R Z3184 u64 64) u190 190),Z4122⟩,⟨Z1181,Z2225,Z3817,Z1181⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1422,(R u114 (R u113 Z2573 113) 114),Z3990⟩,⟨(R Z602 u5 5),Z1566,(R u57 Z2947 57),Z4064⟩,⟨Z954,(R u6 Z1925 6),Z3245,(R Z4155 u115 115)⟩,⟨Z1269,(R u48 Z2242 48),Z3912,Z1269⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z1372 u89 89) u123 123),(R u48 Z2340 48),Z3936⟩,⟨Z440,Z1491,Z2667,Z4014⟩,⟨(R u7 Z691 7),Z1616,(R Z3076 u188 188),Z4088⟩,⟨(R u70 Z1089 70),(R u57 Z2067 57),Z3351,(R u70 Z1089 70)⟩⟩,⟨⟨(R u6 Z256 6),Z1388,(R Z2379 u112 112),(R Z3956 u100 100)⟩,⟨Z490,Z1519,Z2807,Z4032⟩,⟨Z739,Z1704,(R u57 Z3116 57),(R (R Z4108 u100 100) u117 117)⟩,⟨(R u71 Z1144 71),(R (R Z2164 u105 105) u122 122),Z3425,(R u71 Z1144 71)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1410,(R u48 Z2436 48),Z3977⟩,⟨Z557,Z1539,(R (R Z2885 u64 64) u184 184),Z4050⟩,⟨(R u114 Z884 114),Z1804,Z3204,(R (R Z4128 u107 107) u120 120)⟩,⟨(R Z1212 u120 120),(R u48 Z2229 48),Z3868,(R Z1212 u120 120)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1451 u157 157),(R (R u114 Z2593 114) u122 122),Z3994⟩,⟨Z622,Z1571,(R u57 Z2953 57),Z4068⟩,⟨(R Z977 u148 148),(R u70 Z1949 70),(R (R Z3259 u123 123) u125 125),(R Z4159 u117 117)⟩,⟨(R Z1294 u154 154),(R (R (R Z2274 u100 100) u107 107) u112 112),(R Z3916 u100 100),(R Z1294 u154 154)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1376,(R u48 Z2345 48),Z3943⟩,⟨Z451,Z1499,Z2755,Z4018⟩,⟨(R u7 Z706 7),Z1626,Z3096,(R Z4092 u107 107)⟩,⟨(R u70 Z1097 70),(R u57 Z2076 57),Z3373,(R u70 Z1097 70)⟩⟩,⟨⟨(R u70 Z272 70),Z1392,(R u48 Z2385 48),(R Z3960 u107 107)⟩,⟨Z500,Z1525,Z2813,(R Z4036 u100 100)⟩,⟨(R u48 Z752 48),(R (R Z1741 u97 97) u100 100),(R u57 Z3123 57),(R Z4112 u100 100)⟩,⟨(R u71 Z1152 71),Z2179,Z3469,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 Z308 71),Z1414,(R (R u48 Z2457 48) u176 176),Z3981⟩,⟨Z574,Z1544,(R u57 Z2918 57),Z4054⟩,⟨Z902,(R Z1825 u164 164),(R (R Z3209 u122 122) u125 125),(R Z4134 u115 115)⟩,⟨(R u57 Z1223 57),Z2233,Z3902,(R u57 Z1223 57)⟩⟩,⟨⟨(R u1 Z377 1),(R (R Z1476 u89 89) u125 125),(R Z2619 u179 179),Z3998⟩,⟨(R u6 Z644 6),Z1578,(R u57 Z3002 57),Z4074⟩,⟨Z999,(R u7 Z1967 7),Z3291,(R Z4163 u120 120)⟩,⟨(R (R Z1318 u89 89) u122 122),Z2306,(R Z3920 u107 107),(R (R Z1318 u89 89) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477597 ok2477597)
