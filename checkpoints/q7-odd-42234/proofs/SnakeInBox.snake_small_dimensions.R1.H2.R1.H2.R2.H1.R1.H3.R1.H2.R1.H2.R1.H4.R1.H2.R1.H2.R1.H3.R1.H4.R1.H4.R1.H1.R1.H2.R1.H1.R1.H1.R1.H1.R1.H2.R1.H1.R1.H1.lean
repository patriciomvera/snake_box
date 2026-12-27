import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2458783 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1153060608667254972) (lf 155653) (lf 155653)) (node (lf 88858040197222780681601030) (lf 14228168788) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 13624729795) (lf 139103053766869)) (node (node (lf 385055) (lf 3211543) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 12215001142) (lf 7449468971) (lf 7449468971)) (lf 1477224663142137864) (lf 141302345490641)) (node (node (lf 84023517546408279781031942) (lf 3457347) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 119858847760436) (lf 105015642742935) (lf 105015642742935)) (lf 14027448523) (lf 136904835915977)) (node (node (lf 86441664369572614550798358) (lf 3506535) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100905971885) (lf 123159664394326) (lf 139100905971885) (lf 139100905971885)) (lf 122610110881943) (lf 16040960233))) (node (node (node (lf 873787397950718084) (lf 17249067201) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920724715757726105608) (lf 16912523388) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 117111478853827) (lf 53332690034775)) (node (node (lf 270353) (lf 3211553) (lf 270353) (lf 270353)) (node (lf 1369121227842879504) (lf 15302008932) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 58829979639883) (lf 6778806307)) (node (node (lf 1269787) (lf 3539273) (lf 1269787) (lf 1269787)) (node (lf 66524279021593) (lf 126456051843126) (lf 66524279021593) (lf 66524279021593)) (lf 114912858317001) (lf 13355938164705535279146)) (node (node (lf 10625756950164884652048) (lf 3359091) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691372719) (lf 128657893703776) (lf 106115691372719) (lf 106115691372719)) (lf 136903762026697) (lf 1153052362330144944))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 837765199746654370) (lf 12483354682) (lf 837765199746654370) (lf 837765199746654370)) (lf 56629748359235) (lf 140202833862815)) (node (node (lf 10134659219) (lf 3162411) (lf 10134659219) (lf 10134659219)) (node (lf 33538661834789) (lf 13422362648) (lf 33538661834789) (lf 33538661834789)) (lf 1679437) (lf 1603340847750348836)) (node (node (lf 981886983818403986) (lf 3490133) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 32439015923739) (lf 17047175226) (lf 32439015923739) (lf 32439015923739)) (lf 6107586627) (lf 16980484331)) (node (node (lf 11476967587) (lf 3375485) (lf 11476967587) (lf 11476967587)) (node (lf 106115691421857) (lf 138555109113976) (lf 106115691421857) (lf 106115691421857)) (lf 12765570287955625001034) (lf 141303956185273))) (node (node (node (lf 1286289) (lf 3244301) (lf 1286289) (lf 1286289)) (node (lf 12684992683) (lf 15436144742) (lf 12684992683) (lf 12684992683)) (lf 118211393151171) (lf 70925010313297)) (node (node (lf 117110136283283) (lf 3408183) (lf 117110136283283) (lf 117110136283283)) (node (lf 101167217803412) (lf 14227767336) (lf 101167217803412) (lf 101167217803412)) (lf 15906513101) (lf 13208364209366475784230)) (node (node (lf 14832378013) (lf 3375457) (lf 14832378013) (lf 14832378013)) (node (lf 68723570810925) (lf 125357748158536) (lf 68723570810925) (lf 68723570810925)) (lf 121510330671253) (lf 1648378493627121710)) (node (node (lf 99517413499043) (lf 1187973) (lf 99517413499043) (lf 99517413499043)) (lf 9445602264933595480224) (lf 51133398294557) (lf 1925339)))) (node (node (node (node (lf 548883) (lf 17114718431) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 14630821978) (lf 127005875298467) (lf 127005875298467)) (lf 55530236715075) (lf 123709890928797)) (node (node (lf 1302673) (lf 3408153) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 1573009) (lf 11879702699) (lf 11879702699)) (lf 119311039013063) (lf 141302345474265)) (node (node (lf 118209782210711) (lf 3227973) (lf 118209782210711) (lf 118209782210711)) (node (lf 855785096552431766) (lf 128654940913716) (lf 855785096552431766) (lf 855785096552431766)) (lf 13893198023) (lf 16712016073)) (node (node (lf 14966595743) (lf 3441003) (lf 14966595743) (lf 14966595743)) (node (lf 9298023808194401697948) (lf 136353804124246) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 122060287959190) (lf 17248936169))) (node (node (node (lf 303109) (lf 141304224751809) (lf 303109) (lf 303109)) (node (lf 32438613270563) (lf 1187847) (lf 32438613270563) (lf 32438613270563)) (lf 125908377182403) (lf 53332690001951)) (node (node (lf 1319057) (lf 3522851) (lf 1319057) (lf 1319057)) (node (lf 12953460909) (lf 15704662122) (lf 12953460909) (lf 12953460909)) (lf 113813212455107) (lf 7181459523)) (node (node (lf 10404224882845128286226) (lf 3359055) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 136902151184565) (lf 17047142454) (lf 136902151184565) (lf 136902151184565)) (lf 123709085556937) (lf 1071986469458493610)) (node (node (lf 123708011454621) (lf 3506547) (lf 123708011454621) (lf 123708011454621)) (node (lf 140200686117023) (lf 126459138850916) (lf 140200686117023) (lf 140200686117023)) (lf 1117012018962530504) (lf 1153051262549885104))) (node (node (node (lf 40134926082057) (lf 3326211) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944579064422562) (lf 13422878792) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687883331) (lf 140202699579599)) (node (node (lf 1220629) (lf 3178801) (lf 1220629) (lf 1220629)) (node (lf 93089501971846011145191444) (lf 15033171992) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 5436448837) (lf 130307497435301)) (node (node (lf 6241361947) (lf 3424599) (lf 6241361947) (lf 6241361947)) (node (lf 11584825526706189451290) (lf 14631305306) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 51132995625029) (lf 130307900350637)) (node (node (lf 24741763391523) (lf 3473789) (lf 24741763391523) (lf 24741763391523)) (lf 141300197744825) (lf 12765570287405265141786) (lf 140754200363192))) (node (node (node (lf 1417349) (lf 3162383) (lf 1417349) (lf 1417349)) (node (lf 15906250925) (lf 16644104312) (lf 15906250925) (lf 15906250925)) (lf 7896134315035445444742) (lf 12987084341976450695248)) (node (node (lf 1237015) (lf 3522871) (lf 1237015) (lf 1237015)) (node (lf 34638441930775) (lf 15301640232) (lf 34638441930775) (lf 34638441930775)) (lf 8707854109071898132676) (lf 131407143297191)) (node (node (lf 8117414157133615939732) (lf 3514795) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557187765) (lf 138551887888456) (lf 106115557187765) (lf 106115557187765)) (lf 120960574849172) (lf 16040943823)) (node (node (lf 810742502000967812) (lf 1089576) (lf 810742502000967812) (lf 810742502000967812)) (lf 4765294659) (lf 68725987057749) (lf 2072701)))) (node (node (node (node (lf 1335429) (lf 1153061708313116862) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 15301910628) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 46734412161093) (lf 139103053717661)) (node (node (lf 1433735) (lf 3522841) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 14228267092) (lf 11745452199) (lf 11745452199)) (lf 8560262142083443769540) (lf 8302034753247350751392)) (node (node (lf 963870386419851398) (lf 3227975) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 31339772813337) (lf 102266795671606) (lf 31339772813337) (lf 31339772813337)) (lf 16040845519) (lf 61030211084331)) (node (node (lf 12819095703) (lf 3309933) (lf 12819095703) (lf 12819095703)) (node (lf 34638576148527) (lf 125358956118106) (lf 34638576148527) (lf 34638576148527)) (lf 123709622509781) (lf 17248919785))) (node (node (node (lf 1351813) (lf 17249018081) (lf 1351813) (lf 1351813)) (node (lf 58827831894059) (lf 1105944) (lf 58827831894059) (lf 58827831894059)) (lf 125908377247941) (lf 123710025195735)) (node (node (lf 1543675923) (lf 3227943) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 16912621692) (lf 3557187619) (lf 3557187619)) (lf 129206375243971) (lf 59930162520133)) (node (node (lf 120407194837147) (lf 3211601) (lf 120407194837147) (lf 120407194837147)) (node (lf 136352328261812) (lf 117660227125306) (lf 136352328261812) (lf 136352328261812)) (lf 8265082710607389065360) (lf 59930565189677)) (node (node (lf 2617548835) (lf 3408249) (lf 2617548835) (lf 2617548835)) (node (lf 140200551833759) (lf 17047519332) (lf 140200551833759) (lf 140200551833759)) (lf 52233044189267) (lf 203416228479026))) (node (node (node (lf 79174032212100) (lf 3482023) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288703013) (lf 14362402902) (lf 3288703013) (lf 3288703013)) (lf 98531217821732469624815622) (lf 9371954918371161194654)) (node (node (lf 29139004497941) (lf 3309873) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363464594523139899412) (lf 16643981336) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315497029) (lf 129757741613220)) (node (node (lf 6241361941) (lf 3359067) (lf 6241361941) (lf 6241361941)) (node (lf 12819325083) (lf 15705047146) (lf 12819325083) (lf 12819325083)) (lf 1531274456545771588) (lf 16980484301)) (node (node (lf 29140078370853) (lf 3211649) (lf 29140078370853) (lf 29140078370853)) (lf 106115557171361) (lf 999920078253801626) (lf 1153058409375531192))) (node (node (node (lf 1679533) (lf 3293455) (lf 1679533) (lf 1679533)) (node (lf 8707709976289488486564) (lf 2080903) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1646665) (lf 12987084341976450596896)) (node (node (lf 30238650343447) (lf 3522875) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307581975) (lf 16912449576) (lf 34638307581975) (lf 34638307581975)) (lf 7449747535) (lf 127558852591782)) (node (node (lf 4228128799) (lf 3424613) (lf 4228128799) (lf 4228128799)) (node (lf 103916399665325) (lf 123159530176596) (lf 103916399665325) (lf 103916399665325)) (lf 52232641372183) (lf 16040911023)) (node (node (lf 25841275035683) (lf 12214902838) (lf 25841275035683) (lf 25841275035683)) (lf 5033746499) (lf 68725718556749) (lf 68726792364093)))) (node (node (node (node (lf 1597575) (lf 17249067257) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 15704563818) (lf 31338833174537) (lf 31338833174537)) (lf 97926090784102505085681668) (lf 9298167940976811278492)) (node (node (lf 1695919) (lf 3277083) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 14630920282) (lf 16040452263) (lf 16040452263)) (lf 8560262142083443769480) (lf 9445746396616225063072)) (node (node (lf 10330428900450345598996) (lf 3408201) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279136281) (lf 117659958689846) (lf 66524279136281) (lf 66524279136281)) (lf 53331750412361) (lf 61030076801067)) (node (node (lf 1318945) (lf 3285391) (lf 1318945) (lf 1318945)) (node (lf 106115691405495) (lf 138553095848026) (lf 106115691405495) (lf 106115691405495)) (lf 136904298930391) (lf 15906513073))) (node (node (node (lf 188423) (lf 9482770506747171569856) (lf 188423) (lf 188423)) (node (lf 96218878664867) (lf 12080701492) (lf 96218878664867) (lf 96218878664867)) (lf 8412670172895966150788) (lf 123710025162959)) (node (node (lf 1812127763) (lf 3424553) (lf 1812127763) (lf 1812127763)) (node (lf 3691405331) (lf 12080021528) (lf 3691405331) (lf 3691405331)) (lf 1053955576194228418) (lf 1603340847750594628)) (node (node (lf 102815008776339) (lf 3375445) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638710399003) (lf 126456320278586) (lf 34638710399003) (lf 34638710399003)) (lf 5704933395) (lf 68726792429613)) (node (node (lf 2886000675) (lf 3506553) (lf 2886000675) (lf 2886000675)) (node (lf 9371810785588751483038) (lf 17047535718) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 52232909905995) (lf 206716776947768))) (node (node (node (lf 237573) (lf 3178761) (lf 237573) (lf 237573)) (node (lf 7315234853) (lf 15033491552) (lf 7315234853) (lf 7315234853)) (lf 127007083520195) (lf 1843297)) (node (node (lf 83417800140907063963435012) (lf 3473717) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973625493) (lf 12214255656) (lf 101716973625493) (lf 101716973625493)) (lf 14832738507) (lf 1612349146651181126)) (node (node (lf 12684861595) (lf 3539291) (lf 12684861595) (lf 12684861595)) (node (lf 33539064504349) (lf 116561655005256) (lf 33539064504349) (lf 33539064504349)) (lf 1531274456545656852) (lf 9298226494919463764140)) (node (node (lf 88253503491431971867082756) (lf 1106053) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115288670369) (lf 68725987057755) (lf 2072763))) (node (node (node (lf 647185) (lf 3178773) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 1187880) (lf 4228259887) (lf 4228259887)) (lf 1477224663142154308) (lf 141302345490653)) (node (node (lf 47832446984211) (lf 3277119) (lf 47832446984211) (lf 47832446984211)) (node (lf 11437260579666835849238) (lf 12886376500) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6375989319) (lf 136904835916005)) (node (node (lf 6375596059) (lf 3359079) (lf 6375596059) (lf 6375596059)) (node (lf 106115557138589) (lf 136353669906516) (lf 106115557138589) (lf 106115557138589)) (lf 1540278906820018198) (lf 131407411994831)) (node (node (lf 56628003282983) (lf 1572997) (lf 56628003282983) (lf 56628003282983)) (lf 6644392003) (lf 123709890977997) (lf 14020102025498287898684))))) (node (node (node (node (node (lf 286725) (lf 17249067247) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 14362001413) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 111063963566275) (lf 121510733455517)) (node (node (lf 647199) (lf 3227927) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 12482723857) (lf 4228243495) (lf 4228243495)) (lf 114912455614661) (lf 123710025113761)) (node (node (lf 100615985488019) (lf 3490115) (lf 100615985488019) (lf 100615985488019)) (node (lf 104465954168998) (lf 123157382692916) (lf 104465954168998) (lf 104465954168998)) (lf 14027448519) (lf 16712016101)) (node (node (lf 10805829787) (lf 3539303) (lf 10805829787) (lf 10805829787)) (node (lf 139100905971869) (lf 125358687682646) (lf 139100905971869) (lf 139100905971869)) (lf 119311441649815) (lf 17248936173))) (node (node (node (lf 1089541) (lf 141304358772929) (lf 1089541) (lf 1089541)) (node (lf 10920724719606218145800) (lf 2080773) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 125907571876035) (lf 53332690034767)) (node (node (lf 401425) (lf 3277089) (lf 401425) (lf 401425)) (node (lf 106114751783085) (lf 15435874321) (lf 106114751783085) (lf 106114751783085)) (lf 58829979607107) (lf 7181492323)) (node (node (lf 50031738724379) (lf 3162443) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288719541) (lf 128655075131446) (lf 106115288719541) (lf 106115288719541)) (lf 14027448525) (lf 13355929156955920744490)) (node (node (lf 106113677910173) (lf 3391859) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691372703) (lf 136354475212896) (lf 106115691372703) (lf 106115691372703)) (lf 136904298930377) (lf 1071986469257216176))) (node (node (node (lf 1368199) (lf 3227907) (lf 1368199) (lf 1368199)) (node (lf 1053937981860438178) (lf 1572871) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 47834058006599) (lf 122610245099727)) (node (node (lf 10403094675) (lf 3195179) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834773) (lf 14227767320) (lf 33538661834773) (lf 33538661834773)) (lf 5436448843) (lf 130307766132933)) (node (node (lf 1286173) (lf 3539285) (lf 1286173) (lf 1286173)) (node (lf 11584834534455804051498) (lf 13423345736) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6107586579) (lf 15906726093)) (node (node (lf 11476983971) (lf 3391869) (lf 11476983971) (lf 11476983971)) (node (lf 141300197744829) (lf 17047683192) (lf 141300197744829) (lf 141300197744829)) (lf 12765570287955625000986) (lf 141303956054201))) (node (node (node (lf 1417361) (lf 3260685) (lf 1417361) (lf 1417361)) (node (lf 15906218155) (lf 15704342535) (lf 15906218155) (lf 15906218155)) (lf 127007486173379) (lf 53332555735073)) (node (node (lf 117110136348821) (lf 3424567) (lf 117110136348821) (lf 117110136348821)) (node (lf 103366241058964) (lf 14362001448) (lf 103366241058964) (lf 103366241058964)) (lf 14832738501) (lf 131407277777095)) (node (node (lf 12684861589) (lf 3408225) (lf 12684861589) (lf 12684861589)) (node (lf 68723570810909) (lf 126457259802696) (lf 68723570810909) (lf 68723570810909)) (lf 120960776315076) (lf 1648378493358686254)) (node (node (lf 125905692565667) (lf 196613) (lf 125905692565667) (lf 125905692565667)) (lf 9445602264933327044768) (lf 68725718605901) (lf 1925307)))) (node (node (node (node (lf 548899) (lf 17114718399) (lf 548899) (lf 548899)) (node (lf 127005875364007) (lf 15033171973) (lf 127005875364007) (lf 127005875364007)) (lf 46734412128323) (lf 139103322218701)) (node (node (lf 1433745) (lf 3424537) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 13422362641) (lf 11879702695) (lf 11879702695)) (lf 119311039013061) (lf 123709890961569)) (node (node (lf 819742003734659206) (lf 3342661) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104465886920854) (lf 136351522422836) (lf 104465886920854) (lf 104465886920854)) (lf 16040714443) (lf 1117020816129425608)) (node (node (lf 10671579287) (lf 3457387) (lf 10671579287) (lf 10671579287)) (node (lf 9298023808194401632412) (lf 138552827412566) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 118761685827734) (lf 16040927441))) (node (node (node (lf 565253) (lf 17249050849) (lf 565253) (lf 565253)) (node (lf 58826892337187) (lf 1105937) (lf 58826892337187) (lf 58826892337187)) (lf 117111747322053) (lf 52232909938767)) (node (node (lf 1450129) (lf 3178789) (lf 1450129) (lf 1450129)) (node (lf 864788446912544912) (lf 16643981329) (lf 864788446912544912) (lf 864788446912544912)) (lf 120410416455883) (lf 7181459491)) (node (node (lf 10404368998033204142098) (lf 3457359) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105565532897460) (lf 12886425658) (lf 105565532897460) (lf 105565532897460)) (lf 14027432137) (lf 1941613)) (node (node (lf 864779649745649808) (lf 3539315) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 105015911309471) (lf 128658162139236) (lf 105015911309471) (lf 105015911309471)) (lf 1117015867454570696) (lf 811091))) (node (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 14227767303) (lf 1417261) (lf 1417261)) (lf 56630687948871) (lf 140202699579551)) (node (node (lf 29138736029715) (lf 3211569) (lf 29138736029715) (lf 29138736029715)) (node (lf 11363464596172608782372) (lf 15301640216) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241787981) (lf 129757943210180)) (node (node (lf 2214830101) (lf 3473751) (lf 2214830101) (lf 2214830101)) (node (lf 11584834533905444192282) (lf 15033958496) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 51132995624981) (lf 16980484325)) (node (node (lf 29139809902627) (lf 3506557) (lf 29139809902627) (lf 29139809902627)) (lf 106115691323553) (lf 14967087323) (lf 140754200232120))) (node (node (node (lf 1679493) (lf 3211535) (lf 1679493) (lf 1679493)) (node (lf 12684992677) (lf 16912449543) (lf 12684992677) (lf 12684992677)) (lf 8486430125394151096454) (lf 12986944728738600452128)) (node (node (lf 17044108140563) (lf 3359035) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339772698647) (lf 15435874344) (lf 31339772698647) (lf 31339772698647)) (lf 1695823) (lf 130857454854342)) (node (node (lf 1302559) (lf 3342691) (lf 1302559) (lf 1302559)) (node (lf 106115557187757) (lf 17047289928) (lf 106115557187757) (lf 106115557187757)) (lf 990910679573102740) (lf 16040943791)) (node (node (lf 1026915284114751620) (lf 12080021509) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 5033730115) (lf 53332555767837) (lf 70926889492573)))) (node (node (node (node (lf 1597573) (lf 2105473) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 15435874309) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 55530505183301) (lf 9298167940976811344076)) (node (node (lf 1695879) (lf 3162395) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 14362001425) (lf 12819226795) (lf 12819226795)) (lf 7969930299079227113608) (lf 9445746397716005191840)) (node (node (lf 18143619768341) (lf 3260743) (lf 18143619768341) (lf 18143619768341)) (node (lf 66524279136309) (lf 12886392886) (lf 66524279136309) (lf 66524279136309)) (lf 8781650092566125297862) (lf 59930565173323)) (node (node (lf 14966579351) (lf 3342701) (lf 14966579351) (lf 14966579351)) (node (lf 34638576148511) (lf 126458467762266) (lf 34638576148511) (lf 34638576148511)) (lf 119311441764553) (lf 15906709713))) (node (node (node (lf 1613957) (lf 17249018049) (lf 1613957) (lf 1613957)) (node (lf 58827831861283) (lf 327687) (lf 58827831861283) (lf 58827831861283)) (lf 7822338331541218279556) (lf 123710025195727)) (node (node (lf 1812111379) (lf 3260711) (lf 1812111379) (lf 1812111379)) (node (lf 3557187603) (lf 2080785) (lf 3557187603) (lf 3557187603)) (lf 129207314784459) (lf 59930162520101)) (node (node (lf 102814874558611) (lf 3244369) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 119859250413626) (lf 1531963) (lf 1531963)) (lf 5839167571) (lf 68726792478797)) (node (node (lf 2885984291) (lf 3424633) (lf 2885984291) (lf 2885984291)) (node (lf 7084410014100092207262) (lf 128658296356966) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 51133398278219) (lf 2039929))) (node (node (node (lf 237585) (lf 3514795) (lf 237585) (lf 237585)) (node (lf 4094042157) (lf 14630469639) (lf 4094042157) (lf 4094042157)) (lf 98531217821735768159698950) (lf 9371954918371161129118)) (node (node (lf 46731190542357) (lf 3375413) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363464596172608667668) (lf 16912449560) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315628109) (lf 1062977070777794724)) (node (node (lf 6241624093) (lf 3391835) (lf 6241624093) (lf 6241624093)) (node (lf 855787295844155546) (lf 16644571256) (lf 855787295844155546) (lf 855787295844155546)) (lf 1531274456545771540) (lf 16980484269)) (node (node (lf 55528357437477) (lf 57349) (lf 55528357437477) (lf 55528357437477)) (lf 141300197728441) (lf 1810525) (lf 2089213))) (node (node (node (lf 918828892453732484) (lf 3326223) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1433647) (lf 196625) (lf 1433647) (lf 1433647)) (lf 44535120453701) (lf 12987084341976316379168)) (node (node (lf 47830836387863) (lf 3277117) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437260579666835947558) (lf 2080808) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5302214727) (lf 1071984270166769830)) (node (node (lf 6375612447) (lf 3457381) (lf 6375612447) (lf 6375612447)) (node (lf 103916399665309) (lf 125358553464916) (lf 103916399665309) (lf 103916399665309)) (lf 1540282755446358086) (lf 17114718415)) (node (node (lf 30239321546787) (lf 12482723845) (lf 30239321546787) (lf 30239321546787)) (lf 5570617411) (lf 68725718556701) (lf 1711438235534458972)))) (node (node (node (node (lf 1335443) (lf 141304358969569) (lf 1335443) (lf 1335443)) (node (lf 89462576903014139050622984) (lf 16643981317) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 97926681079912863791333380) (lf 9298154428528259072156)) (node (node (lf 927837191354318982) (lf 3408159) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040583343) (lf 15033171985) (lf 16040583343) (lf 16040583343)) (lf 8560262142083443753096) (lf 6913040483)) (node (node (lf 10330428896601853558792) (lf 3424585) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339638497305) (lf 119858981978166) (lf 31339638497305) (lf 31339638497305)) (lf 53331750395977) (lf 58830516477995)) (node (node (lf 53328528793625) (lf 3309935) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115691405487) (lf 17047437402) (lf 106115691405487) (lf 106115691405487)) (lf 136903762043081) (lf 17248886993))) (node (node (node (lf 319495) (lf 3162371) (lf 319495) (lf 319495)) (node (lf 129204361732267) (lf 12214255623) (lf 129204361732267) (lf 129204361732267)) (lf 8412670172896167501956) (lf 140202833862871)) (node (node (lf 3422740499) (lf 3457321) (lf 3422740499) (lf 3422740499)) (node (lf 3959840803) (lf 12214255640) (lf 3959840803) (lf 3959840803)) (lf 1053962173398221003) (lf 1603340847750594596)) (node (node (lf 120407194820755) (lf 3391829) (lf 120407194820755) (lf 120407194820755)) (node (lf 33539064487979) (lf 128655343566906) (lf 33539064487979) (lf 33539064487979)) (lf 6107619411) (lf 13429720636300764741676)) (node (node (lf 3422871587) (lf 3539321) (lf 3422871587) (lf 3422871587)) (node (lf 9371806279240076607646) (lf 136355146301546) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 52232909905947) (lf 25233924152))) (node (node (node (lf 368645) (lf 3227913) (lf 368645) (lf 368645)) (node (lf 7315365933) (lf 15301640199) (lf 7315365933) (lf 7315365933)) (lf 118211393167559) (lf 53332690051153)) (node (node (lf 83418980732527781374738436) (lf 3506485) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103915996881045) (lf 12482723880) (lf 103915996881045) (lf 103915996881045)) (lf 15906480331) (lf 1612349146651181094)) (node (node (lf 14832345243) (lf 3277149) (lf 14832345243) (lf 14832345243)) (node (lf 68723570860085) (lf 117661166649416) (lf 68723570860085) (lf 68723570860085)) (lf 121510599237829) (lf 1957999)) (node (node (lf 88255274378863047984037892) (lf 139269) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7121298999747529801888) (lf 53332555816989) (lf 2089195))) (node (node (node (lf 253959) (lf 3227925) (lf 253959) (lf 253959)) (node (lf 7449485359) (lf 12080021521) (lf 7449485359) (lf 7449485359)) (lf 12101424440460528091144) (lf 123710025212065)) (node (node (lf 47832447049751) (lf 3309887) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091751) (lf 109963242962996) (lf 105015777091751) (lf 105015777091751)) (lf 7449731143) (lf 128108608659657)) (node (node (lf 4228112407) (lf 3408231) (lf 4228112407) (lf 4228112407)) (node (lf 139101174472885) (lf 138552693194836) (lf 139101174472885) (lf 139101174472885)) (lf 1540282755446259734) (lf 140203773452495)) (node (node (lf 56628540153895) (lf 13422362629) (lf 56628540153895) (lf 56628540153895)) (lf 97322144410151951708749891) (lf 139103322218715) (lf 1711436585126035516))))) (node (node (node (node (node (lf 548869) (lf 17249067231) (lf 548869) (lf 548869)) (node (lf 100617059360931) (lf 14362386518) (lf 100617059360931) (lf 100617059360931)) (lf 1613893) (lf 123709890928845)) (node (node (lf 647215) (lf 3277079) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 12483436602) (lf 7449468967) (lf 7449468967)) (lf 119310502125765) (lf 141302345490593)) (node (node (lf 118208171532435) (lf 3178821) (lf 118208171532435) (lf 118208171532435)) (node (lf 104465954168982) (lf 125356405981236) (lf 104465954168982) (lf 104465954168982)) (lf 14966989007) (lf 15638241481)) (node (node (lf 10805829783) (lf 3359083) (lf 10805829783) (lf 10805829783)) (node (lf 7084401006900703232156) (lf 126458199326806) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 122609976533143) (lf 16040960209))) (node (node (node (lf 73733) (lf 17249050873) (lf 73733) (lf 73733)) (node (lf 10920724719606218129416) (lf 2080901) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 117111747289283) (lf 53332690034719)) (node (node (lf 663569) (lf 3359011) (lf 663569) (lf 663569)) (node (lf 11879702701) (lf 15436226662) (lf 11879702701) (lf 11879702701)) (lf 12175328513094859710530) (lf 6913024067)) (node (node (lf 50031738740763) (lf 3260747) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614297269) (lf 136351656640566) (lf 136901614297269) (lf 136901614297269)) (lf 14027448521) (lf 13355938164155175485482)) (node (node (lf 123705863954589) (lf 3424627) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200686117047) (lf 138553498501216) (lf 140200686117047) (lf 140200686117047)) (lf 1008925627905638600) (lf 1153052362329948336))) (node (node (node (lf 1630343) (lf 3260675) (lf 1630343) (lf 1630343)) (node (lf 1053944579064430763) (lf 1572999) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630151028807) (lf 140202699612375)) (node (node (lf 10403111059) (lf 3260715) (lf 10403111059) (lf 10403111059)) (node (lf 29140480991253) (lf 14362001432) (lf 29140480991253) (lf 29140480991253)) (lf 5167996997) (lf 130307766132901)) (node (node (lf 2214830107) (lf 3359063) (lf 2214830107) (lf 2214830107)) (node (lf 11584834534455804051482) (lf 14228652116) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 102157552558725185994768402) (lf 15906726061)) (node (node (lf 93469629776035) (lf 3416479) (lf 93469629776035) (lf 93469629776035)) (node (lf 106115691389105) (lf 17047715964) (lf 106115691389105) (lf 106115691389105)) (lf 12765570287955624935450) (lf 136904835801273))) (node (node (node (lf 1679505) (lf 3293453) (lf 1679505) (lf 1679505)) (node (lf 11879686309) (lf 15704580202) (lf 11879686309) (lf 11879686309)) (lf 127008023044291) (lf 70925010313249)) (node (node (lf 810733704834072708) (lf 3473719) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 846777897163456660) (lf 14630469672) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480325) (lf 131407277777063)) (node (node (lf 14832345237) (lf 3440993) (lf 14832345237) (lf 14832345237)) (node (lf 11658617006051033448476) (lf 128656283091016) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 120960776315028) (lf 16040943847)) (node (node (lf 125906229436579) (lf 1089560) (lf 125906229436579) (lf 125906229436579)) (lf 9445602263833815416992) (lf 68725718605853) (lf 1794235)))) (node (node (node (node (lf 9518817198302440767492) (lf 17114587327) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 819750800901554310) (lf 15033475168) (lf 819750800901554310) (lf 819750800901554310)) (lf 55530505150531) (lf 139103322218653)) (node (node (lf 1695889) (lf 3473689) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 13422960712) (lf 12819243183) (lf 12819243183)) (lf 128107132035269) (lf 123709890896033)) (node (node (lf 963857191810515078) (lf 3162439) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1515577) (lf 138550545711156) (lf 1515577) (lf 1515577)) (lf 14966972615) (lf 1925227)) (node (node (lf 12819095707) (lf 3506539) (lf 12819095707) (lf 12819095707)) (node (lf 9298010295745849426076) (lf 17047404630) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 999917878962077846) (lf 16040927409))) (node (node (node (lf 1122437) (lf 17249050817) (lf 1122437) (lf 1122437)) (node (lf 58827831877675) (lf 1187975) (lf 58827831877675) (lf 58827831877675)) (lf 125907840344261) (lf 52232909938719)) (node (node (lf 1712273) (lf 3227941) (lf 1712273) (lf 1712273)) (node (lf 3691421747) (lf 16644186232) (lf 3691421747) (lf 3691421747)) (lf 129206509478091) (lf 106993846205060452603936802)) (node (node (lf 87421711769747) (lf 3490127) (lf 87421711769747) (lf 87421711769747)) (node (lf 136351858475188) (lf 109963645616186) (lf 136351858475188) (lf 136351858475188)) (lf 15101206733) (lf 68726792478821)) (node (node (lf 1008894837821505680) (lf 3252619) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 140200551866551) (lf 136354743648356) (lf 140200551866551) (lf 140200551866551)) (lf 1117015867454554312) (lf 811059))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288703019) (lf 14228185172) (lf 3288703019) (lf 3288703019)) (lf 98530627489893313900199942) (lf 9371954918371161194702)) (node (node (lf 46730922074131) (lf 3244337) (lf 46730922074131) (lf 46730922074131)) (node (lf 11363464596172608782356) (lf 15435874328) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315529805) (lf 129757943210148)) (node (node (lf 4093911069) (lf 3490135) (lf 4093911069) (lf 4093911069)) (node (lf 12819341499) (lf 15302393956) (lf 12819341499) (lf 12819341499)) (lf 46734814781461) (lf 15906676941)) (node (node (lf 55528088969251) (lf 3539325) (lf 55528088969251) (lf 55528088969251)) (lf 141300197744817) (lf 14832853147) (lf 136904768684216))) (node (node (node (lf 1417373) (lf 3244303) (lf 1417373) (lf 1417373)) (node (lf 15906218149) (lf 16912539772) (lf 15906218149) (lf 15906218149)) (lf 8486466154191170060422) (lf 12987084341976450695200)) (node (node (lf 30238247673875) (lf 3391803) (lf 30238247673875) (lf 30238247673875)) (node (lf 34638307680279) (lf 15704342568) (lf 34638307680279) (lf 34638307680279)) (lf 5436465227) (lf 130857454854310)) (node (node (lf 2214846491) (lf 3375461) (lf 2214846491) (lf 2214846491)) (node (lf 106115557187741) (lf 117661971955796) (lf 106115557187741) (lf 106115557187741)) (lf 1761367) (lf 17114718439)) (node (node (lf 1026919682161262724) (lf 12080685108) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 5570601027) (lf 68725987057741) (lf 70926889492541)))) (node (node (node (node (lf 1204359) (lf 70926889590881) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 15436128358) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55531042054213) (lf 8265136760400524181660)) (node (node (lf 1433759) (lf 3195163) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 14362484822) (lf 16040452267) (lf 16040452267)) (lf 8560226109437932765320) (lf 9445746397716005126304)) (node (node (lf 13745439023113) (lf 3342663) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772715033) (lf 109963377180726) (lf 31339772715033) (lf 31339772715033)) (lf 1712209) (lf 59930565173291)) (node (node (lf 14966841503) (lf 3162479) (lf 14966841503) (lf 14966841503)) (node (lf 1432179320012783646) (lf 128657491050586) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 136903762043093) (lf 15906709681))) (node (node (node (lf 1105927) (lf 141303956119745) (lf 1105927) (lf 1105927)) (node (lf 10994520702001000833058) (lf 1105960) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8412634141899923931268) (lf 140202833862875)) (node (node (lf 3422724115) (lf 3375401) (lf 3422724115) (lf 3422724115)) (node (lf 3959873587) (lf 2080913) (lf 3959873587) (lf 3959873587)) (lf 129206509461699) (lf 55531981545509)) (node (node (lf 120407060603027) (lf 3342673) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638710399027) (lf 123157785346106) (lf 34638710399027) (lf 34638710399027)) (lf 6107603027) (lf 68726792478765)) (node (node (lf 3422855203) (lf 3449251) (lf 3422855203) (lf 3422855203)) (node (lf 9371810785588751548590) (lf 136354877866086) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 51133398278171) (lf 25233981561))) (node (node (node (lf 368657) (lf 3547567) (lf 368657) (lf 368657)) (node (lf 7315267629) (lf 14630838362) (lf 7315267629) (lf 7315267629)) (lf 113812943986883) (lf 9371954918370892693662)) (node (node (lf 46732801155093) (lf 3391797) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447589) (lf 2080792) (lf 103916265447589) (lf 103916265447589)) (lf 14027432139) (lf 1892455)) (node (node (lf 10805813403) (lf 3440987) (lf 10805813403) (lf 10805813403)) (node (lf 1548349) (lf 16913006716) (lf 1548349) (lf 1548349)) (lf 1531270608053633044) (lf 139104127590605)) (node (node (lf 55528894308389) (lf 1105925) (lf 55528894308389) (lf 55528894308389)) (lf 106115557105825) (lf 53332555817045) (lf 2072811))) (node (node (node (lf 253969) (lf 3391763) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 1187864) (lf 3288719403) (lf 3288719403)) (lf 40136939708425) (lf 123710025212121)) (node (node (lf 47832447000599) (lf 3162431) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437260579666835947542) (lf 100067638165556) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6375989323) (lf 130857387475110)) (node (node (lf 2080595991) (lf 3506533) (lf 2080595991) (lf 2080595991)) (node (lf 139100906021045) (lf 126458065109076) (lf 139100906021045) (lf 139100906021045)) (lf 12617996332616565440534) (lf 17114718383)) (node (node (lf 56627600613411) (lf 12483338298) (lf 56627600613411) (lf 56627600613411)) (lf 6644359235) (lf 105180088500219139439820828) (lf 1711438235534458940)))) (node (node (node (node (lf 1597587) (lf 141304358969537) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218145828) (lf 16644087928) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 97926681115943859833552900) (lf 9298167940976408625308)) (node (node (lf 1187857) (lf 3440927) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 15033573472) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1663051) (lf 7181475939)) (node (node (lf 10330428900450345598984) (lf 3457353) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524279119913) (lf 123157516910646) (lf 66524279119913) (lf 66524279119913)) (lf 12396576851988690042896) (lf 13355938164705535475786)) (node (node (lf 53328528777241) (lf 3342703) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691405471) (lf 125359358771296) (lf 106115691405471) (lf 106115691405471)) (lf 123709622493385) (lf 15638077617))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (node (lf 129204227498147) (lf 12214919222) (lf 129204227498147) (lf 129204227498147)) (lf 1630279) (lf 123710025162911)) (node (node (lf 5570224147) (lf 3506473) (lf 5570224147) (lf 5570224147)) (node (lf 3959840787) (lf 12482723864) (lf 3959840787) (lf 3959840787)) (lf 1053962173263995074) (lf 1603336999258325028)) (node (node (lf 837756402579759250) (lf 3424597) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33539064487963) (lf 136351925076026) (lf 33539064487963) (lf 33539064487963)) (lf 5839151171) (lf 13429788191944845393964)) (node (node (lf 87650737709102135901454371) (lf 3187075) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 106115691421881) (lf 138554169589866) (lf 106115691421881) (lf 106115691421881)) (lf 52232909840411) (lf 206716776947768))) (node (node (node (lf 368669) (lf 3178765) (lf 368669) (lf 368669)) (node (lf 11879686315) (lf 15301927012) (lf 11879686315) (lf 11879686315)) (lf 127007486189767) (lf 70925010329681)) (node (node (lf 83418980840616371454885892) (lf 3522869) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103366442524836) (lf 1572904) (lf 103366442524836) (lf 103366442524836)) (lf 14027432133) (lf 1612345298024710182)) (node (node (lf 10805813397) (lf 3318163) (lf 10805813397) (lf 10805813397)) (node (lf 68723570860077) (lf 119860189937736) (lf 68723570860077) (lf 68723570860077)) (lf 121510599237781) (lf 61030076833871)) (node (node (lf 88255274414894044026257412) (lf 1187845) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 9445602264933595545776) (lf 51133398294605) (lf 2089179))) (node (node (node (lf 385031) (lf 3277077) (lf 385031) (lf 385031)) (node (lf 3154468903) (lf 12080783412) (lf 3154468903) (lf 3154468903)) (lf 1477220814650114056) (lf 123710025179345)) (node (node (lf 84022336846697872777953286) (lf 3350935) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091735) (lf 116560312827956) (lf 105015777091735) (lf 105015777091735)) (lf 7449862223) (lf 16712016103)) (node (node (lf 6375596055) (lf 3424615) (lf 6375596055) (lf 6375596055)) (node (lf 139101174472877) (lf 17047388244) (lf 139101174472877) (lf 139101174472877)) (lf 12617996332616565440534) (lf 140203773452463)) (node (node (lf 56628540137507) (lf 13422862408) (lf 56628540137507) (lf 56628540137507)) (lf 13356277955) (lf 123709890977949) (lf 16980484317))))) (node (node (node (node (node (lf 286739) (lf 17249067199) (lf 286739) (lf 286739)) (node (lf 127005338427555) (lf 14630469637) (lf 127005338427555) (lf 127005338427555)) (lf 46734143692867) (lf 139103322218709)) (node (node (lf 9961593105864873607174) (lf 3375385) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7449600047) (lf 1572881) (lf 7449600047) (lf 7449600047)) (lf 128106595147973) (lf 123709890961617)) (node (node (lf 118209782145171) (lf 3195205) (lf 118209782145171) (lf 118209782145171)) (node (lf 101167352037526) (lf 126455917625396) (lf 101167352037526) (lf 101167352037526)) (lf 16040730831) (lf 136904835899593)) (node (node (lf 12819112095) (lf 3391851) (lf 12819112095) (lf 12819112095)) (node (lf 9298023808194401697964) (lf 128657222615126) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 122060287959238) (lf 16040960177))) (node (node (node (lf 172037) (lf 141304224751841) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 139271) (lf 1400875) (lf 1400875)) (lf 125907840311491) (lf 53332690001999)) (node (node (lf 1187977) (lf 3457315) (lf 1187977) (lf 1187977)) (node (lf 12953460911) (lf 15704342545) (lf 12953460911) (lf 12953460911)) (lf 12175328519692063703115) (lf 6913024035)) (node (node (lf 50031738707987) (lf 3342667) (lf 50031738707987) (lf 50031738707987)) (node (lf 136902151184567) (lf 138550679928886) (lf 136902151184567) (lf 136902151184567)) (lf 15101206735) (lf 15906726059)) (node (node (lf 123708011454623) (lf 3473779) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200686117039) (lf 17047486560) (lf 140200686117039) (lf 140200686117039)) (lf 1117015867454570708) (lf 1153052362061512880))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 1053944578930204834) (lf 13422362631) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56630687899719) (lf 122610245099679)) (node (node (lf 84672462880915) (lf 3309867) (lf 84672462880915) (lf 84672462880915)) (node (lf 33538661720085) (lf 14630469656) (lf 33538661720085) (lf 33538661720085)) (lf 7315497035) (lf 128108474179749)) (node (node (lf 1946378261) (lf 3408215) (lf 1946378261) (lf 1946378261)) (node (lf 11584834534455803985946) (lf 14362869846) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1744981) (lf 130307900350669)) (node (node (lf 1351717) (lf 3441021) (lf 1351717) (lf 1351717)) (lf 106115691389089) (lf 12765561280206010400794) (lf 140754200363224))) (node (node (node (lf 1286277) (lf 3326221) (lf 1286277) (lf 1286277)) (node (lf 12685025453) (lf 16643981319) (lf 12685025453) (lf 12685025453)) (lf 127008023109831) (lf 70925010214945)) (node (node (lf 954848892909928580) (lf 3506487) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1499191) (lf 15033172008) (lf 1499191) (lf 1499191)) (lf 15906611405) (lf 128108608413863)) (node (node (lf 14832607389) (lf 3490145) (lf 14832607389) (lf 14832607389)) (node (lf 11658900734477227884572) (lf 136352864600136) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 118761551593620) (lf 17114718443)) (node (node (lf 125906229502117) (lf 327685) (lf 125906229502117) (lf 125906229502117)) (lf 1597507) (lf 53332555767885) (lf 1144052859522465978)))) (node (node (node (node (lf 1204357) (lf 140203773386943) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 15301640197) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 55531042021443) (lf 139103053717709)) (node (node (lf 1302663) (lf 3490073) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 14227767313) (lf 16040468655) (lf 16040468655)) (lf 128107668906181) (lf 9445746397716005191888)) (node (node (lf 963870385950048390) (lf 3211591) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339772813353) (lf 17047126068) (lf 31339772813353) (lf 31339772813353)) (lf 16040714439) (lf 61030211084363)) (node (node (lf 14966579355) (lf 3178861) (lf 14966579355) (lf 14966579355)) (node (lf 1564735) (lf 123159932829786) (lf 1564735) (lf 1564735)) (lf 122060220711062) (lf 16040730801))) (node (node (node (lf 1220741) (lf 141304224555201) (lf 1220741) (lf 1220741)) (node (lf 58827026554915) (lf 196615) (lf 58827026554915) (lf 58827026554915)) (lf 125908377215173) (lf 12913153249393756454942)) (node (node (lf 1204243) (lf 3162407) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 16912449553) (lf 3959857203) (lf 3959857203)) (lf 120410282221763) (lf 1876069)) (node (node (lf 102815008792731) (lf 3178833) (lf 102815008792731) (lf 102815008792731)) (node (lf 136352328261814) (lf 116560715481146) (lf 136352328261814) (lf 136352328261814)) (lf 15101206729) (lf 59930565189709)) (node (node (lf 1335331) (lf 3375481) (lf 1335331) (lf 1335331)) (node (lf 140200551833775) (lf 138553766936676) (lf 140200551833775) (lf 140200551833775)) (lf 1794139) (lf 679987))) (node (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315234859) (lf 14362001415) (lf 7315234859) (lf 7315234859)) (lf 98531217785703672605851654) (lf 8265145767599913156766)) (node (node (lf 46732801122323) (lf 3260721) (lf 46732801122323) (lf 46732801122323)) (node (lf 11363446580124630417428) (lf 15704342552) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241755205) (lf 127558718357668)) (node (node (lf 4093878293) (lf 3539287) (lf 4093878293) (lf 4093878293)) (node (lf 12819325099) (lf 15436611686) (lf 12819325099) (lf 12819325099)) (lf 51132995510293) (lf 15906676909)) (node (node (lf 55528894275619) (lf 3383707) (lf 55528894275619) (lf 55528894275619)) (lf 106115557171377) (lf 14967070875) (lf 1153058409375531192))) (node (node (node (lf 1679517) (lf 3260687) (lf 1679517) (lf 1679517)) (node (lf 15906349229) (lf 2080775) (lf 15906349229) (lf 15906349229)) (lf 8486466157489704943750) (lf 106390194929471084095471648)) (node (node (lf 47830433718291) (lf 3440955) (lf 47830433718291) (lf 47830433718291)) (node (lf 30239992635415) (lf 16643981352) (lf 30239992635415) (lf 30239992635415)) (lf 5436465223) (lf 1071984270166769830)) (node (node (lf 2214846487) (lf 3391845) (lf 2214846487) (lf 2214846487)) (node (lf 139101174472891) (lf 119860995244116) (lf 139101174472891) (lf 139101174472891)) (lf 47834326425623) (lf 16040911055)) (node (node (lf 1368103) (lf 12214255621) (lf 1368103) (lf 1368103)) (lf 6644342851) (lf 68725987057693) (lf 70926889361469)))) (node (node (node (node (lf 1335431) (lf 211114890559584) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 15704342533) (lf 22542605918217) (lf 22542605918217)) (lf 55531042086981) (lf 9298167940976811344028)) (node (node (lf 1695903) (lf 3244315) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 14630469649) (lf 12819226791) (lf 12819226791)) (lf 8560262138234951729288) (lf 9445746397715736690848)) (node (node (lf 31338296188951) (lf 3375433) (lf 31338296188951) (lf 31338296188951)) (node (lf 66524279136297) (lf 116560447045686) (lf 66524279136297) (lf 66524279136297)) (lf 53331750412365) (lf 59930564976683)) (node (node (lf 8191210140627843104918) (lf 3244399) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1432179319744348190) (lf 136354072559706) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 123709622509769) (lf 17248919761))) (node (node (node (lf 73735) (lf 17248821441) (lf 73735) (lf 73735)) (node (lf 10994736874783114616866) (lf 12080021511) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8412670170696942895236) (lf 123710025195679)) (node (node (lf 5570207763) (lf 3408169) (lf 5570207763) (lf 5570207763)) (node (lf 3691405347) (lf 327704) (lf 3691405347) (lf 3691405347)) (lf 981897982156300482) (lf 59930162274341)) (node (node (lf 120409073885339) (lf 3162451) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638710399019) (lf 125356808634426) (lf 34638710399019) (lf 34638710399019)) (lf 5704933443) (lf 68726792429645)) (node (node (lf 6644080675) (lf 3473785) (lf 6644080675) (lf 6644080675)) (node (lf 9371810785588751548574) (lf 138553901154406) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 51133398212635) (lf 206716776947768))) (node (node (node (lf 630801) (lf 3383707) (lf 630801) (lf 630801)) (node (lf 4094009381) (lf 15033171975) (lf 4094009381) (lf 4094009381)) (lf 118210990497987) (lf 9371950412022486253726)) (node (node (lf 46732801187861) (lf 3424565) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447573) (lf 12080021544) (lf 103916265447573) (lf 103916265447573)) (lf 13758980293) (lf 61029808365639)) (node (node (lf 10537361557) (lf 3490139) (lf 10537361557) (lf 10537361557)) (node (lf 33539064504365) (lf 2080960) (lf 33539064504365) (lf 33539064504365)) (lf 12544200348022960848916) (lf 139104127590573)) (node (node (lf 55528894341157) (lf 1089543) (lf 55528894341157) (lf 55528894341157)) (lf 141300197728433) (lf 53332555817037) (lf 2072795))) (node (node (node (lf 385041) (lf 3490067) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 327697) (lf 3288719399) (lf 3288719399)) (lf 44535120453641) (lf 123710025212113)) (node (node (lf 30238650327059) (lf 3244351) (lf 30238650327059) (lf 30238650327059)) (node (lf 11437233557518980268054) (lf 102266661453876) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7449731147) (lf 15638257893)) (node (node (lf 4228112411) (lf 3539301) (lf 4228112411) (lf 4228112411)) (node (lf 106115557138605) (lf 128657088397396) (lf 106115557138605) (lf 106115557138605)) (lf 1540282755446358038) (lf 140203773485287)) (node (node (lf 30239724216359) (lf 1572869) (lf 30239724216359) (lf 30239724216359)) (lf 5570650179) (lf 123709890978005) (lf 1711438235534327868)))) (node (node (node (node (lf 1597603) (lf 17249067233) (lf 1597603) (lf 1597603)) (node (lf 10920688686960707141640) (lf 16912449541) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 112713432342723) (lf 1826911)) (node (node (lf 139273) (lf 3178785) (lf 139273) (lf 139273)) (node (lf 1450033) (lf 15301640209) (lf 1450033) (lf 1450033)) (lf 58829979623499) (lf 6778806339)) (node (node (lf 10330428900450345582600) (lf 3490121) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524279119897) (lf 125356540198966) (lf 66524279119897) (lf 66524279119897)) (lf 12396644407632502292496) (lf 13355938164705535475754)) (node (node (lf 10625473221738958618640) (lf 3482023) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 140200686117051) (lf 126458870415456) (lf 140200686117051) (lf 140200686117051)) (lf 136904298930389) (lf 1153052362330144976))) (node (node (node (lf 1122439) (lf 3195139) (lf 1122439) (lf 1122439)) (node (lf 129204361715875) (lf 12482723847) (lf 129204361715875) (lf 129204361715875)) (lf 47833655337027) (lf 140202833862863)) (node (node (lf 82814444134824463330082835) (lf 3522857) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1482805) (lf 1572888) (lf 1482805) (lf 1482805)) (lf 1053962173398212802) (lf 13134568224772871192612)) (node (node (lf 981886983952629915) (lf 3473749) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33539064422427) (lf 138550948364346) (lf 33539064422427) (lf 33539064422427)) (lf 5839151123) (lf 15906726117)) (node (node (lf 11208532131) (lf 3219847) (lf 11208532131) (lf 11208532131)) (node (lf 106115691421873) (lf 17047568490) (lf 106115691421873) (lf 106115691421873)) (lf 50033349713947) (lf 141303956185305))) (node (node (node (lf 9887797121271134814212) (lf 3195149) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11611234469) (lf 15435874311) (lf 11611234469) (lf 11611234469)) (lf 127008023060679) (lf 70925010329633)) (node (node (lf 99516339626131) (lf 3359031) (lf 99516339626131) (lf 99516339626131)) (node (lf 103366442524820) (lf 13422362664) (lf 103366442524820) (lf 103366442524820)) (lf 14832771277) (lf 1612349146650951718)) (node (node (lf 12684894365) (lf 3342687) (lf 12684894365) (lf 12684894365)) (node (lf 68723570860061) (lf 123158724870216) (lf 68723570860061) (lf 68723570860061)) (lf 119311307415701) (lf 61030076833839)) (node (node (lf 88255274414894044227608580) (lf 1089553) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 9445602264933595545760) (lf 68725718605909) (lf 2089147))) (node (node (node (lf 647175) (lf 3162391) (lf 647175) (lf 647175)) (node (lf 4228243499) (lf 12214255633) (lf 4228243499) (lf 4228243499)) (lf 1477224663142154248) (lf 123710025179297)) (node (node (lf 84023517438318590189256710) (lf 3547567) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107859607) (lf 117659824472116) (lf 101717107859607) (lf 101717107859607)) (lf 100949364644900102929465414) (lf 15638257865)) (node (node (lf 6375858207) (lf 3457383) (lf 6375858207) (lf 6375858207)) (node (lf 139101174472861) (lf 119861129461846) (lf 139101174472861) (lf 139101174472861)) (lf 122610110881991) (lf 9372022478413690945710)) (node (node (lf 56628540203047) (lf 14227767301) (lf 56628540203047) (lf 56628540203047)) (lf 13624713411) (lf 121510733455565) (lf 16980353213))))))
set_option maxRecDepth 524288 in
private def p2458783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x325e64b89eb13ce32745098ca505e61eb43d789f7065200ac0148027004a088445b884d127625bc2aa86bd13fe283c2ca8ca78df21f32652c029004a322646f88571911328e01480250441328640e8c9f86521f2264ec02b0052009c0128221116a22dc42b884d11be25e449d82f30f5a1ebc36e8555087a27fc2ca858a9937166c3e34c99906627da64bc029004e0ab416782f317b2234a64ac84d12f5323e0018117191d324e19183049923164431d8588991f279c646c029004a322e0428220916722cc45d4c89916a0882643c6470b1d32164268c8393621ee246ec85511b9000e00189e699031f4c50f4c7f86fa01ca63ec9b1138a23541674c7b8aaa31e6429894098ef155463ac973133e24fa639c2cf18e32504637c96911b531b64e2893a98d72fdc46c4c698b3230ca633cc29135d319660487ba98c3205462cc5d90fed314e4db87bc987b111436c49138d361af2462c91d1167267c4db48b1935a22c2457c3270f91080e63087c8800707bc074800301ea27bc1018a1b118a0c1a228c7030f910b261a1823590ae23aa101c117005200941018277000603d408b817513b6274c6298235189a09dc0ba805b00b2276c000894518b604ac61e8892846b09dc4574003846a07bc08b817501d2016401480250002274c16489ef020221fc4408885107a210442388951166244c0948003143630d44f58c3111aa213445b8451044930c615789298052009c1674911864e1f2a228c1ef186a27ac157845318b2215c228838f0612231619389f688a70a7c0cc835506b627dc50f832710520f92228c29f033223ac1a1835513ee0c9c41983e484fb117c62740038052009400181f91862080e1128085925222ea002c42f0935000e50181ef005600a401280050006274c509820304fa021413b89fb08a6089423e886b11790b26501823503de045c0ba82ef05e207ec0fb8a131222114450d88c513f6016c4ed89d3187e0a7c0cc8029004e30b448b891910ae213447588d518ca0d0c16489f313d627dc419836906520f92632c29f033200a4013835513ee20cc1f28c6186520b3c4f54c578df21f1a228c0e902ea045c0f781f703f624445098a0304fa27ec2288c4993b6274c6294c43937211f4435c853123d114608b8c4284fb00ac014802710d6117c4d88c4f109a27fc49d896f0aaa1eac35e8c48846b07bc13e845118c207ec11a433f8b421f1a11ac9ef02ea08d419f8341022e03a462b4c63889615cc27e86d898c311440ba827d046a0cfc1a081ef022e03a463089ef18af00a40138025044a22dc45d884d10a223544db8c5698c307bc08b80f5122130e61948c3790661f22617c45f0de124465018a1313b600ac0148025000a274c11288bb117a214442989b7123e21ac4fd8c2d08fa021c229886d118726b4488486b918a3152228c17504fa08d419f834103de045c074805b00b2276c001800113a630e4095845113de30bc501853b186e316442b89451342316c043886b1082230c11b8c5f8d461ec262ec9fb088e11f262dc53b0c56112c2b94c598052009c46989af18af0b244f58c3518ab1eec50d4c3b864630ea61bc27d115f000c4e98203186e22ba617c27d0002274c2b68101186e21fa228c05902ea000413e8c39025607bc08b89db13a603d40fd8c2f14361144629c087186e21a2628c5350aa9313e2c9858a88a309f402d800308a208dc61b88c088a303d40fd829f03de045c0748c31107a24344fb845113f6310e616891d12532144379c9b70f7511462508a03142600144e9847108be114462186f31252313642b8c4b935e1eea624ca0f0df61bc2494c92909fe288c28a8821188f1bfc3b687a6988b208c2cb863b0d2d310e30f86230b1a165c5054c418f76301e60388d4985f280c5098235067e0d0402d89db13a623144fd8c2f187f021c61e8868985f016c4ed8029004e000c6168919109a235416489eb185e08dc4608c3d907a23241504c2d805600946164c2f89420a7c0cc805913b600ac01289f7065230bc46788471146068428c86230902245c48d8857109e25444b28c3d102619943e585c10b2a14d44ff4c3d865219a42ec8a23143e207461dc37b07c930e613e8893186f20f46184c35864a0c1a619c8310f8d1bce3ad86ff0de530c64648c2f80b6276c1504c2d88fa13bc24048c588be1c04378423580b601640018001025208d444c8999118930ae157835b059530a64e78978984f105435e4c258d361aea611c0e10ac93086218855f05c60de460fc37700e5307629a87b0983716542c44c19924626f44824c178d9e1b34272874f00e5305636786cd09ca10ca606c50f1819304e49d896f0aaa1af406481c705c5304634e872d0e39303e4e78984981b0a6c04d4c0b939e22d2604c96f180f27144d84c05959203545814c0385e61b6c600c8e517ff267c4bf4bfd83fa07fc5e8cbd100192fee064855297f3071c3684bf790a225ca5fac1d515cd2fce07a82f497e310542a84bef83f60bca5f6c94510ae24e25f0c00d03ae2f825f5c86b17d3017c5f3c84110bd2f9641d800c97c700345f0c05f107626f442e4bdf801a24bc4de883a97bb0bcc5edc9af17b3273c46f4bd78ea601ca5eac45f0b0d2f4e20a8b5e97a3021c41f89bf10d52f3e4358086979b1fcc5e5c84f138d2f264d089cf135d2f1e589831315f1) (q (ReplayFast.packedGroup 6 0x214442988d51176223c169811f06aa066418581ef13ce086c14f89d390420f8248fc4470db1080e5018003143603a4101831f123e27bc4fb8a2313a633244a0885311b630c466149d3990a235461889f307320c2c4f381ef1919247e0018a1b063e00a401382ad059e235446d884d10a626c44a0800314361ee40748cc91445080e10189ef13ee03a467689ea909721fc4de889e840703a40018a1b01e2247c5118c810632280c01380251932047c0cc884b14161eec64889ff0c7600ac0138025136226dc4268851127624744e9820291d714bc622484b863220543dc89b1136e2134428893b11d627fc4258a03142609f44fd89e7123a22ec0148025185a323411281f718913266444888f109a214c49d89b91a11274e2cb855913f6174c2c78695087a145423d491f93ee208451148eb8056009c658487386d20b72425c31913ce07ec6464453810e212c43942039922341a001c00313a603a410180f51a0227ba176c35b0689045e4bc89cf122d000e012802701d2080c07a89ef000627dc193889513e6342c08f811713d60c9c44a89f3055e00a40138025059e234c46a8857109a23ac45b8cef03de279c1848225071e114c1a24117840603d44f780e919320bb44fb83270f9200940148c93186a0e840f789e7044222f4429891f022d22fe29d86210b850bb64f7891113ed080e50180e9040632644e9830d0f9227dc37e89e7196a0c544f74203940603a464c88bf0b2a27fc2cc8a0b144627dc015802705da156449d8941109a214c46d8203195a27ba101cca30f92080c1948cdc994722dc01480251946336a66ec2ad13d50bb62f485d505da287a45fcc990052009c4fb8cfd122227ac4f782ad117e0bc466e46638cc6120245fc91113de33a467f48b987fa11aa446c74d00e5215642a88be910326d445c410198ee309a001c00301d2040407a89ef1102223450d4d1f805600a44894d1d885e1b2a446cd13111933c63a687a8911b27dc0138025023e2224446884d10a2235445d89e71a3a27ac6188cf09a3b0c8c0148025060e07bc1104bd78ea22f5a68dc3a51925345e5e588d69103040407a89ef000603a44408a2313ee0e9466889d29a232f2c49e4ca9888e317634d86dc93a734444f54117822e2754015802500461b54107801b037e0b74170837901ce168462e4881804a009c08f888d10a222ec44089eb1a1a222442688d5005227dc193889513e60cf4167489587320c12440c029004a30d40f78cda85d3340c45b4101800605d407480590002274c17482e7020222044208895025232a46898d169a33143c3d34d17804e009408f8889109a235461889eb13ee33b66768c929a2b117c3754d138642279a688c31b13cd34360148027004a047c1698c55111132a650d805902ea00044e982e905ce04044408841112a04a400180e91a1a0c344fb8ca91445343e14b809a9a1b009c012811f1a17222442688d5186227ac680ccd119da27da175c3250f950ba600189ef13ee0bac17482f11a01342666487b89a0300a40138025023e223442888bb19b533f619487ca98ab271446a42eb8006009c0128cfd1a020bac177811f1112223c426885311aa26e462a8ca3040700a401382029a0f27fc6288a070c621622680c0031a020c544f34d059232340e4e2896e9a03009c012811f110e215c46f82f3056a33c267fc029004a1f2c19489eb13ce0ab411082f317b222d267ec8130006009c0128a23103a286c18c87b9023e33ee4dc8cf992d2223a67bc7090f8d33d6215856299e7213c4d94893937a224a674c7c719471bf450981fb13cd0bb63eb8a06822f1bf4509400382ea03a408b800305da03d44fb89ef19d233b46514cef8052009466d4cc58952100a651c9f713de33146518a1a998b27bc4fb8cc519de33c64f987df144533be50f8a0b102a1ee44d8884d11aa00a46158c9313d533a64fb89ef033201644ed80010cb2068444f883d112604a46748ced874a288a66eccdd059d33a64fb89ef0052009c6748a1b064e20d466883df13d60d5466e82d299c727dc4f78029004a0e5c13c8c9313d630ac46a884d116e338a02dc9f700b6276c014802519261f6c4f58a1706b630ac15788d311aa279c42b884d11d622dc1a1821b04620a82674c9f719d227ba675c37b06460f7a674c029004e324c4f582af18820b3a673c84d19cb26c43dd4ce38436279a66ec029004a337446a4ce197fe1b7266fc02b004e334a66ec84d116e336e11089e699b326dc5ff86da99af1c0c3e34cd5886201ca669c5330aa933461928304999f214445d4ccd8f62234c4e789a0992f10942b14c8f8eae01ca176cc97071e280c0748c8f13ee0bb44f78ca3864e0c12176c9f70006045c1768ca3144532c62f48558994700a401380250fba281c4f38ca3196227aa651c81d19460ca43e588b70b2a21344ff893b18a1332e0e0824299931f745038c5113fe32445058cc7902a3202647cc8f143533163e98a2299871f7c4f94cc18fee32fe4d88cbd938a270a65dc599196f20d43e34c979406323c50d8003022e03a464b8cb713dd32e62ca87cc996f32b45114cb5864e27540118c3519260a5c107801b037e0b7417083790786039c659c5950f9532c61678caf91aa213445b8220995b27dc655c32719530e941824c518056009c6284ca58b2a1f1a64ec6fd0f8d) (ReplayFast.packedGroup 6 0xe3c4e98ab4908329e40ea8a7d038e0b7453c89c315520d54420885d15621cb43fd485d83aa35da420c35514f2075453e8d53155a270c2e98d75107b1abc55480ad015602a4032806315621d646d58813102a2a745448ab50d2a0f8c40787a49077354c5568d9b14f2075453e81cd03a625bc49d81c71552367c41d82dd14ea0c8442f483b955224ec53c81d3039a075453e8d531b3625bc5568a911b32367c34e8533038e28a44ee809d00c227841868841156229d46c88da705c6304c073840f015e003441d883d10ba017c2f08da89b2336646c88553081e36326d3caa9127625bc53c81d3039a075453e8d53155a366c6cf830d10bf21046ba8ab090831eec4dc8853111e26bc42b894515223664299869d1452277404e872d0d72103c53a8d8d0aa617cc02f885d10be20f4420883b114200340778577023205cc0d04d9f8ada19642d34d9b952a366c6a98aad14f207340e981d5138625bc0e38aa90d3a367c5488da715621cb46ae8a8d0b2e2a742f488150fe5369e0e3896f138629e40ea81d3039a354c54a8d9b1b3e2a4453a8a7d12762aa434e806113c2369c06482d701ce02bc6d98a9d0b2e2a346ae84150e5636442e98db5905620026d9cd991452277404e8db3081e003441d883d10ba017c2f585530a6a36a26d9cd910baa36a63eb8a989b4f29e40ea8a7d038e369a6cfca75152a29e45568a7d0b222a746d4832f1b3e20546d94dad8fa62ac26cfc591153a164c5468049155236b4171855f1b3e36ce6d18ab09b6320b44004d9f8d3a1cb43f986b9099e10246cf4daf8ba610142b44dad86aa0dec5588dab8e5a1fd26d4ca7d06462a226d3cd7505c536960fd86dc9b471f4c55a4da195120c8c5404d9f861a28a44ee809d102a1ef43f989b90ba617bc429856900be223c064885d023620f441d8a89001a0c8c0768a809b3729e46a98aad03aa29f44e1896f038e2aa434e8d9b15621cb46cf8591153a20543fa835505b9367e54882dd1aba0d5454687fb0b2e17a454e4d9d8a6e14e45f14d9b94f2075453e81c71aea0b726ccc69d0e5e105c35c4d918d3a1ae42ac85510e5e36626a9c96f15521a746a98d909b3314dc6c64d978dfa20943e44d95823a364e46f89cf110d364635c8d8b8e561cb46c54d8f81920b826a8c0ad015635426a9ca7903aa29f40e681d3134624ec0e38aa90d3a28a44ee809d00c227846c38a951aa62a342d085a315222a7453a8417081e14cc6c685530bd6017c42e883d1076003405780e705c20c9454082b90f61363651489dd013a03340698be29aa7361c35b8a7903aa29f40e681d31386268c0e38415082610245488d531ae30ca45444d538b3e2a7454a86af00ca018c6b8853b1aa62a643eb87589ae32aa434e8d709aa728a44ee809d0a7e003441d883d10ba017c6a98d8b9b162ac26a9c0ab015217bc3f987fb1026354a6b8c089145a0b84070810d0f622a2455a88731a3635c26c5c0ad0156023404588250f521e943e986fd0efd362615a87b09b0f166c2ca8a8d082a2a426c2c57908ea046a41fc9bf107d2fae5f580869b0710f42bc4d8181ea15e26bfc82d151135f607a82f69af70ab417a4d7990422a226bbca7d1aeb0dec5444d73815602a41898d43151135c654082b5150935be06882cc99a703546694d6d90ba017a6b5c30d0f7535a630f86949acf0c7c3dc4bcd9a921fda4e9c0ab0152274a4d9cbcd136535961cf83e09ac714cc6b0c0d50aa5357e1908a789abb105435c4d5b93621ed26acc8371511355e63b86b897cb20f45f24d55888e15ca6a1cd431501354e1aa83e5151135366a689b89aa31cac3d44d4f8156344a6a6cc790aa5352e1868d49938e351e42789b30f7135165408ab51a870e941f14d4181aa0b3269fc4151a7b1ae463a85509a7708b411985c30b82048c09384a3093e2f8a69ccc6b0d75248e4de892287130ffc26b8438870f0e2403683869a6f06fc17f82e099e314b46784c7f86fe31fa69ac4e109ba1b2a699c771040e1bb2642c467190934c627380730c1a1d62697c1310ba134b627184329a57119469486eb0b1e1dc43b78109013534a600f84650dd61bc43b8820c9a4f2e742cc8b829a4b138c21c4d238ee21e9a690c0a9015a2a5454e85990d2d344e0318065015a1d643d44d0d8636342e024811e9a132e342ca8b7c9a0f0ab41578b111a031f7c5944cff8fa62f0a677c5890912163a4c2c18503220f822dcc7fb1382215c4c289a10e3a16e43d84ced86f60b7a674c45d0dd5338e3b686ea99bf1db43cf4cdd8c721a3a629c6ff0dd922ee11088bb10a2314a66dcc090f6933262978498998f1ea4147879e923b267c48e4c858ede1baa46acc8511a9330e0148027055a31f663e87b8996b1cac3654cb1887a1bd2656c76d0dd9328e50b872d141d326663689b0991b214c4dc4c8183de1bb2624c42f0acd30b618687ca93f7337c50149e783de0c1a4a4c85712f21b72467c00313c5211e4da89488437273c4a2420390661f2a02dcc2912d9016602d8a128007000c50d8d1300b1016e68f8a0e80b3080c07a8003143603cc0748a23190227bc4fb8a23074a324c4f5821b0f72331c02c89db13ce34340d0889f114620f442388f5119e27bc4fb8a23074a1f7c18589f303de338c02d49e786b6330a10dc3a5192627ac0148027004a26c44db89b9109a))) (q (q (ReplayFast.packedGroup 6 0x237e55a8d530d1219142ce8a8d14ea37a454487bb136e26bc4cf89cf12fe237c6bb88110eb61db46f68d9a9aef0e3c1d2839f150235dc54249b393661ed26fec0f51bf7111c2bc4df9997e1ed26fbc6f70d9530ee18c831f15122a0461d8a7c9beb350c5444de99aa61a245448d4314e937963b683a51021354e03080651b4618626a5c53b0c423682654c75b0f492f6e62688de92e72f6c3dc496792d2259a42bc0e905e9214629d8da0909f1cac366484d903a02ac05483a5064e0f8a3fcc3550fed193e1ad87f68c8b37a46bc88510c9e37a43228a950ba62a2455880ad015602a44b98a81109e352c1f183e5101e0d543d387a50e561fe44e089c310ae21344bc89b10f6a2ab437e87030e122a945508a79151a07ec6544d4b815602a41868329155a29d46a580f50fee1ee41aa89af07c2215c1c7839f11be354c542484f956202b405580a900c6018453e8df5101e0e7c3d387a5150a0e34395835b07ca1fec4e38d4b109e2ab44b887c51bca29e26fac0ab0152018c0308df3928a0f826f5caa90ece1e924b9c0ab0152018c03083a51be60f8a4a2c7df071921463278ab11bd2191454a89730c3e02ac054806300c2204c4288aad102a2a2454e85f7153225146f58a81074a37ce1f087df06460e326f5c53b1bd537c615a8def8fbe2a126f5c30d191a37aa6f6c76d0ece2a943518aa89bd7368453a4d918dfe1c14552869b1541251605580a9101a0f8a428cde90c8a25cc046808910a2167c4a2464f8c8a25cc04680890c02181c32748519bd21914046808910a225163ee864e90a3204c4b987c70c8a2a5430f85f7153214ec6c88a8105d629f453c86fd0e121c0c5528a8d1542111c34d8573128a252c42b885112da25fc4b78de49b2314ec37e87090e0629e45528a8d154207ec223869b0dba25fc428894b1b2215f2605c7b10442302c4d04de98c8a25cc04680890caa17dc32b46458c8a2ad26f3c69b1b49379605680ab0f8e1bf43d28703154a1cac6de8aa09bc71a8c36c4de1887a25ba6edc0c91bb5377e08d80e90b15377607082e29bb710142b34dbd83aa3092322c0650c8a018431d87d30c3125ce03280611b7a25cc31d86450c2925ce032806112e6172c30a4dd98dfa1e9a6ebc72b0d7137562cd87cc9ba703541674dcb83f61b6a4b9cdbd1522174c33a86790c622a6429a8dcb155a1f1c64e8dd314fa1c0c53c8aa515421a6c0ea8709151a1054613897310a224fc2ab80d514e932560fd87b10db632544d148e3936a238a6e9ccfd151125f64da897c9ba307541658c6b184d372e5488dbd0c622a6429a8dcb14fa174c6e68a751b9f03546a687ba9b9b0c7c53a4dcb8cf2372c3ff87d9151202ac054808b011230ec1dd83e0987702ac0548c3a9b9736f403280610c3a18c430d4dc98e961b326e3c94d12d2239a6e2c947138a268a6e1c32514f937060fd8a789b7f14cc22384150ae62fb42a84dbd811a022403280610b96186c3e986569a8702ac054830d0632350a6ddc1d505a536e60ea89129b6f1b74202843d092536ce32787dd0ca936be19087ba9b53086c4d74da78192035416f8a7c9b4303d42bb4c8d929a32343dd483d907a0b326c5c6350d29344e299855092df1d6c36c483d8436234a35fca750192085c35786bf107a368c4b78aad1b16344a69cc5330aa5344e554869d042e34e454e8ab10d7625b44b88857109e25e44e387f30bd22a442d08595151a2a546898d9f90322ad2689c06500c61abc3ac8aa90d3a02b40558d130f4a1bf43ad8d9b923e2a926c5c0ab0152204c54483e50f8a344a4b7caa90d3a02ac0548d8b10262a2435d83e512de0c346734d8b95521a7466dccdb0d75361e60486ba97931ec45e487ba9aff082437a4d7584121bc26a8c69d0d7534e62cc8d9b152920f6554872d156235fc35f872b15521cb455887d3015a02ac046808b00ca01844f08d510f4a20043bf87d70aba1bfc37e86e30c2a039c2d486750182163a35fcaa9107a1cb45588d750d7e2ab41aa80c9042e29f418f8c4105a520f635f8aad06aa032410b8aa90d3a20f453e831f1a720b4a41ec35515521a7416b86bb12e2213c4e38d75107a2ac42e987fa8d7f032410b8aa90d3a367c54a85990b2a361c54e8a911b161afc4b98851127e15542ac85350bd22a643eb8ab09b17362c5544d9f86aa368c064821715521a74558872d1b362a746cf89c7109e25c435d4d9f8e5a1fec2ec8ab50fba2a626cdc5a30b3e2a345488533082a31dc35f4217842e2a2241dcd110ff5085e41d8aad042e0ca453c81d514f9085e41d8aad186e20ec5568a7903aa29f435780ab0152019403187bf07ca0f8c1bd87590dfa085a6c8c0f514e935de07a8d53856a0bd210bc83b155a1efc53c8217109a25ec554869d015a02ac046808b154a1e943ad877f0db60e940fd8a809a8b1fec5e5cbcb12e1304e19282dc9077085c42689b110762a22447c4470db9210619183e4907729e405580a90f761ed418683171026351210bcaa90d3a25bc4e18a7903aa29f441d8841042e0d5416b8a8906f62ac439686b91b5e1fea429c5d30ad1085e53a8a7903aa29f40e382e31aa62ab46cd8a7910820c343dd89b910a6223c4d7885711be075453e80c9042e03d46d049d388261ae242fc409087e11f242ec53d17c9085e186811b042e2a241918a8105f2) (ReplayFast.packedGroup 6 0x10e0218020807f00fc0104035806a008247ec9d50041024e049802080830104010405f91fa017a006c8fd0019021e4ae808690c72664431484993322122422c999108924964cc8924908726b442148ad935a22b2441c9ad110521ee4d6887a90b726b442d4545937a151247ac9bd11e923064de88c090ff26f443f48a7936a229a496c9c51a1d02fe4e280be925727144a948ed938a23b2452c9cf114921c64e7887091ff273c4a8487591fe21d2478c8ff11e1224647f8890913725a444d487792d221da433c96910cd240e4b48956920325a44a644ff933e13fa1fdc99f07f506f64cf81bc8f6326ac3d848a993521ec2453c9a50f6122964d087b0913b269c3d846ad92d61ab22a2c9370a8913fe49584fe913724b427f43fb92020fea43bc90307f506f645381bc90eb22a40de4871914a06f20c0c89b030121be44e8180817f21d405f486790ee02fa043c871010d218e437808680bf219c02f486190c2017a424c86300bd0036424800c908b2114006484390860032758c69d1c7930860198c2080b71a6c02d4d2b803234aa694c0191a512ff601d8bfc9b9f0c7c6e74e038032380a72cc69b1cb1398e0228e629d5f1bec7324d73861a35ca661c313198503fe01c80fe8543028c150419f8142067a0d0c0a10341036e01380da81bb009c06e41dd805207720ecc02903b1077e01481de83b700a40ed40fd807203f2100c03b0401113601e844c889f00f4227441b8056106a20cc02b08311076015841c809b0094026404b804a012a28fc0a50a3d1476052851c809f009402740d9804e0362756c7071ba93aae19488729c9b02b472648b9808a22e2696c0331a5934960198d2488df01142374469808a11a2236c04508d911ae022846a886f00cc21b4531815a14c2072c02f01c9039e01780e6855702ac15541ab815206aa028c03f00a106b605481ac981b0114606410b8082042a086c041021904460208110821f010408742138086084a106c043041910ce01984328423010c108421580860852107c043041d10e60198438886b00cc21a443b806610ea0f5c03103d507b601881ec83d300c40f44e73815239ca71ac4d71c693aa672a8e52871300cc1c44c5f8b521a3a4d1c9c51346317a283c7a10a0e1ea2753c81516e1262e4cf898a8923117c2cb84909387270c3dc4ea59a9236aa46bc9b511ad261e4e289869d4705541ef4ea18a061baa4e1c9c313613a7e29d8b6c9d3b14b434a4e9b8e861d14039486990d2021a736c4471cd93a6631f88109bc7111c6f14e978c3e204274ac47f09020fa420e4e938bde3a461b187f69d1f0a1c14282f29d1b03441b182cc9d171ebc17b486580be25744324e898a7615ca743c7ab0d713a162ec8b6e9d071e8427087a69d030ab407a831105ee371c2bd4e7f83520f8273ec69b16e520fe41f800c97cf017c5f388ca921326b44844e7b84f209dc17949bf81920b32483c931137e241a73cc43d0dd539de2ec87f2938727144e187f49ceb07f435386da9ce7060c0aa81ac9ce3319c3da4e6d9cda1b6225ac4b5080539be29d8b6e9cdb1eac2bc4e6b906e14bc3d34e69885a1b2a2b8c57105ed22363a7888c921b26f44864e6784120c2a732c45d0de10ede0c8819518350ed61db8095076938264e389650bde38243fb4e6387563032730c3530fc60a541214e5f8c22183c0394e5d8c1618340394e5b80de01c41c24e598f6e319c36e4e5785c20b740b180e69cab1f743f28b409ca72e6c728c7df1665305660a8e4f80661b3a726c4e10a6134fe34d8d3e9a7b14d469e4e4b938a14d4687c9a30f61300e3518c02928303544a08552983b010c6874941928230744b489a89c9300bc01985669c8f14d45f84e458b3633da721ca450135390615782ad162138fe2ca85649c7b105460e86b917ee269a26fc4df0f4938de0ea8e371b7938ee0c8858e9b8b1a6c34e8bb29b1336246e28da09c730ba41104869937a21a271bcc6b059538d61ff84b880b71b6402d86b89c671ec46e285729c6300bc0198568932b26f44ca4e2f855e0b2a716c55118ea1af2715c0e90af10eb61d6830a9c53271c3fd4e1f8e06387a713c8190f8d389639687f29c470d543fd4e218eca1baa002c5a1000924f64da893c9c3f367c3e34971936a25c270ec76d1569222e4da888a9c3720743e54e198fba2ad270bc833193938564198cfc84070c9c101491b936a246a709c59317a938466af8a749c1f381c55a4e0d9a921fca705c0ad01561cac3d287a90eca1bdc554872d1541215e1c788569c13053433648e991fe23a2703c7dd0ff93816074858e9c070074232810b0b1d37a62b986d9189b2ffc4a54979989a25e23fecda30c8a1ff403080651bd138060fd8049044137fe37c86ec9bd302b405486191ab21a5a002c7070009370629d8d54800b02b405380049aef370436d4d538f6a348664c855099cf1c1468e4c3b8e061ea246fc43d0b0d1ff654c864500c201942e98d530cb21a2446f8a951a4216442cb8aad1522186c5468a750a6a30ec6738aa10ffa35da637c94118de0b326cdc4050aa11ff605680ab011602343e987d50ffa1dfc37b87a89aef1d2c05680ab0f49339e20a85511277339c49d48df956a354c46f8aad00ca01842cf8d7691bf01840328ab511be35de3e9861a92ff1c143d442f185e21b7a436c86d010d)) (q (ReplayFast.packedGroup 6 0x10c43d48c7f0552397c4004f218d9e1b2c78fc26d03d13c7669a853087e30fc42b24f1b86ae07441654e958cd2175c74a4f19921a241278bc1131e2b165466b44ff8a8615040928bd087e3158c06486c3059a0d54400411387e213fc0898bc488e71c0c45741138d5e3b3c0898bc3174e288c5378af3171a2df45cd8473161d3c4e3dc85151dc726e44b3866882273b3c5d38b8d16fa2e6c58785d50a660abc38187d5177e3b8c351892d114a251c4b189390aee19b42a9811315a93b8e1578b8d16fa14cc5d385d514461f1c56a85a501aa11c469c8939043623fc45285730aee170435486ab01de3b8a788c20d003e06fc60a4f0981aa17542a944ff87e23c245e28ecf174e2bcc5c68b9b161e1c0c5ab853b115e3bbc59484ff17721a8c6c48ad489ff22bc594830f055e14ec5598a6f14461f1c2d08ad516d601246d08d8901ea252c4a786a90d562244474811d02360bd417b819b01960e440f788430dda1bc4436875b087a128428c84fe9e1f143c2344f0d8df21baa785c7030d993c261f88bc5161e3b3c5e18b8d173614ec1578af3063a1ee44d8892d135e086c2b9843d16ae3bbc3518bb91e163c2277ccef903a235b2784c74b0d9a1bac37881bf1e113c2e35186f717713c263a5876f0d9a1b2c0f4842f08620aa429887a89e0f1bdc3754f058ae639e637b8e789ab724b46ad484b8a0614c21f8cbb106660fc44254f03863a1ee2780c69d12590fc676783f117193bd613b88cb05410fc61f88b9a97cf2f9c15043f1974e2f14587853b055e3bd445288a9113a38cc4b6896111a62404481803d1de215dc4678a25156a2bcc0ea8eef1e02174c72f85c10cda170c69d824b09420fc424f816f0246049c5f4886110862f3c0f881bc9e03075456a831b1c5e0d544008eff8e561aea77ec0e906093bee0938be29df30abc2ed85d71ada0d5c1688e2f01620c6c06d4ef78dfa1f2277ac69d1ddd3bce38087c69de3029405086709ddf1f545df4ee99256170c77485c09ddb2e745c1862117212a6654c8019002a005c4a64473863a0abc29985d50f7226c44d789b918da24b410d89670ae611cc3344ed788360034485447387ea13bc2a98551019e11cc2648ed6924b0abc496484b924a1f4c5bd8b3f17322e945868b8b15e22ebc310884a9dd723fc6078d3b0e3d24964928b409dd315cc2bb8ee502ea24b409482b11086225a0a2c16f017205140944925924a2c3a773c73113793b9634d86a11dc524965be892517613b5e20d8905121a2f94353844e924b2e6c5798ecf171a212c5d349158faa2e82425c535055e1754492894712c615cc2bb86690cda13bc467816f1dae0c3c18d884b0b86255449e8915114d212e0b78123024e067c42580fc9daf0294277803d03aa14d4772869f0d42245449c894311fe23742e185c11c5e048c09384c31dad2456350869f0d3600f42a88d39082a033c48a4ee5814a075429a82af114e22a43d8895518f223742e185c11a7238bc09184c301aa0d5c628c19f1092228a492c5d50a6a0abc636892b125a31442a88d390b86170434d869f0d421a7420a841701ae035406781251dc615cc10d89610cd219b4276819f094a24944514ee3807a13cc48ac44f001a24522f3c5e71dc3105c2a84edf8fa62c3276ec7d317153b6e580862115fd3b665b88b6f0c422db276bc35717c53b5629d85769da71ee4768ced1062e0c7457a4ed195ae0c4c56c4ecf974e2e343108b9a9d9b0ad41794ecb974617645cb4ec98c92192c00c4ec781c60de416f4ec581ea15ea761cec315b20c8455d4ec386320c5c55b4ec196461cb458f4ebf864201241124ebd974e17645cd4ebb831206b275cc88d00e610c43684eb7840e1bd275ac6ff0dd53ace03580670c3238c2727c0450082162a6f3c50d08dd343e5d085d9172929b65368a71977e1cb45d84a6d977e29945d846bf8d7e2a82534cdc50e5a1ae2532c69d0d7129860188e4e94bb2ec45798bb91bce2ca2328c031005e0b82326c651012e193252cc193021929566e382f694a310ac2494a4d8842124a524c2b50d3a07cc0e6823305ee06f44724a45973a17645c84a41963e282457a4a3d958e03d458d4a398ace05942b14a35820e0c12518c94d0bb2269a4f0c01b13c128b6037813c9457011402186f4944324b436e856f8ade0bda4e2c1c1138928260ea8c2a93c303844ecc2e105be09ac0f549d58b421c043e649cf8b421c1c3e649c584be07a24dec1d3184900865028020936b28044de49ad93f226d24d5c9f1135926a651089aa934f28344d449a5943a269a4d0ca251349267e50c89a0933327f44cf496b93da26624b4c9e512d5257650a896892af28444ae495393d2255a4a8c9f512a5253650489508137278404d493793c2253201fc9df126d00b6016803e806b275c01a48fd804623f2028c02d00a1013604f804c8097027c025404f813e013a026c0370099012e01b804a809f00dc027409b93b2026a00cc0190135005e00b809a802b005404d402194a200824deca4d004126d65228020935b28f401049ab94da00824d4ca590041269e5348020934b29c401049a194ca00824cfca490041266651c802092d728c4010496994c200824aeca5d0041255e51a802092a72904010495194aa00824a6ca2d004124de515802081230244010408f811e0082022c0450041) (ReplayFast.packedGroup 6 0x196e5be8af31f622f0c2d7835b0c9e3a4c3fa85ed0cb6236446d8bf7199e247467c8fb70e6a3ee63f08bbe9f6f2df45598a6f14462fa456a86631a1216845b580491f663edc141827984f2088a7dbcbcf1f6b1464221847e9f6705ec0b8811c8c4f05fc3138bce8cc7174c2b285631f6603242028b6b0092198a7d9c563080a3e547798bb11b722ee232dc5d3156629bc51182af1c5e3c6c16681cb10ca03244638e3f0aca15a45c685a1080a2b545b580cb00923e4c29e843f1f6605dc1a4847b91de246c423847b0cb615ca0bbc1771f113ece13f82371f3e1c5c43b88a89f6335241ad864f1d261fd42e985ed11aa0d6c5be8d4d17620abc6a388ef156629bc5118e2f1e360b340e5886110ca032443d88c70ad2101421787b916d626c44db891d1f62036c7c9804908fa0fd41f9892c9f6302cc05b8349125a09fc7cf4faf8bea21244ad4fad91aa0b327d5c01712a53ea600b89a49e7f0abc1ad8f3e9987330c4f74f3f9d26271c4e088d7046a3cfa7d3ce931a2e3a32793c5ed1e4d3e96058853f0aed3e8e15487a89f4303242b24f9f8e2a08da7cec027004a000c08d4f9b83de0c2a7ccc48115153e5e46d8cf902353e5621785629f2738bc78d8f9183962f8a7c7c53f017215da7c6c4290ac53e2e6668a089f130abc78d82cd109202cc44c812a9f0f1f845dd4f8582262e9c5798f819f023e0e18d8ad49f0317a432789c711ae0abc1ad82cd01aa2b527bfc8931ad93df629c80cf0aa53dee5ff889c9ef31a6c6e84f7789f615ca3e7c7090f9d3dd618d8ad09edf21a47b78bce9ee71a745844f718dfe34527b7cd6d081620fa7b6c8db19f231e446c891d17ee035402484151eb6198e3318d0c9ed73c342328c149ed3070c1204f678a662e327b2cc6f1a713d8e452896d0d753d8618f8ab69ebf08242338f409ebb027c05182249eb710542a887ab184d3d6613d828504393d5e1f7892c9eab035455f440b8a6e102c2a84f53882a1b027a8c59b1de53d3e34e8b869e9b0c9c55d4f4b882a15627a4c7070f8d3d1e29985769e8b0abc1ac80d705993d0e0c483e09e83006400a80429e7f0b340a383449e7b01241114f1f8d9e1b2c0df8f1e9e7702cc0954f398e7e3cb279bc51b1e6b01242404f2d8dee1b326a6c1d511aa38ba276c1d50d81044e08987d71789130e6a88b768227044c587437f9a9a1ee20cfc5dd1dc1044e5d382af06fe044c5118a6f15662bcc5e28b7d173614d42ea84c317860c743dc89b1137231b462a892b125a259c6b085530aa23ccc06b80cf07de13b431287d5177e1aac4228be51146067c6b64cd78e961b42276c3ef0b8219a426284ed1ada248c5f286ab0949130e5be85d50a6a2bcc5598a6f14460abc7968bb115aa0c6c06a8c731ac2130c0e389430c3e224466b859b16d6012408d80e90e061b3c60a83fd0b1d130e2ea8535055e31cc6b081cb03a224e463688ff114a258c2e185c10cd2048c09383f909862f8a796c2af03aa3cb456a419f8992067a799c31d1e370abc78d454d859e1eac2a686bc9e63072c0e88d9c9e5f31c42ac4f2d863631ce06a8c731ac13cae37c86ce9e4714dc29c8be497e314d42ea8bf09e2f035455b437f86fe2e9a77cc54310851cf639e805f13253a565518a5f17d538060d683e09bb71c245b0467183aa29821bfc37f02262f145cd8b0f0ce2187c31186251dde0abc5d88af303aa1a746ed8bc30b2a1f2c2c3830d087a29844bd87cb1c02327452e4e01864e2d5a6edcbb10d3a0abc57981d5156629bc511831d0f6e26c44db8d0318aa298466786bb0596164c397873106b22b545b58d6d00923afc4348277044119c65878bc515e62ec43388bc31dde16543e38ddb0e122daa6edc5950f8e376c37e8bb89bb7075415787cb061a1a7453088b716ae0c9c5948e0115a929866818c550d7a376c1674671855e2ec457981d5156629bc5118547063a1edc4d889b71372340c62a8967059e0b2c777835506b20d5c34e88790d7624b435e872b0e5e150c40088611ada210c2e9887b121208cc334866d01b610640de8519033607c4434437f974e0dfc30f8f1702262f0c5118a6f15662bcc5e28b9b161e1f5418e86230c4a2efc5308e1317721edc4d88671136d2986579831d156629bc51187b9136226dc3388a61177121e635487578a8224b20cfc19f0ce519c65ff82af0d4624b42a1854107e21b6c3af886d108608cc0e581bc87e307e40fa8bd086ff3c5c0898bc3174e2bcc5e28b9b161e1f5418e82af177e3c8c5dc86a30f6e26c449685430a820dfc587831d0f6e26e44b389b118aa0abc55a8a250e961b340e382cb16ae0d5440085d31cbe19a415485150f510dfe5e18af3063a1edc4d88c55055e2ad4512837f085e164c2b383f10192397c167875717f10dfe5e18af317722dac5ab831d0f6e26e44b38cf9136e2ffc48e8ccf136231543518ab314de288c357854706fe1b6436d844503f207d44218be510da2b5443c8049033619c4686866d023a146c0688ef886ff2ad45598a6f144628943ad875f0eba0dfc56a49058a2a1e921bfc74b0d5e151c02486710a2a1e9414f82a91d7e397c0e3880106fe3ae2338c6711d2a066c43489049e471bdc7918a618dee2ad45308b569e53175c793c51b0cd13c960cc83e09e47384c13e8d150a22064c3294a6194c21d2c64286cb1e3a)))) (q (q (ReplayFast.packedGroup 6 0x65c08787df13ea0ad4007801300221f744a687db14321f4c4d488091006019c019806b006242a4500861b0d2a1a4c2cb89fd0eda1e144ae86d10d4628443968e3ca137004c008800f0fa61f744a6853b0a6a426c01050a98b223922853c7b7214b22944d7509b936a426c72450a386f60b8a850c30d0626427e32889eca13b0ca4170509b8b223aca84cc5350aa5425e0a9814f1a71425629a8dcea1270d6c4e15091997a422c3f9508f8a9e0b3a846c7651ee1422e636892d0d621542844c31d03aa1a74843cc650d7542163b786ec9b0f07546c387b6a10728042ef894ca0cf1dd483350818b3241fe41a8cfca0fb1bac83dc6f10ee20832654c69b03f63b3447088e51a06333c48e8bff0d72088c24086db0e560a7c28a8ca8a0f31a7c3508be49edb07547b682cea0ef1f4c5124ff5882a309c16787ab1fe936e60098011001e1bf44ae8db912a541d66378558a0e71a543df8690a0e3167c724506f915241b64808d80907b14cc06a883d1b4141ae2d18cf6a0d31a8c71950678ee6026a832c417081e2f8a831c8a513814186299905f9b422fb46b0505d8fae25326a8c5910ac91d260eb8d508e8f1d243a38072a0b707ec35282f701f2210a82cc06f00da1d6282bc579189b313436e5055888e012436e811708fd414e384849aa0a311242258bd0a09f0e041c18072a09b23a43d84f098a6a3c22825c73f0f3d412629980d5208f31bc2aa446f87fa11ba822c97111ae1aec821c7ad059541060c481aaa07f131420c4fef9fde1ae24d3ca9d002e00544d34be1839e2f8281ec3610e721fd281dc6a1056224b281cc325060540ce01e8be9206540de1ad85df18e30b346388552a06b062c085503389f205fc5e7428385ea0a0c17b50318a7a10fc2bc502f81960acc1664473906611ca66ac5650ace059c66a4c1f9d8e307a816c6c50d8e13a2815c42b1f4d40a600b80190081409e21986d29a9b0c746a650258eca1bb266ec52719b9408e3f08e350ba140862c5850d1171407e2cf8910a03b10142b1501b8f261a6280cc4051bed405e2188df69f33029404f8f9889871cac3a084c2a02b14b434c501393623c0a808c2a907c1403e29a85c2a01b0304072500b81923eb2804c2a90f49401e150821ca00b03546b38c07980e0b32801c1b703b5400629985771b521ee27cbc027004a233c4948f9713c53ffe41a89109ffb31e44544ffb8a662b827fcc48707fa10d27fbc3551c5d3fd663885549fe722840d04f49906a168c7a44ff18c7a18e47a04fef97ee22727f6c0370076296c7f5c1d504413fa606a8d0c9fcf02a40568e0f0d29323e3aa8c8e9fcb3d740ea8a9e8c8b3f9405480ad0c8a1a62433c535055e033c09388669fcb02a405686969fc7181c2b24fe1807a00e42bc4fdf90b201327eec2251fb7088413b82a09fb317242e08127024617745f146ad86aa0f7a006c00d0d593f5e14f83da97ab165c5ea4fd58db21eac2b94fd38dfa1f327e8c5ef1f9f0d7c3fb4fcd92ca38247938d6c9f97044c5874fc984f60a141114fc786422ae27e2c223044209441504fbd83f63b327d8c6a703ea1b6a0b6c3ff09ae10d2089c11302da3ef2337c83316ad05b65798b5702da20cc5e1465b8332259c337416d863a196c5d3831d1d7a17647d8816c9f87111c2bd4fc18a6a15427dfc6a910853ef65e28113105a2d5a7ddc43f1f093ede2178fa78b26158a7cfcd170c9d350618d8d409f13345c1664f858a7a15ca7c1c7e116a13e0645c85669e7f14cc2b94f3b8636211c78d8be89e6f1cfc3654f2b863a3d8275ec5e90cb5372637b8dc89adf176c6b74e8597761a745d64d6f8246170a6a3c04908f9273610586f4924f081418148ef82ae030c07248d58df63452423c2af06b235ba089c113161d198e39c89bc849f0c843dc417594fa005400c801712d5044e089817515e63e0c579866316fa3af432789c719e6211c46b8b9b14122ec43dc8bc3049e2b5446a8b290e0632944288b8c91ab11cc5ab46639f022e9a23dc5e91d09093e3818ca51d9d05de252892700be289c006417595e63e0c7c28b7d15e62acc5118ba70b5e0abc089835b02ee3cfc0b68bc308f6236446988db11ba2fdc48e823519f227341a283430c9e1fd412785ed109222640ba8ad50cc616845b58049023a046c0cd8f3a82eb05d405c812a88f72df40b68bc31e7e2acc5378a23055e0d6c7178f1b059a28240e58bb108f6271c4e088e3123608d41a2834301662b5479588651f123e4c5ab88c7010205d411b82f50d522ca445383270a7a34243e5447b86b60abc16680c91e7e2acc5378a230c9e1fd42e985ed1c7e15942b48b8d0b42101456a8b6b019601247c9853d087e11ec78d8865118e38bc0e582af068a0d0c7c4808102f23e7c719416d91aa05b432dcd490c9d05b61ad82af059a032478d8b7d1a9a2ec479f8ab31446174c2f68d470ad22184477842f10f60d143dc8b6b1f1202cc4dc817502da036c67c8049023905de7c28b7d15e62e9c2d782af02260d6c7d88bc30cb6271c4e088d7123608d471782cd14122ec456a8f2b1f4e0abc46b82cd15aa032c5798e2f03963c6c5598a6f144605dc4328f930692231c13f82370d52229c29e8f1517193cae06481c716fa3cdc68485a116d6012428d8f2b080a1202795c47f088e3cac5dc4f378ace10142178f3716d5) (q (ReplayFast.packedGroup 6 0x154c12d87f111e531de20a8c7708e943c62d187c6a1cb111c850c53b0c4215ca841c46b0b1d3fd6079862d1e8d392622384151a8d38c629784929b7301248784a1580d6004404a810921c928060198a11002600440078a090e5a42844a849fd82120c2a4fac2af21c1044e1b180d105a500be4fc90eb006628440098011001e00bc0898a2512a627a44d287b5136231543ef865113ea28244b549e98e12438a089c0130022003c83b89a881370a2c1f1402f80260044007802f134a43ac3de89b118aa026c3ef8a248137004400780130ca225ac8758033142227d451287d3135228244f4402f805e27f44fc90eb00d6004c008800f0ca225ac500809b136a38c450a8a19112a0c144fa83a502252866008800f021a025437e820e942b01ac0078303060e28161d1810c813728340198a110022003c009865112d610544a9809b142a25d463c85510baa17a45024a0180662844008800f002619444b589fd00d620d44b4901f1402105406a8a1912ea25dc63c88dd0aaa1ebc72482ce9433004c00780110ca225ac0358835203e280450ac033142210546dc447583aa3fd43d68c26805f27e40178c371439026e0198a110022003c009865112d61ebc7b689e4806306141f1402f93d200bc018908313fa43ac0198a110f7a26dc48e8ccf1362340c4fc80130022003c0ea90f70136309435d8a150d3a43e44cf409b806628440ea82bf13fa01ac0098011001e1cac87d8a190e5a26a44168475142a43f4182830303de082c10e829f0a0e0f8c0c2809aa1fb43f4035447580662844035847503de0c0c87ec3a5144943ee0078013002200cc50889fd00d643e44ae90fb060607bc23ace5908ea088287dc06b07320e841d183a513ea026c7e58769106e43ca87cc9fd0eca1bb40f782210092279287bc033142207540098011001e13b435e89130e561a7450a899f0eca3884376843d03de11e410e8515053e1e8a87ac4090d3e1af24f3c0e913cd43ce293879ea1e3110423e50ef8b3e206c3e550ed8a7618842bb50eb861a004c008800f0ca225ac4b4831b13d1438e40e87c8a18717a4689509f90521f2284ec8190f91420e17089ec99af14cc2bc42c781aa433a019c0130022003c86189a521c6335c4d489ad12a6427c86f896b00d628941d28815141a204c01980310f761b4436789b1136e26e439587950f021c1465e8ccf19f220444fe82c70fba427484187fa99af00cc0188cd6a1d306ac34b50e7852e083a871d0e3218628727cdc299041d0b1e1aa806b0026004400783e112d20664024811f023a0b1c0748f9b0441438e87189f8a1cb083c18550e38022003c00990df12d6254c84f803300621b44395874b1352270c1ad8a2521c31f7c4a850df80d600bc018832305c1427e186831d213d43760d3869080d701ac4fc50db9b8e15e286cc2b90a7224b2277c4ef0a3d435e2038be2a1ab03d47a34d69833235a21bac37505c5434e2e9868ea1a3177c3fb50cf8a6a177c2a950cd906232727c8c1d11f21432e6d48d54a19326bc10d89b7123a111c6aa84790c3e14543474d8581aa14cc82482cd11a6236c10d8cf91b09431e19587ca98df03546378d629edb03547b650c58b3216226c9c11b1b260bda861c03300621c0c36750c190661f3a7fac1d51fe942fe7c487f4a17b090c3b882910dd942ee1aa85d30fed42e637b86cea16f1cdc27684cf0fe542d60598128a1431f8c4cf50718f7236a42bc505d8026004400787d913513ace2e98dce91e703544ef80231b9e15540a984cf06cf0d9c42488f29c9307544f44e318b2a3922502d05d135127c634d8e3282831054824406b944a01ac4068140929b0b841de82e2828327c40098011001e050403587d320e22694850861f00d200bc01887df0fb61f744fa8247129a0ad471889ed05c20b8c1e789691d6618fc31d86410136281414e853b01ea36840f78a54a15b23a417b4eb3801e004400989a9141a3acc51890ad140138c63ef89f513e2004c008800f00d61f4c83889a5214226a485a8e31141942d63ef87d313ea003c008801313520d6c4f882b500d641c44d290a10c3e18ec502909d140220f44f250b3854e0f8284ec033005e15a433a8e48a0e3003c00880131352187c84e87df12d627d43ee82ad06b642dc859863b140a25a441e9071136942ce00780130022253484e896b216626a2035c14113e2004c008800f00d6426e3e989a880d700440078013213625ac85b90b5141a208440883a70752026c1cf89f5071e00440078013213625ac03587db0fba12f44a689e5055a42e48578a00a17300cc01785691c92164450286870a7603d428982f5087a41b683688e6a15f14d485750b58022003c009909b12d642d485bc30f13d142d632c87e9104220441cf89f50022003c009909b12d60ab43ee894d21673acc5008535206e03544f24e318cb220546a48e30a16303ec2bb4e31941a004c008800f1d7a193c4da85d31c61426e017803105c20b8c84d83bd10210d9642488f306c9426e017803105c20f4c1714141a13627c40098011001e1f4c3ef87dd135227d44a682b5028228347598a31140242b450e89e5213a25ac18890af81aa40da84ec02f00624272856c02f0062428440a90a91d7a26c44f68cbd21571fe417150a9902a1ee20a0c7dd00ce003c3ef81411012419c1d489f1034e) (ReplayFast.packedGroup 6 0x340c6368c250d7226f40e6840f082e36348678d391532174c6c5480f92be2ad440980ad0152381c6d18ab112be35c455a80ab0a8e204c3228fe70ada16a45448e6b0ece2aa405687a90e5637b43ad8533145202a404e808b01122774046861f0c6a44dc4078a9907c20d543fd89c11dd637ba6b8c95f102619147f38a751b462ac405680a91c1e168c34a8a8d156a187c29991371b862a046d0894718da15446b1841514fa2a8440987031ae21f226e1c8130a66369c5528dbf1aaa2a844a3870318da1f246b18dc29b4f02b4055876d1bb1257e55a8d5914ea257c6d38aad1bea1ee26d3cab51ab219147f3853314ea368c55880ad0152022c044808d1c1e168c34a8d8b151a187c89b8a991b4e251c6d091511501454e37c87c8a2a321345444da78a6631b465e85530aa243443f98405082a0d543958aa10d961f146d3495f9ab22ad44af861f015a02a4703ce070d29453e848841a92bf26bc10d89b118da2ad46ac8fe70a6629d405680a91b4215dc54080e9229e1a542e9895ea29f31b455a8a751fce368c558913712bf358c53e8d1b151118be229895f0c5d3dde27e8f76a29b0794171514b880a32d2688cd11219d3f9e6ac8fe7156945260e38220a28f1bdc3ea877ea28b105489f514385c2030472b5141815e24da89fc7b518121af289ecd791bd544ee39686baa273105454651378116022404685e90bbe2a7431a8a98a26b086c85051338c3e44c610d8d54a25f17a48964deb815a02ac395872d1bd544b620a86b922572fdc4e487f29acb02ac0548d64a2530c3c71b51279a06251a892c2af063638da7f3ca950c763f9a891c5df1b9d448649688e117e5447e4a38da0a23b1014365511b880a32d43f951198e561e8a88bc6bd0f5a0b3a665c49908de126a144c399064601b488a815702ba0d4c1ed87e30512332c16e511586460b7a2b7c7af0add444e18390e7060944460b28d2d221f0074073510b85c20b740b1910a86e30dc41b98072a21b0b8416e86cd0d9e058c272910b84de01ca7eacc2904363f5209bc36d026e05a2884c5950ac5441e273816700e53be62a08ef882ab17443f2818302aa04f2882c76f0c72144a881c5351791440640085690d920b8a87fc52f0b3a1a3a87ec5910b0d274e39b89d2a1f720cc87c83df034601ca87cc83321ef0aa41ee50eb9e4e19a43368519029a2faa86fca81002e005400c89aaa16f14bc41b86988d8300ac01486c0a0ef436415b8842a0cf017c4c9873aa0bb1acc821504f8322042a4b4ca75002e006400a896893e30ab44f8502982c603927decf8505e60bd40fd80f515993e165c28fbd1661307e2478d2c87d30fa47c2400f801e307a80fc00f209d3fc60078ff09fb7003c8144c8f801e323a3a3c00f0e8d33560078cd49ebf003c7af4f41801e3d0275cc00f1d7102460078090811f003c0474041801e0102049c00f0125010e00780429c9f003c7274045801e0112515c00f1455397e0078e5e911b003c4464e5d801e397274dc00f1d35395e0078e569a63003c6984bd7801e2f5a63fc00f18fd305e0078c1680e7003c0394d8b815a02a46c54f9f82b204f2779c24904e1379612f82409ad305741f04c7782c206b25f0c16501cd28960f582dc943b07ac1714a19882e103c5f0487798c61124253887684ab1a6c4fc89e51422095250ac52f0dfe125227cc57909f215da4f2cc25137a279212ac3f1179e087412a8be8942307e47ac86da941b15dc6b4811893f3074c4f2c1cd17c526960e782b1059d25ae07a8118801f003c51249458e1222ba007c7d3001d19462d18ef280d71dd4107406981aa019e3dd803399321552007c00f13f1008e299801381aa31da007c00f144900462d190c0801f01ac1d2800f0022004c4d480331422437c4b58945134a008c186895303aa1eec4d88c5518564382011c06b074a19442b68023102601a4033800f060a1f7c1c683df030a04324a2c6510ada008c409806b064e0c0c1828a19115d1946011881300d601a403380130022003c01089e5141a41dc4d48815143a26b45128327074a194450a81ad128a0f7a50ac06b07462806084830493cb279451249ed81aa11d24f2c0110026003c4d68023102601ac31d83a513ca2854833881093cb0044009800f135a008c409806b0c7637924efc835203d00be7cf8c2a80472794017806b004627b419189f893af012479a84ef08f9008e01189d7138e27e40198a1100d600bc87580130022003c19389a512a61ef44d88c551e6625443ec903d1351275e01790eb00d6004c008800f19e626b419387b7134923ce3c28694804743ac0098011001e00bc03589ad064e26940198a1112a61ef44db8ccf1362315468181d511e6277c011905d059e034406589d70f561aec35e84d107da2fa443088cb121210640248fdb1d7d275e87580130022003c017806b135a0c9c4d287bd1362275c496800f0022004c4d4803314221a743ea899e93af43ac0098011001e00bc0358327134a00cc50889530f7a26c462a8cbd1a0607544ef89d70046280435d86a10d3e42dc5f1505da1d6004c008800f005e01ac4d68327134a00cc50889530f7a26c462a8d0303aa1eb415786bb12a2280482e48f38066284401790eb00d6004c008800f01aa26b419389a512a607543de89b11a0631b462a82cf05a61eb43d782af0d76))) (q (q (ReplayFast.packedGroup 6 0x191454e8065154232c453c8ddf15020c5c55a86d1038e265c3de88151b59265e0fd8a2913ba26dc4d78ccf17fe2f6410d86dd0dbe1eac3d686a30d4e3ddc7ac876120b6265a6efccb100ca2a840458089011a377c55a8e0f02ea1eec4d88c550da2071c6d68c2b1bdd383e0308a95154a191454e8065154232c46ef8ab50116022404686d103ca083c3ee8a990c421f4c7078ab1135e42a2707c21b1962111c05680ab1faa15ec3ad80e90f4a201c1854ddf94f20194550808b061a0c7453e8a890da207941078dde80c301945508703155a29e4030832114e90186658806515421c0c37b8aa514f2022c0308a7d0da207941078065154232c436881c7155a29d40248c8b03f62a0454483231bbf0c0c1d28ab480c332c40328aa10e061bdc15f8061155a1eec4dc8cf914f211c40328aa100c6023436881e9003e11ac548864508e229d42d680d50092377a030ce0f00ca2a8403180610da215a40f4912f80360392658c06515421cac3a58cb09fcf1d6c6f686da995f01246578dd29dd7395c8a1801b222532c655889b3951232c40328aa113662ab46f8c7031871359632290a9153932c66588a891aca0234045808902ea373685f8a81061e29e26b2c08d011602240ba8dcd155932c67758aad1be22a147f3808d011602240ba8cb11522250c46e8a89156a42fc40e8a8114f2359415683551a8229d285fc06508e62a827f3cdf1150a0234045808902ea32c45488a7501aa433c7034f458e06389a6f8ceeb155a0234045808902ea32c45488645153a17a41ad87fb138e24f446b8f450a6a37c27a2c2af06b60b340678c2b038e3d143228a9d0bd201945508a29013a27742a884050d9e1c1c5468a791ae2101c7c94eeb99622a443228a9d1d0f20542f48e0c9c3f0d6c85f4e1d81aa0c441664e1986b61fd26f8ce19153132c66588aad136738643228a9d102a022c044808d153217644d94deb8fba2a626ecc6f70dd9370e1298ebe9abf15bc6d04cb194f2357c6e18cb11549370e0328aa1000a2a342ca8a95088e29d405680ab011602240468703151220cc23987c90f4e2a0418683290eb607ec07a81750dbe0ab46bbd0ad1305357e0328e1f1541257e34d912e909b0c3c0ea84ed18d638ba032c06514e9085e6fc87f4814f31b46818dd880cb2ad43228a9d014e2a9410b8bf7136e368c5588d79155a357c4b68c290d361abc05680ab00c60194544884d150235dc3ad895e9af320543da4d5f9026085c5fb89b7156a1ed440c8aac9a9f0d548174217956a1f6c10b46bf86d2359210bce0f1b462ac4554872d0d5e085c0538aa50d361ae420286be842f2ad43e98a91014e2a9434d8ab51562085c40c8deb1a9e1c2489c86b89a9f2ad435780ad01561e9c3b38d4e842f2a4455a8aad227a191454e88150f6a26c465e8dc2814f085c54686ff014d093600d81bf1cad029e658824d042e2a3455a86af0eda029a623c01f0871029e32280ad014e01943758d1508b2169c21c849a849b085c5468e0f156a02b4055808b011202346588aad1af22aa41268eeb1abe082453c8df102ea38745fb89b70f7a204c6234e1d83aa1a7455a80ad01561aec395876d0dfe1e8a6f8cab50d5e02240308df1126e278407082ff0fbe1f7409f80c69be3108435f424d99622ab410b8a8d049a2ad45408fe71d0e38744d78bd91be20bda70ecfe70f75369e15682f69af31f6c55a4cb199622ad235fc5630d7e15a210bcab51af22ad46588aad14f20c8463280ab015a2ad43b687a50e56369c35d86b91aba101410b8a909b4f2ad434e87db1551085e7078ab50ac61f6c10b4cb19032369a126ccb115023f9c3228a9d226e2a340f78e1d0dea1bb421e86fd14f22ab40f981f700921eec4db89b9123a33e423f847d0a32146c2049155049a04728aaca29013a277407880ed17a109363228a9d0f7626e467c89af17b226dc66789b111da0124514809d13ba066c0ce8bcf010e2fa441f88fb03a603b415c8ebf02360bd4129824d01660d241ca51518d4206c435d4cb1956a1db46588aad03de1bf43764cb1956a2a241d29137151a29e40248d5f0c8a2a740f7830b01d245444448919136204743de866708fe1db4658515194f202340458089151207bc55a83a506060c8c0ba8d5f18aa37bc55a8a091b5944de55a81ef18a53f9e18a8a789dd72ad4629c76d18a53a1e07480f504fa2a52703c7e51531322664482f69beb33f40724df3803a03926ecce870aa1370e2f487f29b170434889446fa0a611bc24c4d598d361b6a6a1c72d0d3a36ac35d8355038e0b72407c5d91c491ff60df81ea8c8b35643fe80ad01521a543228635156919164078a910c8a164454a80890116023454c853b1b4602b405487fd0d2a195c2cf8aad14ea187c6a187b5135e086c6e18a889a871ff44078a911b4602b4054808b0112023440986450b3e16445568a75152a2ad45448d430f7626bc10d8d8b0d2a2a6430f853b1b851ff64078a910bee1ff26e1c0ab0152018c0308da10aee2a0407483a51a3637ca6c8c5331aa536362f987f69ae317c4208855092bf1e943ed8758901f151c0558fe70ada257c40986451ae216a455a8a89101e2a944dec6ff0eda39aa407ca7512be368c5588d71155a2ad44098a891a863f9c2a386450ada16a40458089011a203c3828d910f762a8453c89b11bd6) (ReplayFast.packedGroup 6 0x3c3c37851558f1a1b328a3c051092508fe11f80168f371e6c349514186da0dac039513d8df6027289dc49f17d544e61cc8302a26f111c71950fb861a0b847684005800a43ea883c005220d442e002910aa21b0014886400f800a003a80fc005203d3fc60028ff09fb700147ed4c8f800a323a3a3c0050e8d33560028cd49ebf00147af4eb9800a3ae200bc005002d005600280148033001400c4e5f800a397a446c0051119398e0028e629cbb001472e4e9b800a3a6a695c0051a5534c60028d3097af00145eb4c7f800a31fa610c0051841305e0028c16981b00146064073800a01ca896c25b06c92f760fd8bdd0f6d075e0eb8c2504b60b2a732c6ff1cc944760028065002a006400b80450ddd44163b68c530dd6117404450bf8d361ae285ac0050c0617fc03950af8fa61f5c5cd50a58d3a44ea84fc26d05c53ea600280191f5141de28685111afd2ab63968aaca0a730a45ec8da50f5a0bda828cb1d03f62e7a1b8c00506e10b96137826d05c940fe2f48e2491e71e0c4794fab800a00647d54ce9800a0c1c3788ce90dd940de2c490358182042a71cce391225405e222851908fd40162b285690b3a10d27f3c0050c0a18240394fe3803630d419280c113b13e560028017002a00644a844b7800a10bc7ca86cb0d9e28e4273826d00e510062848401096d3f66083830a9fab025404c8f6d88d23dae00e810c9acb062c6b247978d261e5c3484f6988ce149c8824f5982ba06aa7a0c41508f13cc637d86ec9e5f116c2c34ee987620ebc0ba4ee5856a392a0ecc1fb03fa07620bcc5c70b8205e485a42a5854a1e92764c69d17913af633d83e09d5b0aa41f24e95856a2f22721c2b52149384600287a10f3e0aa42968e5d18fe2002707c105011d382e39585150f3d11be2378051800a0142703c1a70d2537be002868303523a6c3d24ded8b32161a6f5c20b0dd9379620a85330d3635544a38ddf9a0631b435c87eb0aa1373600287090a5e168c347805120a612641fe8d2480b71054223805a9b5b14cc69f4da395ee0ad457a4d9fa0c61fca6c3cb3703aa2b6a520ca4115b135ce0c883b29acb031409e4d4f800a00547ed447b88f62dc42ef8b8e9353001400b8019002a26a2674c191181932c614c8064993304242c44065800a019261dc0050c963b2400b801521be010c020830a985f0c6c7b64aa58a6a2a92548c31f200920f6156883c94d31be454847498e1a29a230bc7310e91184e309806f0c2d307629d8ee8956b14d47ec4ab18f5a41da556c69b225927e601489f8943300a450c4aa9807a4142552c2af206d2a860148f3087e300ec1f84a9d855e42ba54ac31d1b0d20f6188883c952323547b54a8d902a3af2544ca131d292a163a6901687f30fe47724a818b223f8a53cc3eb207d29d61488f68945707046f249b3818a40d24aec4970a06126a322c005002e005400c895c81570014721409d99d2022a046c45d1d69022e00280150032005c5154089800a3072032c0171e8101860f486d0805f22444a14005951200bc556808d0116022405581751b9a02340458089015605d40328aa100c22a340178aad000a2a443838a890c8a2a7404e8327150229d415680d51b462ac44d985e90e561b3436581c7080a3cbc6e9409d80ca2a840308a8d005e2ab43838a8914f2027484f8ab0813b02340458089015605d454082ad00ca2a840308a8d1d5a2a540028a910e0e26cc04e872b12861b3446e81c71ba629d253cca89005e42fc55640a98bd231ca017ca790152368c5588645153a26cc3958aa5152217a440a808d011602240558175063a019455086cd0d96071c202802f150a2aa44d88c6d0aa214d47034aa9811a022c04480ab1e0605d2552c061151a019468e8aa081572a945568e1101552a960328aa100c22a34055830d0e0e367c3e440ab80ca2a840308a8d151202ac38383290f92207455a40ab80ca2a840308a8d0e0a02aa514c2b505ed27761918937874a0c0a055cab5155a02ac54a87d31562027464c8d64815701945508061151a32c436580ab00ca2a8465886cd03ca018454686cb084624dc0458089011a2774540820d0f7626c45148aa5156a1f743ed87df15322aa4542853514fb0ad44d14a2980c230bc54649dd9512041c68d8ab48d7f0d54056c0c905bd02764d9872b00c22a340328aa10d960274055c42f152102a60328aa100c21c14546409d80ca2a843228a9d136617a4395911d1a25018e00d81e51cad01865448cb100c220cc0308065154202b40558c3a80c302a453e8065154201846a784291b462ac44d9872b0c8a2a745568815156a28a405680ab013a022c03189dd10421e943d486bf1c161d6c6f687670d8e2a141228aa5155229e439987350f6a26c44db8cbd17fe3f4436c8fe71f6235b422081ef17ca07148a04d4f8c8a2a745568da31562205455a8061080a022c044808d152217a46a985351bd502a60548ab10fa632c45588065154202b4055808b011a20b43d291470f51265e6368d1281532ab43228a9d145202b405580a9013a27744d988150e562ad44108d730f4a382c3de875b1bda1d9c55289b1136e2aa453c8cbd18aa2ffc39a87331f621b647f38e93088207ec6b68be515020e941f08d4f14e901860308065154232c4365406180ca2a840308703155901860328aa10dee018454a8aa5088e)) (q (ReplayFast.packedGroup 6 0x173a5e3cbc716a545b690d922ca24f1c248fb45cf8fae488c9159217071204f4893818d145a123c38485cf031a48443ee83b907761bfc873922f0a261e243479215064645b2917cd4f0efe47ac1835127a4460e242e8922f0e12488c3ee83890ba206541dc83bb027a48bc30f8405086e006432183270dfa444c0749126a45f1f740ca83b9077648ac20291f7003202246a7919b086e0c1c247922f242948c641687a4a45f0f24917521181864842917c3c70d31488e91187d705361f74146922b027a1c243d2843b102620cc41887c100e20e2c0f582dd1f962caa4afcbb116fa2dac5e28bb914e2257c5d352158fba4852916ca6d178928b621b843b003a28b2915c48d09ba10ea911c7dd24460ed490b829705361bd43eb9229880a0a3414d870b091a48748f45227851a0a6c8b283c309ba1e92911c3a124431f745ab438b80de01c41c55217890e0ff421b413d8fca04f283bc1e104e104f683b9023002e0a4c044813d0d8e07128f3c57f08d1408e0ca818d204504f63f091e70e120a5c14991e7038a123409e87dd080a0a3414d9223038e371491051e7827a1f7400f843509ba1c2c146829b0cde1e9209ec29b027a121c75b413da0ee38d43ee829b012a007c00d8405086a01bc90b813d0ba23adc23486310dfa1f5c0e38bb1177e1a748f3522595e62f0c587831d15e62ee45e18bdd1651488e40987a4a4432f0c90fd13f1761487641b87a4a4372fdc4db87b71785485e90b9219832a06342e85217802e022414981c4a3f30ec41d78016a0ef1f948fc87dd20ee123c215809701320eec1dc85652426485c31987092429485e2b292130e12485441b90fea42b1f5c72a5213a412038c0f08072a423055c09e5077812e1f9404c87dd07760ee48fc90770d8e10c490487d7242218cc3818e54a423006c04c809707721c0c72a8527106e1a540aa83cb241f142c3d251ff978647fc5e25077812e1f9404c87dd07760ee48fc801f003610d403784d709ba04f42e887e10fae190c28890770e1610148f588330f4a1f2c1df810d0abe0c1c16f81ef241e2da45d78af1161a2edc56981d5063647d2907cdc514da25b4614888f971a2ee44478b6aa3fb3f2c5a042ed855e0bb28fdc72d109b0d6c42651f9803e47e48fe84ab23f500ce01987b4a41b1a8c36d520b96ee1a8c5ba5051a0a22b9a8fed1f90e0647f2904d165240f0c8c16e5205966214cc5975203803e006c2e8813d00de10cc900c48f090e161a8fec7e50fba47e4363801f0e0a10cc26e8097003601bc09e809907721f5c2e886330a2247ac8fe82dd1cab2f1472a8bc323ff20545d34e559f9639528fec06323a147ee3828432a3f3007c21b870923f1476e8ed8b72a3f31f9404b801b003e10e4037813d071210143ee87e10fae17448fbc63323d147d60248e38a3e72dac5798bbf178a2ec45c68bb916522b54223874903f603d418a905312d947c66e291ef8d7a1d248f6cb0903aa2bb2893cb6b178a2e345dc844714da449c2bd51eb87920f143d251e997862f145d388150f6a302453651df97862f145be8ba7102a477a8f2d1e5161d479e5d38bc3178a2ec440a913ea3cb2f0c5798bb103aa44fa8f1c6df16ca111c5c34dc59b8a2eac3518ba8a3c32e345d390c316f9477e2f48d52a3bb1a7454a51db8bd22e728ecc7f3168a17a45a551d78916475626e8432a3a72edc2ef8b9299c71bf46714479888e14cc23c886b1151474603780710719473e6ac8c670f6d47361c88393179d472e38f898712f5472618f87baa38f066c336817d023947160fc875f0db5401e0fa9006a33b005c8ce5015906e40528e1c3a107c5357e4a388e11abd402e8058568a38345945ab44d59a26154429a8b7e883f107c24a84d5080546fe1af87faa37b16748da51ad857a229268ac405235923ee082858e8eef1ddc68a4397810e23ec1cb4efb82463bea8ddc297041946de32591b6a37331b42a851b78c9201928dac6fb096d46ce1d28b46a34f20448d3830b231a3d7a8d8c64b0c9220344048fd9011546be02484189fb3082c1858fd90b0a3ada094c89302513cbe2c98f2e81cb159c51c80e4a35b174c2b151aba34a3f641d7880b23121bd28d4c0d516562a945aa51a7821245ba7ecd1a506163f648b791a1008146961d889fca34704241d1830aa32f119c1d183a1232d468623286f4920b0a7c395890508fd467e14687a4a33b005400c89a0a3370e8c0448323074246666a78306a32f005c8c4519586021bd43b787711a9d464e3d3879f04d20aaa8c8c5150f4d463e4568860a31b192c08486e90b1d462e44687a2a2e71db48b9518988ca119c00a8044a30f057c0d540218032005400b8020a30b163c233808a9d33082c032877b1d31460e40f88109ebf082c7af858e89df11f42778480a30301cc2188562a2ff395c073806d03d545f665e8e7699f70c8402487bd19f6046a459c8b3043922ee1908049117545ee376820b013945e61d29172a2ef140c234517583ca0b828b9c821102145c610583af060545be3bd877d1a9d45b617082df13b240b48b2516b83ce442c36851698a6638ca8b3c5df0b8d45961bc837700e5458e29a85d506fd45864198e44a2bf16542c3515d957e0c6458950418d324104347515b8b421c247135159865243ba1a3c34b068e0aec15e835f22af0d745f14f0f8dda) (ReplayFast.packedGroup 6 0x48942fe8073003a174c8e08ef30d161a1c34483b9245345b4913cb79167a2eec5c48bb5161614cc68986a3055e3ff28b6cb8d161e2bcc5be831d224d0ee61c4858f03220bf41dc82a907ca0d5483ac13d16f22cf45778ad11616035418d82af20e904f65a08ad5161e2df406a831f027a4722548d16d0fee2cfc5bd8bc1161a2b4c1578a90a2db271c67987b517853bce00f85871de6204c5ab82a907420e8c124801904e2149c1e086969de72f0c6fc916d1b221fdc1aa87c105520e8477951c181ce47026c8cb7b1b222e2a8e0d1c105c5489630e8e5523ef05940b382e2a047025c81149b38fba03148fb86010ac207b42fb86c70e0639544d9894d076926ce2fb86011caa138c00789b29cab47fc8fe49b38bee18048ff85611786395430085d305c60d544d95215966203d455e51f783da03148cfc7051a5945b659792051aa50f261e383c90d2d449e49d8d1283db1f840f650e7831a031c04747c186b62be20f6c1ed077b172c06243898536467a0f6d0e70e12439c3e080c509c60e242ad87dd216a10d400f824916ae0aa441987cb19fa0ef40f650e78fba03141c484050c02362e2fb91e88f8303142718ff90712156c3ee85870c0242d42fb84050132025414d8297051a47dc873801d003e1bd48f487c1106640223e0c3b50f4a1f046c550e7818a0e242fb84e30fba180420284350e1247a2811c09907753776384843493671ed44d88cbd0fee2d521c4c7d707111e2615492308cab14cc7164389818a138c21d8d25245610143ee8389032a195489380188cab1c24146829b013206543c486550cf21e923c4c28d053618c48ff8bc322da1e9441c83a11d850e2620280c509c60e2490b922b1a4a10ec24789b30e12007c12485870fba174c3c48baf177a2dec5c58bc10d3a14cc6a98e2d10262d5c8ff81c70bfa1a5c03983cb078209c23c4c01f003a1bfc811877f0f12025c1dc83bb1bba47fc34b83c71b15408e2898019030e3774409869723fd37765388ddc93670314271843b0e1226ca6eec7f3138e25c491649b38536485c14b86f50fba48a491040c58fc20312243c37105c504f61578c06818b1f943eb84870e06121c4d98431085e10a43ee9221242a1b1c09e838f080a1bdc81183bb0132024423580c51bba48943188c429bbb45946ee40c5a42a0eec04c8e35080a173c2e8855f018a25342c78c42a0471f7424389b30862488490a86c70742408c873800f168246743198fca801f0c8c00782dca0471f7424386f7136610bc91092150d8e1014920923f18872f0c5b58af3161e2ee45c68ad5088e47240248c429367121c38187dd245e48541dd828d05364884243838f080a26cc81187050dee48943189245243948968ff92251f96390457b5023890e48843ee922f13661bdc3ee9215245e0eec04c829b2442121c36384050e0a489c16e83c923d614548fb867d0c62491c5dd8b67176a2bbc5928b8915a21a8c811524796fa2dac5dc8b8d0a6643246b549b3a42a0eec04c8e350d8e1744908894d0dee38d42e884050e0a22e44d98e55106e317c922c51516822efc5be8b6b161e2ee45c682af0d4611e24d9c9b30b1d439e87391fea45f121c38184870d8e48843ee9245027a491c1d087050dee083c90a83a11caa18cc00c91d5245d491e8cd832305ba144428283bf07861e92922d22107421f7490a84870d8e48fc92287051caa20dc62f84dd0a4e00642195245890e1bdc920524389ae0ffc2195241890e1b1c90a9221027a48fc1d087dd0e0a490472a8527106e1a541e581a9078e4874889850b1aca1742920cd4f1172163a91fd2090646135c17092110ba148d680480729f0b2c647c28ae2a4474594171521b81be031a7cecf9d13c548669028b311b422af290ac0971c6a4862618cc3113e5465604c83b2890f1f94243502383f64152243c7d7090d361e6c38af68b9f46542e84487a4421f748118405090e20dc2e783bb01320a6c14b828d24461e94318848d247247ca8eecbdb17e5465690885648b9f121c91087dd20460e842e790e78c6646722e7c5cf2442121c4ef83a1106e408c87f816d0e1620dc873869502aa0f2c00a876f2439439e3c5852701153a9619189d8890f48843ee85cf204604f475283bb01320a6c146922323ee1e944098833090e157c90d4487a0460eec04c8655052e0a6c87385650e16121c2108c4f01820242873c5650dea0ff402280e123b93a9691087dd0b9e408c09e840521ce46542af8ea50caa144428291eb23d220cc3d283bf05be2f145368b0f12ee23745d88b4115aa2bcc18d8a089d4b0e843218595003200547ca89a9233605d48ff896912ae3ea44cf835b063e3a928cac20323d1439e81191950e121bf4419816d21ce24442e8855f246946568119195242a159424785aaa42b48442e88e3507fe024c0709214a32b0e848ca923d091e1c2a91ec5890b0e353c0838461008946568c491950b1d48ee34e8b3aa4731bfc91c5023812e408a911c0991c6a488c2e852398dea48de1fe8468a46b38fc3e28307018a0432919c7b516a5488e2e7809524221594247828d052e0a6c04c87dd2442486c2cf921d09ba10d41fe86f50e15486e8fb87a523d6204c3df83c305be47767e58b3b166e2cfc59e8adb15ee1cb48ee51f7891a137429841ed83da09c28f2cbb1177e1a748f245cf8fca))))) (q (q (q (ReplayFast.packedGroup 6 0x48cc31b8633018a3f6a919cb570d8e108c21484270dee4a6490491de9887071c90446f38de6003c3f287dd0fc2310c3f092508de7003c3f287dd0fc2310c00e80c5080a18cc31b80192466123491086370c6218cc41b82a70f4a32c4086830b0de548ce00787dd0fca1f8462180c50c6618dc31887e10fba3f6e202870b1fb61bca621c0c5080a1b1c2118429084e1bdc621861f0c624a7c95089af24654a8610d8b6b171a2ee46978d54a53f18c400e929f0352039c9119298a53f18dc318929f22ca4a626becb171afa2b0a94fc8370c660f841538018a53b0b8c94c529b95fa0754570529381ea369a92bc5331aa9493e18b8adca4970aac924c5050a221e92901cb23170e20f4567519f85561e92855c77510424922779c30f009203d46444d25a4962bc262fc83718bd003e3f2800e8f7f2d3428dc72d16a112063e28e56801f1f5c00786fd1a4a003c24083d30fba03143848ddd02da01bc27190ab23a2146c3df87c516ae3bcc1ef451b8aca03245ab88331222368c28d85cea1571c246ee8071080a488441983290f96157c2ca82e10ffa40e43f091f29de73aec73985d09a4b003c37e8d249c6b082c1814d25801e12042cf83d31a4a1f7420287091bba20c40b6806f09ba38d43f0904113be47ca28dc8ef0a36174271ac631249d14062e8868f0a0238d22e7cb8d17722bcc5b58b0f16522b540fd8049061e03d46c9451b8c8e190c81a846b0b15120600783d30e1210da1e9c703001f495c00783d30c02467a1e9c00f24ae1f741e98ef323fd0f4e3ee800f09c6495c36387051a5a15842fb83d3167a498c9118b5287a7174c2fb83d3244647f21e9c7b5136232f45aa90ab0fee04ee3e08b2a801f1f5c3ee9257080a1f8409d87050dee003c1e990fb0b9e47fc5598a2314de2d045e18bc517722bcc5b58b29174e0c5c0fd82b50f6a2b545ee89b1136e012445d8393072232f4667891d202e088c2408bcf1fa2094428d8be8a1f72f0c5df8bb915e62dac5948b8d0d460c5c223920287a7003c92b86f70e0a04ec3f087dd0d8e0f4c2029243086601bc87d91ff18872f0c62191fca1f718c42e892111aca163c21e8bc3177e2ee45798b2921f61a8c901d2870f75477e5a081ed977e2ee45798b291a5e0ad40fd86a325262272007c7dd24ae1bdc382813b0fc21b1c062800f03da173c72a87dd24ae1c1437b800f018a1b1c09d81ed0862477a0f6c433240618c432191ff08d647f40378eeb064616b41c5858b020e07b2621cbc516fa2e9c2f487b5136231b465e855918861fda901c43300de490c90185d11aca163c185846b0132083a007c7dd24ae003c1e951dfa4122d5a1e9c7dd080a477c92b87050866137492187dd0dee04ec3f086c7080a0f4c94ccb4117862efc5dc8af31a5e2c3c157831d2263268c67243d387a6032490885d10c3e2ee45be8b6b171a34bc2aa913112710f4e2d483d2a52f14342355295918a3cd22e7c6310b22173c71a85090b0d4a4617083cf05c5310e1aa80c905c504ee3f087dd24ae1b1c0628097012a38d40c587050dee11ac64392910862003c1099221027647fc5dc8af3165207ec94a413b8c6e20dc0d3825d02761e748b2832d07c5003e21886f70e0a1b1c2028b57001e310a94acbc3177e2ee43da86a3136e4a4e5ff888ea523025c71a818b08d6321c202843309ba2d5c12e91dea51b2cfc59a85e9165d477e69791de84bb20dc12e418b8326062a7b3c9b715aa247479a418b83161742697cf6716f9097631b928d0ba104ee2e88d2f0276060c039808f07c209740e2528f8d060f82946c1830d2909fe5c28da1159908de1a4834504fe08da945c76710214a2649489ea9d4705647515287936e2ffc6d25285888e3692941cb151aaa2c82940c815135149fe22386a324fb0ad47194d6982c635a293dcef11535054601981511aa549e615a8b24a4ef2e345be8b2921aa2b5290cd219162149d60608040a4e70c4c18f8abaa4e32e2c5bd8b0d19a62b4a937c13b011d49b670c8b02a4d714cc7f7526983c2071413082e287a70b84171838b07a60f4434c52578fc2495a933cc7707c149960d390b6a4c747fc7e5526186b60d2292fc58b0182393a92ed21105c5496e5c58bb71aaa2da26d1ce411b4508161828303008208146a752578fae1f7492b522d9b8a2ec45a08bc3171a2f149168a7117722bcc59482b512da07ec18b8fef18522f642b786dca4af101492b52599a9e0c1292bcbc3245a2bcc5fb9255936e36bc56a52398ee20a9c90e4fdba47200547ed8065061548e63b8820b247149463ee925097972ec45df8bc5245a2f2c71246f397862ca49168ad517ee0c64379448f891e12343475253963e2c8c7608a64a4a310148f4524f8ba21a440c185cea49b0cbc16f524b83aa2c32924c2a70f4934962fb8d24a48f006c0f55245969a38945a8524186520b7a91fc709087548c631985129bbb1c0c6ee428d85260a34138522f963e0c4c582522596fa449c5c64f4f9e9e2e0a8e0d04f16a903163f280c4a09f2d4c40a8b4a818b1f840624c1f8ab6307a779c5f7233d26ce59e864f16150ef618b8bdc87732bcc5878d4115a903161de80c4876b17f403941ed81ce0b8a062c9b3018a00743eb87dd03da10a41fe86c709c6174c20286f70e0648942fe83b9076a3bcc914904f0b1d3bce073894c8773) (q (ReplayFast.packedGroup 6 0x2c3c5ab832322d63f6c85a86550ad23ae406481e515aa444c0748cfa9fb7420c2d78ea917861f5c5e28af30fc21c145df8b6b17721a8c5118ab316fa1ed44d889b7197a333c5ff91c51fb62e9c2f48fd10fe61cac39a87330da221940e388d105423afc56a4fdb97861c145b587b5137233e44d7821b210616bc75487d7178a2bcc9088b0f0fc203fc5ab832322d62ee48fd83b5244a2e346978fdb18bd489641b832315e618c456a80630d2a0c840249113033203a408e5211863a1edc5fc89b0a40303a418351fb906e0c8c296879d0a4e45948cd83dca3e7466c182516b80e245aa87dc0e10ad139b635286d897f3315465e8e1918561cac5fc42f1888e0bc4736465581c6195249ac453126a43ea8f6cbf9185545b60be916ca3cb032c1f8505b86b60abc1a14fc790da2f7e353905a8a3f0c747e3427983f209e210cc4470d4637ec82b8947129624040fa8c6d134624744dc8d71057a1eec10c847d08fe101c5ef851ea2db05cc08e50fb88fa11fc264851ea1f32e346f18bff24a92f761908ad491072ee45df86a316d62bcc5e18a6f15662ca418b81fb15aa01243dd89b7135e333c5ff8bd90442088c8e28da5241a3b3412884fb072630fa07fcbb9177e1a8c5b58af3178629bc5118ab321f62ca42b682b5062e07ec5ee87b707260e444d889b7135e268c6678bff17b248346d282f70eba110405e91cd010e21b441f88d1110608cc43881c901fe0a8479e50838d86003a808d01123fe17dc5e18b41178a2c3c1ad813ca0eb035418d811aa023174c5e18b41178a2bcc587864f063a35227edc61f1aa9319e6338de29f531dd4153829c9b172da42238b8a97971a8c6d24a918ee61e92512c77310211a2629187a48cab42d42b4461d802a3ea2300c5331bf50ed62fc83b4887700646a7908287ff0e6c85943d38bee158a14ac5ab0ac5099e0e582b103ea21c20c5c00f0dfa062a124c32913b1062e3ee818b052a180400784e30492099a14ac00f0316138c20287e10dee362c133c6ff0875092637b800f8fae003a062d29b16e5003e007818b09c628943ee818b09c6003c062843904ce10ec90087e50fc2007c00e85d3080a488414a91ff0bfa039c1248ea524590a5620280c50fc2062c2e987dd179509266e2916d16f22bbc5d68b891616075432a40c5818a062c271800f144903163eb87dd0fc2003c3f283d3003e1b1c133818b09c6174c06284050d122d5c14a91ff0bfa01cc124916524510a5620285d30d122d5c00f84e30c3a17f4039824906aa45941ff89c719e61ed49134249855220dc1f082710d1a092414a90088d130ff427185d3080a161c5ab8a9123fe1a241aa916520e92a4627183fd0b0e2d5c2e9861d0d120d548b28a908c3b138c8fe91f70c391a262fe868b0d1240440394f9f83f648321ffc7f707fd3a8e34683e09beb2b840fd8b169b23149c918400f8fba003c0c586010ab6099c27184050e061c247fc915f0fc24884419891123e5330634d891e801f1f740074c878d461b72007c18b0bee18048ff85d3080a003c3f08bca945b26c465e9244801f10a40074a258e0648fa4afcbab23da38b22e5ccc10f6912369128bc287ff36445e042678b96062a12ed2870f69062e062800f04ba1f8424683ff0fba007c3f285d107fa1c0c38486fd04ce28b404a818b041e321c18591de884b2894586426787fe007c2e8801d02aa109491087031066257c47785650f8a3a8c1ef83e304ce01ca512cb6916f62bc45d78ba5185e2b4a247c48f14ca2c22247ca6509da2bb2011cb6515da2e1c5848b7700462b3a246c7d70fca123412e86fd0e121c0c30f800f0fc20314202848f10261f745ab8a25087601bc5be8bbf178a2dac5d38bb1177229b439685e91bca2fdc5c689c90c86191c3fd8019035a0d548594a258fba2d5c00f801d084a1c0c4af87dd10262894381840516822efc5e28bb115e62c3c8fd8b28944b2444193859514b20c124afd165065243e4512448f84ba0314007801d0fc212343f292210dfa1c243818833091e1f744af448f880a123c2ca8a590fba47cc66891fc891f1f743e5832923f9123600787e1018a09743f287dd0dfa18c441886370e121c0c00e848d0cfe123c21d806f035624448ef448f803a15940ae8df5035512363ee86fd0c6220c43848703091a48ac34c87c514b20c148ef448d9062167c2b286990f3a48846b48df484bb003c1ff848d0fae1f743f087e50ba200740aa80c5080a097440991ff16ae1a54908879d1f3e0f8c186848f17862f14379cc6514d9123e1ff87dd07fa062c64387d723fe00740aa88130d26123c21485a884bb003c24687d70fba1f84062840504ba1bcc38291e88de71f5c3ee87e1080a47a41ff87dd003e1f843f285d107fa007436386f723fa1bcc04a818b041e321c7ed46f39f3e497212ec48d001e00741ff81550de61f743f080c524664884202825d242213748b291e48f371e6c34852338ba21f940aa8f9f24224882379c0c5001e007400f83ff07fa12343f087e50d8e108c21486f70fba17440aa86f30b1e062c7cf8b57242320dc1f0879d0d291bce2e886f3012a062c1078fdb861643ea379cf9f24224a72246c7d70fca003c00e80c5080a1bcc3ee87e123fe2d5c31986310c6e006415392331fb6123437f921d19622964185922c9fb71f743f091ff0c62) (ReplayFast.packedGroup 6 0x3714384856d20ee05548118b3917522ecc5ba8b63176e49ac29384150e5a14cc19387491fde355c4ba82af019231e458382df1a260f042e99072890317dc2cf856520fe158c477850082ab1f742b6800f0e061c2483b8c4320462f14007870902aa2dac48883270e0637142238b7d0a66247c4bd8981120215e40749113060e006c0df8481155a2cdc4928b0482ab149c2b6800f0e121d6c4af85f9095641cc0aa8d91003a11b283bcdc520ee2ce45d48bb316ea2d8c5db926b082a1cb429983271fde355c15780c9060a0c0c5838d37049141de6218b6b064e111c6e28b7d0a663bf677e907720ad408e5c68dc518860e841d1919b1f2a26a400b8015003205d44da899912ae267c1578533082a1cb47f74c438ada477a556cdc5123e25ec6818b7d082a29b24afc00f2046277c29387031b8a1c245be853317622dac20a92bb12be174c34a81a907820f2c039921d24a21cac8f88fef1aae2fdc4e48b0f05861fd24afc415155a38b4621895ea57714cc20a8ddf15e624647248ad4a4d7371459c8bb324d62eda95cc26504d60f8249dc93b1a714ade5c5881517014ad6593881516394ace59f881516694ac65cf8815176d49ae5d48b75170a2d8c590872d082a0ad493552af81ea0c5417b52ad8d4a210a246c0d709194aae1d383a90c394aa60f386d0a54f2e1c5f98acea32b025c8ca5083899e420a952cb050d362c1a951c28d0765098e13182448c4f1a94353883f1552189c2b952a1874e0ea44d4529f8eea0e9c408529d8d462d4294ccb2f1bea3b3458b522d9f0a2b8c18b8b189afb2dd46fa8d7ca43f05d41ad8f94801f1f740075129856a0d6c89451e9856a24b2510c9af17b226dc5ff89b1062e07ec15a8a209f530c745044e439546489c5454d9d802e00644ab4d7b9af62d82177c6dd05de22926bdcba916e6495c5c14d6b812e02643b983b310212f760d4869490ef1f043fa465580da1952249c3a71f5112360678a1888331a6c6128a190d71085614881c304290f4e3d7855286770c4c6bd42e582ba057c16f42198bf214a4347400f8fae003a07fc0b701b5003e5e2821901fe2ec45dc869b17861c2c57984710fca2d045ab800f23fe2e9c172854706750b965d38b41178612345be400f97622ee434d86310c6618dc297919d05ca2f7420c87bb1362340c00783d288332e345dc8a6f14462acc2d78b7d1a5e1eec34d89b1136e26bc4dc8d03197a24b45ff821b0cc6404485f82bd10ee103c3fd835f13c90b96153872b14e21dac90e42198fae08645d382e50a8e1f945a08bc501fe2ec45dc869b17861c2c579847106772b546bc83211362340c33187e1174e2f148ff8cbd1fa2261c5e18a23156629c45df91e913861fcc2f68861121229e420c872307da0cec496421985ca2d5c07f883704310b963f28b41178a03fc5e18b7d05ca47fc5d3848d8bd2124a172c2e50fca2d045e28b5701fe16bc41b8b7d17622ee434d8bc314de288c559870b15e614bc3478ad50b2e0c845c68d2f0f7626c44db89af1372340c636892d17fe086c8088663057621dc2468d39081e034c1da8d6c90ef1a6c49682bb057a340c80885f31ada248c94c8be50e9221da172cb7d0fca2d0407f8bb117721a6c5e182e5161e0abc9168af285cb174c3f28b41178a03fc5e182e523fe124e3da89b1197a1fdc5d38b7d17861ed44d88cbd1fa22ec45dc869b1a0640445118ab306ba35b448687f3136e2ffc63689af14de1c2c57984711b3a487c20783b503ea0aec7d88c5d212213ec299844c876b3c8c8d68be485cb2d5c1da82a90bf2459441b85d316fa1f945a080ff17622ee434d8bc30e162bcc2978d6b034e1a2c56a805106421eec4d889b71a0631b45ff800f092610f452e86d9064642d43ad8b8d243a34e406482e49ad71a5c42083e50b2e2ca46b58d2f1c85319e63391c8a533103c2a4892d057a0aec5f252879a0635727a1c1951e85497615788a4a4ab24e46b14def854e1dac6f7421984321c2a928c32300e20b7c90480e701820784889523f91d20be2919c8e105e50df63a9837d1001269e00c89a6a46345041cd83e0a45b075418e8ce50a9b340c62a854d125948ae00d80e6858b0b140195229966a0abc5814673814a02843395227814a027c549844708fd3d0627d84f11e81489616285549f9f17cc7e744b38a5a12ca908cb0906b62cea8fdc7f31c324a32892c35b224945ae1918302a0ef07bc181423d847a41da7d5c0151f5543ee29584e8a1f307341124d9d839a1adc2ac8d53029e367285dd0bb0d2912ce3a1818b096542d6191845b08ae466c51a8204a107134c35c44b38e8612cc2fc84e89baf00f401d86dc9b1b0d8c6c643d38b3a0f4a007c4051bae003a808c4170e6e1ae27edc7d7176d26866818cbd1a85220e29785970d1d08662fb90fe827b075485240ff8fc22efc3eb8bc5178616bc75490830e0a03fc8ff8b57102a04f4441832323f645ac1da821921f63b1c44680731d7213a40f284af134108665b58af317862ee45378a2316fa3f6c5c690f91a5e317c3ae86330432466c0748c929fb72bcc9128ad519f20c84603c9b90f7504f63eb80ff23fe2bcc5e28bc30b5e3aa43f287e121062c3c808835b055e0c7409e92990ad21eec0648c06827b04f42c8856281ff1c145b58af30fc21f5c5e28bc30b5e3aa484180ff2422))) (q (q (ReplayFast.packedGroup 6 0x4b366b18ad4a5972e3429982af125a251c95fcad51b422ca24ccc0150032005c4cc44199efa106294fc53d089238ca7c3c141176a3e1c94f52bb87b21ea294fc141167a1f5c1578bc106b62de45c48533114a234c5688d4115dd3e1e3518f86a4c3035c2f58552a2cf035c2a946278f56189a7ecc3af1fb143ae29a916685130dcc14450539de243aa4f2c6c113c908161918204987f028c61f4fd98efa3f6261dc649187537be0fd90528d0b1a146f751c58d464712708c8371c21441637f91049c3f0abc70f42678d4e099a3c4c7530f11479e157926086fb20b41be511190424a7a5e3c2bf178d44361918ceca20f14348f350d38ac2444284ec26f220d41de831864e9ef71d7c0ff920c9b9b02cc11b4d9181aa0dfa13fc27f1641361695d8bb082831f5c0a04cb58f52141c2984caf859a49744694141a47e0504634923f244232bc41987c69803300436f4caf996a488419381410fba0ca4186859b07731f845e28bb91b462c3c5be83b906b62d021dccb0f174e29bc5598ad516d62efc5948af30772035435181fb009223646578d93199e24745ff81d101e2088c80b91c5187d32d691f87c910662d5c91f909c90bb14fc42e4c3783ca44320a0d23f244230e40a041ed89c61b2a0a0d221028211cc9108c37196a1f743f08b8d0fba20d40f64d1f9b4a2ada0f6cda316822df45878b2903da2b541ad85a30a5e0c448698c6e986f30dc65ac7dd178930de3ee87e117721f745a087dd171a48fc0a08da30fba2df42998ba7161e2efc2f4835b0d4649444528405138232d43fd4aad8e9e1b2a237c1e51829050661b81410b3248fc619414182822ebc5bd8bb7167e30dc91f8b8b08de20d45208b690f820ad44578b26948320d46e6446f82822dec59f8c37247e2e2c5d78bb7106211bc5b487c1056a0abc593847916191f06299869b0f8111be2d1846e88f30c943e44141986e48fc4189077061a2ab40a083271b9a0ca465d8da308f22cdc58f8b83160a2b2c5b080f506b6361223ccda31b2211e49028af715b62af49638b2c88f31a6c23c8b5b15fe4afc57144798d3614cc452892d1ef625b44698917128e25ec96590111a3e29047218fe118c611e48e68adf1e762bea6c8cb85160e2bac56692c916c5050661b8831247e05042cc87c6828330dc83b8aad106248fc6c8832502822cdc9028af715b62af496390f1165905065a68c37106248fc3e390771b2230dc2d18325155a0c340a08af89b232cac5a78b4d186e4b3434d923f1c4e3644237c8310a5e1a5c34781610356025c23752cd986e168c34d87dd1b214b2e299869b125a23844bd8bf308f22c52556cb75168a0c9c19487e115594b2629992c78636004a962c35b055e2df47bd8b8d0d3614cc452892d11a625ec6a0847915bd27864f08ae28d6f03541ad82af0a66229449c89c111a6334c70c86b705a136466978b6b171a2b5459484471b213dee34d8ac1158a14cc3e0cf7b08f1050615787c1168e2afc0a08b42a0ef30dc91f8e0a9ef30c4455f4e0b90621f2261bc7dd186d30465b98c1116ed33061358072986f2d5c91f8833258a30dc186832717722e9c6d18cc10f8e166c7bc4cc196fa2f142f4907688f314cc34d889d17ee105466084790d721d6c7054c37a47e30da962d23f1871055e061815701cd4b0e3f08b3a97f71ebc5fd82dea5831a6c20a9250a57f0d6c6e84f79884a2df45a092bd161e2ec45798f7916d541de6d18b7d178a41dc9028af71b0e31cc55e5077961e4af45948af3061e41da95ec35b161d4aee5878b6b15e630bc56a52519ffa154291fc7d702a947c6187831b157544967bd891ea0ef2df45c68c6f15a941ce1948e1aa09349d44ec5023882a2daa6cec0151b39363e0e38d8e82ab1f840aa4ffb86364122779cd8101ea0c5491f894e9b230ad48374d57920222a2502cae1162e37d457e929b1de62b0a4f0c31b1ba1040620a82df05ba03240e3810092bf06fc02144819ff62b8a102d19b040905560aa800f106648820aac7dd17721f745e2895f02aa1f7400787031b8a1c245d88af316d62d045df8a71174e355c5c684471b222d5c2408ad513c2449458749e1864e2bcc4f08a048903111c5598a6f14462bcc5948a5d09020ad44bd8bff0826102444e8d03197a14fc4f285ef237d28161948b6b15aa0124502897b1302340c65e886b214a11fc0e386611c460b726c8cb8d174e2d045b591fd20460c944f08d9116ad408e2238ab314de288c5798b2914ba120415a897b17fe104c204889d1a0632f429f8fd113c9364619489a112f6281644781ef186a281481c4d57968216546ab8a7115e62d5c587891122522ca26abce1516ad257e91087dd178a003c38187dd1762003c3ee870912be2daa621ceeb038e42924afc7dd02aa2df420a800f0e061f745a08a7114da2e9c4ba8bf70bd231e44e485590ff603241aa835b24822c3a426cb7d16d62ec420a91e118ea29b20aac15524411206621874882ab003c3818709090205544af8b3915d62ea45d98b75170a2d8c5db872d0b32420420a8911160e2134590495f82aa003c3ee895f02aa003c38184810fba1c245c690811bda10f45e28bb1155a310c5b5841523e1310e4b68c2914b92ab65978b77162e2dcc5708afd0e5a44a24afc9110b322e32477c46b0322140600e810a82ab003c38184810fba) (ReplayFast.packedGroup 6 0x2f4e5b88bd317394c365a88a7d16254c2e15a9090a163266c3b046298c5242c2984c6f90a150e361ee83e322824594137815f07193c961aa8f24a60f362456853058d3a3622981c32522e14c065c4927d16494bfe91b8f20a5fb2e7440a8baea5f723846d352f98416314a7f2ca7b1fca29da97bc08925763fe437a509fa13a427a949cb8b15a62c34593831f25252ab637d8aaca5eb079436852f3977a1a745d752f180a2125294fc6a5253d4bbe4ce876083c7078c3665281a502269a976c2a725954bae5d78b0d152a2bc2936d26d1669146e28d8b4ca5d32eec5d6872d17814b9e40c8ef6a5cb0ad496f52e3969e2afc5a38b4315ba4b7c589433f8e0e0cfa970d2df088e1eac6c052df888e07ec18a80f51aee369288ec6fd22394b76234850a8867305479081e900e210ca8bfd17f13b144763b6911ca5b71dec23186eaa5b320cc45752d784161bba96acd33002d4b4e6978642a5a3143428886eaa59f0a3c14586ec8d0319f434087c6a59b10540ea8adea5932df49668b8ca58b1a1c3e352c3a14a4a1295dc50b0112303437640438086011437851df8032005c8ef52859ea62d927c1cb05055a2c7a321cb7d16d62c3c5798ad5258e2ec2285c6f119621baa0a0c50b0a121baa04dc7dd0c86026c31887e502811f3e2d1883119ed0b46351871e8137190c3d987e505a21f3c7c18df101362d02935cb8316c22ea458f928515d1008e0118baaa4b32e2c5bd8baf16d22c3457892c915a548c65a28b4f168e2d0c02d8b4ca333007c79042a3854648c20aec15d07c938761568e1c8c871f741dc44b390660c9c7ed806523310ee62598b5722c21f8425987e50282191c3218b5710661f5c1dc9259233a2f141398b7d16822ee45d38a2314de2acc5798b29176229c456a8b6b0bd207ec02483151a7e105471c85370a72029c65481cd12320e4c421901710d949665ab84b310661f940a086470c860c9c4888fdb0b02019418343b996ae20cc3eb87e508e61c0c6f887c9061a0ee27edc2a707423f6a26fc4e709bd495e50b8a63154e2faa901ca0f14b62a7c5f551df808a01042c751698622374a89bc7a90f3e0a3c155442596f62b4c2128b0d175e2bc45b4911b8f5e4b1a878c72d1611430e44686ca9fff2d045be8ba7161e0abc6c24ffd8082010c1834fdb87c60f740af81ac9f133e243fb4fb99ffa358228dc51b16a939a63a68e689f2b01b40f38c169f0f1b440c586cc875b01946a783ad21bd39b62248e6c809b21646b6804d03a208923e0c7031e6d1ade0ce866c8c6b00f401c803b20ad12ce3d987e50d6d123624682ca81371f5c0a086370c66026c19488350f8218d432284b324d518d60a086370c66026c31a8f8716f9026e19488351ffe466c181867f013649627c3c1410c661f0431a8329106a18dc7c3802123be12ce153876b0d0a0f948b284b31d053e1e0a086330f8218d430f853317622dac5948ddb8d36376a7c1c1410c6a2c3a3e7c1410c6a2d5a35bc7cf0d6d334e2f48c6d197a446c861484d91c20bda3e7ccd30f9e48844268d7b0fba1a6c6f88bb090ef03d452a484d99a635ec3ee8b4110661f743eb887708e622bc38487e1109a2f1243bc7dd171a3e0c29987dd0282187c61c870916520ad443b4f838fba2df26f2c97b1b49376e15a91369af71f745874cc786aa2fea3fccc6d197a24b43fc8bfa93c306fc107483d906e0a9c39f876b0f411f3e16886b78fba2f0a168cf8705a21adc3e78b390d464b0a3e7c6350c6618dc30f87cf0fae27845db835b0c8a2e145ba88350c3e0a9c566883d16420c9c23983a11b8a1a141f149e18fae1eb434d86a316fa1f049018baf17062d84565835b24ae251c62a8d4115d11f3e5a786a31f051ade35b8fdb16ea2e142998b39055e2294469835b159a350457546b79f0e0b4431986370c3e1adc5958b2f1f2a481459882bf0f822cb422391691b460c9c1d08efc8d6f1f5c1578f8705a218d4319861f16fa1adc5c585331152240492b8b690f831c243e046b78c6e18cc31a861f0d6e1f3c5be82af13c21c0c3848d7b198e2e0a6bdc35b055e2e342998de5114a2b0456f88d31a81278615787c113c22e34663c533115238cc48084471af63d1c560847301ea2c524f0c83525891ade31b86330c6a187c3e78b7d055e1adc5c685331152240492b89e10e06376a4f0c7c10a6621de719844716d51f062d1852f00a2332a35bc35b055e1f0438486b713c22b1235bc2af0a6638cc35b844715811f061ad82af0f820084562887713c327845ad48778b46331c860872b1f722b8a3e0c835055e14cc3e088a51382193c70c85d30e562dac41a85a30a5e42dc95d90c08f9f2d145a388770f9e14cc15788a91202495c4098b4d0e0643c45a14fb9861a38da3e7cb55102614cc157835b1bca22944698b43157e168c06a82cd061a1f3a43bc533055e0afc5aa88a9114a24044e0925710ee02ac3958b43198f20c4384852f198d0b461688cd30d461f747dc520388e61f845de835b24054b2e3d38e4d9c9a1e82168c2d119a71f745dc42d19f0e488416889458fba2d02168c7d70c3e1f745be92cb171a11cc157861f0a66251452b8a9b15922e945ce80d5124a0d6c3d888a5128e237449c8f4705a2334c6b180ef0be628624a2c2af1066187c9679169088e25145b452cf8a660abc2f488a51272)) (q (ReplayFast.packedGroup 6 0x1f7454c8d4f002a019400b8019005a18747d580ab06124eb43f492811922008429d93aaa75f01946a783a506150c261868317061226aa9d6c02d0c3a005c00c8015136a1f7454c85350156353c3dd89b1275a05d468d90df1e064eae016861d0f764eac4d853ad802e006400a89b50fba2a6429a89f52757268c88ec7db133d312e92e8c4a898f171c26387f2a1c3175429a8c729e07006400b8015056a4382727c19b20a5203e40a880e9b3b37ec6d491c886130e94184402d81563c0c86f801700320054419919d0fba447454c86451c9e30e40ba82ad005a008465287d3136a26a429a85df22c2266496084331b3900b68ce8e4f187205d43ee8a991e06437c00b8019002a011401693ab133229448ad89a7136a25a42ea862120c14eae8ce8e4f187205d478190df223a19147d58dc712d1393e00c8017002a3eac78190df233a447432281fb0fba2a6438487031332255c34d8e4f0042111c29d905701ea25a2727d19d223a191400c8017002a1c0c4ab869b0e12266478190df0fba2a643e98e4f135226d429a85df082a494471689f5056a071c0ba8eab12a14b8637e8e209b8f07ec18782ad01ea4b846e38da69ffb168467b4f038032005c00a80ab064e3ff2727c5951c9d29462d187091991254e2948a50840b1ee40558019002e00544a98019002e0054781831702ea08144d544978e0a125a9d4c53d0d5224b29d3c56709c638fa611c193184604329d2c1670c354e8e26e84e30d294e865eb80e315014e7e5be85e917894e36965938d2325393683d92cf0ee239329cec5850326142a9cdc0d30aa54e66194903919264e5e10480c0a72b1ebc18f82cca7271a3c34b939182c206aa9a2c50f093140a63038a81205220029a1c4a10eba1c72604c7bb181242928a7ca970fba2aca4c9ccbd18da14d486887f30aa2096c0a784d11ada212402f887d1216264c9c8914f01b20b0c9a193451259453e00480b5229d4e4663685350aa213444958415080e1cec9a180d9016a02cc496871321d54d0e636855109a23df49a18be4a71f188459487dd163529a6786846511aa1be453481bf08654e36298807105554e2e9ba87dd26e54e260368618a70f352c565538584620d0a4cbc997128d4e0e0df80c0a7031bf497390c4a2ff2e045c585d916fd03064ec80c122fd4dfe00f83fd20f928765aa85d916911d4e41288010ea62f5c3a880e30ad2287400f8434a6fb1a745a8537b96e22f4c2a85369970214cc5b853678dfa20c423c9367003e431441886fd0eda1bb4106829720f61a044084d2f9a5e1f7473753678dfa20c43e385a318d230e49b3933b88d245dc04c93689cdf39bc99d8b6ca6cf1bf461c93670dd54de67608b26a6ef3b3490a82f8a6eb29c45e2537397222e643968b94a6e328f45bf536fa19e15549b6cb69082a2eba9b5c0e702ca2002021c0431e0e1db48c54043a4361bf402181e50d9e34cc00f8c390f8e121460a8ca522ee11a49b4c76f2325010e90d80429cdf4cec73748fb88b223ea99ac569213a0b7a021c0430dfa30e423c87c711f6116423193690b3e3c7483d91930eda4cd29b4c6fd18724da402186fd08f223ec22c87c71a52169461c820d0dd20a5c83d868110222d5a244cb550bbe2d12021c6fd0086486c23c87c711f64dac2d085a309114dae8bb846920f6083484244898dfa486c23c88fb0f8e010c61c85a5091241ec1068c5316ad41ee9678d2291f741ec78340438dfa010c642936b11f6142c00a8cb108be4b3c63492cb243720648c5c6fd218b30e45ab437386e60d4a47dc6fd190a3e5461c8095020a0aac47d90c52436235478e918aa6d71bf461c93698dda4d9e3b68b56a43704b490d50c58c7a43129b2c02f023d23ee08286e9041a23ec0ca8cd0a6c718ec3475361a04222e404b9034a6bf4d7c81a460f8b2a4d7430790218b2a408460d460f8b2a183c9afc097032622e48af460fa06a042c2b2801d0c1e10d29aec56701ca030400e929798364a5c2c5535ba1ca2e6a9acc1ef1b4d4d5e10d90e4a6ab079c0395353904a0a3c65a88010f9209941e782aaa6a3007c9a7c1bf1e1d4d363a58ce6a69711042228bd0a6930ab44b6897717b2215446e8da7044204541674cf7906633da35bc5db0d6d4d1e23d8b99174a17545bd5345a0f21aa439d5343a0760ac439d8d8f8d5624b225ccd8f0aa905060a084b8a683064c6d94c0d8746303299fc45908461252662ccc50031336e34d8cdaa67b19242c3533b8a6a14cc5bf452188ba148424a441f88b2107a99cc31f0566032c16742c19a0642940e78617197a1a747128dab21060b041b1892d10c23be47d753378df61b2a99acdf116ad4cc61948ec6851f4ccc3658099051e4cc43cf53338d96141c3d4933189163c72997c53517354cb610d86f1265710f46c05329887a07bc370417182e205bc17a502396fa408c5d85327a61e2de2992c26904de0f82919c9a3246525e64bc8dcaa6471ccc39a8860933f006400a8017133d4c8656e931f86422afa640cc8105e54c7634e8b4ca6374adc5c45319920215e298bc74f0f454c562028558a3bf00548ef448d98da31542468550a5172084945531383860832988c1fb0445097e4308d6d10864c4407c82828487097c1214d998bce31d46cc4cd7807a00e466b8a4ea62321a45f280f909f14c3e5b384151759) (ReplayFast.packedGroup 6 0x5600a890522ba2c4c5438a4313ee1fcc39a873316ae1f7c59582b50f6e26c4495892d10f21aac3898efb0b8d005600a8b2b0fbe2d5a00ac7af12a22d1c482915d16262d5c3ee87d30fb62d245aa8535168a25cc5a180150f6e26c44d78cbd17b204145a58c9110ae28c2082c5d91cee49143958ce6802b25445a38b5712e62d0c4d48b4f0fba2d2432287db16a21f4c5aa890522ba2a1c52189f710121dcc3ba88030b0e162400a89a708ae04145a589ad035e26d24d4c76d1ee125ce5ab87db16a21f4c5aa87dd169225445a3890522ba2c4c5438a4313ee25cc1c78393072226a45a7876d14622d2c2ec87b9136226e465e89671cee3f4462c87350e66414c5f48623239928c640f863b102126a64b9838f16ae1f745a48535168a1eac4a88b47120a45743db89b717fe26a44fac81f0b2218ec2c38de1102126a68ae89050f6e26e44b389b717fe26c465e8b1312e60e441c98b570fb62d443e98b550fba2d243d58a87148627dc5a585d91cee3f4462c87350e66414c8198da515b925ce5ab87d316aa25cc3ee8b490a6a2d143ed8b510f5e25445a3890522ba2c4c5438a4313ee3b3417a89a901d22d3c64881fd169626d63db8ef90bb226c45e68cbd06be4c8c73b4973920a45744b949a996ae1db43ee8b490a6a2d143ed8b510fa62d543d78951168e24148ae8b131d9a0bd40f780e91bb232445a68b4b0f6e32fc4074951904e2544482915d16262a1c52189f70a762d5c3ef87db16562d4415a892d10f2268c34e86ab169e2d343b686f71e0e10f43dc9071135e03e45ec821b107e32042b9862b23992546482915d190524164a88af9102645743d98abf16ae1f743e987df0fb62d245aa91c116562d444da8b43153a2d144d4863b192216446b5858701ca1db44fa86f70dce2b745a681d51209039623588b9003a03924fac7df0eda1bb440882971ae526a655f89b516862d5c3ef8b2b0fba2d243ed895115f22c4c156915d168e26a407a853b1b3a2d345a786f70eda1bb437581ef087a436c17b49b596ae1f7c59587b30fa647045aa87dd16921f6c55f895115f2204c8ae8b13153a2d142ce89ab13522d3438284b6935714bc4d5495192a22d5a4abc2e5035525463d9832f12a2204c3e991c10a5e255c2cb89ab8c76269c9b18697012a4e424abc52f0fb62d443ef8b2b15ba457458989a9169a1eec3828e691f2a255c89b8b4f2216314c83d899093531f745a48b470a760ad47648b50934f14bc3ef85970c7635ac4ccc5890d2e061401f495192a22d5a4c8c1bf041924160248dd90dea2d3421e869d0f7626c44db8d03199e247435d89051d7d254655f8b4322ba2c4c3d987d30fbe1f6c5aa91c116562d4456e832f00921eec4dc895712a233e45a78b450eda26440e382e10192046c07480f519222d1a4c8c7bb136e333c6048221169a07bc6ec495193622c4c3ef8b2b056a1f6c5a887dd1692151c29a8951263a24b24b4c6ff12d1255e4d78bd913620ad43ee8b490d46268c51081fb0a6a2d1c17b895716892136074884c92d31db483d919292af03a46484951935e2f6458987df16560ad43ed8b510fa62d544d88879197a31b48ae8a87148627dc5a284890a6a433c2a88d71125a268c20286ab169e1db437b86ed0d9607bc395888d05ee1fec0a180b122ad23f629a8d9e904f2d5c3ee8b488c8b14ec29a8b470b262d1230ec7130b8113d63258649003110ee0938236875b14ec89243678e062c7a184c329106a1f42178cbbb0fb62f0a102c3b1007d05d6413878b258902ae2728562808b0c9416f403fa33a0064322876d011500d616782cb029e096c1b34021809224d200cc0152339005e2ce8cc8802b00b430e8d4f0032005c00a87dd153200d44ab80450f7626c465e803f0a7614d401089b51922269c3e989a9101e4472022cfab005a18746a78019002e019400a8309015500fe00c8017002a00d44ab869b125a27d40ba8f031a9e006400b80151356346c05540358032005400b909b250200b430e8fab002e006400a8045136a1ed44d78bd9136224ac65e8c6d0fba2a6429a803f11fa00d46a780650bbe433c86887f31aa6053c12d84d117d208144a889ad08760c2486f81fb1d9a0ce48e690eb09ea170a102d281002e006400a8045136a1f7454c802d0c3a1ed44d88cbd21a231b4867814f0bbe1fcc12d88fd007e14d46a984d110ca26446b6889310c224ac357803506660eb40bc83eb1562268c39d4045a5021f4c4d487df0fba2a6400c8017002a353c02289ab05e23244010853b01561f7454c843b0bca178c00c8015002e2544016861d040a26c462a8fab007e23f401a8d4f00ca0c2468d8175243e27d478d8c2b1f5a25a449688610396032c956443b8032005400b8951005a187410289b1197a353c32789ad1a3605d2178c02d0c3a08144d88cbd0fba2a646a78019002e00544d38c59135a346c90f40458032005400b8951005a187410289b912ce26bc5ec89b1197a1f7454c86d51f56011401f88fd006a353c18b81fb1d9a0e4c1c882f100423244627843b134e28c44cc861f18b20d7482942f1862e26bc5ec81fb1d9a0e441c982b50436316c7e38a2084f326bc5ec81fb062e26dc5ff86db0f5a0bdc179817b0d4a1b7c7d8821b199e0bc407a80f915522f947ef8278a503006400b8015213602ac9d790df1e06)))) (q (q (q (ReplayFast.packedGroup 6 0x3b3c3e4801d124a0c9c8eb532f928e352a8ebc7d50fb21f4c8578bb1171a2efc5a08ad5165214ec9824925904a1f1c7ff859f0b4216543e4830d003a1f543ec87d70fa63b3c7f5892516993fae5a3853b169124969be8b2b15f22d1c15789251c6622dc4a3843d168635545a786f103de2afc56e80491fd53ffe41287c90fa64c6441287c7265e475c3ec8ffea6672e445ae8ae516022b1c6848b6ea65f475c3eb87d3003a39bc997864295632ac457f401395ee2cbc59b8adb00262cb2997c8250f921f4c98c51d7904a1f243e991d726330ca45ab51d7904a41ac3e4830d0fb21f4c00e90af161e2ec45d3810315aa2bcc5be81d521c13ffe00e85990fa63ffa822cadb055e2b5a7b9c8d31c5d3d560ea9044818f031c0474d859ee62c12639c3a907c1040e5a082af161d010608180408d0f2e9c6c28b7c89172d1429a8b4882eb4cbc5be401d8e0620943e38175003a1c0c3a586cd04ca071c3658405104a1f5c3ea87d30fb24c643e4830d03d20a3c00f8327079e368c40085d30ab634b42cd84331d9e39bc245868724a231cc58486a3160d1a1e5978b6d162e482c6c4448b95862b3c56686a324a105d600e87030e961b3413286cb104a167c72e880126321f241e781e9226e007c8eb401d8e961c0c41287d50f521e840ba80950ee20a6c14c87d70d961b3469a8405038e1f6498c87c90f8e0c349998c690b3e1a1c73791d7100200741aa8c7f021a0c2c6d18af90596234c46d88a518f2482c7aa855482eb1d2c41287030a0e1e843d487d50d961f4c98c87c70efe122c999859f0d0e05d29d8c29905161e82147d333051e1b327edc0951fb539a63828e68a723139c1368e9b111a1d628e1d39115e62b7476188131ec20c34611c3a50606308c956881122e61dcc658820f034e06fc1f192091dd61e3c302869498470e9468d82a72222470c49383dd0c761a0c33f815f0cf642ac611888d1f8e450a9d7c2a7074e0f8a1ebc7a307ae1e7a9d6caed0e5a2ba29d5c4290da13d867b08ad6a3870a9c8e14ead8ffe3ab472e539195ce20549b5caf126a71f4c57953378d4e24b40dd86dc9b6b181c6da532d86f64c764178800a62b048c1a24edba62a12526bdcd7b1db5396e2cc92be88df007c2374a5585b64daa0aec37b17ae1e540ae82de8ca303d46a5831503f62952219c7031e5a4cdc64e865109161214999879f0de2099441481e882eb10cc41287030f8e1d2c36687d91002396c0ba93528867209438187c90f8e1d2c36588af08664a049998d29079e34b4400428f851e099415550d38c1639740f3922321a61b4298cc74b1be2209438187c71f2a20ac999828f0555475615587a2905720ac72e9137100214b480f40df81be023a6cbc48323a910ce37e874b0d9a20944578c391c2231a432887711322221a0bac6fd0e961b3436588250ca231a49b38d970656221c104843303d20ff413582651e0e20040ba87a8a55b18fc95652c983de221a8f2c31b023a046c0cd91e4a58b1c0c23c52bf90361f1a785c73f1e154ab6320803e9a3311a48bb8d18a33314340c9803e9e934c644544bed8b3e30ca4afc11d023e02c406e4887a10a1bc47879237233120a600f801b12be1b94366476b8ed21dac01f45cf8fae2e6c29a882917da2e9c7a4870315e615b45b587c9193e22bc1868b0f1652341c56a804901aa03d42e7811b1b26221c0f7932c97db1f5c5cd86590ada151c41487d5177e2fb45b58af325022ee435190e5088e252c5ff84731b4a2ca2940c5a518ad2fb63eb8b9b0c4217542b6854710521c1c64f88af17da2c3a90fc59d0b2e34ba8cec187030a0c2a206c83f081a2fa271bc35b1c6d461e15a904d1d9928f62b985790c4228f28c0c5d5173545a615a92c08d7f25944b1893d197a4dbc35f90d0a2bb1a8c5d044199a0631b420c505f96062e0482f8ac8a2af192c01f49418d460ab44a051259a7e349a88ec2ad22d1442e1929113012a06441079038835b0b940d650d78a6a433c2a88d7101a6033486b4bdd906e2f72874c7e108021ca23abc6a50ead00661d483a70031437e1e09186a1bb18f486e50db88ca426e2c386390b164e742c350339fce4602348c63d0b1206143484ff18d9a1b2c0f3843100e53f7e07186090ac93f1e13681ea9f5b4b4428546c18d82283a41dd0cf0bbe20ea71dc39d007d16b62c7858908be16b2048c1951c75023e04780908127227c0d040918126024401f4fab8bbe1352781c7430a5a1e7a6f0d141073a0f82684c0d503aa0c3c1568dd318d611d21dccb29177215b44198ad507722df46848ca51ffa33f43e5870316d62bcc587935d061a2ec402481fb080a075471c43b996520ad45dc8ba71066151c1dc8b9b0a6a17546f08b0f1c8a37c45b592c1176137862ea8535056a0c447dc8a9d0d463bbc5e24bed9a5e2e349648bed257d36765bc85df172d320e3b88c829ae71a54349852f0b5133267f8858e99071dbc01f4c818d3a313e3ed8ace95632b145718b5b16da4b1c5c149b5903a22ba4d6c7ab007a00e42be49a796620ad458c49738c8a47024a8d363192218ec304810921d124162b185650856215e0718072802b209c00a871396aa19163e98b56802b00545a881058fb62d5a00ac90522ba04146a48014820b1fa44a88b470ba612242ec8b4b1aa22d5c2c8881f192218ec34981852069) (ReplayFast.packedGroup 6 0x7459f85df165a14d459c8d3f0e5a501e3ed8b3aa077073c9b2903a920f25d463c8d128a3b106c483851ca80b1c24a028b350b46389c5a054058c422d0459888191c89500e1d283a90b221a5c1e4903728030f0416f53ff8b221a4a9fec5f301a60dfa9fdc9b1082a029a4c9cc6d1326433a9f8c0e921d94e1615980cf059d4d963d587af0a994d262c984b6a687049c941c2b5108620fc43691cd2709426e22f859721353f567ea830aa2df010433cc12d018d0a8e3028fe70cf219ec1514a358d362f8247dd3650aa5201629a8049138e272c49e888b1102259c8678551238e0324066840705c20fc48a444bb862a4d2224bc56d250504e600f88fa81c31a8c9a1408f81c2023a099c133011d04b6096808e821704e40474107820e023a061c0c3011d02be057808e8037006c085410d80360432087c01b021d115e03181ef08ae18ec3258649236e06b4044917105163bac1828a3500a2071c2c08585011e1f4c40282eb07c612ec21184968977470425d445783de45bc9f881c727ee0c140848cb11022204c22b8821103212ee5a984bb157d4fe657888bb16d112ee56e88bb1685115e8b793f7146a1f6c031808f0fba115c21184031cd212ea9fbc3b101114fc68a18eeb060a0ec47af516f8132025c03193f1020e023c230820f22de3c1a9facae50bbe2b829f9c48916914fc604b80631ebe444a9f7c81f0d294fb631680fb1e8d4fae5cc8ba50c422e2a9f4c0c9219d4f9e3d58dcaa7cb2074488528384fe4a0c2bb8d5501ea2b029f1cabf15ba0c5458953e183ca07128e9d1d316e94f7e9cf8ba6a7bb17a46b04135826a023a9edcc3701be0b7a6f7c5890b1e165c2354779807e1de404e45498f561fcc2a486b897bf0c5c4db89af04f22ffc5ec821b1bde369407d87ab0f5a2f7c7bb8e8f10d94f660a681530cd94f5e2ec86210a7626c44d789b919e632f410d89671c121fdc3148f290cda0d7462853d581d2369a9e9c4470a76379635189a31bc919c6156869b061e19c29e8c1bf04212fae0928bea87070e0c16f53cf855a07547b153cda32e0e8c3788fad06023d7a9e5c195257534f62ea84151a794f2621e915ea78f320c37746538ca62c4a9c7cb1d271e2c629ddc52509314cce2d190cca5cb2af457b928d240a3ee263bc3e507ba061c63b52c188ca1baa1c2c16304d60b6c1c24941974e2df45cd8ad512822ca2925cae7258e2e728d4cb2f157a2cb456d92c7166d46065698b7b1fc62da289dcabf15f20c6c56e4fe3961a2bc49638bae9ef311ac28180972725395e5638ac11c7a2b2a605cb45157e2be48d48b4894ab47e42338d7e92830ab48704925a3022df2412cc7911791d4e5948b7d17362b540ba8bbf161e17544a046539ef22be2307c4a12275007649286fd0fa62ee43eb860f104a19144888c0b0b2a167c3e98ecf124a1f643ea801d0ea6194c3848b6b0dfa37145878b4120de24046aa8b8c8ea7183c3228327104a24443eb8925003a1d4c1bd815d1002304c9e08e570ffa3f8c52a506f855e22a25f0c447189a3552307cbe1124a1bf4307906f16ea1d4c5a7506f8c1e302c3a98b130c1e302c3a989250e122d0c3e987d9124a1bf400e87d520de492a3a9c825124a1c2400e8752a49737145798b8d16824b9456a506f98161f4c9dd8b5698172f84925460f8fb2249437e860f0fa62ee2307cda326662f8432989250e121a6c3078b5915c22b0c57e929b1bea0c6c605460fa6661a6c6d18653124a1c2437e801d0c1e41bc58a8b19088e22745ff87d314b941be49286fd0e12007430793330d36368c32992c115be2b8c55b844720dd4b0649286fd0e12007430793330d36368c32981fb25822d6c57d8ac101ea0c3c82682f6a583249438486fd003a183c999869b1b464b0455c93c5a5be2bfa960d3330d36368c32981d5061e4b049e1c7d315a94b060fd8c0b8092302a5f0c653124a1c2400e85470fa62f843215247a5822bea5f0c9250c8a151c3eb801d104a0ca41bd815d10020b7c16e8cfd2782395c0f5801b17c1039e92380e694b30c141818a590036083a9e0c68b1d594efe3058c7e8ca7194c9dec535215d4ede3e98b9a8ca7194c925c7d316f947d66358dd2a3cb2e4c29a8b74a0532e4429a8b72a0372b0c29a8ac69caf01c4036861506f92956886815d14aa395a329c7d70ca61f4c9db8825122216549d94f599ff2144a329c825276e249438486fd277a1654175935d2042041c08486530c0e2a048148f592035194e9db93bd0b2a209400e89250dfa1c24175935d0f9640849df8587021203a418687d30f5e1eac3eb865323ea13ac925843507ce2be45a689f7150e2afc56e8b43169e2d2c0ea804914c222248f2524b813201c43a8924aa77f03947fc80990a1e140c0388751233d47d69de89250dfa1c2441293b70b2a0bac9ae84050f960c3400e8af9157e2d3456e8b43169e07548fa53bd8fae3faa9dbc6450fae249438486fd003a20949db93b927762bfc3a9c32919fa0dec16f855d0ea54eee49287090dfa00742ca8e150c1d4ee63d787ab0a762d745728ac716364b7c5c953b78fa61f5c49287090dfa007415f860f27654ed658c853b16354ece5c6853b17354df66e2892ca66700743e98bb0a63324046aa51d78d364b8a7ffd333163524963e988250f924c643eb87d3104a1f1c7ff85950b3e)) (q (ReplayFast.packedGroup 6 0x33cca1ec1550f7121fe2ec90ed0a7619b40b787b5136233cc4958fcd0b86224c43f8f8f028a4f5c07e4cdf8fd250843dc941d1372259c395943d26ea14544108cdea88350c4776543fa1424e2aa1ec7e90cd217649c5543b85523f9a879c837190643cca1554398fd250d2a1bc9452836505c9b390f10fd250cc00994358fbe4dd2a19c7e902aa2a749c554318fba4dd2937c10b24de1f9aa17c3a922e550b664192c1020d50ae641803f054e1e82a14d17326e9509ea0b8c6d17561cd454f8a0f14b61fa49b990290bbe435c6c7c2b71b1d5076a0e8b9ca84b508c5d5873924ad508e39a872d24051a268b283bf0d11508697e8815283b1cb45d05419970e1cb45c1541796ee1cb45b9520f96ca1cb45b050f790663bda760c3a1074600fa0aad0f70f7e50649bc90f728364eb418d90f106424ba4186872b106622bc1018ef70e1237148cd903919a207bc0748005282e3b043fe81551fb60da4775872d0b2a2ecc5c3941d16c900160388377000a450a0aad0f7275a506c19092e9063650649bc8833115e1c245b0830d1dee2ea4878872b23363344074903903de371410194171d821ff47ed83691dd6165452c8155170543c68788b04a3370e841d1803f07320e944198ef7241e080a87bd41926f20c343958af115a60c6c1908b0d16aa4ba49c0883305d643dc1d2919b07460e64907d143283e304c4a692091dd60efc291855d0abe483c274541f83d61ff461a810d0b2a026c3f3514390664e0403883770552482442081e1035a444c4ef80c0a1ef2b4c5788b5506424ba4419831b161a0c348a1837721ed450ea0c937915e22b4c19092e906362c3466880e9207207bc5aa883308f21c245b482eb061a4e045db92f3282e3b043fe8fdb06d2450c2ca8b8b283b29640aac44702aa415c29d9372a8335064578831515a550669d683152835505e4ef90390ffa3baa760d419275a506c18a83211d82505c974541b959e1cb4565541995e22b4c190831525d24de4a0bd0390ffa304aa0ac83722ca0f7c1ee81a9055201caa08d2ad1021481615a83171d913a86410876d1d421e7a8fdc0e9230946a637f85250f3d423e3b686f71e5a20846b0cdd927622642674c6770ac6120c91b4cb78b22119c2c34c73834e31ca4b5d0ab255924de3a78ce691ef138c21a47d199d20c0a25dc7b5197e3632219c6b5211d004e595801309761bf447b8b2f126e30e44198af70fa2315c56d8d87064e2cdc55e8b11223a342446d8b2d18f23d446b18b30802710cc47b80130b36481449b8abd165e12ec37e8b2b18722bdc6b0894311ba4b64a088b10886723dc009859b240a24dc55e85a3166a2cbc25d86fd165630e457b8d61127a271c4a188911272086c06a88331662007459f843308e6454c3958b1124320c348fd865f12d529a6419928080272cac5348599166220c425d93670dfa23dc0098b2e94d312ec37e88f7165e16945958c3915ee2d043ee876d166614d48d48a691bfd23de595801d11ed25162cf8cb691ef12ec47b86f9157a505457b883308e63ff464e8ef7194a2c44443859f061a2cc490a81ef166a369c47389011a96251247bd41515ee2cfc55e84bb13e628fc59b86fd10663ff43e492d9194a2cb456d8d87061a2c446d18b310092485464481ef03e607dc8128b3b0d3a1cb409e93cf12da25d429e853f17b233e44218bf311ee3ecc1ca5415a82a0ca45955415a70212eaa07c3252701501e1928303186a06447b553338322043249bc4bb126e2cbc99994058b3e4332999cb35003a2cfc2ec8945928a2cca972c1bf03d124de2a389370cb20074946493789762cd49b3893697971554017811a926f12ec37e8b35126e2cc465d8b2a926f24dc5958835002722bc57b8abd01aa14cc2b685471622368c07a8af706222cb425d8adb002601249648d92926f4ccc25dc4bb126e2f2c972916116554b965889407165e2af404d8b33003a2cfc2ef84bb179650143838b3120c24b9457b4bcb97962caa870d1c5282d2f2e5969407165e026c599853509762ce400e870308e62cfc58885df21c232ec5989215088e15e44a3894b18da2ffc68984050f822cec5e58adaa1c32ce425d8473280e026c5998b2f003a2cfc2ef88330e0614d459a8abd1be21f2457b8da3281e0c3487086a3038e3c2c59d5407897624dc7124c338e0630ca712ce2515ee12ec38192e598722caa712c4bb0e062ce456d8b11165620cc6528b31157a371c19f8b2c926f11cc59544bb96824b9459b8b3915b624dc59a859f157a007459f8b2b13be41fc5888af71b0e07ec25d87db027a2cea49bcb2b126e2ce45a092e5157a207459b8adb003a456c59f8b2d1c4a2cc42ca87db27ca33f459d8b1115ee361c39681fb097636f2712c7dd166617648728947197a3894a03493796722cdc56d8b410fba2ccc97294150b3e16542d08b3516622cb429d8621165628d40f781fb16220c9c49b54159682505458893e51655505e223853b1232251c2bc8c5b01e624d2a0acb4110264b943e5830d15b62cdc59c81fb22b62cb45958cfd157a2bdc6c380491b8e38e45989413880a4d72972d2e5168150466c3911ca81f502457b540d9272154aa04cda31f714b96a048b39166e1a6c00e8b2b19ee166c97285a316694b9659786590e1226d461c8da325c9502e38487c8a8132cdc04d8b33165e) (ReplayFast.packedGroup 6 0x4c2ef835b1dee506c1868c6e81ef1efc3f483cd01ed05de0d388370f1e14b46f040f782ee1fa407b941d26ea0fde320942e81ef05dc07b872b0fd220549ba87dd104250bc9b9879f0c3e17640aa8f1282ef03dc39587e926ea2084750942a81ef1fa4a1880f70fd2055437f920f0d021eec4dc8967135e086c00b937926e605dc01f87f126ea1db441091730fbe50443258477283a5084a0c8ef107ed1fc63f480f70fe105de3f480f702ee1fc630f942882ef05dca0e87e92842055437f920f0f7626e44b393730bb219cc07b89af0436005c9bc937522e61f7c324847728320fde428887f27ae1cb450b41778ede1fa407b8681106e50449ba40f78fd250d41c793ad0fd2055434087bb135e2f644d888ed002e4de423b82b5135a03dc76681f726ea2eac39c838f01221fa43ee83a926e600fc275925706be4c5207bcbab0e72285c23b838f0fd24de4048816b07761f749b987bb024a020c15a89b1135e23b44958bd9068a0d2c76682f50fe20d7c0dc80f702fa17142e183f702ed26b63f4937908ee0ad41c7809126ea1f741d49373007e13ac3dd89b1135e26b4476892b17b2049417a8345069605f43f887170b8926b63968a9f141e296c39a82b5136226bc476887917b23b340fb81f328463bec3b8c35f06891a063f48681074e4dd2340c7e926ea0a9c3b886ff241e1fa40aa801726f21cac3ee882122e61f7c85593730c3e14543408a310d0614b4a0c83e10a760d548b287bb21e2368c4d889b7135e24b462a88ed199e086c4d6905d208606dc94482cd1fca3eec2b9857717562cdc05888cf888603ec94146818fd25074a1085d91dc61eda23bcb3b0e5a2cda00bc7e9002e4dd2048c7370e662eaa00bc017074a1efa00bcdd5002e11c43958a2d01221bf440c8ce30f3e1e842868681259e50da048c017012250643f492e9145a187c3ee93730a7637549d681550f7626c44d789b919e632f4495821b12ce3eec2b98fe10aee10f407488cf0dea27340f792ad283a508493d85d91c123c9c92285c30cd2324c7c7847721e23e446454a2d8fd21f749b98dd5102245cc409881f1032507497485d9145a50f2048cdd50fd202449ba87dd14624dcca0e85d919be4ba4a108c3b22e64914a2189c698770b9c7ec8c3a99bf20648d88810812302448cb87be812302443df4cc986021bd2528c6390c7a00fa048cdd51afe005c3f4809101d2041ca0d92c10dea1bf49d6815503de0bfc18092e900921eec4db89b9199e33e4111811d053e06641f1882126e902466ea858f0fd22734048803f0c964dd2048c58f0fd219249ba4017a41e005c034c76f0119005e90786ff1db6005c64192d7007d005e028941b012250643f481550dfe3324878943914a24ba466f8a15002e1014a0b853300d1337e04887e902aa4eb437f94211ace26c43df8c5519be1cb45048b3a99bf1fa4a208cde94a329440098e812839332666483230f7d33263f48cc9060a0ec49ba4edb887a483c04894190fd2055476d941d1ebe4ba4a1087b9135e086ca1f4f5fa83a503c8788e812872004a76dc52f0dfe1cac6ea879f106e1efa6eac7e9079933263df8cc908ba02443f486ff0e563b046ea90f3032650a26eac7e9268250a2664c7e90dfe1bac1e6c76d26e9024637f845f1aea0244084942c81231fa439580910dfe117c028941b02aa09f42c7858b282e187c2cb859b283a4ba440a85e9215226c44dc87bf18da259c649866921e2145406a8eda81231bfc22f8d750122320c377820b05f60c040448dd51ebe33248d485250c9220e41e687a2a87b1fa4a1e538b8fd21dcc9ba4a9190422a428f7c7e90cb23a04974835b0bd2511a8dbc7a10a0e1dfa740c7e91d021bf48db94170136512c9b951b7a8361fa49c587e902aa0abc7408709241e3e5c9d680490dfa37143df82bf236e50642ca935d04061014810937901d2513c5048c6b23dd513e5d58a5b153e2ea439981fb1912369c6c988e101a2032c43c8f90a8971fa40aa8a9d28353a063df88330fd205549d682bf0cb2506c53887dd1d024dcc9ab9419194a512aa26cba90e5a2ecaa25ca9d282d511e3f4815528422f329abd41d0bb243c41ad82af0f7e46dc9078ffd283631bca0b51b7855e46dc3968a0917664d5c46951b78a762eac5d490e51346251a740c819283a1fa43ee93730bb243c41ad82af02aa1cac37e876d0f3e1e8437586ed051610f428181ef007e46dca0c8c6f0c423a04a0b937922b650de96c938ca36f1db44d491b7285e4e32a19d4330dfa50daa19c7e91b8a506ca23941701364dcc814944b21e20354a198f83114a24e48675433a88e50caa25d447013640a43f49373282e506c5d48dc517561cd454f8a0f14b6420419494190022483c223944928664de2a24c5df01ea36047a48947056e31b486b54478fd24dd42cf93ad0fd2277c9bc941b175245648ad92bf21e2483c6e38b830c7637b49ae93611ff2181471f54338fd24dd4a0b941b1066308c3ef90f12866004aa13c8131b8a40a43f49373282e2eac3998735153e283c52d9421169a4dd4a1394471b9e4de461190f0a88f0c643dd89b118da24b486c90cf0aa20ad415b80d31dae21242519446a84f505c81487e91b9e43c461193790632509c6724c238646308aa23c89902f1511602488fa90ff2eac39a8a9f141e1fa443f89652887))) (q (q (ReplayFast.packedGroup 6 0x2eac39a93750fba4dcc2ec87f712d61ab4041862320a525ae5d5800502ee1ed44db8bff238a4eb2356cbab000a05dc32d87e90432507490787b5136232f49ba87dd26e617643fb8735002e37144db8bff1bae26e44b38ca30d5a393c33646ad8fd2001410c941d26ea02443da87dd26e626c465e86250fbe50947e884768cb729c410c941d000a005c6e28ca301221fa43ee93730cb650643da80bb8c42176405d465b800a1ed4395801710421ab432d87df08ee0864a0e87e90fba4dcc2ec80051b8a26c44db8cbd17fe193c87889650ee62a447978811282e0f1429a87f892cb44444108177002e37143f48019007e20443ad86db03de468c9bc8dcb27591ab632d9111043250743f487dd26e61764410800502ee149400c803f10221e3c677941b021226149bc835506322f3232dc219283a1fa43ee93730bb2208400281770c3e05bc28a850500321ab4a0c8129054e0554a2387b706aa26e432d83e08d5b187c2b68db30cd206244b2896319e632f43dc87f7061a1ab20b7c61f043250743f487dd26e6176400280171b8a328c048872b215604a4a0c87b5017726c44d789b9197a086c4b387f704b602ea094c64922ad02ee495853b0aee4f643368673125a170c0b780bb1ada0cf409442198e560864516852f12d629c2516c219000a483c3da89af043629c430f81770fd21f7431d93731b82506210cc837000a05dc00b8dc50e561fa453887dd22224dcc10c920f0f6a26c44db8cbd17fe28b4184803f0032069c639881106aa1d6c3fb90d1123e174ca0b93ff283128b6002817704321fa4a0d920f0f6a26dc5ff8ccf14e2444441b80171b8a0a7c9d681550092088c0f781fb26f20e94408938b06161d6c01f8109123e506210cc7e914e21f749b9941b106e00140bb80171b8a328c048872b0a5e4eb40aa87b7136226dc6368cbd199e28b414f82a9135a505c86885df0a6a08646e7892d21e2308c9bc81fb056a088c04f912c945b444441b8309007e069c85d8c72843326b4a0b87e9028601cc06993fd0a66433ca0c93730b2e08624d6cfe721fd224e2f28e9082ef005ca26402da0123f9a002d41b1126483c3f4800525d24dd4a108177054e4ab4154829f002e05549d6802d21e21f743f5881300921eec4d889b71256333c75f822303aa07bc5d4942703f63f9c9bc83a528221e3c18183d90d29224e3f4800525d24dd4a108177054e4ab4154802d21e21f749b987eb102614bca0d88930d1e3f9c84a94169127487c2ce89ac82ef1fa400292e9002e00b4878937528421fac409872b0612224c956803f034e05dc34b87a90e16487c2ce941b135b373ca0b417790261fa400292e928421cac00b937511260c2401f83a928224ab40aa802d21e21f749b98dc502ee14bc23b82af2206505c32e87f12831224e85587750a5e1c2c3d047f18b2203942c3402d805a4eb224ec03f0613149c548402d8fd2001497493752842204c0168c2326f100b63f4800525d24dd4a108309005a005c5d48bab0fd205543ee93731b8a1274a0c865d8a762f2224ec1fb093a24b4919897b071e372c3ad8a30893b18ec3ee865d20510c263f4800525d2005c0aa93750fba4dcca108dc50e5a2ecc0fd8309093a24b429a853b282e506431d865d99221644074858705ee10f467088e4893b1fa40aa8ce486131fa49ba802d856a1f7c23b40058fd200b400293750493167c9d687e913be4de400b94330e5a2ecc0fd81552836456c8ac920f21e201246e381d52832504c71c4005805a204c00b872b0fd24dd43ee9373275a0554124832704063f6c2ca9419000a4d5c43f40058406165465583a525b20c9c3ee800520724cc452c820f00e6204400f8d370ee61e2c25f855d0abe13a2124d41b283a00b43f493750fba4dcc00b8dc526f20c2487890730b2a506429d86211b120922184c7e9005a4dd400b8e8104931f7c712402da82e1fa400b809b26e614d46e2941b06121c2490793ad0fe243c4016943321021cb420a94191766377c48c8e48805b506c3f890f106124eb4384920f282e1fac00b87e9283a4dd4124802d128509263f890f1282e0c24384920f0fd2005c04d93730a6a1fac65185531c8e03245d58a5b153e092439a81af21ad00b6474889110261c2483985a50092055449c893f11fe2474016861f0cba197c23f811d087a3812016c09b0c260ca40aa93730a6a371439585c1093a1f7c0098893071e0e941d383a910164de401682b50d122fbc0808ba891271c2483985a50652224c0d693af07c600b43c686491021224e194864b10221e2c3c683dd07c645940c284e9242e163a3f8c3090e12483c9d68049282e1fa40aa801701364dcc29a87eb1946024406a87f1258e2a7486788fb283a2eac54f89391286197c0ce873511fe22448078d6d0236224c0a24309a82e1fa44098309283a4dd464f90f123de21fe3ef80128613505c3f4801701364dcc29a88131b8a328ca19872d0e72298c5538bb30fe243c423c830921024de42d19419241e111ca2447f1802e50cca0b87e901364dcc29a87ed1b8a1a049bc83270022483c96393ac8d030ab46668e1c879b1f9400940f786563bda00bc7e926ea1fa407b92e9002e50743ef80130fd203dc97486fd1d0243c461c87be802f1fa407b92e90dfa20643ee9373002e50149b38e5b0fbe505c8788da32832) (ReplayFast.packedGroup 6 0x1b8400e80131a5e1f7470587030c6a209481c8cd127063baa412d18116022bf457d8b050022177c6d646358d4618d436a82bf055e49748c0892d12da245c09e8e4317222b2c3df8b608dc3007400987950b32167c697881b0fba0d9c00e8af115c22adc9fa86e124ba4952370cad70f9215c6775903919a21c0c9c14367861a0c941938c0a858f1a8c69782c706ce22a44808ad9156e37f456f436780260ad456c42c78d461b5400e80131a5e1f74163836703f60ad4454889d12022ffc24b861f10221d6c9064367803a2c9c58a8abb14fe28ec58d8b170bbe1efc63684d5082a0d9c3e442c78d461b540098d2f0fba0c3441283291b462294454889d0f6224e44808bff11d2125c6be861f10221d6c2b88b2715ea3d341638b1a8ae307ec2b886e0904b1a8c36a8b13056a4b8a3cac7db0b32167c69785a310361f7432c8b5b16fe2db45628825170a25ac2ef87950e061f2418687df00262a7457f8df1168d25ae2cc8965803a2e2a412c7db0b323b743ef80130b32167c5b687dd16fe168c5ad86590bbe25940088d27082a135449e89c70ff60d6c41249658fbe004c2cc8ac50b3e2db43ee8b7f1036454c1868a9d104b4d9c57f479580224492330c7f913be4b64101859500622ec457987f913be4b641018595006219845df40318dfa20cc1938fdb074a32ac1818a59041e2044086878d006119863fc92d90dfa37141018595064e3ff45dc8ad5171a2dac2238661161e04f418d896d12ee30a446e86dd141207bc89c80128cc31fe496c86fd13be3ff441983271fb6080c2ca8bb916d62e342238ad5174e371400887e9100a0e648cd83a30f2a450c0d6941f10820b841aa866103de30d4a03810d011d1986223905518ba25ec65e89a10cc21fea402cb8d17720c9c81c8cd114b207bc10781bf01d23aac82b923f27651fe60088b1f16462c4c3fc8b2915b2501459091590fbe209487747f990661fe437e8ef7193e2b641868af5027a25dc46e8a091a02004a3fccad916422c743fc8b15100a251c59488330fba2c6c8728b190b2a1f7c12487cb104b004c6d18af5061a38da402cb1d16421fe458a869d147627bc53f8d031256429435c8dbd1dce274c0e381cd08122bd459482491d561f7458c938f00262c6c9dc8efb0bb2170a3fcd15b16511efe024897b21c11afe9a2877e8d5b14ec31680f30aed19ce2ef89928cb717bc5e6418b8c7a3262048c50f0efd005e36e82850db100463df800582ee005c6e287e901064ba40b78005002243c432d920f012216542cf9419283a111c740801303164de41938399060a0c0c07481ef189a15ea0c5c1770cb6483c3f4808325d2001404885952832506c00890f11b8e4eb2048c65b241e004487887e901064ba4002883302ee005c6e28ca301221cac48893ad02aa4de40fd82ad0ce65064652941b26ba01240c5902126e603a46d38c8911c2075462a892d0eae296c54f8e8d0a863e42339c7e901064ba4419891126f24eb432d920f002243c40bb8dc72835196e3f4808325d23ff40024011800a1fa404192e90652004490784778b424302008c01112962ffc3f4808325d200140bb82492832111c19480171b8a1cac36e93ad03de07ec9bc919b20710046a0d81770fd2020c974800504925064223816f00223b149bc42498b2a3852008c7e901064ba4194800502de20cc0bb872b05d6466c182859501d23f0ca0c400582de1fa404192e9000a05dc00b8091282e026c9b985df04920ca4008941d0cb6483c23b8bab28364eb40aa80490ce6222445b891912c625ec8e390170d6e50940fc8f7b04424de40e38eea8ce71fa404192e904920014a0b8329002e026c9b985350bbe37143fc465b8fd2020c97482490652505c00b809b26e614d42ef816f106600146e287091c8a11e4a0d941926f21fe488f44778e5a2a9c39c8011283a1fa404192e9282e005c04d93730a6a177c0b7800502ee328c04884151c8e2b3c49c893f18da24f447f891d12c63f342e0866912464eb428c8db9094900463f4808325d209241949417002e026c9b985df02de05dca199081002250646df920e8493505c3f4808325d2005c04d93730a6a177c0028dc521e24dd43ef80130c9e0abc831416f8fd205bc9ba42199c2a4d720b7c7e901064ba43ee93730fbe004c0b78219283a1884740941921e2165483942198fd2020c12492e882df1fa404192e90c3e1f7c3ee9373000a005c6e294170bbe14d40b7941d28662904396920f082a154449e89c721a20d549088329020105be3f487dd26e6505c29a85df01064ba441987df0026506c00281771946024431186250c423a04a0c90f11c8a0ca490786bf275a05543398049100a31647e88355284a0b7416f81f9038e0324110882526dd020ea0d87e926ea001410c865b241e05dca0e87e90f6a26dc5ff89b912ce020c39686ad0e7226bc5ec89b1197a005c6e28ca301221f744109373017650640b7861f0c4a1f7c23b8fd112ca495c3b98811071e0e949bc831903fe3b320b7c0911946005c6e28005043250743f487dd0cb61ed49b980bb2832343c41089b912ce26dc5ff87b30e5619a428a816f12ca1dcc385879e8d5b50740bb80171b8a1fa4222851926ea1b643ee84fd1a1e19a2041c0171b8a05dc32d80050fd20864a0e920f0f6a26dc5ff8dd71372259c4d88cbd1946)) (q (ReplayFast.packedGroup 6 0xbac39685710c7620446f68d6b0b124d9c47745718e5a05dc40d802305d6012c3ca801d164e15c458b87c58fb61fe22b8cb150fba2c6c2ef857119991e5639681771036008c175907f0fbe012c31a9367169d18d600982b50daa475a17ec53b224105de3ca82fd169e1f743ca82fd0e5a05dc5908b0700962bac00e8635176e1f6c51880111b8a2e149dc93ce85fb1cb440d80230f960c340bb82fd0f2a1f7c009804b0fba1a6c3e2801d0c6a1f6c518882512222c5458d8b19164e2c8c9bc86611d622812488c91115c62e2c002912892231a6c9dc906f113a22944808bff11a6244456f8a0916d124462238d811a3d209657a8afb15724f1456b47c59036008c3e5817706551cb60118709257d05de17e87951036008c3ee87db257e24440bb83af1022187c31d870912222d1c5a4853b122237145a7891111524c645a14177a55a50441d88177007d0bf63ef8da30fa61ebc3ca804b0046206c3ee86590fb61f7c00982af160e2c2451b8a7b16022c343e589110e5a04ec55c8ad720d62d0c17e83af14622d1c41287bf1a0632f43a48d150ff50bf63ee92ad28220ec417e8ee90b12149c5a3868f0d2e209430481aa8f2b008c866404b8046206c3ee8b9100962c145a687950fb61f143ef8811002618ec1578b830f964f9429d830d15962c7c57480f5219a2ea49be81fb25f51f165a6802315d24f9458f804b1f061d6c3ed87dd17222c143ef87d300262ebca19835b219a1f124b2c1a7007d1f165d58ba91b8a372c4bd8cbd130e268c3fd85b30e391e565a68635874e0ea401f92ad0046149c1e48e1a82ef149c9c9404b804641fc5a6402380964d9c3ef81770b3e1f7401183a50fa6168e89d8c0a804718d402587df002605dc1c785990b3e34bc3b686fd25ce1bb418681ef00462aec5658c81230d008e31a85990b3e34bc2d18023162e2c5457a8ad9258e2c7a011c1770c6a1f7c6d187db00260e3c2cc859f1a5e168c3ee8fff00460c541888ad680472ac407a802317e6448447088e71b0a1a743548c6d18aa3e5c5b98a9f14b62ba46b18847223a219c2ee8f908c6b012c0bb85990b3e168c40d915306561be41d38c3a89ab1a6c20a8c7b20dd012e2cc804b0fbe1354562859f16da1f745bf85a316b605dc1c78d2f12ca2c640098b85149e280c5498ae300920c540fd8f85230e238447286a718da333c370822104a2088a26ac599009646cc0bb404b803a012a1b3cb7516b22dbc9058afd055e0eb2025c17700960ebc1d8803f255a206c3ed83a50fbe004c2cc859f1a5e168c3ee86590a4e1dcc8c987030f8a3714516879506ce2dd45bb8b59151e292c5b78b7315c21efc31a896b1a06310a1b3c795168600446e28367082a1ae44ba8c7910d613548e98e4927e90d9e5d48b91153e296c5078bab15d20d9c3df4a2d96f62da45698baf1fc604044ab838b274a1a523cacac715822b0c5658ad3145a2b3a025c7df02ee0e3c2cc859f1a5e168c025879511c224644a3897b195634bc66f8adf156e37f45754cdf80260ad47de93e31be23222655c4970fba2c5c58a8b1b157629fc4f78b21088e18b4315857901de2b64024847d080e0fc436e86a319991e562cc87df0026167c69785a30f2a2c5c58a8abb164232ac666c7db164532ae3ee8b1b147627bc53f8367126b1f4c59347958b321f7c0098177071e167c69785a3056a1e545b18b75159a24b43ed8bb327521aac57580f50fba2e4c5098a5f056a1964024831517e6239c67c8901023a046c7fa814b019a20fc7f947958fbe004c0bb838f0b32167c69785a30fb60ad449686a30f2a2b3c4a780f511d20bd418a8aec809716643ef80130b3e34bc2d1804b16c22ea458f8acb088e0ad46c0817d90b6251a025c5990fbe004c0bb838f0b3e34bc2d187dd0cb20074655869b009631b40be8935162e2c6c59384151f5524d632c85990b3e168c0bb838f0fbe004c655804b1a5e0ad442dc7db26f905f68f48b148097007469787dd11c224644a3897b0fb61e540258ac1162a0ad45f9831515bd012e7f084970d36111c2bc80171c86318c9b8817d10da24d442d804b162e28b4593404b888e0ad46f28d81009532ae00e80131a5e1f745b18b751642474c20a82b524a2328e3ed8dc482ef1f7c0bb4c99960e2e4c5ba8a9d159932268f88ab9062a2bd263acad715ca2b8454e8ab6989b221c61d8099012a081c96e930907fa3c8261dcf11110d2a9e5ae8afb16b22a745604a719bd65042520cb9516ee2b3c5848aed06362a72516c5df0ae11e565b28acf1bfa2c8a370c5df21ad15c620a872d09aa31d453243678bbe31b465e89a30576435c163c35d0e6a1fea0bbc0130f2a1f6c2d1859f10361f7400e836702ee2ef45d98b9516ca2ddc56785df058e1c0c3e4830d153a2c246f88b50858f2eac0088dac82ef0d9c009859f10361f741638b930dc22c1c0bb82b5164211e4192857082ef0d9c2cf80130fba2e4c3708b070fb62d3c2cf8b750fba2e4c2d18b63003a2edc6f88dc5175205dc71e46e1959a2dd400e8bb7153a0c6c575436790361db4a0888110dfa19f483d42c7803a1e542cc859f0b46206c3ee8659058e0d9c3704993958e03545b7496b946e27ac53d8b01161a2bf455c8afb0bbe04ec3df8c6d197a268c3fd82bb0e6a435a370c6d50f2a1a8c32c881b0b32167c2d187db058e) (ReplayFast.packedGroup 6 0x31b44968d8917f60da400941378652011409b903919a23ff40a2c24d018104de19483a3026e3dac1dc413786520c1c889824d037e168460983c319f901165798b6b028a2b5409b8b0f16ae0ca413b8bb10b9e2ee434d8c19008a245c614888f03de30d481c940707460ee60869048808b04dc5878af316d6167c0a28b5704ee2b542e78bb918322e9c19483b926620b9c5d8869b171a111c024847f08fa1454202801d1066145c96c8bc51fb620143308ec107463a6c3b4868922860114039855d095a13a21dccbb117721a6c5b58b8d16fa34bc81183b90972251a2e7c329270109de56a8b6b00862ee42398c18826f2b542cf8145057e04dc9698b571a5e2df45c68b6b174e173c5e293dd1272086c53483b8826f2bcc56a831b16d601240a28b8d04ee2efc00e8bc5026e2ec40ea813d12da25d44bb8bd919f2215446e8225053e2d5c419866101ea0ab45f9811d05960e3c7924137803a2f145798ad506360afc5b580490b3e2e9c0a28b8d0e06197c395888d16ae20cc23987c71652190c6e380f511c2239c5dc8cbd19f22404443811d0236352c78f819901922e6c2ad8137002647f495e86650ff5197e3818af315aa0afc5b5859f028a197c5dc8a85110e3cb40df81e904ca19bc65a465f983211cc5ab464395e62b5418d82bf028a2e345b58b291b8e03d41568bb925920bda13bca2d04ee2bcc5b58ad5009205145c6865f10d6190c3e0840508f9197e46d827715e62b5418d8f0b038e30ac3f1801284ef2bcc56a831b16d601245598a231762075400e8bc50cbe25d445e88db044a088408981ef04ee36f45dc86fd204909de13b87370e722f9a32fc90116d605145c6859f0c861f8476793b30ae5190e21e844725c22ee228bce17040630645dc43b99772026c9ad4145803a190c5be8af316d62b54024859f178a4f7c28b8b2907720afc15680d50d0e1d4c3818145002620941ad88db11ae31e44e3855922961fea0a2cb7d15aa0354594831527be2e9c5598a2306661f945cd817512823c2447d81c703a224e44a1819d0cbe3c2c47f8891201e17045df811b028a127c7bf47538c860ee415f859f0a2e2ca4156868716fa2b5406a8af3062a4f7c5e28ba70ce21f945cd89411e12071c49e8f0b138e1fcc3958f2d0ea62ee2338c67100250ee628b8b570c862df42cf8b0f0f2a05d41948b6b1be220cc77b8bb117720ee434d801306d2040228bc64316ae145c23990228ce30d6c7c4451796ae0c9c321859f27be2df45d38b6b15aa2bcc28b881308e62ec43388831a23630ba338cb7d161e3bdc3ca8bb91dd605d463d45178c86167c9ef8bc516ae2df45798b6b15aa012433888891062145c5874831864e0c6c06a811b0ab203a449e8895138e193c009451796ae0c9c321859f27be2df43ca81750aa211cc4198ef7127e2ec45dc8eeb17ee145a3cad18b013519c66368cbd0ab2032406a8795161d190e321859504062d5a321c5950c8619c451c870321851f3e65380431c2e0caa338c643086210a42ca8ddd0cde1f1a321c5950c8619c48af858b032640d49d346718c8619c45ab82198b2a385c10c46718b2a138c71f93611c2e2d5a321c643009716548af858b0326012a321c43d15e62ec4594859517962c3c321832b1c2e2ee452e867112f5190e2ca8fd319723fe49ae459f95e61f3c5b588310c8650142cf8bb913be0bac56a8c19179709245ab49df8f9e2dac579864317962b54a028bb913be30625e5caf3161e190c5f6870317620754a028bb90b3e20c43e78b6b0f960c3456a935d0092101471c81fb1652277e4ef8b568c8720c45e58c9d1886026c0ba8bcb0f9e30cc3214c43988642045ab4c4390622f2c17587cf16d62bcc5dc8c1915a92f2e5be801d178a20c43e78b6b15e616645c68d2f15aa2f2c5dc809b18322e6c2ef8c43161e11e419287031dd62ec48118c7b838e1a6c7164c43803a2f142238c4316ad2f2e57987cf16d62b5402485991a5e2e345be86fd23162c3c96980d50636221c78f8405179603d459492d916ad1e563ca87f698332ca45c68c190f561ebc96f4c438bbe0c9c18d8a9d1ac6004c49c8895043638aa60ccb8d165203d422381fb1b02415c4a787ad11d2279a079c0f301de2f42558cb71153a2b22516c01d1789265e4cb8f3e940b16848da49e7971a4abc59449998a6a268a25ccd0318da12e435e496b81d2346a477c59f20fd209e52c830501324d02412c35b1c39129660c84a490373b0471a803e8f2b0d54022475586420124645472d85c2079c66a82de8c6b1884413400781b6001c6e6443f887e0fbc818811508f91846315862d10d9145e0e389128703397c1c085168ae333ec4f388ba8a2f397c0f382e31cbe079c3088c8f0ac21b4221ac6230bae145c334406180e21d5403043679c9a4e320e1cdf3225e497a02dcf551c51012e81a8501086a159a011c0231866016c9b3804a82ef01cc7f3868f09ba158a025c05b1036008c175907f0e5a15c40bb875b009600743b387df16aa004491887f90c6a2d3a02dc72d0ae205dc3ad804b0046206c3ee87df0fb61f4c40492bf00261e543ba87730f021e2c3c6803f0d1e1a5c0d390c7070e2d1c8ce820f038606fc1388fe724b22d3c1b3801100b62d0a3cac76d02ed15c640d802302ee396c31d87750ee61e2c4cc41778046206c3ef817720fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x268c5da41b7972e20545c740db8f9a1f74006843b18aa32f41ad87e9055e38643fb872b09a6174c9a38a451d9606dc5038b8f1d261a24991873510f622b46b68f2b18560b340e38f2d1726268c0648547201602dc202842f0aca036c5ae8d670b5626dc2b6891d0a8a002c6dc81da8d131f7445e81b78fba003465e835b0fee3b2c3e68a450fd24d1c15f81b707eb0c747b041b786b632f462c8a0b14ae1fdc2f285471c32134c21d88ed18aa0abc61582cd04b2219443088c710f606cc4968689036e2fe4202842f16be1edc4db891d08fa001c11b804907ea3bea23ec8ed10f21c5449841b38b6a3be40d991e687eb0fd423e47cd8fba1abc65e800d0f9a2e5c5c7881511cd1f363578cbd06b61f342ec888e8f9b1f7465e8d0306b61f343fd89bf0c2e1f6c68749bf997a0d6c3e687fb0bc617945058a570fba10ec4c382af10c21f6c687869d125a16cc77c898f84661c8a3e6c6af0f9924c677d8348801b24c465e8045001a25061ad888e926300343cb80450046291449288c118aa24c433082e70f8230ac5048bf50bb22b92498c7e9008a008c3cb82af06b6315446088fb1026174c4a0917f124a343c4c780c9059a0c349738930931f0abc1ad8c551182011447d88130ba625044c7915b0ad226fc37e8ce3246e140c04c9192937f1fa402280230f2e0abc1ad8c55118223ec40985d3128245fc49289311a1d263e3f4804500461e5c157835b18aa230447d88130ba625048bf89251a1e1db449849418b2a38fc3a787ca92631e5c1578b49169e24a629d89a2924b1f6c02248fb808a003465e88e78f9a3862344c259231e1a22460c0450f2e003465e835b0fd2008c9a3888f8ff61f363ed8010801b00343cbc7dd008900363e68c55197a0d6c0228797001a281c4478b1b14a60d6c3e6804500462e3c21d8c550fd20abc9a385ef0bda16548bf8ac7062240bc5728f93275222f63ed8b94801b1f340228023111e1fa445e93470bb216542d08a5714162c745c08ac916be00345cf8dc715cd003629d82af125a31541888c2b036e071c1ad902f01ea1f342d085950d5e10ec47686d50df21b3c2148f0f03de369c473890109f21ab48189283001922f662a87cd06b6011465e87978ff61cac327881300461c0c14790e3061a1e5c615488f808a11cc011870310321f241868b4b18aa30ac0e38f0b055e24a43e6843b197a0d6c3f482bf0666290c56e8a1d16a2302c55f87fb0e661654423902f168e4ea47c947cd98aa32f438187c70f9a204c1868e1918561cac3cb480597de07ec60047c1857e322456c8311156d1e5e0e386cc8f2b2d242398b1a8ed32b0c3b4831b15c11da61ad82af059a30ac15f8a091e2e4a6a3a9cd9b0d951d3e18689be88772a1c3b48a8f08762aac62a8cbd06b60abc3a98c2b14ee075454f847314fe071c419807900ee01d402b805300aa2acc8a7802322b62a6c54585d914ee1fec0ea872b153e1c0c7858f2d194a495c54493d3152510ee62a805700a601dc03c805500ea10ec9018fa914ed1cee3ed8ab28877453c65e835b18c22a6c543843b0a762a4c3b48a8f0b2231541ad82af0e761d3c0648d510ace3f9c21782a91566324431d83092222161c6a7942f11711d3e3ca82cc8e7716443a7888d1fce06a43cb863b156510ee3b48a8f00f201dc03a805700a6015462a8cbd06b60abc496843b1c321fec40988150ba62acc5438a9b0f2a30ac16681c701921a1c6a8873b0e7e223492b81a90d462a8c37b876d0dd61b3c1fe846922ee4b4434a473b9e5a1eec4628e4288771cac157892d0d5e289c03c807700ea015c4ed805300aa23b462a835b0f2a30ac0e381b71e5a2a243ab89a30e76263c460843b17c91e5618e8a768ed331543b480d514e51da61ad82af059a1d4e539831b14ed1a2635990028d0f10bc2ce856687db0fb47ab44f389a2133c3fd41f1808a2f0c19087bb136231544238f1b136e24744d780491566288c5378f3b10c235b4465893109e62ee40f881c70d0d07c619087bb1362315478d89b7199e012499c8ebf04422f940f882a08d0f1bdc796874b0d9e2f14202881509dd13ce15791311df2113e119826687f301c4036861a87df0fbc2e08f3f098a0fe4279841b1e32113a33ccd951b4d19be0228af3063a2f0a32fc5610ab61cb2007c6f7001d0f4e16183d28c87200488080e3191d167e35085178576229225cc84910c2226442183eb02f105360a6814f023d058e135816300e512b639b912b202111de760939887872e542ef8b76877314a413bc42d093504de82f8b7082271c1c64d40a99c1e19e2022c0450152044c5878b570e0e30e2089c01d178a02a4022859f15e62d5c67b847322c2168459491f115aa2e345be93df055a03548308f651d9e0d6c1e640a996ae01147fe8bb104ee2ee434d8af3026e2c3c0ea859f174e2acc5118a6f16fa026c5cd892502ea00745e28ad5063602a478482b3056238b449f8943082e103c5fb88dd1086198c089886084ef2d5c022827710663d4213bcb8d15e62ec409b8b0f03aa01142cf8ba715aa0c6c00e8ffd178a2df469780a927ba040c15689390fca2ca410d8b9b064e4fc444a4137808a04dc38090c4826f2d5c022916106522ec45dc869b15e601142cf8ad5026e2ca418a81fb08ee2e3407a8ba706522ee45be8d2f0136249482b8ecf1abe) (q (ReplayFast.packedGroup 6 0x49c43c8be28a8b2ed42a28bbb125a1cfc34d8bac85e31f740068b9701b6207c47682f1013213aca0887db071e2eec82d822d0d110bc606d881f001a00fc57782f120f64aec375881107e319f467442f1801a340c37b8bad027a0bc2189c1db0f2633a428541db903e18ec5188591192243fc9b185870ac606442938793257622e20e2c5d3103e1d9c3b687730eea1e14956803f0d2a0694446937c818b036c3ee800d055e0afc0ed80c50eda07145da854513461f745cb87730eea00fc956876d103e14d45bc8c910b22061434b852f0fe1071606287730eea00fc3b681db0e1a036c3ee82af062607141f888e7002a156e2c8818a87e3036c3ba8773007e069c47580db0eea4ab43b9876d0eb61f744c38c55197a0d6c3f482bf0fe2406c18f93951856264c06a81c70426004460885b30ff50c4e062876d03b61c3406d8c5506b61fa415782bf13464df45a7871504271dd495687730ab600fa0e2c0c50eda076c3ee8feb038a34bc06d8775255a1d6c40f87dd06260fc44d6893704250c4e38682af10f2150c29d831287e32dfc5ae8c67158d0c4e50180db0ee61dd401f81a71a5e1eac0b592ad0eb6207c21d8c55197a0d6c562831f272a30ac06481c70626487c5ad91c9136e2ffc36c86db088a0fc457143138d2e15943c585d30d9a00443fd40c583b6036c40f87dd001a31541ad82af018a0c4c3e68811282228c42a28929134634bc3a78fea92531f741ad82af057e2d3c85586770cfa2bac18e82cd1f4232622a2c545172d1f3606d881f0fba0abc1d283af0762203401f852716921f349c9859111cf2d3c24589a28f9b2d3c4948b46870f299c50d8bd0862703140ed80db103e089c180879f0dda29c429393f686031c3406d881f0fba32f4681835b0dee1bfc00882130ff61b042f185e5054a50444e6820b1fa90a9621d88ed071e0e941d783b120b60bb401f8231045a04942758be914862f3a113c63b146204861d783b114aa461418091aa818b076c38680db103e1f7465e835b0666048431d8a31044e0a9437b801104261fec2e985df062603143d283890d2a0f2c1d940c581b628c4189863b001a31541ad82af057e149c296808b25ee44445e38c2b059a03242b480c48627036c0068c55057e0fdc0c88bc71922031461542a581b628c440f87dd001a1fa415f83330f423214967803f07ee06445e38c911815089e0ed88ed01b60484518838f20b608b411982ed0c76207c3ee800d08760d6c157828d044e00543cf91110752149c8ef428d930e23b45338a1b172e2c945da8879024a049c77d92830e660382113c0db024228c431d881f001a315415f801522220ea48ef83090a4e0f2c34b8c450e163b4434a85910f9a47b2090c1db0e1a036c40f87dd001a10ec4768c5506b60abc09089a3125a1aa4355822726fa2ed41898b84844f076c00682af024224b4354869d0e1a036c40f87dd0876315465e835b057e0a3437b8011175a2e4452d8a0f245e2ba43fd85e30bca0b347c980cb1595048606d881f0fba0484113828d8f3e1e8437686eb0a4e14bc9678469003e0832113c00d18aa1bdc109853b17122b8c7d48b828427003462a8b9715ca3ea45c841219a5e036c3ee8c5506b60abc090874f038b2e1429d8b92824334bc0ed870d01b6207c00688ed18aa32f41ad87e9055e0afc1998387178e30ac16681c701920a94408838f20b60bb41138121038a43fc3d592e2838b174c7f387fb25460a3400881910da210a410981c5018d0a96697881f255a239c2b28677054a3f9a473c7ab0b3a4b8a3a7c81f119e4ab485586770cfa1a0c2b2874f275d233e40f881100320c2429382a907963f9c34a43139642284c52f831318560b340e386cd0e0a2d8c3dd89af0436233c30f8811071e0bb45c9862d0c564d0a467c5731f4a233c2bb41db83b61f6c5a841db801a31540ed87db17762eac7d48aec917b0fdc87941db801a31541ad81db038e38bc3ed82bf07ea2eea0edc0db103e076c1d483a7007e4ab418485270ee60aa41e5879f0d2a1a5c7f387050da21f3660f924307fa144a0edc0db103e1fa40ed9111251620443b9899f0ab71b44366881f034e4e8c3ee878d0f1631cc34a86970ab64e920edcf2d01b6207c31d92ad21560a9c29786770cfa1a0c1f1830d0da2036c3ee800d080a1f6c5dd8b95170e2ecc5b2853b21921eea06dc1db01b61f6c5d040db91ce31541ad82af001a076c5d18ae7063a0b3461581cb1e36036c3e68b9d117a282c52b87dd036e10ec65e887912621fec399847d125a150c7c880d1159124c65058a57087623b415785e30bca218479681b313462e7a473c1db15ce31540068ba3063a30ac0e58f1b0f9a2e745058a570fba036c0db87e9238210ec49588ed197a0d6c157872b0e7e22343fd8d0f0286178c43c88611df606cc1a291e7134624b41c792b10e3645cc30f85c8917b0d6c15f8715838e0fd47174689801a286c533843b11da416c176823102462faa0edc1db001a036c40a82588a8b2e244948bb484b33dd457741db801a036c40a81db0fb62eea0edccbd06b600343ee80db036e17643fd8c551856096440a8a1b14ce10ec49588ed0e66076c2a0854315de072c77d883f23ce1c5c2e282310c4a188c5e741db98aa30ac0e3835b055e32f400687dd01b606dc2ec87fb0e561f3440a8bad1e5a) (ReplayFast.packedGroup 6 0x15402b807500ee01e402982cd24060a940e3873b24ae029410fc3b3116d029615281c70146027c10f81ef061a015402b807500ee01e402982cd24060a940e3873b24ae027c05286f1210a10f41e1847f15162754539831b062a29ec53f8477150d0f0e48c83b39a06429418942cd85da2aac0218a7b003a0b3455742ed83e20a940e383b285d34ae40f442a580aa01e402b807700a601d439d9257054a29ec1768aab07862abc1748401153d0ba618e81d5027a0ba47ae440185da2aac1528a7b063a0f0c55786f70146027c559876d0fbe1bb454181ef000e22dc11143c3854a29ec1768aab063a015403c805700ee014c03a8dc9240607541d9c0851eb90bb61768313803a2aba176c2a514f60b3654382cd061a43da166c6fd013e028405282cd15362acc8a7876d0fbe17644da8a8314fe001c444894712c619ac5398d4b0c3e0474549942f222247ea166c09f014250145398a8f01aa047c4448c6d0876433c54187e5152d0a961528aab0dfa30e454342a5854a03245398321059a027c0508321023d0b3667c8c06854b0a9455790a3150d0a961528a7306421cec171835513861cac7968010854b2a1c15290a3155d0a96543881314e60c8402a807900ae01dc02980750e76495c40a8ab3229e2a6c1fb8c830fbe2a0c1709223129a4a441918a311d0629fc54986f7056a14ec764920284b30754051809f043d08de39f8f370eca1f8439484d7080238820f8c32114e506ce003901282eb3ec40fa8c5d09f611320a4c1a70d1a1dac90e40c580e63f9c67a400798aa022c3378007001f211c56a400798aa0d6c157808b0cde0b34064800d17862bcc7d48bb104b2072c79982bf0fd2498c5378029087623b465e8c6d0292003c0ba886510c2231c43d8ef9125a03143fd85d30bbe2df43438b6b1aa22e343dd89b7135e247410d81b3046e001c21f8efa83670abc43c81f115a90316062906682eb16bc33782cd019213cc2f187fb099a06cc5be81750aa106ce579868716d62b54095d2951b5d003e62a835b055e022c33782cd019200345e18af31f522ec415f87e924c609640e38cbd1736003c279812b0ff617c42658b7d0d0e2dac7b387ba82571ccc1768bbe801f022c62a800d17862bcc7d48bb11736003c1ad8259038e32f4152825900523154045800d17862bcc799843b1092226443288c71ada3ea45d88b9b001e0c4c15f87e924c619641ad82af0cde0b340e58a6f11da3ebc79180cf125a3e440d986a5177e08dc5dc873f025605ac8794149801a0afc3f4808b1786498c32c8c5506b60abc33782cd04b22bcc0e58f331f5229bc014843b197a38643fb84d31092419c4ad81490bea033c0d9431381162d5a180c609182d0bc62ce90b685db1cfc7c342a5909e1fea12cc00d18aa0d6c7178f2b04b106ce01385f10a9606cc43041c596ce2eb46138b78829310ec65e835b1c321fdc2f28149264506ce7df892c8293134c21d88ed06b60abc06281b312590316355873508f9022e06d87dd197a0d6c062872b0ff6174c0458149038a3fac0edc81f03b616443c29362838b05240458cbd06b6031439587fb0ba6036c40f87dd001a1fa415782bf0666071431d92ad0eea0e9c15383010f4e0bb418682a5172e14ec5c442ed87ba47441c642a58f561cac62a8d03059a03242b484050d861ae45c1865d172107160a4808b197a0d6c062872b0ff6174c06d881f0fba00344768c55055e0ccc88881c510220e3c1d483a505da16d41d98b96838b44440e24149811632f41ad80c50e561fec2e980db0fba1fa4697863b27e644440a481c58ee6259447941498fba32f41ad80c50e561fec06d808b1a5e23b462a8a310fb60e3c0a482ed0b6a2c6c5b78e1d2035022e65e835b018a1cac3fd85d301b61f743f482af038a24b4152863b1462076c3ed814927e6138488883a923a6022c7b48e0309b612f2152c2af018a0bc449680db197a0d6c39587fb038a174c40f87dd0fd20afc15293f309c2474c2a287db07861a741898dd90dee3c1c446867d0c7e4ab496a82a704163c84735937f1a3119f640f881117ba149c95d44e18d461a6c1e1873f06272dcc2ef8b90854b0abc06282f1125a0ccc06d8cbd06b61cac3fd81c50ba6207c62a82a506261384888881107520e941d944e1903e1fa415f92ad074e0c0415387a709c20f8499291d100e635a42b486c310b5138634281a9111a3712180d2ad074e13843cc867d0d060c02189cb4f0d461a6c5a8873f16990c0640f932500e635a42b242a5855e031417880db197a0d6c39587fb038a174c40f8c550fd21514152863f255a1a24180871520f619f41894715a55a207c3ed82bf0dee1bfc82c87151da20b3406485690aca139433f932500e51c5674c8fd513990c0606d881f0fb60abc06282f1197a0d6c39587fb038a00545a8830114e11a269e583a70dee2b747d48b4c854b036c19982af018a32f41ad872b0ff6071417885450ba6207c62a88110fb6052400a911107650526476838f05da05243ee83a5169227dc5a885e305490ece01f85270d2a43fc1d9927317ba0f2c166888d0f4e03242b4816d09ca3d622a2c81f012a0fdca0883b100290bc6157800d01b632f41ad872b0ff607142e9881f0fba10ec4768a6714362e5c6ce85e30bca076c2a282f1012a50441c787db20b60bb45dd8233045a))) (q (q (ReplayFast.packedGroup 6 0x26e467c89af17b226dc6678a3300fa00ec01b807b0072088411181c704a20a8446488f5007a28ec17c82f7056a0e5201ec03d146e290c01b803906461134170403d807a28ca1bac00d0f76299a01eca2f001a299c523807f14be00ec01e8daf0eaa26dc0e381d5123a296c1ba8d4688a3079c32f86d0887f0e9c01f443b8c7232da12cc21b04b1100665a88010552397a10fc21f149e01fc52f86fb26910f0e2658a3286eb101485c42ed85523972166cc8322f5087e5378a4b001a299c01d803700721f74529853514660f0c51b82cd05da28ec18b821f148e1eec64589b1135e071c6368cbd17b215442a982f7080a105406482b514b628fc368837505c61cac7118a6a843f087c527807f1352297a176ca33001a299c21d87bb007600345338a33006e087c52783c3146e10ec525807f14be10045238c8b038e0b343ee8a530a6a26c46368cbd0aa6032437f807f14be10fc52d82ed14ae1f74529800d14ce1ddc531880f14d6428c521443f88be235437d877b0de2463428544019466100421dc00d0996299a200ca4b059a28cc3ee8a530a6a0034533807f14be00ec01b87bb1362322c63681c70aa2101420a90b914b50f0e519800d14ce0c743e987df14d628fc0458ce485db18ec5ea42cd8fba0bb4529421f94960034533821f1476138416642ed8bbe0f0a166c56d19ae253c474843a843f292c0068a670fba294c29a821f0ada292c66b890113720b3452b800d14ce1f4c6bc8a6a859b0c3403f8a5f14860e948b892ad22e50a3e4118c2284b300e48768312801b0964527807f14be00e401e801d14d629bc3ee92e714a614ec1668575128e290c19487df146e003451f4259948628bc03f8a5f087e3d44523825914b628cc14785990b2a295c52588310b9e28da147c07f14be10fc7a88a4704b2296c5178cfd146e0c6c7f688b71a060a3c51d8327196627b4525428f84b228bc18d8fed116a2f6401d80391b4d096612c828f064e290a147ca3b00fe297c37c82ed146e0ab4147843f0f8d0a3e12c830d00fe297c37c803b006e00e42ca87c3149628bc6c980d5146e327c521425980fe297c12c807f14be1be465c828f14a61f9451f8ca70b32295c5178a4b22a6204c06a82af1466007418d8a6b0bd219c2147c07f14be329c2cc8a570df228bc65c8a4b006e00e4147894311220bb42be8a3685db01fc0218a5e851f01fc52f8f0904b3010c51b407f85da293c03f8401007600f412c86a30d36298c52d873f08a21b7c3ad870318d21f1c1478df10226329436586cd2486271439442599bae260c42a845104b201fc51b8dd708a2296c4bd8d03130610041768a4f0daa28cc2a28a3b064a0bac2fa8cb30b36071c5258c27148d151603f8a2f11d2215401d803700720c5417b8221056a071c33c4451930623a442a82ed149e01fc20086d5007600dc01c8545146e28cc2288221038e17d451d82f7056a19e60098eab148517d61928cb31dd51146200807f061a11422a2c98119f215145258037007228bc2bed0751465151603f840105da3c54527407f80fe28ba21dc03b00720bdc15a843a80ff299c2a2807f1465152e3248a2480ff01fc03e803b006e00f464587bb136e333c5ff82230dba1b7c12882a10d461d844ca88c88a8b0c8451944e1862e28ca26bc52f0e0a412a265c321145d11f66bb86dc88ef164c624444d8192046c5174401880229ba21fc833148510ee3ef8a3e8803208452143b38fa629ba176c2ed14a614ec01d8039007a0ecc53382cd0afa252c5ff86dd0d46298c3ed8a6e859b188416643c38fa629aa1d9c2ed14a614ec5198a2f0642087a189ca5305db1f7453742cd94ae0a96011804484b328cc7f6831b145d087e3dd8da91fc107c637f907a82ff35ec58140a5803a2e5a051c6cf07fa3052050c5f11dc1027e07a82f705f21ebc0bf8da0805f00bc53b40858e9631fc6da40798a4e00fa03bc605202901d61c085690862407c17140578bbe344a02ac00719c9014e1bd9206805f2acc01787d3155d00be0178aab00a629ec18e87bb00a629ec55989b101160282029c02f155607c440a8a9b150e204c559807500ee015403c805300ae029454480a3013e308c53f831703f6021411141f1805e2aac3da802f155607c410f8a7b136e333c559807500ee015403c805300ae029454480a3013e088c0f781fb14fe2774543421f956600bc55581b301431f7c541402f86262a1c05280a1043e29ec1528a8b04b23e647218405043229cc547809b01aa2a5c686802f219d096603a807700aa01e40298057150e087c53d89191242001c42a8a83059a29fc193847307320c0c90181ef04b10b3603a807700aa01e40298057014a2a24051809f061e4c42152c07500ee015403c805300ae0294544809f01421c248b092d914e647c45498a7f01ea07ec33c421f950e0a946f8821e854b1c246508ab2843f01d403b805500f2014c02b80a51512480c34d82a514fe07ec5438a8b043e42041248a9b151e026c5598a970fb6004469e42a5950e0a941d28ab2854b01d403b805500f2014c02b80a5151211cc901869b106622bc3848a8b065240e466881ef043e09240a2421f9526489c2238949122d029605282ed1555029639d805500ae01d403b807900a60b3490182a5038e029402a807900ae01dc029807524ae087c7ae40a58dfa) (ReplayFast.packedGroup 6 0x488a09fc46500ea0914063835102b215a40ad85cd027d056603a846708ca10c40ac8260848b383c873407588ce07948ba829305c601d44a68095076e0d341c58261048a4f84104832e848b01b412287271e59121e047855f052606440ca8588852700fc044829327c1098603981e705c20b8c2438075244609841378ff11f0e1be437386e324d243a43f391ab065d05660638159025a0b8c36392ba91eb26bc10d89b717fe0bbe177857891e7197c2cc48eb95fe14ec58048e79cfa2dd2463caff15f6219455c48998442088c436c251108521a631f844c870f0e1c5784865888e07ec07a83151b02415c4a787ad21590e1e5c58b6915a6371c58640cb8196197a017c02f070d0a36017828c90c700bc83344b9805e3142006c00d005e12e2308c00d005e1842339c00d005e19ca079c00d005e03ca3dfc00d005e1efa430c00d005e4a0a307c02f001a183a42ec00d005e2f7a20cc00d005e1062206c02f001a103242dc02f001a3e4242bc00d005e4d2a370c00d005e1b8213cc00d005e09e2427c00d005e4192160c02f001a0b0201ac02f00690086006802f0041097e006802f04bd18be006802f0c5d1236017800d091921260179322908f003442e4845801a3b5a39ec02f0e790136017804c876b00341da4365805e0d92313c02f001a189a421c00d187d0e5e017800d072d0d1e017800d068d20fe017800d239920c6006802f1df520ae00690788faf00bc89647cd801a3be23e1c00d005e27e23c5c00d005e286212ac02f001a09523c0c02f001a27923bbc02f1f991d3e006802f15691cee0178aa88e2b003479146c3805e3cea348c02f001a3e4a344c00d005e2a82343c02f1f5d19f6006802f1edd19e600688448ce3003441f44ff801a00bc27f465f801a210a31fc00d17c918d6006802f179d1666006802f10d91616017800d10d1114e006802f08a515f6006802f10c5021e006802f010d15d6017884889b300bc432405f805e017a261c02f10c112fe0178be8889b00bc6b64437801a30721e1c00d005e34ea1c2c02f17f90c4e5a58635168d0b564468ff0838b42945d78b7b25e64db435e41ab8e52136487441a5837e0c4c22683c316ae078440987db03ca069469881ab05aa13820d5c0990ee6149c8cf41a5889a0c4c1e181a516ae204c0f081bf03ca071c0d581c50a4e0b545a993e30f7626c4681821f16a90b568d291f9007e0aae3ba8a30838b4d8c89b85970e161db451887a507120aaa0d5c3c3034a2d5c189844d0fbe18ec40981e1037e07940ed875920b214b41c58695035648ac8d2924c834b204c18981e11cba1f5422683c3037e07940e3801f0fae0b5424581a5097e0e143c981c4870b1f64400901f070a14b42748a81086d12fe25f85090ede1bd20e2c48b10261f543958bd727421e0437a843d0afa0b9418681c51d0a1eec4d88d03169a1cac261869d250907162ba8aef264e2d9c56881c51a0a351a2bec6990afe1a520d2c2d50626078472e844d102606fc41586ed210a4b545eb87850c7a069434a448b8dfe426a16ac3c3062607840f281c7091614bc16a448b8faa37143e9857c85ab204c18981e11cba1f540f28dc50fa611341e181c70b2e122c348868f0d3218e401f84e105aa0e244ab872b061a2f0c8438bb085ab06fc181830b05aa161440081e5003e1d4421c91468afb1c2c415872b178615d498f91c28aeb1eec4d88d030d762d32226cb57089a0f0c189881303c206fc0f2801f0afa1db462986f508d218fc3ed85a90ae915f63e987dd089a34bc1e181e5038e1f6c5a98dc516aa00445a8821f169a2d149f9896d12ea2fdc60488a518f227241868cc70ff515d604c87730a4e0aac3478d310f491136409844d062607847f383c3037e079400f84cb0ea2200416a84e10a8b0c1c999830289c300545a944cb9fce215c802448b9fce122a226c31303c23f9c226848b8b3a2412226cb57062607847f38813037e079400f844d0eda1bd42349177012e026431f82ab0d2a1f6c3d29059035511361e181e516ae06fc0e387dd16a627dc5a48b4f169a2b745aa8b47168614ec2268b130fb62d4410f8c0912da0c3410d830701d237ea226c02f001a111c9278bdf0f750f0e152831287672e645d78b7b0a6a4db471643759fce3542189c1bf12e62d5c1898b4f0dfa32b2189cb570fa62d54006802f12e62d5c3ef801306262c4c15a87d30daa07943ed8dc50fba071c0d78011043e25b45fb8c2913922d2c4fb8b49143a2b7445287fb03f614ec2458ef906be0d7436e8b4722b6218421e84c100950c4e017800d12e62d5c3e987df00261f6c3ee8813037e07940e381af08f20bac384810d0b2a4d1c5a28b55157e087c189897506ba31e44fb8b490dc22d0a189c0111a8a087a086cc3520720ec408642f9803a2c9a150cb1b163e2c7469e8b1484b349e459e421f969a42945a84083a21e49d203fc821275d01f662381ea807b2dbc3108b7080771f7c959403995e2205457340378ba64cb2006c03d007600dc01c821f149e0ecc5358a43001a299c03f8a5f211a020a01bc00d14ce0ecc535803714ae20541ba89b1197a39dc189403b806e295c1ba8259135d00de5198375136e333c01d803704460a7c01c8a4300fe297c4de8a6e80f73d0c34b4039801a299c01c87bb007b00341e18a66807300345338a330996)) (q (ReplayFast.packedGroup 6 0xd9e40c80230dfa1db46428366884b20643b68c9d102215fc67143b390320ecc5db86fd193a3214671876d254215fc40843b390321b541d98595194a08647a293e50096212a1d9c7db177a1a8c56987df00461f74052934716f614d41d984731be2502458643b38fba02945bd853500464d1c5b488190fb62ef435186d50fbe004c5d783b3084a071c2fa9169164d07b63a681ec879b01cc8b2816505bd0c4e1898833079a24943b880390c3e011469787dd13261f7c23d8a2f00261a8c2528df108e605fc6d19076894b0f3402287dd1db20c4c01c89250ee228b423d80a51a5e1fa4776834f138e25c449e813d214a05fc0e3832918720b8438480c926dd0f364928771062600e430f83cd065220cc87b8df1145a28bc33081fb008a1f743ef8eed00260ad44d088e112f648343ad8811071e27e42528ac4879b23ec1e68eed02fe0c4c30f8ecf103a1f7c00982af124a1fa47fe866113260b9c51787c1122123ee0bf80390626187c1e68ecf103a1f7c00988fb12f6238415789250ee228b44c98473145e4e3c3e086a303f62fbc51dc38f10221d6c36d43cd8fba28ec1e64a3f819e035c4344a3b80723f2a519c58504c128be5cf85b9170928b657385b915c51dc65d08b870b73188402287dd014900f63ef8ece80730c4c01c80450072204c3f4861f0fba1f7c3ed80a5002600f45c38b8122fe264c5c286a315c61dc4408875b145a1c24381878d16b63bb4a0c8d3d16da198415a91290b7235ec1aa832907b928b63ed8b87170a1a8c0098ca1136a2bfc58c800712f6372a3b8c039007a187c40989930fbe004c1c783a50ee232843e48aff061a001c4708f848ee300f430f88130072264c5c28ae3074a2c640fd87df134e0e3c3ed8b870fba02945c086230c4a280c00987090e062d6c7768ac5062a01244fc92331952238447285410a8616ec2098d0311da333c5ff877104a9264e5169172807b28bc30f91730072204c51787dd014a18843ef8013173e28cc4c98a37271e0ad43848ca10f921f1c581830d0b420d6c252803d08f631ba51bc031136928ce3ed87dd014a18845d086a30a76111c519938f064e3bf2519c447014a14ec31082b51bca2b9a517c0390fbe004c1d2938f056a1f6c3ee80a50c422e8429d8a2f173e1a8c45289391466264c8ad8709007a11ec6508c051a7128ce3ed8ba10fba02949e98ae6945f00e44098a2d874e0ea401f86fd19c6441487b92db078a346201cc7e90c3e091498d91c123fe20543ee8b8f0072129201dcf7b0e7500e629d88150fd200ec95a83a522f21f7c8b9928b145e1d6c9588ba100722c0c914831f226100e64ee803903de0c8466c87ba807728b415a803a84f309e43dd4a2d863228b4517838f23b928be8b9928b22ba4ac2516c3191791289e5e18b6b17722b545798b2903f622ea512c46109690c7618e81d518f9287626c88d088bb11749dd4975814a1ed45cb40a592ea2c045728ac7063600745cc8045014a2e443ed8ea9172a27b65048c6b027925d65638045169232843848b5d13da2e4c0118ae512ea2dfc01893b910ca2c6a4bac045169232843848b5d014a2e4400e8b99004609243ed8b6f268e2e549b9841514ca25d45fb8c7913923d2c3fd80c906aa49024f6c0450dfa32845a449bf863627b2425d109137e38fa3cac847089902960528833169102960528b48867f18fc13040a58f2a0cfc0528df116010cfe19f8a1d00461be48a989b50e0e45cc847876d19c60f143a6884b0f4d1c1e37c8ca118ae20247868dff220e0ff478f40a5943a1f6c19f8b5d15ca2e4c0fd80a517320c3c50e8023172a1a8c75480db11c225ec766920d0dba0e3c3ad844710221c0c5bf81290c924bb2052c7b301490cfe50e87b3067e044c3838ac716fe32844da8b0116361f0405282ad16de008c5cc934718de0d6c43f4a1d8f6601145cb445388a64bba458c099012a36ca1c1c165070508062cc88b104010bbe3d78c2904360bba50cd20d23c510069a68400941f4d3c36642378dee08da4fcc31517dd1b9653a87290dca3e6a030c06f08620184897856893cb046c049c11d0b0a052c04949df98fe4c7213ecf711c2609f437f876f273910063a5882d150a1bdc63f80850801276e118822d0c1d275640c92c4894b2b1c3108ac887170fac26284a5071526fe9af9020937b143481b490b80be242a4cfc10722252656047910b1ed5012e2718ff90095264e5ae862116bd25b6119834892c71924797495b81321dcc8ea495780e24e224a8c17110dd2536396895e92933f9c2b44937811e1592498c099012a4b72494cb91270e2c7a490c35d0971245e16d8568920b2f5c4008e5f055231da17fc2ff018d1d1e036931704ca305a396c87b09851c9e5d285af17164fac92d90a10eda39e2371d355241108161d782048d0f16444a84117822e351a2e6d09d0ad1172607192228abf038c9548072890f32146418deb007d0ede3498185206d09b6136801f03d50e2e262841c86a3054c343434f80221fca1a6cbc31762473c5dc429384b22292131c7f31fa2098639a8733089909165d18b89178618843ee8b9682b31c149a4413f8b9217143e685db098501d6233846500ea023c071848703ca0a4c36786d1012a1b9c3a393e1069e098a03ac46708ca01d412292bb0df204fc08385830e5a159c19784310d8e) (ReplayFast.packedGroup 6 0x8ae0b2869884070b3c46988db114a31e43588556834b1054532413799121f0456b4113854a044a090c6f919761f1c41a88ae822b075488e4113808a1f7c08980451032045472283130e12328410181210fba029429a80130fb62d1c5898abf16a236243518b4e822b01143ed80450fbe004c10181210fba029429a81370bd2151c1158dc500220a8415a83eb114e2294493937d138e24e445a88e112f61fec2a9835d022a069456f4115856a07ec18a89f91b961b7417b8391072613ec08a884304450fae5d48d3d16c508ae08982031be22d3c38181131be201143ef801302421f740528535026e17a422b82b50456071c3678405253a4942115d3e30a6a095456e822b1685095615a88b713462d42115c1fb0442012455f41138406048402287dd014a14d409b85e904560fac0898af5160e206438187df1c8a1f246d187db15f60c3455c8b090d46268c92888b7080a2b5c0fd804922921b3a089c3eb008a166c090822b0f82207408981370a8e1f6c12a87dd014a14d42f484c50fbe3e5c009835b153a2a9463a8aa714822aec06b80cf0d4649746f292511382234c22084f30d21166e09080450fba151c3f487df0ca6302a12ac203024201143ee80a504aa2b3222bc12116250fae1f58203024201146518457098b1f7c7204457808a1f740528535026e17a445389c70fbe250400943eb8456080c09080450fba029429a81370bd22c1c58288190fbe39146d192468657242c20d422b8242080c18980450fba029429a81370bd208ac1958af5160e27ac57f90d501ea251c4a78c6d125623a42a985510b8203341f584c508ae1abc56b8865062a07ec42282b705ed115e02287dd014a04dc2f483130a6a08ac090832b15ea2bfc86a8947125617046368551098a154c06980cd1a0627ac1018b07254a2c144968d89056e00343318ad6865708ac09080450fba029412ac7c1153a21fa117c929170508ae5628203159a04841898045026e17a411586a3189d08ae3ee80a50a6a2aec56689e315722adc3e0825503f60ab494f892d0f62229c4528e3324a2251c4aa8939088e18a42e08f7d24c21f6c262884510b62b3c43a822f0456183a12ac2ad253e1a6c4f881d5125a22743d888a524a2112c45b894712f62fdc46e8939082e18a49c2926104a9080e22b832b0a8e080c1898121008a1f7405285350fb64b9c3ef830d0026368c5208c750b362b2c55c869d1f15166e29a8a9d15ea2bfc242cd851b11115e10180450a8e115c65090730e02169222bc32b04060c4c09080450fba029429a8b13157e1f6c5a38b51169a1f7c34e8d8900250cae02186f9040601142a3832b103a315c940876d09090cae090804506564b9a101c04502421094101443f88ce11948838811075210fa212c76d084a0ea41d3880d19c6462400d9184840701141b388191ea106967238ae88243069402282032362166c22b8121103a204222bc547008a069410184570fba1f7c2d1459b8ef61df401f918d2349115e981812908ae08143bd812088af0c94668903908ae4e5a259c467064f33242c74203834a01142a382030fba1fa4a0788c125cd080e19393e50b4a1c0487141a5808a2064259832504060c3402281a50a8e169417587dd0fd22092259c1a50a8e080ca0585a4894b32f444742eb864e27a2101c203008a1f7c022881905d61f742d141a5808a1f740d293e510321f7c17585a2834b011440c80450fbe1f740d286490c96160440684b319a2168a0d2c0450fbe24bc3ee81a522220ebc25285a2834b24bc2cd80450fb61f7c3ee81370bd2151c4a1877322f2168c19285f5038e278461a80c1034a0d3c4e38971043d168e2a387e90b45250e102803f13fa0424107858f003e11aa497c0450fba151c3f4881913aa1c0c23987c911830c34412c7df181513be3f1834e890b1bac37684851e3d04de277813722c22d2a09bc8250a8e026c23d9369062613bc3848b4b106630e44578136904b2d2c2a388c1014a4da41898b8109de1c2461c8c05219e24e410d88249183151c9b48313170213bc3ee87e52316004c58188c1128e2d2c412c7091592368496c8b1c89df2d2c4128b030652151c5648b5f141637c49c08b9d17a6026c5cf8ae7014a11ec34d80490a6a4dec7168d3f127224fc0e381cd0e6e247475584ef1b72004c1da892e904b01145a58ac901aa1f740528535219e25144a1847311ba2c74412887e928b2b249258b5e826f04dc58e492795862b2c34d8e5691f700741c347c78df22514626456b981e229438e871f0576128c24f822d10d108662ca88330432012c3e34479a80e41221d9cfe70ad50e1e5e283b3070e008c3ee8ad3124e166c2d093eb17164d1c5bd847911f5249e1d98e2692230a449894479876611e247dcb27136a2d5223cd061161a32845aa43b38e120e1e01187dd014a2da41d993eb171614ec3ed87df00262bc41c387030dfa2ebc9798bb724b628d448081ef03f641bc5938b0d13ba2d521c3c7df00261f6c5de802307662e2c3ee80a50a764fac40c838708f22c341578771176e362c8344771936a2064011876d19c637ac9c6866188c64cea1c3c3b317162c9c40c87c9061a008c5d287dd014a2b4c5aa8d4b01ea32841c3894f161a1db437688e926b10e1e65083b3176e4b641c38b2687670ecc5aa44a5864a334465989270181)))) (q (q (ReplayFast.packedGroup 6 0x3cc44e7842f0d9e34748de8a85111a1e0c3c3824f0ad2058c1f284e0849f059c63b84e084031bec3e8842f155a1bec3678d1d04124b94028933501c6023c20f807281170be459287db011616742c98abb0c3a08b44d78200845b2c8c49a8b1d16320be459287dd163623fc9c793b50c3a2aec4f785d90b82127c1c58201849e2b62045c7dd16361f6c59182f9164a27bc58a843f0cb2164455d8b19276a022c3c48c0f046a086c35687d3164e080445281bb050a09ec1438281045a4de43ef87231622128c24f83470b6e0cf43fd89c711020fe456c41bb84363ddc614808713361d8c22381bb0db908b63ad881f04e61d7c956941116421f7c54286f71e0e368c7ca8fe700e6038c2b48429246e45dc5ee919484032c9c17c8b2516321f749da8f770eb62c544f787ad0d3a1aac35486a30e322c7c59086f71bb21f7c37581ef162210f42bc80ef01e618fc14388ab0686416c1ae81dd0eaa2b620ddc8a5037608046d788c50041022e045821b0f11022e21f881f0fba16449da8b1915762c543ed8b23163627bc356822d0b7a022c3c48c29046a23fc6f18b210eda1f7c5888935024617941af85c70b86128c250861f10220e3c1a28347057a0aec11888f28b7b1f749da8b190f121f7458d849f13de303c47f87df16221f4c59385e30e6617042e387210e3a18ac093823304621aa4479422d8fba4ed458c8b1516361e246148c0f046a378c590876d0fbe2c4449a822d0e6a0d7438f87210f5a1a741a48b1f0b7a3c12045c7dd163610fc55d859116321ab40454789935e2aec17c8b251b5e2b62045c7d3087e0be45928b150fbe2c444f7857511462aec32c8b2703423b0c17c8b2513de15d443e85470f7626c44dc808b19f2257c0248ad8887f0be42d5861d163a2c543ee8b1b0fb62c943e98b270bb22c4c410878916421db421f8f071bf20d3a3c4c7db163a18743e98b270fba2c6c2ec82f9164a2c8c3da89b1197a39dc3fb82f9164a1ed44dc896719f226dc5ff891d157627bc56c8ec30092471480b814d0e07471c519461d85f22c943e992b4871726c44958cbd0bb239dc30e80ba844b178c11242f9803a2c9c1c58b290f8a0be2333c21910950e2e59482f90716456c58a438b803a2c9c0118b1d0fba2c6c2ec86af05f2151c3c48b2115b22aec4f780490e0620643e48ca5061a2c649da938f088e43944a3894b125624742e08fb51a8e0e2c024844721ca252c48e847f1f6a253c4488bff128e32f43518de917c2005c0fa870f094639dc079866702391e2600e8b2702261ec458b8b290ff21db43c447b18fb62ca23c4c01d164e044c58b86fd00861f3c5028f0d1bb23c7c9bf9107003a2c9c0898b170f9e1654589883313262ca236ac4090d710be658b811305f10a363b68dd923760834458917283030a340c043a983f627e418a804911c223944768ccf17fe0d141a18223238a04941168842851b1f6c5dd880b16a60e9459292ab071e1eac3518e85176a1bdc6ec8f07190a07bc21e8b8915de3bcc5684181901a202c3ee8b9716a60e7c1d28259164a0ea41d392ab071e06045da8aef15a20c5417e8b8908ce461437a801b041906063ed8bbb0fa62f043ee8b53073e2cf41d28259164a0e3c36a81810fda1cd45688aef13f223844768345068608cc146418196a60e9459287d317821f6c5dd839f167a096495584eb071e06045688aef03f60c548c3475990ae36920c0c7dd172e3b2c5d18ad103022bbc4fc88e111da261c1a586c58b7e1c8a0c0c5430a82286c116823104661f3401784ff0c4a03c40cd8181197a24ac3fd85c506be127c261458b94362c2c1ad87fb138e270445382350a82150c1a2905b024a08cc43044c793322de2195c6f71e5a1db46b0400995ca1f74579400180120004195422592aa271c26341078b2e041a012c025005208921fcc3211e79041e22f86ff1aea436c083858a83b7207c1538787282102b60118bb50fba0e7c1d383a9074a02b459c803f164206a41e58527056a2b345488319111a3a6c6e283f903b647945e441db80462ed43ee8b9303b61e221fcc0ad03520e9c1d4803f0a4e0f2c5488bd7176e008c1d28b21176a2b3418c83c707820e7c59c939105ba015458340ad873e2ce41d28b21056a0e9c1d4803f0a4e1dcc3ee8b93255a0e3c40f8023176a1a5434b83f9015a3f9c30485912012223474d8acd170a371418c82fc87f30e9c1d4803f077e427454840ad95d61f741d383a9007e149c40f92ad0d2a1dcc32983f9176e0e94590839f1672008c5da8317015a01542738b070c3647dc0b287db05be1d641e286c50f4d02b60118bb5074a2c8418b8b75074e0ea401f8527103e4ab434b86950ee60e7c59c87dd17261e948f583bf27821eec5db89b100aa31b458380ad219d1e2632e8b84893b14bc2ce90ab255a26b434b82a9034e1272380c705085e1674297805109351ac624f85dd0b811a46191852d0a4e3b04a0a46538f123972324cc6d0f56482c2a8855307da104451f86ab0d4e2eca2fac1d5210d168e279859b82262d142abd15b008913ce0228113168a13cc2ca8b47054a2d0c5a78b4b0fba0294872894701b621fa279cadd008a20647a287cb169a0c340ea87db043e25dc46e8a0910fd13160898b4488af21945d44441818247ca1f5cb0901aa2b3a080c69d02010a8601f86392725) (q (ReplayFast.packedGroup 6 0x2945cb828d087a02dc5c986a304ba2b9205bcb5d08ce2a640618ae5035e0efc5c780a5172e10f4146870d140e0c5c3de89b1136e247456380491a8e11fc20284c9276e2e641a3818317224dcc60481d3016e11320c1c1e52171030e5ae828d0e1a02945cb8ae5062e02945cb843d08ca1ef44db8ccf123a030c7078183018e063c0c6810b22e61f9a0c1c0a5077e383c04785ad0c962e6a061c0a5172e383c1bd80c3158e351c4168183214637240478b91082a2dba0c1c1c705b23afc063829f031a060c1f040c386f6383c1df80a5172e33b416e808f038e16b45638ebf032a06247eb4065887a0a3432d846708ca1ba422f86e70186019432a8ae516ba07bc0528b97051a0c5c0b583bf171e1ef44d889b7135e261c667891d17b22b1c1fc80490d4e0a7c23f827b1cf609d428a87ad22321c7a061c3bf171e02945cb8b5d03de09cc1488207052e195457283170f7a26dc4d78ccf123a2f640618b331d9a0e4c56386a791760fe4024825108fe146442140c3814a2e5c1b4835301860b8c0e388bb158d196e5c981ef087a19540528b971ce2321a32ac3bf014a1932146c28d16360a145cd428d877e02945c9828d0c9b06dc17d428d96360a340f78323077e25d44db8bff241a2e6c3ad882122f217367ed8128851b0a3458d40b79a0602945cb8a070d3a2994204863f05722b1c49680ed016e33ea2decb91172a004453242859ca202945cb83bf0fa62e640db82810f7226c406d8b01169202941df87d3173206dc14085bd23622dfc30f8b97074a324c074828520022dba2dec76d22f22d222dbca2b1e5916862978597272515f6024895e89c314bc40f8968877f0efc5a444c18a5e1c143d3429b8f0a1e1c41b875117ae31fc30681a907c21a5414d81950a2200fa25bc8371d3a277a1dfc3bf05f50f061e08694877f0a040528b970f760efc58089b1000e394a25ac52f0e0a1e7a210c837084231fc305852d0ea21a541ea87a4884320dc1e2842117ae1e6473f44218a5a20dc70889df0f3a3a8a1e2c8370ca620045ee8bd687370e6c71d43bf814a2e5c17d8281106e2e6c611842117261f6c3b68b95096a0e9c25b83c5077e0b740e389911bb230245c844b788422e4c5cd83f7096a44145ae880d071e20dc6118b1b0fbe2ccc15a83db0eda1f6c5ca8281243a1e9c25b872b0dee26c44d78b911a062f6434e8d5d05ea2dbca019370896b20dc0528b971736308c58d842117261f7c59982b507ee0f6c3ed8b950eda0a045039173282228c430f82a71a4607c45bf93710dee2d745638ae517221eec9028a49135e14f429f8bd9043619c417a8ec5088620fa210c837014a2e5c5cd8c2316360a04210875b0ece2e54351897915c9108641b80a5172e2e6c6118b1b0502108425a8bdb073d12de0528b9705021eea25acb9b106e308c19e8b1a887f23d43dd4421906e02945cb8b9b18462c6c14088111462187c3dd89af17b2086c19e8b7f16362b1c9b88e8b1b41107e408928b0eb648345ca439f871e0e7c7668b3287b720dc293852d007e459488883a7054e4a3a1d5c3a328290e5639b84be867b07ec572433182e2068217dd0af17310a1656380a5172e0a0414281b715ca0cc45ae8049067a071c17d8c8a868f1ee44dc8cf9029a196a19ec0a5172e0c8c17080c9068e33ea198c0a5172e0a0414281b70f7226c465e832306620b74170920906aa10ac3fa87f70e56174c7d3833d011e1b443958011096243ea19ecb7f014a2e5c5c781b705021ee44d88cbd064621cc5998fd1241213044d78545035e1cac14080a5172e281c0f7820917261b445c887391cb21a6c22684c30892211c8d6865e866302945cb8281050a06dc3dc89b1197a0cc488a835522ca1fdc215885286630eac16d83231d8e023c1988e690dc50cc621081c7050a02945cb8281172207ac6048265172a061422a84b4830b0c8c76083db035a06148f9428586463b1c572833d222a0b7456380510192071c14292130dc601cc0478fc704ca0e541988b5d08421a4490e8e31181a5052198c0a506622e5a1cac0a5172e0c8c140859d0f762d744dc80490eaa33e40f7920102350a1656383950c0a0a141d5c1bf05190cf6572837722ca3f9c563833d01920e542b1842b16ba0e5414080a5172e36bc02489b919f2047c0cc8076872b0a040528b970b3a2d746d78049137233e408d834781d2346c5cd433d958e3f9c19180a5172e0b840e385650b3a2d74198c75505f707bc146c9dd17350a1664b8936850302945cb8ae506422b1a127c3331d5108068a882b705e5068e0a7836482bf1a9c32f415b97221f745d841518aaa054406c4139872a15f447c4111a17a0d4a087cc832279023637d84b70b4246f49a4842f0d9e34743a5888d011a04440f281c1037e043c1968c531cca39543f2824f25aa1934097835302be065a088c08d0df64d248de84b70b4210bc7908d1d111a038c2b4909d05be0cbc146815b0caa1cfc3a58aad217a04e406387e702220e741b9408d8df63474446842f04020a040d1876d25f23c84783808d007e038c22c916e85031bec68e873f111a1d2c2178aad0402068c79080e30caa15a43f3815b217a0dcc17d83ab190637620d1c6fb1a3a223425b85a1085e1b3c0f282091a660cc46ec8e65007e3b040d187830f0e35a42e683e0849f3abc37d92bb030e) (ReplayFast.packedGroup 6 0x8a4009801d15ce0e1c118c0070f7d087e152803d043208a40098b03173e2e043ea853b070e0c4c00389471aa9086610f8219036e2d6210cc04504320be417580428433011410f87090086207464d8d2f0086328401188fb0452004c089831316da2b0c57e82191b41081e00e8207070d087e0218ffd043e010c5ad8595008a4f9440e82f9193a05ec5b1421f843e155c1528b5e843f15b4021821f0cb24b640188044843f010c7fe82f90452004c15a8adf158203d418a8797007a43b44a3894f11d20bdc0fd8b63003a0e1c02182290026001c2e78afa8433001c4a3421182f62e120dfc4470a7638ca07bc831027d010e00e838702262d140df8b5710321bf48ad8ca5046206fc5ab8819008603da0dfc01d070e010c126410d8fba00f2021c043169e0a940218925052200741c38211021a08a400982f9008a1f74262831302f64ee424b930d128d04360218291042200741c38219008a1f7401e85d9098a0c944ea821f021a06fc6098355094a251c5a78b4721ca2d0a09fc13f0bae171212ac71f13b61c72021c043168e09541b38b5684ab095490d8f5084ab2d1c021d221020a503c0218229043216e45a682f9007a14ec0098b51260a2afa118c6fd0ee1087e4ec89952225043661a810d08f1084600e838702262d145a78211196620640224219854a2d2a108c2110ada0c9417c817b0089084657c801d09e60e1a0bdc17b042216541738f450cce2b72108cae302f71f6c0bd861f004608442ca8c1b22be03a421e81fb0452004c15a88191e8a30b46e2847c84230c4c47d417b8fb623ec011817b1702008c2ca82e716963d14333417b82f608442ca82e71e8a199c55f42118b2a07ec3ee803d0452004c18a830f043201241088b5120e62c249ae8007204223849ea42198b2a08a400982b5168641cc9ae8afb2042001c426421184620b9c425859503f61f7401e8229002608443ae8f450b0a166410c88c913ee2d347e288b704aa340c3e681cd043d084601187e90fba0b9c425895703f608a400982b5241a260c42a88e904460bdc5f7829f01d20e3c60d828d0252007c10882470eea0a72118c22900260ad4139875f072204a49e4880482f71f7401e81fb0452004c5c38b5b0d4605ec57f8ac5062a01245a38df100220bec18782b704621d7c8e591c4861f0ad40cd80f10726049417b88e310dd0ade2c2859911920ada17dc0e1202e21ac4c642b7968e280c0fd822900260ad47e28df1116e2e0c68189a3052f42940e687cc82f71a8c0fd822900260ad4003830f116e23844bd8da717de36947bd817b088a161456288c900923f12148c01d0b360e1a121c1c104850a362ca9296850b03d412e4281956e352c571427b862609d64288b8084bf1f7c0c640ab89ce02aa12ec53b1aae15da126c5a315f108a63ef8044840f044c5be41b7822623ea0cac013167906360228bc282a3128c24f886882730c1c126911280671eac35a8032814b130c427887b02a10196159865e807b2d241df80a5172e00f458093b717320a040db87b91362001c754403d807a2e543ed8b9a807b02945cb83bf00ca2dfc38682bf171e281c01e8b910caa1ed44d889af1a0632f45ec821b276e2e64140834f1b5642940c681830bde0d540e38365240e4dc458d82b527520bdc0d88138807b0efc052864d007a2c6c5cd89dd03de0a145c983a5064601941df8975136e2ffc906875b104e45e201ec03d05f504e67e880b7089a0ad44238228807b02945cb83bf171e0a040db818312ea26bc10d8bd9136232f4173806516fe281c572813916ba4dc40ca8d8f007a2ccc15a93a9045106563d78e6f05ee02340fd8b92807b01940528ac7077e06dc4ba89af04362dfc01e8da082732b9405283bf036e25d44d78281032a081c09c82b51d5104e605283bf036e25d44d7821b172e01945c78b7f0c520a040c18bd9136232f41738a07275208a45638a3d26e22fcc2218283027108a63148fd1016e097a103c06516fe281c3d7853d0a7e19c405283bf036e25d44dc8cf9135e2f644db891d05020b9c5bf8b8f158e4dc45f9804905063ed47d98634832b2f641738065056e07cc9b882f6831b1cd412b89c2830717b43998e0c818719c441f40b78e6a0d744e14065877e2e3c0528a07051a019405b8b5d215e2e6414081b712ea26c44db89af19e62ffc5ec8b9b1d52208415a80c317261a8c7bd89a315ca372c6d281fb17de1d741cf841f05ee0e4c30f80bd0b0a215c3bb8229039206f2061c0a5172e0efc5c781b712ea26c465e8fd1056a26bc5ec8d0305022d74386876d1e0e1bd45c885bd15ca07bc34e90a513a6102490282f7017a1f0a05bc28d0caa02945cb8ac706321c341df80b70f7626c46818cbd215e2e642de834f080a174c7d39346816f0efc052864d05f602945cb828d158e0c643de89b912ce26bc5ec89b717fe1c1457283bf171e1fa405b8b930d46372c0fd8b9b0eb60e7c41088112692187c27a93470cd20a9c8c840b793522e6a032cb9b215e0a04061857f016e1954032843d051a1c340528b970f7226dc5ff818317260cf46434183973202945cb8281077e1ee44d88cbd1a061df46ec85bd069e10142e98563268d030e88880b7877e0294326843d051a02945cb80b708b6117c5c98ac70d460c643de89b717fe1b645cd875b09ea208400c8810816f))) (q (q (ReplayFast.packedGroup 6 0x10ca32bc44710b9191e29a936e830720540c145af8b5e195a30cc5af0c31186e2d787e68c2b16bc30d46138b5e185225ec5af0c2504d62d784bc807b04d401e45ff8bfe00f2301c603007904c6098803c895f12bc01e46378c8e00f2319c637007918c6319803c8bfb18c401e45fb8bfa00f22fcc5fb007917de2fc803c895717dc01e4175895600f2026c7e100790036013800c804b0094026400b801605d20aec79102b919e640f89aa891b12346384347902a0d1a333c01f141d09e618b827884271f4c109446da67611b2282c0991c990fc628283f08cb74fe415b4655a5260ada326d2eb056d190e91682908c530ea48fe436786ce47622f7c129230914768d891a6818b167406244c9899214722e8c5350d61173e1908d0a81e7009c51f4003800603ca206c02b081916f6014885a8b7320bc75645ad8056213a2d5c02b1089117637f845c8b53208c63945a7864647ca2d2c76f2351168e37d933e8b3716744a945958eda37622c5ccc30649155e5eb93908a534bf411444f5a56a0be2279d2b30329139e958822e898f4adc14844c587fa365a00ac0150089061e0c390de894b3d8419642eb8ba200f20c0c7a30f3e0a9c1754005800a060224fc0050b15121600284c6869b00141a64245800a0912149c005052511f60028a2684b3001412c447b800a16b2017c005005d11e60028e8488e700146b94457800a25ca221c005260110fe0029326884b0014987441f800a4ba21fac00525550a560028294877f001462f43a9800a47fa1cfc00524c50e1e00289b286cf0014827433d800a33fa197c005065d0cb60028aee865300145d14325800a286a18cc0050b4d0c4e0028bba85f7001419642f9800a2c92175c00510710ade0028bc0854b00145b3429d800a16aa148c00517110a3600285a8850300145bc427b800a2c2a124c00515a108be0028bb4845300145d6421f800a1c2a10ccb0d0bb22c0a108c08f126e23dc2b3413b83fa39d472c84fb0ec1036e65e87dd007a04ec6308b3501b62c0a103c6791109071620a8d52836f001c4d8417d888e10fa0bdc005164a2e249838b3c82df2cdc5658b1f15d20ad44fc41218bb22d2a089c0050fba00f45c4853b048a2f0476585c08137197c466405b8fba00f429793ef0d2e174c2ce921f00b62cec5848b77159e0fd454e405b8fba00f402d89eb160e2bdc55c8aff15fa1a8c56b832122621eec49d82bd057626dc4d780d317fe15ac736833e80b7016c55e8dcf165d016e1fa82af0fba44c464c404b8fba00f430f81291daa2e2a022c00516a5010e2948494806328c42a58775007d008e2a8855301a6213a00ec00514362cf45dd812702460542009c37b0702190a002c797008a00f4021804b06524e040028219187237c412488ef00620be400e853b00262b2c22b8ae8803b010c002821908e2012c12488ef187200c417c832927020842009c01d070e08a40098043000a012c12488ef187200c417c82b506524e041898df1004605f413f4023803a0e1c0218005043211c4025824911de30e401882f906260ca49c082290026376c0bd4005836e0114021804b06524e0404d803d158608645708049004600741c3847b16ea37c45b988e716e208a400987db16ee001417d805b05f237d415a831502261d7c09088b711c208841119299028b09441c988428243010c002803d043208a40098d03197a4df43ab90a513a61fec2a1835f0f85044e1148013056a372c601898307220e4c42a889880b7010c0258df10652346c0a289dc8047008c103404b8226012c37e805b043211c40218e1725b2169421280448227012c10c84710086048402d801d070e044c02586fd15860864570804915fa0c6c1148013000e22dc2388b7325361da411088d903de2fdc81281c516ed016e3cb804b0086087c0b7822900260074a0286fd21ee4b641c3830d05f20c4c02287db00220a3417c803d0452004c003894700b609ec564405b8452004c003894706b60be401e85d90502016c117428d95fe23ac2428ab8849b31dc400421f8096010c2ca8e1682df010c419821908e2012c02181210df232948a9830d115e0be41148da3110e07bc3cb816f043e0864238804b00861be46529153061a22bc17c8229110e07bc3d99377031a0e3c3839172843f08a400988e1000e23ea0b7caff02fe23ac55c88771b41012e3cb87b3007a06dc10f865900962bf4126861f0c4606341468b7300861f6c1148013003a0e1c9a3835b02de1fec68b8768851b010c3ed920b16ee20741148013055e2dd410c8ae115860074239838705f237d4003835b075225ec51d424d836e087c32c804b15fa2dd41148013049a2dcc00e8387268e0d6c02287db00221fec4e389711b7a2b82126c1b7043e012c5ba88fb15fa00f410c80430452004c00388b7123225ec02287db14822b0c57080490636405c23982f91bea3dec187822304420744421404b803a1ecc0c6804b043e196401e822900260e1c12682f9051a2c1c5c28acd000e4cba146c04b043e19643d9818d070e093417c803d043211c4114801302f614ec8728947000e231c56b424d946e010a025c0450b2a08642388043103a4f94652935d10963d14025421f836e086423880430f66087c2b682a516e22e7c2ca818d02f64f9417c421f854a00f410f8b03173e2e045d08ac90432) (ReplayFast.packedGroup 6 0x1f4c15b831305ca120c11786a304ce229c4aa4267808a06343ef8195021a0ca42ec83130e6a120c11786a305ca0c942e085c3078635bc387801d024a06bc30782730cce09ec1c389c104ce0cb2333c22f065a083c4ee8c9505f1198620292508c2704342ea85350c3e04a480785c11ade09cc092860e89070ec4114818d0e56184c37b8f2d0b2a1db43658f070cc2140c24146618e8e4b92309c3b10452063439582bf02aa086637b8f2d0b2a1db436581e5237608347838219259e1e8c241c4831e39148e37b937f0d95138e83e850b0212169a201ca9d04910d4e29a824e84871b8c21885ff25ea15a4201899e83c7138c121848683833cb437b81e303824b54039812f06a5138e83e818104870254085824306a506066418181231102660468a850dee114427186f70d963cb40468099246e4d4483e409981321dbc4c886ec89c7450479686f7073224c4333824306a6042c0998c8325ba01cc78385030e8d12f60fd92ae88a310a436542e585ca01121f3c7df03290b96172825f04b109de295827685cb0b941f3827a85cb0b9427183b104521cac15f8323097a11447638523031912f625e833f821a0632172c4e3056e09243d783b104520ca4189832507ce09ec172835506d20ddc8b28379032a39a415e82bb054a148c1d48613050217a43fb89c7127a154c2a880d3080e0cfa309c431122e3ae2291c323104205544ee8fdb041e278475c806287cf0abc12f819485cb138c15b83b104520c4c191911505ba07943098fdb07ce148c93a866105120b9430d83a507bd19863718e69084e443c7c682950212160c66245238646225468d861a87cf1cac1918325049e065415e82bb07ce1b8c2019275011e169c09c85230ede1bdc3cf44039cd2109c88784af1f1a0a5454284030b06444a1f3c14301be09841f3863e8c2720840c644e3876208a439587d9032a0abc13d837b1b620e0602981e703ca4434191838107060f3488784e324ea1b2c37b81388bd71f640ca45cd846607f443a45bf863609222d5c875130515de2f5939a81cf20b41bd911500a6200485781650c2601c407343b1876206322b9c92b130e146c2df85b507e1146e49588ed06921c5c119813e89673b0470044698f9a130a1f8c7250b8208cc2a080f687631abc3e9841e875f11242078996868303342d6420ba2f20c8c410828f0b99055600f87db0fa605548d883410a3a200c105801122e62d52105c34123621cac46a8a310b2a1bdc10c917304163e5478e91d482ab1f7c3e987db0e56007c1d783b108d2055410cc77b04323c1a0aac77b013204340088baf25e605540348515177a287c59f8b8b0e621cbc3dd8b69174a14ec4d889af0cba18841f84469803e1f6c3e983af07621f7c086846900222ebc97981550eda2ef459f8b8b15e21cc439784b316d219743dd82bd057626c44db892b123a146c01f820b139a3db4185451b821a14ec50f809515a6012442f863f089a14545d286211add145640f941089672e2c3b6810d0dfe314c75a92f9013a082421e84590f7601044d78d1b043613848508ba488d3007c395876d0b2a3c1c37b8deb04121b2c7ca803f07fa48dc02084831a3647521d8c72b083e1db42ca8f070dee37ac10486cb1f2a0ff410c8469007e39a403980df22dd0866286850322e608621d7c2050762202c40383af074a1f4c3ed851b227a3c1c37b866087e324ac10d859f057a35bc7dd815101ed0d06102877b236212ca10cc6f71f2a256a0efc98712561ebc3d687230682171a00fc01f15f103be351875d187902ce4468ce680b71aac3548c6d125634e468985d1201e02cc2d5401f803e2c0c13d80ef03be016c769827a83bf016c57a801f160609ec4f5810d136226dc4d78cbd17fe1f6c3ef8b090fa62bdc6d18b0d0432205473b880f18b20d3c7e8872b0e66096c42484bf115a423c58386a313461f341198e7503fa21c43ae81df107e0ef202dc01f160609ec02d80ef902a3b7a02dc27b00b61ee413d851f15ad016e086801f0fb62c243738821074a2c0c13d89b1136e26e465e8bff12ce1f4c58682191cee31841a7872b06aa016c28e8b070d4605fc30f80ee82ff0e948889179007e1d6c08489fd2652163a077c821074a19a43368515033242ac1f08129007e0aa48bc89fd25ca455202dcb0304f627ac57f817f0715007e1f883a50dce03bc04a864107ee016c08489fd1bde007c107405b90460fc41d280ef012a50443ad8ad704f6147c1fb8b07034e19043e98b0d0fbe1f6c5848aff0f76016c4db8afb17fe378a077c82307e20e943738ad70fbe2bdc3ed8b0904f627ac0868031007e2bfc13991110eea14ec30f8ab90a3e1eec4d889af04361ab42bb857301de10f44e68b0713460aec39d43f1826e2bd437489b1136e26bc5ff8bd907e21f7c6d143f1821a1f6c5848ad710461be41c786fd15fe14ec49689a31b0a2c1c37b876d07ee45cc7d694111a6641ec79083f109891bf63ed8b090c7628c48b9875b1f3e2c1a37cc10d0fb60bcc17a8bef03de03a458385951b0a24b429a853b15fa324457f46e98f7609ea373c3a510421f6c584827b13d6043404c87730d6a152ca08861f15fe1f4c5818b0d102a1ed41c5c8150a7626c41c5873322f91ad63b991788d630abc65746a784121f4205dc815017519e62cb867885df1eb417744338f5a)) (q (ReplayFast.packedGroup 6 0x1ac41b872b083e08a41b7837b18fe12dc0ca827b0a5a069c0c3868f049210842cb80d519060a9411793bd09a91076118841d0a370374288c6b5031912ce0358527106e1cac3b786530f3e1bdc20f441d8a8e08c403583130e56107423c86a3045e12cc0b3c1670dee3cb40f68cc089671bdc41b90f3034e11ca20ec291096614cc20e44b385021cac189806b01ba08c4251c2910907063476088370cb204343e987df051e45cc24e82b7032a092413d822f054a001c3df832c883b0374035818d0fbe0a3c0ca841d04f5111641b8695077e0f544bf441d86aa0abc92e88d304923504196423180d603743958231083e11e420e442b9d820f8220ec837085629441d082a7083a277c400852d0f5248e41d9821f0606165c1e890b688571f4c12487d9032a42bc1148837052214ec2158ec10b5e0cb40d3819319d60c1413d830d055e49740ea88d30596374c1aa8db5050110ae12487d9032a20dc29385110ca60cb4996880104f60d5492e81d506363dca118c33d04610eb63e9883714a20e84153841d13be200429683ad0766160418183d12029107633d87ff07c10bb641b852f0e0a39a43d482ed13bd08c6035883701ba196418982b7083a1bdc382822f065a0a942158095074209240c6810d0fbe0a3c018819504f608c4148442b80d64ab40c6441d8e5601ac41b842b083a00fc15387a10eea0632215c5270a221e7a20ec6410319106e1d2818c875b14b441b830506160f3c1e883b3075a1a521e1ca1d1fb90ece15382990f490ec637b90f2875b14b467887a524921bdc3bf422380920c5411143878a4e18c434a431185f60f7a184c6f7278d037606e818c8217042c0cb42e58a5e25fa135c24905025114152426381ae31c206ec7df01b9051e6b1827a81bb051c14082f900d60c4c192872b032a0964022833d083e0adc0c6810d04ce14d411786a31152240c06e8281021a14d464a832c81bb1d743af870f01ba43aa0fac13105d5058e355863e828f01140fa806b05ca051c03780712065051e17283130e5607d4131814700d6021415b873306121b44135816307650c2617c824906120a442b38a390abe4034648818c861337dc152831106110b9639581f504c637dc0a382a505f201ac1898591052209241728db5056e1ccc1848387062336d415b87af0a7614f429f84ab0ad20324188855f04f50c4607a82a506220eb446d8cf90236012419643ad9d1a0b3c2de832c85cb164414882e50a760cfa1c3c7af0f5609242c88291150a08bc96f832c85cb09242c8829105ca2a14184c22f10ca0cb2172c2490b220a44042914122ca0adc0ca827b000e251c6c0818d088e099c117426383ea051c035872b04c60a94124859105220be4196818d021a099c29d8865045d098e0fa843100d620dc3958263031a0e1c18485a905ca00fc36387750f410e1e41b82a9054e3f9c03992ad03521a4a172c837061216a41fa803f04260f8440886832155098e189806b03ea051c131833e8593099c0c642638862450412c82a505f21cac0c68267045e098c31d829127a60cb2131c431010a0adc133822f22ca09ec8a08195000e251c152824904c6161c148853b1bf9099e37b88bc84c708bc45c8773119d07d619e841e828f01ac395859d028e107c30385630856277c02241478e0201aa091c5350b82403c251841b028e242a035c18d0fa60634035831307620b9424181230e5608a411786a30e0a0ca408682810baa043429a86610d9506fe2ea85351f71048e18982b70e661cd40c6810d00d60a0429a804510420ec41728483045e1a8c114872b054a048c387832d192a0eb417c82910fbe065412481bf0335048e15b87df032a0ca4152810d0baa08bc1928123065906fe09488091fb6082c18681bd953a09ea091c5350d4622a444e92511206101420390eb0da220c40e38117846607d40de406b831a01ac0028045076208a43e98313090608bc351810d05ca1cac19681170fbe339c0d78245024506be410854b033604a4325880921560a9c105853100de47442594123854a06fc14841178fa60adc3f6822f06520be40d787d3056e0434192872b0fbe065467382a5022e1d7425080ef0a32111444d8980822f07ec2ec87330e6a1a8c131897b0db6045c388895911e20d241a18123097e20fa131c7330e6a1a8c4d1851b0ae6048c092875f146506be00288210d46043419483250c3e189431188110fbe1d6c0ca8c951b9615042a185bb12f623b44b6886080d706340868329008a0ec411487d3056e176418987330e6a20841728483045e1a8c192806b0c3e091431286230fbe05640ca832d03360be40fd81af238a1b6c2c2875b0e22098c130881113820d7c1c782c8835f065419482b7064a25ec4c18cbd11d23f4425f8249107e27e20cdd1110d6a250a035c18d021a0ca402283b104521f4c15b85d906260b94241822f064a1cac133853b0a82150c1488ce7054a01ac4e389cb12fa259c19691c501de092435b866d04c2066c2c241178d4607ec8e286db01de1c3c2e280dd82460494519406b8e5608a467382a50fbe065408683290fa60adc2ec87330a8e08bc3518325070e193c7e88263109218fc124832d10f624240d7804903ea037420e806b05f20c541878d9301d2045c21e84450b1e16141398128822f045c6d2406b841601ac4ee4267831a) (ReplayFast.packedGroup 6 0x11ec3e9864507de1f643ea90af1e5607a4200934d14462efc5798b4102062ee45b591310f7626c44db89af18aa24ac5ff8f33238a03bc227800f027f15042a1867109fe0544215813e83d31f4c3ea87d9215e07a4374cf2b177e040c5be8bb90dcf14d4898447b8fa62e9a0f4c645105a051c6e483a30212399c0f482e900da3aec23d43ef8fb21f4c58790af0faa0fbc3e9833d1e562ec45118bbf15e62d04081869d0b6a07545be87bb136226dc6818c5514c2333c35d80290b261cbc5b58ad50d863afc77a875487df1f6485787d5067a1f4c5d88b8d177e2c3c33781030815033e2e28bb1171a288c5d38b0f0cde2df45798b41020618840ea85d50f76163c49d89b1135e105406b80cf12561534845821b08320fba369c1a707460f8a35fc9851e8611ea35ac39b07c11a9658b802315751a2e591913116411a0e2ce849a8ccf10a401e464f9646352c5c3464195860c7c57e4275963a09d4564427f970a14ec13f460b8a3e12922fccb2315da372c5d940bf856a14d409380ed019a02fa2f5cc6d1a0619141bd892d17f60b742e981c71dfe4cb22e3c36b1361171629a8e9e8aef1a9c7e3401380261912205c53b1d9105e629a8c6d0aa615447be892b02f2102c00641798a6a31b44958f7d0aa6197c0a8889702f105c631281710cd9057e3ab815f125900ce0798033059d10ae311842a89fb2e8458e8b9f14fa2cd21a5c5c70e360d2a01dc6a300750d062bb8340840f1d946ec40fd840e03f2229c4fd08a50bbe29c8537136e2ffc4d88d03089a1f0c4868715184e002a01dc9b1125a26dc5ff89af05de43646c7803a80531a7439881d30d75009e01580270052445c4f5458b8b1627aa208c411080e080c22645c3856616b491286bc8b771cac5eb86b9028616b22dac1d50a6a1a743dd8ec913620ac41598d0318da185c35e85730b59163e3dd91271362174c62a8ff7100115ce29a85e122cd1516318877e8a671774079453196ee1a745b9451b8a6a481228bc5fd0b0d0dae6818c6d125a4894613419f8a6a067a043c599010e42c41b5406585620192288cabd1a962cc2283c53b240913563108b8c89972ca46a58b8c840308043e644b38f9a1662136cbd70ea2038c265826d05c5128e257808e890f063456a8bb1161e2efc9ba831f18ca2992241c1d5181110fe10485448857189431a4067959e0fac18f806685a3025c4de402f8e1a01ac017842b04660b444bd442b9f6200ba168c98705a1107e0b58254883b01ac18982a504520a0421f89070349106e37d845f20f908ae03982df051a08aa0a4c5f70a1e4594154874502920f921e5c8ed10f2178c2a185b50986197c119834a86df177c47e436b9cea0c2c352865e861739d436d86d903fe215a183ce7510ae1b7a164c36b06da40ca155c7df167d09ae0478fdf27c208e4819425f8cbe24ca118c5d3213217e2109ce350b89080e28b83b482cf2784368406b80d601120a3c6f7090d04c623588b92756159c0f38df281bb0814155406b81ba01ac395823102620a040a38607083e059c10187010c12181437185910b1243f40c5900d07623e020a3c33d00d6051c0d3883702620a0411890ff0e56107c1d882030b22161c3478f8d0a4e11aa101c3130e5601ac098828104620374148848302cf08c428d414782620a04118806b106e0374189872b0d2a1a4c2938591094504c6118806b106e0374395854702ce051c40082b704061a54348852d0a4e09ec76083e107be0aa4153830d00e600fc124825f08e606540848a9d0262065a101c1670e5601ac41b81471002107c2a3823101ba069c12f81950762080c1d283a11d820f2c8db85270e0a1a3c2b9828c8407151c2988313045e1a8c1248199106e200415b800706b622241968fe9054a084c148853309a9051e0b38547046201ac41b80dd06261cac2e981470bf23974305860d0a6a0aa40de830b03321a3412483c505920f741868323065a09ec06a826b0e0a08a40ea8203055e17aa164c1a7190608bc35182490a8e0e641d083c7032a0b2413d910d00a61b8c91589e101820c1a164c53501aa0b22185c06b028e397415485f90a6a03742e98167106e0c4c1f0884107323b0413d81950966092411780d50d460b2692e940c837b20dc3d485070d1a10aa0a3c06b0e56107c164841f02ce08c403580dd0e5606f415285bb062608bc35185d305221074185836f0eb61e3448f897b18da106c41b83dd04920c8c0a3450f8bee17ec039441d906e149c3468ec107c21e3c1b7d17903190c2e1178291088e14cc18986a30ba620dc3d4879f054e1d6c48f897b130231b44808d130af2101407486d313c21444760830a837b0adc20f8167046201ac41b80dd0e5614bc38284b50f52092402882a704260dbc34585111d821dfc1ef810d0fbe0a3c18681bd03290dbe24c850f1995084e38288370a5e1ea41538051096a084c2cb86be82cf08c403580dd0e5610741b793bf083e16ec03593bf083e1cac0b3436f81ba10742a3823100d620dc395836f0b1e170c08384870746069c08486951926399c695852d05d2409a2e2ca01007d170e395806b01ba10741b782310b770634109c837074a20440189111042627844fe458f86de107411880dd0dee1c142b9c19b031914c641b827b06461a44775916b0766278226ac0d506361ac21b7c41d0462))))) (q (q (q (ReplayFast.packedGroup 6 0x19c5768ad715c2411455b853501aa03ac1aa8eb3100103ae35890470d4607a2033c037001e19143a582ed0c161f5403385d3277e397412582a9037a1bdc3dd89b118da03ac5bb83eb046103ae85787d302ba182c3dd89b919f23e744d789b10faa040c157925d226219245b14067806e003c322874b05da182c85787d50fa620bc40089df06aa014c1d684b707a2069c0c38147060610840f7829913c21d6c36887bb080a26c44db8c5517fe03ac36d920d24162c249de806681d72c1c5ba8acd055e3502029c52d051a111480a81a707aa49242d74037867a003c1f787d300a600dc5d840538c8a0dec3038db506fa09b201bc00f07de1f543ec90af01d6014c761803715da2b8456d8ad90d3a14d474a40538c8a04ac08a829b265900de00783ef0c8a1f543ec90af00a62cec59789f3157a1a7429a87bb1362340c63685eb00520c8c5888d8f21b2008c2dd803680a7003c1f787d50fa642bc02985d31cba04ac125815d0f7626c44d789b918da167c67c8f9d059e2ddc5678b23017e008a167c7bb137233e47ce89b118da3b2490282bd0d49014e00783ef0c8a1f4c857932d00a6057629a8b7c80a7003c1f780eb0c8a0a6c08a8bd702861cac3ea90af0f7626c44d78d0318da167c02980cf1d9224b42458b77159e2c8c34f8b65033e02fc3e18f52822b19141bd83810d220e8452883c481d74d4c0758321278503ae00783ef0fa61f6485787d5022a04ac5a085c501d60ad4594412b8c1a19141c0910d06461a44760922b221e4124329876f2225045600783ef0c8a1eec4d7821b136242bc2e2882f0faa1f649968bd7035211cc30f811516762cbc90c869d064617aa08ac00f07de19149968bd702861cac3dd89b11a0626bc85785c50faa1f4c2cf805301d73b245df40538c8a1eb415a82bd0d761ae40e381d30b5a014c58b40e7873600fc0d383de80fb075434e8d0318aa00a435e8e2f059e104c1ac872d01fd004e620811480030abc06a85351b9e1eec2f085dd136226e46368c5510f233e42aa8f33059e1b0c2de88a110ce000407581a11fd1003e03e815d0c8a003c4168012801f1f4c857818d02ba01f415f800f0fa61f64073830d1762288c5d38b2915e63bbc5a08ad5240a1eec29d85430a8226c44db89af13722e346818ccf17fe2f644b3802907e20c5c0958bb90d6e09f45b580491e521f0c1e1440191963f721f8c15d0fa614ec5c6807d15aa1f645a08af3001e2ca45d38a231762039c186861f0c4607dc0248b6b04fa164c46f8a5c82571eec4d88d03005226e467c89af17b226dc5ff891d199e261c49592050a762e342a085430d3a288c2a38317177209f45b58049070607dc250851902560bce23f841309f60fc20fbc5410a860ad41d782f305ea07dc0f980f109650ebe1c98391107e210c87c86708707176c2eb866512990c5e15a81fb1ab22fbc8e2830f0eba20fc4218671043b073410e415d8fa605740c6424d8c4236220aec7d302ba2bca0f4d01915d50576322882d00fa0dec0ae874b1002174c00787d90faa42bc5d38b2916fa2efc5a083170a6a0ad48988bb91b921bdc2918df703ca1014696907d083610f426a89971719057600787d90faa42bc5798bb116522df45df851b168101f63e9818d001e01f432287d902ba1f4c200934d1b4642bc09b8b0f14462ca45798eef16822ee45b581d78f7644c44db89af0a8615045ff8bd9089e19c4077883f17dd057608187d302b906b659d91311671057603e87d50e961f640078da3215e04dc3748df7080a2ca45798b7d177e2d04672853518da31546c788790aaa1544799853280fb003c3ec8da3215e1f4c09b8bb100fa2e342058eee80fb003c03e87d317622c3c09b86450fb2368c3e9882d15e63bbc5a081d50f761a744d889b714c2340c62a8ccf0b261aec7178b6b05f62b5439583551d7e0a7c126407d80fa42ba080c48103aa4d9203ec7d300f9033e6e28bc880fb01f40ae85c50c8a20b4007813709aa2ec45c68a2316522c3c5be81010f760ab42ea8741136226bc893848d1276033c636821b07d2105484b8fa5066610da0aec15d00fa1f4c007813716fa04043dd85d50a6a42344d890232371057600781370fa6040438687e90f7626c46818c6d18aa01645d88b29161e2bcc5be8bb9055a15cc0cf8dbd03ae1cf2080cbb1177e2c3c57985b516f901f60078137173a2b9c5818b710b6a2452007c00f0c8a0dec416815d0c8a003c857832301ce01f42e287d90fa6443406487d506f606b40f48bb1177e2df40808b6a87031914191805306f620b48b583dd05521ff20f4c64506461bfc03486a7088106b62e28dc5174e13545d88b8d14462efc5798b4116fa2ee42ea8d991a720ebc49c893f11fe167c1da8bf71ade00a4226407d801e191419180e706f620b403e815d8e960e0440040e78c8a0dec4168ec7120901f6322800f0faa20b419187d300a644341bd90af01ce371423d80510272042406081ad24560784420806f070601f4400872b02ba1e645d88b7d1a7a2dac85a849481cf1914191805301ce05742bb400f867a003c081c01f161d003e1f7800f0faa19143ec90af1e5607a43e98401171a2efc0818bb90a7644c20f4cf2b07de003c322882d0e961f640f48dc91bee071c3e98405171a2d042c78b7c83d31f543ec90af0fa61ba2007c7d3161e) (q (ReplayFast.packedGroup 6 0x940798033021a1f6c29a815d00022da49b692f3025500ce0008013004a0ea407981010f7226c46368c55197a40f40198d03004e0282019c7ad006504060008013004a0ea43dc89b1035a03ce000801f161a2c0c57d83a90bd242a47438415038a26c439b8bcd0f5614e429b8c6d228a15640a787c315ad035e7958b04804b182c000802500c32dec0098b71102a2bf409b87db16f900960008013020600945d7852923b62e7401bca8d21522cdc4d88cbd09dd00960098103004a00dc08687db0a6a37145e4810d0fb61f7c030403780020ea43dc89b118da32f462a81ed207a00dc944803301431ee44d8903b03d100de3dc89b10f5a1ebc01b40258026040c012810d0fb61f7c29a8061014206f467240a180023b245de406180020abc91484f3167e458c00882c313850096131802480671eac3508032804b000400983a90f7226c462a9289020611c401280a1211a0182050c00107521ee44d88cbd207a3154636903b03d20404019c69f014200ca012c0010f7226c462a9289136e333c6368ba515e2349481d831d059615346e99365270a035c34f85e71056009412980f284c7004c081800107521ee44d887af0f5a00dc5e240138002004c140827b056e098c08687db00d61f7c0ca835b10760354124429f855e0f9a14cc27b0b7e0cb2131c0130319073e2f884ac822b0d8c2f98262806f340c6368cbd207624b481e8d8d0b85004e009803715fa239c5be87db0c8200045bd8011022a2dca01bc001002600dc086801f0fb614d46e281cf175e177c008829b114e271c3fd835b05310a6e00f82af05331f7c59b41cf806e1f6c0e780110026007c08685df05323cac3dd89b118da15cc20c42998fb6007c0868bb31e5616d457541cf800200dc0e787db002637140868535003e1eec136c9af24ba0aaa0e7cf2b003d039e1aa80e6806f2ec45878013006e07b45dc869b04da2dac81181cf136219bc3dd41cf9a0631b41b590111aba309c29b87390fd6073c079855884db004c58781ed17721ed434d89b11a0601640f48f2b207507b60008bc4806f2c3c00981ed0002165c2978bc514462b5418f80d50f7600dc4d889b9102631b467c90cf0bfa061c34b80e903320462118c5970a5e220c34c868514a107b60008bc514462ee456a8d2f0d360c7c06a8dcf17921eec01b85f3056626c43f78ddf18aa1e2c16940378f6a26c465e903d18da12ec81d81e90f561eb434d80a1212200dc56641e98f6a26c465e903d1a0612ec808844d0e2a356c15985ad058a44fa0cbc1970f69075602a8b36837b001c91d892c835b000462a8c6d1a062ebc5b4936d207600045788d2508ea13b46138f5b21ea410c269825b01e5065e33989b0830f17f42c4415d80221eec4d88d0325864b34247412b8b8e1eea009c0010026043400f87db0fbe04ac15b8281049201ac0ca85df01aa0d6c68887fa8257000400987db003e04ac5b98b7b0c8214c40088114825704343ef87db003e14d4095801102ba2b2c5679089156d05762ef9094825700049798ad3167e0c7c6254013802604ac140824902ba000484682a504f608a415b87e3065a065418d92c7055e0d6c3d58dd082bb0004095828104f6092415b815d05f20ab423c82290026061c1528d090659061e37f845f0b2e14bc28b84910a6a177c330415d82560924140827b0026057418d832c82bb041c152827b04520cb40ea92c7137e1ebc8fa412b82562df209bc00116f600445b98531152a2b82095cbb1002604dc587812b15aa42345798b291a122daa09bcbb1161e04ac0098001026e2efc594869d055a2f2429a85fd17aa408c243412b80262c3c5be81070256182c3dd89b10fc600040ae8b37000e2eba0aecd0302ba001c6c38adb157a2cb49b292c682bb00045698b69137e2bc2095c66f00c100de01b844c8027004c0c6408586da1ad2009cb7d17622c3c042813715aa2bcc0098b28822b17d457040378f7226c462a8c6d01aa269438a8555086600da042c08516ad03ae2f985ac810b063404292d30c1601443b288370dfe14bc0348eb5204a3c0c6f587a70f3e3b0422c81ef04121de414f8e9b087204b402081a70936065c18286750c660f3c0b480c90fc62c3c08a812b16e603ac570412b954a2d0208ac001175e2bc4075c1d511661eea042c60b00cf2c3c030c001178a2ec45798483177d00de5e493fd05620acc2d6400f83da0f32000c6450002003c01b874b05da434c99640018c8a003c01b8001010a003c01b80010c0e0182000c7d300020632029c5231a5a37da000c645001e20bc01b87d900ce368c09b874b05da42bc3ea87d305f604ac40089df00a604540008b2f0a6a06b2000c645001e20bc01b874b00ce0bec095880106aa1f646d18137215e1f540008aed15ae2b8455b853501aa03aa095c0370e961914007882f0fb21f4c9df8e5d0b720aa40d3868d07ba0e241dd40018c8a003c41780370fb2019c6d181370e960bb485787d50fa61abc32c880113be014c08a8b0f177e2df429a9131159a284c0004115801e191401b874b13be14b441788010dee48e43d48a5107aa12da033c037001e19143a582ed215e20bc3ec860b00ce2bdc5978adb157a2cb429a80d50f76373c4d885d30bc217746368c55100215541aa840705a640bc2de4067806e003c322874b0c1642bc41787d90faa) (ReplayFast.packedGroup 6 0x6321cacc6f04910e36127835386a607b21c4c8370dee14bc034907b007e069c31986950bf6143c4468fa287031bdc11b873f107a16da1bec2ad09790dee5b28cfb159d0db60e286a318950dae41b87050a5e1cfc19e82e5034e18cc154850f0d290d8e41b85fd11060d8c2fd888c86c720dc2fe888305ca0aa42874353961e01545a0433d8e7e01920f1c18d16ae2e9c0f181ec83ff02349b5813d0dee32146ec8f071e3a10f43a392e50d9e10146a3815e83c7094c0f181ff0f7226c46368b7d14460d4c58741ff849e07fa0f1c25300260cf437b8a85011a1ee44d88cbd069a07fc8a0824f1cee1cac04c84511e5a32141cd8f1d0382078a1a6c237138a3ce219ec18d067a094c00986af17722df40f68ba714460adc5878af303fe42a425d89b1136e38345e68c6d199e2ffc12d83d3069a2efc0c189a3238a098425f87150d12232c80343539e1219ca1a6c70d10c613441a98550867b06341298013067a1ee45dc81ed174e288c5c681ff069a2efc3518183049e0d664d88cbd017702ec73b434d935e086c39f8ce716d64394127433d961e094c7e58013177207b45d38af303fe05643db8b6b136226dc4dc8cbd17fe33e44b38e930fc62efc07791c514462e9c0f6825315aa0124754833b8bb21c0c73b431f9b4a2bb218ec0b7030612fa178ce770bb205c451942a1903e164431d868721fa140c072401380260bc43ed8313045209ec0d987df032a27b4196407980f20a82178c013031906be2ce852f05e2499487f81a900a216bc2868e9b149a20dc2ce90ff0a5e0bc49328de703521dac028859b2469000600081ae830300040c0431b800249ba0f1c00103c50c0e000861a85db000430c42d380021852089c0010225012e000804a859f000439342cb80024f7a162c0010cb50b0e00084888583000432342b780024e7a159c00107190ac600092f285570004294429b8002195214cc00109e909be00084f284db0004273426980024a82131c001098d094e00083a8849b000494641ff800218a20f4c00124e107560009058839f000450f41c580022ef20dec001164d06ce00082b6835b0004586415f80022b4a0aec00116f5053e0008bb6829b00045d2413d80022da209bc0011715019e0008bae806b000459f40278e720e52009c035169a00d403387db004e371414d8013021a19745c1410380022ebc5ce85291ced004e000802700ce1f6c6e2803517522c145d780130fbe2cdc00388e112f626c4081863b0b2232442c380e9087a25bc8c19179071e0cec58f4103800214a43db40f39d1e07fc1a640d78e6e17b470640d18ade3962053c2050a4e1a1a01ac067004e007c01a87db0022029c6728d03000e36f43ef8ada806b00040338027003e3494672800115e21f6c5de80a70d36340c62a8dbd0c2e1cbc3dd8001177a287c08689af01fe1ebc165803506b2113c23440a780021f6c5d98bb715d604f44bb88dd1f521f7c59c409b8e721fd412b86ba80fb164428b406783da01f40334065906e1dac3cf87a10a4e00da023c61f21fd00b6297802d0461009e0008027175e2c145d887df03a9009e000802700ca011c3ed83a8808f01943ed804700fb2c3c02a87db01ad011e000802700ca1f6c0098b0d1a4a0004578881316ae01845b480d10002287c3dd89b1136e340c62a8ccf21ea3ccc02386a115a6012499c809b1fb9011e3dd89b11a0617d435e84d1008d01ee000853b25e62e941268ad280cb0004013806500ce1f7c279801f00f620545d089ed15cd01ee0008067003e009c03287df09e60abc3b6810d0026151c50f92f3177a2bc4692807b1ee22da43dd85f51d9226c44db872f0e62315403e8ccf0d860124200407b8002102c263406580ca019c00f8ce50fbe340c0038103027a2b6a032c00125e6019c00f801300021f7c59f82af16aa00043b6810d0cba2e2c21d92a1146101862ce86ff0a5e01840328fe704de09a43d38c83034e01ea023c001143e26c44db89af137231546678cf9014e011a013c0f30fb600040138baf01e6007c0088001175e1f7c8498b3681ff0004136402781fe03cc0138d49021a1f6c0088e770fbe49b2095c1f107ee441428a40278cb203fc079801f0026151c3db89b11a06315400380270582040e3ed87df167503fe00080f3003e2bc407f82ab06b2353207fc7df0002287c3ed8bbd25e619343978731098624242ba887d09b2234400f8d2515e21edc4d88d030d7a26dc66789af021a004c2a38b3f1fba0abc92e831d10f246bc07f41018f9a24b2053c001014e2b4c6dd8049029903ce5d88b0f00022f1457987b71362340c09e8bbf0366035e3f18b4081a31f8c59f40a7800203445694065906e1bfc030852f1f463f9a023c00118aa340c2a3873d09b2130c34e88d10d7a3f742028047014e2da487a804900ca00d403e88a4814f1bfc2978682810b06a404240a1809a0042030c6ff0b3a49940288c8308ba39ac01bc2a7007d00ce29786ff0f3d009629a815e8027004c012829880270094140801300020adc19485e904f608a40c687db0fbe01ac0ca835b0ff6271c46b8a090659009600080610066035c0098033004a3cac000801f161a27ac5818afb075217a420a87b5038a26c43d58c6d197a029c0e785590fee1ce40a7839f06c900ce000801300662ebc29491db173a00dc58240338026))) (q (q (ReplayFast.packedGroup 6 0x34a4282810a81cb02143ed801f0fbe02b40728001021a0444003835b02fe26c435187b9102a0a645b88ac90a6a1a020bfcb75151a2e7a072cba116762a345bb40ad8002021400f8d0710421f7c3ed810d0026056405680e5065206cc189806b032a17641ad81470dee32140b5c50507ea05460949172828f06cc3fd89c1046a27244c5819505f20c9411786a301c20a4c24f85430a8220fc33882330d8a0d22073c54b102200fc3ad816b0615039605680e7002602140ac813d0fb6071400081bd0fbe00d40e7801f1a0e04349b587bb136e24740eb814f0eda07fa056c013010a0564410863b028e16442c380e50ee6152c66e80ad0c12223446740e7802602140ac882101ce1bdc6428505025250bc01f40e7802602140ac8001003e1f7c3ed810d01ce162c3dc89b1136e26e465e800717fe33e44b38adb11262cd459c8b2d16222cec55e8f7b01de0456024833a81cf01541374001810a007c08687df0002039c08a81b305220a7c0ca828106b60e5208ac0e7000202141d287db0fbe208400f810d002604543b686f70b2a45cc7838a7125a2082430f8db326823c840c4818f060a101426283fd02220ba417f879f015e305c064872b028605445528ea71c3d0456042810d0002039c2e287db0fbe007c08a814f06da00d208ac10d0b8a1f6c3ef8115055e05e454e8b7522622dda0bccacd22622b3a08acb2f22462af2073c001010a0e943ed87df1042007c086851d02f2039c0888115055e053c0ae81c502be053435181be82f320841d2851d0c7600c41d4819a822b044400389b10f722054558411184de09345978abd0a6a3642000c0850fb61f7c00f810d0026000408a811103660c941178291053e0c4c03581950a761a8c1ad88a51382234c3fa87fb0bb2178c40b89d1065a1b0c12441118026021400f8001022a1f7c0888035055e043409b853b029e1f6c89881c4822b004c04283a50eda1bdc2ca9173011a3c1c968820925fd04460098085003e00043ed87df05ce043408886590e021eec4d889b7135e001c5ff821b16722cb459d8abd16622b6c6f186ad0d4614ec8e281ba8223004c042801f000203563ed87df021a1eec4d88c55000e30c459a8b3b1662025e310838a80030e943ed87df104204342a5851d01460004395888d0286025c0d98325065208bc14f8313032a1764351800706b625ec3fd817f138e27244e0812911ae229c4c588ff04e630ac070832d0396074409f409790420e9428e80a3000222340a1872b0a961f6c3ef810d012e073c0a6814f006a057c0e291c90d4626c44db89af01fe3154495898717fe03840bf812904e64dac2278f33027d028e2ad8030812f1f7c08680010e56025c40a826f1592001c4d891c8812f1ee484989b122fa2cd2000c15910420e9428e87df000102160f68b0f071a03540db85c5010a2ca41568b7d031a04542ef8a2306a60ccc00981ab069a2efc3dd910313621aac04b873502f1025e2ef8cbd1b1e05e41b087fa810b2d5c0db80d5002606ac0f18111035a20dc0b083a3034e025c37b888704120ba47968c17014602143c386ea8223004c0f181ab01aa06dc41b8161034e06b41a683a3012e1bdc7348de122820aa4039812f022208240e087871e6106b60f1801303560b241c641518b8a073c0d68035026e05740e2936b02be07a41578ffb127222941ab88ff0d521aac0a8874e82c31bdc641917b1bd63c1c146803f08c614348bb868f0d2e1e7c0b0888c836f2d5c0d58013150a03541c681e3106e08ec0d38301036e0e748a08310836f06dc0c64301834e025c41b808d150a1bdc443834d060608246f080991e421e1c91b86ea85930e04181423b83c620dc00981ab150a035437b833d0476450404c888d0c1206a41ff8399007e1e649688bdc8477004c0d581e3071a1bdc19e8302836f07b45878af315aa2d040db8dae81ab03545ab410b93223052073c27b0476065206ac01303561bdc642838d03c620dc0a382b3012a069c31e82c9050209240d9827b0bbe2a7406a8195219e0e6c49e8d2b069a271c085806b05f6039c3fd42c98026078c1c681ab028e07b41648b0e82170424733810a8567051c41b86f7190a00fc28592d520f613147904147906e1bdc6428a850602320c01f814725761bb415393b105f60aca180c591106e1bdc0d3863d0d2616247f3830103224ae20d5c1ab0319070e3958e0c83572d5c1c681e300262c3c0d58b8d0a762ee40e18b6b0f7626dc4d78ccf123a2ffc10d8c5b1aaa18b45dc8b8d16d6111c32c8ad515e607e6010804903f23f2436f41c3971a14ec0f6870116fa177c0e141ab961e07b41a9838d03c606ac03b82c88357004c0f1838d06a60eb458781ed03560b265be85df0a6a070e6e78ad483572ee458788370b22070c16486091fce06ac44682a9177e1a8c56a8399239219ec34689b720122ffc3ad83b90db101de31e81a7106e164403b8693287637821dcc43d21f90e661f283e107320bea0e1c591106e33747c68565007e11ac153808503850eb61d48051073e165c38087050a5e20dc24c83b908b60b4c01f82a701090d4e1a9818c872b177c1ca43a9834e20dc297863d0b2e1a5a11dc281080606ca0d5c609111a3f9c2c888370ed640242938677007e08ec0d58586873f165c2978837216e1a3c0d48a51111a0a9c172438d871a) (ReplayFast.packedGroup 6 0x1940138bb916fa2d045d88b290d360ad43dd89b11c96017c5a0806516520ad45dc802716ae094c40989af17b201f45f78af280fb26dc5ff891d17622ee434d8b7d1362436415a892d1a06288c1c9839100fa2dac811830b0e923d04043407d97621a6c4d88d03202232f42fe8a230ada036444185d30a1e1fec125835f05de2bca02fc1ed16ae2ec402f865900ca009c5dc8b7d14462d04594869b00fa0ad43db8737136226dc86c892d123a14d406c8b6b20462b548a280f315e504ee04490d10346433a079c1cd1b72097c4eb40d9800217f400888370b2e14bc1d482310d2e051c1ec814880bf2ec43dc89af17b226dc5ff89b1197a340c032802717722df45d38a2316822ca434d903f1fa2035c15a809b00be1134079892d133a04ec38a406583da2d5c5d88bb9004e01945be8a2316822b543dd89b1135e340c6368af30cc6059406c80a1204642fa0b2c5350bbe433c2cf815b819a008a03ec69b0f6e26c468190111c1a177c03e41478e56004406dc76b0f4903660008597031642d428b407d8f6e26c4681869b197a026c4d78e0d0fea42fc1af8351081e11342a4820280cb07b45d8808904a61edc4d88d0300b232f463689af004e15b45dc8b7d174e2d0457982cb0cc61a6c8088fd10aea0bbc43e859f125a0dfc6a982bd06820362013c02703d900b641b8064804f009c2b6802d10262d5c03e8b4115aa01943dd8b29056a2ee45d8869b15e6288c4d889b7135e340c3ab892d199e2ffc5ec86630a8629746e58bef050e13ec1c983af0c6a166402486711186002a032c0010b223f7c0c580651d820e8431c8cdd247a05dc30281e1241101960008691064616447ef916b282a01c4055817707662942016c7b7136226dc4d78d03199e2ffc5ec8059005a2ee45948b4117622bcc52e82b50d3607ec3318bef01e60bdc6e5892d072613ec1f980bd1086166410e865e805b1edc4d8802716ae00045d8859103163f7c191883713422efc74d876b00ca00b410f407d8b2212ac2b185fd1026337403e90ff1171009e01381ed028e036c5a0414784a61edc4d88d0300b226bc5ec89b717fe32f45a08bb916522e9c0ad8af314ba1a6c15a80d71fa2198c6e58bef097e044627d883e81b72ec412987b71362340c02c89af17b226dc5ff8cbd01b60d741af8bb916522e9c34d82b501ae203c079892d098613643e6899b027503fe2ff902a804f07b400082530f6e26c4681805916ae0c8c07f8b4101b60d541af835d05ba0b7c0e380c917622b5457980270ae22daa013c54708e226dc5ff8ccf136224ac68182530ada2ee45d38af30d36336c50885d901ae244c01384c3121e10ac484800b14f21f342e040ff80020c8c0268bb10002094c4d08bbe81b7094c5e680d58bb22e9a044c2bf000102161518a50803f39dc3f985df16e1004e7bd80ef05e1000600084a50a3e16fc13d4007990a26a4410816a800300040228001000e022400f8085002600543b68f070dee207c53884e1019711b496d8204803f02240008085003e1f6c08687df169e2d445a38b2b0d460abc32e408980021c4c04280070fbe000400f810d0026032c3b686f70b2a321451880890322324406a40cb810a001c40f87df0c76000400f810d019635ac06a80850c76004c38087f0819702143ef801f021a032c06acb4516562a7455f40cb810a004c38082a080ab1c142c98477085e3edc0b2849b0a560bb2003c001010a1f7c22b87b91362036c3894001810a007c009800100aa032c0d9829105f20a7c06a87df0b2a06540f7800711c20bdc07a824881ab043429d87db06260a7c11789a311c209241be832c819701540008085003e043400980cb026e06f429d80d5029e1db42ca8f0703de10f40af906d0535035607f810c8197035402a8001010a004c065876d0dee099c1fb888d03520bec03f92ad007e44f42938c3b0c122f72065c0550002021400f87db021a032c2e2811116ea448c56641118b8a051c0888b1722462aea0a3cb7722462b3a065c0d50cb201540008085003e1f6c08680130e02042c0a38a13170a2c845b18acd15d60ab407a8daf009219744d789b90d561aa45ec821b19f20a0c13f811b019618420a3c6a30f7626c44db89af199e24745ff821b028e14ec63189a3092e0ab43168abb162a2b640bec44703f1051e3dd89b919f23e744d78bd9136e2ffc4d88b5b16322b1457180ef055a3dec0fd913113f2012443c87550a863ecc0e588f282172ecc50b8b8716462d9457686570f75035602a8001010a007c3ed810d0026042c2e280d5026e05740de81c5029a0ab42ea86212262053c3b686f70b2a3c1c21e8997080a3c7a088c2ad2261042e02a8085021a004c06a81370a76042c0a7808d191a0b3a085c085003e043402a813701ff14ec3ed80ff0389035602a808501aa007a072c53b02f902b629d8d8880ab0004042801f0fb6043400987df1a0e02b402a81b3062601ac0ca828106b6177c0a38111021501560568085003e1f6c08680e5022201540ae81c5029e14d407fc6a301fe1eea088c08500260fdc1594055810a04343ed801f0fbe02b408880011a0e015459c86a302fd0626086852f073e39a462281a905a505fe8818b2e82232cec5bb83eb154903960568001010a007c68387db021a004c08580e502ba0714373814e8217208437b85951352)) (q (ReplayFast.packedGroup 6 0x2d045118bb900061abc579804316fa177c29a806f16520ad4052883701022e343dd82792262195c3ad8bbf09ae2daa040caf3165207ec15a8b7d0a6a02045b587bb136244c46368bbf0aa21cfc20286d1038e1d5456a408196520ad45be853501b244c45df406f804e010c5be85350bbe2ee40018af31682288c35782e700de19640688091171a2dac893893b0f76111c20389b1136e26bc667891d17fe086c99b8c5b1d12180431680b103f203f2021c00315e6009c5a08a231772010c59482b501022e3406d870116d62b5432b8dae81b72e3429d8a2304a62e9c3db82791ab626bc36b913481032ee45798b2903f60ad4038805104a601543db83bd136e26bc1c88393199e24745ff8bd901e628a2021cbb90006009c01b808104a62e9c5c680b30f6e135429d90cb16d5009e5a08a231772000c3578af300862ca415a8027014a036c5c68d2f0f7626c432b89a316d60dac5df40db95e607ec15a8a2306c62dac3dd89b7135e333c48e8bff17b22fbc514839107262b5406d875481e72dac5dc8af3165207ec5118ad508fa036e1fc80ed00920944421830709f613c423f40a596fa07ec15a8a2304a62e9c16587b7077a2f3470689b713720e441c9835f06ba2ffc4b3806510c6133426886691aa6114c9f340658f6e26dc5ff831d190e0444906402782722ee45798b2903f60ad45118253174e1edc1de89af07220e4c5ec821b1452009c5c680f90c4e2882013cbb915e6094c3db89b7123a333c5d38b2903f6009c56a8b6b08fa0fe40248251202e210a021c00100062bcc5a08bb90d5e019403780a500861a4407f8b8d1a5e2dac37187bb0bee26bc89983be80df00045be83231446094c16587b7179a38344d889b7135e0d541af835d18da445416e8bfb0192071c2ac837f09a20fb43d5844d10c6045c1da406581e6019406d406d800201bc03681a906f208aa0a3c9fb13fd0246000869106461c14028809100de0de49ed941508463b0422a84948123000402887050d2220dc44686e3096a0b9421682a7092a3cdc0484037800220dc19186911d8e223437184310c0a4bd42b484e9011e12a43688ec105b60f7c1ee81a7006d02ce00083231d8e02ca021c0ff008504e600088370956013409c888d008e4bd40f284311d7230848b282a904e208e40a38527007e18cc7034147906e40242a2868e808f04e408c888d028e000421884290d8e011a0a3c00109561b442b4855f011e14b4257902c8273000425581a906f2038c0b48569229a199a08cc2d5000103fe0008837064601bc0d485fb282a0e1c76040438002014402687050d2220dc44686e305ca12d42fb842d054e010c27485090efd03ce000869106463b1c255888d0dc610c497a84e9094615a2043c7050632014413b800100a21c1419191650dc64f6c211849b12ba021c36540db80020c8c763888d0dc610c42ff8ce70529036638283a90679034600083230d22018c09c8eeb133e0424181873f067a1dac363921d144a00da052c0010bfa0c8c34881391dd6018c4cf81e70a1e2f743718d65095e0baa050c37b15d9021e3cc818480e300042c88fdf206601c4371837703ce20dc44682a9275609c410a922304d6157c5288c170ac233744b2879a810300041918ec70dc62234038843125ea267c2288303096228943728ec122d501f604481dd1fb9019600083231d8e2234121405da7d24452023c08f2445009e000842f1f6e11dc07f855f0ba6070a001cb5703da009c5dc8a23171a2d045d8869b00062ca456a8017856a03d43dd89b1136e26bc4968bff17b2086c29f853d17e628a4141839303fa0e1439d86d91d8a1d742294003800201945d88bb90d362d040138b8d102a094c4098691002e34bc5be87bb136226bc65e8ddf0b3e000c2e980470e72013e1ae87fa808f24b415e8c6d1446008c56a40038f7626bc34d859f1446103c1da889f10b226c449682bd0ce2086c4db8bff18c610546819011137233e465e8c6d15aa000c040804700ba198c39c835d0342013c3fd854f023d011e22685f30045000e20a840f000618d47a38a0d22da034c02786630b59005e000806504a61a4419182e717622ee434d8b41004e2e34511881510262b543dd89b1136e26bc4dc8d03197a333c48e8bff043633e400b853b00fa316c356892d0b3e00445df8a6d057a30940e3920724120b841aa860501921fec50685e50ad61d7c0dd800316d6011c1f4401780ca2ec45dc8027171a094c56a87bb137233e44d7821b136e2ffc4d88d030d362054255804d00222efc5368c25080a15a42b180c90b3a2dac22386d501de317400b81b1000604642bd81730c5d01965d8808900ca009c5dc8a23171a2d04594869b056a1edc4d889af1a0632f44968bd9013614ec06881fd108e22ac0ec80a1184901965d88bb901122d04013869b0f6e26c44db89af1a0631b465e8bff0436016404d8b8d00ca34bc5be859f114a40447e782bd089a16b463180a51246080c3a48165094e11241fd40658002009c5c687b71362340c02c89af043626dc5ff891d199e1a6c19189a1177e017c032807d80020c8c7638b8d106e1a4474d8ad50d5a316c03e86d301b501f656a88370cb22e341548af31fce06bc0be8b6a80cb00043db89b1064626840268bbe80bf00043db89b1064626845df8ba701ae0d64026402783da) (ReplayFast.packedGroup 6 0x943aa83f901a6094426140df962e2c8c58a85df0a6a15442a986a301bb101c069820301be1042068cac30a6a0372006c92b18da2c4459d8abd165a2b6c59786a303f6177c29a85510aa643646b8875507f2363c069825100190196000800300260a3c00c87db021a1c040c485c50f7626c44db89af18da32f45ff8bd90436051c03280dd01a21a8c4d189a7056a0aec15e8c630d5a2c5c56c85df1a72471406980f38b0a19f406fc261009d037655d82b502f103465918aed170e0ad425e40c3832e2b0a032c9b118da051c2e280d11661004e00c80030fb60434062801301521eec4d889af043601e4061881500c9030e5c0853b09f901963dd89b919f23e744d7821b17b226c465e8003021a3f44061864f012e190c5718b1903f60192061cacf012e2b1203ccb110a222cd2009c003003203143ed87bb136e26bc4dc8ccf17fe2f6467c8013102a09bc14c8ba115ce41445af8ac9056a3dec0248bef0eaa0fe40778fb310d9004e3dd89b919f23e744b389af17b226dc5ff89b1197a000c00c80c50fb60434061807901ba39dc3dd89b1197a000c0868c611fa226e467c8f9d19e6006435787db0026096c3d587ad0d461a2c5768863077a0ce411240dd8f7626e467c89af17b226dc5ff8ccf17422b9c8288b5f163a02dc8e280491d9a0fe40778fb31085004e3dd89b919f23e744b389af17b226dc5ff8ccf136232f400187db021a17647e88c6104b6037406f80e500262b62072c0ef238a045206fc7bb136232f47e889af17b22b7c58a81fb00ca3b3206ecb2315da17e418f8b65056a07ec74784fb02e2210c1fc407995922b0455d8079159d004e15a8012818702243dd89b919f23e744d88cbd16762cd455e8b2d15b6060c6308e7700920d1c3eb40a98032014400187db021a01543dd89b1197a02a439580c3003d02a600087051f2a39a403987db021a1b2c366842303ca4f4409a80df048e02a4249803f02521dcc22d85250a25031600088210fb60c8c1d289dd00863f6c0f78a59041e1eec8bc8c37136e1d6c3828bff1431030e40a8b710a6a13f203cc2b51fa2004a00cc019169e000c3ed8019002201e4001810d0f7626c44d78d0318da32f402c8b2b169a2afc5a282c3009e0592058c5a10b2e062a03cc7bb00061f6c00c80b11b8a26dc5ff80c5018619e403c40c3803203144d88d0300b2000c3ed8dc5018503164d88d0300b226bc10d89b717fe000c3ed8019016219646e28011021a031403c89af043626dc5ff891d199e26c44c38b51157e2b745a38b4301c2036e356817c818b000465e881f0fb60434297859d0d0e3f7c06290410496174c3fd8b5116562afc56e8b4706be471429d86ad0c1e077c49640d996222cc40728b2c80f3207c31d85911922161c4fa8f790322118428080dd00f1030e5898b2b168e005c55f40b18006043422b80110063048470640198002006400187db1b8a0044086803116722dd40528535051e3a5459040318f76000400187db00220064058828f1b8a04344d889af1a0631b406180590062171445289a701a20ad455d8b1715b2198c0b240d1935e086c5888b3b165e4fb401d40318002000c3ed8dc5135e26dc5ff89b11a060164086828f018630945ec803101a2036415a80cf0a6a150c5bb8ae125322d647bd81cd07261d6206ccb171aba2c52068cb3b165e06945964031800218ec14788210a5e165c1d48c45206e00c41e3940081872cdc58f8ee516e502c600c80030fb63714008810d0f7626c44d78d03197a016400f8103102a09bc85f8c2516e22b9c207841703a6177c29a8203237e113200cc00100061f6c00c8bb317522ce4008810d014a0a3c59082b50122102c5c240918b220242052cb9f04da1764706401980321eea048c0011fbe0a3c410863b192205dc1bb82a90b520f6c018903700360f244ec4043800220841d289dd1a36082c084854b196100660008043102a000c3ed8dc5002204344d889b7135e340c65e898717fe2f6410d8091051e0294058816f217e101400c86430a76167c45282b5057a2aec5918ad90102471407086630ba61ab431a91bf08190066000828f0c7616444fa85870ace0b4400c40b180020a3c6818059130e1f6c6e2810d071e030c4fa926b0162042c0378c25056a038406786d50cba20fc2a18ae3039a19c2061c001071e014414789871a0620843ed810d0a5e167424e81db015645942d4803101620ad4496853b15c62e0c0fd8db7217d02c60868abb16462b6458c91c501c21ab41cb40a580020a3c5888adb157a372c0fd875b0dba10f4052838f00324ddc2c8933c814b043451891831662187c42840919362340c02c89af17b226dc5ff89870fb604341558b3517422b9c61280e1039a022c8288b1d09fa3b342a185410185022e000882106460e944ee81ef1fb648343ad917904162962040c08b203a494a037cb1516b6005c56040438112000c3ed8dc50022043402187b71c1a26c44d785d30bb2178c2f28d03197a2f6402c87f500ba0d7426188ad010201bc0b790bf184a10142b18591011607649bb4081930e340c19a8337125a1d5c2a185b30e462eac3c08aec80df340c02c8b9d09fa080458e405d81122cdc04d8364808700043ed8011021a0c8c14787b71c1a26c42ec8d03197a2e746a18ba080072d5c00181ec804f01740004003804e)))) (q (q (q (ReplayFast.packedGroup 6 0x174c03c80010dfe3e5473480730352122c41b8061015a0e1c641803f054e1302058c0010dfe3e54734807322ca4f6c0d4883700c243cc6fb8f2d080a079416c812d02d2174c28785c50aa22df2052c003001a20dc03087b9136232f4052848b069e174c02880b100f202b2058c6ff190643cc73581d5054e0aa4039803f09ca1482056c837034e18cc23940a5906e01843b2804d00661cac3f980798bbe2df2020c00d106e000c020810700c201f403c8a2316822efc5798d2f15aa2df45d88c090f761a7476481d3039a26c415e8c6d1bbe03ac011407d800220dc0308323020e058473483aa80f320dc03080410022270c1aa80010dfe0c8c35380c105ba169c7e385a4801b0004001800d021a1f6c03e80a508ae01e4051872b04320042052c07d001a1f6c0868471000626a403c8d2f010e028c40a826f0532098c01c8ba116e22b2413a8d890bbe251c34e805a81471ee465f801e810f1f6c395908f002101e6001800d135201f43ed810d011a01e440a82ab04de0a645d08ac90d3a098c01c80ac80f300343ed8003011a004403e810d04fa1ee44d889af197a086c11681031cee1fcc03c82b5174209d42d88f0080fb0224001800d021a1bfc0aa801708ae00c200bc0010eda0c8c68d917922e2064c8cc8fac801b2d5c12980030dfe003400b87b9136201f45a08087171a2e9c6698b7c810f094c3dc89b1174e2ec45948b7d056e34bc985407d8002003400180170dfe117c846807d11aa321473486f10a1641f48b288290f061e1c35f407d84a61ee44d88cbd05960d3a00bc017010e000400b83190dfe0c8c353805108ba1102020c0010dfe0c8c3538e2100d20b3422c80258082169a00bc0010dfe0c8c353845f0027000464284e2801b094c00186ff011a09f43dc89b1135e26e465e898717b233e47ce8b4115aa2e3400680f5056a2fcc1418ba717620e4c7e88013069e00445df85ed0fea1a7405b8337097e1c7c39184f70c69004e3dc89b1197a3f444d78bd9145207bc68187650dde2bcc06b843d03e641c442387ab01361132006c00304a62ca4000808d0dfe00341aa9165138614ac39580110eca0f5a006c0010dfe0c8c353808d240e01a40f582650309000e0068713000200340a780030fb607143518035021a004c14781bd056a057c9b5801700fa04f496f802500e204da03ec7db038a04343808024802f000414781bd056a057c3ed81c50d46073c0868017026e02440124013801a053c00187db038a00d40a68013027a01f49b5815f014602940de40a9a02e471443640a78c4a0c3a052c1fb00921eec3aa89b7135e333c48e8bff17b20fe480b91c5028a3b32051c0c5029d01f60a687db038a1a8c01a81cf021a019c3dd89b1136e26bc4dd8bff17b2086c07790e5026e010c0de815f056a268c43c854300fa20fc33885cd039a4daa03ec2b51d9a0bd40788384802705343ed81c5029e04340af801326d6014401081bd056a009402a8651026d0096373815c8043010c00cc0b3010d004e0a7815f029a20843ed81c50d46073c08680670f7626c44db89af1a06333c5ff8bd926d600a404581bd240a372c15a8bef0a8615043ad838f1d2e0c5a006c0130032000c3ed800d004a19640868b4f0f7626bc10d89b717fe24745a88add168e2d0c55f91c5088e316c356802080df111c62d80be8033000c3ed800d0026009400c8701000604345958b4f0f7626c46368147135e086c4db8bff197a17145a285df0aa62d4456e8b47157e268c8e28c5b0d5a034c06682bb01e50096001810d08ae1edc4dc8cf9169e3e7422b87b7136232f45a88b4b168e060c35180ba8027000400680190006004c40f863b004a01f42c8858700de3f7c6b5888d026240ca03ec003001a004c01287db021a2cac5a787bb137233e47ce89b1197a31b44d78b510d462d141618b43157e14d42a980dd0aa101be40f80a70145009631d881f016219e2009c00d0032000c3ed810d08ae1edc4d889b7137232f45ff8cf912ce2d3c0098f9d16562afc5a58fd116a22b740728b428027115c3db89b919f226dc5ff89b1125632f463686af0fb60434238870526920d9c7ce80c316562d142ef85350aa64ff48688b4b0aa2096c5a88add09a20c748e2842b02450036000801900061f6c086800d14262ce45d98aeb159a004c32c828f16420ad40128b631b5e01244d889af13722f6410d8cf900ca2dd40388b851f7a09fc07a86ad072218ac4f24065997a31b42ef85351b1e0b1c370402580020a3c5908acd021a1c14380852f16ea06242e285df170a1eec07a9127135e101410d8d8325e1004e006800300322b3457587db17662ce450986af021a02945cf826d0e661cd42ec87b7179a26dc4d7809706be333c5ec8b85109212fc02180a9115a232c5908b63009201f47ee81b11d9a0e447e2400d8002000c3ed810d002619641478065001a042c3dd86a3136e26bc4dc80d9199e24745ff8bd9043633e47ce806f01de009406880171ef6190c571839303f6012444c40d195b2036c58c40bf8d5a07e2012cab715762884562400d800201940018013051e208400c87db021a01c431d91110f7626c44db89af137231b465e8ccf17fe2f6467c8f9d001a034406f82b5004a1a8c4d185350a862d6494c838f01cd009615a8c6d15da2d945bb81fb0bbe14d42a980bf1ae2) (ReplayFast.packedGroup 6 0x2dcc5709205162d006e00083f7051e1db431d8a31222217bc01f801b08ce46ec37a4057801204340268011001a2cb45978b370f76177c9fd404f8022028c3dd8815055626c45b88ba116be1a749434039800200240268011001a000c3b6882100ae02e43dd89b1135e32f410d8039051e0fdc1ed804f00fe1fec1aa80811fce182415490090aae427c16e855d017620341e440bb90423af48b940ab96460ad4060408180020fdc1ed828f0f7626e467c89af04362f644d88d031042004404082b5018202ac05f880d0d2a06641e382df05ba03240e390a5017501fe00083f707b60a3c00887bb1362340c36089b919f226bc10d8bd911da208408685d30fde020415a80c110f201fc05580bf071e0e9c7668345068600fc0938125037213ac43040ab8d32066405e407f80020fdc1ed882100fe20341e0407f800245941fb83db10421db48b99411247202ac272867f0ad20b5c03f40c1821a2b3c5c392a710a202de1c7861f22e5013e00687bb137233e44d88d03001204340268011165a2cc459d8b37009e2c4455e8adb0a761a74532921500923b244e98409023a046c15c814b0f8500e60008815021a0044131826f007202dc4b58ed48173015c40a800d0012043402680110086024430e82ab04de282c5738ba116be1a743dd8c09039a48144d881d30a8615046818cbd0c7e274c22680b38bca46fa02bc00d000600242a3810d009a00443db8e0d136226bc4dc85d30bca17642f18d03197a2f6467c86c100ae1fd41ae8355089a130c2ba805d10f6228c05980b701020ad419880b910f202f405f838f05ea0f2c6c7892d0c7e03e47a740bf90421db48b994110cfe42ca05ec5650ac603242028a6501772d8457485cf159502e60448b65159e15f457640b782062b9c5d08b1d0a0e2e02059c0110d820434048808102062b9c5d08297240900265ab804d001a002481186f2816300041918691077e18cc318881a812720dc69481410a5a136c34a81a721e5017e00085fd106e0c8c3488695034e320c02f8213282a05d47b4405fa32e0c9a004c04d06060004026800d00be1eec4d889b91a0633e4049881304a62dac5c6800914da12ac2028ad50ad2012406485cf0236066407480f5070e169c5944093801a013400887bb1362340c3608cbd1386383402b835502a60d7402e8bb1177e2e34594800914da429490284cf039a1e5202fc05f1026094c01685fd095616446a883b7030d017e6a4804d002200341a787f50ba60d540a987b71362340c02b805d17622dac0048bbf15aa2ca453690a50d3a0ad420284cf081224b42b487c3019202f467d405d80020c8c9039115038e032402e90a516c22ba42b88aca80bb2d94567857115d9015e00886c1069e1fd40a98b3b166e1a74841805c809f2cec8528b36809b0414026800d0fb6013c02b800100be1d0c8b28e9b009e000c3ed8765009a038c88a80930f76094c4d7860916822bcc5c68b2915aa2f6410d853b10a2360415a89e70c3e10f40f78bdd0f261bba02fc04f0fb60134006805f00af1eec4d88c6d16fa408c02b8b8c80bf013c3ed804d001a017c049881516822dac5798b8d16522b546d7853b056a03d402489af13722f6410d8cf905061ab427c89e48127003402787db009a1edc4d789b917b2086c67c80b10cb22d045b58af3171a2ca456a853b056a368407a86ad009218ac67d8283012502c63db89b912ce26bc10d8bd9136232f4679804d174e2ec473b85d909aa382406b8a2316822e34594873910a219b415a81710971017e001804f0fb602c4129804f001a1f6c02687b7136226bc6798cbd1256086c5d38e770bb213545118bb116d62e3439c8ed50eee017c45f80b9105502c600083231d8e1d9441b8691087e48e48048ea5048201cc04784b10e51013e02787db009a00345be90230a6a1eec2ef8d20809f00043ed804d009e1cac74d874501c60dd412980d51c19013e00187db001a013c4e38cf30f6e094c01680b0809f000c00687db009a013c05982530163000405880b70c0a4592059c04d0fb6003402780b30f6e1fdc3f989b1136e26e412d8ccf19f22ec47ce8b4116d62bcc5948ad50e6e0ad41af8049098613644688fdd0d66073408040b780021d9441b859101623f9c1549009047a19dc10884650b0d02ce00680030fb601342e985d9174e02c600087650b2210ec6a8856302da1ca448890250dea46847fc808f09ba437411f404f80020034191802d04a603543fb835505be0b7406481c716d62bcc2b88ad480830af4764400d8006003402084e1009d02be7ca8000814b0b0c70640798a1e18cc0fa404f96ae0106006852f000620dc020876d02550106000800d000620dc030852f0dfe0104245807914462d045c68d2f15aa2df459482b5009e2ec41c08f951cd201445df80730b46050c05283890bbe02c449c893d015e38a2058c5df01ea0ad423890cf0aa203342028a15087a15e47a48947129e1aa4355805b11d219c4315883f17e502be1ae80f5056a2f6410d88ff17e60a0c35683390c1e43aa052c0010e561fac1308df71e5a10140f29251015e1aa40b1404f809e2efc9028af2809f20dc0308b7d0eca013401985df0f7624ec3959127136226bc06980cd197a167c02785ac80f3000c006848b106e018429787b9136231b465e80a500a2168c058872b0fe6)) (q (ReplayFast.packedGroup 6 0x10ec761803f0f6e38341ff89b11372174c0cc8d0319f2354405e80c9159e2bb42e78b6480b32b3c5c38b2301ea0282019c0150022000c19987b5042e26c46818cbd0d820d3c0a9824f1cee178c5798bb1174200a601480888047000c3ef8033001200545be85df0a6a2bcc5d88a2315aa003c5df87bb019e30244d881b503a631b401180b5219d00ce5ab8009002a01440018039006620541298bb11772003c5df87bb181226c44db89af038e340c667891d17fe086c052804714da2974202843d00b201bc2ce8e3080b3000c2c880770ac640d4042858c806700546e2801100060ccc3da82171362340c65e8059069e178c2f2803280df2bcc56a8b8d00de2daa015c7b5136232f42ef802b0fe500ce044809b176100ae29a85df00060ccc3da85cb1aa626c412d802b09a200ca000c20b000102fe108800081771a4400040b987b6000203ac075000102c688a8000815b453400040ab93ba0002052d2070001028e1478000811f023c000409588de0002049c373000102260448364810f41240004081a522000203fd223000101ee8b2800080c7018c000407981121f5a034c3710001019e144800080cb346c000405f8646000202bc0e30001013e16b8000808f0b8c000403d85be000201cc369000100d63ef8002806731b465e813a802b1f8c0014009849e000e0019321000200540018ec3051e002400a80031d860c3400089dd1042010c7ed80190062018c026820e806300044ee8ec70dc62234542843102cd0026000801500063b0c1478003002a00c4004810d102a17643da89b1197a1f6c1a7403182be0c849b540158006003e56a832115e5002657383211591000e007810d001200e409b853b000600c401a80330e264dac00a8595009a082402540158fb6071403387bb240a26bc0de821b002900ce40987130dfe1db400b81bd007a0fdc0198e6b220a076a01ec15f01ea1f6c086814d00f6352c2ca894f03de23a4514403980121c4c0448009000600c400789a9027a1f6c0e2810d006a073c021936b003606f4025814d056a019c1588ec90f7614d44d889b7135e26e4681892b130e333c48e8bd919f200a40af8049070607dc25086230a320bcc79a4031801200e401e800f000600c402387130097000437b804d211e11bc0f2888d0e9a1722023c76d1e0e1bdc09b810d0a76005c6f587bd135e086c167881f0196145201ec00f001200e409b80030f7226bc10d810d0eda01a475a843d1d12428430f814d09c209a48c1403980060024007803100721bdc6428713009a09a469981508073000c4d4800e8063002401a8003001e00c40de82b500ce04343ed81c5056200e432e87b7026e26c44db89af1372340c4958879125a333c5ec896726d600a4389936b021a150c09e87db038a00d40e7801b029a057c02481f70c4610d425086b701ee1f0c0f982c480731f6c15890a70eda043429d8f71026d00c63db89af04361c4c00ac00106460e9468d917322e203a4025400f801207b2006c83700c10026001800d0012003c018881316ae115c37b876d1e0e005402780cb14e100c60018039021a003c004803d014a00040018009007200f43b68f070dee02bc007800d150a01cc0718031103e3f9c1ba8569085211b2018c039021a003c018403d8112000439581550432207c195403996ae003e00080030012003401c86f7008e11bc026800f1026094c5118b4116d62efc5be87bb136226bc6368cbd11da24ac10d803d0bbe14d42a88d7100a6101c05987fb06aa0d7401384bf08222ca43d686ab106243ac1a584a1107d00f600086f708de0134057850f0079014e39587eb0ea5013600086f71042165400b8056801f000c00480390606003a012c001064600941d183de801f00043db89af0436002400680030dee011c2378039001e38342e982cb106e00f6029803d051a02b41d8888d03521a4c30f9276807b1bdc2fe8d2901260134175803d1119014e02f80b0801f1edc4d88c6d008e000c006800900721bdc39586cb080a490c02691e10002003c37b86cb248611bc64284e31a52014c78e8181063618dc175400f80021bdc0578323001e000437b86cb248611bc0328025222a055c17592d11b66064c2d3402580021bdc36591651a6a109c1eb876f004a320a032c001064632149e68212809b1bdc36580af106e0ec431981a700f24e8c03940478002000c00486f7015e0034542916500e6038c88a914d008e1eec40989af17b2086c026859500af083404a850507b641ea026c00100822a148b286f7015e01cc071914d222a094c5a08af316523f9c1ba81a9056a2b542b48b8d02d2279c214853b1b0204b40f7843d0611011e000800900062a148b286f7015e01cc071914d222a0034023808710421654706820d2376174c28280bf0ac9011e001800d0012010401c83028083000454291650dee02bc03980e3229a011c30185690aca10a401e829d018e32142c184e280731bdc057823714ea081a004c009009a00e4086800d00222d4459589f716862d3456e869d0f7630244d881d3039a340c65e8a6513a6102405984c30f861f34020404f8eda089a01cc00100720024086804d00220034001804f051e015c3dd89b1135e340c6368cbd17b2086c360801b0b8a01fc2ef82c10ff603241aa82e3038e4b0c0558b611596019458f407f96ee) (ReplayFast.packedGroup 6 0xc008800f01460be4005832d045e1f6c18986a3021a1f7c0388189032a096414082a50492121429a8015062a012444488e1114e0e4c092916d01e22542007c00300161abc00887db00d60c4c0868019003a00843ef8003001a003c17c8281052214ec12283290bb208bc351819504b20a4c93f8d8924fa4944453825d253e27044b0844b0992255407d80b30ff619ac2e889208043000c00c8011021a0a4429d8245001608bc3ed83130d46008405582a503de2f8200ec0030022006400e800b065a1f6c189822f00460be4014802b8fbe0962014c10d00060a4429d89a3004f238425e82488047017c018401d9162444200cc003001a003c008810d06521764410822f0fb60c4c351806b0fbe010c0ca825900320a0429a836f0526229c00289c112aa26242a580b30ff60d743099111102200fc3ad841e8033000c117800b065a004402182f903f61f7c0ca810d06521f6c189806b02b209241528315014e006465e892b130e000c006800f045e038417c81fb032a0c5405385d90d46005405987fb04aa0d743af860f131e04fa00cc049062a07ec45b891912f6088c0548220802b000c0078049045e0be418a81fb04b2065435182930032461c64a8de5116a03b41c8875d10ae088c11081c91085002e001822f00221f6c18986a3021a002c148853b002a028c17c8249065a03d40fd83150fbe006600182f9032a09648268a28802b000c008800b045208bc3ed83130d460cb400a87df001a000c08683290bb20a4429d806b04b2229c7b1895503a6073445f801d02250056001822f0016091414880110fb60c4c0868065011603a44c089011da9002e0068003001e08a411780110fb60c4c351806b021a1f7c021819504b2002c14085350bbe0dbc1498939138202cc3fd835d002a196440b819f097e274200ac00d001e000c00887df032a043400582810bbe1f6c035822f06261a8c0218535052627043fd835d04b2229c4aa836f05f2208419480050c260cb4408875b1929002e0088091000600443ef82490086096417c8195045208bc3ed83130d4601ac086832900160a94196821f03f60c540538019000a008c2a18541004e1d6c6ac8c03002a25ea013c8210a964b2c40882a70251008e001800d001e08bc17c81fb045209640ca86a31fde0a4c7b18c95230e104c4e081d30eba20fc05984be8033000c006800f00920c5411485d90fe6367c4e389711102238c48d8663202e07da005c003065200443ef82490086096417c8195045e1f6c18986a300d60434005832d03f6372c18a8c95180625ec05385430a8200561c8898701c200ba005c00d0006003c008896307ea11c408683290bb21f7c12485470086096417c81950ada08a4410822f0fb60c4c351806b0eb61d743af88110c3e0cb40fd8315014e166448488c3002a1f340e6800b046616aa00ac00304523fbc4538a7912aa1702009c355008d0046001818c801f000c192400d800606ca004c0570231000e00187df03da0034001801116ae094c5118ad5007201440078af300262df43dd89b1136e26bc6368cbd199e086c00a8bb900561bdc3f18b29177e00242ef8535219e15440298d8f019210143fd8047038e00645b58dc30dc100662458a1526562e3200ac011001a000c5ab800f04a6004c3dd89b118da2df4579803915aa00242ef8535219e009c2a880c91652101402381fb038e1d545b58705075a3cdc5df89af04362f645be8a23171a34bc011401380062bcc56a8a230e0236bc00a80410fc6004a00ac70116d600dc5dc8071183100460078019002a0034008808d00061bdc5428029015e01a40398057015a011c0e38ad515e62dac45d81ef1bb21bc46418e63025e3982015c0030072017c03380b100c6020c44a4015802a0066004801916f90056008800d001200543db89b919f23e74009cbbf0006004c0158097171900ae00180390dee2a14057807300ae011c0098099174e1b244a4401380721bdc0578a8500e6015c0568067002634a485e80750266024a014c0030dee2a14057832f00d201cc02b803c80232d5c00180110032093a011c09f007500663db89b919f23e744d88cbd18da000c19985df0a6a43440cb8e0d1f824ff426880788023003400187b7135e086c4db8bff123a333c5be8ad50046093c0088019174e1c040378bb8803326bc10d84ca8023000c006801516fa008c1278ad5006e00640088af28047003400a8ad516fa0144038800915e60154008cb6b174e01243db89b919f23e744b389b717fe26c465e8347177203945df400d80061f7c0f68035004600344098b5704a62ec45118ad5002a2efc004801116fa177c29a8af3001e30243dd81d3039a26c4636815b219d00465df800300722b540308b6b15e6003c6d78049181226e40e38cf9014a011c59480c90236173c07a8199171a0ffc52880770b2240da006c01500220034001833326421edc70689b11a0632f436087f502a600242f18add169a00a45a8400d80060ccc00687b51362340c65e801500220d3c10b86c102a6002401585e316e62ddc0148ae0801b000c01c8023002a00cc006802d0f6a26c46818cbd00ba0d3c2e9800900b203242b4840514d90166008821700060ccc3da89b11a061b0465e834f02a6178c044825700b242945d8402d8046003441b8011000600e42c8802d00ee))) (q (q (ReplayFast.packedGroup 4 0xbe40058011065a0c543ed8479021a1f7c12c8019001a000c000801100161f7c12c882100261f6c23c806b0eda0434194800f0bb200544e38e770ff600141aa91730252192c1538eb724ce00742bf8564802b000c006800b00220cb4124810d0fb611e400087df04b2003c4d482a5009208a419482f9062a01ac18989711116005435d8a6513a60324204811b023e03b40ce87c28027000c022800300020be400887db08f20434124800b0fbe096419683150026006600d82910a760bf405b817a8027000c006824900020be40058011065a0c543ef825910421f6c23c806b0eda043419485d9001e26a41528049003246840f791bb041a0a2c8b9801d002a25dc5fb8855139208843fd81c70025007602b8ebb07c6013c1f04019801a000c008810d0fb611e4000800b0fbe096400789a906521764410806b011e02fc00a8bf7139239dc3fd800506aa45cc023858103d64ae473980c6802b000c00887db08f2002c114882100d60c4c3b686bb14ca071c202807f0102137c2b4400f80060be41248291048a0a12000c00300220114005876d22f2000403280ab00be064c1048f6b010d002e00180450006004400780a30056000c117800b065a003c00880a305f20054148810d0a7600643ed8313090a009a00cc0030e02092443282a4802b) (ReplayFast.packedGroup 3 0x17a4008810d0eda1f6c3ef80170a6a001c783831304b2012c1488245087a38cc2388e8900b6251a000c003008a00340018005050200242ef800b001e0a440008837031a1db43ed83f7017210740f886ff0139000600680030002003c00282810012177c29a800b048a00443b687db0fbe11e40ca82590886494421e8eb50849003e005800f0027006c008400f801a000c007800904520014140832900260a945f8893f127a2fdc4e3801f04a61f6c0d283128027000c00589a90319003e001806b0fb60632004c003067d001600180450006002c0028a850dee0024046807b015a01340c640058006011400182490002)) (q (ReplayFast.packedGroup 1 0x43a002c009000e20dc00580010dee001403e805f01760254036888d0762069c0124009800e004c0054007801a000c00580010dee1abc00282810652) (ReplayFast.packedGroup 0 0x6011400580010dee001c41b80050022012c1fb852f20f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458783 : (runProg 6 (evenMask 217) (s2458783,get4 s2458783 0) p2458783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h63 h76 h84 h120 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458783 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3210 u122 122),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z919,Z3918,Z919,Z919⟩,(R u65 Z1679 65),Z2361⟩,⟨⟨(R u7 Z295 7),Z3424,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1126 7),Z3986,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1825 u44 44) u52 52),Z2469⟩,⟨⟨Z500,Z3627,Z500,Z500⟩,⟨Z1365,Z4054,Z1365,Z1365⟩,(R u71 Z1988 71),Z2681⟩,⟨⟨Z709,Z3791,Z709,Z709⟩,⟨Z1525,Z4124,Z1525,Z1525⟩,Z2203,(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z3299 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z975 u52 52),Z3936,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1721,Z2383⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3470,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R (R Z1187 u32 32) u56 56),Z4002,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1866,(R u57 Z2497 57)⟩,⟨⟨Z580,Z3660,Z580,Z580⟩,⟨Z1395,Z4071,Z1395,Z1395⟩,Z2038,(R Z2724 u61 61)⟩,⟨⟨(R Z763 u32 32),Z3833,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1565,Z4142,Z1565,Z1565⟩,Z2263,(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3320,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1051 u69 69),Z3952,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1749,Z2418⟩,⟨⟨(R u65 Z396 65),Z3517,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1274,(R Z4020 u76 76),Z1274,Z1274⟩,Z1905,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z631 u69 69),Z3713,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1445,(R Z4089 u63 63),Z1445,Z1445⟩,(R u57 Z2081 57),(R u120 Z2781 120)⟩,⟨⟨(R u65 Z824 65),Z3873,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1616,Z4165,Z1616,Z1616⟩,(R Z2297 u61 61),Z3096⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3375,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1091 70),Z3968,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1783,Z2449⟩,⟨⟨Z457,Z3574,Z457,Z457⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4037 u84 84),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1947 70),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3758,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1499,Z4106,Z1499,Z1499⟩,Z2161,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z876,Z3902,Z876,Z876⟩,Z1637,Z2336,(R u125 (R u121 Z3148 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u125 Z3251 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z939,Z3922,Z939,Z939⟩,Z1696,Z2368⟩,⟨⟨(R u71 Z301 71),Z3433,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1139 71),(R Z3990 u32 32),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1830,Z2473⟩,⟨⟨Z519,Z3635,Z519,Z519⟩,⟨(R Z1373 u123 123),Z4058,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1997 71),(R u120 Z2690 120)⟩,⟨⟨(R u71 Z721 71),Z3805,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1530,Z4129,Z1530,Z1530⟩,(R (R Z2219 u105 105) u123 123),(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3303,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1009,Z3940,Z1009,Z1009⟩,Z1727,Z2389⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3486,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u120 Z1204 120),Z4006,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1879,(R u57 Z2505 57)⟩,⟨⟨(R Z601 u5 5),Z3680,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1414,(R Z4076 u63 63),Z1414,Z1414⟩,Z2048,(R Z2749 u113 113)⟩,⟨⟨Z781,Z3840,Z781,Z781⟩,⟨Z1570,Z4147,Z1570,Z1570⟩,(R Z2273 u76 76),(R u120 Z2911 120)⟩⟩,⟨⟨⟨Z161,Z3327,Z161,Z161⟩,⟨(R Z1056 u69 69),Z3956,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1760,Z2425⟩,⟨⟨Z421,Z3545,Z421,Z421⟩,⟨Z1290,(R Z4024 u76 76),Z1290,Z1290⟩,(R u6 Z1918 6),Z2586⟩,⟨⟨(R u6 Z642 6),Z3719,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1453 u61 61),(R Z4093 u32 32),(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2122,Z2786⟩,⟨⟨Z846,Z3877,Z846,Z846⟩,Z1620,(R Z2302 u61 61),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3382,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1099 70),Z3974,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1794,(R Z2456 u44 44)⟩,⟨⟨Z474,Z3579,Z474,Z474⟩,⟨Z1328,(R Z4041 u84 84),Z1328,Z1328⟩,Z1952,Z2639⟩,⟨⟨Z682,Z3763,Z682,Z682⟩,⟨Z1508,Z4111,Z1508,Z1508⟩,(R (R Z2168 u105 105) u122 122),(R u120 Z2835 120)⟩,⟨⟨(R Z892 u84 84),(R Z3906 u84 84),(R Z892 u84 84),(R Z892 u84 84)⟩,(R u1 Z1644 1),Z2341,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3262 u123 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z948 u84 84),Z3926,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1704,Z2374⟩,⟨⟨(R u71 Z309 71),Z3439,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1148 71),Z3994,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1846,Z2483⟩,⟨⟨(R Z525 u76 76),Z3645,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1378,Z4063,Z1378,Z1378⟩,(R u71 Z2004 71),Z2704⟩,⟨⟨(R u71 Z729 71),Z3816,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1545,Z4133,Z1545,Z1545⟩,Z2250,(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z3307 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1019,(R Z3944 u76 76),Z1019,Z1019⟩,Z1736,Z2409⟩,⟨⟨(R u1 Z370 1),Z3501,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u57 Z1225 57),Z4012,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1884,Z2547⟩,⟨⟨Z610,Z3690,Z610,Z610⟩,⟨(R (R Z1427 u76 76) u84 84),Z4080,(R (R Z1427 u76 76) u84 84),(R (R Z1427 u76 76) u84 84)⟩,Z2059,Z2760⟩,⟨⟨(R u1 Z795 1),Z3859,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1579,(R Z4152 u63 63),Z1579,Z1579⟩,Z2277,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3335,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u6 Z1069 6),Z3960,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1770,Z2431⟩,⟨⟨Z433,Z3550,Z433,Z433⟩,⟨(R Z1294 u58 58),(R Z4029 u76 76),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1924 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z651 6),Z3733,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u125 Z1470 125),(R Z4097 u32 32),(R u125 Z1470 125),(R u125 Z1470 125)⟩,(R (R Z2138 u44 44) u58 58),(R u120 Z2793 120)⟩,⟨⟨Z856,Z3888,Z856,Z856⟩,Z1625,(R Z2324 u105 105),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3388,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1105,(R Z3978 u63 63),Z1105,Z1105⟩,Z1799,(R Z2460 u44 44)⟩,⟨⟨Z480,Z3596,Z480,Z480⟩,⟨Z1339,(R Z4046 u84 84),Z1339,Z1339⟩,(R u7 Z1968 7),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z694 7),Z3778,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1512,Z4115,Z1512,Z1512⟩,Z2188,(R u120 Z2839 120)⟩,⟨⟨Z899,Z3910,Z899,Z899⟩,(R u1 Z1653 1),Z2346,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z3295 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z959,Z3930,Z959,Z959⟩,Z1715,Z2379⟩,⟨⟨(R u71 Z313 71),Z3446,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1155 71),Z3998,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1850,Z2487⟩,⟨⟨(R Z550 u44 44),Z3653,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1385,Z4067,Z1385,Z1385⟩,Z2016,Z2713⟩,⟨⟨Z739,Z3823,Z739,Z739⟩,⟨Z1561,Z4138,Z1561,Z1561⟩,Z2255,(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3313,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1031,Z3948,Z1031,Z1031⟩,Z1744,Z2413⟩,⟨⟨(R u1 Z379 1),Z3510,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u57 Z1232 57),(R Z4016 u76 76),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1901 u69 69),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z618,Z3707,Z618,Z618⟩,⟨Z1431,Z4084,Z1431,Z1431⟩,(R u57 Z2074 57),Z2771⟩,⟨⟨(R u1 Z804 1),Z3863,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1584,(R Z4157 u63 63),Z1584,Z1584⟩,Z2287,(R (R (R Z3075 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3351,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u6 Z1076 6),Z3964,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1775,Z2435⟩,⟨⟨Z442,Z3568,Z442,Z442⟩,⟨Z1309,(R Z4033 u84 84),Z1309,Z1309⟩,(R u70 Z1940 70),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3741,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1487,Z4102,Z1487,Z1487⟩,(R (R Z2143 u44 44) u58 58),Z2804⟩,⟨⟨Z866,Z3898,Z866,Z866⟩,Z1630,Z2332,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3412,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1118 7),(R Z3982 u84 84),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1820 u44 44) u52 52),Z2464⟩,⟨⟨Z490,Z3610,Z490,Z490⟩,⟨(R Z1347 u59 59),(R Z4050 u32 32),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1976 7),Z2675⟩,⟨⟨(R u7 Z701 7),Z3784,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1519,Z4120,Z1519,Z1519⟩,(R (R Z2194 u44 44) u59 59),Z2844⟩,⟨⟨Z905,(R Z3914 u32 32),Z905,Z905⟩,(R u1 Z1659 1),Z2357,(R Z3182 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u125 Z3239 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,Z3919,Z924,Z924⟩,(R (R Z1687 u105 105) u113 113),Z2362⟩,⟨⟨(R u7 Z296 7),Z3425,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1127 7),Z3987,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1826,Z2470⟩,⟨⟨Z512,Z3629,Z512,Z512⟩,⟨(R (R Z1370 u89 89) u123 123),Z4055,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z1991 71),(R u120 Z2684 120)⟩,⟨⟨(R u71 Z714 71),Z3792,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1526,Z4125,Z1526,Z1526⟩,Z2205,(R u120 Z2887 120)⟩⟩,⟨⟨⟨Z35,Z3300,Z35,Z35⟩,⟨(R Z976 u52 52),(R Z3937 u63 63),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1722,Z2384⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3472,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1191,Z4003,Z1191,Z1191⟩,Z1869,(R u57 Z2499 57)⟩,⟨⟨Z590,Z3661,Z590,Z590⟩,⟨Z1402,Z4072,Z1402,Z1402⟩,(R u120 Z2040 120),(R Z2725 u61 61)⟩,⟨⟨Z768,Z3835,Z768,Z768⟩,⟨Z1566,Z4144,Z1566,Z1566⟩,Z2266,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3321,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1053 u69 69),(R Z3953 u32 32),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1751,Z2419⟩,⟨⟨(R u65 Z399 65),Z3519,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1275,(R Z4021 u76 76),Z1275,Z1275⟩,(R u6 Z1909 6),Z2579⟩,⟨⟨Z633,Z3715,Z633,Z633⟩,⟨(R Z1450 u61 61),(R Z4090 u32 32),(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 Z2083 57),(R u120 Z2782 120)⟩,⟨⟨(R u65 Z830 65),Z3874,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1617,(R Z4166 u63 63),Z1617,Z1617⟩,(R Z2299 u61 61),Z3097⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3376,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1093 70),Z3969,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1784,Z2450⟩,⟨⟨Z466,Z3575,Z466,Z466⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4038 u84 84),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1949 70),Z2626⟩,⟨⟨(R u70 Z676 70),Z3759,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1500,Z4107,Z1500,Z1500⟩,(R (R Z2164 u105 105) u122 122),(R (R Z2831 u56 56) u63 63)⟩,⟨⟨Z878,(R Z3903 u76 76),Z878,Z878⟩,Z1638,Z2337,(R u125 (R u121 Z3149 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u125 Z3252 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,Z3923,Z942,Z942⟩,Z1698,Z2369⟩,⟨⟨(R u71 Z302 71),Z3434,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1142 71),Z3991,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1836,Z2474⟩,⟨⟨(R Z521 u76 76),Z3641,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4060,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z2000 71),(R Z2697 u84 84)⟩,⟨⟨(R u71 Z723 71),Z3806,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1531,Z4130,Z1531,Z1531⟩,(R (R Z2220 u105 105) u123 123),(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z3304 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1011,Z3941,Z1011,Z1011⟩,Z1730,Z2393⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3488,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1210 u84 84),Z4009,(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1880,(R u57 Z2506 57)⟩,⟨⟨(R Z602 u5 5),Z3684,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1422 u76 76) u84 84),(R Z4077 u32 32),(R (R Z1422 u76 76) u84 84),(R (R Z1422 u76 76) u84 84)⟩,(R u120 Z2049 120),Z2753⟩,⟨⟨(R Z786 u76 76),Z3841,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1572,Z4148,Z1572,Z1572⟩,(R Z2274 u76 76),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z162,Z3328,Z162,Z162⟩,⟨Z1057,Z3957,Z1057,Z1057⟩,Z1763,Z2427⟩,⟨⟨Z424,Z3546,Z424,Z424⟩,⟨(R Z1291 u58 58),(R Z4025 u76 76),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1920 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3721,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1454 u61 61),(R Z4094 u32 32),(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2124,(R u120 Z2790 120)⟩,⟨⟨Z847,Z3878,Z847,Z847⟩,Z1621,(R u125 Z2305 125),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3384,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1100 70),Z3975,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1795,(R Z2457 u44 44)⟩,⟨⟨Z475,Z3589,Z475,Z475⟩,⟨Z1330,(R Z4042 u84 84),Z1330,Z1330⟩,Z1958,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z686,Z3774,Z686,Z686⟩,⟨Z1509,(R Z4112 u63 63),Z1509,Z1509⟩,(R Z2169 u122 122),(R u120 Z2836 120)⟩,⟨⟨(R Z894 u84 84),Z3907,(R Z894 u84 84),(R Z894 u84 84)⟩,(R u1 Z1647 1),Z2342,Z3172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3264,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z949 u84 84),Z3927,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1705,Z2376⟩,⟨⟨(R u71 Z310 71),Z3441,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1150 71),Z3995,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1847,Z2484⟩,⟨⟨Z528,Z3647,Z528,Z528⟩,⟨Z1379,(R Z4064 u32 32),Z1379,Z1379⟩,Z2005,Z2706⟩,⟨⟨(R u71 Z730 71),Z3817,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1546,Z4134,Z1546,Z1546⟩,Z2251,(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z3308 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1022,(R Z3945 u84 84),Z1022,Z1022⟩,Z1741,Z2410⟩,⟨⟨(R u1 Z373 1),Z3503,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u57 Z1226 57),(R Z4013 u63 63),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1886,Z2548⟩,⟨⟨Z612,Z3691,Z612,Z612⟩,⟨Z1428,Z4081,Z1428,Z1428⟩,(R u57 Z2067 57),Z2761⟩,⟨⟨(R u1 Z798 1),Z3860,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1581,Z4153,Z1581,Z1581⟩,Z2281,Z3052⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3337,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1071 6),Z3961,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1772,Z2432⟩,⟨⟨Z434,Z3563,Z434,Z434⟩,⟨(R Z1295 u58 58),(R Z4030 u76 76),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1925 6),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z653 6),Z3735,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1475 u89 89),(R Z4099 u32 32),(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R (R Z2140 u44 44) u58 58),(R u120 Z2794 120)⟩,⟨⟨Z858,Z3895,Z858,Z858⟩,Z1626,Z2329,(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3390,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1110,(R Z3979 u76 76),Z1110,Z1110⟩,Z1800,(R Z2461 u44 44)⟩,⟨⟨Z481,Z3602,Z481,Z481⟩,⟨(R Z1344 u59 59),(R (R Z4047 u63 63) u84 84),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1971 7),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z695 7),Z3780,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1513,Z4116,Z1513,Z1513⟩,(R (R Z2191 u44 44) u59 59),(R u120 Z2840 120)⟩,⟨⟨Z900,Z3911,Z900,Z900⟩,(R u1 Z1655 1),Z2348,(R (R Z3179 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3296,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z972,Z3933,Z972,Z972⟩,Z1716,Z2380⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3462,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1156 71),Z3999,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1851,(R u57 Z2490 57)⟩,⟨⟨(R Z551 u44 44),Z3654,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1389,Z4068,Z1389,Z1389⟩,Z2022,Z2719⟩,⟨⟨Z746,Z3824,Z746,Z746⟩,⟨Z1562,(R Z4139 u63 63),Z1562,Z1562⟩,Z2257,(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3317,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1034,Z3949,Z1034,Z1034⟩,Z1745,Z2414⟩,⟨⟨(R u1 Z382 1),Z3512,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u57 Z1234 57),(R Z4017 u76 76),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1902 u69 69),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z619,Z3708,Z619,Z619⟩,⟨Z1433,Z4085,Z1433,Z1433⟩,(R u57 Z2076 57),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z806 1),Z3864,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1586,Z4159,Z1586,Z1586⟩,Z2289,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3353,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u6 Z1077 6),Z3965,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1777,Z2437⟩,⟨⟨Z443,Z3569,Z443,Z443⟩,⟨Z1312,(R Z4034 u84 84),Z1312,Z1312⟩,(R u70 Z1941 70),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u70 Z668 70),Z3746,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1488,Z4103,Z1488,Z1488⟩,Z2154,Z2806⟩,⟨⟨Z868,Z3899,Z868,Z868⟩,Z1634,Z2333,(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3415,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u7 Z1120 7),Z3983,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1821 u44 44),Z2465⟩,⟨⟨Z493,Z3611,Z493,Z493⟩,⟨Z1353,Z4051,Z1353,Z1353⟩,(R u7 Z1977 7),Z2676⟩,⟨⟨(R u7 Z703 7),Z3786,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1520,Z4121,Z1520,Z1520⟩,(R (R Z2195 u44 44) u59 59),Z2849⟩,⟨⟨Z907,Z3915,Z907,Z907⟩,Z1661,Z2358,(R (R Z3183 u58 58) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u125 Z3240 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,Z3920,Z935,Z935⟩,Z1693,Z2366⟩,⟨⟨(R u7 Z297 7),Z3427,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1129 7),Z3988,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1827,Z2471⟩,⟨⟨Z513,Z3632,Z513,Z513⟩,⟨(R (R Z1371 u89 89) u123 123),Z4056,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1993 71),(R u120 Z2685 120)⟩,⟨⟨(R u71 Z717 71),Z3801,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1528,Z4126,Z1528,Z1528⟩,Z2214,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z3301 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z977 u52 52),(R Z3938 u63 63),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1724,Z2386⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3477,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u120 Z1193 120),Z4004,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R Z1875 u5 5),(R u57 Z2502 57)⟩,⟨⟨Z596,Z3666,Z596,Z596⟩,⟨Z1405,Z4074,Z1405,Z1405⟩,(R u120 Z2043 120),(R Z2726 u61 61)⟩,⟨⟨Z769,Z3837,Z769,Z769⟩,⟨Z1567,Z4145,Z1567,Z1567⟩,(R Z2271 u76 76),(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3323,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1054 u69 69),(R Z3954 u32 32),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1752,Z2420⟩,⟨⟨(R u65 Z405 65),Z3522,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1277,(R Z4022 u76 76),Z1277,Z1277⟩,(R u6 Z1912 6),Z2580⟩,⟨⟨(R u6 Z635 6),Z3716,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1451 u61 61),(R Z4091 u32 32),(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2086,(R u120 Z2783 120)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3875,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1618,(R Z4167 u63 63),Z1618,Z1618⟩,(R Z2300 u61 61),Z3098⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3378,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1095 70),Z3970,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1786,Z2451⟩,⟨⟨(R Z468 u76 76),Z3577,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R Z1321 u122 122),(R Z4039 u84 84),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1950 70),Z2627⟩,⟨⟨(R u70 Z677 70),Z3760,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1502 u32 32),Z4108,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R (R Z2166 u105 105) u122 122),(R u120 Z2833 120)⟩,⟨⟨Z880,(R Z3904 u76 76),Z880,Z880⟩,Z1639,Z2339,(R u125 (R u121 Z3150 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 Z3253 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z945 u84 84),Z3924,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1699,Z2371⟩,⟨⟨(R u71 Z303 71),Z3436,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1144 71),Z3992,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1837,Z2476⟩,⟨⟨(R Z522 u76 76),Z3642,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1375,Z4061,Z1375,Z1375⟩,(R u71 Z2002 71),Z2700⟩,⟨⟨(R u71 Z726 71),Z3808,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1532,(R Z4131 u63 63),Z1532,Z1532⟩,(R Z2221 u123 123),(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z3305 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1013,Z3942,Z1013,Z1013⟩,Z1731,Z2395⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3491,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u57 Z1220 57),Z4010,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1881,Z2511⟩,⟨⟨Z607,Z3686,Z607,Z607⟩,⟨(R (R Z1425 u76 76) u84 84),Z4078,(R (R Z1425 u76 76) u84 84),(R (R Z1425 u76 76) u84 84)⟩,(R u120 Z2051 120),Z2758⟩,⟨⟨(R Z787 u76 76),Z3854,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1573,Z4150,Z1573,Z1573⟩,(R Z2275 u76 76),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z163,Z3331,Z163,Z163⟩,⟨(R u6 Z1060 6),Z3958,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1768,Z2429⟩,⟨⟨Z425,Z3547,Z425,Z425⟩,⟨(R Z1292 u58 58),(R Z4026 u76 76),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1921 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z647 6),Z3722,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u125 Z1458 125),(R Z4095 u32 32),(R u125 Z1458 125),(R u125 Z1458 125)⟩,Z2126,(R u120 Z2791 120)⟩,⟨⟨Z849,Z3879,Z849,Z849⟩,Z1622,(R u125 Z2312 125),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3385,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1102 70),Z3976,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1796,(R Z2458 u44 44)⟩,⟨⟨Z477,Z3591,Z477,Z477⟩,⟨Z1334,(R Z4043 u84 84),Z1334,Z1334⟩,(R u7 Z1962 7),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z688 7),Z3775,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1510,Z4113,Z1510,Z1510⟩,Z2170,(R u120 Z2837 120)⟩,⟨⟨(R Z895 u84 84),Z3908,(R Z895 u84 84),(R Z895 u84 84)⟩,(R u1 Z1649 1),Z2343,Z3173⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3276,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z950,Z3928,Z950,Z950⟩,Z1707,Z2377⟩,⟨⟨(R u71 Z311 71),Z3443,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1152 71),Z3996,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1848,Z2485⟩,⟨⟨Z529,Z3651,Z529,Z529⟩,⟨Z1383,Z4065,Z1383,Z1383⟩,Z2011,Z2707⟩,⟨⟨(R u71 Z732 71),Z3818,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1558 u32 32) u63 63),Z4135,(R (R Z1558 u32 32) u63 63),(R (R Z1558 u32 32) u63 63)⟩,Z2252,(R u120 Z2898 120)⟩⟩,⟨⟨⟨Z88,Z3309,Z88,Z88⟩,⟨(R Z1025 u5 5),(R Z3946 u84 84),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1742,Z2411⟩,⟨⟨(R u1 Z376 1),Z3508,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u57 Z1229 57),(R Z4014 u63 63),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1890,Z2551⟩,⟨⟨Z613,Z3696,Z613,Z613⟩,⟨Z1429,Z4082,Z1429,Z1429⟩,(R u57 Z2070 57),Z2762⟩,⟨⟨(R u1 Z800 1),Z3861,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1582,Z4155,Z1582,Z1582⟩,Z2283,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3339,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1073 6),Z3962,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1773,Z2433⟩,⟨⟨Z437,Z3564,Z437,Z437⟩,⟨Z1306,(R (R Z4031 u63 63) u76 76),Z1306,Z1306⟩,(R u70 Z1935 70),Z2594⟩,⟨⟨(R u70 Z661 70),Z3737,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1481,(R Z4100 u32 32),Z1481,Z1481⟩,(R (R Z2141 u44 44) u58 58),Z2796⟩,⟨⟨Z860,Z3896,Z860,Z860⟩,Z1627,Z2330,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3403,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1113 7),(R Z3980 u76 76),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1803,Z2462⟩,⟨⟨Z484,Z3606,Z484,Z484⟩,⟨(R Z1345 u59 59),Z4048,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1973 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3782,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1514,Z4117,Z1514,Z1514⟩,(R Z2192 u44 44),(R u120 Z2841 120)⟩,⟨⟨Z902,Z3912,Z902,Z902⟩,(R u1 Z1656 1),Z2351,(R (R Z3180 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3297,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z973 u52 52),Z3934,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1718,Z2381⟩,⟨⟨Z315,Z3463,Z315,Z315⟩,⟨Z1158,Z4000,Z1158,Z1158⟩,Z1852,(R u57 Z2493 57)⟩,⟨⟨(R Z552 u44 44),Z3656,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1390,Z4069,Z1390,Z1390⟩,(R Z2034 u56 56),(R Z2721 u61 61)⟩,⟨⟨Z752,Z3825,Z752,Z752⟩,⟨Z1563,Z4140,Z1563,Z1563⟩,Z2260,(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3318,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1037,Z3950,Z1037,Z1037⟩,Z1746,Z2415⟩,⟨⟨(R u1 Z383 1),Z3514,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u57 Z1235 57),(R Z4018 u76 76),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1903 u69 69),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z627 u69 69),Z3710,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1434,Z4087,Z1434,Z1434⟩,(R u57 Z2078 57),(R Z2777 u56 56)⟩,⟨⟨Z814,Z3866,Z814,Z814⟩,⟨Z1614,Z4160,Z1614,Z1614⟩,Z2291,(R (R (R Z3078 u44 44) u52 52) u58 58)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3372,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1086 70),Z3966,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1778,Z2443⟩,⟨⟨Z446,Z3570,Z446,Z446⟩,⟨(R (R Z1317 u89 89) u122 122),(R (R Z4035 u32 32) u84 84),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1944 70),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z670 70),Z3756,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1490,Z4104,Z1490,Z1490⟩,Z2156,Z2818⟩,⟨⟨Z870,Z3900,Z870,Z870⟩,Z1635,Z2334,(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3417,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u7 Z1122 7),Z3984,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1823 u44 44) u52 52),Z2466⟩,⟨⟨Z495,Z3613,Z495,Z495⟩,⟨Z1354,Z4052,Z1354,Z1354⟩,(R u7 Z1978 7),(R u120 Z2678 120)⟩,⟨⟨(R u7 Z704 7),Z3787,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1522,(R Z4122 u63 63),Z1522,Z1522⟩,(R Z2196 u59 59),Z2850⟩,⟨⟨Z913,Z3916,Z913,Z913⟩,(R u65 Z1670 65),Z2359,(R u125 Z3192 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u125 Z3241 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z937,Z3921,Z937,Z937⟩,Z1695,Z2367⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3432,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1130 7),(R Z3989 u32 32),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1828,Z2472⟩,⟨⟨Z516,Z3633,Z516,Z516⟩,⟨(R (R Z1372 u89 89) u123 123),Z4057,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1994 71),Z2687⟩,⟨⟨(R u71 Z720 71),Z3803,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1529,Z4127,Z1529,Z1529⟩,(R (R Z2217 u105 105) u123 123),(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3302,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1004,Z3939,Z1004,Z1004⟩,Z1725,Z2387⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3483,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u120 Z1198 120),Z4005,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R Z1876 u5 5),(R u57 Z2503 57)⟩,⟨⟨Z599,Z3670,Z599,Z599⟩,⟨Z1408,Z4075,Z1408,Z1408⟩,(R u120 Z2045 120),(R u125 Z2735 125)⟩,⟨⟨Z775,Z3839,Z775,Z775⟩,⟨Z1569,(R Z4146 u63 63),Z1569,Z1569⟩,(R Z2272 u76 76),(R u120 Z2910 120)⟩⟩,⟨⟨⟨Z141,Z3324,Z141,Z141⟩,⟨(R Z1055 u69 69),Z3955,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1754,Z2421⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3524,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1286,(R Z4023 u76 76),Z1286,Z1286⟩,(R u6 Z1915 6),Z2583⟩,⟨⟨(R u6 Z638 6),Z3718,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1452 u61 61),(R Z4092 u32 32),(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2117,Z2785⟩,⟨⟨Z845,Z3876,Z845,Z845⟩,Z1619,(R Z2301 u61 61),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3380,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1097 70),Z3973,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1789,Z2455⟩,⟨⟨(R Z469 u76 76),Z3578,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1322,(R Z4040 u84 84),Z1322,Z1322⟩,(R u70 Z1951 70),Z2630⟩,⟨⟨(R u70 Z679 70),Z3762,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1505 u32 32),Z4110,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R (R Z2167 u105 105) u122 122),(R u120 Z2834 120)⟩,⟨⟨Z889,(R Z3905 u84 84),Z889,Z889⟩,Z1640,Z2340,(R u125 Z3155 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3257,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z947 u84 84),Z3925,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1701,Z2372⟩,⟨⟨(R u71 Z308 71),Z3437,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1146 71),Z3993,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1839,Z2482⟩,⟨⟨(R Z524 u76 76),Z3644,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1377,(R Z4062 u63 63),Z1377,Z1377⟩,(R u71 Z2003 71),Z2703⟩,⟨⟨(R u71 Z727 71),Z3810,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1534,Z4132,Z1534,Z1534⟩,(R (R Z2222 u105 105) u123 123),(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3306,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1017,(R Z3943 u76 76),Z1017,Z1017⟩,Z1733,(R Z2406 u63 63)⟩,⟨⟨Z368,Z3498,Z368,Z368⟩,⟨(R u57 Z1223 57),Z4011,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1883,Z2541⟩,⟨⟨Z609,Z3689,Z609,Z609⟩,⟨(R (R Z1426 u76 76) u84 84),Z4079,(R (R Z1426 u76 76) u84 84),(R (R Z1426 u76 76) u84 84)⟩,(R u120 Z2054 120),Z2759⟩,⟨⟨Z792,Z3858,Z792,Z792⟩,⟨Z1578,Z4151,Z1578,Z1578⟩,Z2276,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z164,Z3333,Z164,Z164⟩,⟨(R u6 Z1067 6),Z3959,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1769,Z2430⟩,⟨⟨Z431,Z3548,Z431,Z431⟩,⟨(R Z1293 u58 58),(R Z4027 u76 76),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1923 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3724,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u125 Z1469 125),(R Z4096 u32 32),(R u125 Z1469 125),(R u125 Z1469 125)⟩,Z2135,(R u120 Z2792 120)⟩,⟨⟨Z854,Z3881,Z854,Z854⟩,Z1624,(R u125 Z2318 125),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3386,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1103 70),(R Z3977 u63 63),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1798,Z2459⟩,⟨⟨Z478,Z3593,Z478,Z478⟩,⟨Z1336,(R Z4045 u84 84),Z1336,Z1336⟩,(R u7 Z1965 7),(R Z2643 u113 113)⟩,⟨⟨(R u7 Z691 7),Z3776,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1511,Z4114,Z1511,Z1511⟩,Z2185,(R u120 Z2838 120)⟩,⟨⟨Z898,Z3909,Z898,Z898⟩,(R u1 Z1650 1),Z2345,Z3174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3289 u32 32) u56 56) u63 63),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z954,Z3929,Z954,Z954⟩,Z1710,Z2378⟩,⟨⟨(R u71 Z312 71),Z3445,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1153 71),Z3997,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1849,Z2486⟩,⟨⟨Z533,Z3652,Z533,Z533⟩,⟨Z1384,Z4066,Z1384,Z1384⟩,Z2013,Z2710⟩,⟨⟨Z735,Z3821,Z735,Z735⟩,⟨(R (R Z1559 u32 32) u63 63),Z4137,(R (R Z1559 u32 32) u63 63),(R (R Z1559 u32 32) u63 63)⟩,Z2254,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z3310 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1027 u5 5),Z3947,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1743,Z2412⟩,⟨⟨(R u1 Z377 1),Z3509,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u57 Z1231 57),(R (R Z4015 u76 76) u84 84),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1900 u69 69),Z2560⟩,⟨⟨Z616,Z3697,Z616,Z616⟩,⟨Z1430,Z4083,Z1430,Z1430⟩,(R u57 Z2072 57),Z2770⟩,⟨⟨(R u1 Z802 1),Z3862,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1583,Z4156,Z1583,Z1583⟩,Z2285,(R (R (R Z3074 u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3341,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1074 6),Z3963,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1774,Z2434⟩,⟨⟨Z440,Z3566,Z440,Z440⟩,⟨Z1307,(R Z4032 u84 84),Z1307,Z1307⟩,(R u70 Z1938 70),Z2606⟩,⟨⟨(R u70 Z664 70),Z3739,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1486,(R (R Z4101 u32 32) u63 63),Z1486,Z1486⟩,(R Z2142 u58 58),Z2797⟩,⟨⟨Z863,Z3897,Z863,Z863⟩,Z1628,Z2331,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3408,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1116 7),(R Z3981 u84 84),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1806,Z2463⟩,⟨⟨Z486,Z3609,Z486,Z486⟩,⟨(R Z1346 u59 59),Z4049,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1974 7),(R u120 Z2674 120)⟩,⟨⟨(R u7 Z700 7),Z3783,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1518,Z4118,Z1518,Z1518⟩,(R (R Z2193 u44 44) u59 59),Z2843⟩,⟨⟨Z903,(R Z3913 u32 32),Z903,Z903⟩,(R u1 Z1658 1),Z2356,(R (R Z3181 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z3298 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z974 u52 52),Z3935,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1720,Z2382⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3469,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1163,Z4001,Z1163,Z1163⟩,Z1860,(R u57 Z2496 57)⟩,⟨⟨(R Z553 u44 44),Z3658,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1391,Z4070,Z1391,Z1391⟩,(R Z2035 u56 56),(R Z2722 u61 61)⟩,⟨⟨(R Z760 u32 32),Z3830,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1564,Z4141,Z1564,Z1564⟩,Z2261,(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3319,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1043,Z3951,Z1043,Z1043⟩,Z1748,Z2416⟩,⟨⟨Z391,Z3515,Z391,Z391⟩,⟨Z1269,(R (R Z4019 u32 32) u76 76),Z1269,Z1269⟩,(R Z1904 u69 69),(R Z2566 u58 58)⟩,⟨⟨(R Z630 u69 69),Z3712,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1436,Z4088,Z1436,Z1436⟩,(R u57 Z2080 57),(R u120 Z2780 120)⟩,⟨⟨(R u65 Z821 65),Z3868,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1615,(R Z4161 u63 63),Z1615,Z1615⟩,Z2294,Z3095⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3373,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1089 70),Z3967,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1780,Z2445⟩,⟨⟨Z453,Z3572,Z453,Z453⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4036 u84 84),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1946 70),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z673 70),Z3757,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1491,Z4105,Z1491,Z1491⟩,Z2158,Z2819⟩,⟨⟨Z871,Z3901,Z871,Z871⟩,Z1636,Z2335,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3422,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u7 Z1124 7),Z3985,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1824 u44 44) u52 52),Z2468⟩,⟨⟨Z496,Z3620,Z496,Z496⟩,⟨Z1356,Z4053,Z1356,Z1356⟩,Z1979,(R u120 Z2679 120)⟩,⟨⟨(R u7 Z706 7),Z3789,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1523,Z4123,Z1523,Z1523⟩,Z2201,Z2858⟩,⟨⟨Z916,Z3917,Z916,Z916⟩,(R u65 Z1673 65),Z2360,(R u125 Z3194 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458783 ok2458783)
