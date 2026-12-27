import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2268766 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 2089087) (lf 548869) (lf 548869)) (node (lf 1026915284316102788) (lf 109963645616186) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1144019870683611294) (lf 1135030266232406172)) (node (node (lf 647175) (lf 3195173) (lf 647175) (lf 647175)) (node (lf 129205167038635) (lf 139654889193596) (lf 129205167038635) (lf 129205167038635)) (lf 127008023060679) (lf 7181492323)) (node (node (lf 118208171532435) (lf 12482723845) (lf 118208171532435) (lf 118208171532435)) (lf 450611) (lf 1695823) (lf 15638241481)) (node (node (lf 6375596059) (lf 12482723857) (lf 6375596059) (lf 6375596059)) (lf 1116998273120780456) (lf 122060220711062) (lf 17114718415))) (node (node (node (lf 1089541) (lf 17249067201) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 128655746220096) (lf 100617059377319) (lf 100617059377319)) (lf 9445602263833815416992) (lf 123710025162959)) (node (node (lf 401425) (lf 3277117) (lf 401425) (lf 401425)) (lf 7315267629) (lf 128106595147973) (lf 486444291670442020)) (node (node (lf 101715094462601) (lf 15704342533) (lf 101715094462601) (lf 101715094462601)) (lf 4093943829) (lf 16040714439) (lf 486447590205374506)) (node (node (lf 35736342732825) (lf 15704342545) (lf 35736342732825) (lf 35736342732825)) (lf 4362575931) (lf 5973286937) (lf 17248936145))) (node (node (node (lf 1368199) (lf 3260675) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 126458199326806) (lf 26940786647049) (lf 26940786647049)) (lf 5167947843) (lf 9371954918370892693662)) (node (node (lf 10403111059) (lf 3211615) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 1486230763086635074) (lf 495453140528185382)) (node (node (lf 102814874558611) (lf 12214255623) (lf 102814874558611) (lf 102814874558611)) (lf 101167352037526) (lf 8265082710607389065360) (lf 13429788191944845393964)) (node (node (lf 8264866511433774596240) (lf 125354526933016) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557187757) (lf 1117015867454570696) (lf 1153052362061512880))) (node (node (node (lf 630829) (lf 3211535) (lf 630829) (lf 630829)) (node (lf 8560081976655523119240) (lf 138553498501216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 47833655337027) (lf 123709890961617)) (node (node (lf 47830433718291) (lf 3187075) (lf 47830433718291) (lf 47830433718291)) (lf 1958063) (lf 6241787981) (lf 66527500754985)) (node (node (lf 6241361941) (lf 15435874311) (lf 6241361941) (lf 6241361941)) (lf 8120639529) (lf 1761367) (lf 69826438324327)) (node (node (lf 1351717) (lf 136350717116456) (lf 1351717) (lf 1351717)) (lf 12953510063) (lf 8389402717) (lf 1153058409375531192)))) (node (node (node (node (lf 548899) (lf 8523726942) (lf 548899) (lf 548899)) (node (lf 30239724216359) (lf 125356808634426) (lf 30239724216359) (lf 30239724216359)) (lf 35738154893344) (lf 53332690001951)) (node (node (lf 1433745) (lf 3227943) (lf 1433745) (lf 1433745)) (lf 129205167022243) (lf 127008023109831) (lf 7181459491)) (node (node (lf 7895918115861830975622) (lf 13422362629) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959873587) (lf 6375989323) (lf 16712016073)) (node (node (lf 1319071) (lf 13422362641) (lf 1319071) (lf 1319071)) (lf 1531963) (lf 8120901719) (lf 131407411994799))) (node (node (node (lf 565253) (lf 17249050817) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 117661166649416) (lf 127005338427555) (lf 127005338427555)) (lf 5570601027) (lf 140202833862815)) (node (node (lf 1450129) (lf 3162439) (lf 1450129) (lf 1450129)) (lf 3984766962290204688420) (lf 119310502125705) (lf 15638241445)) (node (node (lf 7969714099905612644488) (lf 16912449541) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 32988704571412) (lf 44535523156041) (lf 1071986469458493610)) (node (node (lf 87045020344130017658339344) (lf 16912449553) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 4094124061) (lf 66526963769369) (lf 15906709713))) (node (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3837138962656239321096) (lf 139652339056726) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 55530505183301) (lf 53332690051153)) (node (node (lf 1677893651) (lf 3342687) (lf 1677893651) (lf 1677893651)) (lf 7449468971) (lf 120410282221763) (lf 131407143297191)) (node (node (lf 120407194820755) (lf 12885426183) (lf 120407194820755) (lf 120407194820755)) (lf 3825655833) (lf 5839151171) (lf 15906726061)) (node (node (lf 2617548835) (lf 138548666662936) (lf 2617548835) (lf 2617548835)) (lf 139100906021021) (lf 1117015867454455960) (lf 679987))) (node (node (node (lf 1679505) (lf 3326223) (lf 1679505) (lf 1679505)) (node (lf 1400875) (lf 136354743648356) (lf 1400875) (lf 1400875)) (lf 56630687899719) (lf 141302345474209)) (node (node (lf 47830836371475) (lf 1089543) (lf 47830836371475) (lf 47830836371475)) (lf 11215841098488869093392) (lf 7315628109) (lf 57731139051561)) (node (node (lf 12684861595) (lf 16643981319) (lf 12684861595) (lf 12684861595)) (lf 66524816023577) (lf 52232641372183) (lf 69826438324271)) (node (node (lf 6778298403) (lf 105565330604086) (lf 6778298403) (lf 6778298403)) (lf 17114341535) (lf 8389369933) (lf 8389492796)))) (node (node (node (node (lf 1597573) (lf 140754603065566) (lf 1597573) (lf 1597573)) (node (lf 56628540137507) (lf 138550948364346) (lf 56628540137507) (lf 56628540137507)) (lf 12953559217) (lf 69825364418591)) (node (node (lf 1695879) (lf 3244331) (lf 1695879) (lf 1695879)) (lf 1053944579064422562) (lf 1646665) (lf 59930162520133)) (node (node (lf 18143619768329) (lf 1785861) (lf 18143619768329) (lf 18143619768329)) (lf 3959840787) (lf 14027448523) (lf 9150634525732254580904)) (node (node (lf 14966579355) (lf 1785873) (lf 14966579355) (lf 14966579355)) (lf 32989308600346) (lf 53332287348761) (lf 140203773452463))) (node (node (node (lf 1613957) (lf 141303956119745) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 126457259802696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 3615931174303144902723) (lf 140202699612367)) (node (node (lf 1812111379) (lf 3342663) (lf 1812111379) (lf 1812111379)) (lf 15906218155) (lf 128107668971721) (lf 15369543845)) (node (node (lf 7969822190145161560200) (lf 139271) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 30790016974886) (lf 12396644407632502292496) (lf 68726792478821)) (node (node (lf 106113677910169) (lf 92369177608216) (lf 106113677910169) (lf 106113677910169)) (lf 4362575917) (lf 123709622509721) (lf 17248886993))) (node (node (node (lf 6198790635083801870468) (lf 3260681) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824421) (lf 15705260138) (lf 97318121824421) (lf 97318121824421)) (lf 112713432342723) (lf 436900847076180000)) (node (node (lf 1946361877) (lf 3309933) (lf 1946361877) (lf 1946361877)) (lf 11879702695) (lf 129206509461699) (lf 127558852591782)) (node (node (lf 981871590655615122) (lf 14362001415) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023607) (lf 6241804309) (lf 139104127639725)) (node (node (lf 2886000675) (lf 105564391079976) (lf 2886000675) (lf 2886000675)) (lf 1135012671898730668) (lf 122060556427466) (lf 2072805))) (node (node (node (lf 1679517) (lf 3162395) (lf 1679517) (lf 1679517)) (node (lf 58827831861283) (lf 136354877866086) (lf 58827831861283) (lf 58827831861283)) (lf 98530627489893313900199942) (lf 9445746397716005191840)) (node (node (lf 84023517438318590189256710) (lf 1089553) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751783081) (lf 15906480331) (lf 128108608659625)) (node (node (lf 14832378013) (lf 17046683655) (lf 14832378013) (lf 14832378013)) (lf 136902151184567) (lf 423386749323493398) (lf 13503584176538181550126)) (node (node (lf 6778363941) (lf 123157516910646) (lf 6778363941) (lf 6778363941)) (lf 17114292399) (lf 139103322218715) (lf 17249050861)))) (node (node (node (node (lf 1335443) (lf 17249067257) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 14631305280) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12953460897) (lf 123710025195735)) (node (node (lf 927837191354318982) (lf 3211569) (lf 927837191354318982) (lf 927837191354318982)) (lf 4094009387) (lf 3837319124235667931144) (lf 59930162274341)) (node (node (lf 3246879172297385738248) (lf 15301640197) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 3422855189) (lf 13893198023) (lf 59930565173291)) (node (node (lf 1318945) (lf 15301640209) (lf 1318945) (lf 1318945)) (lf 103916399583387) (lf 6510288969) (lf 16040960209))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 139651399532616) (lf 26940786663461) (lf 26940786663461)) (lf 111063963566275) (lf 9371954918371161194702)) (node (node (lf 5570256915) (lf 3211601) (lf 5570256915) (lf 5570256915)) (lf 12684992677) (lf 8560262138234951729288) (lf 61029808136231)) (node (node (lf 1270046982769180699) (lf 10200743943) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 30239925518358) (lf 15101206735) (lf 68726792478765)) (node (node (lf 123705863938201) (lf 109961363914776) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311901) (lf 136904298930377) (lf 1153052362330144976))) (node (node (node (lf 368657) (lf 3260685) (lf 368657) (lf 368657)) (node (lf 101716705222821) (lf 125359358771296) (lf 101716705222821) (lf 101716705222821)) (lf 1026930679425286276) (lf 123710025212121)) (node (node (lf 85771907383428) (lf 3285391) (lf 85771907383428) (lf 85771907383428)) (lf 1433771) (lf 1053955576194228418) (lf 66527500755045)) (node (node (lf 2214830101) (lf 15033171975) (lf 2214830101) (lf 2214830101)) (lf 4362543145) (lf 50583441129540) (lf 16980484301)) (node (node (lf 11208532131) (lf 123156577386536) (lf 11208532131) (lf 11208532131)) (lf 12953542839) (lf 120960977551514) (lf 17249018073))) (node (node (node (lf 385041) (lf 3178785) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 138554169589866) (lf 102816082665643) (lf 102816082665643)) (lf 118210990497987) (lf 6913040483)) (node (node (lf 118207768879251) (lf 11274616837) (lf 118207768879251) (lf 118207768879251)) (lf 11879686313) (lf 14832738501) (lf 136904835915977)) (node (node (lf 1302559) (lf 11274616849) (lf 1302559) (lf 1302559)) (lf 106115288604825) (lf 122060287959238) (lf 16040943791)) (node (node (lf 125905692598437) (lf 136351656640566) (lf 125905692598437) (lf 125905692598437)) (lf 864793395251757214) (lf 139103322218701) (lf 16980484317))))) (node (node (node (node (node (lf 155655) (lf 8523726942) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 117660227125306) (lf 1368103) (lf 1368103)) (lf 1144016572148727966) (lf 1826911)) (node (node (lf 385055) (lf 3227941) (lf 385055) (lf 385055)) (lf 102816082649251) (lf 118211393151171) (lf 6913024067)) (node (node (lf 118209782145171) (lf 12483338298) (lf 118209782145171) (lf 118209782145171)) (lf 483379) (lf 5436465223) (lf 15638241449)) (node (node (lf 6375596055) (lf 12483436602) (lf 6375596055) (lf 6375596055)) (lf 1116998273120780440) (lf 1777753) (lf 17114718383))) (node (node (node (lf 73733) (lf 141304358772929) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 136352327729216) (lf 127005338443943) (lf 127005338443943)) (lf 1597507) (lf 140202833862871)) (node (node (lf 663569) (lf 3309885) (lf 663569) (lf 663569)) (lf 4094009381) (lf 110514274869385) (lf 486445941139210276)) (node (node (lf 119309428007063) (lf 15704563818) (lf 119309428007063) (lf 119309428007063)) (lf 32989107339300) (lf 16040845519) (lf 495454789460115498)) (node (node (lf 53328528777241) (lf 15704662122) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026797) (lf 8120901657) (lf 17248936113))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (node (lf 57727649128485) (lf 128657222615126) (lf 57727649128485) (lf 57727649128485)) (lf 55530505150531) (lf 9371950412022486253726)) (node (node (lf 84672462880915) (lf 3244383) (lf 84672462880915) (lf 84672462880915)) (lf 3288719399) (lf 1486246156383649867) (lf 495452590436827174)) (node (node (lf 120407060603027) (lf 12214919222) (lf 120407060603027) (lf 120407060603027)) (lf 1515577) (lf 712787) (lf 15906726117)) (node (node (lf 8265006124671624773776) (lf 126454038577176) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557187741) (lf 1008925627905540248) (lf 1153051262549885104))) (node (node (node (lf 9887797121271134814212) (lf 3244303) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118005452542083208) (lf 139653010145376) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56629748359235) (lf 141302345474265)) (node (node (lf 30238650343447) (lf 3219847) (lf 30238650343447) (lf 30238650343447)) (lf 1450033) (lf 7315529805) (lf 57731273269289)) (node (node (lf 6241624093) (lf 15436144742) (lf 6241624093) (lf 6241624093)) (lf 8120639513) (lf 52232641470535) (lf 61030076833871)) (node (node (lf 2751766563) (lf 138549740404776) (lf 2751766563) (lf 2751766563)) (lf 12953510047) (lf 6510321693) (lf 2072701)))) (node (node (node (node (lf 9518817198302440767492) (lf 8523726942) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003282983) (lf 126456320278586) (lf 56628003282983) (lf 56628003282983)) (lf 35738154827808) (lf 69825498701903)) (node (node (lf 1695889) (lf 3309863) (lf 1695889) (lf 1695889)) (lf 837765199746654370) (lf 7896134315035445444742) (lf 106993846205060452603936802)) (node (node (lf 7896026205551422750854) (lf 13422862408) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3691405347) (lf 6375989319) (lf 16712016041)) (node (node (lf 14966595743) (lf 13422960712) (lf 14966595743) (lf 14966595743)) (lf 270248416591036442) (lf 5973401625) (lf 140203773485263))) (node (node (node (lf 1122437) (lf 141304224555201) (lf 1122437) (lf 1122437)) (node (lf 127005875298467) (lf 14631370824) (lf 127005875298467) (lf 127005875298467)) (lf 6644342851) (lf 122610245099727)) (node (node (lf 1712273) (lf 3211591) (lf 1712273) (lf 1712273)) (lf 11879686315) (lf 128107132035269) (lf 128108474179749)) (node (node (lf 7969822190145161576596) (lf 16912523388) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 32989107224596) (lf 53331750412361) (lf 129758144315562)) (node (node (lf 87046200935750735069642768) (lf 16912621692) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8389107771) (lf 66526426767385) (lf 15906709681))) (node (node (node (lf 79791760533807327459983364) (lf 3178761) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3837174991453258285064) (lf 15034171488) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 6778593349) (lf 53332690051105)) (node (node (lf 1946329107) (lf 3228003) (lf 1946329107) (lf 1946329107)) (lf 7449468967) (lf 129206375243971) (lf 130857454854342)) (node (node (lf 120409073901723) (lf 12886007872) (lf 120409073901723) (lf 120409073901723)) (lf 8120639543) (lf 5839151123) (lf 130307900350669)) (node (node (lf 2885984291) (lf 139648178307096) (lf 2885984291) (lf 2885984291)) (lf 139101174472877) (lf 122610379350219) (lf 6577340466))) (node (node (node (lf 1286277) (lf 3211543) (lf 1286277) (lf 1286277)) (node (lf 25841543503907) (lf 138553766936676) (lf 25841543503907) (lf 25841543503907)) (lf 47834057990211) (lf 123709622460577)) (node (node (lf 47832446984211) (lf 1106053) (lf 47832446984211) (lf 47832446984211)) (lf 11215908654132681342992) (lf 14027432139) (lf 66527500509225)) (node (node (lf 14832345243) (lf 16644104312) (lf 14832345243) (lf 14832345243)) (lf 66524279021593) (lf 423386749323591750) (lf 69826438291535)) (node (node (lf 3020234789) (lf 109963377180726) (lf 3020234789) (lf 3020234789)) (lf 12550856879) (lf 8389369885) (lf 8389361724)))) (node (node (node (node (lf 1204359) (lf 17249067261) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 139650460008506) (lf 56628540203047) (lf 56628540203047)) (lf 12953559201) (lf 12913153249393488019486)) (node (node (lf 1433759) (lf 3260715) (lf 1433759) (lf 1433759)) (lf 1417261) (lf 44535120437257) (lf 59930162520101)) (node (node (lf 48930482233367) (lf 1785989) (lf 48930482233367) (lf 48930482233367)) (lf 3825623061) (lf 14027448519) (lf 1925227)) (node (node (lf 1302679) (lf 1786001) (lf 1302679) (lf 1302679)) (lf 270248416591036442) (lf 66526426882121) (lf 9372022478413690945710))) (node (node (node (lf 1105927) (lf 17248821441) (lf 1105927) (lf 1105927)) (node (lf 8486322024707362447494) (lf 128656283091016) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 13356277955) (lf 140202699612319)) (node (node (lf 1812127763) (lf 3162443) (lf 1812127763) (lf 1812127763)) (lf 11879686309) (lf 8560262142083443769540) (lf 1062977070777794724)) (node (node (lf 1269787) (lf 1187847) (lf 1269787) (lf 1269787)) (lf 30790016974870) (lf 14027448525) (lf 59930565189709)) (node (node (lf 123705863954585) (lf 100065759117336) (lf 123705863954585) (lf 123705863954585)) (lf 4362575901) (lf 136903762043081) (lf 17248886961))) (node (node (node (lf 7379382255801213173892) (lf 3178765) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 16644784248) (lf 92919941079177) (lf 92919941079177)) (lf 125907571876035) (lf 436900847076114464)) (node (node (lf 204821) (lf 3342701) (lf 204821) (lf 204821)) (lf 1450159) (lf 129207314800843) (lf 1071984270166769830)) (node (node (lf 1286173) (lf 14362402902) (lf 1286173) (lf 1286173)) (lf 31339772715033) (lf 5570600981) (lf 16980484325)) (node (node (lf 3422871587) (lf 109962437656616) (lf 3422871587) (lf 3422871587)) (lf 1135012671898730652) (lf 999920078253801626) (lf 16913465572))) (node (node (node (lf 1679533) (lf 3195163) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 138553901154406) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 98531217785703672605851654) (lf 9445746397716005126304)) (node (node (lf 84023517546408279781031942) (lf 1187973) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11879702697) (lf 14027432133) (lf 16712016103)) (node (node (lf 12684861589) (lf 17046757502) (lf 12684861589) (lf 12684861589)) (lf 101717107875993) (lf 122610110881991) (lf 16040943847)) (node (node (lf 88255274378863047984037892) (lf 125356540198966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 17114292383) (lf 123709890977949) (lf 17249050845)))) (node (node (node (node (lf 1597587) (lf 141304358969569) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 123158187999296) (lf 96218610196643) (lf 96218610196643)) (lf 17248559281) (lf 123710025195727)) (node (node (lf 1187857) (lf 3260721) (lf 1187857) (lf 1187857)) (lf 7315234859) (lf 3837319128084159971336) (lf 486445941139456068)) (node (node (lf 3246879176145877778440) (lf 15301910628) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 4094107685) (lf 14966972619) (lf 61030076801067)) (node (node (lf 35736342749209) (lf 15302008932) (lf 35736342749209) (lf 35736342749209)) (lf 12550758555) (lf 8120967257) (lf 17248936169))) (node (node (node (lf 581639) (lf 3195139) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 14631485526) (lf 22542605918217) (lf 22542605918217)) (lf 1613893) (lf 8265145767599913156766)) (node (node (lf 3025491222364862709779) (lf 3342673) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 15906218149) (lf 8560262142083443769480) (lf 495453140528414790)) (node (node (lf 87421711769747) (lf 10201653272) (lf 87421711769747) (lf 87421711769747)) (lf 12416639143) (lf 14027432137) (lf 68726792429645)) (node (node (lf 123708011454621) (lf 117657945423896) (lf 123708011454621) (lf 123708011454621)) (lf 8389107757) (lf 123709622395033) (lf 1153052362330144944))) (node (node (node (lf 630801) (lf 3293453) (lf 630801) (lf 630801)) (node (lf 101716705222793) (lf 126458870415456) (lf 101716705222793) (lf 101716705222793)) (lf 1026932878448541828) (lf 141302345490649)) (node (node (lf 85772108734596) (lf 3309935) (lf 85772108734596) (lf 85772108734596)) (lf 16040452267) (lf 1679437) (lf 57731273498697)) (node (node (lf 4093911069) (lf 15033491552) (lf 4093911069) (lf 4093911069)) (lf 4362543129) (lf 50583441129492) (lf 16980484269)) (node (node (lf 11476967587) (lf 125355600674856) (lf 11476967587) (lf 11476967587)) (lf 12953542831) (lf 122060489179290) (lf 17249018041))) (node (node (node (lf 647185) (lf 3211553) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 139653681234026) (lf 129204361732267) (lf 129204361732267)) (lf 127007083520195) (lf 7181475939)) (node (node (lf 100615985504407) (lf 11275378728) (lf 100615985504407) (lf 100615985504407)) (lf 12953460909) (lf 15906480325) (lf 136904835915945)) (node (node (lf 2214846487) (lf 11275477032) (lf 2214846487) (lf 2214846487)) (lf 136902151184553) (lf 122060287959190) (lf 17114718439)) (node (node (lf 774711505958748292) (lf 138550679928886) (lf 774711505958748292) (lf 774711505958748292)) (lf 1144019870952112302) (lf 139103322218653) (lf 16980484285))))) (node (node (node (node (node (lf 286727) (lf 1040494) (lf 286727) (lf 286727)) (node (lf 30239321546787) (lf 14631256122) (lf 30239321546787) (lf 30239321546787)) (lf 1581121) (lf 53332690001999)) (node (node (lf 9961593105864873607174) (lf 3309861) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204361715875) (lf 127007486173379) (lf 6913024035)) (node (node (lf 118209782210711) (lf 12885426181) (lf 118209782210711) (lf 118209782210711)) (lf 417827) (lf 6376005711) (lf 136904835899561)) (node (node (lf 10805829787) (lf 12885426193) (lf 10805829787) (lf 10805829787)) (lf 1116994424628641944) (lf 6510288983) (lf 140203773485287))) (node (node (node (lf 172037) (lf 141304224751809) (lf 172037) (lf 172037)) (node (lf 127005875314855) (lf 138551351017536) (lf 127005875314855) (lf 127005875314855)) (lf 4765294659) (lf 123710025162911)) (node (node (lf 1187977) (lf 3350935) (lf 1187977) (lf 1187977)) (lf 7315234853) (lf 119311039013063) (lf 15906709733)) (node (node (lf 101715631349897) (lf 16643981317) (lf 101715631349897) (lf 101715631349897)) (lf 32989107339284) (lf 8781650092566125297862) (lf 130857723322570)) (node (node (lf 53330676293661) (lf 16643981329) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311931) (lf 66526963769417) (lf 16040730801))) (node (node (node (lf 1122313) (lf 3293443) (lf 1122313) (lf 1122313)) (node (lf 2066251531580122365960) (lf 136353804124246) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 6778560579) (lf 1843297)) (node (node (lf 1220629) (lf 3277151) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 120410416455883) (lf 131407277777095)) (node (node (lf 120409073885339) (lf 12482723847) (lf 120409073885339) (lf 120409073885339)) (lf 4362543159) (lf 680003) (lf 16980484331)) (node (node (lf 8265006124671624741008) (lf 128653061865496) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139101174472891) (lf 1117015867454570648) (lf 811091))) (node (node (node (lf 1286289) (lf 3260687) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034123400) (lf 126459138850916) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 47834058006599) (lf 123709890961569)) (node (node (lf 47830836387863) (lf 57349) (lf 47830836387863) (lf 47830836387863)) (lf 35737416622121) (lf 6241755205) (lf 66527500738633)) (node (node (lf 10805813403) (lf 15704342535) (lf 10805813403) (lf 10805813403)) (lf 35737953443865) (lf 52232641470487) (lf 61030076833839)) (node (node (lf 55528088969251) (lf 139649252048936) (lf 55528088969251) (lf 55528088969251)) (lf 17114341559) (lf 68725987057741) (lf 68726792364093)))) (node (node (node (node (lf 1204357) (lf 17249067231) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 128655343566906) (lf 56628540153895) (lf 56628540153895)) (lf 35737886392352) (lf 69825498701855)) (node (node (lf 1302663) (lf 3162411) (lf 1302663) (lf 1302663)) (lf 1053937981860438178) (lf 8486430125394151096454) (lf 1876069)) (node (node (lf 1253401) (lf 14362001413) (lf 1253401) (lf 1253401)) (lf 3691405331) (lf 7449731143) (lf 15638012073)) (node (node (lf 10671579287) (lf 14362001425) (lf 10671579287) (lf 10671579287)) (lf 32989308665898) (lf 53332287348809) (lf 140203773485231))) (node (node (node (lf 1220741) (lf 17249018081) (lf 1220741) (lf 1220741)) (node (lf 127005875364007) (lf 123158724870216) (lf 127005875364007) (lf 127005875364007)) (lf 5570617411) (lf 140202699612375)) (node (node (lf 1204243) (lf 3227975) (lf 1204243) (lf 1204243)) (lf 11611234469) (lf 128107668906181) (lf 15906676901)) (node (node (lf 7969822186296669536392) (lf 17046683653) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1499191) (lf 53331750395977) (lf 130857655943338)) (node (node (lf 87046201075363972919820304) (lf 17046683665) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570860077) (lf 123709622509769) (lf 17248919729))) (node (node (node (lf 79791760605864921497911300) (lf 3211529) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3837174995301750325256) (lf 15302606948) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 6778626117) (lf 53332689952801)) (node (node (lf 172051) (lf 3309923) (lf 172051) (lf 172051)) (lf 495422350444281894) (lf 129207314784459) (lf 130857454854310)) (node (node (lf 120409073868947) (lf 13422362631) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558569) (lf 5973368853) (lf 130307900350637)) (node (node (lf 3422855203) (lf 100066832859176) (lf 3422855203) (lf 3422855203)) (lf 139101174472861) (lf 122610379350171) (lf 2072825))) (node (node (node (lf 1679493) (lf 3227927) (lf 1679493) (lf 1679493)) (node (lf 58827831877675) (lf 139653278580836) (lf 58827831877675) (lf 58827831877675)) (lf 56630687883331) (lf 9445746397716005191888)) (node (node (lf 47832447049751) (lf 139269) (lf 47832447049751) (lf 47832447049751)) (lf 106114751783085) (lf 13758980293) (lf 15638257893)) (node (node (lf 10805813397) (lf 16912449543) (lf 10805813397) (lf 10805813397)) (lf 106115288719529) (lf 423386749323591702) (lf 69826438291503)) (node (node (lf 55528357437477) (lf 117659958689846) (lf 55528357437477) (lf 55528357437477)) (lf 12550856863) (lf 12839492374438441746460) (lf 68726725247036)))) (node (node (node (node (lf 1335431) (lf 141304359002337) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 109964048269376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12953526449) (lf 12913288357932668928030)) (node (node (lf 1695903) (lf 3309867) (lf 1695903) (lf 1695903)) (lf 3288703019) (lf 3837319128084159971396) (lf 55531981545509)) (node (node (lf 18143619751945) (lf 15033171973) (lf 18143619751945) (lf 18143619751945)) (lf 4094058533) (lf 14966989007) (lf 61030211084387)) (node (node (lf 14966579351) (lf 15033171985) (lf 14966579351) (lf 14966579351)) (lf 32438948806682) (lf 48934106505241) (lf 16040960233))) (node (node (node (lf 73735) (lf 9482770506747171569856) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 136352864600136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13624713411) (lf 140202699579599)) (node (node (lf 3422740499) (lf 3195211) (lf 3422740499) (lf 3422740499)) (lf 12685025453) (lf 7969930299079227113608) (lf 1892455)) (node (node (lf 32437539397651) (lf 1105937) (lf 32437539397651) (lf 32437539397651)) (lf 252231819058266134) (lf 123709085573321) (lf 59930565189677)) (node (node (lf 123708011454623) (lf 102264782405656) (lf 123708011454623) (lf 123708011454623)) (lf 8389140541) (lf 119311441666201) (lf 15638077617))) (node (node (node (lf 7379454313395251101828) (lf 3195149) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222823) (lf 16913219708) (lf 101716705222823) (lf 101716705222823)) (lf 125907840344261) (lf 436900846807679008)) (node (node (lf 237589) (lf 3162479) (lf 237589) (lf 237589)) (lf 16040468655) (lf 129207314768067) (lf 130857387475110)) (node (node (lf 4093878299) (lf 1785863) (lf 4093878299) (lf 4093878299)) (lf 66524279136297) (lf 5973254165) (lf 15906676941)) (node (node (lf 6644129827) (lf 117659019165736) (lf 6644129827) (lf 6644129827)) (lf 1135011022429847708) (lf 122060556427418) (lf 2039929))) (node (node (node (lf 918828892453732484) (lf 3244315) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736874783114616866) (lf 139653412798566) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 98531217821735768159698950) (lf 9445746397715736690848)) (node (node (lf 87421443301523) (lf 10200743941) (lf 87421443301523) (lf 87421443301523)) (lf 12953460911) (lf 14832771277) (lf 15638257865)) (node (node (lf 14832345237) (lf 10200743953) (lf 14832345237) (lf 14832345237)) (lf 136901614297257) (lf 122610110881943) (lf 17114718443)) (node (node (lf 95119098552483) (lf 126456051843126) (lf 95119098552483) (lf 95119098552483)) (lf 17114259631) (lf 139103053766861) (lf 17249050813)))) (node (node (node (node (lf 1597603) (lf 141304358969537) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 125357211287616) (lf 100616656707747) (lf 100616656707747)) (lf 17248559265) (lf 140202833862875)) (node (node (lf 139273) (lf 3309873) (lf 139273) (lf 139273)) (lf 3288703013) (lf 3837319128084159954952) (lf 486445941139456036)) (node (node (lf 3246879176145877762056) (lf 15435874309) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 4094107669) (lf 16040714443) (lf 495455339820105802)) (node (node (lf 53328528793625) (lf 15435874321) (lf 53328528793625) (lf 53328528793625)) (lf 103366643761306) (lf 6510288921) (lf 16040927441))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (node (lf 26940786663433) (lf 123159664394326) (lf 26940786663433) (lf 26940786663433)) (lf 4899512387) (lf 9371954918371161194654)) (node (node (lf 10134659219) (lf 3277149) (lf 10134659219) (lf 10134659219)) (lf 15906349229) (lf 8560262142083443753096) (lf 495453140528414758)) (node (node (lf 102815008792731) (lf 11274616839) (lf 102815008792731) (lf 102815008792731)) (lf 12416639127) (lf 15101206733) (lf 68726792429613)) (node (node (lf 123708011454617) (lf 14630977560) (lf 123708011454617) (lf 123708011454617)) (lf 8389107741) (lf 136904298930329) (lf 1071986469257216176))) (node (node (node (lf 368669) (lf 3326221) (lf 368669) (lf 368669)) (node (lf 6789194545579406164104) (lf 128657893703776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1026932878649892996) (lf 141302345490641)) (node (node (lf 1237015) (lf 3342703) (lf 1237015) (lf 1237015)) (lf 1433767) (lf 7315497035) (lf 57731273498665)) (node (node (lf 6241394717) (lf 15301640199) (lf 6241394717) (lf 6241394717)) (lf 8120705081) (lf 48384015106068) (lf 9298226494919463764140)) (node (node (lf 11476983971) (lf 126455112319016) (lf 11476983971) (lf 11476983971)) (lf 12953542815) (lf 1810525) (lf 16712016089))) (node (node (node (lf 253959) (lf 3244321) (lf 253959) (lf 253959)) (node (lf 102815948431523) (lf 138555109113976) (lf 102815948431523) (lf 102815948431523)) (lf 118211393167559) (lf 6778806339)) (node (node (lf 118208171548823) (lf 12214255621) (lf 118208171548823) (lf 118208171548823)) (lf 12953460905) (lf 15906611405) (lf 128108608430249)) (node (node (lf 6375612447) (lf 12214255633) (lf 6375612447) (lf 6375612447)) (lf 136902151184537) (lf 118761685827734) (lf 16040911055)) (node (node (lf 1026913085091496068) (lf 139650191573046) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1144019870952112286) (lf 1008927827197264028) (lf 16980353213))))) (node (node (node (node (node (lf 286739) (lf 1040478) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 123157785346106) (lf 56627600613411) (lf 56627600613411)) (lf 35738154893360) (lf 69825498701911)) (node (node (lf 1302673) (lf 3211559) (lf 1302673) (lf 1302673)) (lf 129205167055019) (lf 127008023044291) (lf 7181459523)) (node (node (lf 6715326495144419672198) (lf 12885991488) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 417811) (lf 7449747535) (lf 128108474212521)) (node (node (lf 10805829783) (lf 12886089792) (lf 10805829783) (lf 10805829783)) (lf 1116998273120665752) (lf 5973401673) (lf 131407411994831))) (node (node (node (lf 303109) (lf 17249050849) (lf 303109) (lf 303109)) (node (lf 100617059360931) (lf 139650862661696) (lf 100617059360931) (lf 100617059360931)) (lf 5033730115) (lf 140202833862863)) (node (node (lf 1319057) (lf 3342661) (lf 1319057) (lf 1319057)) (lf 7315365933) (lf 128107668906183) (lf 15638241477)) (node (node (lf 6789122479188201341064) (lf 16644087928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 30789681315860) (lf 1712209) (lf 130857723322538)) (node (node (lf 53330676293657) (lf 16644186232) (lf 53330676293657) (lf 53330676293657)) (lf 4094124077) (lf 53332287234073) (lf 17248919785))) (node (node (node (lf 40134926082057) (lf 3326211) (lf 40134926082057) (lf 40134926082057)) (node (lf 3837174995301750325284) (lf 138552827412566) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 5167980613) (lf 53332690051161)) (node (node (lf 1677893651) (lf 3318163) (lf 1677893651) (lf 1677893651)) (lf 3154468903) (lf 129206509478091) (lf 128108608413863)) (node (node (lf 102815008776339) (lf 12483354682) (lf 102815008776339) (lf 102815008776339)) (lf 3825655849) (lf 679955) (lf 15906726093)) (node (node (lf 1335331) (lf 136349643374616) (lf 1335331) (lf 1335331)) (lf 139100906021037) (lf 1117012018962432152) (lf 811059))) (node (node (node (lf 1417361) (lf 3293455) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034107016) (lf 128658162139236) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630151028807) (lf 141302345474257)) (node (node (lf 47832447000599) (lf 1105925) (lf 47832447000599) (lf 47832447000599)) (lf 35737416605737) (lf 7315497029) (lf 66527500738601)) (node (node (lf 10537361557) (lf 15704580202) (lf 10537361557) (lf 10537361557)) (lf 66524816023593) (lf 47834326425623) (lf 69826438324303)) (node (node (lf 3020202019) (lf 102266795671606) (lf 3020202019) (lf 3020202019)) (lf 17114341551) (lf 68725987057693) (lf 8389492828)))) (node (node (node (node (lf 1335429) (lf 17114718431) (lf 1335429) (lf 1335429)) (node (lf 30239724199971) (lf 136351925076026) (lf 30239724199971) (lf 30239724199971)) (lf 292766964886405152) (lf 69825364418639)) (node (node (lf 1433735) (lf 3195179) (lf 1433735) (lf 1433735)) (lf 1053944579064430763) (lf 8486466157489704943750) (lf 57731139264549)) (node (node (lf 18143619768341) (lf 14362386518) (lf 18143619768341) (lf 18143619768341)) (lf 3959840803) (lf 7449862223) (lf 136904835670185)) (node (node (lf 1302683) (lf 14362484822) (lf 1302683) (lf 1302683)) (lf 32989308665882) (lf 66526963769431) (lf 140203773452495))) (node (node (node (lf 1351813) (lf 17249018049) (lf 1351813) (lf 1351813)) (node (lf 6715398561535624495238) (lf 125357748158536) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 6644359235) (lf 122610245099679)) (node (node (lf 1543675923) (lf 3260743) (lf 1543675923) (lf 1543675923)) (lf 12684992683) (lf 128106595131529) (lf 130307497435301)) (node (node (lf 7969822190145161576584) (lf 17046741118) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 30239992635415) (lf 12396576851988690042896) (lf 1941613)) (node (node (lf 123705863954589) (lf 17046839422) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860061) (lf 136904298930391) (lf 15906513073))) (node (node (node (lf 110512261243017) (lf 3227913) (lf 110512261243017) (lf 110512261243017)) (node (lf 3837174995301750308872) (lf 15436824678) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 97926681079912863791333380) (lf 436900847076180048)) (node (node (lf 1946361877) (lf 3178861) (lf 1946361877) (lf 1946361877)) (lf 11879702699) (lf 120410416439491) (lf 1071984270166769830)) (node (node (lf 837756402579759250) (lf 13422878792) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953558553) (lf 6241804357) (lf 139104127639757)) (node (node (lf 6644080675) (lf 102265856147496) (lf 6644080675) (lf 6644080675)) (lf 864795044787617948) (lf 121510733373595) (lf 2040037))) (node (node (node (lf 1417373) (lf 3277079) (lf 1417373) (lf 1417373)) (node (lf 58827831894059) (lf 128658296356966) (lf 58827831894059) (lf 58827831894059)) (lf 56630687948871) (lf 8302034753247350751392)) (node (node (lf 84022336846697872777953286) (lf 1187845) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11879702701) (lf 14832738507) (lf 128108608659657)) (node (node (lf 12684894365) (lf 16912539772) (lf 12684894365) (lf 12684894365)) (lf 106115288719513) (lf 396364601467912214) (lf 13503516619794991923246)) (node (node (lf 6778331173) (lf 14631223350) (lf 6778331173) (lf 6778331173)) (lf 17114292407) (lf 123709890977997) (lf 68726725247036)))) (node (node (node (node (lf 1597575) (lf 141304359002305) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 117660629778496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 17248559289) (lf 12913288357382309134366)) (node (node (lf 1695919) (lf 3178801) (lf 1695919) (lf 1695919)) (lf 3020251173) (lf 3246987285079943315464) (lf 57731139018789)) (node (node (lf 3246879176145877778452) (lf 15033475168) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 4094058517) (lf 16040730831) (lf 61030211084331)) (node (node (lf 1826975) (lf 15033573472) (lf 1826975) (lf 1826975)) (lf 12685107355) (lf 66526426882073) (lf 17248936173))) (node (node (node (lf 188423) (lf 3162371) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 138551887888456) (lf 1384489) (lf 1384489)) (lf 13624729795) (lf 140202699579551)) (node (node (lf 5570224147) (lf 3178833) (lf 5570224147) (lf 5570224147)) (lf 15906250925) (lf 8560226109437932765320) (lf 61029808365639)) (node (node (lf 1270031589472165906) (lf 1187975) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 30790016876566) (lf 14027448521) (lf 68726792478797)) (node (node (lf 106113677893785) (lf 105563317338136) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311917) (lf 136903762043033) (lf 17248690353))) (node (node (node (lf 237585) (lf 3244301) (lf 237585) (lf 237585)) (node (lf 97318121824393) (lf 17047437438) (lf 97318121824393) (lf 97318121824393)) (lf 918844288368394372) (lf 436899747296051232)) (node (node (lf 86321931657363) (lf 3211631) (lf 86321931657363) (lf 86321931657363)) (lf 11745452199) (lf 981897982156300482) (lf 1908841)) (node (node (lf 6241361947) (lf 1785991) (lf 6241361947) (lf 6241361947)) (lf 66524279136281) (lf 6241689621) (lf 15906676909)) (node (node (lf 3615787041520735256611) (lf 14631108648) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 1135012671898615964) (lf 999920078253801626) (lf 17249018089))) (node (node (node (lf 253969) (lf 3277083) (lf 253969) (lf 253969)) (node (lf 10994736881380318609451) (lf 136355146301546) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 113812943986883) (lf 9445746396616225063072)) (node (node (lf 100615582834835) (lf 10201636888) (lf 100615582834835) (lf 100615582834835)) (lf 106114751766697) (lf 15906513101) (lf 15638257833)) (node (node (lf 14832607389) (lf 10201735192) (lf 14832607389) (lf 14832607389)) (lf 136901614297241) (lf 122609976533143) (lf 16040943823)) (node (node (lf 125905424130211) (lf 128655075131446) (lf 125905424130211) (lf 125905424130211)) (lf 17114259615) (lf 139103053766813) (lf 141304224653533)))) (node (node (node (node (lf 873787397950718084) (lf 17249067233) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 126456722931776) (lf 127004935774371) (lf 127004935774371)) (lf 106115557105825) (lf 123710025195679)) (node (node (lf 270353) (lf 3178813) (lf 270353) (lf 270353)) (lf 4094042157) (lf 114912455614661) (lf 468429893160960036)) (node (node (lf 119307817394327) (lf 15436128358) (lf 119307817394327) (lf 119307817394327)) (lf 3825508373) (lf 14966972615) (lf 495455339820105770)) (node (node (lf 53330676293663) (lf 15436226662) (lf 53330676293663) (lf 53330676293663)) (lf 1548349) (lf 8120901705) (lf 16040927409))) (node (node (node (lf 1237127) (lf 3227907) (lf 1237127) (lf 1237127)) (node (lf 57727649128487) (lf 125358687682646) (lf 57727649128487) (lf 57727649128487)) (lf 55530236715075) (lf 9371954918371161129118)) (node (node (lf 10403094675) (lf 3162463) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488486564) (lf 1663051) (lf 468430992672604198)) (node (node (lf 120407194837147) (lf 11275395112) (lf 120407194837147) (lf 120407194837147)) (lf 12282290327) (lf 15101206729) (lf 13429720636300764741676)) (node (node (lf 7084274890716363292816) (lf 123155503644696) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 95509714830349899919622172) (lf 136903761928345) (lf 1153052362329948336))) (node (node (node (lf 630813) (lf 3162383) (lf 630813) (lf 630813)) (node (lf 8560118009301034123428) (lf 136354475212896) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1630279) (lf 123710025113761)) (node (node (lf 30238247673875) (lf 3252619) (lf 30238247673875) (lf 30238247673875)) (lf 16040452263) (lf 5436448837) (lf 66527500755017)) (node (node (lf 4093878293) (lf 15301927012) (lf 4093878293) (lf 4093878293)) (lf 3825541145) (lf 50583441014804) (lf 1957999)) (node (node (lf 93469629776035) (lf 128654135607336) (lf 93469629776035) (lf 93469629776035)) (lf 17114341563) (lf 6510321741) (lf 16711884985))) (node (node (node (lf 385031) (lf 3277089) (lf 385031) (lf 385031)) (node (lf 129204227498147) (lf 139654620758136) (lf 129204227498147) (lf 129204227498147)) (lf 127007486189767) (lf 6778806307)) (node (node (lf 118209782161559) (lf 12214902838) (lf 118209782161559) (lf 118209782161559)) (lf 7084346957107568115856) (lf 8707854109071898132676) (lf 16712016101)) (node (node (lf 2080595991) (lf 12215001142) (lf 2080595991) (lf 2080595991)) (lf 136901614182553) (lf 999917878962077846) (lf 16040911023)) (node (node (lf 1026915284114751620) (lf 105565599039546) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1144019870952046750) (lf 1135028616763637916) (lf 1153060608667254972))))))
set_option maxRecDepth 524288 in
private def p2268766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf345894b9d8efe08a43664b9b837617ec3384b7789122dda5ccc4fd00ea17ec3ae4b9789f2115a5cac48717261b2c2c0877f0efa041404c4b93803a121c36586d10efe08ba5c8cb91145a16bc5144b918b6616e451e4b8f89f2116a5c6c77f0f812e2e05380ab131e265c2d786749713019c03480ab0eba1f0a5c3c35f16fb011c08e4b7b96f228c437489dc96f31b6c36e89d2963f176c2e88581018217dc0a74ae58af612942c04abb8bee2aea412c51d0a221f0240ec81d15ca23e41b08824963b16ec33a48c588fe1b2a412c825170e2412412c825103a2424462890d0b262cda462c8c5103a2b9447c882512121bac06e80290046126422f89110b02180c31688071259231641289090b3e2072412c825121a231459b4b0f8ef61ee2462c81d104a16244864825903a2b9447c8367118a037458688f50b6a209440e4af58dea1b32572c0dd161e0d0c40e834b11fa2de44848ae5121a164c57a4b0f963e23f458688f506e620745bc890915ca24342c980dd15e92b965bc8909103a2c3447a8b0f0b0616c448a8b1d06ba0d2c48288fd15ca00a40138025164e157449487c50d3e1f4448c4b1d961e160c4624b0f81ba2c3c40e891516f224242d28b1d01ba15f422f8b7d06962dea5bec81d16f224242d28b1d08be20745bc890901ba2c7c5bdcb7d16f52de65bc890d16da20725c3cb1f11fa0f645c1cb0312012de658688f5009e207406e88ef11ce16d458e812f0afa15ec23e818b01322e0c4828b79170b0d2c58f4b8391de037458688f50b6a013c58e812f025a05b42bd818b080a2c3c0e14b818f860b543dc4b1d86862c725bfc21d06812b9640e88ef11ce1b5c36f891d044a1b341f18ae496fb1b7c5be4b7b96f623f25bec0290046126257acaf516f72c8c48e4b7987c223f25bbc77d0d952dc63af8802963b2c3447a8027004a0dcc58e4b6d8b122cda5a9c45f0da92d461018330969b2484398891895eb00a401186df15e92ca6162840c904b166c5b6481d924a2d3440e8b2910492d061018340904b0d0c58688f50fc21f342c185bd16e120765a6892516a224144188825103a2454494892d16822de44864b41961a23d406e85b716812d461a1834511fa2d444868b53105a24525a9c585166d2d4658688f501ba23bc47385b716a12d364928b77161a23d45a9890d169a2ca43f08583166d2dce3ba8ada96a72c3447a80dd004e00942db8b7316a62c725bcc585164d2dde49287cd12522dd41da882f12092dd6013802506552dce58688f5169b009c012837716392ca636b86f30dfe2c4258dc4690d752c365868b29124a0d8c462c027004a0c9c3e48b1a917f14145a6486991c222fa424c085109221a2421c865108623143094b6987560e3a594cb29161a2cda594c90d161a03745b48b2906862d4c1a488fc96d324345868b2916d12dbe3e4855c965316bc594891496d3243406e8027004a2dbc4828b69163b2c7447e4b71922a24a4593c029004a2c9a5b7c90d161a03745b680250046069c08e4b0d8b16037448685830af6167458689148eab1d5403a4b6d961e24525b5c7430f792da61b88b5296cf1dac4014b65890215f25b1c7590f852d863aa87c2968f1d645a34b5f8cf21f2a5aec6790d752d6e33c86be96b308943664b578f1e20425aac4810d952d4e47788e716a315ec2be8341032e147c5a7c2dd01312d362838802969716b42bd4b498c3215ea5a3c75b00e92d163b086c296870c24198487191c221c25a0cb210af52cfe0cb8400967b201c287880490e7238c4394b3b8c0e201a59cc56b0a1a200a2ebc61b09a6175a59bc029004a2cc259ac6810d792cce1da832a9663150c2ae4b2f874a1faa596c62b1657134c2ed4b29805200943e68929164f17842af4b258c06200a591c22506812c863018806963f009c0128b1d86020c9a58dc029004a157258cc3a107192c5e1ba8340962b0dec17e826496270f2c03a4b1192322c2c48e4b0f8af62c3630c8910961719e401480270d3d2c263168580960f119c35d4b0585962012444c8df11112c0e1818b01804e00941934aff810a2bec4304afd88de15ac28786ba95f720f4439813695f312043684af791be22b257ac46909312bce3bd87c095e300a401184990a061272449c8d911252bbe18183ab06452bb61808347064d2bae225869e95d319e434e4add8a422b72573c2890e592b96170877d01312b8e3b9872c95c319ec398871c95bf1cc45504add85c2026256dc81910212b6610686bc95af14742e84ad58f022b4e409881095a303b40758acc959f034c4df4acd8422084c54cca9900152b2e1cd85da95931f4452c4ac7832e1752562c14d0ba92b0e07383329583112c2c38558957f08341984abd8fe62042553c00b03e22a9a55dc5f500e913c6393872d057a13c403a4ab983c2077a55bc861156b018c559c83d10a92ac641c80cd155f20dc0054aad89aa1caa555c0d51553002c553c063106e2384429475190be238445b474f8ea21d3c03a4aa589a62a8e31885d095430ed43f44a9f890215e254ec4cf08712a6e1cd85d49533021441d88e310c12a5e4308084952b10d43924a9386e604ba548c0ff0af92a3e2408a8d844a1b42545ca8b147a16945144a8b8b1e164c5164a8986960d744f44a87947e163c52c4a8395062a162cd858914792a0e522858514bd) (q (ReplayFast.packedGroup 6 0x177405380a50cb230dc61d89a70b123074062812901a625da624c0a7014a0d0c1b4812f12ed311e3e087c30ef61d4c4cf86d9133531164c78c3b134e162461b85dd176a162405380a50252031460e4c3b931e029461b80a7187604bc621c9770b1631062ee8bb2987730dc4c785dd014e02941a18c3d12ee04a41bf837d018a25ec61d8986987f07bc1934c3d8b162eca61dc7cd0f9e26ac4cd83b503de0caa61cc1a70ca130de06e898f0a86180c61c8c37134d30e630180dd131e150c61c89770b1615b261cc0a7014a01944798c3901ee0ddc06c81309873037405380a5010e24dc4bf810b060202f40988343066530de2c4856c986b1624619c5430ad930c6073856c985f02ac05487750e8a1efa616c44b0ab130ae3af87bc985318743394c278a861562612c75f0d75308e05480a506ea2e7a610c75f1021307e3728aea983b150c2ad4c1b833a19525e3c0a9014a0d0c1ab8bc6983308ac36a4c1784561b4260ac4d90bb5304e05480a50dae1b9c133897a98231d8435d4c0f8c0e200a606c3090665302e05480a506ea099a604c4690d7d301e05480a5044a0972602c7610d79300e2a488389803083435f4bff8bc62ff62a2854715512fee33d8733089a1a6a5dccbb90ce52fe6120811c97ef02ac054872f0f852fd639887e897e70c243e54bf186862fbe180833497db002c4438beb91c620ea55bcab701092fa622f856e97cf02ac054806900ce1dec579875d0f792f76151829d081d1376180833289831c8c38f84dd09812f660cf840c97630d741a58bb1130d2f4e06783249663034c59847f187421022331c93311de026c06f80e315990e162c189a30cc61f343e889a713360e144c387f1133e2f644d78bdd17a625ea5f1c5f113252f7636c867b015602a40f78ae90e5e204c3df875f0d7a08344bf8bd507de260a5eac35d06060e841914bd397b226bc33187cd134e1f444cd89a30cf602ac0548bd30ebe204c3df87c10e5e1c345ea4bd397b226bc2c186630f9a269c1c289870fa2266c3f8899f0db2268c33d80a9014a1af435d820308be2f740f0826104ba2f8c5f38bd317c92f9e0548203014a268c33187d11336160c1c289870fe2267c3e689a70db2117c5ee81e104c216044c7846917cb1c344c54be382460cf41c14bdd8cf602ac052869f15d610ec4c5870d096d2f662c18663070a261c3f8899f13462f463b088048fe32f6436b8af3135e02ac0548bdd0fe22f425eec0ab01522f3c3e04af3815602a44098af297b31f444cd87cd134e0d744d180a9014a2f640f081ef17ba25ec5f186f704c12f8e1018225066225fa5ecc67b015602a40528aeb0d3a1a7c4c5872f08762f643e184b71026209c22f8481135e265c4c78be18a86181c2b54bdd860225fc3e480a9014a07840f7831912f61574112826108961bf44c54bd388d2263c31689928feb1bf436543858cc61f444cd89a3070a0e7c3fe87f5078a260c5e989af06060e3c0998993100e180c2ea485390a6018a5e9c67b17ba2f4a5efc0ab01521b5c3e14bdd86060e3c099880f0baa264a1c2c9a3070a198a5edc6030ce52f6636b86f50dee262c4bd8bd783de2baa1c2c7d113361f344d380a9014e0e145eb882908412f5e3af867b015602a420b8bd3135e1d844cf87bf0f821cbc37a8bd59782262a5e9c3df1022260c18187cb1326150c316898e870b19ec4d380a9014e20144d783df07ca260c4bf83030f96150c4c788170842264c316881106960ccc06e858108be0e145e4c67b015602a439787c30ef61b5c35d899e870b269c4bf867b13060c0c4c987cb0a86263c05480a5010e1c745e084bf131616d44bb80d306920cc4193820303c20e1413084a7163d2f0e1ec897e8cc7198c4cb89a3135617845e48bc297a31ef45e7c75f10092f361cf87ea97970eac3f54bc98fce1fac5d5872f0756261c4c18bc907be26ba5e4c0ab015220143af87610f7a1bb44cf4bc784ca08944bf4bc58e621f9a5e1c9ab1346266c3988663177b265c41ec5e10fcd198e4d585830cc61f644d3883d131e16b42d8898b177a25da5e0c6e517452ef61b180d313462ef439c8833130e0ed45d583250bd61f245e0855c907b198c3ec8583107a262c2dd89770a86269c4d5836301a61f4c2ad855d177a1f9421d872f0656078438086b2907b198c3ec89a70ac219144d189ab11de026c24885c7021a2ef439c881f106626bc4c383b506ba2eac2f5873700c6215441e887b100e102430881aa978324cc477809b088e10f42ab806306560c9442981cd177f0c1c41c4bbd8fd20ed45ddc833130d2abe4d7861d132520e641c8aae8cc7198c05580a70ce6180c054806900ce264c30e89af10061d7c3df87c10d4a1d725dcc61913252ede234856a8cc726ac2c1806900ca17743008663174e262c2d685bb131e2ed64bb8bb38a862eba5d8c3e512fd2ebe069855a974f02ac0548ba70dae1f0c5d6c72f0fcd2e9e3f380ab01521cbc5d387c297570ed43f54ba7934602ac054808b01121f744d38ba713361bb43528703133e1efc4bd86810ebe1e4c1b086bd0d760834234897f131e0f941f785b1130e260c4bb83a506062ea60698324974f19ec5d2c7311747112c34d48db810a1dbc43388c711b522ce47088b287a710d4276845a87a30f4c03783d096c314f45b04ba186da2e7e11282649627) (ReplayFast.packedGroup 6 0x145c3e14d1b8ebe2d443664d1989a6174268bc4d30f0e1c9268ac04f0975344e1a48ac29a2312042c04d0f8b5a15e2681c04f026121860fc826690ab34143b3808510c2238c42a8d030e721cdc0314d0d88a610e2685c53d0ce534263a3874900e9217e42f808498d311a46344d07854a0c8a682c5e7077a1faa681c7e90fce0ef41dd85e500c53406165833099ff183440340cf819e0ef41924cfd86020d2c1de87eb19f7058419248439086021242dc063118e216a335c66b0f8513de3dd84f70f8133e630c857897d72fac0054ab380c62acc44c4cf785860cc2671c1e119c533d619a87c90add33ce38785bf0fc133c605f816701b133be027812699db013c2df812e99d7013c25e4ce98ebe1b2a673c203066933963f48ce38e5e1aca670c76110051d463a8808499bf11e42be4cdd830a05940e04cdb9062336638787e099af1d0c3a287d299ab20cc29f87c08eab1d5c3aa48a991c222a21fec309071d0fee1fe809307f5334e234857099a3179c3f5815b0ca1333e3088806999b039c2ca856e9997122c28985210f7933261f68adc998f17e42fd8074998b181432a85030ad50f3e0388073079d330e2c28c2699831b6435f4cbf8d021f2a65eca0d074a288265dc4f70a8132e633c8ba2969f01045a74cb7889628aa63dc2f30f061f025efc95701312b46181830113cd2af64b58098926f064c2c048d58cf219ec537485f91c2217a456c43509b120ee47088d484d7266c1358bb5132617c44cf86c50a86158454180ab014a17742ac883b0876112c2e2898b0dea12f241dc99f0d8a264c2a18561176a17c454189970156029c05285dd0ab210ec226844b088a262c2ad80c51076181c4d78937096a04a422f8c7a907703144c5810d133e24cc05580a7014a026c477856b0ada193c328845f01ba02bc281817b02b212dc09384730dfa0d0c45588ad12f6238c46f8855107621f4031800b035207ac1d88305064524de32c83850f0a2af2135c6c51326150c2b08bb50be22a0c4cb89a713361964499809b11de177436c8679126e1714086826b0ab211142ad86bb15fa1afc2b7856b05962b440578609106f0214077886511b221ba135c6c508be264c5da85610be2177432c89a7132e2a0c49b85c11336150c05580a517be261c2ac843b089a12dc2ad826b135e204c65b426b933611b423786070ada193c32880af033e069424886791266026c477870d0a5e25ec45b88b911c2238c41b885f10aa002c0428063040e07a4182826b03ad2f7e4c98bb50d8a15842f885dd0cb2269c4cb8a83126e1ad45ef8817196f30bc1c24cb586060c8a49bc99b196a24dc4d74c7b81ba15ba49bc6790db21ad42a18561126602ac052809b010e019449b88ef0116156421d844b088a31ec4c584b515fa1afc2b7848f15a2006c21b897f0bb60fbc0a74cb58a86181c2ac843b18f615aa655c2030d7d31ee05580a508be11a463d4bb58d8a196403280690bba1f34300882d0156029c33a85830b7a2ed25b5c0ab01521dcc5b54c998a862b025c5c5dd0fcd1b1636289a70f9a26ac36289a70cb217746558645171620c464c4ba78cf21b7463246c5931e1b144d58ba700ca01a430085dd106632625d3cba7135e26ac05580a90bba32ce3f3872f179e1efa64bc5590dda325a62fc6810ec22b625efc82918bd1b164c78bdf12fe19643628581192b03746284c5f933e26bc647880498a30c041a583328d8b2e9c4d7845f0d8a31425efc98f0cb22f7c2c0857b18be1fcc05580a90ff20e143b987be98bf117c5d389af18a3267c3f98c8f18a21b5c35d867919292f7e4c78ba7135e317c22f86c5133e1fcc3e887f9191e266c5ef8b5c8d8b02ac05487f30ff21efc36287c298bf263c07f89930be21f5432c85790b9232cc37a8c5f0ee60e12659c98f133e32cc5d389af0fe6323a659c98f174e32c640289ae974f19645d38813185e311c6498811133e1d7c63786bb08be0e142bc4caf88be32b606e8580974f26ac65586590156029c2ee881f0cea20442d68775174e262a655c06500d21802654c01b01823052653c97701fe25fa652c0d30abd328e22584949943006c24381070b01327e3c28810993b1d7c3934c9b8896157a64ccbab130d325e225899a992b1f444cd4c93902632463bd8810991f02ac054875f0ec21efc3a289a298a302ac05480890116317c62887c2991b02ac054872f0e621ef43b989a29917087c3664c89904e19d2643c7010f85321633d869c99070ccc568833090c7218c0424c8188d215ba63fc0dd024d311e05580a90dae311a5e3c36b178e25ea63ec01b029a305263dc4b5131531e606e833298ef03742b84c7592f62e844cf4c73876a1fba638c9a30eea1efa637c77b0eea267c34089a2980319e46004c6d87b2260a635c0a7014a03fc1bb812e98d31a0435d4c6786020c8a61cc5a9187131860f78ae88cb301a4032865918c2188c31685fc98c3180c6304c6583de1a7a631cb710f7d318640389ae98bf02ac05487c10fee1ef262ec6f30f81316e397869a98b302ac05284810df216cc25d4c5783c23156069832698a707bc1914c518e8a1e4a627c0a7014a313607f836f025d312e2d18bae988b03fc09746598116021c62286590c8131160348065188a180430e85fe988b31141c287f3185d30ee1d0838e986f150c5db4659931e))) (q (ReplayFast.packedGroup 6 0x193a6e9c7d1143937461818979127a27441d08805100e18343058dcf9b860c941c7838d019a2bfa635c97f12ee31ac4c74dcd8cf6290a6e5c27f0e4d37261d08dc7833e10226e2c1f10fa2276a6e1c3030752370606a83249b7f005c00980409b7b011c24e4d9383de19e4630876d1b2535c633d87691ae136ee0f78cb49b7307bc3514aff85922bfa227c44f149536de3af8b249b6b1dcc3654db3887615726d8c4df0cad36be0f78d689b4310cc2c0444f889e36826d6c7d1149936ae2f185df156936a61b08d7f860635fa227c9d7089e369e6bd8a4c889f0d842cd87d5060607bc373844f1b4b0c9c6d1c7c50aa61a7a6d0cd9d14a9367e0f181eb17f936763e68a529b3715142a388389b33177c6c14d978dd22baa5d7c59d175d365606989b09b271a7c54b84e715693646431886d01e5363e3a0806311a536364ce8961156d362e3758a2e9b1303fc2bd4d878416081c54c4d858a4e193a6c1c52d0c9d36063a987b89aff0e9c6bec1eb064535ee3e88a549af316142c38a2c9aef11a45154d758a42122a6b9c5130a8135c634e8a970e662ad2154c1ed07460b9c13682a897bf028c04f8654914f264c5ef444f922225544c889d714a607bc1b08d688017113c00588a69adf0c0c3e54473888a11ca154c735055135b643688629ad706a4423887e9ad30c0c3e58327196a19f433f80d5019a0e9c41c88531acf177c6b2c44d0ab1358e1ae836113a135861b0834b1399357e1d0894e9abb295c5258d5b8c0e28ea6acc5150a3e12ea6abc9f70e6227ca6aac36b008e093a6a9ca6d0dce27926a8c2db05be077a114c2290da9353e4038a7e9a9b34243924d4b812e146c396894b0515352637a86ca9a8f010c01f857c9a8b147c2474c058d0230126a0cd411a8729ec3988a6c9a8329ec69d8a6c9a7f2354398869a9a7b238c4668d3b8cf61a6a600c0930c7d18f653689e514ea30044fe46398c7a025431c4d3981220234320496b8f361e9c392459192d6164269bc1950215015605280549a6b34d44e6834f136134d61b2834d136534ce4de80e713dd25ae4b58a3d0b2e26fa698ca0512e70eac3f4496f85561c9a4b5c58f0b5226ea4b3c8f30b1e007a2c8ca5f148a16444e3496380e2053a4afc04300821b524adc679041a159e3e586bf0ace0cd20fdc1db03f5255e0f78aee92a727cc1bb89c0929f0c0c1ac8c5292971c94158872c83f70ab40fd494786120d3455f494383da2ba249fc587186d007e487801e9277241c4a3493591fe250a495c92b127d23ce48b893a91d7249c49a48e7925e239a471c92311c5238648588e091bf23dc46f48d9923e2362466c91b1199232e47d88ca918f240c46348b5922622d204cc8f3013122be47888ae807b00ac01e403391d200ca452c02111490156015805480a300ac02840538056014a025c09d0095012604e8048809b0274026404b806a012a024c0350091013601a804c813323ac04c4017802e026200ac0150131004e0098098803f254c00f49479296007a4a1c943003d24fe4b7801e9277256c00f493592d6007a473c973003d238e4b3801e91c3253c00f48df9276007a46cc963003d23364af801e919724fc00f48c7928e007a45ac957003d22be49a801e811f023c00f408d811a007a021c043003d0106020801e807b00f400f40338066007a452c8e7003d0246048801e807f00fc00f4063914a018a005c8a5001502164638084908b231c422485991b22162423c8d9108d210646c884091372364457488f91b2226a428c8d910a11a2e46f868a907f237c41f488391be220a436c8df10d9213e46f884e911b238c45a488191c6223a433c8e311012196470888c8d17232c345485d919a1a2a042c86701092166432808480c72174031485790ae018a423c85900c5002e423800a908b211400548419082002a41fc83f00152fa61ab8be897931d7c5e44cd38b26334a65cc6db19712e5600b8b949727005c5c94acd80722b32665c0431995328600b8ca0998319e46604b8981522e225a2c681168933ce1bf8cf29993010c6644ced86fe33b2630c6dd18c1311e4098c46973720ac5cd40f1806e03c2175c0a105d50ba605082e88353027c0d441ad813e06b20d5c09f035507ce01381f281e700dc07940ef806e03ba10bc039042d085601c8214843300e410c4471807611c223ac03b08e911ce01d8472889f00a4227404b8046012a024c023009114c605185308a5f028c297404d8046013265dc0ab197531ae2db8c6a96d71bb45b54c2f902630ba5cbc031172d308e37d8c22971f00c45c7448f8086123a245c04309151236021848c88b300c422c4055807a01522a0c0ab0a81036601680d885ff02a417f41bf814e06fa0e2c0a70389014601e805080a700f402941c1814e070256ec04315b9041e01f8106821300fc0844233808208ca117c041045d042e01f810a88af00c422b40db805a036a100c02f0401070e05381c2846b010411a4231808208c222dc03108b51176018845c83ff00bc0ff41fd805e07f20fdc02f03f533760538cdc99e300b467848ad89da22b21e9c03107a534be2d7857897d3165c07383370666080c3e48be90da534b60d3835b081134ae0bb860100e60f5a694c4890da9349e339866d037a171a692c1bb0841348e26987249a4306dc2104d1f8a4614543e04d1d8f76) (q (ReplayFast.packedGroup 6 0x27c32b42438b06166c7298a82800b1d7c3038603060600141d48e59071a0e3c53e89c7148a09a409980ff0baa176c2c087f70bea10dc28c872709b10016305860d060600144e389391bc237dc1d08dd8800b181c305860d0606395c1d08359080e10241c6838f05ca0b9c3268de1026e21dc4498859196a00ec00280350072254412182750936301471b4e579cae396e6fb896d105225226fbc3611bed39661b08dc29caf29f472ac8291445394e2bd80ff138d0eb61d687e905360e32286c8bf0a1a126a728c73d1285393e27585409c9b0e940d384089c97111c24e4e498f9e29320bfc17f016604da723c6790dba1a7a722c0151195390e00a88ea970b2e1447e4d838bca360a2b8c5710ad602dc0774e41815e152c2b64d6b956a35ac54b4e3f85f61f0a71ec76114e138ee29586549ad7182c6ea88bf0bca35ac32a4e398e3209d2586c02500462c3408c4e37929a37d44b04e3581fe04b2719ccb51afe38c60f18aa89c57255c39f431f863e38ac717ce1314c538b63e78a6c9c570c7c7098e2986060eac3f4838d100a1cbc38b82690ebe1c9c52e471b8e3609d2713c5b71b1138962df86f90fc1388e3e78a589c431c243f04b398c1e2ce270fc50d0ad538763078b669c371f3c4ed4e198e7a1cec5544e178f9e287270ac7cf1381384e2f08bca9bab182c6ea4ac990be2b2454b4e1181a20472065c59b10be2a5c6d58e070ab61564226844510a6032c5f54e0f88961262706c6f516a9380e2258e070ab1375e2cd885f152e36ac6eb8e070ab5375e06880c91593214c2208bea889f19fc33e8bea863f113c18f8ac914c136be3b08a5c9593298c4ec8daf14360e841ac8dbb159136be3e687d114b207bc4ca891512b20c0c52f83611b760ea419380cd01a626fc40388050c06143c6eb8a3d1b5e27c46b681830665375e28785430c221f2c33f867d1bad36be1f1836f132e245c07f85810682117c1f082031bda330452d431f889e0c7c4f18a811b5e380c4e44e0b9b562ebc703c5450a8e2faa701ce0714fa380c069835f06060c9a704c85f152e218c41f88531b561102703c0d306be26a44b6830310bb21741934dff83ba0a2a6fdc83f02fe21d409b4daf93c636bc1b08a7d068e27ec1ac8a25135637fc59d8a469b5f278c6fd8a7d1b5e38165128e019abe38026d7c9e31bf629f46d78e0383de38063e78a6a9b5f32d44f18dfb14fa0df449489a912da0c0c3e78a6b1c022cec52385b70fc236bc3e585990cf228dc37c8a729bff0df42db8dff0fc138064f18dfb14fa0ea41be89ab125226a44b683030a8615142a38a470b6e1f846ff89fb0662201c4028cff040a182c6eb4dff87c603fc2bd857d068218ac36383e1002a08c26fdc9a912da37ec5128dfd90ba2f526fdc9a9080a25b46fbc85d1bed0c7e18f844e8aa70354066885310ae20e442782070096092a18fc31f0aa537e61d08d2c9bd7150c524455393ca154c3e68a7e8aa70d844d68971125a378c3e88a6c863f1f342a98deb13c235843e8831f100d37d607f8b64863f276c1b189b10b36180c30389d501fe16042bd845f0b6a274c372844b092a19242ac855f0f8a0c7c5754def8c0e30ca6f5c55306861f341a3836106b20d7c51189f9138e37ac4034ded9b9e08ac2c0862b1b7d2d962da8b649bd7269c49386030c0e29141f083e301fe160456e88050682373c53882310ec200540ee8a7709a61cb26e7c22b091236fa6b4c44b0ab9154e3e68dcf080a35a46f785531bea37b46f58df78606166c19380d3019a35fc6e18b01100a201c306860b1bee374442f8a97109621e444b885310e636ac0d481370cae0e5429681d100960bac1224df7858a0b241658245072a091c09b86eb10ea213c0254df586062c043738ddb1bc600d401c824a9bb70274050824e8aa737bc18185530b062a0c2c285990b3a28d44e38807100a180c306860b0af603fc4fc8ddb15d9154e6f788051676154a6f9c1330ba9376e52289a512d2033406989c71ada16d46ed4df188961ba42ac87c515d5154e522875f0606154c1934dc5858a0b2c12345539b8a26944b489251b5e1f142a9869f0dae1ba436e8a3516aa29c26f7c1ef1b8a37b46f5885c9ba3166c6e84deb8fa2257242ec59b100e182c30688051b86078c01383031bd607ac0f181ef004e0c0c2ef8dab1b3e216c54b87cb0ed21db4164885d08560e34190855c9bdb1f444cc4deb9bc2375c2a28de98ab210ac3e54dd7908220fc43b8863026e37a26e2c7d114d135a6181897912f623e447d893d13c21f442cd89db1b8a0c9c6b480d30f8a150c2a989b113aa1a7c36b86d90dca27744e985b509023524368857916ee1dfc31780151b7d37162cd87d113b624f447c89790606371440288070c0618343058dd70bba36ac2ea8a97026637a616483949baf07a46e183031bc2379c1908dd69bcf156c2af8d9b089a214a6f2c7ff0baa377e1cf8dde9ba7217c54b88531b5611342af4dd190be218c54b88531b5611046f0883e9b9f1f346e88dcf144626144a489051ba6378e2cd830303de1b9c6d28d689bc3151c066855a8883151422085589bbf04cc1c74dcf874232d46e888050742201c305860d060607bc3e8895d1332373a6eec303064a03344b489a51adb0ccc6808d6d01e1376e6c489f89bb325d449c8dd7871e2bfc1c64dd5917e) (ReplayFast.packedGroup 6 0x1c9c4714f5d8f2202627adc5b11eb32d2445a4f5783e20ec41914f55854a2ada7a9cab51ea32a5c7a7cd0110093d3614387269e970034007801111693d2659e88428227066406e802d0056160c089812911ed3d1e34887e69e8b0d0c47888e90022003c010800d06f2237c76d80d310a60c9c0f48d9b0f961a542ae4f439b7207bc7a0c557064d3cfe3738c849e7b15dc33a4f3b8ee63832348c7cb0d22156279cc3270d32157a79bc91f1c1a12043cc84b6834714bc0d18656990b07bc6424f23805600bc7914f358a7e12f2799c6e71e6307bc34e4f2f8c4e2b52796cf11003d3cae4038b3d15fd3ca606e8f278332049a792c19908113c8e17e82669e4330d44874f1f8f061e0404c4f1d8d961b443bf822e9e3719f433f88389e33151c2a28aa69e2f0f944974f158022003c00686f30e1623645d388ca9e2708341234f11805a00ac71a4f0f8e7a19f433f8aa89e1b150c2c58c309e171d143924bb38b0a2eca784c63111693c1e28e85da9e0b37840f881e91e070354780c44d088a2aa277fc5850a8630c277ec02d005606c407d81269df7063c1fc4ef98c5a22d277bc189037d3bd60c581c28e9b07c4642474b8e9a1d2c03a4ef3841a1a0c19a80eb107d3bc6038806f0eb933362348ccc9ddf1c2425e4eed88da11bc54c4eeb828a1762774c5430b163a12773c53f09753b96219848e858f14fc33b4273858e07441394ee38f8e0c8a770c18b037d3b7e4cb8015002623ca76ec5d50bb605dc2778074954f07a45534edb87761cf43f44ed98cfe0c143e54ed7831a041a76ac54908c215ba769c22506ea098a768c0c7060e0c92767c35f12ad3b3600a8017007d3b2e0de81309d930c0c7354ec786c236ea762c7730d993b0e2a48bea8b2b16ac2ca8a44932716845c349138be2264c4894ec18146027424e89889227244c6634ebf8a7a19da75ec43308ad3aee17d87be973718645cd42eb85d6091a75cc86b10f603cc0d681169d6f0e3413ac1cb052e09d275ac1cf03e53ace06981189c570eac5e587e90bd217ac6bf885b11a238ac758c3030e2d3abe3e789988e2f0e3438b88049d5b17745e54eab8b12398a754c35b17513a9e2f889129d4b10dc28c848a9d471a2441f4ea18c4a18846df4e9f8e5e36e274ec03500722574125c1ef04953a6e05380ab0d8a19ca74ccddb03de266274bc4470929196674b80a70156196433b4e93837a16c46264b9b973617c474985d5036a053c0608b489d2f029c05586749d2b00ec01b856e9d2717c430c86709d230c0c6bf8dc3064e3a3e55888529d1b16c46c445718b2615c2745c36106b2288a744cd5f14993a1e0698c3e9d0b034c2ae4e838d761f142b54e818bce0ebc3f54e7f99a2360c4294e7d854a1fa273dc7390fd10d961b281a708190ce62cd8309066635b42a380af01660ce42ad4e798b6a362273bc685040e1af26f1c0031c5e378a73ac7cf14fd378e0018a810f9a378a739c469092939c642788569bc7000c4f289ad12e224b45318a7f06c239c46f18a6c9ce3000c737c7d1150139b6343883e9c7311847344e05834a0584328431f815e03c2001c31f000638144ec882f1436357c71141d583aa38e2702ce131c0939ae1af8ba89cd315242b54e6787562f2c68287e90bca1cf44294e65825a04bc0b681c29c0b000c70287cd13c53816001831f0f9a20bc7024e638a8615aa730c6f916a9397e45584709cbb381c3e54e5b8b662a7a72ac51909b138a672a85d08007000c7148e130005396653b867b14d1395e0238498800b1d9c0024e5583221762729c1a91bfb216443f4df78caa1384328450d8dd6011c2864ddd845a1b526ecc8291429375e1068b4290bb0c0c42e400583de1b9c6b840038006298452f8807000a0c7a67dc6ef16a900164ec8361132a256472c8805167a2bfc1d08004960719fc33e84e915512bfe1818325071e0e34066818115fd00164148a1a8007000c4aa899113ae37645294003863e0014001880690bb0ea467d40038bba0c0c301860d0c16000c4bc88f9127a1754099880506730e541c78299059236ac54b40038672000a323c4e915690ce61af86470c96034c42e809d0239000e3258003067202844d289a906c2103441489848007191c32486070c0617745818003013a25d44c680ff0af616042da845f13121bac24d4b038606271c52280ff0baa15ec0998cf10b6a01545818c3b14452c0e07f836f083a049a001c5df0bc6183418183611b522c0c42988711bb2000c09b838f0742396a002c31f000a201c181860d0c16181c6eb897911f224f44f089cd0b3635844028de11ada2d0c68080d3175e2a5c19381c91c0d375e6eb83390146027c4d2859b0cad0ce6303860b0c1a0ce453e89f9068e20146ee83a11ca90ce61818dd9006e00e419c89409bb30d846fe8df6800b0c7c0028dd9100d38de0f183269bb30c0c6eb89e313c20d8c0698325074238da5e9c30307522f4a6ebc59d0c9a217642e8a7d1bf2395242ec0d306be182c30683031bae01fc42e4dd781a616741af83031b522c0c19381e31bae00dc01a8118800b0c7c00289e313c237644034e37905227426ecc59b127a23e44bc83030c1a182c402882913a2358c1d08de117aa370c1c681cb052e0b2456447f79096012424d4005800a201a121c2690e4d0016301831f04862014002864d8146)))) (q (q (ReplayFast.packedGroup 6 0x44007800d0dca3e8e79a88e08d1f23fc18085430d1e1f2a79ac03100561c3479a4695908e22f42f6468f83d207c42c482370a86386447888e9006200ac008800f0042003434a86790cfa1a3c2ae891f01aa03345f58839109a214c0248f69093a238437e8f349f4300b4015800d025a04c40c3810a9c3323fc180805f120e0d14008800f001a38647cc892a9c331f4448d88ff0602034c02f8907068a0044007800d1c3223ac7d08917064e07bc47d85a3021a0e0c015802f06660cc406e80e70406007c131825d0dae0b8c2068111116a18645a485810b5a117c707890a9e933d244034fa18022003c0068e1911d623fc02f810d07060c044838345005600bc2d481a70662103410182e304ba232c11e8f9f81a604727ccc3b51751386602f8907001a003c00887cd12560ed447f8301068a2ea264dc5a11935017e008800f001a017c4938e191f113dce2d7857a9c33386448d805f1ee5386602f892711fe3e6447b837d1f3a242c70c8f4511f53e1e2de8f869c33112c18088f111d200841a381ef0dd22bac61f8db90cfe19f406a80cd1c313e761be85bf1f3720bc7104f9991fe017c4938d3d11f60dec7a2c70b1e4534f606981ef15d9227e48d8011001e003449180cf8e6234f202fc8ff0022003c006805f11960d2c18080cf157e236219cc1eb1569033e01788ff1e1224bc19c8011001e003402f88cb019e246c018889f12563d1437686b29ea70e7c7a5c5dd0fd53d16180834b1e7a23c447480210e5e1f9c3f485e90bd60eec42987431246201468088a38ece217a44fc011001e00344658f1f019f0e2406788a3113e07bc373834b06021014193832302be0efc14f82a7049e36e42258f439096034c02548a383de1b9c1a5830111d20084193832311463d0c79948a382be101447888e900420a9c1df88a310b6139c34f8f438cfe19f455840cf83de0d2c180832701a6033a79ec3330306201a72ec4e50fcd033e0f786e7019e0d2c18087e7064e397448b859b1b461a4272ec8f7037a20cc6d18f3d0d21033e1a581ef06021b9c19187e51e85017e02f8e5d1e9623fc02f8e5d019e3d141a585dd046e0c044788011001e008400685e90bd622d47a988df1752034c1dd832710ae220c0f981c906613d4e19c802d005600341bc81bd0b62049c0858d371ef53d161a585831ea6242c180802d00563b6c2f485eb1e8a3e6c47b81bd1f21033e7a9890b06960c04008800f001a3e3446f85ab019e0bf47cc891b1db63e6e47888e9004217a406983270896214c0f48d9b0ab93e661a58301005600bc3818b5104c13e5e07183329f2b112427084949f1b0de47654f5386960c040158011001e003401782fd0e1a3c8c13083790406237c19a80e7003e3cdc7a5c5e1122d3cde018802b0a7e16b425e4e5d80be3c2449788ff006200ac008800f001a00bc17e8f37122e3974470870d0a7e098466a84b705be1b2411a4f378022003c0068f370b4a16a447088f70e1a3e3279bc34b060223c447480210fd61f9c6828cff1baa0eec39782cd12361cec7a94e5d86960c042cf87eb0fce1cbc166891b1e721b947a383211b450b36018802f0e061aca02fc23711fe0d2c180833907123c2449784050022003c006892b078a397446f88290b46034c7a58f370bba17c448b8ba90ab6157c1938cff1baa0a8c166889f116e0efc02f815b0cae124e08e84930a5d3cde06985a311e223a4008800f004200343ff87d10e5e1d1448d89230cf61f2c2a1801f1e6e2f043a6869d17f60c940f48e071b3621347ca88529e6f00c40158011001e003436b86e50db23cdc47042cd91e223a40108d9b10be07240e58cf71a020b327cac04d02b604727c9c0d30b4623c40108c4b0aba058c2728f8b877e211c4504f6f8d2a1f2a78fc7d1123539761bc83390056003c01782fd1e46097437b83db04690ce647f8f09125e00b40158011001e003448183091e3e3e2c4758e5d069623dc19c8917037a3dbc47d83791f2331e40934f6f801a003c008892b0fa2246c72e88f7125e23ac1a58339122e06f4415830911e223a401086e703de3cf419383330662368c06e82050f963dbc33e890b1d22112c6f88f8f89d21a8a79ec031005a00ac008800f001a160c2c4859f0252007c470853f1e7a12d27c6c3791e450ce647888e900422cec67f8805167a0ce272ec011001e0034475892b125e1f4448d80d306ae0c2447888e900420c9c4038805167a0ccc19881c90306340406f8a97089e39727c5c00d001e004478f8f898f9a24aa7c3c37d1d953e16008800f001a16bc2de85b9121e237c4858f8188963ba278fc9031e1223fc78f892f1f020eac47888e917963e0e4028807167a217457f4ecb805a00ac7654f81805a00ac1a18349069623dc4938f7d8b7a3b2a78fc9031c26245a784c011001e003478f83e707d23c2404c4f1f9e3e3df27bfc0ed0ad93df6007800d002220441ef8823102e240c48b8e1312553dee0a585d49ef3013408c4f77829622d278fc3e91e3d3dd63e8892a9ee71f3c4934f2181ba03fc7904f7186c62ea27b7c02d005606f42dd81289edb162460e4f6b902a20427b4c4df09c2309a294c8f7122e23c4474802d005600840cc81ab025221e443d85bb10be2ad4294890a9ecf3d94204815d02b230727b2c16302be30727b1c5b50af53d860f48e069ebf) (q (ReplayFast.packedGroup 6 0xc342a387ca97b7069c61c86570a0a14ba47fc44b17821f142ae489b83322f6a0f3c4450ab1044e2ee866c80bf044c48781e7122e017c59d892e8d1f0c041a28b5080bf017c0f3868f08ea386447b802d00563e8409487df024d11d603584748d1f1a3c47f81e71c3223dc180805f120e0d14035802d00560ccc06e847502511a3e47f8113121e079c48b8011001e0034475805f120e0d1470c88f70602226c11b8381198a1a3c02f890711fe0d141808113121e079c48b8bed16063d5447888e9004237446bec205066133162a1858f005a00ac3028cc51e5230d25f6c3b11af9226e08981e70b8223fc48789170022003c00688eb0b1e017c4838345060223ec5f68cf70662101c109889a97db23ec02f890711fe0d141808113121e079c48b8011001e0034475858f160617047aa8333066203ac63c8bed03920844191889b923e0ed4495889b0c06324a44dc5430ad6117c44d4bed8a86163c47888e900423744302856b1dda11ac5f6821698f30ec4191829d853a101a44dc917006200ac008800f001a1bf425b85270c9e178449588b5192618cc3188c790132219e11186d28177033405d44758312070a11fc3b3034a1022089c05f120e23fc089890307421fc40cc886682270044007800d047e3ddc02f890711fe0d141808e1911ee079c11f80fd0022003c006889b0b6e160c48b8b030b6a242c0bc8561005a00ac0cb818906660cc40938381046e22d42ea85dd1bc2044c1d884749137017c70c88f703ce08fc07e806b005600b40948ef50af521462ee8baa847f017c48388ff047e24bc0f3806b0386386447b8301068a00b4015833301ba04a402f890711fe079c48b85611c320d1467f8805167a226c4284e4b8dee1b3244dc05f120e23fc1a283011a02079c48b8e1911e223a40108d6d152e03346d583b1064921462b0830111e223a42c184979bc233fc4028b3d1ad908fe008800f001a3be47ba805f03ce01ac0e18f951c96017c48383b30762386447b81e7122e23fc180834511e200b401580210faa166c24b83330662037411f8129024e16d41c0890b046e160422f87d11236112c24a84990a5a39c402444978faa15840f389171c3223dc47f830100be241c1a288f1005a00ac010859b06660cc420680dd033e04a409385b50702242c11b8475000e151c0668de10aba0c9c2ef844b10ae220c0f9447591e223a401080f110d621bc6d58ab510a2226c2968d99088e11040248beb092e084428584749f2b017c0f3806b0386219a701c50b0d75219e2b081e7122e386447f830100be241c1a288f100420ccc19183250812101c089829d015e067c6d5886b01e1044e0f3891700be241c47f83450812067c20385611c3223dc18088e9005a00ac01080dd022604a409385b70b6a0e0448582371bc203c443583230662219c14e81c91c0607ca7bac05f03ce245c4838011001e00347aec92b1eb717845d54f2586020d141994c798f1e3d720f3c05f120e23fc180834518f2079a725c7cd124d079e70c88f7001a004400781e71eb6007a6fec2870e5921f6170840083cf0044007800d1c3223dc0f385bd10fa24ac70c88f711fe017c48383b5068a00b40158fa11e4a04a243ec7cd03cd1a3e104833086730ed420341e791fe15843228e1911ee0c0402f8907068a0044007800d11d61a3c2dd890b1bfa24bc7258b031eaa079c67b840d035621ec43e884f06713d5618083451e3f03b419941e780be241c47f834506020044007800d11d616242b08e1911ee1a3c2dd8dfd125e392c581890b0a8623c447481e7109a2a5c232856b0ade141407584950936112c223843d0092246c7188323076a3dd2718c8f111d200846e0c1eb1c61079e02f890711fe0d141808011001e003447585890ac2386447b868f0b7637f44978e4b1606242c2a188f111d2008419c884b109e217c232856b0ade14140758495088e10f442b8beb0762079c1914b038766370219cc5890a8623c4008800f0042003419c83b5076224ac55a84470aba03341908b031e3d392e48580110dae1b7c48f877b0d96122c3138461903e204219cc589064a0c8c06688f111d2008419c8beb03c6079c0248e4a867323c4010843d08c2309c24a849909c20ce4024423f85c6080c015802f0dae08fc13088fa9bfb386447b868f0b76242c008800f001a23ac2c4854311fe1914180805f120e0d1447888e906663d9c0768fa51eaa102420381ab19ee37f27aac8ff0a86162402f8907068a3e94006800f00223d9c180833301da3d5449580eb11e223a401083b11f2a2a5c55a84470aba0c843e8891b0dca113c5754fa58c1e11942b54f9580be241c1d8800d001e004447f83450b123d9c180833301da3d5449580eb0662386447888e9004233dc680820f081a20240d5856910f221ec3e88839156a246c22086e51f293d5602f890711fe0c041a288f111d200841da880515422eac1918b3d1a0217a47aa4e4b956a3da472547f1868a1fc27d0c8ff0602017c483834518f11a3e008800f001a23fc70c88f70602017c4838345005a00ac347891b0fa224ac1da8fa118f204a27d0c05f120e23fc1a28f248d1f017c70c88f70ac23e841c08011001e00344758fa50b1223fc180805f120e0d143478323064e0ec41d980cd16063cd4225890a960723c44748021184e1a8c581869e9f4b) (ReplayFast.packedGroup 6 0x3c54475840b080a017c44f8f1111be3c244978f19122e1584008800f001a3ae406e8f589e3301b448d844b11e223a401080d311fe157c2ae84e90bc61f1478c8aea9f0f034c64d489f9e8a1b5c78a889e9d7301b448d844b0bae017c19688f10042034c47f855f0aba045c27487c50a8e08c40ae8aeb1d7207c455a489f80da246c485844b0022003c006840b00be01ac1ec83e107c60f940a78099125e201c301889f125622d42ea85f11eba172244fc06d0022003c006889f165a22d278acf45121601b448d844b1e2930fe0f78c3f0f8e2baa7a2c90b081601b448d8011001e00347d88927105e1f842258f45122e3e1c2d78fb391be2cc44874f4580da246c205844b001a003c00887cd12563d1446585d70bc21564036891b001e003400887c90a863a1c00f8f7511ed3ec62058fb11e4623ea7d8c90b0bae01b448d86e5089601b448d81ef0022003c0068db90d3e391c397867b123e238c3b98db50d9a117c1018495048e3ebe29382e30f793eb621f867d0d3d38864748021060e110618288388817102c4818907001e003400883a108823884475806d1236175c015802f1d8e23ec133847585c6101a205c441006200ac008800f001a11d400f840b11c22d0429b847d096d2d0602f83ed1f59102e2208011001e003471088eb120e175c036891b00be00ac01786e508963a3c47d8263044a099c46c82e30cf22f0457581e903e23e840698321081623da23ac00f001a004401784411c4223ac036891b120e175c02f802b0a8611d448586e51d1e23ec131822511b211a45a044758022003c0068e2111d6150c220805f08ea117c2b78b4101ba247c1a0822d08fe0fb404c44758ac2017c018802d005612dc25c853f0a6e171423a812701f63eb61f58098968301b448d805f0ade330406e8b409f5314e43dc4f43834e045a45fc8bf0a6111062eb8011001e003436b806d1236241c47480211e8623ec38686f71216236422586790d362bac15281e91f42033406980d51f52138c2748441093a20e47d5c84b00913ea647888e900422ad4429884d1f4f20e4024846309313e8647888e9004215742af87c91b3613a47c4cb0310a53d0e36b806d123623c44748011001e008400681ef1d1e238437a88d918c2391c22684451f0a0c1c1828839107e154c19583b10766215a2a9c06d1236111422681ef11e223a401080d31e86154c150824e9f0b01b448d81ef11e223a4010832717da034c2a94e8f80da246c0f788f111d200842258aeb1be236e43e287c70cfe19f4274855d16062fb47474e219f12245c4168f89122e0044007800d1f0a23842dc8e209f0b3e2448b806d12363e14036891b08963c543f04f8d8bc2330a7c4c00f001a00447c48f5b120d3dd602f85b71e213d7602f83d91206245c7ae8de29ebf112c63fc5e1184d175e1a18c7f124e017c035802d005600bc2eb890706b20d6c47d88f70e16098c19f8127025a06242de81c28baf003c006801118fe249c036891b00be01ac1ec83e107c6240c0a780990f9a24ac1d58bcb17ea17742f088e3122e175c45a4ed389a61ddc3924e198df63b4a63fce1918fe245c1b188f706860d8447d8f5d80be3bf40358011001e00341f283d907c224bc0a780991676201400f88b501fe2cb41a08923044a1d8446c4f378a861f2a718c5e10fd531fe3ea83430022003c0068e3111b20d7463f893a9e4f03fc2d8857c8817017c016802b067e3c9c2054e318686017c015802f1c62241c1b388fb0dee08941314e3186860d8447d86f71e4538ae2a1856e9c330d744834c7f98fe0d8c46f4c7f80be00ac7498ecb0b7631fa294c5bb1d950b362e885230e4908c60be880680db0044007800d0f9e23ac3e8892b00be23c40188021005e3dd446c8e3100da243c2a185891c32241c1da8f8d0d660b3436b87011196242c2348bb70ade060c06e8e2b04620d041c3840708123d9c08682e705ca14a40d5849510f6111c55a42318022003400788d9040608c416f86bf05ae1a047af4e2b8022003c0068e19120e1f447ae4e198022003c0068e19119638c43e8892b00be23c401083e507b224bc715890280db01b4718c011001e00343e788eb06ba0d8449d8e1911f501b6008800f001a38c448b806d116938c6008800f001a38c449d87d11256017c7098ef987b2231a036c011001e0034718893b1c32232c77c87d11256017c018802b00da00bc4198e930c32237c0698fa10d663cdc397874312161f9c5c385dd03321744339853909b13e86007800d002200ac02f8e9311be034c4198e1911963be47ba86a50e02242c023811901ba16042468521012e14e411887bf082a0d02718cef90022003400787d11256017c018802f076a3e3435982cd0e02232c4858aa1175613a42f585e1122e22d47ca88df01a639ac768832b0f9238c421e855c9f2b03fc2d88b489f1b003400780110fa224ac7bbc72f15413be6008800f001a1f3c77c88ea9eeb0044007800d0fa224ac018802f0dda1acc3978f751542241a7bac00f001a00443e8892b005e00c437686b30e5e017c1ec897312053ca616e82309df3167c2cd88e1122e1c0479b4ef5860e1f2a63fc90b005a00ac48785c70b82150c23481bd18fe15ba70cc05f06da1c0c79149678b060044007800d121e259c2cb8f8d11ed074e0e981c906450b0e1618406998b))) (q (ReplayFast.packedGroup 6 0x1cfa6a3c6931dc534e62c289029a1325dc00a80170026237a672c30116bd336e18083450661240e0d285e30ca1205640a8902998f1094734400d801a3b7261fc00d1d4130a60068ecc8e9700343a54b99801a373a5a3c00d1b7d2d060068dec811f00340474b13801a34e255dc00d1a990236006808c807f003401f4091801a0242020c00d00812a9e0068d4680870034021495f801a257a3aac00d0ea9259e0068cc6924f00346844923801a2e6248fc00d168d246e0068b12922f003455d4075801a01d2278c00d09e11d3e006874e921f150c485c3010f95241e06981a700563a9c08e8e0b109a0132481c0ab014e30a247dcf05183923de156828a913f0d2c63341d1872a074410b4247889a1114553406b95fa11b4261843080bf19e4035805f0aaa091a32fc53f0dea12da2ebc56f0a1615b202fcae91286017a123cd87152e091c1508ab48aab082c6e286bc881703942b6817d022d01b62b6889b022d01ae0f6805f83ca2aa2018c5430aba07bc0158445064e0cac3e383071eca1a7441f82a710ad00be069836306560784672402d86020c0c49a83ef118d00ae0f48305064d00860698528802316e47cd400f8e161f82006c0210b060044007800d005e0d0c0158927005a23dc035840b11c2245c765890706b23cd447d402d805a162c487402d8056249c1a185830022003c0068f7511be01ac205835f06b6238448b88fb19b624ea015c3430b06017c016802b0022003c006835d06c20d8c49d88fb11ee38d44b3402f8042160c02f8031005a00ac008800f001a00bc475859f0b46166c2c488e111ee245c00f80ff025201b448f84810afe197c25a406d80da246c008800f001a00bc47580210b4623dc02f85830b12007c7888373119607bc015859b122e3a4c48389030aaa391a017c0210b06017c008800f001a102c48b802f11f60dd40358fa28817017c008800f001a16742c288f7003e0ddc7ba402f8042160c008800f001a00bc41687e100d61c24470406b8b06017c008800f001a16842c38f2d11ed00be02f8011001e00341bb837111be241c069890a804301b448d805f0022003c00685d700d600bc47b837706e60dbc47588cb120e07bc373840b124619ec799873500da246c34f80211b46035444f87ca88170034008800f00da246c02f806b005e23dc1b988cb03de0dbc483837711d62f54463840b123e0cec5a087870daa146461f4de78f123d3261fc7250e5e2a843a2892a91e31cf4474c3b70fd11e960c681088da71e6433945538dee2d62017c06d123601ac2eb805f0022003c00680d3005e24ec1b8836d11d6232c37381ef064e0cac3e387c906061a742ad82a70fca3e4a017c0d300da246c2eb8ea7005d14a63748c3e805f034c036891b0bae00bc0f7802180da246c4788021064e0cac3e483b30aba1134294402f8816247c03585d700be0044007800d11f60dd447588fb01a601b448d88f1006200ac008800f004200347108327160607a4017844d0896111455a88e11d72213437e801f009a120408e84b9034e16b448b402f80be0894036891b006200ac008800f001a00bc2ae8fa10f8a150c34d8bc1003e1b5c470848104c212dc3d286d2881701ac2eb806d1236017c008800f001a102c4838553046e0dcc46f80d31d4e3884193800d0022003c02f806b0aa6102c483837511d60dcc46f806d1236175c11b80d31d4e38845818f990db219e447888e9004207a46f38ef91f421a6a77cc06d123623c4010844d08962ad4423884d117a013408e81a70bd93886069806d123623c401087c90aba113422584451c42212c429804d0342047275cc8f111d200844298ab5107221340708f789d4f0ec40f8832a9d1f18bc2bd4e57891a1602230c61d08c12cce17381ed048d08f608d823d081924be36e84690896395a485c06d123607bc008800f001a1f34599892a8aa7017c008800f001a232c205890700d6175c2a9892706ee242a2a9c06d12360044007800d119607bc36e840b120e19e42eb8f331c8e3a3c48184e7088a154c7108f849217237c069890380da246c0f78c611c8e0cac19382a70766227e036891b11e200842738529888a3884429440b880a0044007800d00d6017c1b888eb06de237c036891b06da232c0f786790bae3ccc205852901a60c9c19587c906063e4a294c00d0022003c2eb806b00be0db4465806d0a52246a205c2a70133034c195406b80d6102c04c870d1e450266008800f001a0264465452992ae3be204cc40b00be0044007800d1df20264036891b0bae255a04cc40b0bae01b448d8011001e003449580990a52237c44f890306063c8c74388ca913f3d64205409988163c24497806b00be02641ec89030e1a378a04cc40b0a52017c1f18011001a003c46f806d1236102c03585d700be02642d6890f0a86034c1ec855d12060c0c7b783268133102c0358b211056017c1f080990a6a3a9c336452980d6102c78485291eba102a035c40b00be00b40158011001e00344858f450dae3c54475889f121e01ac48b85c11e3223dc09680dd1bde3c5a035c06d1236242c2258011001e003478a88eb113e243c61385dd0816017c016802b1d7206f40938f210c0622d402f8efd00d600347ac8fb1829e17527acc3d900bd3ae6036891b1216112c008800f001a3ecc44fc90b1e8a1b5c008800f001a) (q (ReplayFast.packedGroup 6 0x26c4778f4511fe157c2ae85e30f8a201c59e8aeb0c1a0a946e94f458896066c4cb8c6f1266029c052809b11de0314093837312f607bc066869f1f5a19fc4038b3d107e18344314c23934e31bc402875f181610144008c230dee25ec1b38d9183de3712594c9a718ba263c78b898b0b06066c4cb8c6f100a1d7c19684051002069c1b48c230dee25ec023811d023602bc7948e3b1652364271dc60b1c753ca60cd8cff132d3646499809b1b213c5e402875f1c1931767a2819b0ac220143af84051002308c37a85c098472ee41c24c0b8dae1b9c7e04a8f8dae1a340338a8f134e308c4cf86dd12f60dd46058c5998ba07fa611ca8f134e308c62c897b0dd2262a547c6d70dce1b64372897b133e2a3c4c54f158cf21af274dc6f3191937be2c28dee992f19e436e8ad898df02244008087080a1002631c20d19b5317605480a504ce07641324c438152029403387db1883099c13281d903fd2eee21b848c9773066c05580a90f821ef43a2883496d717845974ab383921a72557c7cd135520560ae84088d1f2acc17445d7876a0c04192419b902a1774347898703362abc2de85bb0bae26bc2d880ab10662c8469348158bae26bc3478987102a26ac41980ab015232ca347c8151356066c55785830b6216ec4c7898b0a8624bc582868e925f0ee445fc5eb0fd51a3e0cd8aaf0b62263c2c185430bae26bc40a89ab125e269c59c868f021a1914499809b11de22fc5b58847156a217c43f8c63035620144cf82c5081a0d9c1a8897b177225fa5b5c3b71266026c59c87e910be1cf439c899b134620145b5876d133d22fe0cd8aaf0b76262c2d8898f0b06175c4d7892f134e1a3c40a89ab021a191404d88ef109621e445b885303562ed41b3835112f601244bf88bf133e2ee637b8f6e917f1b7c23488bf09352ed61db87e90542103a582c5e9088e1562557c5d71e2e26ba347c5d7135e1a3c403492f814e066c2de85d7135e2ed40558f148d8b029c0528065026204bc05e80d88d1f175c4d7819b0112021c0458611131e1b1445385b11f7d175e40f85d68cb70d4419b46598d1e1b322ebcaaf1d36066c32c85bb1316150c2c185d70cb6325c4cf465b8bae066c32c85bb1316196c4974aaf902a26ac05580a70bba3de4339492f815202ac3df872f19721a944cd465b833619642dd898b1d3611a42eb86d70ebe31bc35d45d79d36066c32c85bd134e16ec4c580ab01521f043af877b18de267c23486df0d75073605580a90ef631720cdc19b039a25dc2c580ab014e175c62086728baf2abc0cd8659039a158405580a9014e175c339860310061d7c3df87c10e5e196c2e386f50e1a1c044cf897b18c2266a32dc1cd12ee162c2dc86ff0e161bcc4c5899b12f624bc4cf45d79886073211ec34f06022b0a0cdc19b105a269a0cdc97703360da45dd419b902a26ac5dc85e90bd607342a189770b161914499809b11de196c4bf80e7186215bc2eb8f2917760edc031885711920ccc3e38dcf08da066c0418615160a0cda0cdc09b126623bc199830b10b6222c55a8a97066e066c11e82169e53039c2eb8c31102a26ac32287e91776026c47784070542018c55a88c91e5218540cd84089e5324cc04d8e35081137b642488c90c29196e0e689770b16150c32d8b39103e26ba32dc81f039a20544d589770b1620cc4c387d5010e02240458bb9114e17742a185611266026c4d78f4501ca196c2e38f2918c62a5c402899f058a1d7c37a84071bda0e9456289829e5325dc40a89ab1066261c5dc85e90bd6026c4778ab5076e1fa470fc2a50131039607286110ad9329e2878e1e98c724cc04d8e1d1e512ee60e68c3d12ed073605580a70112021c045898f0d8a07344d385af194d0736362898f0156029c044808701163f1c5dc898b106625dc63188151356261c2d18933013623bc1da8fbd17562a8422385eb03992ee6362898f0156029c5dc4fc99542261a7e3c5ad194d00be1da802e9f8b0e943f44c6386c625da40ac82710292f8e26a85d0902b205432c874507092a363788a8c902b318c5f18089010e022c40a4c63935e2f8c05580a70ce6180c0548c629f8712fc2e84fbf8156029c7df866e9f832d644bd4fbf8c323d144c74ca79f4219ba624c35118920da46534fbd86c63eee5d480d316dd3ee615084069f6f058c1924fb5829a0e727d9c7310d393e8e225898a9f4318644534f798112021c04585e11ef2265a790c6031e413e4e0a685d898e302ac054872f0e6231c240ac815114d3a6e4c786231d353e161ef83d498db0c041818c6d12fd3de630e88a69eeb16247154f6f81520294112837304c938de1828e369ebb04c409780bd021533a622f8ce910053d6625d84bd1e9b10cc22d4f459e2e3cd659d89969e5b2ad4794ca971e471db44024f179e2e1962790c5d1114d3c6625d8ee509793c5e4198f17104e26aa78bc9870156029c5d585dd1e2b2c843374f1185fa1eea784c59f18593c1679483409dfb0a2439541cd887a155c1958325054a07341838aa89df318bc0a485d49dbb13f40bb80749d9b1bdc765c2230d993ae66c1864f0ca214ac0ad8ab69d4325fc00a8013002e24d2734c82905fa1f0a71ac805167a08c41628a969c430cc44fd48ff8b3e23fa705c53f106619da6f6c6cd0d9611ec11580429b9f3314185883e9b7f139c6a6c06311a6) (ReplayFast.packedGroup 6 0x15ac21b8f20839b07444d7843f03a226bc1028785039a262c086868d0faa1bd40cd80ab014a01a43658b5508f6171422d84bc840b07344c581d1135e1a344d1824b134e08144bd86fd17cd092e34680ab014a01a437c83851eb108160e6898b0dce07bc33d81d1135e02ac054869d0e5e1dec37a87bc839b124c10281d1135e043405480a50ef607344d3852b1042204c4c389ab06d2092c4bd86f716b232344bf88e90b4e07841c182668b4f24cc04d88ef0d461a747d687e908921f1c33f83b9066a214c06f88388497124c29581d1135e07344d38821130e0da4102824a8a5707444d781cd134e1dec2498205015602a43e086f712f60dac125c0470495124e0e889af0dca10fe4d381cd90320732102c1d1135e080c10286d70ef61b32102c66312fe0d240cd89970926262c2d3820315ea1b54366845f0dee25ec1028209008e126c24c852b087e2f0c5dc811a978724cc04d88ef01c6037c54c4bb98336265c499809b11de067454b8beb01be0c341994ab38cfe2aca57ac1d10ef626ba3a8c01d0915198e0e889af0cc607444d7819b132e0fbc6fc89828cc70f944c3449383a226bc10184298ef62bd20e8c751134e074436b86d917722fe44cf897f12ee2f1c1808c5503a22fe44bb8bb912fe1d444d386e513161b644cf86e712f61b5c05580a9014a0784609826104062fc4073898f16aa12043b98385097507463a889a703a225ec0f78c0712ee0d8c62a849318da261a20bc3c510521ffa0e8c19b132e124c4c3868d1266026c4778417071233fc5e181d1085225fc33189ab1cce23fe791885e8cc70db435a880704d6066c4cb80a9014a0224043806700ca022c3018607131e229c2ea85d1029e006408181ff0af6160413384a7177510a63a889a7082e0c0c0e886790f96066c4cb8bc3180e25dc1b18bd319fe24cc04d880506662d0c68087610cc62a5c214887311021a7c0bf8275072907460cd89970ea2269c20b8bc3180e25dc1b18bd319fe0c0c11b89330136267c47f897f100a0ccc5a18d01152e218c439888902fe074247fc493130e02a405288fe9787066c4cb860b100d23fe37b8ba0882f260c59e8751134e066c4cb8c0712ee105c4d58edb1a0a124c4c3809b11de2f9439d8ab517860d8c499809b11fd2f960cd89971a0a0d8c499809b11de1f9c2f283d9156a25fc47fc3011f2e3d4220bc751134e301c4bb83630926261c1e283d912fe310c1808751134e0d8c346826b0926261c05480a5082e0cc43ff82030e5e315406981e111fe2f941304c4387b225fc18080a9014a0cc41018c5704b9301e249898718863164636810d0ea2269c0cd8997126623bc603897f069633fc624837912f607bc19380cd1b461f2c227886b01e20cca624c751134e0d2c249898718da02a40528c48980f31644c7819b132e124c4c388010d1a029c052806700ca0dbc62780ff024e16d41ec80c501b2262c4c180190896378c0ff855f180e17844cf8805135620a46474c5983363cd2624cc4903c207bc4bd8b5104b9312618080a7014a0c9c0628f9098871d447b789a697f31d444d38493130e1a3403386d70dce25ec1bc8c5918252ee63a889a70926261c05480a50dae1b9c36c8c74951f0c0468947518336265c3a8899f0f9a26ac74d883c8ea320142498987015602a43af882f0f7e1f0439787091972262a249c68d015602a4402875f09261d443858c430f811d464bd8bb9131e124c34680ab014a01a43a8898b0b661c247778f4d09751d4624988050ea2267c3af80ab015232e439787bf0fae1ef23a8cc6f065a124c5dc8c6b131e2a3c40287510ebe39844c580470896126422f86f30d952f760f0872f0d392ee60cd8997177225dc2498bb30bc22aba084c1091e092ee6637880509261d443af8bb9133e066c4cb86f30d96117c5f04bb98926066c4cb86070ac202ac052808b0d6a24fc4c585bf0e122ca67778ee509751d460cd89970b0a0cb40cd89970b3a31aa249c19b132e269c2cd819b132e124c59d898e8927066c4cb89a71652267c36c8679177225dc0d38c490d36124c2728db08927066c4cb89a71652267c36c8bb912ee0da40d38c4915d22f74402876d0ed624cc04d88ef09261834042885f081a102444e885305d2057c5fc44938336265c4d38b29133e1b645dc897706d2069c6248ae917ba20143b6876b1266026c477849318ba214a249cb29133e19e40cd8997134e1b64624869b177225dc1b488050eda1dac499809b1e521d440d386551c0a124a624c19b132e269c594899f177225dc0d38369100a1db43b587610ebe10144008933015602a404d872f18161efc41a87e318921d044678c5d9e52217a624c2a1054e103a605c4e909c6195a5dcc8051652267c3b089a718de03fc6058c491771302e63780ff134e2ca44cf86d9100a1db42da8f4513152ee633c80a7014a026c4778129025e03141b98ea712f607bc7998e470656139c1d983b51b1d2ca64d388050ebe31bc2028801181631744c78b2918923dbc78b876913462ee437b8d9112f53dbe0cd859b132d3c5e62e898f134e2ca4624819b132e31bc499809b100e2cf4301860d010a22746c4857b0af225dc06e8481034e046c4c5840d0812011c611c29f05d12ca662e898f134e31bc402875f1816160c78b898b165225dc07f8c231e8b112c0cd89971266))))) (q (q (q (ReplayFast.packedGroup 6 0x3f1e032826b0026005c00a80430d9d3f063bd84290d9611fc1c24fbf8cf21b6434d4c4586e63112640c59319013ece33d8fb29f7b0ae40ff4e4380ca005c7214abd80ca18c43198abc9f772fac55a830513053e8e3988cb89f333d0c3e383349f2327c41068a5a9f0b01943a787268f2f019403a891709921742369c7970da5391603280171c892e2603283410da22e243664f798a3a3dbe2ed8b090ba23d7e0b58bf69eb3006c00c845b00e607fa7a8c72b0e4a0b6c1454f4d80ca00540098017118d320e1a88c829e8b0b641454f43841a1b8c35f400f86f620bc00744d78a3210dc26b4f35803a13441464f2980ca133403a85f3027e1752790c6fb0d992be637e8af897ef06345fb4f178dda1b32651c59f0dca328a776c8270f713b960a2839c9daf0a043934ecd85a61ef274dc62117792bd63868af49d0f065c733c18f0ba939864198f109ca706f433a4e518f022042702c70d0f8537fe13482be9b9f19ec3e54db185f610826cfc54317e5366633d8bc092cf01943dd87b905f614f44b3891b0ffd3646080808c9b1b064c0614d878e5e149c3dc4d559b0a1f02594cb2904b7019412d80509a971ee469fc5111c9d344e3ee87d70cd932c615582fe991f1bcc6364c8d8fbe0992642c5b3118931d636d869a98e317745e24c6f845a1b32636c1970d9a1b2c635c51f0709319e2f08bc498bb1d8464b4c5989aa122a5aec46916b9313e03287090a7e16e47cd866d06fa0dec0288c499dde12ec2198b8e988f11a4621c6db16b930be38485b9096530a627784d8982728240f789ce98230d141ac89cc980f176c2e8816b029d2fe6037860097ef03040a74bf180ca2e244084bed80ca004c6144bdb8bc2292a233c81908cd2f262a281e915552f1e1e985db0ba205ac27c8600969f034c1ad8f42838b070c0e2816d009e04b2233c7cd14e61f342338bc7169e28941f38bc8969f2f1c1d08a1107e22f22233c7cd0faa1f3c5358bdb08ce0c045a7881105c21e045dd83e9032628941a28be7148e15ec2db8ba913912f9e1808be58cf23cda5a7c67906023cdc5a74bdb8f9a0fdc1fa8bc997761e04408863114a92f1e1f483f3144a0e845084bc38c6a1e2c4084bbd88fa15e25ddc065002a005c009892a977312e425d84f308b52ec640d80650b5e188c2bd88110af22e260c98adc969f291c3168a54968f013c1334af5809e0992579c2df04d52abe082857a84d70194135495b8dba256a4d7c35f1d0d26ae3898d3e8e9b1cd43a649a78f8e373a4d1c5a31f79091e0138246933f00ec776499b804e367a001c8010005265e01c8d86931f027c729498b923a36324c3c35b1f31260e1ac8bec92ff16646cc49438dba250a4bdc5231a9525de3758d5492671a0460848f78dba3942477c77f1d990a6e3c286d483ab0a6c0ea48e985ae37fa462c51917751e960ed88f68d8b030476b466380ca0054009801711b117161ac89568b4f019400a8013002e24ea295c8c5092512d606087a4892701940098017002a257a233c9fb0f9a27e221fc9e1044a29c21c2c065169d09ae00a8b4684972a046f78a46840b078421d86b283a30c2465f419b876a031e1a28c668157031c19340a9886a115a032c1d100ca266c3e889ab04961cbc0cd89970bc202ac0548bab130e1f0c3de88210ebe32c20e8c06513361bfc38189a712f60d84032899b0336265c0e8897f0fa226ac2f08e131756260c1ec898683a301944cd86ed133e1c0c4bd81cd841a029e1808330814b006c0a7408b81a60d2419240898c162d9a034c4950c922eda032c089135601940528069011625dc0cd89970d8a17841be8c73130d0296032808b12ee066c4cb85830b6e16fc4c78f5f1315026e120849c81131f34032406980ca01a40e68aae80d301940e88819135d019603281d1135e204c4d581d1135e01944108987076a066c718899680cf0a243934065934e07444d780650dae311c21f4065934e01a44d581cd1f9207444d78bb11356022c4bb806506f202244bd40658152029c03380651f0a1082044c1d1135e255c044406980d2269a043cd9b0f9501a60e889af015602a461789a300d2267c579877b0dee1efc4bd872f190901a60cd89970b36026c4c586b503a226bc61789a30cf61a3413580ab01520294034838508ce117c04384790d76116c3af84bd0f7e1c34397820488cf02ac05284bb096a1c3421d8c6512f5026e0e889af185e268c33d868d04d6022c4bb819b132e24cc05580a9013623bc1c286c517822bac0f78bb103e207a4397897b0ffe1efc1bc839f0ebe2f244c386bd08ce0b0c6e380ca839b074463889ae81171a34045826b03a226bc04581cd133e19e43e689a706c61b6461780ab014a124c4c5852b0d360e1421d84bd0e1a0812295c1d1135e204c3978bf70ffe1c341cf897b03de0262249c19b132e16740e889af0116204c0e6899f0cf21f344d383631782112c39787ff073e3eea045c1cd133e19e40e889af1356022c40c8c71087e1b5c3848fa30d3510fe0e889af0d1a02ac05487c10eea2e22045c19b132e17842ce81cd021a07444d7809b11de022c4d38bc513461dd4125872f0e7a1cec63887251042261c61c8603125e2ad445c8bdb0922112c5dd85c9184e15e44c7424b83362ef2102cc6112f502261ef8982810f263c2a1845f0112021c045898f091e) (q (ReplayFast.packedGroup 6 0x1bdc4039082a13700844e2508394da29ec33d906488b30f4c22c84ad0bb20534589caa7162541e684187fe98cb166451e40cf8d56128406783d308761b5c84d40cf87a638a421d86d71546005c0098bbb11c6033c46644a1814a0f4c71484a10d56025c17082dd07b60fc41f585d90ba205341cb808f084631943ff87cd0daa425c30184a108761b5c413864120f2037440e857d0b0612b422e84db213323547608807006e29b453d8a63144e1a7c3a6890303d2214c6cd8839015e157284bca8913f20d145115079900e13744fe4c658876258e3018c64814b0f4c71484ab014a426484b83ff20f2258c2e885231052059c20887fea12f0f4c7149096a1330f4c714843b0dae426484dd08d0ba142661e99097954642462ec8963802e004c4b1845a89e70c0c79b416790521efa052c09307a617640b385d1014a13cc16982e1095610ec36b87bf0dea1c3441388d51bc62824609869e814b024c1f3880d0ffe0f3c0b480a508b5059e1e990910ba102fe05f8166a12b0c24849c543197d424616982e1095610ec3df86d7101a4232847ca6d14722a0453a8d43197141ee2cf8a3289e7116422e801b12c512ae25584f308b91286250843308b1350653689e514ea350c6304c658dae350255cc57309151aae632801d20f62ae4355908f002a052c0cb85d3115a13343808456a11f0b74141c28303bd38461f883f300292ae683d8c65003a10ec1e98459094217440cb8e11002a08a455c508d8c0635064038d409573065c00a83f105060e1455c5083872e176255ccefd1572420a83dc6a720f5422e17082d90e4d42264f28a7f06c2279453a8abf13f941ee00e845b07a601c483d506b91aa41aa843c8330f7d42168378a7ea107235436b906b8d3e41ac536507b9c52006483d508187ee0fd400a416782ce053a83fcde3142116365458a35148a163452f4c09949229d46048a3896d30c0c5b44c658d4e3192096c12d025e05b406c4f919f22276283ec54314053196632809507a6006400e845b00e241ee0a785d8a0f30f4c2ec507391aa41ca83bca67147e2994517907588d224ca839c69f135641c60f789dea0df29dc5e88a709a833504540506da0d22012835c8d5100a1a7c8344e3d9c7a29da834ca670ec22992833c81f0cd931963538c64a03b29fc5408a271ac64072632c01d08761b5c1e984590dea1c346325061a0c22a02632cefd11aa17642e8839b0c0618c463281df03c2201c34f8a6c98cb2354101906520ce31946028a6698cb20243b08c6513bd419e4ee8c6514c941964f28c6514d9418e52d8b3b1481418653f89e514da350c7994ba794d629cc5d389e2a0bf2a04523860714c1415e82b8a3ea0bb296c3038a4091ab2354533868114c9416e5248f8d14c54166522860714bd2a1e5438a68a0af181c52c50558bc22962829c67b0d3d41461ae81cca09f2a84826c7e70bc2286a825c4f308ad41260a281730739411e5668330a08b01d42668abaa0870b74200504180e201cc1ea4e539066394a81fc6d91e2940f62cd858914c61864524411b8306046a81dc20b0eca1af2175c20705d5403600a900c9d7f20cc75f503985fa1bdc13250378ffe01cc3e68a7f14721f4453686e514c6166414985dd12e224b44d685410a2e14443928a7b0cf640d62258bfb17932bac6f0855f17921562819c7770ef22fb2818cc2714752c7629f8b1ca05f0c443e5502d843e405a815c6cb0daa1bc411750298de21b327f8c4811fe1409e0a58662a04b0fd41fb8016a043402c31b90209c971dec7255023890e010a810d00b0c6a004a80fc5a30b3e26e280ec3b50811406e2448cc907d60fb4249500f9c22403a80ccaf30da1405e37886d0a00f12241f183e1200d4056112836d0dee2e22809c91b0ffd404616987bea01f065c29182e1201b004c00b88e69c23148c0cb82e1002906860d08e10a017040c2c0500997da0d02803c0151ffd40163be877f17d9400e3e087b9056e0bfa800c88310ad3d4626a8f509fff121c244801300853ff60b781be9ff7005c0098015003d2e661168b990b013fe6425804c9fef2cbc1c785dd1be53fd61b58ff3808e04627f8c6fd0d9d3fbe289848a9fdb0bfc6654feb80aa17040964f298c3e3ca27f4c77905e61ef2451c76911453a5e7b48e969fcf1bdc7344fe58f661e9c15f46478baa17440a284cd00e905761da833908122a845d582a11c6a05743234fe386ee0dd4028436986d226dc1a889b286d30da41ab89e89dc319dc770866c9aeb1b346ba86d0850b0a1400a4fe18826203c3394fdf8daa1b34377848a9fbb1a046b747b18f6219c27edc3c3078201d27ecc6ef0a553f5e1e483c700e9236e4028b3d11b53ee61538fb8853b0a8c14e4d7d869a0c2c6be4fd58eee1de40094fd38e4a1cac16d87771c893f467e889db0dc229927e8c6d90dce277276eca6b0dce278a032c0651db90036032800c987f019461f474b80ca1d2a5ccc06517312d060328b409577019455d401580ca0052009c0650025005e03280168eab01943aa4cc980ca3322493c065124d2e560328b9492470194491491f80ca247a48dc0651235245e032891680a30194028405380ca014a56ec06515b901d6032807489e30194278474f80ca1d3a7e7cfcd14d61f345344fcd8fa21f3c53e4fcb8a8a151c5664fc98db207c457482a70645) (ReplayFast.packedGroup 6 0x453c8b742798bb6053413e82790086120c8be514fa29e45fe5d58a26a29f453c402517d802e052c2ed517b8e761f9a650c5790b6232828bcd0bb148145de6138a3ea2eb0ed4511511580aa44528b9c9d51482290c4f6820d166945ae8b58a42a2e32eac511516f975628828b6cbab142d45ae85d8a76a2d3010c01f857ea2cf0bec7ed82bea2cb28044e98a3113d6251c50a516394c245865038b2f143543c68788a7ea2bf18ac3178016a2bb278c53589af1391456e37c8054a2b317844f851578bc2297284dca332136277a176cfdb05da01d23d8c7b10cdd45561da8c52a2a7291c2a190ec85db09e417651518b3e28b28a7c76114e60ed450f507b946629bc521907b186d453628a85230f7d0b3671482cd216a005a8a5c5d907330e6439551498c660fc47c9514793ba1d844ef514583c20a0a65ec783104232f2761ca970a963b0a8a1c51f0a461b52292c8cd11961494471514183de278a693c8331a4d44fe0d389c2a27b28743988a209aa31d846074283802a0a0c6a882d10f7d174e0a5861f0ba50a0e1418014a0cf1874833513b8eea41126bcca6513ba357c50f4c659af231945145109a212291a882d10514e544e652f8a7f1676291289bca2d147a296c6348a5ca26b1fac1d59133975627fa88cc3ab223101a62cd8a491bd642ec2348068a26318642e850e594f629d44f28a3913fa292434091128b2b43942ca8597145131fe53c8a4318fe2972897c1bb17ee1752896c0c1007d44ae6f18a06981329ec53a8681181144a650885e1140d44960ca9124a24f416453f5125831a174a166c4d305990bb617682bea2470c248695121850a077a88fc35d144d4476269861b0ba130c65208c31138538ce3418e3292f725ec522858b138d446e5019109179544661da89fea22f3eec54b51158702049a889c4691e8544464f58bb713e9443e0378143011e0a2a886cbdf1329442e4a389f8a213178451e51078aba05842ac495f861227e2114c4930452257a05ec0bd007d44162f08a5aa2070d2c1b189b2a2030d2c19250ff948e2cc44e450fd8292023287dc1b51c1543e61428726a1ef09fc39550ef827e05248778074a1eb004c7228f4d1c862334879c3ab1d8d43be6e5808ca1db291c5398bb7146d43964dd85931371436e3bf82f5210d42e64d58a42a0d7297c2ce89c6997b0bd43df4c3b8026053a4b1cb8f0cd91aae53e89e313f60d5486246a786060eac1c9452583de414a257d0b90fd62f1465e410998762892052c6a70212029427c870908b912b630d852482131a9c08444ab85b20b4c15f443587e218c400b4387869627ca084d0db086a1aac0528963122e0424094c2810e5504264b186ab014a245c1e385f70be213e422e870d0dea12bc25684ab21b610cc21a801d0876423408483db2186005c29181fd0bb60e6c8774109878e43b436b906b21ca100400e801b07da070c06c8129070e0422835c2d905a641ac15f4963814a13e422e86f50d56436c21a8433095643b421d86d712c62f1c2ed85f302960e6c1cb8075155a43bc835c1e120d543c6524897b184d43be7f282bf20221e7c292801692c71aac86d8435086612ac876843b032e258c8458a950eee005a876c3f107e6005c31887810a4942360cb908c9b9b373451f50e79ac242bc4028807167a1f9c3f583bd21d62f44873860d14b543ae53789df21d307344fb50e797a21cdc3b4898aa11327f41809088a1cb43942008193032e15fa872c3ed0af218ac871c0152131438631690dd15ba204286fca4713f62a3c4e450dd8c5a15e286dc0a50d4e2e3a86cc19317d91aae35386aaa1af378c7a650d59796283a869c355157d42fe00d84d5217d43464f28e6b1395433e5318baf139543362f98074a197150c52350c986063dc2859c0952165431e50180e713694306170881092f7168c2c489ba8d571aac05290c10b9642d40cb8b8f003a25ec00b50c5942227ec5398dd713c542e65048b2f143940461709010a167025c201508d812a063c45685da8d5702941e984ab171e006c355908d0bb642cc0cb89172172005c1ff852321870bec0b350b985c20b4c3f987bea11b02945c784ab07a610ec36b90b9211a430605283d3171e006c85fc6ab0bb542f65238a7d2177150c2c48558a173006c35585db2167065c406880f0c62404400b46ab82d6063c0a740a58d4e1aac05283d30e560e6c2ec46ab8d4e1aaa848c0132165346668c80128d5702943559090a16f284c1818324a1230f4c71490b5212225ec2e8509187a6424285ac2e10e49029635380a4a1672c844734f938026146c7c950b197a2282c18183ab0e2e25ca857ca7913f629cc62f89e2a15b16042bc85b70d8902a627680a8a157283c181838ea15328e42c38a48a14f28e45248c3714e930ee6fc89c8961b2c3447a433d860630ea094c129067a04c2852cde31425428e1d08f70a14328845e88a1ea13f025c1fc509d869627f284cc62b002e004c5535079941a2824609905299a72fb408187b38906010a250c761143d1166219848a88a31cc479f40cf94f21d8453940a587a6029406790790fae02941e980cf0ba241e44068603094238a435588290f66209c22c8423002e1764315839b072e051466984510e1a01d40fe82be99a710ec36b845d09b642744038a83125a29fc5248a7514724264669509d8dae))) (q (ReplayFast.packedGroup 6 0x46e3e8811aa34f3a1c1c251a5897e1c726f9cdf316d1468e07b803e9c671a0c35d44a78b02129c2bd46a582d6176a13ec34b13d5046e13e811b1502284c3808a390e06279453f8a7512e224b44d68de306060eac1b086a50b3e0c946e190d1019a3e546f587cb160a38ca858ce5313951a964f28361142629d46eb89fc823709f43528743023642c453e4e43909222ec72150b1a34a283a7c1c38d100a32761348c9c823709f435287431da61c0438186d702351416282849a8237046c85891a3133a258453989dd07562f2c1b08f82a347468c4f191a5900a1d7c39382692341468e402875f0ed61db43938269100e0c0c1b08d7f23422c041c6839512da26a451b8a470752060423485931d2e2ada8d0c3ab06060e32858c901128a26045088a011416273c501836108d2164c70e91a1100a1d7c3b6872509aa3dd4667884910b222ec437815d13fe468c59d90b0a3470cb407780ad07c643e446351a186c22b448d050c58d0a3bca08dc561234625b44d48a7313c628dc83f83610c8a43147ca89c90b56011c4028807167a1db442182310235468e8d191a51bc61864402875f0e4a1354462900b0b02041487c803ea34b20143af87270e4a13544628b212016160446381050509468e8d291a3141546966f18619100a1d7c39288c50af216042d886c51d5a17528d1cad11ac2273c8d0cabf13cd42c60238e438932126c26f85308d4b09f438186a514ea29fc5098a8114f6279418183ab06c20c9465f855117951a963528a7317a229e2352d06f1c862f2c35290b123272f444ef50b187560d845e88805100e2cf442e89a112ca2bfa721d0b114191a968588a6e84fb1a9413e4a9b8bc2298a354d197146d17361f983ef07e2004c8c9401f8e021c0c13e85cd0d520fc41f783f30466444c721801f0c622a6c0ef519fa31a291a8cbc5e11459444e7c98ac4803f414400b8ea10cc639145f688e311c2010c3408b092226007a8c9c3f107e6390a828d1971545390e75086631c86453c72245cd8e0609f42ee86a92326173441083ef20a2425c5d58a1f13a207344f445cda19a17341ef8d2a8b9b466c1f783f31c2217328cdc6311ca117361f8828d1f6a0e748c085cd1ca2005a8c9c07317f2187440f881107e20fbc1f9879d0f020a0c63e8017230144e651b8469148d43963c087be84fb1f4413e509187da0fac00a44c98baa17440a284c900e93f0e2ee8fc2a1134334258c673096219c213ec70304fa4244769908b201a0fb48445091a1ca09f40cb8ed3211644e41448017212144e66db8726a1cb09f4380870321ca3b4c845916d14fa467c8c98ed3211645b40a585db099a17542ee919b1e5244e28cdc28122ce45c28c9c14b03f61cac8c984cd2336191a8cfced3211645b40a5919d8bb6231449b519b83f6464c03a81770739464e15c839ca2db004c72150e584fa422c76987010e061b5c872916d1516463c0a585d5219a0a045e78726a31f005400b80131ff6164c470516da31e05e40a585d50bb6177426a916d125226a453989e3146e291c85e8469183a150c7ba8de1087a03148768fa501ba265c061905f0d8224ac794875f1b9545b62ee814b0fd60e7c1ce83dd0502201c5d5916d219a181c50d518f8cc6005400b80131ff623842a18bb70c0e3b7c402875f0e4e0a0489bc647219b17bc86650e78b62394a872c7011cf73b4c8458805180a1d7c0c987251caf23142c04c05802e2fb472b427d980a1c0451c870314f609f453f8a750c0640f473d8eb9949237ac5db4e7b94ea1b5c4f2868114fe40f481d8a8112e224b44d686030c3218ac3178a63201a17843f587e70ca21ce475c819f07b6289a604c3bb1cf53016590827d8e021c0c36b827d1812439c60283d921c930165419063232630145218a5d0c0e41ea602c7611266301489b918f1006142c884898d121a2754514860d1bc2118c4cb50e798121c0c87383d9211146660f19187860a081c0eb50e798121c0c36b90e714e2278453b8c5f07b227e2873cc0904fa1c0438186d721ce174446291870af2160407f85c8a30f1b5c13e87010e06302487385d50ba2231456285810d52052c1ed839b0466461a8cbc4cf012146562678016a1cf0f648734bf980e62fe2873c5dd215e1f9c3f582a721cd45462cd9150a32728d45229127186d46468c28a62a31f303c89b518da21245b2604c27d0e0630248c5ca63150246167ad8a269813302483750eba2fe2a02604cd63231509f613e87010e0630248c28d270a7a17540a290eb00e942161a3830118a940762d881bd0f6130263808703230a1b5c8428d63231626b4496897114ea29ec85489e5181228e45408a491bd6289c80e892f0d022bf41058aa1160a2edc0be885f1f72214a8c5d0a123122f444ce8961123a0574539518993422594490815d14f1461613e85d502961c0489888c5158a1c0c36b85810af203742c185b1020e1aa48c2820307360fac8c3c1df17da133c01f5185a30a29c453f8c0514ed46168c389e5147246144e55187a30e301451989df230a27128c3c9dd1462270c8c2c0d31fe9414653989e314fa289482889faa3070ae41eb427d8bde17cc03a870304fa43ae41983db07ba0f6484290891ac220143af8ebb21d614e45e88662a30324d446c88eb1196453e1aa81cc84fb09f45398a7917a22a0213ec5dd0fd6) (q (ReplayFast.packedGroup 6 0x3efa77ec4cd1df923ce2f088f29b1b363400951b389aa3b4c845917ca2f305142ed5089a1160052813c2bf1f6a07840fa8c1f11c10ee60a285d480bb01741dc872f13c2046c5348c6114e10ee602e83b920dd140e481864f156a140c6e2c8b90ca52b2e2f888270a7e19cc3ff866d02de16ec2ea814b037d0ee608d8711235a02941dc805d159620a448d87ff1da617c40018dc49597017408d89e114d2288c5658d5f141d2b2e02e8acb204e065c1f58ed322d92b2e02e8acb204f27845118a7118c627e26e2cdc5141d3d968e583c705023ed44758dcb15960e740a5887c95970fb41f5916d09a61ddc56587289837018c55a88bb18353a663b5846f0d75306e54b852f183537161ed83dd22d9316e1f683eb22d9194e54b852f033e194a4c1cefd029a23aa478cb2f141d235e79989ce9183027c050840c8bcf3f5c3a287ff0f363b4c4b5908b239a3a1c87c84d51f262332239c0131c89107e33c8f3306ce0c8c4c18e470766139c6c743b98e8a133429d85f509fd07b67238445119d0796886859b1329017602e880682231b5c74c405d8236107c388860323a204448e4805d02b6068e6f18a0a82b71d148e58281078e3b4c84590270739017630191c900ba056c6f189ce82b71d148e58281078e3ed4769908b073a052c722405d86c20172064c1a70b52302c32b84df1f7d017636b8e990dae3c5433c91d31616180c8e4849102b601740308293128607b41508e47049e11140d1860b0c1a166c02f885f0a8e212c02580c90ab6192c3e580b5022d068e6f191cb140d056e36b860323921d142488f651bc6281c40291cb0ebe3b5a088d1d10c06046c20f871109221b5c0d1899d12c224744ee8a730222296c882905d107a182c306859b0fd61cec39e815b03ca081c1aa836b13ea39e44e142079b8a20120f2c1e50d32157c2ac815f17f9056e4b0899d10be056c4c541118c06081c50f83670221081e29f9089022b1d1c05291b68223191448e8961133a180c38984910dae24bc47881110ac246c44fa8805167a081c0418d010c261f1c08a88c0840f210c3b78f3d11ae1f1c08ac56315690446478892f123a25844ce8a410c1e18442c4854307722ad4103887b11560b94206880503560b2c1268115022215742398f74877311342f491788347474408d841f0e2212442f388f9127a25e44f18c5b13b2182c306859b0bc2397441e8f230e7a2a5c42f83b923822ad445b81a298b746cc29f86790c06316c8db91c71e4639744bc893d11f2180c1a888f1139a46c459e820713a946ce29f8979127a23e433c860318b646dc8d991c793a242265e79088a3673c8c72e892f11e2216c55a8b3d113a2a5c174817d081946c629f85ad1692041481991c70e921e9c8d845e7a366474408d841f0bce1c428e0c60b0c1a166c2f0885f1ad61fac0adc8b702b63bd629786568bcf1b5c78a867923a62c2c38984910bce26a4530860b0c1a3d94030894303da1a7c22291c08bcf179c77a51c78af215ec23e8479020643e48b44f659e2a19e48e98b0b0c0e182c3068f65238e218a2f3c0a3013e26542cd85e10cad0ee6305860d152e2ad42f383b90fd546ce08d871123a246cc20f4f1584161db478a51d9889a42f48ebc4e90d35422629f883321121d2475d508980ea06ec84451d5850201d28dbc747099a17bc27f4815877220543f54e5d8e7639747df51b38dae19e48e98b0b0c061c4c74c8ef522820d8440291b71e66155434f875f0ed628942738445236647043088a469deb1b5c33c8ef523a700ec01c86be9deb23dc59e86790ac63c8c5858491040e19e42b188f7161607bc1de869f156a214c42b8445115600246cd8ef5107d3a661b08e98a3a3180c08d841f0e221f4c8e491cd239f378c50451cd8e8a472c14083c7155a3ed44668ed321160e740c78014a397245c32351c98e8a17c4413853f0ffe12c4336816f0b7617542e88185099a246c0df48bf89ce1f9a1dec3bd117d471e57b8008a36720cc29f85ad236619b43a490cc98b71b5c21d8c5b014947167dc8942840f18442c48a97156a17ac1034f658c1a032a103cf650fd50026004820708e21afa2b1c44d0e761a6a216c50b0ac610b423851c390662efe0de8b1c883f046c46a86d7235a1f8c20f89a112ca24845338a6f13be3ccc0f7872f0d3e139c22291b7144220a446782931b52245c50683c50ffd233e1b08741119e234442d80d51c6e2efc19351b783de0d8434f8f3309ce1554402876b236d47061b0885f119e1d0402e8fc9060e017a8dbcfb90e82233c468885f10b608c46b8c3b30811107e08d91ad11aa1c4436b8bd113ba2994799872f0e6a1ccc8db8805100e1d7c414891d12c226743018d7114b617c429f90870ffe107c3394d718ece1da41b081ef0c1a35c406580d51c6d46de4ee836114ca07bc50f8805236e201a8dfc0d507660caa8dbc7670ed224744b0899d237e35c48db85891ecd46fe118860d0812296c1cf85f1104e1ffa8dec5bb237706140b281bea37314fc2d6866ca36f24744b0899d1086262c0658305160546d61398722a30f166c2f08d051bc2216c42b8895107e09dc8c351b3906614fc2d686191d7646c6866866c9b271dac6c943158a9e0c543e551af83de3eca7e1c9db15b227ca570cbc51f862b828d6c11b0fa546ae0818479008546a650587611419) (ReplayFast.packedGroup 6 0x194c02e8a63144e29fc53a811b0b9e017c88f8f538dae29b453d8a7f0e9a19e44b8892d135a2fec2cd80090bc6214c42b88a90e1a28e42258c1f03d2366c2ae80cd0ba220e425f91f4915329b44b8892d13ca420c0f784450aae38dc1938307107d002653f859b14f61b5c5368bfb0e9a19e44b8892d135a0022329c8271ec1017e02e8a7b144e046c5368a750cf229fc4b8892d135a1b5c2ee89170be20a4c531859b17f6447c004cde1206a28e438689e5210607bc81d8445153646fc33c8853156a017c45488391172194c304800895371d8c35d850b0a05173e3a2906f2366245c2e790268fdf017408d8a6d20b21fbc1e845cf8b9e053487b88e68fdf2a041cf8bf514f63d4c7bd872f057a1fbc89b8a9a9ef72a041cf8bf514f62f8c56288e71ef642227a9cf531501416682c811b00ba29b45408a2714263f1439e873b1a860e945fa8b2f14ea19e453f8971125a26b449785e110a6298c8a58a390b3e112c8f98c1ea29722cc513867912e224b436b870d13ca251c4fe91b1149237ac2c48f3715fa0c4418784c3107211142368430a0b3017482c906f023601745408d431542289a837cac517c6239c144839d031e05144939088a0b3289c2ee8bab1501409e140839c9bb317cc86689271bb20a043bb8779201a052c1ce50139a861f9a6ecc2812366372c7da88e6822b376408a4f838ffe0ee448f4f618be21ffc3d48f61123d3d9616c8ee49ec317c48f44edf83de0d841914eb18e8a3b4c75887ff0bb238a48a590b5079a30ea758c745099a404a6f2c75b07961ffa08ac1150e8a01d43ff81690ba937663ad87ff078e01bc2ea8bf7055e2f8c8e48ed30e4e12343ce87790b0219cc3368c3b0366171a585c74d161536962938e72961719e418180d306c61f2c5fd8dc300562ff2264c0171dbd056e6d287ca80bb056c8378b2100b90a0e6708a6680bb056c08d906d0dae046c02e870d235a056c7b282830992282c5378a31123a25844ce88d50b3e307c5fd8bc10e6a2c2c52d8bff860607a45e48bff0f952c2e3978a0b104e1ffc1cf8eb089932f44264815b05061b5c08d805d0e1a46b47b288d5046e307c5e082a50e5e283449089a10fc62c2c7b08a5c9617209c1818de48993056c02e870d1bb10a0e36b811b00ba1c348d6815b1eca235411b8b0b14de201c51886d7123a25844ce859f0896307c0f08bfb17821cbc39a81e917920a0c52d85e30c9236ac429849d109a366c742804885072b1441387ff078e00347eb85d10992052c29e84c505062362585d1ad0dae046c02e870d02b63d9446a870d046e1b5c6ec8f8317a22c2a760c44b1d812c2e58587e31342297460f8bc1054a3d867b085e30bbe363a7c1c8270772247c2ea83970ffd3d9646a85dd122e17c4149906d22a208dc7b0899d12c22474518903514dd3d866ec915123a62c2c2258ec10ab21f245e8844b0abe29745e480d30bce14b62968dff909a47726eccbd1146509fe7eb87fe82b7201c8d687450c06056c13f90590be2209c08a8be30ffe0e7c48d8f65141e23ae1818f8284ff046c0ad8a6914e246b4301874500ba1c3413f8be30baa174426688c51bb21e6c877908911d603042c04dd98ba213342ea8be30e8a1ffc48d81690b023d945fb427f900a180c48b85f114be18343058679134a25a43b68a9704fe283c3868a35089625a449286d70606179e3e58f610d3d09fe17c874523660f1c13f415b823646b4301874500ba1c340ad8dff20ae17c441381150ffe179c48d8a090baa28742cac133067906061d0835d080d056e301870d1bfe165438687451bfe180c0c0905d0be2209c0c287ff0f8e0e7c0ad8f83141506063018679030a1b5c38681811bb139ee1818a028e830c0c50341818c0619e40c2870d0dae17740c08741089642ea0c2c7450e1a17c441381150ffe3b4c81385d502d201d415784f10f3a1de43398185187516562c185950b1a17c441381150f6219b40dc81b30f3a14e403a918f04f63e126ffc6031cf5376640286030ba2133426985410e8a17540998be30e8219e481391d316161d7c287876d21de37fc306844b183e2f0476082a5152e36ac6ec4dff940e3b7c19e82f302ce286a0c0c7410c0619e48138805122e0be42ee867923a61d14287876d0302183432685dd0cf2474c54b8dd98cf2474c585844b183e3d842ac4181940e2654421844b183e06042ac81e10f920e3c1ca839f1bfd1d063018679204e1d143898a2d14021d0418185d50266379419e8dd88e83280448b88050526183430589890cf2474c58587e30eda212454b88b111a60c0c3e5842d1c0e2d6c0e48ab30d3e139c3a050278e8a46cc8e583c705f20a048134e7b8e8a39ea8fecbc514dd47ee0678802a3f3028c04e898d08d2126a8fbc44b0cf22bac2b18edb077a07a442988571166366c26187cb060e20fc8fac463086147ce1de81e910a6366c3e583190ab9045629e8114a3e3112c4d5517b8bca45ea5e4c44b179147be2af855901aa2ff213fc2811f6a09fc47549839306176a8f6c09109b147ae3f38973225147a633991e782ca1752844ced321113d4600e8f50a3cb06e42e351e394d641545e551e18bd235328efcbcb140d09fe0fa827f057d4776024849ca3b70de40de8420a3a32f2c46351cd9416471e5978a1ea38328045978a14a36f29ac5398a370896)))) (q (q (ReplayFast.packedGroup 6 0x1dd403587a70e8a1cbc2ee919b102218cc0fe870d226a3a44157c3f5177507f689a91b6822b177489a406b80121dd40fe870d00d6208417e87bf055e045476b86310a810abe0388073227504563ba882109e101ae49d81fd0e1a00243ba8b2b00d604548cd88110c66422423087ff0e4e0abc7a24461922e17d417c85410f7d0456004861d0be20452035c0090eea2cac756893b03fa1c346e591511bb23bf476b86030c6218cc68c9089226a17741668da500260bcc3df806b0a8209ec2304ed78eea20426e5c0090eea2cac2784d19986e29ca166c4d505992cae00488130fa524ee0fe870d00121f4c409877507e20fcc49d908922a23bd249dc77509e3187440843d1802624ac5d5893a83fb002438881fd07a220841f4908909e23d441f2919b07ce3d4a2e6c64f23bd13c63ba882107d2422475d853707ca0f9c00b8f5287a30f7c00441fd80121dd40fe83d10fa6245c3938e8721123d121e8c1fd00120f44255d19b0b990f4600483d108c301c489d43d1801201d40a2880d00122cac2e641fd80121dd40378dcb1dae07f4409919b102218cc1e885cb0ffe0abc27843d1a16a005c2d380131e9a3f4c6af88cc83fb00242308ed70eea372c0fe83d11a32466c40886330956005c7b0c0131b493466004846117f23b5c1e887751b9607f47f2827b1a3218c43198bbb002e43d268ccbe31b4a399c68c4ed780121dd476b4f538026460277eca370d52470277ac3f31d5a20448cd8603086a3ae60098ffb0cc630dc4704ead8c5a2042748c7e70d5537665239109142e2cbc5014da59256231c49d88f3165d35fe8e08a369a1f03e401f44618eea11825ffc8391ff12f361cf83c5216d2e8e1818a12963f03341234b0b82f606aa565c7c9160523ae33c8ae9048e1a6a467c4f3148922e61cf87fe9153177c2af47ef975e26d22e7c363136913fe6b78a06830b0534048411b874223aa052c7cb00bf0c6434f405d8c32343a004c11b0dae017453a8a7f14da19e402f8603235a002438680a505fa40f485386190c5618bc80683db1426298c51c8971125a26b45e0872f01a2136c5fd854114f61de40b340d195d607c45ff40a580ba289c004870d147208dc02f8603023629b453a867914fe25c449689ad0dae40f422580a514c6307c5e0890312fe0a944298857109e07a46cd855d019a034c7d340a5a07a180c30c8eb8801346b43f1811b00ba29b453a867914fe25c449689ad0dae2794068805d144e046c53f805f235a1c440528a6313ca0d9c36b8603207a240c5368a750cf21f8c4b8892d135a41940f78f3309ce11140048713238a233a004ca7f14da279433c8f330dae41942738367125a26b453d80090e9a22a442b40a593ca29b453a88270c36187c29f900d18c21cbc808406b8f7e393c394406994c63d6c540405f823601745368a7514fe25c449689ad0dae017c0358829014a298c2cd81850e1a0bf451c844b09fe284c2e785d10baa3ac44628a7b1616272c1bc8797079a2fdc2c080688f2f20a43ff8421036e247a2e7c2fd14c6166c41485dd122e1ff43fc8ca5206e272c8618379084240440d8900d15ba147458f879689ff20a436b83c50b9e29ec7c1867912e224b44d685dd122e0a4c81a418580ba29fc035805f0fc6046c5368a750cf225c449689ad0dae2794068c1ef06c2318434f844d088a03441ec8a131afe3a4446782712331034653689e503de29d433c89fd0602056a052c05d00d6017c414811b14da29d453f8971125a26b436b85f11ec204541e2891b14f6284c29e8673037a2c2c4e5406b80ba06145098a811c5e1fbc02e818514262a0402f811b14da29d453f86d700d61c3451c859f0896029480e8a491b4a349a052ca1306060eac7b889ca80d720cc5368a750cf229fc4b8892d135a1b5c38889e5096214fc0de866d014a272c2d68a491bd61f2c2b188f7061e01ac8788f6d088a0344142c4ff10a501ae33c87cb061e0c442b185eb10a622cc1428839135601aa3f7c05d030a284c7568a808f2f309c52444ff9b3640bc41c418580ba017c08d8a6d14ea19e40c284ff158a41bc5f18fdb11ce1d1c77e44ff950229b436b8d4320c21c345d18a38830b177402e8a81179a177402e83891502017c08d8a7514fe061453184ff0a5b0f6484e44ff94da1b5c53f8bc50cf2158c2cd8971125a26b476d8bc914721c344f2906503de11142aa9186830b17745408dd9202502962c185a32161017e02e811b14da29d433c87ef00be0294509839f14fe447c1818ec7064a27947e48a13144e1b5c5ea870d147225c449689ad0b3e13fc0c28a630a5a177c5ff44ff94260c0c4b8892d135a29ec3e5855120690a16222854f0f960c441878838814b017c3f7805d023629d47eb875907920f1c3cb8917158a239c77e80a514fe447c5138a6d0cf23d4c53183c9078e1e5c48b8ac511ce3f5c3ac88270a7a2b2c00684ff1472052c2629145183d017e3f7805d144e046c5368a7f14ea1b5c3298a6300be22e42ea85d1223e42947a9870d0e8a2f8c76984cd147223143ff844b00d21e6c2c0872721de2fdc142910e9173017408d8a6d14ea19e453f85dd122e0a4c29645e790a62ad442f88b9033e3bd2296ca630dae166c5098a2712e224b44d6911f214a0e841818de11abe2f546e1870d1ee2091c0f48a390bce14b48f7405f8fde) (q (ReplayFast.packedGroup 6 0xa4630e8648850b187414885dd1a4e14f429c83e90ba20f9c15441ed948628346cf89f681a3002406583df0dae002406588211552053c03588d5050a1f8c8cd81ed01a21c3420f83e507ce35841f48f4d0cc63a8400985251c89107e50189d503de0d84181815a81a320840a786d7095603441f2830f95a23cda068ca3d121a25445018a2917f603420f6c8d514de26844b28921148629742308a0d0a861c346b389df1e6607bc6d481ec850b1b5c00480cb10422aa40a7806b11aa0a1420f830f09e62842187cbc517ea0eac8944285934225944908a4314f2297415f8c7f141a158c2a187e7088a3a047a3873d061e0a123cfc3df1411159e1aa820d0612159a324cc2115c11496184895a8a07162452344ab933a47e44c4441f947a319c52340cb80122cac0a780cb00d6235436b84ab0c0618c4319861d1552079432484910e1a107c2818a6513b6287452c8a3f2076150c6198afd0ad611b429285dd07e23e4c2f3c015002e2332292c90312ba24648bb8de10ca2193c0bd84df222d140e46a861d1552180c20f8d630c6618c428185dd07e23e4c00a80171c8a07bc0168f410a49140e0f285e716da1e7c4b08a1f14b6198c3a68bfb0a860b04281856a8f3f2db40f291d317f6150c7b690bb1c82111476c874d1555179e5208a3d121a254450b89d517f6240c81d879f1536179a20fcd6303ca23545338a6f12ca24845108a5d13be290c25381ef1206150c3f1841f1c8e155457e8d67060e11140188fbb0aae3712324c6d700122cac255861d155218cc318814f019624ec1f880151de912ae0658b2b0c921c3425580088c930024595814f01961b5c1f9919b12762042230ca6714de29745198a4320f611a42258ca30c9245aa0a7c62d08c2053a3cfc735128513c647d8a2e894f29e451082bf17550cbe00d84d886231afc19787ca857f455c53c4291978a28dc22590bc83fb2eac50e40cb80d600240fe80cb052218742f88310852300240fe806b15520afc248870d0522180c31686d711aa129c6b181e511aa28244808945141628344ff8a07140641f427889cf20f2240c5fd8afd0e6a40ec01885570bcd129e18184a71e6e28fa253c3031e6e0c0c50b89d507423b7a148c00903fa032c56a82bf08c201ac188891705261c3436b8aa911aa20443af87830f3e0a446b18901128a282c4c08a0d13fe281c5018f4d20fa273c7b3817915fa40ec73b8dd088c33ab4253919b0f06436215fc00903fa032c36b8aa900d62354388814f057e180c318863320f624ec2308ae71212207447dca65186e28fa40ecae71212207447d490989e628a240ec97f1c7230d440e8c3b006e1ffc1cf8303071a0e3c3e582710172055c6fd48fb95ce079460a8909129a285451490bb11f62f5260acae703ca25fc61a8037103a305261dc72f178130563a6903492ff079451e890d12a225fc0684ae79416280c500907d176d118648b875b08c124ee3af87830cc6005400980171ff6235e4708b5d11990afe00481fd0e22032c36b8aa900d6235418885dd122e0a4c17c88d705230c4448b875b0dae466c40887830bee17d448b893b031e0fdc2ed909715a213643e5801d05221ff415f81e117aa0c9c6d18a1c927730ec00b8c1491af282448089451302283481a8a008623466c40887950f061ffc1e785d11d0e0aa68ca84d8829f18b4756919b0f060c4460240cb83fa01ac00480cb0c3a053c38682a90bba12bc35584b1a33624ea154c53f0c3a12c483385bb23ce3bda0a7c00903fa032c154861d0dae053c5398a6b146e291c6108b5c829f0024065861d00d612bc2ee85d5001201ac0fe80cb055212bc2ee861d233620443ce8783031e419c339801323ca053a157c133233620443c1818f16d23d32154c61d1d5a0c44870919b0f0616b460240cb80d607f446a80090dae2aa4224892912da26a45398a6b144a28445308a7915ce376446b85430e1a1f2c57e86ab13c60c3c81d82a92336032c0bc82ae95cf3ab48cd878306222eea554c583150643743168bf10af524ee408878307a30fdc5dd41d386060d741d08dc90f96074c76143118c5a064c0c783d10bb507f603588d500121b5c409881f03fa180c3168a83089237640f2892912da29cc5358a251422298453c854323b2240c46b87cb0ad61c34187831108da278c41f82a910ad235e539859b0a862bf45358bfb135225b44948a37236e43b42348b1b08961cd430486bf0596441c55b4449895e44a482a91570e623f146338a1a83fb0024409881f00d623540fe85d5026611242c6ca25067a2842224c5d502662da45048a0d15be27fa1e8c4a71cad07f636b85dd095e24a44b689a914d628945088a6114f2357c3a689e30e1a35fc2d2903480d700243ba806b0f4e1d140fe83df07a110d60dd867287a300241f4872f102218c41f38bbb12e63d320fec06b0e9200240fe83d10c3a44da1e8c00900d61e9c0fe83f10eea1d1439788110c6218cc1e89149002e169c5dd801511e631ca1e8c6330c6217742e58ae707e210d41e841fd83fa01ac493815300121dd43d38ead0e8a1cbc36b8aa51022180c319861d08921c342788973055e1aaa278ca09141619e446b44498b1a4434278892912da29cc5358a25142228dc8768a470cf21a747df835d06063f242a4854b03d2112455444f192e62a844ff41fd8012) (ReplayFast.packedGroup 6 0x292461e89ca86a7112c51c414f8026179a07bc353003e053c5b98a0b0e161c2407b8d7f1bc503de505801f0dfe29943848a3108961c2c5208de31dd2270c07b88f79af2282a1a9c01f0dfe053c5b9835314da19e4509870911ee35fc6f58d6e91ef007c37f814f16e60d4c53687091472112c5408a130e16279453185e106060eac4d78c531986272c1a38a491c4e27f21a9c353003e1bfc53586790e12284447b8d7f09e6291a47bc353003e28440a78b730e16378a1a9c01f0e1223dc6bf86ff0e160d4c48c895d133228244ed8303075639ac4e080f718e2287207bc0f71cad0d4e00f8709029e23dc6bf870b06a6391c4808981139e251463889fe9c8f1c2c1d58943129f27544a78a1686a7007c3848d7f0e261b5c1a989011302280c4a28a011c3a47da1a9c01f0e1235fc3858e4715a2395c5f289d513da0d4c4dd4e578e121c2c02a837d037a16f409781931eb9391e38580f71286275476789ba9c8b0d7c62940f786e21c243858055037a16f409781310f6203dc2f980d89b97076402048f791ee372a6fdca15232e2cba6e2cdc5142d375e5018a011b8a281a68cc54313a92f2668c857a91ef007c0a78b730e161c2436b8de3120226044e78945140e44a4500856391ee19e42b185991791372e00f86ff029e2dcc38591ce974b299452d8a6f18ce29ca0a7cba5029e007c385907f003e1bfc5d2814f0e16473c00f870b029e2e943848dcb1bc628026e5c6d7003e1c2c0a78ba523e2378c506435386a6375a6e2c607127d31c61ac815c974b007c3848d7f0dfe1b5c5d28a29148e290c8f88a3e974b007c36b87090dfe23545d286d7003e1c240a78c709aff16bc5a48d198af2231460a4ca993a628cc62f89ea98ff29243b08a4298e331c45408a79146e033c6344c71803e1bfc38486d718e231fc4028a3898ff235458d4c71803e1bfc38587090dae235c61b8c3b889641ca61bca330ec228e246bd06914d9053e00f881910221e0c3af919b029e1bfc38486d7186e30ec1fb9081204a198c7fd801311ad30ee37f875f11aa1c2c38486d718e230ec46a8ba594de2e945394c718ebe45ca61dcb1b22c930de1f486631ff60054009801711c2311c4664c2195aa45b25d2ca65174a28c260ac5d11ebe176a595c5e121a92c7e5f190fd0ba92b8606a8b1e955303ac1994aa593ba277c34084f313a92a6e62a89b69517281c4ff8b4f1369260e28e84d892ff3cdc50b495b812a427a4a5c4e523ad250e33c84f28873148428e8439012124ee43d81aa921343342e848fba19a3ca42e8481d8a423de23cfc0c11952176c27785d48f37005c00a801311e647423cac4d312951aa61f48f4d0cc6005c00a8ffb00263a84466830917c91a966b78a108ca70c2464145cd8312064c09745678bba399a148c3e707d22eea0f6ca11148e367c4fd406b987a291a00fc00903da007c2b3806b003e00240f6919b00120a442b3c3f107e645b2148c7a70fa23b4c2b341ed80d61f4400f8a0f00d61c0c4f080090522466c0f684b114460f9c1f4916c8523007c53e8a0f0012207c410829114bd12c68858a7083db0fd41fb916c803f01ac380800903da1f4400f86030c6218cc316861d15160fc400a80171d71007e03581ed00120fbc38087030dae12c42b3801f0f2a20422b3c7a7003d12c63ba874307e246cc3938ed3051212c41f9918f1ff6004c3318ea1115e00cc47088cb114a11a410683550a863dd45db81831e861b043e386851de63404287886289630fcc60241ed80d61f4400481ed0c3a01ac380862d151618cc318860322a6159c54585cd0d5212c488445cd8fd61f9c2e681f50e5e149c65e45679dfa37645459135096330dc88241ed80d61f440f642858bc244d20f6c06b0e06002436b81ed029e3b5c1428a73142229e44f18a4709621a042b389fa87a3060c6f642af87ee0fd41574285801207b4142439789de176a157d19b10223fec0098663002a005c3af88e318d22382142d19b10221e0c3ba82af0baa176c2ee84ef09b244d41f4919483eb0eac7a641ed80d61c0c00486d70f4e207c410879b03ea07b4494896d135229cc5128a1114f2278c53086ab0d0240ec1fb83f5177614041b38bd51b5237246e181e31ba107b6004881f03da17746f9912883eb3b4c845872704d207d41e886aa83eb44d48d0912883db0024410913480d70024035828503ea204c1f883f303d907d60358009050a07d41f88abc83eb01ac004828507e20fcc8b681f523350aa6269841f0d4a2a920fac00900d60a1453e8a6914e20fc41f9916d0f4e0aa453b873118e22b142ea85d120a205141cb839b098a01d47f281f518c22782154c4d32366260a142c06b05520a1453446498e8a422a142c00910260a144fc814f14e219e4522854317e6283a292c8131dad0aa600482a9104201ac230c3e907ce07b220fc9271da50aa60358a7d141e002451182a90c3a207c1d2828513f20c247fb42a980d6297c5078a7d05232dac511428587ee0fd40f6d19b22d903462ee85d881970e947e2838d0e5e090a035c00900d6032c410814f01a2299451f8a670a8632fc1f289f306121e7a068c0090196034414283df03d90a1630e88210ca617c448d8f6b0a7a3f820f6c0090196208406883e5029e01ac46a81ed050a1c3441083e5029e1b5c1488a731422291c4fd856713c5))) (q (q (ReplayFast.packedGroup 6 0x2cd63b2821316693b7e79b87d111a9393689491329c8b1d0c7694dfb9f92363c47547418e82424a6bfce1314f904263e681089a0723543e54c858af632142c04c31986227d2666c5b30af646ac2bc4c039dfa296a5f8c7c31a3a1502084c7cf02112f96408919b0f06340a5d4ca271502284c7af89ca96bb2bcc132454b8a96300a594c5bd15db0dfc3f042afa16a1e94395410981ee04241578a6b165216bc5ae88310ace1f844e4837106f6034c4fd89e322822bb25aec5af0af603dc6bf8187905a14fc0c387e096530abc5358a73021203dc5238b5d10622ca44188a6b0cf216e43f0837103d92d76157810901ee2ea45238a6b14e620b458e8b29946e161c5ae4b1d905a16e43f08b1d16512ea61578466972316bc2bd8d2f10362fc22b3c8310b7a0df43f042af821220b42b38343055e0dc4627837b06fa35fc5688b91141227041d58ba897232b444a98b91139e26d40108a0097232f9477989d492a727744e1802114610abe2b38109105a03dc15785af0af635fc29f8187963a19d43368171030e06fa157c1090ace03dc5c8837506ee0abc50489cf136a008450085b91c9a2ca2157c56717220eac1ba832d055e254c76489da855f159c5c8837702120d0c07b82af1c9a2ca46fd42af8ace2e441ba81090b720ddc1a18dfb16f620b45b982ae972304242b383431722282483e89ff13ce33341bf8ad122aa273a666ca03141620b407b89b5199a28042dc853f165219d456d919b03121e0c7a64b918ace0d0c5c889f514820c2456189c306fe23da5c8c567172228744f983091c8a0dfc4a389da9c8b0d0c51f8ac313812e4608485671722391450b83a51dbe0dfc4a74edf942e25444c6890d01ee26ec76f8a291e822dac5244edf905a14fc594867515b6466c0c487831ff5312656887ca963b20b429f8b1d0cda04946244b29905a14fc33a866d02e243340df809501262ca43e187c10e921e4a5c8c109105a191407b85830b7216f476f8e45121a26344a88a1717223d045b58f789e831b6c2258b73217139165688be48acf042407b8567141220b43f085b91402112c2d78a030b7a26d42c18b3080430d7c0104567821203dc41687e10b5e159c2de85b900a619ac7228a65138629047c08a309c8b0eac1818e45138239ac4ed4e4587560c0c2c186791dbe13cc72289d48cd70bf4132826703b23ef40ff8421057619aa2b3c1091e82159a7bccdeb147229244e58ccd13f93d0607b882d0fc216f42d785b90b0639347bc8f41123a25844ce8a1f13862dac53a4f79923225744cc8a1d13822dac5364f419bf63b7c1ad8a1716ba285276fc9b916ba26ea6fdc30307562c046fd8ecf942e26dc7c08a149bf70c0c5d48dfb139539364168b7315b6466c1fa83f70971159e08480f7105a1f842de8ad10ace393473989fd136627a447e897d12822daa739c345069226da726c3ab16022ea44e589b71bf724e44ba815c8acf2b6c3c183f90ace2f2a1a7c309069e2b0a6c3c30913d239344d94d038b6630140c7919c92870fdc7fd410982122b6c3c18b731032466c23384b907d2112225cc013002e301c4c1807109de3ec2084c4b90212298448a8959132a298c50d894316d626fc71389f119e70d140ae4b6b86b605724a1c943021312e40848b6b142228942ca85d496d712e414249afa20a3d023aeca151f46288225cc10909720d0c1bd837106fa068c3ae8a6114b2281c4ab89d88ebb2b443ae89af0af61b142ea49af8b0616cc8ae85e1135d1d7676785e11dbd12e6084875d0972250e52c8a0714b6250c51e4b5d8cf2112c36d8b5d1ce61a6c3af8d86897304243ae80f7105e1f842c184b9141629cc532910514820c0c2a18f468ebb03dc41787e10b6617542e88e47118a16040828bf700e201bc1f08bed09a61474288875d0f7112e607b87d5097244a418191090bc22f947e744b9905e1f8425c806b0bce2f2c3edcb3b140512e62c185bf1ef237145e58dd6821333cc41785dd097204248b144b98bba3d02084ccf3105e177425c87d90fb62f242bd8c1509de18040ba81711ea6378c68181088f6f37ec51344b999e620bc5fc85dd01ee1f643ed8bc71ea63dec4178de3097231945b544b9809e3bbc25c85370f6e123c133801d03fd3d7e18189869bf7261c4e54cf39ebe33cc07b87e10bba37ec7a98de306fe0422679c5dd1e82177467985b71f0737ec0848f53a26a2842679c5830bba3d4c6798dfba3be2982679cf831406284c6eb8cf31bf53e0e5b58cf31ef744d45d9ca47176627225b5cdc516d63de6523905f127e28da7afc0f71ebe0dec1b8837d1bc6304c4e789b5210a279a7afc7e11dee0bf40d18f538b0617747a985b30b6e26ba7a9c5dd1bc6280c5098dd70b7e3d4661e89b4821344d40844dfb976626d26e2cc2d14d92dae6fd8b6b1b893d0650591c714e53bf652c8a6313b2297462e89f09def3bd477b86009deb13f477a4ef782ee05c42104ef589ea1f0a779c3ab18a526be6f189af14113b7e6f187efa0fa1fba767ca4715a22f945354ec399e2049a75cc6e313b53ab682f90ec81ef007c3e680f6935f378c4e78a01136a112c4d787c90ab130b651c8deb18593a465058a73220a2f2a73bc34706be26ca096cbed002604b2733cd5f1449391e2ea85d1118a42b26bcc2dd04691bfe508810914c101ae03589c88bcf) (ReplayFast.packedGroup 6 0x22ec2974fa394b229845168fa314b915d61f58574a21b4434512875d8eba2872886cf5b169e2722756c37516fe3ab2885c20303c20982871c5790af642dc23e90e28b3316642ce89b8a1ef15e42bd88c520252dae48a8959132a286c5308b6b137d43d65d589faa1e30e84754454d8a9a0c92876cde313fd438e3628c298bb630a42ea50cf950227f43dbc3010f6d3c362bd8bbd0f3e3c322bac62b0c5e15d41358b16920f167448350c38c5618bc87150bf83f21aca85bc5790af610dc809c6c50bb53d1e2bc88c50ba13c362bd8bbd1bae041a1ebc2bd07ad2dfe07f8b7e9d5b16dc71383eb2025339671380ff06ee18ac8488f04985b0e141a041c1807e01041a0402d8faa046c61690b7185a28f43e68a470f9e28fc0168c67148500b6616802d14821f3c51f86790faa046c85f89ed060207044ea81ef0dba0d1c0ad4c2d805a1f5408d83df0f9e1f3485f8f470a8630b452c8ce513e130b62a1802d0f9e1f3485f85851d5a17847868b3b185907063e6882f05fa1c2c1bd90791dee429c32385d500e601bc3a483c10296422c3e1842104d6150457a81c09e8f296c5328a73220a27d42a185851e8d30b66168baf1f3a272a786c58513e629b43038eff13823e742784ead8b0a150c82f8f0d1f3a3ab285fc02d0faa0f6408d4f0d93f63c344e44f4786023d1a85ec4d30bb142e654080cf14e629ac4f18c9713f542de1f8881923360fcc7fd50b1a3362eea719c3ef1d41093e2368e328097212c429804b03d6093a016c7cf005942660cf86549837069c6fb8c1aa0e70c041a28ff897670fc41f985a685072b84191402d8f9a467c3e6802d050641cc28a851f2172146c30187d50236426420f8ed3028a1cbc2ec85dd209e29845398fcf176632e48588a36a13347ec85b90991eb6338452e50b98c0629d45248a631bd62a042f0893f219e28e4858c5bf0e1212cc21d8cc285071f348cf87cd005a41cc3ea811b214e462c85887cd050542de532910523f9426684c8a1aa14f134c8bc841ea10b298c5408d43107941ce01690730f9a00b43ea811b1bae462c8428f65214e42c6067905f1005429e8c682838506287c84fd10517550a0e84f90570505427e84f8a1b15be297284fcf5b213335445104f65a1161d2449386471a563d92842c4c916763fea7aacf55197141360e1816f1ec93dde5368a7513ca35046308f558e5e422a6ebc093029617542ed84ef1a562fe4300839d02ea36346a784d9003a0a326a7c4d505120232016c7cd0faa046c1f8881908ce466c6a786030c66004c3318017002a3fec01e802d1bae351449f90590e1216fc5dc4d4f87e22dcc70883f30026005c46688e311e62f12230c82108c12cae7e2904c919f20cc17a87430ef21eea08dc2050236233c30e86031a9d233e1028a71119e19e45348a5f0fa22cac53e4e2d9eaa336c2b58211133d233e4678205823608147168f7699b30dec66c4e2d8c3a180c716880714e938b6301861d0cf2201c7164f779eee29042798a0a9eef046c102861b0c3e180c8428a031e9a3ddc7a68a031e6e0f845684f778f9a3ddc49f8a009eef27fc5088f7717010b1e2dc82c6a10b046c102861d0c064212335c37b0cd6003a842c4f3100e2922841ca271d52272a5c0c82d0e1214fc5c04e91943a3aa44e04205840a1f3474886790f9a2aac33c87cf23c541e641782fd1a3e41ce0cb8640a0df1f3489450678f8232ee65d87ba9baf169c6848987177508161028a0b14b6384c3e68a72840b046c10287cd20ce41f4503912920de284c5d789b51f3a375a837c6310c660f9c7a650678f9a13cc832d11b148d41862a88324a0b3004c00b801511c140de1ad89b29c9b1d0c8454205823608143018e4d0f9a40d64038a809c9b0814233494f8742253a102c7e3040a39326f9cde111d52aae3e78a08840b35bc2a1911a8237042407b8a71206e046c81a867914d21a0453b87431066283c3e88a7d07561a143418303148a150c4b489a5124a08144e38bbf146a161c5828df30bba43342ad8de105262aaa81dc2f703f22d1a102c0d31dd20814194411b821240d4511810914e21a0453b8679021229a450790370e8640ec08d8a7e9a2b16ec29f8d14a08f214c42b883911060334192832906b207ca81dc81f1dad40de0848a0f14e240d433c8a690fa235fc52f50358212233e4678a0e96c714ec5b1502f81aa178c2ad4d938dba364a42ac76910a940762cf8ca4a02718bc84c4ff58b563fd2807c645000502ee18380ba9ff30ccc07680eb208d074e01c81d2920f0d6c4834031966e00c257fc50f15fd306e5ef8c1a8a1b16ac286466b906619aa6c6c14d1b1938d60508e349d2f161c74b4f5f8b0a3d7a72bce570acd32862438ca0989f20bc6274f99841a3e62154c63105513c5636e8f14877317dc1dc4fe580e6459a7f0c68120752d3e2ce8b4e9edf18b47b749679066259a7e0c6f51f813f4e1ae823e8177151c05d4b9b90562e6a5a0c22d16813ac64148eb09f7b1a148cc4fb18eb6430a7d3d0bf17c530be29f8c2e9c6f0d8471b4f93880a39ca5c8c619172137964148de49ed718747b54ab98a3e2ae279ac0971e693dee407900e80cb0af40324b4786f22d1a7bcc0d50bc63db2207c09f0142103a7afc0d50bc630727a0c609033e194277ec76d10113bce34086d91ace3f2457e885310be)) (q (ReplayFast.packedGroup 6 0x239c5174b1391aa2c4c61d8b6a92a741a43b089528c7b29d45248a3908d218f25b5ca3f163629925aed09b14cd2c4e6548a308cd720b4385866b1652014a473ceb914c9238650f89d11442317c4f448d9a15237121a2ca2714da27f44f283b5068a0c0462948cb8c06186c30f8ffb20b224fc331474b9a1211cc0a7802120b1167615d81fe8aeb0b4c3e045638b4e3fec750823d1a110e6e140874b0e5508ce1c28b168203150c4f6408b8602022a016c23108110036016800d0c5a04241ef87cd020220645f290e0820302546eb400d805a040400681090c0618ac31787cd0f9e0e6c2d9882f1f3a1c24119800f0346435c8528de305ea44ac89489cf1412279c4da86dd18be167450687791aa90e6e3e787cd005a0034084862f0c5604041cd81a31bc6158c5bc8a088ac7068c83f8de3225624044a28981225228044e7856314110e6e417837b001e0bf438585b720ce014c5ae423386e20f841359008838307bc0ad40bd81a60ca2006c101005a070464b800d0b6602f4315862f0f9e3e74384805104662c4c60d42338c5e18ac00d814d00262ee45d38577199902f6016800d0b6602f40e081011f3a438a006c0bd192e0704080802d001a18ac3178b1304660f6c8af423396d6239c47088cb11c623642ba8934801b1f3464b81c1020200b47238bf90f9e0804006801907ba0f6c11981df0736176c64288c5020e16dc2bc4ba5924225944d08ab6965b24644ae8999156d00363e6802d0382391c5fc80bd02020f741ed8c05051a003446f919509063ab2006c14d001a3ed246fc043007e160205ec1c1020200b446f85b31f3a02f4315862f174a337c5898aa6817b15ec5de90b7017a00641ee8106817b45a405e83db1b19237e3e68c970382040401687cf165a18ac3178ba519be237c589c3db0029237e58985b711bd337e317862b16d70f6c00948df9196233449a8d3d11bd2cb60168e4717f22cb45b5801d0512429c100848d03be42b4119800d174d2dae0168b6b099a1d1c75691b300852dae0168b6b1c8d325e016810106f6325c315862f19be0dec00782fd0e1616dc029838504c9325e01681010f9a0dec0e08c97005a04041bd8cdf8b663e6a64bcc971c8d333606183c301b532e61a48c54992f20bc17e870b1ded2cb60a683dd07b62cb46024b6b8c0205142ed8c8509aa00fa0e0c3d9020304043e687cf16d6070483f8de3239e068c4ff89e70cf23e8a0e0c02d0202042430187cd16d6070456887cf0c5e18ac3ea837f192e235422489af144a27ec5dd8f55068a0cc41798cb8992f325c81a4cb984062bd264bd04f226a1cbc2ee912921120b348d08da504d23f543934b6b8f9a04045b5907f21da3d6c8954c2d81fe0ddc6164b6b8f9a1f3c0168101021218bc315837507fe08845b5834101fe1bfe22486fe96d70ffc5b591170dfd300e179822104c92dae07f8c2c8383201c5d44101805a04043e687cf0382180c315862f0ebb201c3ae8a8083fb28946088b6a8383325c3e687cf005a07042d98101197242e40fe8c02992f070401685b3192e0fac8614c978b6633345de9090974f0b641ce4ba589aa457c3bc8dfc96d729cc4f181cd13f50706080802d0faa1f343e781c11f1204b47c386030c5618bc403875d9eee40320e0c7cd0f9e04040168ce5026207045b5875d143d2dae3e787cd02620ed482a41c18f9a00b47c3862b0c5e0fac861915f002a004c3ef81c08f6f1f0c3dc82d505fd1ece5178a31186e274c64b89ea8aeb1b8c62f4131939229ac4f18021146d04b65358a3708962e9a080c02d174a040409887cd0aea2a044fe8b6b0f6e18ac317812c826304040168ba50f9a15d43d990ce820300b45d281010aea2c845b5412d8b660dfc027812d05e6413457a8ced02620b5c07c904901b12dae3e685b31e1a2ef42bc857b06fe375c23c80f917da2a9c179821b15e907f62f081fc820300b45d285b309221f342ba87b316d632e4315862f02023d6c88b85a6820327245128101051242246968927073e3b9265ccf65177a15ec6eb8bec8f671f342d9837f009e1ecc7b28bbd1bae04b23d9c04f0c5618bc09682f3070a2bd22bac5b30aea1ecc1f58bbd020a2fb260dcaa7020e337a080ca7312522724512896d0b3a34b41cf83b1076604043018efd10121dac60d41018af642dc8b4810108020b647da4ba58f9a2e943e78a6d14ea28e465c872f211e00b47c3908b1da618bc80650558fd61fa415f873120a93ab685685da974b2e943e787cd0faa3ab47c4c8d51f12287c4fa8fa314e53e2646a8f551f121d747d1c301076a0d143e590610fd53e264f989eb1aae32e27aac9291f9e28944fd8a37135225b453c86db06020d14198815b0f9608440f88d9b17f63e220fed16f18ce07f2756c70b0f9a00b43ea87131f0e18ac317909f1f460dfc5b58f551d59427e50f909f14e53e8e7d18f550992445e845910d8e5e413a7aac5e11756285450e8f550b4d3e8e7e78a37177619e436d844b05e60e1412f81e10d3d3e1e7b291169d5b24a44e48a6b144a28dc4d48ead0cf21b6c22585df0bc634b41d88d8f0d353ab64e48a6b1f0e28da5d2c7cf005a0fac3e68575222e2e9401687b301ba0fac3e68575222e3ab43e7910d1f451ece2ba8b170b02321410e85db07da0e140a687b28aeb0fac2ba90c2a22f429c6eb8c04a21f) (ReplayFast.packedGroup 6 0x1b9453241d38c5a05b454182c10c060fc408d838118e2074c8cf82bf220a17843a0438182da007c3c1863110260b4c833416d8c6618c40b6832f8dda123a119ce631bb105b63198fc1180a0fc41fa8dd70c5a2b441c0816d04660cbc5348a1d21462702197c67b12fe3cdc4a7416d80aa18b42e086330c623d740e1816502da01c40b88feb0bb20cbc69b4dd7941e28345048dc59402304c33d8c1e980b1bdc6024da584463c826aacdab156a3da43274d418cf635ba433c6fd10cd34d60498097091d34be17d87ba9a5b20844084c999932176a689c04f04c133b61b9804f180533960278f1899bf02542698c06999b0e0c12f4ca983f2097a64cc519086e30a261dcc3b14152c7633d8b1d1add137e27284df0c9d325e53c867b14d5323602884b6990b2f8c2e885d5099a04fc49390ee985728f46238a5890c30bdc43047658a4e30aa0e9d13514e624a44d48a61148e28dc53c8a2514221a0436f846918d21afc3b281d298fb1b6436f8a2e98e329cc49489a914c2291c51b8a791422289423486df0d023a0c35f81d38ec6074a627c2f904ce0aec3de4c3b875629ca31ec62d012e12244ad900b0c7905260a48c28986f12243654c1b87d2124a4a9c95309aa122c1c2829a92a70b644a94c1992b6123a608cc1107ea08947e385190d9d30461fc8c058f223b2a5f3c6310c66124a5f2ca7714d21cc453e4bb98dca1b9c4e94b9d844640a25c8c47b09652e2660a84d9185201c45fb4b7b831e30a42ed84370d952b6e3bd8ada8c7b301c8ca863d23d92dae0d389b496bb18c43198016963b07a42a548fb8de623ea58bc2d50252176a589c7891d952ab61128375171126ae26a8c0692a71e24396490980820fcc02081090de620641f8919b11f71dec7e3478f8f1e121436548e7845a1b3a394cb9d002910e6394843885b7065c2474041821201040cb86f3091e0b5628f85230d950b4616a82d10d990ade16b82db0d99042e5fc8d2b051a3ed2020c10b02120104379882d0efa14e409487c10f720adc48448e1947e27cc54789c091b3122469748cb8ace20c42dc84bb19b201423d9c9e90ebb19ec487404182160424379875d008200745ce8015030b052c614404182160424379875d030a0104465917d086e1eca465c6f30126123a3d9c1090de6042c3ae8185072e1b2c0c386d10ebe1dfc1f6822f10fa20145bc475d8ee644dc2b1c2810e921c9a1cbd0231a5d06160a683971589042e08486f3030a006400e8b9d0ac602543be8b77022614ac365821f045607747f780550802042c41787c10832105420887e1073a3b0c2e1474b8d921ef2394ca610b0a291a323ca1b19b627c20c2c1090de6158c3be81290d96176c24281848ac71f3408486f30ac518f628e851918310e5e1cb8c7c8ac7123c1ee8dd6894327a44fd915921e9123e0c3838515ba1b3221cd05f0ad6291a020c04100861b421ebc017002a237a1a2c30113e50ac651c89e5139600845364279a03208a2119ca211a6a2d72102ca3f14da415c73141878da22bcc36541298a3a146436541138d9a14843684109801a044c5c8881b0c3a04241f883f30f9e119c8cd8b731c22005c0a780130cc604a4471887d0e623184239412d9f2640da094c3f307e238cc7fd8a8f1a11044e00687d50226081430c810882271f3c00681130c3216bc69781291062313c30c857b03260f641ed90f7180a06f428986748253003408986190b5e15ec3e781290e12061a094c113001a186469785af0af61f3c3e68f47118a17742f990cd0bb609e40a5812921ee21f439488e7025a35043f583b511c104a600681130c3234bc46285db029616bc7a385f31c4e06fc41686750a720fac6024113801a044c1ec81290c36187c3e783db029e3fec3318be71d4104a6089800d0f9e313c08983d90f9e1f340068129025a395c11990a7226e1d2484583dd16d508ce473863d1626254c4ef8e7716b904a608987cf0cd60032089c00d0226187c30d86030f9e1f343ae8129001a044c301887d100e2de2094c00d0226186c41681290b721c2429f87e11fc63c62094c00d02260fac46541138f9e1f3400681290872044c11988e7025a350483687b311c2112c60889ab231108ce089800d0f9e10e43e6882d0e1621f40298b79046617cc86682f9100a1d7c3dd82bb07ae0ac4130839d0296410a119c87d0e1620b42ea814b23761004821867105e63232089c00d0f9e10e4094882d04660d1429c81130942177424788d8894314e404b882d0ba2344c28e9002891f20145d584a122dd117661b8a3082271f3c3e687d5026211742de811288bb3f3c51b8c99148d10e63848b1c868b1f341f6823307d6005c5dd85a7002a40340098473114a00cc4578c70846700341f6882d0f9e1c2c1f5887d163a08cc29c8345029a46ec25a8673162e17bc866821d08ba0be421c87c0868b17542ed90cd05f22092119cbed046504a63e787cd001a429c323874b226e0a043a48129155a422c39383d3091e1d7c617856310fa04b4402834490fb20b43858b288ac7429c2b188fb05021d243938bcf16f11d2e3e7800d07d60fb400b8bed04d6123c22d8233068230bc1bb874a8c8f01cc2f786468e5340cc49387288aeb21f42ba84008e3f1a0438f4b79949227f454789ca96d734247fd90591d4211cc073858b01a60d247f948e796f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4142253c6d702da1dec4fd8a6b1dba2fa437289c9146e013c23f8537178e12da1d1ca83061e1aac253877b0746286c51289e918ce287478b8203212e029a1d1c77b07463c5c1018cdb09410e8e1f980c107463d6c59b85431352325c4fd8a6b17760d4430485011286156434f8d3b0aba0a946d58a97060233dc19084069287112c7e08a368747298456f8a58861f03040b6830f102e0f7c40883e915aa12e2187c30f018205b458983a315aa250a589cad507ee4204812801311c52a960b68ad487470c3c0b683a315aa2a9434080c10a860fbc1fb8d6f1e992a96060816d154a2c4a156c3071e6d0a36156828c861f0e8c060816d061e046c55ec3f318410c3e1d1830f148627dc1808ede861f0e8c060816d061e24344c6895113da285c52083510d020c045818abd14061f441988d6f147e31e410886d917f62ff255ec3f315aa3fea187c3a3157a2c4c340830e9627150c6384ad394b642545034abd818205b455e83f315aa3a8255ec16d01820e8c4798aa587e62b5433147d788de1f5a3c8ca5b0d021e424d5c7151e6d254e52d89f111e71a0448748f1844a40a241bc03b006e38ac4a847d78c0a398a3c8ca3d140e367c4f8478d942e288450e89ff0a863502355c03b006e18c67ba89508a133fec0098017002a3d340a785431a82238a254c735053a1a72214c21f022508ce3f985d083cb28d42258a6881830304084816d1212024c3c8881107ea0f9c3eb8c188183030423080c1144618c452f8a7d0bc20fc447841d39bf2271a060c3f101820da40e9878d046618c40b683f507ce3764726881103ca26bc254859b13e210a450d43698b36281a060c1d31c9a05b41f8863103a61e341fa83e70466376440881e5135e03dc1698093012e14242548b2b0e5e422485a87bd106e393c57280dd018203e42ea83690bba45845978d87066627a2254c78d1022079407b8fa705a60b741f383f5012e27ec5358a250d560c2433c86d906a20ccc06e8b090af6123425484a504c22f747f4450982da1e341f3881103ca03dc508912913fe2eb450382d30126025c84490b50f7a20dc727852715ca195c07c8b6a88530c241c141e59a6a1e9c84541d387e218c40b6823311e60f9c3c183f503ca025c21489af01ee0b4c16e82c10a12074c4a98aa513d1254e1f8816d03ca03dc3c182330c6223cc16983e7012e10a41fa82c1135e142416e81d306120e0c1428a1a87070e947fb41d381ee024c04b89fb144a1aac184835106660374584857b03a6123425485b507060992284ca07120225144c08a11225228344ff89e7125e1f9c3408351198a1cbc39b87390f7a211c42d88530a4e21bc44a86570c9e067c0d3885f01e21d8c28491b5066d07960b683f10c621e0c16e83e7012e024c0f28c2902663c5c47dc4490b1923ce1f38dd8906f024c4d5808e83a7006c0e944298b06454486e857b08f22e22119c561085208cc1f8811a84671584214863115060fc43c183e707ea26bc11982850c5907465978a2103a227a2316c543140e27c450d8309197e032c52e42338a86158416089a9125225b45308a1113f62894184835106620ccc3048f67042203ac4cf82330c0a217c42c862d10ee214c1c5c17f071507b653c868103d91d0633c8bf28c1318247bf44298c621584049809702da0fc43c883e707ea0b740f28fdf0ca60b7404980970852254a329c4490c67325c0f6463182da18c21e8c5431d2a2cdc52d8995140e29643a086790ad63dd457e83d08c631e0c56943a382da324a1c5c3a3080e0a541c5462d80c2177c56481c917a9079600d86d503a710dc603416d8c6218cc0b681d311f604220e9c6330c6205b400a8b5d002613243168ffb0c06074c0f28bbb11e6198c00a8013008600f400f85850a8624fc2ac90590876361425b41e582da18c431981d30cc62af400a8b5d002622bc45284c90c5a3fec30181e5065a38cc7a6865307ca169a329c3030b0a34e41ae83a11b8e3dc41928c35019a03bc4358c791aa907963f186310c6618b47fd8585002a2d7400988af114a00cc2a186031d420d2c180902f186a03ac07687d1029e1b646b38ef31bf5074e0b6877b17cd05b60b681e503a5192601b883685b31bec58941e582121e3431986310c5a0b7416c848f05361cb437c8c5883a70f9c301862d07e22a0c0e9811b0c920fd46ec8dfd058238444d78233007611bc2368b3703ca194a708ca07128a26045058a11225208cc23784691f1a3d04327884909be443a6feca1b13fe384c51246538ca6375e4fd8aa5a2b22cba324c64902d91d0601d8a5b13e211bc236865283a718b4541816d03a6117c32483f10c5a180c11941d38f1a18cc318862d1a92254a0b6c3e70f0605b4647810882db18b40b6801f03a60fc408d87411406285c52083f513da2b441d08f7121a626ec552804f17aa336c179910a8e831d040b683f10a861a964d786a514ba28347098a788d4b1a04352828509fd1d060b6862d07e2046c54182c10c06150c1fa8741124226845108a6f13ee30d40758e2c8e83180c3168a8302da0fc408d854303a612440f28c710d0213fc69b87d10e8134de6b789fe8e83398c23785431d2a2cdc16089030d0235bc3a08a0898e3282c18187d11a05301652f8a23129f3d6c53e47418db22fec3a68063156a22ec54b852f2131170663e8a310703) (q (ReplayFast.packedGroup 6 0x5b414d80c10c3a0fcc1f7846110220a0c56e90e10a3a2c242d8901288c311840b6829b07e6466c0f64461853605b415f83f32336198c7fd88f31c650ede49783d70fd21f9c1db85e910ad0f5e39b873910ad0e2e64a857a83db005c009801511c5053e14d80c10c3a05b40a7881105220a0c56e851d21c2207458485db0b620fbc362414f853605b40a782bf071607b41fb90b087170a6c0b6814f07e642c215fc0c10c3a32420a7c29b01823dac2f8838b15ba053c58491310a3a2fb20a7c38b053603040a78f2f0fa214220a7c2bf071603047b5875f0be20a6c1ef87d1222623541eb86631ff6005c00a8bb31c66053c45788a500661b6435d830108de11b464143d7818218742f88ad71ed50e2e06085f11d0d0afe060861d19250a6e060861d218205b640f80c08217150c1a58fc91ef2359c3eb8609156d0306060810902da042c6484233886e122a0e9c6fb1559042e40c80c081972b0c50b40c1821603045078a5f1afe05b4292810b0182283c52f80cb02da0afc40e8811102e288c4ad8233161203fc0e94233903a08ca060c10b14be030453e85e108c245c2060c10b018205b455e410b819603040b6838b07ae042c40e84a107ca0a6c31e80f70c8e1a945848f6f204203fc19f84c50a22133c8f684930d52077c14782ab0d631d5c3de46a98d6207dc64646a582da20741f2829b0c7a03dc04a80c108fa14642418513180e17442ed8c1517f22e5c0a187550f7a1acc17f825904a20d0231ec095091218f42628f6e8943042c0b680cb07162074408882112b5042e1f7838b0c8e39141ef80cb0c8e042c58480dd07ae314425046538dda1b2a085c3d70716032c060816d08fa148428c84890906144c2e885db07be007c5fc8b97028a042c3aa86b30f7a07dc17f464787ae1f4a085c0c102da02440858ac487af2a941c542338a3208cc408438b82da032c060828307d20e2a1e8c43b0abd0e2e15f83d702da0304065828307a20fcc7d38193031e2c242ea848d0bba0e2c7c1462d8b46166c4df44938b922f221ebc2bf02da0304065828307a20fcc3c2865307d2064c0c4818f1c1a15ec2ed85d50b92133430081750c8e44541018e4a87a305b429282be871703f47b142bf82da030406582a985060a460c9818f19322c22141c01307ad032e0b682bf05520a4408d878510220c3c15f82a902da0a4408d8785141e297c54180c10ca60e2c4fc8a2306120a0c0658a7c85070e2c329916d031e1e1450785db097e0f444fc8309144629142a190971ebe2aa414143d18fc63f3a141c3a106460c944d28969124a359c6af89e1050607c40f48ae10bba214c58f88391e36087c5a9843085070a0c2ac430f89a62b8c3ca896b11d21b32148c16d057e0aa4148829b8f16134c3ca872d1e8a006466f429185220f940b680c1057e0f44148c0c105520c3c14d829107d21e6a1c5c78518350a6e15f830f05522a0c6ec829b135e0e2c1428492871729845128a1113f60d441c544938eea18b214dc2bf05520c3c14d816d0f4e1a9214dc29b07ca05b406082bf05360f4618782a91f4e42041fb8f6085370c3c15480c110020a6c3548a831bb226bc2a183d1092627a450e874113fd124e249838b06a2375a1c5c543166e375c41b87d70c120c2419888c11ece0ccc1098211152e03ac439838b1c110f464f88a590db20f42249ca071eb6284214dc30f05520afc060816d0f0a124c40883e91f4e0a6c36687a78406191e5688a891c42191c19885e113d22cbc4f3429b8f0a1bd437b87a709161c9c14d879183ba08ba352c7851f4e3f7a329c78507ee124a1e8ca5b140e286c1e8830906a2185e109833085530afc15483f3061e030426483f317760f7c7ad8bb2861f0afc0b68524857f0afc1f2830f0ca6419430b8653061e07b43528a5d1c2628323c7cb4703b208d2352c5430f2217843f58c3b15a232fa0f6c1ed14e5194e1ef82be8c2f0afc0b683a28b1b10dc60a44a7869627b21d2c8570d0e3a8a1c9c857155220fa136c839107e214c43a826d074e04dc1c943a38ef634b215fc30f180a0c3c2538dd90a86129c15f830f0d490afe253830f1bb20c3c25383a30182163430b877b07ee3f1c3c791350bba0afc2f091290ca6286c4ec83a506ce1fa4397873114b2101c7ec82e319961b2a30bc6ed0891163618784a70746030430b83f717762c5c099858c8ca70fdc6088aa28c2f28442a186ed192e35ba253c3ef07470c3c1d184a71bb226bc30b85430ca60afc0e88a0c8ca737644d786170d02194c4f489ff061225fa329cadf1eb62b4a30bca1114f242544fd44a787462a0c187801f01822004253890d131a254451e9109148e27b450b8a4314820d443408cc50fd624bc3f383b70e5e1cdc42b806310a621b446483f31ff614043c0865310be185c1098c3901e20cda329c19f17b23ebc32b44a7861e128418783a3094e287c5108681060225fa253c4a71eb6254c52e44a794f223cc53943a3861e03040b683a312b61dec1fc86530dda2dea1d1c30f233e1dec18783a3094e3c5c1018a89014e1282253c0c10ef60fcc36b8fc7094e250c52e89f714ce2fa437386e5138a277c519804f1625250e4a18a1b18ce2872589c47f0a6e12dc21d8f8c92871dec4a14adfa2b22eaa4a1c0c107e61b5c7e38f5b0dae05b452c8bc50dce17744ec8ac50852) (ReplayFast.packedGroup 6 0x40344038805167a237c05a8b371ff622d4004876d115e00cc3088a97099200f445281cd20b214fc78c85bb1e6e3dd468486850d0603845f541cd95be403413c916d03da11cc0e085a70dc22a9c402876d167a005c00a8013006622bc40388df166e3fec308885910fe217c452833706ce3d9c74b81ab10a60b9c20640b595be4034403860316ba005400b801304f245b40f6847303821b845538adf201a201418686b90f921f1c0e688df09921db43af8b3d100e2f4435a8043115e00f445280330c223dd445a8a9710b202d4004888d10de265c077833720b214fc25b90030876209c85d8431177617a42614337808e390a186c27922da1f1c0f684730dc22b7c80686bf002e004c00a8b3d100e22bc4528033061a3fec236861117410c3656f8b532019073613c916d03da11cc0e085a706ce1b845538adf201a005400b8013008622bc452803317da08346be833706621f1c3e4830d100e2ecc40286bf0c0615a40c1876d1ff62a5c42c857f17d621bc231842501e241642d684c90ab20d941738daa8383005400b80130382231c13c916d03da11cc1b081cd1269070613c916d03da11cc3708013002e0054464892b06c20c0c3e888cd0cf20702464cadf201a07d45e28015002e004c553827922da07b423986e115be403445788a5006620144038b3d0eda2f1c1aa820d21a60cdc5c687c7061a0c2c4d38311030610944cf88490ab223242f08612978f005c00a8013126b0f6449a41f584f245b41de81ed08e60d8400b8015002622bc01988c703ea3cac4024bc595be403400b8015002622bc0198805100e2cf43b6860310c618445ae4bb396ce1dac28586c097431f1c1828307107e265c431876d0d792e363e490d296f708341aa86e10d7a2dae3e3833083db07b458946cf89d2387c42941ed802e00540098033114a22bc13c916d165e169c0f68bbb08eb0d740ae41ed979e237c264827922da2cbc2d388010d9e198c5e881ed0e8a0d7445388270be200243ff87bb073e11d2367c015002e004c021826b0dee2f3c3674b5d85063fea5a9c807166f180c1414b2f965e132456f88df20192cbe56d8ffb1f420a0a595c53f0e1a12ea56dc27922da005c00a8013007a09ac17e8adb04ca0db41bc8ea11a12039c6284adb84f22b6c00a80170026010c1358b1f8dee1b4258ac2fd0e1a3352589cadf20192c263858b1484f3005400b801300862c243798278961304244534ae38b722b8a56fc0c1114d2a9e00a8013002e00f4021858315be2a9c7fd85850992161c571905895f307bc7894ae38e123b9a553c0170b06004c00a8aa695bf005400980170b062a9c8b685891ff52b6e00f88a695af01bc1408f848a93152434387ca91bf005c00a8013100e2cec30188df1ff514366c18cd11cfe35ac286885e9287178454040f9a0ce250c801403f81fa03e4394803e95a71d04168877f19752af62bb8195030d2ade2d984810df22ab62bc82d5030e06542be4aa596ca383407e900495471f241b1832495133c6404a8d590cda19d40b881be935f20c42dc8cd892ff264406089ac92df149441c496b8c0e256e4fe8953818227ba4a1c54100e60bfa497c0c1137923ce51388e381822862443c78f10e703043c5481d9b6a1dcc26b87248faf10cc78e47a78a8628f23cdcdeb018211ba3cacd5713f51e3e6a18a808f17293452a873114a11d2e6998a3a8e830b445c646a98c4a3dca352ca2713fa175c540464794363c944f84641876e295a31ec10914ad18ee1128af88b33166451685a1137d18766c483410c4a18841c2453b8f963b64195830710720ecc42945359e361a1c39f45259db20c1439f85178d121f2a284c12909b112e60ca848a8943099413182f703fd0bc65ac8a8d07c62b7207ac47b08a612da06cc04f06f20bc417e9039168e09ac0d880f500de0ae40fc84210b9a064c09380d91eb2128436484a5189d128625b87a11a9103d602782fd06f240e45a3821f094206c45d082f100ea07fc07a8dcb08f6114c25b84b90842064c0b9812689731e8481540f586f2035c07a44a180e201cc29d81ff08aa1d543a584b689270de4027878f04c9122e31d80c10c8111be2a18a3a85e3088c178826488d72f6c52a40f581ea06c467740ab86c60c1c05544618a2e148c33a43b7876e1f84416804114261f347178a80876f0dd41bd8a5706fe27f41808a27139601048788a12842f085c443888b17d602142a4860508d615aa1c1c10914090d4e2029134857f030450242a982f60cca14dc589142d053e1a98a6c819727a44db830901950306060814f0c3a2b6c084416d8e9225bc3dd414f818218740a7816d1dad0a4629a8cea83a30d74512414f82da466c0a7829b018218748b68291029e0a6c8b683f3141e0fdc4fc8309148a150c53b82bf197e29c20a7c16d23360a6c060861d0552053c230829b03a207b450683f707d227dc18483831441074614d81d1076e118415f829b03a211bc24583e91e9a198c84a8ea0891727fc50f909513d111be1f283f70b4d0ede7fd83e9142d07460a7846102da0a6c060861d057e07441fb84b9102107460e88a0313da0c241c1c0c10c3a0e0a0e8c4051df60edc4f389f50a861014060861d0baa17740e843b78b12150c202835116da3a5446083b70182187461485d5084617744d38cbf23990afe0b682be88c3))) (q (ReplayFast.packedGroup 6 0x10a4394862f018201043ef8b890af5098e0848c3f0b5e18645a4879f072d088e08480cb03a61bec10f82230291095608480cb03a61bec17986ff04c6087c0a4c109018201043e6814916ee408c12a85fc8dff0304020810901961bec3e682511e421e8c3f082558b5e1bfa065c1090df6030402087cd04aa014c065863386ea089470c8b9f126a0acc0ff40cb8196272c0a7812d9dd22922065c63315a2032c0968987127225d447a815c819727a473980ca84ab1f345d481090df6030402086ff0b7220b429f87e1179e1b3412a87c0975303040208ba88f3f23643cf4c3f8f9a030402086fe829300640a480091ffe0b5461f41498c5e052261fc1291d59052600d80950291032e06589fe9877121c3654c3987e60022610c9b51402273c0108a08983718d47284c1991ae3f0a332c66516b930462fc891a980f0bd40b34c059abe27925fecbc913dd2fe617d8bf097e719ec5284bed9e5e08a25f4c303139d2f9e4ec8b3b13a92f764ef89d320ea2752061c0c301192f660cb8810979329344de8d3d13ad2f1e5288761149d2f162d986f90902396c5ddc5230bf92e864c0894501092e361f48008971706f4419842096a7275c5a98d631ac203046f183d9139d2de64ef873113b52d4e6b183431ac20d8c4198b5296bb2d744894b53936206f45a98b8b08420bec5bc4b8b93620f841f180090a722d4c03283e5082227945e7908696f343344eb4b6b87c600225a9c1bd07c20f8c004853916a619ca5aec3cb1b612d4e30d89d6966f1ffc208914c965706f42dd8676962720ac3ff4adf94da2b1e0608a4c84530fd411443d187a212da562c19709152af615982fe8c53127c82546278c4e18a2553c523091518a63148008832b147c0ca8008926f229411286f70da21b34089848f1ef6063c64c8a56926b00746ba492b8eee1de400448df9e5238a229dc35903de1b7433c8c610d3e3a9c19384e7088a1f2429d41cd812a0732466caa11431110e5f58443156910c63868430918f1c9c28e872a915f1e1c694488d832e002204cc3b501310ffe04a809707fd10061ce818f080118de31b8008903b0c0465c47ad85120e723a3ce450e8639342b187250e4e00248228d4f158a05d46c64435906610d20e0c3e907ce0702347c4870c5b15e431085fd8afa2af42bc45918c5a41aa261c2d5030d0ee680f89c70b4228d219cc7e715010c3e4018a56835f0f7400440d180ea17f417b91da812316042bd84810b91023e0cb8936811b0234048808f0011010e187872f0e8a2a0402189731425010e1878043035e29fc19c86f70ee60bf43e08527124e298c4528a57028a03444128d3f01b238345bc40d194ae034452b85db0c0640f43274339861e06bc45289fd046e289c19c874515021cbc531874314da29fc1a8892702a626b4496830118e63b6c67b85e50d1d0ce618788a513fa29fc51383510e8a0ce4540430f8ee61bdc021830f15023c4451381af1eb6298a187c7730dee010c3dd82f305f21ee4393872509d6144403a80091d8a1b2c47484d7032e0ee2021c6f70ee60c3c3a2872511de3b143658129043e002402184c300e6231a261c6f7061e1d143b987251d8a1b2c10f88ef025200240218203114a27f453f8829144e0d4403a8ad71686284a021c437008601c409d84d70bee2b1a187ca81035e20d43a387430e5e1bdc452877311de3b14365821f0b22295c3d684c3214e0c3a3d6ca5700121d248118b8b1df11d260a7905a8b231bdc3b986cb08be3b1410181af114a27f453f85a70b211d1e37b82fd0e5a06bc45289fd0ee629fc3de888d04061b2c22f85130a82164606c8e0d13961644524835701ce33d2396c7730e8e1ef42758724835f1bdc3b981af0e5a1d243a3853d0f791d260d788270e5a2a0437b88ef103a1cbc5c586f70e5a23bc40e8749124e1dcc36588af0f5a0022457c8af14ae04fc2ec481d8ee61ef4333865d0a720024642881c8f5b447452b472d8f5a0be43b9872d118f411452b472d85f21bdc3b980710e5a231c392472d85e6002468b8a56835f229439682fd05e606bc20048c997162a020d7c7730dee06bc36648b58e8e14f43dc41af914a1cb417e82f305f21bdc3b9821f04aa095c0d7874512261c9c39287b90ffe23a42758fd6835f29fc4fe8a2706a2080c54088b50e5e249c3d781af119231cc52485dd187e19ca464c9fd0d4a2fbc06280dd01ce049c4e548b58ee61c943dc84eb118d1cb637b877314fe1eec27b87c10a7223bc00488b50e921dcc39688c7915e36d245ac6f70ee61f0429c87bb0e5e14fc3a18a6d11de002451c8749114a27f43668203043e22d4513835116d62f0245ac09307ba0a2a457cf2909ad2296112888d8dee3b1235bc37d0b6e1f82331c77f0efa00222d3c47f1a9115a652484c9818228ea261c09722860b5437b822e88e7030452944319a2633321b2ca03061227b219bc5bb009e2caa0e2c04f1b1203fc622818b03890c364788225151a2b740c9834085cf00dc01c8bef128109e641887e084530fdc00441ed94323a244eb41cd812e100205ac44b137100f653a80c1149d00260048b12802f17a400ac7370fcd004e193832302be0a9c7c54009900a005400b80130012198c021875f0451002656f900d100e201405a8b371ff60024019c6b71e6d002635a8adf04f2004c00a801722da) (q (ReplayFast.packedGroup 6 0x95630c85af106244bc33840e795fe2c5c2de83ff13fe2cbc4da80530ac20e0c4f38ad10692039c3e787df1842339c12a43ff962e16f41ff4b1795fe24044c089450f9a284450280c114262ca44ff8b41162e2b025a0c9ff07ff26d411e83fe9653159c41887e10f9e0dec6104aff870616e45028b2914062bfc4ff8567135e26d43e783ff1826207257fc3830b721f345088a051652280c57f8b2f865a0ffa594c48119f12c5e1968f9507fe280a57fca050182284c4808981128a2b0667989e6955307a446f8ed895271c3463d49879f2a26d21fccbed0eea1d148458bd907f122fe4a58d648fbb143c162885e8aaf0bf429f870d162a1f0c3a287530eb6247c49184350a46065c1708b2e8a77283c4da83570ac2431c1968ad106650ece2f488bf217507d61498c09141a391436481f4853f0ffc5078901130225144ff82bf14260a7c3e887dc8763228c402429f8a76282c4f383ff141e27fc15f8a1306ba0a7c5e78552853f28244ff8561120226044a289cf18261b9c2ab911907620ecc83e858911f63b6414f8f011f1e15622abc6e706563b8c799869f09ce03542ab8bab053d14ee1ff8a0f13fe0afc509835d130e25bc3708a090cf23a64667853a92df1f444b7453b8dc208dc4808981128a282460986791e2a318434f8a9709ce14ec47d844501aa3eea4c3c3ff141e27fc15f8a130a8616244b787d1141219e436c8afd0cf2333c76c87cb060e3c8c445c90113022e844cf888b042a33024b7ca13120226044a287dd88ea2842328ce5d1e590ffe1ff89e7140a04240e985dd054220b4379865106ee16f43f046518de620b43e7805118422b8c2dc853f058e11fc336874103163d321ffcf510f9a28442b0907d0f9e44cc5048f9d15822802150c2bf05420ffc5078a0713ce284c3288a031eb627fc4038603140a042414790070fba15e2328cb3b142506a611881a888571834118865087ff0a8450389e708560ffa33fc10d0b3617843ea87e30fa6173c069855b0f9228142af87e718aa007c21d8ce2885717843ea87e30fa60d4c4ff842b08831bc4178442b8bc20d4c4ff82bf14260f8c3f3872f07c220140fa875f2352348c502415f82be157a1ffc9cf06c20a844f38a070b361f8c4e785e1130225141a989ff07fe1f2483e91eb1a0a2814397842b136a034c62a855f09ce266a215c0c114260dbc1f180ff100a0d043af8b411e0a46a40ee872687ff166c2f08de10ab6156441e84e70bc215648178901130225143f5883d07760c5c429885b0f962344215896e8543281c4f38a110fa21f345048a0f0b360ffc4e78c130dce0d8446f8d67205e0a7e1b086e711f624044c08945126a112c4c380d300961a7433f829f1dc5012e222844b11f6237c4808981128a012c76c8f0080970a9c15083230882012a4c3c3611c6e0c9c1958f010f8e0a9c799493586c21b9c6dc869f20a6363c1538d4687ff113c50887cd141e0ffc1ae893513fd0ffe50887cd07fe24d617e90151416281400f882907c20f8c5e88009141a1d1468e43ff94221f3450387d1141227fc49a87db0f9a283c50388010b361f445048987089615643d185dd136a28141b980ff06820ffc8d3498793fe08dc5038901130225145008907136a25ae1b985b5038924d650787c50f9241f4581893511be307c62a86d9140226d45528a0a926b151c507859b120226044a281f103d2091c7038d9b10a6177c2af8321081238d420348fb860e033419348df8f8a1f240ad429f9e363c0414f804a889f0afc5094443889e1a7434d81e9088518b62d6862c8217162408545359b862bfa21cc8010871000600085348adb15842b647d7803a1f5a1dbc301155105463708c5e81330d6c04c414181820eda046c141011904ee09d808c828f051c04641038206023206bc0d7011905360a6808c815b02b4046401b8036054200cc01902a1041e00c81068f47168c742479f83ee097412f870700a51e1e0278a928adb30c4888856d176e039c4dc46ff9286298a364d0cd11bd050e0a1808c8cd315ec2c085ad091918762a185891671114e2298b908bfb00243c3852a8b871f242cd855a894340b4815435586aa2dec7cc8f4301da1f143e390c5194e340443144498776341c3f4442981fe18721a6c34d02b90e5e2db8a91091236240cb8c2c851f401c1f186d109860cfc5cc42658d6a0422131ca5b1b5e298a12ac935094107fe2ce81ff00e62fc20a4c9f112d627b2020c10904aa3694060804102121bec065814904c6002413287cd162e04cc47d42658df60dfc2de8b290c3604a458b85d1182a02fc334812a84c7032c43e80c1019609640a480410f9a030484288070892417a12ac0cb01821f343af887d04a909662db80fd1d1d09564029084844718643478b4911b22e220a4c0cb029216dc00741df978a2d520a4c0cb0f9a042437d856706fe030441782fd1dee41e42e885d511de088a065c1090df61f3406080cb06f620bc17e88ef0292077c4d790791dee17542e88223904a063c00441df801e19ac2e14149821223bc0e982fd105e0dec00786fb0b5e16cc5bb8ef700a600248338b090c5e1b2485685d48197042406582230292396c7f8862f0cc5052608480cb03a61bec13182f30292098c029825504b20bcc060804105f20a3c11181de84c7014c111810901961bec1328263003a) (ReplayFast.packedGroup 6 0x284405d8bab13fe1f9c39787eb077637840b18901130225142a18c1d184e2c1418b843d10ae3cdc41f86850d12282c5068a051a2e00c205dc0e70fa628440b18a0f005e28042cf8901130225142ee91290bd228140608a130176031406980cd136a03a45018139065a07d43f483bb22320c5c42b82f1037a0dbc79b886d00aa0e0c093883f01ba071c3448c35234628343018be283eb04e419680e70fa617748948a11140a02ec06989b501d2280c2a880cd0182284c2f48163141e00bc500859f120226044a281f510ae216c43688d10706149441f43839daa333c07741f58182284c6048a0d1c9a07d209cc0e70fa617748948a11140a02ec06989b501d2280c0608a130bd2058c5078901130225144f38ad10696187479e8f4f152e112455a40e9805e44c430c8f950b6217545a48f470af2063465085191e9a2e2489687430f1243e205dca11140a030450985e90bc244a42ee80e70fa6058c5078901130225141c180bb13ce2b441c5834b19e60eec88c8857108e2ad4441887f0c5a0c9c79e8f4f152e187450191310c32175407486c5037a16c4419867081d300bc05484bf03c21a340738a0f1402167c5a485b1136a2e1c4e781f3089a073c0e586b30e421d0c50640bb8706284450280c1142617a42f091290bba039c3e9868d02c6283c0178a010b3e24044c0894515421fa44ff83bb10ae214c423887110fe18b417889cf1c6e2e1c6cd89b50aba3e54251843d14061ad441f83070f961a2c05d80e9076102ee61a80bb0c2204e2178c0e7089a0bc429d8a0a8c5b08c40d6453b8182284c0188bd1223a2832251ca0b140a0304509912901ce283c0178a010b3e26044a28f9514062b9c30e861111fd0e0e5088a0501ce1f4c507802f1402167c39787e50706151c183855d06520c9421d81e106c2125e359844f939e1136378801e870728443f2838b0e5e44a407387d302c6283c0178a010b3e24044c08945070628341eb844d064a1f24182855d087a20fa226c0e7141e0d841ae89cf13fe1c0c41982fd07c634741f08f4c8707284450287e50bd244a40b1802f140224044c08945070610f42a7844d10ae20fc18287cb039e0ca2226c72f05261b2449590891e8a1c9a1c5c0e7141e279c56891008707039c507802f1402167c4d1855d136a1f2483e8f95064a0d2c4f3416382c628243e883bd1421058e0738a0f005e28042cf844b0706058c150438381aa0d2c1808fb70abd058e073802f1402112c06a8a0f0b3e279c2ae855f20fa058c5028aa3130d0afe1a583011e790a7e3b58b0685230dbc5c542558ee60176762816d11d1012e37b82fd1e221ef44198d3e80630f84227402f805e00c437a8a0a8063039c01786b5003e2812017c02f140614ec50580e7141e26044a2825514221f44504907d0cf21b642c4829100ba0e0c63081ef0d3e113401880d5009501760738a0f0a76282c15f8a1304aa28443e88a09005e280c1488f2320fa19e42c487cb060e0c14485829f13ce387402e8491139e125c445838b01ca16ec4da449781ce283c4808945033206f44da80d30f4604742228bfe871720ac1f0838b089f0f8c7a6438b88c22c52148c2551422039c507802f140614ec50587d11412017433c907d12160a7c4f385890f96173c1b083130b760f8c4e7855d07c210ec1488ada84ab039c3f187d3077a0afc50988070a76282c0178a0300ba0afc5098f2304aa27fc419907d01ce283c70e853f120226044a286030c22281442f8bbf136a312c1d985dd10a62f444028435052628343af904484ab039c4b78a0e80bb00bc501844f1676281a017c53b141612440738a0f120226044a28561057e284c0178a0705420cb4555805d14121b64568867919fe02243e58aa90a8a3f2c7038e5f0d7d0176150832d01ce283c5038981128a1f441b48ad1142244a433f8496805f0afc50980e7141e16b401788070c060e2a017c9e70b5a00bc02e8255142101764f3805d01ce1f8c3e9405d8b5a00bc502805d0c322d2423e8479020a2e244678f4c88530dbc214402f93fe00bc30c8a04844f1f4c66b8eec805f16b429d8a0b057e284c0738a0f177a15e42bd8d8908be11e408289b502063d34113862d0db21b8450489cf0fa207dc1798a1104c2128c017462d92662834890892b03c243e439786ad15d2282229dc53b153e18b42274a9f96aa12045dd8a9e8c5b14ec3168b5509021b44101875f0b6a0a840738a0f136a0d5c4018603012203745f7462d890218b2555c0e70696283a46ccf6d0ab23784781453b958223645558a030fbe20cc073853b177e187c5024ac1857e284c50180e7141e281c2c786071cc6117c5b88d4895570cb456882bf01ce283c4ff83511426346c40248d98542279c501829f07c61f7a3f7c901130225140ae47df8a7e20cc3a086630a550e0e37380d30ab63ba4272803084f30dc413c43538a362b12073c0e706a627fa073c0e707061bcc417800f0fc21f3c609837d06e226d440e89e681cf039c3ef85b90b7e16cc3f78a068fbf28043ef85bd0b6e280c5558a070f9a28442258f8c8fbf26d450080d301ce326c55543538f9a28441a980e781ce191483740e787061bcc073425597362812073ca070bba0e0c4808981128a039c50185af17621f343478a131422281430c8b4911b209544ff8ac107060ffe08181050e51)))) (q (q (ReplayFast.packedGroup 6 0x24d4073419d8c42189400441959346065419f86d4832b268c2c087e31bba18bc3c54115871604540c3c77d0b4d04561c583d1054226d437a87e3022a11ec365875f0ef61e3c0c38a2f15c6128c02841878fc611ec37a86cb0ef61e3c3af818707a20a845f28195038e303c24b853f0b760674259843b115a42ec2ee85d30f15067623d86f507a20a8429f85bb096610ec85d83d30bba43ea0cac7e308f61bd4365877b0f1e0f44150875f136a04340288c0f092e197c21d8ee8822b0e2c37a8195022a198c4738008822b26d408a8051038e0f4415087e307da0ffc5f28597033a197c21d8b30833b0f443f189b503ea2de437a83d3033a1cc44ab8a0c833b125c15085970fc6222c0ce43ff95c6039c49a849687a705e41e882a10fc626d40fa8b79110e12bc27487e5227a201c3078815080e0b94270411587a20a8437a87e30706045424b818707ee2cec3c741958716117c1e983ff032a0dbc08a47899d8e283208ac5bb0a7e1bd4397878907da04523c4c6631d9a002208ac1b3032e04520cac45f07fe16ec29f81950dea0d041c1838505b606cc1f68115822a19ba251c82d06ee38921ffc3d105421bd424b83ff126a123c1f680e687ff1f8c25143d388be0e2c1e882a10fc60f4c1ff84a397ca1e2c060878f09463aaa1ffc497126a039c3f183fe87a70f4c301853f0fc61bd439789a30f72207c25cc8070f1d0f4e29f89b500a2071c22f83d105421f8c0fa86f50e5e0f4c5f289a30f721ef441982e3227a165c2a1856f081a101c08787e50ab512d63af877b100a1e3a1e9c53f0b7220b44b1419587a20a843f189b50dea1cbc1e9845f08fe11ec3c481c700a212d454f8be509722e042dc853f105a06544b1c9631ddd12e63f184b918521e2a54fc0dd0b2e38aa3c4c0fb0e52468a1e9c3d1136a1bd43c480fb00a21b2c3af877b0fc60a8454f8ae30cbe2f941e9843b21761774892878a953f1f8c3c78a2f8946200a3c4c6631a910f4637a8481182e0f44082878887a326d437a84811bea01440e385810afa180c2c185ad092e1784327852701a60f424dac55313471dec3f18bcf0f1d0e0663e8380930f2084872462f8c5e18ac00447938f7634743c949358fc61e2c49a86450182378a4b7ca650e6229ba49ac7e300821e2a47fc7e310e506764cc8a670e6e246439c87e3092e3344429872f0a7606743c7852710422c3a445c607149a03043c7419d9332257453387e30caa06743c580c10f1e228c607408f811e1cbc390853d10663c443dd82fb00ea299c39c8737133224640a9885b11a20a843f181f510a625742a1852511160f74504488b87560c0c2a48ab106491c8641986631f521c822bbc0e707ff24243c5408f8e5e20cc2bb84890e42222c1ff80fd011d222e3f186a90fa515de39785770b0215e42d8808f020a305c3c4c6631876040a2bbc8330c421894390408f8aee1cbc419808f0efa3ea2047c72f011e1c86331800905ea1eea2bbc5770e410ffe243848907fd1c863628c990d931f8c3c545178616145a33fc3730cfd130e2be857901fa130a356c4f50a811a8e4778008807f121c244803e8d17198c3de467f81fe2c8a2c6c2fd0f79125e24b8a588a77128c40344e1898a299c39e8ba4898b1ce43988b2c895b20cc29c84ad0c363aec26284e08947158430384a289c301d486684348947415c24bc73114b9113e2dd8e0a88871cc439e89a10ca229ba150ca430e6228fa0fac1f516f20a84397834706c21e545f2882f08861bcc1f186630f7231bc36585130011110e0fa8b7906c22f94214c1090f150e2e5198731145d07d615081f5192e29ac4f1914106c22f947ce8d97146d0e0e1f08b6a85e3007c3c542a18542278c1ac8a2485432de4150835914390a865bc873106b228820fac1f5038e0d7c5bc41f593c60d7c4e441c7938a1cc44e0418d85f601d20b1c3091b9d006e37a85370f71006600d818d0031006e896818d003504e678b84ae814b394c65e862680c30be4702403196ce1dac701402f814a25144c08901005e28040738a0f0b3e058c01887d114121b9422580bb0ab21e8c2ae80cd00c21f8c0f8874d183e1a8c5068679054e282c49a889f0ee6273c2a989e6814b25144c08901005e28040738a0f0b3e058c01887d114121b9422580bb0ab21e8c2ae80cd00c2214c78d80a480c3018427484e1088636e46ff40bb88961b942cf87c50d3e2f040f781f103d2366c425885309d2138c2af849d01a60122018ca1102c6039c507802f1402167c4808981128a02ec6f087eb0fce0eec0188b050ab2215c42d843d107e234429240319422039c3e980bb0062279c507802f1402167c1a587e70e5e04e44da87eb077637845688bab02c625142a2907d140a03045098f3d1e9e071c2718017141a07d450386571baa263a0fac6190b622d242bc80fd182a10dc8448d0e838f030450989b502c6039c507802f1402167c4808981128a215c6b5883f140e071c30c85b1169215e42c68d0e8273058c0738a0f005e28042cf8981128a034c40e855f0ab6078421d8447140a1acc4cd844e806302ec07387d31422058c507802f1402167c4808981128a37843f3872f006226d42e780d30ab6157c3e485450876111c5028c5503c2370424b4031865a0a8450880bb175627fc0188a0301d316c4214403181ce283c0178a010b3e) (q (ReplayFast.packedGroup 6 0x1eda256c709105a14fc2dc87e107163bbc0928c2f0cea147c1bb80ad0212125c3128574892f065c321446780e613f43db438b8a7e20b438485b900a22b8c25e843307161f3c22d44438b721c3c3204429921242921ffcc6d1021032e1d5808a801b16bc5ed85b701022f6c00685dd0df61f3c4778b77019618bc004877319090fde3b9872687e71a343ea8d530db2010c53a42f1877639f477142db8c0e23ca16ac4691429096e15b8cb10f79041e24086ef1e3a096c16a85810326041a16ac6ef05aa0b6a12dcb650b6a33ec37780fd0af2148c80c40819bc60202056c7cf015a1dec05683d308ce02b4170825b10361e045b982f1001201fc0c483f30ce244642ee87ec87a71e0c31343b185c24362056c3b1015a2ec406088010f362b1c5af8a4e815b206c0568ad107de0c0c07343b19036323c40842f187ce0fa4178425b87a6206c12d83f507ee189c5ab800884b70ec44a9825b08520d241ff44298b7a24ba1ffcad115850f4e2d780c114760f4c1fa83f705e10f4e3e780c113de160c2d785bd0b720ec407388010f360c246818b730c0615b21d8c3f307e20bc6004881b0c4e3942150c0d31379096e2d784c884171c2429f85b90f861f8412d8a8880ff1f8c15087e300fe221a0e3c2e30f7d01fe1d882f10416071c89e807f11aa0bc48e98b4d076a103c23a43d18c4a2aba165c6bf05961aea1d8c1c706ba44f21c5c0710a7a13e477041c78fc6071c150cbe500fe10a20e3c2f10fc623fc3c781c704171b64105422d8b6a013c6768c4d036236246ac8008838f23fc3f1878f05e201fc46a91d3038e082e5e88a66838f071c24b87e311fe1e3c178808900fe2d346828cff0885081e31a8636838f1f8c43981c683eb20cc17e8356838f0a840e3838b0a7e01fc3f1878f10661f5439788050f161d7c00f87b8838f01fc7e887e303ea23543c782f100622de410381c710661f54116872f092216ac023871107620b8c17d82f512ee093410583d1179e1ee21e8c2a50a4e14f429c8dbd00ea002434c815302f22cb21d8c7e30f1e20cc3978bcf0f750d5e29f8e0485e301fc4b742a18fc61e3c41987d500fe1cbc402875f05e23c42103c2070fc61e2c30188330faa01fc39787e30182007c30f861b0f1e002417a8b710f75081e0de88330faa01fc3978bbf0d92030400f820705f6088e3c982e10f75081e36480c10fc61e3c1c5807f07022d3486686730ce214f42d8807505421aac83b81530c3a333c22141958a72261a03fc7e3096a01fa040c90901cd01fe3f1808117ca15dc3f1808117ca1bcc03f8795032a125c10381c70ace196489e42078fc602045f283890de601fc3ca8a8f054216bc111878a832b1f8c040893517c902063f18081110d045640f80ad87e2023e31388108103020489e87e300fe1e541a88815010201fc89e87e30f2a201c59e8351045a023c270818309b9023e040807f100a44f43f187950596336a040c7e3096a04540bc80810fc601fc3ca86b50e5e02b424b88331e221ee40fa808f0e6225944d083e90f1e0cfc46d40ad8fc6221c3f1878b0c8a04540ca83dd0159065608a809501021f8c03f87950e5e07d41ab82fd038e1ef406c8d3f0a8213d471441158fc61e2c39780810e4203040ca811505421f8c060878f0762198c36584890d4502b63f1807f0f2a081c18484970d6a02b21d8c7e300fe1e541038309092e1ad40fa80ad9e9e02b21d7c53700110656060872f01021c841ed800916ee0a8408ac7e30a761e3a040c7e3010206541ef807f0f2a1e3c1ee80090a02045433183af045a20143b48cfd0989045637b87e303ea02040ca83df0f1e0f743318009075e01fc3ca86b513420cfc08a43af8fc61cbc6678cff05421e2c24b848909590cfe1808f4e832b1bdc5bc87e303ea020403f87950d6a081c0ca896513420cfc5a1820911fe236c3c7433f8fc605e44398402832b1f8c3ca8207045a221c1848801080605e438b8b3d1e9e0ebc26240ad967a201c116860d09c2015c74081950229020616086f507161f8c37b8b790dae101403f8795045a1cbc47f878f015a0a8419f86030f160ec424b860d010233f427043b18126025c86d853d07b632845c484d90af619842e8433f8fc623fc25c4207941a06563988a08822b259446d40818b4a01ec040860b15e2200c28687670e7a299a056c7e3058201fc3ca822d199e33f4270860f100d01fe3f180ad054223fc3c78ccf00fe1f8c47f878f045a2cf41de84e080ff1f8c08a89a30aa607d45bc88ff0f1e0b040ca8be5077a01fa0cac19513461cbc379882f0f721b2c2898b6a80ff01fc03c822d0dd6081c01382a503de214c1d88a66832b02b415087e311fe1e3c89e89b503ea0652116c73b0e6e299a0cacccf175613a43f1881523122cf4402876909c1063e28f85190ba104e61f68008815b065424489a30fc6401c89e822d00120fdc1f6878f015a1bdc3638b7903ea0f4417281390fca101a056c195200e1f8c244822d00120fdc3c7818f07da065c08284871346045424883d3044a08ac5bc80ad018603141ff849701f20cfc41a43ff820a05e42b0832d0fc6191474686a9038e2f947fa80f310da2cf440388c30c250f4e4d186cc845b065480389a30fc60b0411683f507d61e3c36683d18dee1f8c0fa913d1346205409c8b3d0fca13a401684e0867f) (ReplayFast.packedGroup 6 0x1760f6882f092e0424379868d016a0eac3f1838912e64154397877300ba1c9a05ac1ed1062125c084820f060613143e780bd0de6159c3f085830b7216bc06588f5127202d44dc89bb0cd6150c61389b1160a15743e585eb0dd236e40668f0e81971314418830307561bcc3f085af0b72160c3e780d31cd619ac68c8d6913a502f60f684970212131437988310f9e0eac18185670fc227042dc80cb017a39ac02989f303c238644ed44c587560c0c1a1837b06fa0c9426e80d31c2907b624b810903da0eac3f18303071237f470b86f3105a13143f08343064a255c06989d110fa26da262c5b90b5e16f4767449783da286426084c5092d13761d58303064a255c6ca44c5898a13263798566898b0eac18189bd019639ac4f781d313ad125e24b8e4889831f8c25ac46b1795125e52781ed10020eac18186790f9611bc50c849713ae003c0068bca892f07bc36e8da3065107b6550872f234209a424b868d00fe10141d583031c263aa40f683f7021107b60f68a4b10fa26f224bcbab16d2055c55084e906060eb410784971602216c468873f0e261f3c03f4497880a0eac1818e13092e12d43e78e90896b21f4711449786b2386a226c083026d10ce24b8990874b0fa4495808f87ce023a13cc6f71e21083e5e585e1132a264410789a502120e9406280d312ea3abc2de887d12f2255c6af8343068e26144be8f7d22b609e21d2c10900f601e403b805b013e015c02c83ab06060c9419483a512ea1f3c59681ef12f21bec0e9856712fa1fc44c243a582120d7c065897903a625f2107c9910bc226541d583031ee225d410785430aa226341928f9506ef0d2c4be420f841e25e418183ab1ee225d44b9872f0faa26442f089950f960ddc066832506520d2c0f0869312fa26647ca844d131a1acc2c48db286ef0c0c3e5897300f201dc02b837710ea224409b81d50d4d0dde18187cb12f224c447680590756220c1298cb517aa0d2c4c2897d074a20fc3428ed906ed0e9633e868306ef2664220899c84a71a4c75a420f92e601e403b805707560c0c1b0832523422da40668551026e1f2c43b889303a905d6060895482d7177406087cd150224241bb40f783a6042205fc0f7017e03043e88175150102fe3e880c1017e177453180c1150210cc060820f1c9a39141f6900c81ef1bb407b40bf818202fc07b816b1cdd03de060801f01ee0ac20bac5dd0182094c8bf416b818205d41298a631c26284c25687e302d5094e2ee80c1219a20cc17d87571a3a10cc128c3dd03ef0f6c0044175818205d205fc0c10bba02fc3e890ea82eb214451340bf818205d44fe80c10f9e29fc3e883010bba12bc0fb90cd106602fc17d87570f8627941ab866103f21acc5cb868f0bcd07de06087d11502298c0b58e13095a284a0bac0c113fa0c040ba82b113ca29fc3e884af017e42940b587430ee61d1c2e58724817f030454080bf0bba24b44b8897f219a20cc14982fb0eae1eec3e187210ee60f7429f8a7b142628e41d5859f1bc21fb45778dc3074a1cdc4cd41758fa21f3c37883790182010c0b590cd03f21d5c359908d098105ae0608a8114c6384c1078a12817f030405f909d1ce902fe06084b9017e110488f8e74817f02fc0b580c1021233c453f8f7b223e3c1c1c140bf818212e4478810914fe447c1c180c1097223c40848a7f223e02fc06084b901ee05ac0ba85150eaa163207bc705003d02fe0b5809507b202fc06084b911e205d42ed80f709de144403a82f70d6105ae06084b906861f443e78a7f089a447c84e83e304a60bf426081f70f7a13d4300816b0706144428a85da83ef1f4406087cf14fe447c25c8343089a42741f182530982298c49581f70682083c1c18f7b0a3a30520fbc0c109721f3c2268253068629fc1b189cb0fa2447c84e83e3098212d435981f715e6148c28e85210bb62a740a1912d04a1130617e90cd106632a47888d1d15e5094e06087d10e5e2322128c0c109720d0c0fc825104a601d4093841d1de912e615889e506c229fa25ac43b01822a041c1905b01fe08b43158da1172d12be376801e841f030454083bd01822a044848a7f12862eac51387eb04e614b41074273862e170a107c0c1121229fc5408a7b12861f9c39c892d12fe1cdc429883b116621942cd8bab144e37844b883a50f8a15146cd83db07ba030453d8389001214041ec89fd0662083c13982110ee213021d2c5590f96139c1d244ad9c8a39340d7445b86c2378437381ef1db61f9c46f845b0d21125e37b801e88cf343c0614461910a07ca22dc7c9060a3c042ac44339796284a15cc2b902e601d2214c7790e4e09ec82242b1856210a452b43779796039a158c9e5105a116c31e87cf14da07bc37987e108661f3454082b106ee159c4fe819b144d116e21985bd0f9e0ac2219c63d02431be42dc81210a7e3e743e788cb00a21f7c23d84bd171e43ea1c5c8311bc50b1e1f6812587d60022090c709105a14fc233812100e613ec3db412188ce0e2c2dc8709105a1f8429f8121058e19b409281b303723564571800908662e043aa845a8243119c2dc8709105a1f841c583770a7e02b43e78b8f0fae10cc0848ae3024204942be8675092e025c230900288cf0e2c2dc8709105a1f8429f87cd185e3bbc09286770cea147c3e78467095a1d0480180090ee6187c2ff806f1de2))) (q (q (ReplayFast.packedGroup 6 0xe0c29c82010c362642100c5831ca6168c4ba41ff80b2016c03b807900f6015c5968161132a0f644c08027135220ac050897906da0bf40ff8759123e246c69241ff814225e40fa811282c305844d4809f014608044ba822f03fe1952100c0bd013a027c2d48f9e83970274051844b0dca127205ec0bd039626541b18975069625f410789a9040208be03d807900ee016c02b80a300b2180c1f289ad0c0e263407f8d890fa216042da8b2d08be328c4c4420f869625f40e5899507b217845e5898084032f7c0ffc0a112f216940ff870d131107fe05089790b1e16944c6822d1311072e0e5837683f714f441983e707d2189c004867309fa261a0e5c1cb06c625d20eec70316c1072e1a1835d130a1f54050897905fa20cc1c1843303a904de00f8990822726243728ec0817b0d744c240a1822626941b0807700f2016403d805700b602f44c580a1013a044c4d286e1026e26a4126820d12fa027c206898502c30f640138980826f044c09b89a4823b034c4c94113817a04244c840bf8bba1ffa05ec05900f6016c03c805700ee02fc5d2811d134a0d840b089a908a22664376820f130202f43758989022635243af877b030b20144d64113841e260422f847f08f612044c685891cc6180c4c8818519321ca40a640bd817e1bb4050809d049a080c3688f170226117c3af86630ef626b44018603017a262423d8185132105b63a0852a82c304744d28361026f016403d805b00f2015c03b87d1165a07bc3738dda823b04743e689a8823b027404f8161130a05b408e81370de620bc35b8ab712ea16647cf4137931a047409b8994823b05b40b08985046e04720b6c161130a0d1c1af897d12ea0e5c4c681370992265209bc585026d0476379809d013e159c09089751312034c2d0811c82c30ed41ac840e82af01fc3f341378bc2193205fc137017e08dc3b9816102ae26643a186b31e2e36d415b8725152a0774276862909ae1ef412d84ad05f60a2a0b0c05900b601dc03c807b00ae04b4596815782ae080c0f780a1013a0914124835906c20d7c3748985134a25d47ce898882af02fc7624137846e07ec09b820105760fda09bc23703f604b63a183f682231f344d240cb8ee61d1439387250f761ee40b682cf0a220bfc00483dd04a902fe37686f30222269205ec59f013a028c24d40b98b36298a043c027142501a604382b1088601a2043c7cf0562053c034887d010e272c2d7812c80d301a4043c2b10e161902034c0690f9a1bfc2df85b30bcd01a63e780690b6e1f343a48a8080d3014c03487cf05620dec41782fd0e162c2413381d903fd01a651387cd00d1009e0318083017212e46e1808707560c0c03180830172017453f89e521e629b46f180cb03c2295c2578027017a17a43f640bd89b602fc419872f0e6e1acc53d88cf1c8a0b3400484570c3e2efc868402780c6020c02e8a7f017227941d5830309720c940658da912e2083c05e87ed0003009c42d88d110a6078c6cd80cd0f9600046e040bd8196009c031805d010629fc05c89e51b52083c423887710a643cc5368a57095e021c6f183ab060612e419281e312e2366c06687cb1b8208bc3418a7b071e29d43a1813702f21c82043c05d00c6020c53f80b907560c0c25c8325019627940f18da921e625c4013820f144e25cc3f584e902c235340438687208d02e611b83bd12e60eac3f584e90196009c10783030171020e02e807d12d2032c013820f075625cc3f582a509d202f48d081cb010607bc6a68719010f032c013897307561fac27482a5041e214c1818086810725cc1d587eb09d2032c013820f060602d404187ca817b0eac18180bc80fb0eac18187eb00fa02f60ab838e817302d43e5808303960e32041c0cb12e60a941d587eb09d2083c013885b112a215c441884710ee0c0c0f98bf5071e02e409b8083017901f6065802712e60eac3f584e9054a083c423887710a60c0c12980b50f9646845b481cb017204dc03e8d9a84eb1d8438e4253819625cc15283ab0fd613a4013820f060643cc1b0885d0e2e3532117c0250bd215441d2885683db049c09585bb00a907560de8b8b032b14e468e87c11a3e019436940cb86060eac1948025041e25cc3f584e902c2032c346819503aa353411787ca83ab0c0c1d6419586060eac19485510fd5063e495872681970c0c4b9807f0e260eac19487eb02c213a4012820f01960eb46a640cb87561fac0b0897309d200941078edb108e216c43b8895077a0eac3f589730606154406687cb23422da422681d4817b09d48d04063817a030410783ab060625cc3f5872f09d207b406587130e7201fc0c7819516020c9442e83d700c6234c12989550606154406683a59cda1f2a129c73909d215442924195903e0d845a982fd0e0606543dd8783171907b6060805d14a6238c0f683ab0fd625cc274820f06060d743e58b0110ba0bc46a38d4d045f1c641c641ed818228641d587eb018201741818a5306ba41820c7c05d08e505ae4b48925153105063dc87bb0d9a1b2c29c853f05a21d4411740cb817a207c06083a514a102f606084c0816b0a94800825280bb02d402e8a57016a1f8c05684b4816b1f3c02e83ab01820ac408486fb02820304158804105b21bec0b589370ee636d44fe818f011640344e58e29190a16fc26a8ab880bb02d402e8e131c45) (ReplayFast.packedGroup 6 0x15c6e8429980ae00d46e94289806a015c4cd4265806a015c6b54259806a263a12bc03500ae2b22129c03500ae35b2002c057006a0012126c0351089092601a8840848b00d45f5422f806a20fa0ffc0351071077e01a8057152d072e01a805710c5071602b803510bd064601a80571091062e01a805710b1021601a80570109061602b884682eb015c42b416180ae2ad20aac05710a504f602b89968277015c01a8854826f015c566412b94360b6c50b411b8dc62c6a089cbb91b16276a088c7bf01fb404417f40db92be283a065c70d096502ce0d880fd025500de4108c1b006d029e02b8035061220144038c0d1e9e3cf42878d6d010a02dc05988950f960ff41ca82990e35028e3f58a5481430d9479e40839eda291a01dc38d072a05540bf4039837a113a01bc3e7001100d605089690222020c49e80a112d2028c4b08039006e044c01a867f1292196c4a0403581462584041893d022602f44a6803512ba0de418680ca806b02844b4859f006a00ec05340cb92820b9c050834b12d1020e04189390196036a041c083014225a4375894d0146258401b803b154a18c2089c0a10d5625a2065c0a106c225a2041c0a112d21aac050896906c2032c4a08e9d01b624e404189490fa225b47ad813681070f644a2817512e2020c3e8896c81b702844b48035006e168c75940cb8072036a05ec6fd090216d426140a78dca383a050c037014e254405080bd12b10286053895101462584050894d0df200e441b858b1272159c4a48cdb09462502050c0a70142254205ecdef0179029e05189610f9e029c02d804112a9029e49e80a312c22adc4a687cf12ba1ba4053893906be3a72053c0a312c2032c01c8037072e16dc4a08301014e24f41a38334814f1bec57640a381461ad405340a392d202f40518941069600e4051894101b700dc5f740a381b6028c4a686df007200ec499896516b62574722895481b7036c089893c81b7028c4a686df0276036c01c80350076126c5a28b5b0d82149c4b2895d0ebe1d0c38187b88147028c4a88111023604f20a3c37316fd04f608880a312a216d4548847d022624f41b983830389044e09d811306ce0e0c4a4413b8276166c4ac413b8222028c08d8950826f256408dcf9512a9044e37080db007200d401d824d168a2d6c36082e312ca25743af87430f761efc380894d0a4e126a088c9390b460d8c01a80371d65036e05e8801019625a405189510072239401d8b4512ca044436c895d0fa225b401389450226252441a80db0d8625543af86190e8d044e4ae8965095a2552088c057019625a401d8039168a23945ad91d312ba1f143e8896d077a036c4a4883312b2166c2f0883d0fd615641538dbe81b7015c1de835d17562a8417891e081971f34417882d12da25247ad8958817b05d44b840a782122552051c95504ca25a401b803b1ee902862b08587106d027e37a8740813b16242cf8a2880fb0a241408147027a132c03a407b81260254163840080ef20a43a28077013a01ec3ff809f0e4a24ac6ce807d07ba065c08d8c1515c9027e6ce88290e8a01dc04e807b0ffe17dc20f842900fa172c004819307ba2b9408d407790521d1403b87730e4a01ec3ff84ef1b3a345c48b85f10a823aea04ec7cd10521d1403d87ff1b3a007c2fa89170be22fe203ec8290f9a007c71f891680ef1dcc03b407b923636742fa8eb080f31c34788407790521bd43a28f110195016e03b805b06f61bec3b98f9b105e36d417e84a50f8101de02d87cf0df61dcc4178db505fa19ac038d0670a261f0202ec05d01cd016e37d80710d961d7c02d880500d101c63e681d30df601dc0388ec5040601e448489ef19b6286203cc0e700ba437a038c077090e122416c800903a6016c37d8ec5043e01c448483fa80e31f346c886a90ee6077c52a8c6d0af61f64038813b1576249c6a540718186036c0388541221a1ee203bc45f00b60b6437d837f00ee01ec366821f10fa01e461d8fff0b6e096407e857b0322062c061812f01ae095c55d872d09ad01e63e6806918ca01e403e8a1717c2286a03ec05d1756039c4848bda80f72f3c0344079a19610e203bc04f06fe16fc37d82d90b9a17f202dc6fb0f0a20641ff402380ae008c738804c80af016c4d48057134a2644484805d1301016e088805780ae080c05e807d014e25f202cc5391a3e19b202bc05703fe262405089790b3e072c0c2899880af07fc4c4859f00ee01e402c807b00ae016c4c5813700fa25f404f8995022626b408a8981061208bc4c6862303fe262436f80a3013a02f424d845f195a0cca089c09f132a02844bc807b00f201dc02d805700b205844c2883317a22684402875f1e221d0c0898b2c826f1f5409b422f83fe26242c98561014225e404e807b00f201dc02d8057014601641178b2d0dca12ac24d845f163d08be0ff89890b2602844bc809d014608bc24d86df133a06168148e4b0ebe0612117c0a112f2117c23490171339027e0ff89890b4a044c4cc80a3013e195c2f0822e822707fc089422f8fa226a20ffc22f03fd045608a83f10f0230e2117c0a112f2083c4ba85a312ea02f404e809f1f3d083e17e820e844f1d6448d420f86f22bd2046c08d00e90806386853f044d01f603e81ff930a058605e88c080fb05844d483d907ca260403e89ac82c31f440ff8161132a)) (q (ReplayFast.packedGroup 6 0x4c61bc8d20825f1f340e7875f026204bc5e341cf8f9a20a43af82d70ec20a743ff891b039e0dd4788429d85ae1d843e68e3d1052247c1e683470336451c1b0829c85af1f3471e882910020df48a382d7039f20a440087590ffe0f148d4900f04c606f40e78ebe86fb1f34414875f05fa0de43cb891b09ee007c52743478f9a20a43af8347228e0bf41bc8797123613dc1bac01f14a10d1e3e68e3d100220a411b83470eb21ffc1e2800323510d1e41482d792361ffc397875311ae2354799429d8f9a38f43af8801037a073c14e845d05ae3afc27e872f0ea6235c46a8bc085af06f4414876116ba0dbc874429d8a7e382c119cfb11225073e3af81cf122619847d841cf8b6216ec0de87cd1c7a200441484c10ebe08cc26d87590a7a1ffc4b381670ce60e7c1e2801f05fa180c8d4846f228e0c0c1b08d6f196a0c946d481cf20f61a1c0d74233900216ec22e87cd1c7a20a448d84fd0e5e1d4c46b88d50702066c798914683370bf48ed4131923e17dc5e3412f9052007c697891682531b647dc829d15d100562f280148243034c4e24109825208ca07bc72719621efa040c1b301f604ba02ec44b0dd234ea02dc3f1183630e2020c00d12120172007c00f06e201041a381208083066c540880706e2003c0cd86031cb6417a007c19b001e1f3c535804101ee278c48480e71cce042402d86f30f9e010407b85670261016e0cd804101ee0202020c00d1212039c16b805b0b7a01040cd8de28083066c00783710f9e01021a3c3710f9e010452a42d783361f3c1b882d706ea278a16bc19b05ae08dc1b8805b0336039c7008a2506fa039c1c586f30fc1082e1a381aa80b7066c10589fb13921f3c5358d3d13c60034020c05b00810dd602d8041001d0dc60cd820a869b0ca40aa4347831621fa16bc909001d082e084800e83a70b5c3c841af819a035424b419b81820032038c2fd0dee01c436540ad945a30ac52d40a3804e281a031c027005d004643681ca801b00344eb801114321f3c52681ef0f9a295400785c501ce0fbc0cd89ee80231f3452a800f07be018c073400f801e292c0e98069001a275c3ea89111b3a29540088a1906b20572008c00f149600441058a4e8023028c07387d51b3a29541d5800d13ae1f3c52681ef001e292c33c80ad13de0dc4008814195d628aa056c1ef06020d1c19140a38a3a29540078a4b00d200344eb87cf149a0dd44f780ad01461cbc6308a4f0de6159c5e440a380d2147452a8375015a05041ed80a2828301a428e8a5506ea02b429a834c81470034034851d14aa0dd4056800f149620b40d782e30a4a293c37980a30281149600689d706ea27bc1a3800f1496074c3e78af9149906be8438539035d0dd60078a4b105a00341a6851d14aa0f6450c8aa10e5e0fb41f5892b001214e42b18110869b14743e78a5114aa003c525800d13ae29340e991ae841700344eb87cf149a04843798a2b0ace00844de41d3801a275c3e78a4d0dd21b745158121149d02b650c800d13ae24441a689ee801f1f546ce80ad147619146ae8a5508d6003c4f787cf149a2eac77f8a19137a3e7465b8f8c815b19140078a5508d627bc00689d70f9e293418081ef068e2eac50c80a3149e19e436e815a814720bc00687cf0de61adc5fe400f8c8a00343e68a5508d6378c07383d90a5900363ea8d9d0416293c37d80a308d602b452a87cf10fa26f4007800d0b7228ec02986330cd627bc11e8a18801f082c52780a308d602b40348a5503a6003c4f785251431082e051846b015a01a452a89110e1620b41058a3b001a003c3f08a1906ea14ea105c0a308d62954416887d0d6a15842a58a2b135e082c39788cc8a97028c23587cf149a21f47c089bc8a7710cc4f740a38f9a295429680a30756039c52a87cf0fce055c397870b105e3c4429ac3dd1255028e3e680a28a5b2eac50c4525922210ca1a9c3530e4914763ea8d9c8a1f1d0c38187250a221ee2286c1cb1112085227ec91b162513ee3ac87fe89db2bdc0e54235812a024c246801d046913860cb8c6a89bb021444e82e88997144c2c044c996ee198c6378008898b07ac1dd889e898324b448e8761124112e660c8a64896b29dc1a589f689671ce439b8154895f11cc89344ad9ac227841a389f8895708bc0e544a5949e2edc51544a3833e03c224bc1ff02a9015e0e28154806b00d44d34001806a015c000416b80ae05aa05ac057016911fe02b8d4c88b700d402b845a817700d402b80ba88f700d402b8f4888eb015c01a88d888af015c01a87dc88a3015c01a8650869b015c01a834c86ab00d402b8354889f00d402b8df2889b015c01a8dc08887015c01a8474887300d402b8f00842f00d402b8216886700d402b8cf28853015c367401380ae004a136c057006a09b220fc03516390e4e01a80570725103e01a80571bd9042e01a805702150f5e02b83d687ff015c7fc43fd80ae19221fdc0350a95002e01a800a87ef015c6c743ad80ae41ca1d2c057006a2b821cbc0570d290e3e02b803511d50dfe01a8057120d0dee02b803510850dde02b80351c850d9602b803523dd0cd602b803511b5057602b803502b90ca601a805711450c3602b8fca85cf00d471a4247806a015c12342db80ae267a16cc0351c0d0b3e01a8d9a859b015c6d542bb80ae00d429a42b780ae00d46c942b1806a) (ReplayFast.packedGroup 6 0x294047800d14a606ec0da87550cc6107a052c0ab0bba034451581f503f60344515853f011e1d7c8e185bb014a180c18741fb801a294c4eb83610a7e26f402882a11896168c2af87c908de10ec62a85ad097a07bc3808a4c815708cc527829101a228ac29f8833165607ec52a81f513ae009c5028239137a0a84055423981a228ac29f8833011e1d7c2d68239164a19b2055c00d14a6168c1b0808f0ebe244451d846f049e3db403685e90bd6038422680aa84670344515853f1066023c3af823285230344515853f106607d44eb808f0ebe003452986e1149e08ce3bd866314ae06d4592867283f7034451581f513ae14fc41981fb0ffe2cac1cf83c5137a3b2450241fb81a228ac0fa89d70a7e20cc2ee891307960bec3e186d70e021bd45268a4f0cf207bc0068a5306c2023c3af88df18962b644de829113dd03460068a53046629343728449149e19e40688bd713ad0346119830b14aa20cc52680d10ffe0f1427e82fd011e0b8426f841506ea07ec0cb840281a3003452985dd01a226f4225901c882b023c119830b14aa116c5268833036a104c49587ff082a294226fc2330616295422d8a4d1066023c1c187770a46294420a87ff09bb104c1ba445b90660034529834b06c20d8c4f789d7137a06f40688383166e0dd2224c08f001a294c331844906960f8c4f74449811e1dcc5288233061629545268833082a1ffc27e839f078a14f45028fe71b76275a20ac00d14a61b9448885dd12260a4c2cf844b15522fec1b243759066342c27e430b801a294c52686e5011e1d7c185880514ad0c2e047877b0eea293c1ba8a508467023c0068a5304661b7c52787d10892198a119c2331af5077617e81dc84670c2c5288375149e1bb4119872086eb023c3af8027140a31a451d880504710c2e04787d1089224aa119c027044f0f74502408d8a7e1c043dc407d8e4a0a1c140807d0012131c79a808c811f0034529808f06ae0d2c1b0836314aa27bc4eb89bd044e0e0a068c82b0bf6244c2fc83cb01a1089e41582fd0a72421c113819a811f08cc52a808f0a720944185408f90660034529808f14ae08cc52a84150c8a421c39787e70bba34c4402880707b2180c4f7867306023cf46288d01037a34cc23d4233811e295c20a8375210e08cc48f8b2108690dd629c838313de0dd429e891a86eb0c04415800d14a614fc515837112ce1ffc2ee845b149e2afc4eb819b06e9116e0068a530b3e1bb437b8a4d13ae07bc6f8408f9046023a20ac41505a614e43da87af0012259c224c3dd0616295220ac41505a6106e31384199642295a20ac2fd13ae106420a841b001a294c20289110cea19cc2c186650bba295421880270fce0ef4502872f08b60f643dc8a4d13de1bb4106443187be0c2a20fca4d0db2293a1fcc69d06361fa21bec19d1d190d5e0068a5306ba28641a582568617009c50242c385fa2e2a11cca57103e016a10bcab306160cc2057c3a1001a294c1ae80af14ae072640282bb100d02be1c480af0c06085c5258623039228ea057c3a106060e240068a5306ba0df41fc89ef03920aa45ea83251686303463c8407058608e4057810f06ad0fe6195802714a90df60138a550fe20cac4f74229859a195a0e4ca05004e29541d0800d14a60d7418181c90c0602c41958c93045227bc5278a4b0552185c869860518f21374203433d912e0ba2058c00d14a60d74502830307420c9452b8611080e102419e815905ce02c457d4229940a009c52a88270c060034529835d080a0cac64983f913de293c5288c0d0d0215946b741c9940a009c52a800d14a60d7418183a1064a2f542028911042e201c5258a57104e0fe41148a5113de15245a18c0d0fe20d3c0e480eb02b22c2c124c24910fd085e502837d042e009c52a88070452295a1bec561001a294c50283a106ba0c0c0138bd5064a29544038dc914ae08a44f78b43181a31e42038df904720b0c057835781e20ba4447886e842f00345298645074227bc1848351080a244451d8a851b8e2f541928b4318f2101c0f08e410406072411c82c305c6275c17482170862225c35a83fb094908a619582290a2a203c0068a5310262fb452583f5040e28ec5428a0512220c0c1ae83a11fa62f5463c840705c60df43e0872f0ea61d1436b8a4d14a2107c69d84df02a90cae56a822884af27bc01383d91409083652783010a3a11240068a5314ae0c047a782bf14320ef4488820d04220d5c0ef832b1bc2095a1abcb3d14ad0836488800d14a6295c10689d706023d3c15f83bd17de14945b3876b17660224285903f0dbe292c5a28a4d145620cc52882fd0e860d5a292c1c503be062c0aa832b10de0ecc3f38de109ce3294078420d86023d3c15f83bd004e1b84262820d18be2ecc0ef8881065609dc6f08fbd04ad14760068a5314ae0afc1808f4f0b12166c23d44f78bd242ec2738c72892f2ce41d9805687570de406b812687171dcc3de43818dbe31a21bed14d15a90d4e02d87450eea0d4c408432b922217a40b042a98552102205ac5eb0bd224443e580b50fd102ae1b180d318aa02ac195830503fe0eec0aa4375937a0a8429f8a2b0a7a0dc427e85dd1456326c6d643718e5e1d143a98a511b32293216bc5ad05ad0d1e0b0893a85af120437a8c170d1e040c2be429d86e229c20e7c3e707d200242088065130d))))) (q (q (q (ReplayFast.packedGroup 6 0x135c36540ab8276200a052c603014a201c52b40a5811e10c452a408f800202940558a3b011e043c04b8c00821f1f4404d8a4f014a02ac51d808f001a294c0008a4d1052043c528867b022a18fc331820113ae1b9c0f78f330e5e006c0a0420185fa1bdc68f4115832e0292087c8290136293c05280ab1476023c00087731e763c2c038851b1bc6089c45340ab801a294c000809b149e02942b0863900be27bc1a583010662080c1f491430915029604d8a4f0156295c403809b149e000430180ab1aba029404d8a4f001a294c1a5836313de26f407f90070b01029604d8a4f0c0602fc00080ab1aba292c52b860b0c1a02945288dad001a294c04d8a4f0002292c488867b021e04544eb89ef06023d3c3e581df05b207a40158c1f054202f45154115801a294c04d8a4f0002292c488867b021e275c1ec863b140a28ac6e180bb1add043e33d81ef0dce237c34f88fb15521d3481784388157205c1f38b5717190296301809b149e000405281151ab90296301809b149e000408a8a57021e02944f78a050156000a08ac817193d043e180809b0e2600045258a5701a318347a78334817f0004525800d0b36294a055c225115e0e0a052c0011496356c05283d913dd029604d8a4f001a294c180834b04a22d44457409b801a294c0008a4b1222026c52a80a50b3602ac1ef83d904a2295c4f7850106020d2c86989d717a231441988a5101ba084410980bf0c1a0c3481782b11f9236b205fc25110121d7c41482fd0e8a059c8a684ca816b2f4452840ab801a294c00080a507be357451d891107b209444f7850106020d2c755846d07fd02960558a4d014a112c0008a4b001a294c2d286790db228144888aeb03e207a4024884b109a0b3c166855880931b6433c8aeb03de112c05a804906c61e8c5e980ba816b1b6433c8aeb03d207c45e0844b0b4a127424c84e308c60d940d785e301761572052ca05060602ac5268679014a02c623787ca814b00345298001149602945288a2b0156293433c86d9140a026c52a85610162295c6f18d6f1e4633fc0448545032222c4414874508e2309403c40b1902e2f0c0e040a58156293433c8a0506061f2c0068a530002292c0558a4d0db22814181846f014a00dc52b40ab813635ea052c7610d021f2c35d8ce11e4633fc04484ed0859027e3928d3f0f79026e055800d14a6000452585e10136166c48887eb0776027c052846e815700345298001149617842cd87e709ce40c4052c03706ae1ad4202820d04ad027e3e5855b0d0a1a0c0d7409b84e61faa047c3e7040d00de1f4803680c311ac5d5405f80be0f9450c405f87de02aa000c08f0002286452b811501550006000808f001a28641198a528033017c2ae400194aa029400040058b123db4753855d09ca11140aa822f060e2c0a000c00113de209c5f68a57011e027c50c8645100a1d7c0028a3b003211ec0bc823100c2293c5e88a510e8a02bc502908b1e162b5c1418913098e09fa030c00113de209c047800d14a6286416b8a2b0b3e0dc4206840905c60e7c3df87bb0ffe149c36b86ed0dee177452689d71be2112c04d4019800227bc3af882717da295c047809f05823c8c3b48a4f14a21d144528f0b01ee14f429c84d7114e04142c04005811e00044f7882717da295c402875f100e28640028769058a29442038745073e1ffc48985630161001600c808f14320034529800113de16247b38bed14ae333c402875f12221f445268061149e0cd42a989d701a22ccc0024061949a023c50c800d14a616247b3875f12222f4409482b7198229444eb82011aed0066047800d000227bc5298bed14ae2cf450c8ccf039622242c48f670a86201448887d1149a3b6410c850d02520ada000c301001a294c0478a1906a2191448880af140a000452a88270fa2293400c8a2b0b3e0dc42258b0318f202ec08780bf0ab100660478a19015e28143e88a4d104e0c040068a5306a20cb404f89110a7e00647928c7901ba2d2c51d846f0e9616ec33685dd12261fe423a80611afa275a00cc53f104e027c0068a530b0616242d18c890cda28ec4de81b903661ff474d857b050600645d34001811e28641da8301001a294c1a88bab0fd217ac2f485d7018e1544152800101690a460e28fab06ed08e62d58b7c82b302bc50c410f9e4a0c041cf8fd708120c9415484db021e05641a342339222110a10bc7bb0cba1ef204fc41b001a294c20c880d07ea0fc44f78a050612085c515853f1526027c4eb90d3149d085e0068a530466106c20c880d0c4628ec11c8a4d07e228141fa89ef0612023c50c835105a60b04301891109221b942c98b43069e303471c80ed01d6085c14889d70dee293c2528c4708d20ffc10883fb0a0e1fda148c08f1432357c502423b8356102210bce390f761f043978527042e07fc117884b039611942b5849b0f8a012411d869c8473023c50c83f513de0fc450282dd05a63c5c527894713ae1c0c3dd872f0ea63f1452a42339b6e08e2068c9d7001a294c3738dac815702bc50240a5811e2864006835d14a5023e047800d14a620cc052872f0f3207ec52a80d10bba08cc3398435036a02ac49387550cc6293446a87e90d3a293c18a8fbe8467023c301823304730f4c52b423396e2023a0fdc7991066247c2fd81bb0ce60b840cb8523001103465d680a48157) (q (ReplayFast.packedGroup 6 0x26dc16a85930dbe19140578a27094a1f1401882cb199e0a42252c5930dbe2edc6408fa503063c8c14842d588be3c9c19b82d5142d042e180810a86ab11a41aa44a184d61a9224dc7770a1d01f6033807c88632e74218439b80de0e6a000c5d9000112662ea8000891b43f4000414382860002245c4cf000111d62fb8000827f04fc0004145828a00020a5c14b000111ce2fa800088df187c000446b8c360002232c6190001116e2f9800088a717c4000444d8bde0002224c4d3000111163158000887f13540004439899a0002136c30304d910a65ba8428867f0d2c19f43558b260d52185c09715a50816185820486d70d5c54541d590660752041c083045d08e683d8282835f0dac11c4025804a06ba03dc3dd00f508b6386822c886323c425040d98dfa0362014c0290871002e014800a80371df400d442d8dde114a212c82b0aad107e383903a81eb1bbc07a441b8b5a3a6a20ccb8505410fce1f98018808702bc0214415894e086214dc29b05190da61b4805a87ff173c02d43878a0608ba13ec27d044d0cae1c381da863b427400c426ba23e00620e8cd530031070e5a982ac824f2db415040fb9ac602bc88f880505c61d7c2a9401f85c6358c1ae801f143e0d8c4db85530cfe03ec331401f803e02bc403911e803f0d7450d8127142a169436f86b506c626dc17183430c0604ac07f858108be23140e1801f03a21fac18e855b06821f14655401f824e1ad4301835d02560b8c1b189b701fe358c2c088c508be285436f832b223e24cc51080010e8a007c2e889170bea0be43f98bf0838717740b2c5d10001049e35a8127003e0002093cd6305c60d741b189b712d60ffc1358d6305c614dc1ae8363136e25ac50b804f02562a141a180950a86286c731845f096e10ec661855d0bba03141898001024e1f2c0e181650d0242f4510426b882a358c171822104d6358c171835d06c626dc4b580fb942e03ec0e883ed004e27fa20ac35d06c626dc1a182e31ac60d044b583ff950a03740958c33142d0fee2c081718c5e000209cc5db000103ee6b182e306860d741b189b701f604e45918a1e827302bc171835d1436024c88f85430fa2287433c80011ade27fc6a881391441004636f84691d0615c43b5876d002102063868ced009e02044b58a85142e04ac0b885370b9a00220b8c04f0e1a05c425d809508be31dc73240818e1a33b402780810a7e345441380090a42147c3dc8d81189e19b43a2892282731d14769813887e33a340ce822107e101063868ced103e01020e8c1d1045d0fd62c0851315ca12321f8c0ff06e60d02061c9fb22b21f9a058cd0f0185003e00780b087df003c71e43e9801e12d21efc00f09590f4e00784ae8773003c23940db801e036a048c00f012105ae007816a8747003c72c4043801e010a1b8c00f07710d5e007859083cb003c0f24353801e2f921a3c00f18b50c5600784b0803f003c00f4311801e45d2187c00f1a4d0c2e0078a8685c7003c84b42dd801e42aa16dc00f12f50b5e00790d485a7003c21f42b7801e3a2a156c00f13c10aa60078a5e8543003c492428d801e288a141c00f14ed09de00789f884af003c41a4233801e1f4a117c00f14f9089e0078a348433003c5224215801e2a0a106c00f0b8d081e00785c88403003c4e341db801e29a20ebc00f129e297a084c1090d9505c63868ce482b31c3402785bb1e3105365688b5f11c101f603e87268187035c06140e783222372064c81f0ce503062d8857a8083013c38680c10a7e16ec31386750cda12f40b884f90bfd003e3e68041001d02fe0ed828c816b0064057c0c1000102967758000811f0534000406983c60912030c095012604e202dc0e7141d00660348a7e801b0d747ab40018002018452a4001801a294c0478a1906ba029402d8001149633fc0578a4f01123c8c0ef88811b5a19e405a87130192006418281e903ae3f2413b401980b6003452980c9122200045258cff015e293c7918dad0cf2330436c808903be02fc0ac87cb060e0914212801882b3244416c4141855a0b6a064c05b100e003452980af149e36b436c808f14320d7455480011496016c303800d14a602bc5278dad0db219e40478a1919fe3c8c04481cb111207141ae8911028208fc40281550d720adc4a5821501920c047928311016e094a0a0c35d025102d60578a4f016a016a057c0011496016c0528a051676201c51d8603015e27bc08a89bd011e28640008a4b001a02c208ac0ff20361602058c10d169e037404840af801a016c0008a4b011e28644038603167628ec79280dd0122016c0068a53011e28641ae800114960c0463c833f1676201459e823f19fe244408680a784a6001c15840a5811e056202fcb3d0612029c003825280b7295c0308a550162023c50c80af140a017c4f78301000202945f9805a816301846d3405b9026016c058410f8a8e0e3a055c2cf0f950296409835281370c1c11740618fc6000404780611431023e04d8a4f014a023c1d18a56811f043c528808f0ed22012047c0011496023c52a810f1a0a244452880151812058467f80ab0c16077a087c001011e11ac087808f14aa00041ab80bf004e28141ef8a4b1a0a295c488842b0fce1fac6ea82a702c2077c1ec833f13dd043e04d8a4f011e295400087731496136c2f2917b0fce293439786ed0e4a) (ReplayFast.packedGroup 6 0x1c34107804f05fa099c0ec82ff0f790cde17183df04ee440c16f83430e1a013c17e833718810b7e107870d05fa0b7c249877d01b10cde107804f05fa1c3413381d9189e0bfe29b80d91af10bce01389e6812f1c3417e80970a6e1a2c24942d384ee440c1ef82e323860cdc270820e82e720a417e8e690eb2247c48d813082df0d840e140b588a60592010c02108aa02d2047c08f0931031e74683d11ffa19c2039c8270a7e4042010c72f0036031c03f802106a61bb4039816f045e0254163843682df198c2a98c6f001214e455e87bc80e700841a986ed00fe031c39786b305a605dc0b9807302dd0b4e010872f06a61bb43598095115a12d40c4c19702c905ce37686630ca631bc2958ebc82df1bb433185530ca631bc2958459090a3fb207ec0090cc63772010c4b50e5e006c41387ff00fe031c01085430432119424c8e8d237619cc29e8fd702d1008625a872f0036209c3ff8021078e016c3e883a31add008639784b50036209c03f87ff05fe031c1cf87e301fa14f403a8fd702de05cc02d830300420b4c15682b703110b4e1d8855280430c0c146853f044e1f8c010834105a60dcc754820085a70d0c156818998a63f3a010c6b505a6089419d81ed0fa2080401081da81fb1cbc25a801b104e03f43df81890cc503f6397801b00fe209c25a87ff05fe03f417980090313065c0c4867281fb1cbc00d807f104e03f217fc0970a721df43df87b9056a1bdc17f42b3812e02543be86ed1fb2194c47887bd090a0bfc1598b970d6512d625a822f0bba01fc263cbab051912d6229801a82ef1bb4264407f82ee1cbc00d807f096a016c41987ff043d01fe00d845300fd104617d83c087cb0f6402d43c1889a116c03a417780360f94608822f02ee0f0421b417782ee13321f2c0c70996131c14784c7003620cc063872f07ca1042267c1f500a6300c3c9441187c210443c944c7898e132c1cf801b018e1c0c38082ad00aa3a4c10084b51d92016a263c4c700361cbc26e8352899b113403a411b8236089a265c0c700360a0c39784cb07461a0414e86ed07c61c82265c2190a8635bc25a805a898f006c06383e108d6223225ec46b001112ee29c8434896b0f6406341dd90660772257c44d08b6063441984ae895b052c237849882ff14e42358672818f031c0bf87d100ff08bc057801900fe12b2258c83307be1c0c17e84af9a3a0942256c0af0803201400c42dd8d0e0b720bfc0c702fe006c397835308a6105a063c28304ee006c397828d05c60c04200835303b60e8c22987330e6a209c3ff839f16060c041508155018e02aa200c2e3015e00647e6828d05420572155c2ab05de1002253c53f190d01fe00d883300fe0a0c150872f0ebe0fbc37687210f761ee40bc82fb0a7a0ca403a8153096505fe0bf848c86930d24100448d845e10de013805a877310dc72a416988ca059424c816917ee2d2c2c08437118a122426c417f82fe006c41980db0e5e0ee41d184530ffe1f2c2a1821908ca13721dcc7e31f990b76344802482ff016c0bf821f804e08ba0bfc05b051a0e84171827701b60a0c3f18fcf0e661cd40bf8324818f07a4063417f80b60e8415080d502aa21c4606817f05b904d66ef8498803702d422a801b03b61bb41418135043e016c2468b77055209441dc44a5827212642778508869b2e4c1a68b94891b08641e985430f961c54401421f843e000a211c47500e90eae0db83aa843f006c22a842311de087c23bc3d3100d087e17e81db0e5e1bc45bb8009100a1d7c3de8cfb18761b342a0821f09ea12340b884988847115400d81db0de20a345e785530cb209da111c70304450b5e2f082d687733f3c188c3111c610ea68498218817f11d405f413580363f3c09a82cb851a3d6c154413587520c0c02d401b826a016c00d82cb07530c041ec827685970a0c1dc80190e6a1ccc1548bd105960a721cac8050ed2024a05fc47300e9024e67f8b3d03bd01ee04980bf00f5006e14183b90032006c5e8829c871320a417e83db0f25006e141867b00360bb679b821880371a341a9813500b60ee400c82830e6a1ccc33d82a90e5e006c165c28d0542201459e82cb0ebe1da402b8155053635c2165ccff03c30ca4402401b9052078400d82270596365c156401b803609420f0c41708ea11cc0f081ef05da0ab40b882cb05aa34440c98662869b05c43bf8c6e859720a41e282d51fce1ffc3be86ac84e30aa4100826f812205ae06e8b4e826b1a3414183b900320d4c39a87330cf60aa418182cb0c061834305847705060a8409a838d072a0ea41a6413587120a0c150826f04e2077c0b0815301aa0ea416e8133026a126409c816b08e6108c03a84d9130614447d8829b064911de00c845587de20121cac3950e4604cc25f81388723081c2bc42d5905209e2165c3b9033d06961af8200833f201c00c4057834a067c02b429b85c60adc2a982ac85230e7c1c840fb8d021d8c583408181d60912020c01f05c60d8c4db8041142e11947464041803e0b8c6b180fb143e0d8c4db83430ac20a4450a870d009e0cdc2dd853f1e32148423b8d450102313c0208a27136e0cdc28c85210a7e16ec027870d097a158414d81b90a8601d416584550db228720dcc1b908b619ba165c9b70b760b54499856f144203743c381b915750a4600f82e3056e0d8c07d8a1f1ac6))) (q (ReplayFast.packedGroup 6 0x114c3ff8135005d0d3e0e3834b8e8a209c229800104fd08d60e387130d6a0d240508a27008629b46028a1281432b440228805167a028450b823513d1028656880450142039c1628f4f080e0e844f343498ee61d144138de70ac6244c3ff8fd70a7a22d407bc6f701ed071e3e881c7068329b452489fd0eba29ea0e3c453038e14fc4138b21066d0cee386853f104e0aec2ba43378cda19cc8de84988577114c256421b87420aea0e3c09d0c8a1f8c0e3892d147229b40a7879b14f63c24372874d17f6086a0e3c337038e0976403860308a6097401741c7808a0cdc40288070ebe180c41384530932051448f87ff073e3f5c203853d038d0cde5108a1d0f66285a195c5ad09020c6a18ec3eb06f90ade146835b056e08041f882ac863711942bc42ff881a308c20442e3942600642c48a27125a27f47b3834f02c221ec58587f0858729d433c8a4917463cda15cc4e709d2309a13dcba31b9d098e1d081c884bf00240a5849884bb165424c40a184ba0d44050425d999e27b2050c0a10c2203b461a40d98e9e036211acf1f1a02039e073876e843f3cf423d421ba20e0e5a05ac4650169026e182809a800310e403e800083b30884130404186ba01020e6c465039a13640b241d592562aec7c284d104f60022056c2630159073e513836713c9030e14e80c30fa2062611381db0db61c4c0108681039d030e14e87130042109415687d118c2076a060c25d04be1c3402940b388721caa04bc2fd0f8606245f84045812e02bc061804505520c7459d8218812f030c171834307be076416181bd015e0704117821f106611341339040808b02bc04b83df05c60bf4061804503b20d0c0ea8077045e030410d82c30166421c29e821f9fb610da059c5b105860bf44958777076218941ee80b30afe439c82082b9046a1e7412f421b81860d0c17183df03b2011404b81d501820a7403b822f063a0a84154821f04361c0c195808922f634147918cff03be3b6c0b042f7887e1c9210dc2fd04361ef210fc077045e1ddc10f421b80ee08bc17e821b0a66087e1288436843734fc5f887a10e49030617e86f7018236d43968d7307150756171821b03aa087c1ee8662843f0b8c1ef821b03aa1bdc61b825083ab0b8c061805b03aa20a410f41d586860b8c1ef81d9008a086c06086f7012e0bf413c87c317e2198c69f818989ea0622060c6f705fa39840ea866307621894060421b8186025c10d805b004e030c171822f07d20a74340807f044e1f447e781e518e90bce41484132166100c3ff86ad2021086e061829d063a0fbc1718097044e0f7c17e81d90686086c1178829078a3f3c2108c4304a2117c2228579023e160210dc0c3053a0b8c03f83e9012e089c022821b03b620f425882a884371a0436d83f8812f0f7c17182fd008a076404b870d041e124c10d8d7885bf231c12841858bc6177c1df818511410b4e2378164809711241cd804a85831c9413ec44904a1036613e8724812f036404a8096857b1c942b1827d887201d203ec14b125601f2132c2df00f106de41584530ffd06a630e8ccf03bd019640187650c9d0116022834b00ca0aa417183df03b203240d4406585c60f7c0ec80c906860bf441981bd171606dc032826507aa099e0bf825084cb07641a182e307be0bf40648b8b045e0f0c21b40c985fa247c41480c883b301148818348839f079434d41b785ee0af48ed41a98e5e20f4117415788920592064c3cd0261030e1a5804592b60f7c022870305c60bf40ec88fd019227ec0ab8645018620143af87bd036e27d40d486a30a8205e4396813b07d106de0ab864503b2030c1ef80450e060b8c17e88050ebe1ef469f87610e4a0fa20d4c0c307be011438182e305fa20143af87bd0a2610c2061c15701921cbc32280c282af09dc06489fb07be011417182fd22060d0c4f88b8b03ba3f6c17940c98fa20112025c3c1089211ac0b2404592b609dc8818343008a0b8c1ef82fd1716055c3cb89fb00964564064404b85c609dc88181b7179e0cac13b81d904fa440c1a1804505c60f7c17e8b8b13e2055c3cb89fb039e16941b18d05080a45ec47e8edb02c221ec0d48e3b0096201a0e7c1d904fa09dc372872f124e1fa41f4831b1f65066621c8164809723f413b86030c1a0594228804b13e9055e13b81d904fa440c1a1804505c60f7c17e8b8b13e216942ee80c90332195c29382e304ee440c0db85dd07be0bf420e8157123e2f3c0b34157996627ea064c32b04ee076413e91030686011417183df05fa2e2c4f885a506c623f42028421105227ec59d8b3d08562014013917b1db61f9c6828157082a09943af89e70e5e1144160806707ba27d47ff86f70d95011613b832b22060f7c171839f008a1bdc4fa867904ce27c40de80c9063a07044fd8f4b106606f440386030f6219cc2d885390202094462441c19066246c1e683c5123e304429e90b3202222341ba40c9a2060b8c0de83e70c4e070429c81cf0191099e17182d3078a279c4ad827703b209f44fa88fd011233fc79181c510960122022c32b03b209f413b86e522060b8c1ef834305fa0b4c0b9891b0796149c29e8c4113e201142d2826685a727ec1cf82e317ea0fa401387eb0fd2279c2ee872f1fb610e41cc800084cf112c24e41d984ee440c16983df066e0d0c17181d90ea61cbc06141d985be) (q (ReplayFast.packedGroup 6 0x74531859b14da29ec33d8a27125a27f41a8805706021f2c09a80bb14721204552858102d6272a02bc341000b201c05390a1014e001446b8804800b007400280a701aa201400f80db11aa183430584c101ce1d843b4832900ae0e5206dd06d11aa201420c80db01cf29bc36c813280af225c2cd80571fa21704373896b227e0bfa06dc59b0c1a182c30387610ed20ca44fa81df112e0d4402b86e705fe069c0a440a781aa001400e80a7100a007c50e8a210cf62414306860b0c0e180c3b4818b03be21bc06d89e9022a063c69b900f06060b6433f81e91535036e6288cc501ba045c07840a781aa001400e80e714ce007c402860d0c16181c3018769001e270405380db0cfe473a053c59b026a24644f9834518f2029a073c0e71009063e08a81990cfe37d40c74199812203741b54115822a02441f581050cc6002470684890721057e5fd81be81cf1ad406a80050c1a182c301801d003e057c07382c5067e003c0c089f7138a0454506415f8b361d7c306860b0c0e180c3b48329072a057c0cc81c70cfe37d46f1818e838f19ec586809100ae041436b84c8833319ec2cd8115161a38342a9811300ad057e44b867b0b36106402b86e50dce0bfc0d3814913d62a944d94149998a0c04129412b981a017c06e8117821a024206ac0050c0e00745218dcd01aa2f4482e40d58c0e28fc00e88050256007c303890d150a1834305875f0ed20ca40c581df112e21bc02b86e50dce0dfc5f382ff0c9637840788f250aa6052202bc8b717f612a4166815501aa015c29784090896057a002c01d14ba00145e88a5a800b001400e8a5d1436007c08b8a070436201208bc01f100a158430187670ed20dec0be81830c8e04544df8357159e045a002c01d14ba007452c8805003a28f4308860f0f4e2a1433d8a1b122a1da419481cb10f2007c79b8305000a3d9c0698317047505a62398198826b2b2c81741338eda1dac3068aa9047e04a4158412795ae036423a81118792051424c8ba702e1036e08a826f1381035602b8228818f049c48640738b36286a00ec01d051a01cc063805b07420c0c09a40c7869601ce00e801900e6016c0638283053a1a041f7802101aa469405a40d586060ea414e40c780e6007402d8453051a036c413834f0fa2076c063846509323a346af816923760ab43ff86d30aa5031e00e87d1074613cc10c4073803a006422980db02220fbc14e87e31f9e209c0398189038e0aec11387ff0a7a311c10c8465063a3ff4339401d81b6209c00e874501aa04cc2c18589018e2922099c01d01aa1f4453683f304d6289c49687450e26036c41387e30392284c5d183a11b86357c841800d13ca24dc1f88a75149204cc15c83f683930d2c00e41338cf21a7434d838f089e0e9418385dd11720c92063c45308ca031c3ff40d5803a0d2c06a412586060e8475b8bd481ab1d14413802f100e2014301875f0486114c24c87ff02660a4200ec7d1003a29ec51380db14da19ec06a85830b12167c5248a39024a284c1358ba3074215343e540d5803a29b40e48a7514f6035450986d90cf624b41358ba30f962aa40e6cbfb0e9a370c167815481ab007453681c914ea1b6453d867b17f61d341358a6d144e24b432287e300e628e40a78aeb03d20d941cb8b0301aa2dba0e4c01d14da289c06d893713ca04446af8a128223044406d401d8fa20072092c3d1083604920dfc74d02a903f6397891f0d3a1a6c0a98246803b03f446a80db104e114c0df8465016a12648dc8e8d097e231402991bb0b0205fc3398105001214f426c801d038e05a43ff872f0b3a1ea43d781d911ee097413a8a20838f114c413818904fd06fe07e88d5037e071c4ff84f3142d071e12e81bf88a603f441381890ffe3f5c03981bf1442287450f8a17142a1d8436c8c68837f0e7c0df407388a6209c0c487ff1fae14f415d833708d601cc00441bf808214f4403889b081103f607e80da831f371450640fd8222209c229834f031e119405a8e8d09320ee48dd858102fe041407e418f82221e34413811108a60d3c0c78d630d6a191401783a1060606fc4028b3d03021024162823108f626ac07341bf837e072450441bf837e19ec3c489de837f3ccc4ea8be91e6d063e22986f7044a154c368866307720b4a088c82708a60aec331855303121ffc1e38fd70a7a04420c4c2bb08a6247c3fd8145174e12f424c40db838e036c146834b00b60e8402d8277060204d63a2838d026a09a4237818e81b71f440e38283074606fc0c480db039906260e381890539073617182188313071c13b801903b63174156833b031106fe0e383a3037e036c11a821881b7036c79b41bf838e09dc0e681bf0431073618083a31e6d071e0e382e3039a1d140e388270ee60d2479d872704d21f4412a86d70dee074c36a845f005e01141a98a1d142a274422581ef11be3b642948fad1b7236a465184e300490d4e0178ad1163102363af808d08b907360e681c7046b209c2298465016a12641a783b904690d3e1e784fa839b071c0e682e3904e114c23280b5093246e44628235863616042d886c4839b071c0dfc82708a6119415d8499194205140e6853d0cda19cc2d881be838f1f440e380450c8a08d41a78ad106a6289c536879b149227f453a8c791e4a0fcc33c8589117e0b8a1a9cad1100e180c09ac745104e) (ReplayFast.packedGroup 6 0x34c045832700560a8c34b82cf11520552071c00105fa1c34414807905c21e4a011c23705520a0c011829d054215142a3830106620ccc07181370c163382094c30701f903c6000870d10521d1403c8e691256064c0cb8ae48187024401b8001105203c400c8a6d1472053c4e58a750b821e8c80e836301a619e42a385dd018503c605a820706ae024400080f102ae04a4000813307c205c42bd8579118a059409c847517ed04a6048906d0122170458888d5016a0114000812902e20f6c568802f0f962aa40ad8dc30a8e0b3c0f8824702be055434d8a5d0242177c79c415783b6089c0f2807f05060a7436d8d3a81e302d4103809101be05c42bd857902520414462892b1e15037e3a280010ef242d469f8c06818703f45e687fe806f00dc00040b58002109404880c301e20f8c22980b5093223142c083e102662fdc25d80088187024417140bd8002030c141409780021d1417e83e107c624ac004853902cd02460c786f700020bf44148097017a120404886630f82219c1d740918326065c048402381a62ebc2ef85e30aba20740f882470046037c08c409780021bdc0c7882902ae03240b982d51a7e025c33141578002052417e86f702ae081c37b88ef155a05c424380910d8a12920c7c6f711de2ddc0ce813f001105ae1288000827f00040da845309320dd409f891e82af0db433f8053173d052600088290ee61d1413c413586c63aca099c3d9000104ae1818dc301a63dc41d38298824b415c403411782e204aa049c33f022d019e0928093211604ac0b88197154e019c56b80d88257055c12f41298af215ec46286c5027101be2b08807100a180c095406780de0514052806708922b12049c12500021d3c1ed8093014a11240044125800211d4239874f00ea0a0416f40f180020f840ce40e7800220ac22980b508ca0c6c33684eb077103460908d69146502ee1f08008814327cc4878a3e80e701cc000409387ba0002039c46f02d2126427e813f0e9d00d602381af023206b40708248800302bc000401d81aa27da000c7d10001003609688ef0f490016305860d061a03c2000c00d033e003400e82a9051a001401a800100b637e4100860307a603fc6c485810b6a000402d8073118a165409c4073800201cc02d4035801a0064403800d04ee0c040228019003a0aa414680050c060f4c30680350126028402d831507420e34203880505920a5422b833c81431d1403e8fd7204e019a049c0050e8a00743b980931e761c9c392805b1a7e378c37b88ef19161ef417c828a806b180c0b4400d800a007401a8001001a24145138a1b143a27fc0398a1f19fe3c8c00f8303022d0036002803500021c4c00e87e3014224b45318a6d0172284c1f9807314ea007c8528ba3001a2c0c1d08325210603341c783f71ace1e6c05d896b14710286002803500021c4c06880e7014200ba073c005006a000400e801f01ce098c50540e7800201cc01740d1806a00740028001140e201c402801f04350286403860b0c1a3c8c0428895024901ce4528de280031d1403e807308e60002039c3eb1fae0e741f68281001201d422484750149019e0b48423093100d6002801d006a454410a80b90ac23cec047807306a2019c1b483090b36296c791821e811f166c4f84067800a007401a8067017100d6002801d006a289c5318a6d13fa023c53a83f3125a1c4c3f1835106020cc41088abf0666185c0858fc9026a19e466287cb071e0b6405d83f7181621ac1bf84a2811f001400e80430126429201ac0050e26007400f84190142023c5688035143628744f489ff143e19e41988d6f19fe0224186403581ce201467f8b3d01a21db40ef80351102049208bc6790db2022455487cb05b2077a078c60b0c1a062c042886f113a0bfc0d3864b063e156a047c00500cf1d1440288070ebe180c17b8067011e11d415e40a1803a007c00287450e261ad43b9872704d2024c4028807014203c43018561143627a44ff860d025503c6568801f100a03c467f83351a020b140c089e681e32c645034093800a1d143b982f71bce019c15e8b3f08ea023a01ac9e7141224041a886791e46201c305860d012604a40e582cd006a1f2c1868330806b1f240f3803481a327d450583510612034440340e794b227c45038a5b06a20c2433c8f231e6e087a06dc39d08ea11cc8ea40579bc60da200dc59b14b900163e880050032115400283a30506007400d80570032201c2a1821903b60064154828d0c0609c455281e501b607a435040db85420b641ca405780ae00140cf4057800a00741e986030746015c08a80a79ade016a02bc90b04ed0016002801d14c6166c5368a7b144e24b402b8903003e029c53a86d901ab057c3a6867b15520352053c005003a007c5138a630b36015c4818a6d01b6029c2cd8903125a1f2405d8a39154a272c0d38c5506fe37dc14440a794da29ec33d8ed90f960c0405340db800a00745138a630b36015c4818a7b0f362924536867b1db21f2c48780a7860e27f449b81d1014e279202bc00514da015c53a86d9003a298c2cd8a7b0cf6289c496801f155204d43a6815f01ab0b3c3e583070052157418c905280af180c0028a7b144e007402b8937039e035408a90a481ab24dc4f281d114c6166c536867b0f361f2c09a8ed9060e029e3a681ef0052414a02bc603000a)))) (q (q (ReplayFast.packedGroup 6 0x27a200ec4c3007e006e232857a802708cc000c7d1002601cc00081db0746004c04980bd0cc600dc02d8023055a0a0c0108d6f0a860864706805d044d000600080131056008c01b802f012600f400d89db13be070c47c80288037004c00d80af0046000400e8adf125a29ec0b78f3f004a1cbc0db403d8dae3f4408986630a7e05b2014c67b155207346b7401d802600a4049801b08a60004415801d1232299c01281b7007a07ec48f89f3037605440bf8a65091e0e143d486d5086a19dc22f85730c06398c51f4025802600dc017864500021f8c1cf891b09b60c0c6d48dc306460c940f18397004a0a246f4403d88a6000441581b7123e06ec01cc17f070500a6011816e803b1b9c0098037005e00045548dc303de36a465a88fb073e00a474f81b68037114c000858301ce0b6c01c809c80271f440578013000201dc009801903b600f413b830100460ab401082830746317414e82ed1e6207bc3748227154a207410040138fa2008c057801300561d1400083c500fa036c20b401380362a14057803d008a008c00084050fc6012400e8a6d125a27f44f281d10f3629ec18081ef02c6359c33d8012803b00f400d8a85004602bc0248419003a28fc53389f3040a415c2a18c330c12028419f842f0a2e03ac30e84aa803b008c00e86e713be27343ae89d4803b011454284190046015c00e902f01a9015e59d8a42803b34640f788de803702bc01e8023003a02e41ab9151011e2a9400d805900ad006e011801b0b3629644ec8c5d14b500760578023003a00ac02cc0010a6a049a00ec0af007a01140118001080a1f8c00e8a6d125a27f44f281d114f60c040f7867b11be35bc5fd801380261a7200ec023007a02bc0248561000220a46f1802f078a0074128844509122ddc0c385790b02081c08f812308420bec3d580bf082d0076022841900463f4446a805f00b21f2c8178301003901663e4815b00b241c202fc8d5097101662a285471552237c06a8bfb0e9a09140f785e306ca22ac4ee8dd5089611c44994049808a29644ec89f114ba07bc37383010cf6056a01ec023015e04cc015cde3005d008e3e8803d0056008c0578adf00e600dc3cd8058807b00ac0118569009200ac0008829004602bc56f8019125a298c4fe80450f3600f453d805902d6017c0388a7480bf042c36c8b3480b309ec53d403d815e298c49680190086019c01e8a130216084c5a14049814e04cc0158023015e0b0c56f402b809200ac01bc001078a06240db402b806e012400084251002022c0228023012200ac5688059121a28fc4f68a431406373451489bb0dca1f2c5e98c0d1f2e02dc5fd8aa90a8a09b202cc091100200dc024808b0002109417e88290046114c568820d00be1bdc47780590012024e237813e81170004414808a80bf235479b4049806e024c048802b000220a4011804900be29040b580718efa061c038405f805600dc048809300be1bdc2a1809714b2297433d8037121627c204bc60719d23aaa02fc8d5121e27d2024cad1005e0124092805f1b9a1f2a02fcad10f9619ec59d8a5c8093011454287a7020201244868a3f100e183430588051e9e04ac02f409381221ad446a802b00462a1401b8801008a025c0638093016a1b5c3869077015a02ac81780d5148502d600082fd10520e2448f87f9014a209412840ab8d6a200405686071aa208e2049c045018e1f243d381010a86024a04bc80115a21f2c0248c7f100902460488073004605248314091812201ce000874508a606dc6f28073079a24ac06c40918056008c01b804500ce2b4404887a7020201244868093947e201c30680928123019c01b800115a200ac01181490e8a20a404882650299024654287cb0cf2415c278404996761e9a01bc03700020f8c212802308a60f84004853908d60c3a01bc0370056008c54280a71002000404b80910092235c0978c7f0ec2150c06840a7a02a000204bc02302660004017901511aa13cc52040498d6a23540118133100200bc0488097145228f44868a3f1cf6307c3e581e900920b6442640978d6a170446a8c0f163628b2048c00107c20db417e88290e1a2d8c3c9891b019210841c18cdd1a3e209409c4037800200dc03cc3e3125500de04b874500020bf441487bf00f234fc785402b800201dc1d180370055022e0de81c1033500de00080770746000401182190a860f64053402b804609dc487821880471f4405a8091006e000417e88290046032401588d50116030c531801914da28e40a791510b82037c53d892d13fa0c043a68aeb17f607a41b285e30156057a061c023012200ac06140df81fe0f840b8858107c62b74004851302cd030e000812f1009022e11682648057008c05a809101e200041bc80c9006e0bf4414806701be05c40b4891b0f2e04c421080bf03620bcc0ea892b01fe0fd40b34023816a024401b8001080a1f8c1ab80c301e22354071872f123e054c0118a7b14c600644968a6d139629d41b180d30db2113c0948fbf0e9a0c942a78d6f0309008e01b8091016a030c07880e3123e1d6c00082fd0e1a20a45b1891b09220d5c05f81110116008c8368ad1008a247c0a9872f11aa043c20c87cb0a8e03f436c89f50056270a087ca5b09fe1b64087402386ae076c011820081170db41f0842102e2337424c4023808a008c13b402b8602) (q (ReplayFast.packedGroup 6 0x285a00ac0d50056041c20c904f0e5e024400a402b80c205da007c00d001e00968c280b6801f003400980050dda009401d8005001a009411b807d0056030c67f80130dda15845bb88ef001205c40a58115093203442ee8b3d100a0c046f0800f04a5009600986ed0d1a0a140128285002600c402184190029010e3768b5919922a32018cd05114a10642f0802307761faa012c02b16ee23bc0b88009022a052c24c81390bba037c27780ab02a61f9c3f582a708322eac0518015824e04ca006c00d14c6245405e8013000a1bb40158027077a281c01483d914ba00544f88c09147a1e9c19f8024801b003405b8013000a1bb40188de3014a005404f4031816e036c376800701b200c402e80a5067e0c0400a80ad0226038c2a481a90a2e0202018ccff006200ee04b80ac806301bc22080d0801b004c002800d00521bb401580150062044453d879b0ab61fac3f38737062e0a9c16e87ca8063015c1ec8419024d00ae10a805f22a100a63b98743058100360158013000a1bb4006811100862f2c3f587e7077a0eec1398a7b14261cdc1ec89fd002a24b43cd8a490a2e15241c9400d80261bb4003800d07b2106459d8015024e290a00acb7704a100365c18014800f0bf437687730e860e2c00382c1001a1acc24f87f4802b009c0938a0c800f1bb43b980f6800b00146f180070192006415485e1098e0aa4064808f0112016a003c007002a464405b4015800e00146f180130d1a005452d80bd122a281c50d89d9076a318c37087eb13e217a42f5904f1e4600b45e88a5d08fe00ec0f582f1147a02640188028802b00140038de3002a03c405f809f020204c401dc04907d6024c16340158b3617840628124800f0014009868d080a00ec53a80b714c624b408889e5214a02e437083bd0fce1fac1538273000e29ec00a8cbf1fc212cc0b082cf05122264175403b800a378c01d8a5b017a245450389d90dc20ef41ec89f11f223c8c15f84c5176602140e28155076628f201dc005007603c405f80a707b2453c068403b800a1014009868d107a01942f087eb054e166c593868d1a0a001c202868d007503ce5e8812080cb166c2f087eb107a0a9c6ea842b164e378c4e781a30dc22f44682847f09ce302c2ac855f0f8a034c190855504b1001600280c900320aa418882a901920194044808f80fe20f2044c477006700cc222825080cb0aa416b80c8800b004c346800514ea02dc531892d022202e47098bab1426289c1de811f0fd60a9c139800714f612cc65f82cf07b227f41088330800f1c4c23f84e30112193a002c007011e001c032859b018a02fc098809f01aa08dc009849b01863c8c06d8561058e034440383010662001479240c580261a3441e85e10fd60e7c1538b271eb60ef459d8a172142028e389847f0092138c27387ad0c9e157c30180c501a604e44db843f08cd0196032808f817a01de48a808e80cb08dc142807c800f001c03b8215018e019452d80bd147a1e9c05183d913e1028e66783bd1e46243c178849680cb01dc00382fd080a004c381868d00ca00ec0944065842a1d0c032809f967602b2032c5e10112019203bc00700ee296c1ec89f11e460afc042c56108f501de17e80130e061a3404280bf0262166c3a180770113180c0194077900601943af85dd00ee1c9a042c59b05fa101441e85e10e5e01943018033007720f42f087eb054e166c6ea842b164e0ef40958bd10b362c9c2f0847f09ce302c791855f01a60962019c04904fa04e2003c03b000e1f6c10a8303004e02fc05680fd1cc600cc401403b814602f2003c007005e009c09880be805f282c5e88a0c800f004c3a182fd0e061a340178303004e02fc2cd808919fe3c8c042818b0396221443b886f109e00ec003807980f2027a003c23709220134003403b81a230344028c9d0075001e1818561046e0cb411680c11ee204d462a83a701e6001c0f9413388862882098cbd101b104be5e889f68257049c5374129817e03f467080d881ef1d0c04f40918ee6379c39280911a7e03da010c0211541049e67f813b1009000600081d6824b00047a94123800244e2041c0010105047e0008338822f000425041138002432a088c001128501ae000806a821f00041c3410b8002460a080c00103f903f6000905e81e3000483f40cf8002033a075c001215d039e00090fe81c7000412540df800234aa06dc001125103660008a7881ab000412b40d1800227ea064c001045d030e0008a24818300044e440bf800229ca05ec00114c102de0008a80816b000451b40ad8002291a055c0010c01029e00089e2814b000450840a180021232049c171089204e2038c83312561ee43dd853900e102463dc8d3f0e49023e0ae8a1a81170424052407d800228945088303074220144038181005a0b1422b889718f20ba2039c77300e61c9a03bc287022d01ce29f86f504b501c617a800880cf178418985c280bf2a941ab405d800228441ec89fa80b30bf458a836d07c603041108af3033a2ef201bc5dd08ca39e401b4049828a249c03e403f8bd2111c80e403d86c6167c1de8b0518961e8c3e5843d060a0c1c04d81ff02ea0eec21487e8806f11942d6853f237219bc24c8833237500a62a187cb060e0c14487814107fa3dd2012cccf092d008e0118443142d008e1d9861d199e05840ae81df067e) (ReplayFast.packedGroup 6 0x6c05a8023018200940539015151e0342012c0d30606312c2a4885d1c6e039401a402380c6004c00b80ad002a029400d80b5021e044c18180d901b6191401180a70a9235bc6e18da90d123e9401585dd072e111c012855d01a203346068b43048a03b410481de80573db4613844705b900960de88330071008e0528013002a036405680db10661a3411b9015033603441cf83b70606152428b8cb5071a093414b8460803720cc376853f030e1d0400481b508de19cc22d83c10eaa38fa00bc063014a004c01180d10dda005c181832b016a11943228c0d16860374101801b0b023c5c02185b108be1d7c33180a70182202c0bc86eb008e0824282837680471bb414740178656160c00e8370802b20cc37682550259002e0028013002a005c06482a10032002c146843304ee0084007c04b068d002e00b829d00320054002801300660a0c1f7800f0d020ab401182190236008c10c8033050601fc3468491007e08042a18681197e3ba461e871d060a0c1c27284270015008e019807f05061194015802f06e2080406986810e3e1c7413484bf02ca177422d83c10ab61d547f287c918ad005e00a80050c8a004c346801714ea02dc4968023144e0ed40128a490f3613dc2c48bab0fd217ac0168a7b0d021ce41eb84b3197e243c436888310d20c14183809b08da3aac2b7818301de185404c8afd0dc207ca016c68d0e263ee423f4025800a119405b8a27076a24b45d585dd0932012453d8681004a3a3401b89cb1472034c551803c804b27f408b83010aa232fa011ca750c8a1a340198a7b001e1a044f286e1004629243cd8589197e0c141838fe115fa009451c893f081e060c64040258f36292405b8645092200fc4e585e701a63ba42f4840b0016103c66340238dc200cc53d892d0c8a00ac0178a3906e2272c06980471c6e3f8407d811d023205ec1bb81df0396118c16c809b197d005e0028013002e008c0128055026219143468031076a031c1de8aa117563c8c01684e917a2290c23f804d0c3a2ed4086820a804b005c0128055943e02fc48e8442804b008c0128130809b271423f82a5013100c65e88a20804b001400b80230ac2191485083b51e4600b423d4023802e005400280130e86012c8458009004602fc50f8bab0bba12b2011c00500261d0c00a804b211600240bc8017004a191401180db018602b40878e1d1e46062c0c881c5117a22ec4258031016a048c36f8e970a62125421e83ad058e0342018c0c3000a004c3a1804b2116002401883ed020100c6248810f0c8a08dc018804d018201ac07381a109ca17b2011c3bd018e1d0c025908b001211bc0248499058e0f041498022806314fc0ac40258e86012c0248465093204e422d843f057a24ac0c98668802f005400280130066003c012891d017e29bc4ee801714820ecc1de8c09199e07840aa4017817e00cc537891d080a1914015802f1462270c1de801718120152012c013000a0054019800f0062015c063802517a228cc521835507b204ba012c02517b9015e00a8013000a00cc00780310d1a124401f82db00ae03040568113014e033c06c80d30dc21a0404187cb01ce38dc183824f09ca002a02bc013000a0054019800f007e014401882db0e0214fc24888330d1a03cc02b86e11c6e2f4452189c50a860ecc60e8ee90bba10ec03684b701c2117c0058eab049e180c04684350ea9015e8a38804807f470c235846f03ed00ce02582508063101400a80050c8a004c232802b006600bc1b8800f0062036406080a7016a011c3708933195e04d2018c3bd161a03cc01883250776464c5e88a33138a00fc02ac11d02c221ec3164031961a1f242ad85dd02ca23142c080dd00622f445198ff5138900c63e487c713a600f44d8400f8e06003c22d8755095d00be23290e70a72094200ac0150053021c05b4015802a0282003c70307c6001a00ac0050c8a00bc02a802900ae0052014c09d0026018c05f80b5015a044c05281230dbe3a5c6e18029127e3e9430880a501b63c8c01881df014e36a40b04055805e001402a80570186098c0524057804e1fbc4ff40558026018c05f8113014a00ec7ee80d8807720cc380853f0e86001c25381b508de0bec1e08672805f0014017806308ca030c052807d06060e8411b8f7102023a34060402f80260014015803b005e036c05f80b5014a033c06c86810dbe0c0c6b785450a8e1af414f82030086015405380eb027a3a4c060880b02fa0472021c02b1066119438182fd008606f42d883790ce232a41e0404380a6030462b8260805f00ec013802e805720cc23291b90056116c3aa403b802600143a1802b0ac2191403180bf016a0294791803100aa029c89180d108f63a4c118811d018100c63a188330e062f3c788402b906611948dc8411094d00a605f80b5015a033c1c080d8804b1b7c4e94015817e030c05a80ad014a01f40918f23199e060436f85931c3a2f541208376801f0bf441982230eaa06ec133400d804e282c5008a0323520e0450640078e8601c2002c00d055203242f084c7001a03241548013000a001c6f1805b0052023a003c0c90552004c003808e801b003c05e800d00ee298a007c00d004a0014007800d00261bb400a803b1bc6029406a86ed16ee00ac083830b100a1d7c07c4015800a003c0068013050a00542f08bab1676))) (q (q (ReplayFast.packedGroup 5 0xbf403c400d800a0114000801f0026003400a8011816e29d4531879b002229ea00ac005008a000400f8013001a04a40028045003e004c00683d9000200540138a0a802b00140138a07141a41f4008c067197d00361ec874302de083c10e870305fa2d1c027841f11d202cc1578075087e468c1d54009801a2a1407e80ad017e02d46678010800300140228001002a0adc0028045068603a4100835f00120ab200ac00506860004020804501d205bc004c3e300261c0c0ee801500a6300c430819d001201d429c845b0869005629f85ad03ea008c02c86af0195000600a8001000a0114100835b051a0aa406483d91c260ffa000c013002a0014022801700020a3200bc01907b20f8402d801b000500560028343008a004c00e816f003e0bf40128703002a014c1038c0302e215e42bd810519a500560028045003e05bc1a182fd004a008c00b81050206005424580ba804b08743cf4017802e0fea011c47d070500760028045003e005c009816f0037051c17e870301fe05c42c083830a42120c28987bd0eaa050c0584017803e0f840224005815e001200ac4791a19002e80a8833037a0dbc1f0800b012a0e0a005c6ed0cc6002436686530a7208ac24287b923461d5406b81ec800b0014009800b002a009400b801b0046007410c828d040208f40308276804b028400ac01300161bb40028015002e008c00e846f029600a425681390bba116c75280a900d61fac3aa86b3073e0092014c14b08de0254009801b0a7e12b4226845b07821d5409c802900a201cc07a84d880531bb417c81f9071622b435940238036005c376801d08de052c01184ad0272116c75280a90eaa1acc08580259b6a01ea011c1b3029611bc04a86ed0a7e16ec21681b90cde1d5422683c107da00941c584d9027100763768663003a00a4004802308b60f043aa82ef0f76199c3de40238cc61bb400480170046022c376875505a2085a014c01b002e1bb429c846b0046116c1e087550d620acc012c2b50555008e0848164803b061c197401b87ba20cc3768663003606ec00e401b90661bb4331801b003b1d543dc87bb0a7a063200dc83308b605fc0fb40178dda11945bb8017069a0cbc0a584ad094a116c3b987430579005e3768b7708ca0cac4778009029612b409c845b078202a43aa90be802b00a400586b5000a005400b806301b6030c05680a500fa0e844038805199e0c0c0c0840905ca115c173833510f2006c0608549196a3b44034401b8c8a043458181aa802f0014005801500261bb400b80630182030c05283a12191005e2d8801c802b19140098405002a005c03180db015a029406c8113021e) (ReplayFast.packedGroup 3 0xd6c156828d05fa20cc00980070e06133c419875503760e0c0ca8420800300340648009000a0114000828d002600840648027001e016a000c001001a086400280090026004400a829d0386089c37184690032005c4998282802f0324013803300b5005600480130002003410c829d0a86005402d803b1fba0a0a00ac03f00110036004800502de0104006801190660bf40028045033606f41c181950e06004a004c00901920b2c0048005008a03241ec84368013001400f8009000a00361b180c1008a0f6401383fe80130014000801f008a003400a801106c60cb41ec8008802b004c3a1800d000a011400f816f0e06)) (q (ReplayFast.packedGroup 2 0x1e0028041000700040028045202a070c00183610349000e00280450002000c00580128007000400280450006007c146829b06b20d6c3bd82ad0402006433f8476800702bc0038005008a0f9400380050002011480a80030031001e0028001008a40540b74001815e0014022834300120034000820106be) (ReplayFast.packedGroup 0 0x140008003000e0a6c3af877b0801)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268766 : (runProg 6 (evenMask 217) (s2268766,get4 s2268766 0) p2268766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2012 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h26 h42 h45 h58 h59 h61 h64 h95 h120 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u31 := (R u95 Z1534 95)
  have u106 := (R u42 Z2117 42)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3211,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z897 u90 90),Z4078,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u95 Z1585 95),(R Z2381 u106 106)⟩,⟨⟨(R u7 Z294 7),Z3489,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1039,Z4167,Z1039,Z1039⟩,Z1780,(R u57 Z2499 57)⟩,⟨⟨Z513,Z3911,Z513,Z513⟩,(R u57 (R u26 Z1220 26) 57),Z1958,(R u120 Z2685 120)⟩,⟨⟨(R u7 Z701 7),Z3987,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1423 u90 90),(R (R Z2222 u105 105) u123 123),(R u120 Z2840 120)⟩⟩,⟨⟨⟨Z35,(R u120 Z3299 120),Z35,Z35⟩,⟨Z929,Z4097,Z929,Z929⟩,Z1639,Z2413⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3602,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1073 6),Z1828,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z561,Z3929,Z561,Z561⟩,(R u26 Z1286 26),(R u71 Z2003 71),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z751,Z4005,Z751,Z751⟩,(R u26 Z1482 26),(R u42 Z2238 42),(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3323,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z963,Z4126,Z963,Z963⟩,(R u42 Z1698 42),Z2433⟩,⟨⟨(R u65 Z405 65),Z3752,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1110,(R (R Z1874 u5 5) u45 45),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z612,Z3949,Z612,Z612⟩,(R (R Z1372 u89 89) u123 123),Z2059,(R Z2777 u56 56)⟩,⟨⟨Z787,Z4025,Z787,Z787⟩,Z1509,(R Z2270 u106 106),(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3384,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1000,Z4145,Z1000,Z1000⟩,Z1748,Z2472⟩,⟨⟨Z478,Z3866,Z478,Z478⟩,(R u95 (R u71 Z1156 71) 95),(R u6 Z1920 6),Z2656⟩,⟨⟨(R u6 Z651 6),Z3967,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u26 Z1390 26),Z2170,Z2817⟩,⟨⟨Z845,Z4045,Z845,Z845⟩,(R u95 Z1565 95),(R u42 Z2341 42),(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z903,Z4083,Z903,Z903⟩,(R (R (R Z1610 u31 31) u64 64) u160 160),Z2389⟩,⟨⟨(R u71 Z302 71),Z3501,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1048,Z1789,(R u57 Z2506 57)⟩,⟨⟨Z522,Z3915,Z522,Z522⟩,(R u57 Z1229 57),(R u7 Z1973 7),(R u120 Z2690 120)⟩,⟨⟨(R u95 (R u71 Z720 71) 95),Z3991,(R u95 (R u71 Z720 71) 95),(R u95 (R u71 Z720 71) 95)⟩,Z1428,(R u42 Z2226 42),Z2845⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z3305 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z4103,Z937,Z937⟩,(R u1 Z1649 1),Z2418⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3642,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1079 u150 150),Z1834,(R u122 Z2582 122)⟩,⟨⟨Z575,Z3935,Z575,Z575⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),Z2012,(R Z2750 u125 125)⟩,⟨⟨Z760,Z4011,Z760,Z760⟩,(R u26 Z1487 26),Z2242,(R u120 Z2897 120)⟩⟩,⟨⟨⟨Z162,Z3328,Z162,Z162⟩,⟨(R Z974 u148 148),Z4131,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1705,Z2437⟩,⟨⟨(R u42 Z425 42),Z3757,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u7 Z1126 7),Z1883,Z2639⟩,⟨⟨Z619,Z3953,Z619,Z619⟩,(R u26 Z1378 26),(R u57 Z2078 57),(R u120 Z2783 120)⟩,⟨⟨(R u1 Z795 1),Z4030,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1517,(R Z2275 u106 106),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3390,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1004,Z4150,Z1004,Z1004⟩,Z1754,Z2477⟩,⟨⟨Z487,Z3897,Z487,Z487⟩,(R Z1186 u56 56),(R u6 Z1925 6),Z2663⟩,⟨⟨(R u70 Z667 70),Z3973,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1394,Z2188,Z2821⟩,⟨⟨(R u26 Z854 26),Z4064,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u95 Z1570 95),(R u42 Z2346 42),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3258 u123 123) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z913,Z4088,Z913,Z913⟩,(R u95 Z1615 95),Z2401⟩,⟨⟨(R u71 Z310 71),Z3521,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1056 u69 69),Z1799,Z2547⟩,⟨⟨Z532,(R Z3921 u45 45),Z532,Z532⟩,(R u57 Z1235 57),(R u71 Z1988 71),Z2697⟩,⟨⟨(R u71 Z727 71),(R Z3997 u45 45),(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R (R Z1452 u31 31) u61 61) u157 157),Z2230,Z2850⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3309,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z947,Z4107,Z947,Z947⟩,(R Z1661 u161 161),Z2422⟩,⟨⟨(R u1 Z373 1),Z3651,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1093 70),Z1842,(R u122 Z2587 122)⟩,⟨⟨Z579,Z3939,Z579,Z579⟩,(R (R (R Z1344 u31 31) u59 59) u155 155),(R Z2035 u56 56),Z2758⟩,⟨⟨Z771,Z4015,Z771,Z771⟩,(R u26 Z1492 26),Z2256,(R u120 Z2902 120)⟩⟩,⟨⟨⟨Z188,Z3355,Z188,Z188⟩,⟨Z978,(R Z4135 u45 45),Z978,Z978⟩,Z1720,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u42 Z434 42),Z3816,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u71 Z1142 71),Z1890,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z628 u69 69),Z3959,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1382,(R u42 Z2124 42),Z2788⟩,⟨⟨(R u1 Z804 1),Z4035,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1529 u90 90),(R (R Z2323 u105 105) u125 125),(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3441,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1022,Z4155,Z1022,Z1022⟩,Z1768,Z2484⟩,⟨⟨Z496,Z3901,Z496,Z496⟩,Z1194,(R u70 Z1941 70),Z2677⟩,⟨⟨(R u70 Z674 70),Z3977,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1408,(R (R Z2195 u59 59) u171 171),(R Z2831 u56 56)⟩,⟨⟨(R u26 Z863 26),Z4069,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u95 Z1575 95),Z2358,(R u122 Z3195 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z3295 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,(R Z4093 u45 45),Z924,Z924⟩,(R u95 Z1621 95),Z2409⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3546,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1065 6),(R Z1823 u164 164),Z2560⟩,⟨⟨(R Z551 u140 140),Z3925,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u26 Z1277 26),(R u71 Z1997 71),Z2707⟩,⟨⟨Z739,Z4001,Z739,Z739⟩,Z1462,(R u42 Z2234 42),(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3318,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z952,Z4112,Z952,Z952⟩,(R (R Z1687 u105 105) u113 113),Z2429⟩,⟨⟨(R u1 Z386 1),Z3690,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1100 70),Z1849,Z2613⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3943,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R (R (R Z1348 u31 31) u59 59) u155 155),(R u120 Z2045 120),Z2762⟩,⟨⟨Z778,Z4020,Z778,Z778⟩,Z1497,Z2266,(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3376,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z988,Z4140,Z988,Z988⟩,(R Z1743 u106 106),Z2462⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3823,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,(R u95 (R u71 Z1150 71) 95),(R Z1901 u69 69),Z2649⟩,⟨⟨(R u6 Z644 6),Z3963,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u26 Z1386 26),(R (R (R u42 Z2138 42) u58 58) u170 170),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z821 65),Z4040,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u95 Z1561 95),(R (R Z2327 u105 105) u125 125),(R u122 Z3090 122)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3469,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z4160,Z1032,Z1032⟩,Z1774,(R u57 Z2490 57)⟩,⟨⟨Z504,Z3905,Z504,Z504⟩,(R u120 Z1202 120),(R u70 Z1949 70),Z2681⟩,⟨⟨Z686,Z3981,Z686,Z686⟩,Z1418,(R (R Z2217 u105 105) u123 123),(R u120 Z2836 120)⟩,⟨⟨Z884,Z4074,Z884,Z884⟩,(R u95 Z1581 95),Z2369,(R u122 Z3201 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z898,Z4080,Z898,Z898⟩,(R u95 Z1586 95),Z2382⟩,⟨⟨(R u7 Z295 7),Z3491,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1041,Z1783,(R u57 Z2502 57)⟩,⟨⟨Z516,Z3912,Z516,Z516⟩,(R u57 (R u26 Z1223 26) 57),(R u7 Z1965 7),(R u120 Z2686 120)⟩,⟨⟨(R u7 Z704 7),Z3988,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1424 u90 90),Z2223,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3300,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z4099,Z931,Z931⟩,Z1640,Z2414⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3603,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1074 6),Z1829,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z563,Z3930,Z563,Z563⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u71 Z2004 71),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z752,Z4006,Z752,Z752⟩,Z1483,(R u42 Z2239 42),(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3324,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z964,Z4127,Z964,Z964⟩,Z1699,Z2434⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3753,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1116 7),(R (R Z1876 u5 5) u45 45),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z613,Z3950,Z613,Z613⟩,Z1375,(R u57 (R u42 Z2067 42) 57),(R u120 Z2780 120)⟩,⟨⟨Z789,Z4026,Z789,Z789⟩,Z1510,(R Z2271 u106 106),(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3385,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1001,Z4146,Z1001,Z1001⟩,Z1749,Z2473⟩,⟨⟨Z480,Z3868,Z480,Z480⟩,Z1163,(R u6 Z1921 6),Z2657⟩,⟨⟨(R u6 Z653 6),Z3968,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u26 Z1391 26),Z2181,Z2818⟩,⟨⟨(R u26 Z847 26),Z4046,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u95 Z1566 95),(R u42 Z2342 42),Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R Z3237 u31 31) u59 59) u61 61) u191 191),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z905,Z4084,Z905,Z905⟩,(R (R (R Z1611 u31 31) u64 64) u160 160),Z2390⟩,⟨⟨(R u71 Z303 71),Z3505,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1051 u69 69),Z1794,Z2511⟩,⟨⟨Z526,Z3916,Z526,Z526⟩,(R u57 Z1231 57),(R u7 Z1976 7),(R u120 Z2691 120)⟩,⟨⟨(R u71 Z721 71),Z3992,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1449 u31 31) u157 157),(R u42 Z2227 42),Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3306,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z939,(R Z4104 u45 45),Z939,Z939⟩,(R u1 Z1650 1),Z2419⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3644,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1086 70),Z1837,Z2583⟩,⟨⟨Z576,Z3936,Z576,Z576⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z2016,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z761,Z4012,Z761,Z761⟩,(R u26 Z1488 26),Z2243,(R u120 Z2898 120)⟩⟩,⟨⟨⟨Z163,Z3351,Z163,Z163⟩,⟨(R Z975 u148 148),(R Z4132 u45 45),(R Z975 u148 148),(R Z975 u148 148)⟩,(R u42 Z1707 42),Z2439⟩,⟨⟨(R u42 Z428 42),Z3769,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u7 Z1129 7),Z1884,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z622,Z3954,Z622,Z622⟩,(R u26 Z1379 26),(R u57 Z2080 57),Z2785⟩,⟨⟨(R u1 Z798 1),Z4031,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1522,Z2304,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3424,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1005,Z4151,Z1005,Z1005⟩,Z1757,Z2479⟩,⟨⟨Z490,Z3898,Z490,Z490⟩,(R Z1187 u56 56),(R u70 Z1935 70),Z2667⟩,⟨⟨(R u70 Z668 70),Z3974,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1395,(R (R Z2191 u59 59) u171 171),Z2823⟩,⟨⟨(R u26 Z856 26),Z4065,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u95 Z1571 95),(R u42 Z2348 42),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z3292 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z916,Z4089,Z916,Z916⟩,(R u95 Z1616 95),(R Z2404 u45 45)⟩,⟨⟨(R u71 Z311 71),Z3522,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1057,Z1812,Z2548⟩,⟨⟨Z534,(R Z3922 u45 45),Z534,Z534⟩,(R u26 Z1272 26),(R u71 Z1991 71),Z2700⟩,⟨⟨(R u95 (R u71 Z729 71) 95),(R Z3998 u45 45),(R u95 (R u71 Z729 71) 95),(R u95 (R u71 Z729 71) 95)⟩,(R (R Z1453 u61 61) u157 157),Z2231,Z2858⟩⟩,⟨⟨⟨Z88,(R u120 Z3310 120),Z88,Z88⟩,⟨Z949,Z4108,Z949,Z949⟩,(R u65 Z1670 65),Z2424⟩,⟨⟨(R u1 Z379 1),Z3661,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1095 70),Z1846,(R Z2590 u113 113)⟩,⟨⟨Z580,Z3940,Z580,Z580⟩,(R (R (R Z1345 u31 31) u59 59) u155 155),(R u120 Z2040 120),Z2759⟩,⟨⟨Z772,Z4017,Z772,Z772⟩,(R u26 Z1493 26),Z2257,(R u120 Z2903 120)⟩⟩,⟨⟨⟨Z189,Z3372,Z189,Z189⟩,⟨Z980,(R Z4137 u45 45),Z980,Z980⟩,Z1722,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3817,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R u95 (R u71 Z1144 71) 95),Z1892,(R Z2645 u123 123)⟩,⟨⟨Z633,Z3960,Z633,Z633⟩,Z1383,(R u42 Z2126 42),(R u120 Z2790 120)⟩,⟨⟨(R u1 Z806 1),Z4036,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1530 u90 90),(R Z2324 u105 105),(R u122 (R (R Z2998 u90 90) u106 106) 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3443,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),Z4156,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1769,Z2485⟩,⟨⟨Z500,Z3902,Z500,Z500⟩,(R u120 Z1196 120),(R u70 Z1944 70),(R u120 Z2678 120)⟩,⟨⟨(R u70 Z676 70),Z3978,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1409,Z2201,(R u120 Z2833 120)⟩,⟨⟨Z868,Z4070,Z868,Z868⟩,(R u95 Z1576 95),Z2359,(R u122 Z3196 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3296,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z4094,Z925,Z925⟩,(R u95 Z1622 95),Z2410⟩,⟨⟨Z315,Z3548,Z315,Z315⟩,(R u6 Z1067 6),(R Z1824 u164 164),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z552 u140 140),Z3926,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u26 Z1280 26),(R u71 Z1999 71),Z2713⟩,⟨⟨Z745,Z4002,Z745,Z745⟩,(R u95 Z1468 95),(R u42 Z2235 42),(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3319,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z954,(R Z4123 u45 45),Z954,Z954⟩,Z1693,Z2430⟩,⟨⟨(R Z391 u137 137),Z3696,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1102 70),Z1850,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z607,Z3944,Z607,Z607⟩,(R u95 Z1353 95),(R u120 Z2049 120),Z2770⟩,⟨⟨Z781,Z4022,Z781,Z781⟩,(R u26 Z1499 26),Z2267,(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3378,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z994,Z4141,Z994,Z994⟩,(R Z1744 u106 106),Z2467⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3824,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,(R u71 Z1152 71),Z1905,Z2650⟩,⟨⟨(R u6 Z647 6),Z3964,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u26 Z1387 26),(R (R (R u42 Z2140 42) u58 58) u170 170),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z824 65),Z4041,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u95 Z1562 95),(R (R Z2328 u105 105) u125 125),(R u122 Z3091 122)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3470,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1034,Z4161,Z1034,Z1034⟩,Z1775,(R u57 Z2493 57)⟩,⟨⟨Z506,Z3906,Z506,Z506⟩,(R u120 Z1204 120),(R u70 Z1950 70),Z2682⟩,⟨⟨(R u7 Z691 7),Z3982,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1419,(R (R Z2219 u105 105) u123 123),(R u120 Z2837 120)⟩,⟨⟨(R Z892 u90 90),Z4075,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u95 Z1582 95),Z2371,(R u122 Z3202 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64) u191 191),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z900,(R Z4081 u45 45),Z900,Z900⟩,Z1587,Z2387⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3495,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1043,Z1784,(R u57 Z2503 57)⟩,⟨⟨Z519,Z3913,Z519,Z519⟩,(R u57 (R u26 Z1225 26) 57),(R u7 Z1967 7),Z2688⟩,⟨⟨(R u71 Z714 71),Z3989,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1425 u90 90),(R u42 Z2224 42),Z2843⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3303,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z933,Z4100,Z933,Z933⟩,(R u1 Z1644 1),Z2415⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3613,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1076 6),Z1830,(R u122 Z2578 122)⟩,⟨⟨Z570,Z3933,Z570,Z570⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),Z2005,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z755,Z4009,Z755,Z755⟩,Z1485,Z2240,(R u120 Z2895 120)⟩⟩,⟨⟨⟨Z141,Z3325,Z141,Z141⟩,⟨(R Z972 u148 148),Z4129,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u42 Z1701 42),Z2435⟩,⟨⟨Z421,Z3754,Z421,Z421⟩,(R u7 Z1120 7),Z1880,Z2626⟩,⟨⟨Z616,Z3951,Z616,Z616⟩,(R u26 Z1376 26),(R u57 (R u42 Z2072 42) 57),(R u120 Z2781 120)⟩,⟨⟨Z790,Z4027,Z790,Z790⟩,Z1511,(R Z2272 u106 106),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3386,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1002,Z4147,Z1002,Z1002⟩,Z1751,Z2474⟩,⟨⟨Z481,Z3895,Z481,Z481⟩,Z1168,(R u6 Z1923 6),Z2661⟩,⟨⟨(R u70 Z661 70),Z3969,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1392,Z2183,Z2819⟩,⟨⟨Z849,Z4047,Z849,Z849⟩,(R u95 Z1567 95),Z2343,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u95 Z3247 95),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,Z4085,Z907,Z907⟩,(R (R (R Z1612 u31 31) u64 64) u160 160),Z2392⟩,⟨⟨(R u71 Z308 71),Z3517,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1053 u69 69),Z1795,Z2541⟩,⟨⟨Z527,Z3919,Z527,Z527⟩,(R u57 Z1232 57),(R u7 Z1977 7),(R u120 Z2692 120)⟩,⟨⟨(R u71 Z723 71),Z3995,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R (R Z1450 u31 31) u61 61) u157 157),Z2228,Z2847⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z3307 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z942,Z4105,Z942,Z942⟩,(R u1 Z1655 1),Z2420⟩,⟨⟨Z368,Z3645,Z368,Z368⟩,(R u70 Z1089 70),Z1839,(R u122 Z2585 122)⟩,⟨⟨Z577,Z3937,Z577,Z577⟩,Z1322,Z2022,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z763,Z4013,Z763,Z763⟩,Z1490,Z2254,(R u120 Z2900 120)⟩⟩,⟨⟨⟨Z164,Z3352,Z164,Z164⟩,⟨(R Z976 u148 148),(R Z4133 u45 45),(R Z976 u148 148),(R Z976 u148 148)⟩,(R u42 Z1710 42),Z2444⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3773,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R (R Z1132 u31 31) u151 151),Z1886,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z625,Z3955,Z625,Z625⟩,Z1380,(R u42 Z2121 42),Z2786⟩,⟨⟨(R u1 Z800 1),Z4033,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1523,Z2306,(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3425,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1013,Z4152,Z1013,Z1013⟩,Z1760,Z2482⟩,⟨⟨Z493,Z3899,Z493,Z493⟩,Z1191,(R u70 Z1938 70),(R u120 Z2674 120)⟩,⟨⟨(R u70 Z670 70),Z3975,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1406,(R (R Z2193 u59 59) u171 171),Z2824⟩,⟨⟨Z858,Z4067,Z858,Z858⟩,(R u95 Z1572 95),(R Z2353 u45 45),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3293,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z919,Z4090,Z919,Z919⟩,(R u95 Z1618 95),(R Z2406 u45 45)⟩,⟨⟨(R u71 Z312 71),Z3524,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1060 6),(R Z1820 u164 164),Z2551⟩,⟨⟨Z538,Z3923,Z538,Z538⟩,(R u26 Z1274 26),(R u71 Z1993 71),Z2701⟩,⟨⟨(R u71 Z730 71),Z3999,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R (R Z1454 u31 31) u61 61) u157 157),Z2232,(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3313,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z950,Z4110,Z950,Z950⟩,(R u65 Z1673 65),Z2425⟩,⟨⟨(R u1 Z382 1),Z3663,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1097 70),Z1847,Z2594⟩,⟨⟨Z586,Z3941,Z586,Z586⟩,(R (R Z1346 u59 59) u155 155),Z2042,Z2760⟩,⟨⟨Z775,Z4018,Z775,Z775⟩,(R u26 Z1494 26),Z2258,(R u120 Z2904 120)⟩⟩,⟨⟨⟨Z190,Z3373,Z190,Z190⟩,⟨Z982,(R Z4138 u45 45),Z982,Z982⟩,Z1731,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3818,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R u71 Z1146 71),Z1895,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z641 6),(R Z3961 u45 45),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1384,(R u42 Z2132 42),(R u120 Z2791 120)⟩,⟨⟨(R u1 Z811 1),Z4038,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1532 u90 90),(R (R Z2325 u105 105) u125 125),Z3052⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3445,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1027 u5 5),Z4157,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1772,Z2486⟩,⟨⟨Z501,Z3903,Z501,Z501⟩,(R u120 Z1198 120),(R u70 Z1946 70),(R u120 Z2679 120)⟩,⟨⟨(R u70 Z677 70),Z3979,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1410,Z2203,(R u120 Z2834 120)⟩,⟨⟨Z872,Z4071,Z872,Z872⟩,(R u95 Z1578 95),Z2363,(R u122 Z3197 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3297,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z4095,Z926,Z926⟩,(R u95 Z1623 95),Z2411⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3550,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1069 6),(R Z1825 u164 164),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z553 u140 140),Z3927,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u26 Z1281 26),(R u71 Z2000 71),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z746,Z4003,Z746,Z746⟩,(R (R Z1479 u89 89) u125 125),(R u42 Z2236 42),(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3320,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z957,Z4124,Z957,Z957⟩,(R u42 Z1695 42),Z2431⟩,⟨⟨(R u65 Z396 65),Z3746,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1103 70),Z1851,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z609,Z3945,Z609,Z609⟩,(R u95 Z1354 95),(R u120 Z2051 120),Z2771⟩,⟨⟨Z784,(R Z4023 u45 45),Z784,Z784⟩,(R u26 Z1500 26),Z2268,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3380,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z998,Z4142,Z998,Z998⟩,(R Z1745 u106 106),Z2469⟩,⟨⟨Z474,Z3825,Z474,Z474⟩,(R u95 (R u71 Z1153 71) 95),(R u6 Z1915 6),Z2651⟩,⟨⟨(R u6 Z648 6),Z3965,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u26 Z1388 26),(R (R (R u42 Z2141 42) u58 58) u170 170),Z2804⟩,⟨⟨(R u65 Z830 65),Z4042,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u95 Z1563 95),Z2329,(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3471,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1035,Z4165,Z1035,Z1035⟩,Z1777,(R u57 Z2496 57)⟩,⟨⟨Z507,Z3909,Z507,Z507⟩,(R u120 Z1207 120),(R u70 Z1951 70),Z2683⟩,⟨⟨(R u7 Z695 7),Z3985,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1420,(R (R Z2220 u105 105) u123 123),(R u120 Z2838 120)⟩,⟨⟨(R Z895 u90 90),Z4076,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u95 Z1583 95),(R Z2377 u106 106),(R u122 Z3203 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64) u191 191),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z902,Z4082,Z902,Z902⟩,(R (R (R Z1609 u31 31) u64 64) u160 160),Z2388⟩,⟨⟨(R u71 Z301 71),Z3500,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1045,Z1786,(R u57 Z2505 57)⟩,⟨⟨Z521,Z3914,Z521,Z521⟩,(R u57 (R u26 Z1226 26) 57),(R u7 Z1968 7),Z2689⟩,⟨⟨(R u71 Z717 71),Z3990,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1427 u90 90),(R u42 Z2225 42),Z2844⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z3304 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z935,Z4101,Z935,Z935⟩,(R u1 Z1647 1),Z2416⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3641,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1077 6),Z1833,(R u122 Z2581 122)⟩,⟨⟨Z574,Z3934,Z574,Z574⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),Z2011,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z758,Z4010,Z758,Z758⟩,(R u26 Z1486 26),Z2241,(R u120 Z2896 120)⟩⟩,⟨⟨⟨Z161,Z3327,Z161,Z161⟩,⟨(R Z973 u148 148),Z4130,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u42 Z1704 42),Z2436⟩,⟨⟨(R u26 Z424 26),Z3756,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u7 Z1122 7),Z1881,Z2630⟩,⟨⟨Z618,Z3952,Z618,Z618⟩,(R u26 Z1377 26),(R u57 (R u42 Z2074 42) 57),(R u120 Z2782 120)⟩,⟨⟨Z792,Z4029,Z792,Z792⟩,Z1516,(R Z2273 u106 106),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3388,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1003,Z4148,Z1003,Z1003⟩,Z1752,Z2475⟩,⟨⟨Z484,Z3896,Z484,Z484⟩,Z1174,(R u6 Z1924 6),Z2662⟩,⟨⟨(R u70 Z664 70),Z3970,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1393,Z2185,Z2820⟩,⟨⟨(R u26 Z850 26),Z4063,(R u26 Z850 26),(R u26 Z850 26)⟩,(R u95 Z1569 95),Z2345,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u95 Z3257 95),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,Z4087,Z909,Z909⟩,(R (R Z1613 u64 64) u160 160),Z2399⟩,⟨⟨(R u71 Z309 71),Z3519,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1054 u69 69),Z1798,Z2545⟩,⟨⟨Z528,Z3920,Z528,Z528⟩,(R u57 Z1234 57),(R u7 Z1978 7),Z2693⟩,⟨⟨(R u95 (R u71 Z726 71) 95),Z3996,(R u95 (R u71 Z726 71) 95),(R u95 (R u71 Z726 71) 95)⟩,(R (R (R Z1451 u31 31) u61 61) u157 157),Z2229,Z2849⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z3308 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z945,Z4106,Z945,Z945⟩,(R u1 Z1656 1),Z2421⟩,⟨⟨(R u1 Z370 1),Z3647,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1091 70),Z1841,Z2586⟩,⟨⟨Z578,Z3938,Z578,Z578⟩,Z1336,(R Z2034 u56 56),Z2753⟩,⟨⟨Z769,Z4014,Z769,Z769⟩,Z1491,Z2255,(R u120 Z2901 120)⟩⟩,⟨⟨⟨Z187,Z3353,Z187,Z187⟩,⟨(R Z977 u148 148),(R Z4134 u45 45),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1716,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u26 Z433 26),Z3810,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u71 Z1139 71),Z1889,(R Z2643 u113 113)⟩,⟨⟨(R Z627 u69 69),Z3956,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1381,(R u42 Z2122 42),Z2787⟩,⟨⟨(R u1 Z802 1),Z4034,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1528 u90 90),Z2311,(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3427,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1019,Z4153,Z1019,Z1019⟩,Z1763,Z2483⟩,⟨⟨Z495,Z3900,Z495,Z495⟩,(R u120 Z1193 120),(R u70 Z1940 70),Z2676⟩,⟨⟨(R u70 Z673 70),Z3976,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1407,(R (R Z2194 u59 59) u171 171),(R Z2829 u56 56)⟩,⟨⟨(R u26 Z860 26),(R Z4068 u45 45),(R u26 Z860 26),(R u26 Z860 26)⟩,(R u95 Z1573 95),Z2357,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3294,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,Z4092,Z921,Z921⟩,(R u95 Z1620 95),(R Z2408 u45 45)⟩,⟨⟨(R u71 Z313 71),Z3545,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1063 6),(R Z1821 u164 164),Z2557⟩,⟨⟨(R Z550 u140 140),Z3924,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u26 Z1275 26),(R u71 Z1994 71),Z2704⟩,⟨⟨(R u95 (R u71 Z732 71) 95),Z4000,(R u95 (R u71 Z732 71) 95),(R u95 (R u71 Z732 71) 95)⟩,(R u95 Z1457 95),Z2233,(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3317,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z951,Z4111,Z951,Z951⟩,(R u65 Z1679 65),Z2427⟩,⟨⟨(R u1 Z383 1),Z3689,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1099 70),Z1848,Z2606⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3942,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R (R Z1347 u31 31) u59 59) u155 155),(R u120 Z2043 120),Z2761⟩,⟨⟨Z777,Z4019,Z777,Z777⟩,Z1496,Z2259,(R u120 Z2905 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3375,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z983,(R Z4139 u45 45),Z983,Z983⟩,(R Z1741 u106 106),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z448,Z3820,Z448,Z448⟩,(R u71 Z1148 71),(R Z1900 u69 69),Z2647⟩,⟨⟨(R u6 Z642 6),(R Z3962 u45 45),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1385,(R u42 Z2135 42),(R u120 Z2792 120)⟩,⟨⟨(R Z814 u145 145),(R Z4039 u45 45),(R Z814 u145 145),(R Z814 u145 145)⟩,(R Z1533 u90 90),(R Z2326 u125 125),(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3446,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1028 u5 5),Z4159,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1773,Z2487⟩,⟨⟨Z503,Z3904,Z503,Z503⟩,Z1200,(R u70 Z1947 70),(R u120 Z2680 120)⟩,⟨⟨(R u70 Z679 70),Z3980,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1411,Z2214,(R u120 Z2835 120)⟩,⟨⟨Z875,Z4072,Z875,Z875⟩,(R u95 Z1579 95),Z2365,Z3198⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z3298 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z4096,Z928,Z928⟩,Z1627,Z2412⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3598,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1071 6),Z1826,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z560,Z3928,Z560,Z560⟩,(R u26 Z1283 26),(R u71 Z2002 71),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z749,Z4004,Z749,Z749⟩,Z1481,(R u42 Z2237 42),(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3321,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,Z4125,Z958,Z958⟩,Z1696,Z2432⟩,⟨⟨(R u65 Z399 65),Z3750,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1105,Z1852,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z610,Z3946,Z610,Z610⟩,(R u95 Z1365 95),(R u120 Z2054 120),(R Z2776 u56 56)⟩,⟨⟨Z786,Z4024,Z786,Z786⟩,Z1505,Z2269,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3382,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z999,Z4144,Z999,Z999⟩,Z1746,Z2470⟩,⟨⟨Z477,Z3854,Z477,Z477⟩,(R u71 Z1155 71),(R u6 Z1918 6),Z2655⟩,⟨⟨(R u6 Z650 6),Z3966,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u26 Z1389 26),(R (R (R u42 Z2143 42) u58 58) u170 170),Z2806⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4043,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u95 Z1564 95),(R u42 Z2340 42),(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3472,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1037,Z4166,Z1037,Z1037⟩,Z1778,(R u57 Z2497 57)⟩,⟨⟨Z510,Z3910,Z510,Z510⟩,Z1210,Z1952,(R u120 Z2684 120)⟩,⟨⟨(R u7 Z697 7),Z3986,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1421,(R Z2221 u123 123),(R u120 Z2839 120)⟩,⟨⟨(R Z896 u90 90),Z4077,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u95 Z1584 95),(R Z2380 u106 106),(R Z3208 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268766 ok2268766)
