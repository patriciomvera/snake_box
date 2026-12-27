import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2476055 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3244315) (lf 1204357) (lf 1204357)) (node (lf 4362477609) (lf 16644522104) (lf 4362477609) (lf 4362477609)) (lf 12101532530700077023240) (lf 123710025113761)) (node (node (lf 14161207443) (lf 3391835) (lf 14161207443) (lf 14161207443)) (lf 66524279136309) (lf 16040714443) (lf 8121032745)) (node (node (lf 7969822190145161576596) (lf 3383707) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916399665309) (lf 123709622493337) (lf 206716307046456)) (node (node (lf 87046200935750735069642768) (lf 15436226662) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691323553) (lf 139103053766861) (lf 141304358887647))) (node (node (node (lf 1188972293469110281) (lf 3473717) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 837769598330101906) (lf 126457259802696) (lf 837769598330101906) (lf 837769598330101906)) (lf 8560226109437932765320) (lf 15436898498)) (node (node (lf 99516339658901) (lf 3539297) (lf 99516339658901) (lf 99516339658901)) (lf 66524279021593) (lf 123709085556937) (lf 138554371571884)) (node (node (lf 2214830107) (lf 14228168788) (lf 2214830107) (lf 2214830107)) (lf 9298023808193998979228) (lf 52232909905995) (lf 9445854497302006923448)) (node (node (lf 98967590576260) (lf 123155503644696) (lf 98967590576260) (lf 98967590576260)) (lf 13624713411) (lf 53332690034775) (lf 141304359002305))) (node (node (node (lf 1417373) (lf 3473729) (lf 1417373) (lf 1417373)) (node (lf 103915996881045) (lf 17046683734) (lf 103915996881045) (lf 103915996881045)) (lf 5436448843) (lf 135805726957799)) (node (node (lf 100615582834835) (lf 3457387) (lf 100615582834835) (lf 100615582834835)) (lf 136901614280857) (lf 51132995625029) (lf 131407076245678)) (node (node (lf 12684861589) (lf 13422878792) (lf 12684861589) (lf 12684861589)) (lf 140200686117039) (lf 8191345281055680184474) (lf 208915598884956)) (node (node (lf 128104447402149) (lf 138549740404776) (lf 128104447402149) (lf 128104447402149)) (lf 117111478853827) (lf 105784551419033653416149022) (lf 3416479))) (node (node (node (lf 1695919) (lf 3342667) (lf 1695919) (lf 1695919)) (lf 105015777091751) (lf 8707854109071898132676) (lf 860263)) (node (node (lf 84122774184073) (lf 3408249) (lf 84122774184073) (lf 84122774184073)) (lf 1126004373065261210) (lf 8117540287063797563540) (lf 2056419)) (node (node (lf 10671579287) (lf 12215001142) (lf 10671579287) (lf 10671579287)) (lf 35738356260913) (lf 68725987057749) (lf 1139548160517701820)) (node (node (lf 8560118009301034107016) (lf 109963377180726) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127007083520195) (lf 53332690051153) (lf 3244303)))) (node (node (node (node (lf 1597587) (lf 3375401) (lf 1597587) (lf 1597587)) (node (lf 106114751783081) (lf 116561118134336) (lf 106114751783081) (lf 106114751783081)) (lf 128106595147973) (lf 141302345474257)) (node (node (lf 1220629) (lf 3277149) (lf 1220629) (lf 1220629)) (lf 31339772715033) (lf 8781650092566125297862) (lf 136904835915945)) (node (node (lf 1269787) (lf 3506559) (lf 1269787) (lf 1269787)) (lf 106115557138605) (lf 136904298930377) (lf 141303956300009)) (node (node (lf 123708011454623) (lf 16912621692) (lf 123708011454623) (lf 123708011454623)) (lf 141300197728441) (lf 123709890928797) (lf 140204310388959))) (node (node (node (lf 6198790635083801870468) (lf 3408183) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 169328817668149) (lf 14227783764) (lf 169328817668149) (lf 169328817668149)) (lf 1663051) (lf 23891607620)) (node (node (lf 6641530511650192507012) (lf 3457381) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136901614297269) (lf 1008921229187940496) (lf 909391)) (node (node (lf 4093911069) (lf 15436128358) (lf 4093911069) (lf 4093911069)) (lf 69823350956063) (lf 122610379350227) (lf 1024123)) (node (node (lf 127005875364007) (lf 139648178307096) (lf 127005875364007) (lf 127005875364007)) (lf 14161600707) (lf 53332690001999) (lf 141304224751841))) (node (node (node (lf 253969) (lf 3178821) (lf 253969) (lf 253969)) (node (lf 828761849185206420) (lf 138553095848026) (lf 828761849185206420) (lf 828761849185206420)) (lf 6241787981) (lf 128108608413863)) (node (node (lf 819738705199775878) (lf 3441009) (lf 819738705199775878) (lf 819738705199775878)) (lf 136901614182553) (lf 1531274456545771540) (lf 202317522337872)) (node (node (lf 1302559) (lf 15033491552) (lf 1302559) (lf 1302559)) (lf 140200551866551) (lf 9224371956382669815962) (lf 1711436586065559612)) (node (node (lf 128105521160359) (lf 105565196386356) (lf 128105521160359) (lf 128105521160359)) (lf 918844288368394372) (lf 140202833862875) (lf 3547567))) (node (node (node (lf 270353) (lf 3391829) (lf 270353) (lf 270353)) (lf 135802505322647) (lf 6376005711) (lf 8121032807)) (node (node (lf 119307280507017) (lf 3506553) (lf 119307280507017) (lf 119307280507017)) (lf 35738221977629) (lf 990910679573102740) (lf 1859763)) (node (node (lf 14966579351) (lf 12886089792) (lf 14966579351) (lf 14966579351)) (lf 35738221944865) (lf 68725718556749) (lf 69826438225983)) (node (node (lf 12684992677) (lf 123157516910646) (lf 12684992677) (lf 12684992677)) (lf 1035937878814244998) (lf 1585320401457348640) (lf 3195157)))) (node (node (node (node (lf 1351813) (lf 3506473) (lf 1351813) (lf 1351813)) (node (lf 864788446912512144) (lf 126456722931776) (lf 864788446912512144) (lf 864788446912512144)) (lf 128107668906183) (lf 141302345375905)) (node (node (lf 46732801187861) (lf 3318163) (lf 46732801187861) (lf 46732801187861)) (lf 35737953542169) (lf 6510223439) (lf 136355080093864)) (node (node (lf 120409073885339) (lf 1187973) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472861) (lf 1117015867454554312) (lf 141303956185305)) (node (node (lf 7084274890716363292816) (lf 98966247473176) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 141300197630113) (lf 139103053717661) (lf 9445881521099734106334))) (node (node (node (lf 630801) (lf 3522871) (lf 630801) (lf 630801)) (node (lf 1387141674337476628) (lf 136353669906516) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 113813212455107) (lf 196819964199015)) (node (node (lf 7822230220957885309060) (lf 3408231) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 101717107875993) (lf 6107619411) (lf 8523735143)) (node (node (lf 6241624093) (lf 1105937) (lf 6241624093) (lf 6241624093)) (lf 1432213954964668446) (lf 121510733439131) (lf 1007707)) (node (node (lf 1035927981531652230) (lf 105564391079976) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 8338874188302428700867) (lf 69825498701855) (lf 1157564759124410592))) (node (node (node (lf 1302673) (lf 3342663) (lf 1302673) (lf 1302673)) (node (lf 1396149973103861782) (lf 138553498501216) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14832738507) (lf 135805189808295)) (node (node (lf 18143619768341) (lf 3359091) (lf 18143619768341) (lf 18143619768341)) (lf 9150449853405299277976) (lf 121510599237843) (lf 1657385142991847472)) (node (node (lf 4228112411) (lf 17046757502) (lf 4228112411) (lf 4228112411)) (lf 140200551833759) (lf 68725987057755) (lf 139105067180253)) (node (node (lf 128104447385737) (lf 119858847760436) (lf 128104447385737) (lf 128104447385737)) (lf 1630279) (lf 140202699612367) (lf 3227913))) (node (node (node (lf 1319057) (lf 3539285) (lf 1319057) (lf 1319057)) (lf 9076653869361651925142) (lf 7449731143) (lf 57731273269289)) (node (node (lf 119307817394325) (lf 3375485) (lf 119307817394325) (lf 119307817394325)) (lf 1423172670715232284) (lf 1540282755446358086) (lf 16712130791)) (node (node (lf 35736342749209) (lf 14228267092) (lf 35736342749209) (lf 35736342749209)) (lf 11806208975238511067168) (lf 105181121517887267174711324) (lf 14093884496544365527102)) (node (node (lf 11879702695) (lf 139650191573046) (lf 11879702695) (lf 11879702695)) (lf 44535120453701) (lf 123710025212121) (lf 3375385)))) (node (node (node (node (lf 1368199) (lf 3309873) (lf 1368199) (lf 1368199)) (node (lf 12148170899) (lf 116561655005256) (lf 12148170899) (lf 12148170899)) (lf 128106595131529) (lf 9445746397716005126304)) (node (node (lf 117108257235091) (lf 3440993) (lf 117108257235091) (lf 117108257235091)) (lf 66524279119897) (lf 6510223433) (lf 16913375436)) (node (node (lf 120409073868947) (lf 12214902838) (lf 120409073868947) (lf 120409073868947)) (lf 9298023808194401697964) (lf 1117015867454455960) (lf 1153058410315186392)) (node (node (lf 8265006124671490523280) (lf 109961363914776) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 9445602264933595480224) (lf 9298167940976811278492) (lf 9445881518900173848766))) (node (node (node (lf 1679505) (lf 3350935) (lf 1679505) (lf 1679505)) (node (lf 103915996995733) (lf 15033172054) (lf 103915996995733) (lf 103915996995733)) (lf 113263389532354) (lf 196819964190790)) (node (node (lf 47832447000599) (lf 3539303) (lf 47832447000599) (lf 47832447000599)) (lf 106115288703129) (lf 14698569923) (lf 140203773452495)) (node (node (lf 14832345243) (lf 12080701492) (lf 14832345243) (lf 14832345243)) (lf 140200686117051) (lf 122610245066907) (lf 17114816731)) (node (node (lf 1333122668064743432) (lf 119858042454056) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 5704851525) (lf 69825364451407) (lf 1157563659344150720))) (node (node (node (lf 1433735) (lf 3457353) (lf 1433735) (lf 1433735)) (node (lf 1396149973103861782) (lf 139653412798566) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 15906513101) (lf 9076843046387410583718)) (node (node (lf 10330428896601853558792) (lf 3506547) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 105015911276699) (lf 121510599237781) (lf 2056439)) (node (node (lf 10805829787) (lf 11275477032) (lf 10805829787) (lf 10805829787)) (lf 9371810785588751483038) (lf 51133398294557) (lf 139104127525053)) (node (node (lf 8560118009301034123428) (lf 138550545711156) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1468220762757857351) (lf 1144037465621479582) (lf 3260685))) (node (node (node (lf 10403094675) (lf 3473751) (lf 10403094675) (lf 10403094675)) (lf 1515577) (lf 14966989007) (lf 8121032777)) (node (node (lf 101715631349897) (lf 3473789) (lf 101715631349897) (lf 101715631349897)) (lf 106115557187757) (lf 1540282755446259734) (lf 16577781943)) (node (node (lf 53328528777241) (lf 14630920282) (lf 53328528777241) (lf 53328528777241)) (lf 106115691421857) (lf 123709890977949) (lf 141304358985919)) (node (node (lf 16040452263) (lf 1523798) (lf 16040452263) (lf 16040452263)) (lf 44535120437257) (lf 123710025179345) (lf 3490073))))) (node (node (node (node (node (lf 1597573) (lf 3277083) (lf 1597573) (lf 1597573)) (node (lf 1369129474381381648) (lf 16912957564) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 12101532530700077006856) (lf 141302345490593)) (node (node (lf 12013756563) (lf 3440987) (lf 12013756563) (lf 12013756563)) (lf 35737953558569) (lf 14966972615) (lf 7047028777)) (node (node (lf 7969822186296669536392) (lf 3408255) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139100906021045) (lf 136903762026697) (lf 25233924152)) (node (node (lf 87046201075363972919820304) (lf 16643981329) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 141300197744817) (lf 139103053766813) (lf 141304358887615))) (node (node (node (lf 1188989885655154697) (lf 3506485) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1482805) (lf 136352864600136) (lf 1482805) (lf 1482805)) (lf 8560262138234951729288) (lf 23891607620)) (node (node (lf 117108525703317) (lf 3375461) (lf 117108525703317) (lf 117108525703317)) (lf 106115288719541) (lf 941365585509941392) (lf 1957999)) (node (node (lf 1946378261) (lf 1089622) (lf 1946378261) (lf 1946378261)) (lf 1564735) (lf 104576584825608357357961290) (lf 1153058409375531192)) (node (node (lf 100617059377319) (lf 126454038577176) (lf 100617059377319) (lf 100617059377319)) (lf 14161584323) (lf 53332690034767) (lf 141304358969569))) (node (node (node (lf 1679517) (lf 3506497) (lf 1679517) (lf 1679517)) (node (lf 6936804533563976614036) (lf 123159932829786) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 5167996997) (lf 131407277777095)) (node (node (lf 100615985504407) (lf 3285391) (lf 100615985504407) (lf 100615985504407)) (lf 106115288604825) (lf 46734814781461) (lf 139654017433774)) (node (node (lf 14832345237) (lf 14228185172) (lf 14832345237) (lf 14832345237)) (lf 140200686117023) (lf 9224371956933029675162) (lf 208915598884924)) (node (node (lf 97318121824393) (lf 139649252048936) (lf 97318121824393) (lf 97318121824393)) (lf 117111747289283) (lf 105785658228184424664121374) (lf 3449251))) (node (node (node (lf 927837191354318982) (lf 3178833) (lf 927837191354318982) (lf 927837191354318982)) (lf 105015777091735) (lf 1695823) (lf 8121032807)) (node (node (lf 101715094462613) (lf 3424633) (lf 101715094462613) (lf 101715094462613)) (lf 1126003273486450842) (lf 990910679573217428) (lf 2056403)) (node (node (lf 12819095707) (lf 1523729) (lf 12819095707) (lf 12819095707)) (lf 35738356260897) (lf 53332555767837) (lf 1153060608667254972)) (node (node (lf 11879686309) (lf 116560447045686) (lf 11879686309) (lf 11879686309)) (lf 127007486189767) (lf 53332689952801) (lf 3260687)))) (node (node (node (node (lf 106662426886276) (lf 3408169) (lf 106662426886276) (lf 106662426886276)) (node (lf 106114751766697) (lf 12885606464) (lf 106114751766697) (lf 106114751766697)) (lf 110514274869385) (lf 141302345474209)) (node (node (lf 29139004497941) (lf 3342685) (lf 29139004497941) (lf 29139004497941)) (lf 66524279136297) (lf 1712209) (lf 128108608430249)) (node (node (lf 155033153011739) (lf 3539327) (lf 155033153011739) (lf 155033153011739)) (lf 106115557138589) (lf 123709622395033) (lf 141303956299993)) (node (node (lf 106113677893785) (lf 17046683665) (lf 106113677893785) (lf 106113677893785)) (lf 106115557105825) (lf 139103322218701) (lf 140204310388927))) (node (node (node (lf 7379382255801213173892) (lf 3424567) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1387141674337476628) (lf 119860995244116) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 6107537483) (lf 2916420)) (node (node (lf 7822122132367603810436) (lf 3506533) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106115288719529) (lf 1728595) (lf 8523735143)) (node (node (lf 6241394717) (lf 16644087928) (lf 6241394717) (lf 6241394717)) (lf 69823216672799) (lf 122610379350219) (lf 8389615707)) (node (node (lf 819750800968704134) (lf 98967321215016) (lf 819750800968704134) (lf 819750800968704134)) (lf 15235342531) (lf 69825498701911) (lf 141304224751809))) (node (node (node (lf 647185) (lf 3342661) (lf 647185) (lf 647185)) (node (lf 846776247694688404) (lf 139652607492186) (lf 846776247694688404) (lf 846776247694688404)) (lf 6241755205) (lf 131407143526567)) (node (node (lf 819742003801809030) (lf 3457393) (lf 819742003801809030) (lf 819742003801809030)) (lf 7084382990303170461848) (lf 1531270608053633044) (lf 202317522337840)) (node (node (lf 2214846487) (lf 15436144742) (lf 2214846487) (lf 2214846487)) (lf 140200551866543) (lf 1810525) (lf 208915598639164)) (node (node (lf 128104447402121) (lf 109963242962996) (lf 128104447402121) (lf 128104447402121)) (lf 954873085387358340) (lf 123710025195679) (lf 3383707))) (node (node (node (lf 401425) (lf 3424597) (lf 401425) (lf 401425)) (lf 135801968320663) (lf 7449747535) (lf 7047274569)) (node (node (lf 119309428007063) (lf 3539321) (lf 119309428007063) (lf 119309428007063)) (lf 68723839311925) (lf 52232641470535) (lf 1728691)) (node (node (lf 14966841503) (lf 13422362641) (lf 14966841503) (lf 14966841503)) (lf 96716463925156082222497824) (lf 68725718556701) (lf 1720444884832075870)) (node (node (lf 15906218149) (lf 126456051843126) (lf 15906218149) (lf 15906218149)) (lf 1035941177416278150) (lf 12986944728738600452128) (lf 3227925)))) (node (node (node (node (lf 1613957) (lf 3522857) (lf 1613957) (lf 1613957)) (node (lf 864788446778294416) (lf 136352327729216) (lf 864788446778294416) (lf 864788446778294416)) (lf 119311039013061) (lf 9445746397716005191888)) (node (node (lf 1243039678521868309) (lf 3342687) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 66524816023605) (lf 53331750395977) (lf 128108541313192)) (node (node (lf 102815008776339) (lf 10201636888) (lf 102815008776339) (lf 102815008776339)) (lf 139100905971885) (lf 1008925627771322520) (lf 141303956185273)) (node (node (lf 8264866511433774596240) (lf 100065759117336) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 7121298999747529801888) (lf 9298167940976811344076) (lf 9445881521099734106302))) (node (node (node (lf 147339658625040) (lf 3178813) (lf 147339658625040) (lf 147339658625040)) (node (lf 103916265447603) (lf 138552693194836) (lf 103916265447603) (lf 103916265447603)) (lf 120410416455883) (lf 1612349146718330950)) (node (node (lf 1237015) (lf 3424615) (lf 1237015) (lf 1237015)) (lf 136901614297257) (lf 14698586323) (lf 7449927759)) (node (node (lf 10805813403) (lf 1187975) (lf 10805813403) (lf 10805813403)) (lf 106115691405495) (lf 138003542139083) (lf 17114833147)) (node (node (lf 1384489) (lf 109962437656616) (lf 1384489) (lf 1384489)) (lf 1613893) (lf 52232909938767) (lf 1157564759124410560))) (node (node (node (lf 1433745) (lf 3375433) (lf 1433745) (lf 1433745)) (node (lf 170428463513655) (lf 139653010145376) (lf 170428463513655) (lf 170428463513655)) (lf 15906480331) (lf 9076870068535266394310)) (node (node (lf 13745439023113) (lf 3391859) (lf 13745439023113) (lf 13745439023113)) (lf 105016045559987) (lf 119311307530389) (lf 202317119488048)) (node (node (lf 4228112407) (lf 10200743953) (lf 4228112407) (lf 4228112407)) (lf 7084410014100092207262) (lf 53332555816989) (lf 141304224653533)) (node (node (lf 128105521225897) (lf 123157382692916) (lf 128105521225897) (lf 128105521225897)) (lf 47834058006599) (lf 140202699612319) (lf 3178765))) (node (node (node (lf 1450129) (lf 3359063) (lf 1450129) (lf 1450129)) (lf 9076626847213796245654) (lf 7449862223) (lf 991337)) (node (node (lf 101715094446217) (lf 3391869) (lf 101715094446217) (lf 101715094446217)) (lf 1423205656265465884) (lf 12617996332616565440534) (lf 16712130743)) (node (node (lf 53328528793625) (lf 704529) (lf 53328528793625) (lf 53328528793625)) (lf 11806208974138999439392) (lf 123709890978005) (lf 1720444884026638398)) (node (node (lf 12819243183) (lf 12886425664) (lf 12819243183) (lf 12819243183)) (lf 57729259987013) (lf 123710025212113) (lf 3408153)))) (node (node (node (node (lf 1630343) (lf 3375413) (lf 1630343) (lf 1630343)) (node (lf 12550856883) (lf 13422477384) (lf 12550856883) (lf 12550856883)) (lf 128107668971721) (lf 9445746397715736690848)) (node (node (lf 99516339626131) (lf 3473761) (lf 99516339626131) (lf 99516339626131)) (lf 35737953443865) (lf 101553310987325458780586000) (lf 16913375404)) (node (node (lf 837756402579759250) (lf 1523845) (lf 837756402579759250) (lf 837756402579759250)) (lf 9298023808194401697948) (lf 1794139) (lf 1153058410315186360)) (node (node (lf 99517413531813) (lf 116558433779736) (lf 99517413531813) (lf 99517413531813)) (lf 9445602264933327044768) (lf 9298154428528259072156) (lf 9408965512754617893054))) (node (node (node (lf 1286277) (lf 3375425) (lf 1286277) (lf 1286277)) (node (lf 99517816152213) (lf 15435874390) (lf 99517816152213) (lf 99517816152213)) (lf 119860593524939) (lf 131407277777123)) (node (node (lf 47832447049751) (lf 3359083) (lf 47832447049751) (lf 47832447049751)) (lf 136902151184565) (lf 14698569875) (lf 140203773452463)) (node (node (lf 10805813397) (lf 12214919222) (lf 10805813397) (lf 10805813397)) (lf 106115691372719) (lf 122610245001371) (lf 17114816699)) (node (node (lf 10920940896786848227336) (lf 123156577386536) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 5704884293) (lf 69825364451359) (lf 3187075))) (node (node (node (lf 1695879) (lf 3490121) (lf 1695879) (lf 1695879)) (node (lf 170428463505430) (lf 138555109113976) (lf 170428463505430) (lf 170428463505430)) (lf 14832738501) (lf 9076870068535266164902)) (node (node (lf 10330428900450345598984) (lf 3539315) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 855787295844221082) (lf 119311307415701) (lf 2023651)) (node (node (lf 10805829783) (lf 12080021521) (lf 10805829783) (lf 10805829783)) (lf 9371810785588483047582) (lf 68725718605901) (lf 1153060609606910172)) (node (node (lf 8560081976655523119240) (lf 139650057355316) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1468229558850879559) (lf 1144037465621381278) (lf 3326221))) (node (node (node (lf 12013707411) (lf 3490135) (lf 12013707411) (lf 12013707411)) (lf 35737953558581) (lf 16040730831) (lf 8121032745)) (node (node (lf 119309428072601) (lf 3506557) (lf 119309428072601) (lf 119309428072601)) (lf 106115557187741) (lf 12617996332616565440534) (lf 1144050661371723958)) (node (node (lf 53330676293661) (lf 15033171985) (lf 53330676293661) (lf 53330676293661)) (lf 141300197744829) (lf 121510733455565) (lf 141304358953199)) (node (node (lf 16040583343) (lf 14631256154) (lf 16040583343) (lf 16040583343)) (lf 12101532530700077023300) (lf 141302345490649) (lf 3522841))))) (node (node (node (node (node (lf 1204359) (lf 3178785) (lf 1204359) (lf 1204359)) (node (lf 97318524526761) (lf 17047175294) (lf 97318524526761) (lf 97318524526761)) (lf 114912455614661) (lf 141302345474265)) (node (node (lf 14161240211) (lf 3490139) (lf 14161240211) (lf 14161240211)) (lf 35737953558553) (lf 16040714439) (lf 66527500509225)) (node (node (lf 7969822190145161576584) (lf 3441023) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 139100906021037) (lf 119311307448473) (lf 206716307046456)) (node (node (lf 106113677910169) (lf 16644186232) (lf 106113677910169) (lf 106113677910169)) (lf 141300197744801) (lf 123709890928845) (lf 141304358756543))) (node (node (node (lf 1188989886728896521) (lf 3522869) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 33538930286613) (lf 138551887888456) (lf 33538930286613) (lf 33538930286613)) (lf 8560262142083443769480) (lf 2916456)) (node (node (lf 117110136316053) (lf 3391845) (lf 117110136316053) (lf 117110136316053)) (lf 101717107974313) (lf 1008921229322190992) (lf 909415)) (node (node (lf 4093878299) (lf 14630821978) (lf 4093878299) (lf 4093878299)) (lf 35738356211743) (lf 104576584825608357357961242) (lf 2056315)) (node (node (lf 127005338443943) (lf 136349643374616) (lf 127005338443943) (lf 127005338443943)) (lf 15235326147) (lf 69825498701915) (lf 141304358969537))) (node (node (node (lf 1679533) (lf 3522881) (lf 1679533) (lf 1679533)) (node (lf 846777897163571364) (lf 126458467762266) (lf 846777897163571364) (lf 846777897163571364)) (lf 6241755211) (lf 131407277777063)) (node (node (lf 100615985488019) (lf 3375473) (lf 100615985488019) (lf 100615985488019)) (lf 136902151184553) (lf 51132995510293) (lf 7449944145)) (node (node (lf 14832607389) (lf 1106006) (lf 14832607389) (lf 14832607389)) (lf 105015911309487) (lf 9224371956933029609626) (lf 1711436586065559612)) (node (node (lf 128104984289447) (lf 100067638165556) (lf 128104984289447) (lf 128104984289447)) (lf 117111747322053) (lf 105785658223678075989245982) (lf 3482023))) (node (node (node (lf 1187857) (lf 3342673) (lf 1187857) (lf 1187857)) (lf 105015642841255) (lf 5436465227) (lf 7047274569)) (node (node (lf 119307280507029) (lf 3449251) (lf 119307280507029) (lf 119307280507029)) (lf 1126004372998078618) (lf 972894631594852500) (lf 2056371)) (node (node (lf 14966579355) (lf 1523857) (lf 14966579355) (lf 14966579355)) (lf 35738356162593) (lf 68725987057741) (lf 2089087)) (node (node (lf 12685025453) (lf 12214517814) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 1585320401457348688) (lf 3293455)))) (node (node (node (node (lf 1122437) (lf 3424553) (lf 1122437) (lf 1122437)) (node (lf 797232803100295312) (lf 119859653066816) (lf 797232803100295312) (lf 797232803100295312)) (lf 119311039013063) (lf 141302345441489)) (node (node (lf 46731190542357) (lf 3162463) (lf 46731190542357) (lf 46731190542357)) (lf 66524279136281) (lf 53331750412361) (lf 136904835670185)) (node (node (lf 120407194837147) (lf 1106053) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472885) (lf 136904298930329) (lf 141303956299961)) (node (node (lf 123708011454621) (lf 17046839422) (lf 123708011454621) (lf 123708011454621)) (lf 141300197728433) (lf 139103322218653) (lf 140204310257855))) (node (node (node (lf 7379454313395251101828) (lf 3473719) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 169328549208084) (lf 123159530176596) (lf 169328549208084) (lf 169328549208084)) (lf 6107553867) (lf 1892455)) (node (node (lf 7822230218758660702340) (lf 3539301) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106115288719513) (lf 5839167571) (lf 7449927759)) (node (node (lf 4093878293) (lf 16912523388) (lf 4093878293) (lf 4093878293)) (lf 1432179870104207390) (lf 138003676373211) (lf 1040507)) (node (node (lf 1035923583082487942) (lf 100066832859176) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 14161633475) (lf 53332690001951) (lf 141304224555201))) (node (node (node (lf 647199) (lf 3211591) (lf 647199) (lf 647199)) (node (lf 846777897163456660) (lf 126458870415456) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432139) (lf 127008828350631)) (node (node (lf 819742003734659206) (lf 3482023) (lf 819742003734659206) (lf 819742003734659206)) (lf 9150449853405433594024) (lf 12544200348022960848916) (lf 1657385142991847472)) (node (node (lf 4228128799) (lf 16644104312) (lf 4228128799) (lf 4228128799)) (lf 140200551866527) (lf 53332555817045) (lf 141304224768237)) (node (node (lf 128104984289445) (lf 116560312827956) (lf 128104984289445) (lf 128104984289445)) (lf 954875284410613892) (lf 140202833862863) (lf 3178761))) (node (node (node (lf 663569) (lf 3473749) (lf 663569) (lf 663569)) (lf 7010591510958326464662) (lf 7449731147) (lf 7047274537)) (node (node (lf 88520954912905) (lf 3187075) (lf 88520954912905) (lf 88520954912905)) (lf 68723839311901) (lf 47834326425623) (lf 1126035161941164210)) (node (node (lf 8191210140627843104918) (lf 13422960712) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11806208975238779568176) (lf 105180088500219139439820828) (lf 1720444884832075838)) (node (node (lf 15906349229) (lf 136351656640566) (lf 15906349229) (lf 15906349229)) (lf 1035941177349128326) (lf 1585320401457250336) (lf 3277077)))) (node (node (node (node (lf 1122439) (lf 3178801) (lf 1122439) (lf 1122439)) (node (lf 12282405043) (lf 138551351017536) (lf 12282405043) (lf 12282405043)) (lf 128107132035269) (lf 8302034753247350751392)) (node (node (lf 1243039680132513813) (lf 3375457) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 31339638497305) (lf 5436448841) (lf 136355079848104)) (node (node (lf 120407194820755) (lf 11275378728) (lf 120407194820755) (lf 120407194820755)) (lf 139100905971869) (lf 1117015867454554264) (lf 141303956054201)) (node (node (lf 8265006124671624773776) (lf 12483493912) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9445602264933595545776) (lf 8265136760400524181660) (lf 9445881521099733975230))) (node (node (node (lf 1286289) (lf 3277117) (lf 1286289) (lf 1286289)) (node (lf 101716973740181) (lf 139652204838996) (lf 101716973740181) (lf 101716973740181)) (lf 120410282221763) (lf 196819561537606)) (node (node (lf 30238650343447) (lf 3457383) (lf 30238650343447) (lf 30238650343447)) (lf 136901614297241) (lf 14295916739) (lf 8523735119)) (node (node (lf 10537361557) (lf 10201653272) (lf 10537361557) (lf 10537361557)) (lf 106115691405487) (lf 121510733373595) (lf 16980599003)) (node (node (lf 1333122668064800809) (lf 116559507521576) (lf 1333122668064800809) (lf 1333122668064800809)) (lf 46734412161093) (lf 69825364451415) (lf 1157564759124213952))) (node (node (node (lf 1695889) (lf 3408201) (lf 1695889) (lf 1695889)) (node (lf 1396149973103861782) (lf 136354877866086) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14027432133) (lf 9076870068535266394278)) (node (node (lf 10330320810210796666888) (lf 3424627) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 105016045559963) (lf 121510330785941) (lf 1007699)) (node (node (lf 6375596055) (lf 10201735192) (lf 6375596055) (lf 6375596055)) (lf 9371810785588751548590) (lf 51133398294605) (lf 141304224653501)) (node (node (lf 128104984289417) (lf 126455917625396) (lf 128104984289417) (lf 128104984289417)) (lf 56630687899719) (lf 1144037465621479630) (lf 3195149))) (node (node (node (lf 1712273) (lf 3408215) (lf 1712273) (lf 1712273)) (lf 9076653869361651826838) (lf 14027448523) (lf 860233)) (node (node (lf 119307280490633) (lf 3416479) (lf 119307280490633) (lf 119307280490633)) (lf 1423205656064065564) (lf 1540282755446358038) (lf 17114783975)) (node (node (lf 53330676293663) (lf 1187926) (lf 53330676293663) (lf 53330676293663)) (lf 106115691421881) (lf 123709890977997) (lf 14093884496544365527102)) (node (node (lf 16040468655) (lf 13423296584) (lf 16040468655) (lf 16040468655)) (lf 40136939708425) (lf 141302345490653) (lf 3424537)))) (node (node (node (node (lf 1122313) (lf 3391797) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 119860189937736) (lf 12282388627) (lf 12282388627)) (lf 8560262142083443769540) (lf 9445746396616225063072)) (node (node (lf 117108525670547) (lf 3490145) (lf 117108525670547) (lf 117108525670547)) (lf 66524816023593) (lf 114912858317001) (lf 15906472108)) (node (node (lf 981871590655615122) (lf 12885991488) (lf 981871590655615122) (lf 981871590655615122)) (lf 9298023808194401632412) (lf 52233044189259) (lf 1153058410315055288)) (node (node (lf 94569275629700) (lf 10201251864) (lf 94569275629700) (lf 94569275629700)) (lf 9445602263833815416992) (lf 9298167940976408625308) (lf 141304359002361))) (node (node (node (lf 1417349) (lf 3408193) (lf 1417349) (lf 1417349)) (node (lf 103916265447573) (lf 16643981398) (lf 103916265447573) (lf 103916265447573)) (lf 119860593516738) (lf 128108608643271)) (node (node (lf 1252030385236410391) (lf 3391851) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 101716973658265) (lf 981901281160872082) (lf 139654017630414)) (node (node (lf 12684894365) (lf 1523847) (lf 12684894365) (lf 12684894365)) (lf 106115691372703) (lf 138003676356763) (lf 16846119099)) (node (node (lf 10920940896786848227336) (lf 126455112319016) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 1459212463857270853) (lf 69825364418639) (lf 3219847))) (node (node (node (lf 1433759) (lf 3162443) (lf 1433759) (lf 1433759)) (node (lf 105015777091763) (lf 139654620758136) (lf 105015777091763) (lf 105015777091763)) (lf 15906480325) (lf 9076870067985174806694)) (node (node (lf 10330428900450345582600) (lf 3252619) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1126004373065261234) (lf 121510330671253) (lf 2023635)) (node (node (lf 12819112095) (lf 12080783412) (lf 12819112095) (lf 12819112095)) (lf 9371806279240076607646) (lf 68725718605853) (lf 1153060609606910140)) (node (node (lf 8560118005452542083208) (lf 12483739702) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1468229559387799623) (lf 1144036915530023070) (lf 3162383))) (node (node (node (lf 14161191059) (lf 3539287) (lf 14161191059) (lf 14161191059)) (lf 31339772813353) (lf 13893198023) (lf 7047028777)) (node (node (lf 6789122479188201341064) (lf 3539325) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139101174472891) (lf 123709622493385) (lf 2039929)) (node (node (lf 53330676293657) (lf 15033573472) (lf 53330676293657) (lf 53330676293657)) (lf 106115691389089) (lf 139103053766869) (lf 141304358953183)) (node (node (lf 1071961176731410598) (lf 15033909344) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 99135754491495030974873608) (lf 123710025179297) (lf 3162395))))) (node (node (node (node (node (lf 1597575) (lf 3277089) (lf 1597575) (lf 1597575)) (node (lf 106114751783085) (lf 109964048269376) (lf 106114751783085) (lf 106114751783085)) (lf 119310502125765) (lf 123709890961569)) (node (node (lf 7748434236364146507923) (lf 3195229) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524816023607) (lf 16040845519) (lf 136904835915977)) (node (node (lf 7969822190145161560200) (lf 3473791) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 139100906021021) (lf 136903762026649) (lf 206716307046456)) (node (node (lf 123705863954585) (lf 16912449553) (lf 123705863954585) (lf 123705863954585)) (lf 106115557171361) (lf 139103322218709) (lf 140204578824415))) (node (node (node (lf 110512261243017) (lf 3359031) (lf 110512261243017) (lf 110512261243017)) (node (lf 1387141674337476628) (lf 139651399532616) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 8560262142083443753096) (lf 23891607620)) (node (node (lf 117110136348821) (lf 3424613) (lf 117110136348821) (lf 117110136348821)) (lf 101717107974297) (lf 1008921229322158224) (lf 1040495)) (node (node (lf 2214830101) (lf 15033475168) (lf 2214830101) (lf 2214830101)) (lf 69823350956087) (lf 104576584825607806998102042) (lf 8523849851)) (node (node (lf 127005875314855) (lf 138548666662936) (lf 127005875314855) (lf 127005875314855)) (lf 13624729795) (lf 53332690034719) (lf 141304358772929))) (node (node (node (lf 918828892453732484) (lf 3547567) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 846777897163571348) (lf 136354072559706) (lf 846777897163571348) (lf 846777897163571348)) (lf 5436448837) (lf 135805324288199)) (node (node (lf 711652314142883974) (lf 3408241) (lf 711652314142883974) (lf 711652314142883974)) (lf 136902151184537) (lf 1531274456545771588) (lf 7449747505)) (node (node (lf 8117414157133615939732) (lf 14630838362) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911309471) (lf 9224362949183415074970) (lf 1711436586065559612)) (node (node (lf 101716168335497) (lf 12483723316) (lf 101716168335497) (lf 101716168335497)) (lf 7822338331541218279556) (lf 123710025195727) (lf 3514795))) (node (node (node (lf 139273) (lf 3375445) (lf 139273) (lf 139273)) (lf 105015642742935) (lf 5436465223) (lf 7047274537)) (node (node (lf 119307817394327) (lf 3473785) (lf 119307817394327) (lf 119307817394327)) (lf 1548349) (lf 990909030104334484) (lf 1859795)) (node (node (lf 12819095703) (lf 12885426193) (lf 12819095703) (lf 12819095703)) (lf 35738222010417) (lf 68725987057693) (lf 69827243532351)) (node (node (lf 15906250925) (lf 119858981978166) (lf 15906250925) (lf 15906250925)) (lf 927851487757353094) (lf 12986944728738600452128) (lf 3326223)))) (node (node (node (node (lf 1220741) (lf 3457321) (lf 1220741) (lf 1220741)) (node (lf 864788446912544912) (lf 123158187999296) (lf 864788446912544912) (lf 864788446912544912)) (lf 128107132035271) (lf 141302345441441)) (node (node (lf 46732801155093) (lf 3277151) (lf 46732801155093) (lf 46732801155093)) (lf 35737953542185) (lf 5436465225) (lf 136355080093896)) (node (node (lf 120407060603027) (lf 1089553) (lf 120407060603027) (lf 120407060603027)) (lf 139101174472877) (lf 136903761928345) (lf 136905775325369)) (node (node (lf 123708011454617) (lf 92369177608216) (lf 123708011454617) (lf 123708011454617)) (lf 141300197728417) (lf 139103053717709) (lf 140203773386943))) (node (node (node (lf 237585) (lf 3506487) (lf 237585) (lf 237585)) (node (lf 169328817643540) (lf 126458065109076) (lf 169328817643540) (lf 169328817643540)) (lf 1486237360290627659) (lf 1612349146718330950)) (node (node (lf 7822230220957683957892) (lf 3359079) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136902151184567) (lf 6107603027) (lf 8523735119)) (node (node (lf 6241361941) (lf 17046741118) (lf 6241361941) (lf 6241361941)) (lf 1432213955031851038) (lf 122610379350171) (lf 8523833435)) (node (node (lf 1035927981128999046) (lf 12483625000) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 15235375299) (lf 69825498701903) (lf 141303956119745))) (node (node (node (lf 148439304486928) (lf 3227975) (lf 148439304486928) (lf 148439304486928)) (node (lf 1499191) (lf 136354475212896) (lf 1499191) (lf 1499191)) (lf 13758980293) (lf 131407143297191)) (node (node (lf 1253401) (lf 3506545) (lf 1253401) (lf 1253401)) (lf 9150449853405433495704) (lf 1531274456545656852) (lf 202317522141232)) (node (node (lf 6375612447) (lf 16912539772) (lf 6375612447) (lf 6375612447)) (lf 140200551833775) (lf 53332555817037) (lf 141304224768221)) (node (node (lf 128105521160357) (lf 12080300084) (lf 128105521160357) (lf 128105521160357)) (lf 954875284611965060) (lf 140202833862815) (lf 3211529))) (node (node (node (lf 1187977) (lf 3490133) (lf 1187977) (lf 1187977)) (lf 9076653869361651925158) (lf 6375989319) (lf 66527500755017)) (node (node (lf 101715631349909) (lf 3219847) (lf 101715631349909) (lf 101715631349909)) (lf 68723570810909) (lf 52232641372183) (lf 17114800375)) (node (node (lf 1318945) (lf 14227767313) (lf 1318945) (lf 1318945)) (lf 11806208975238779568160) (lf 105181121531399715726917660) (lf 1720444884831944766)) (node (node (lf 1062952877965025444) (lf 138550679928886) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 1646665) (lf 1585320401323032608) (lf 3277079)))) (node (node (node (node (lf 1237127) (lf 3211569) (lf 1237127) (lf 1237127)) (node (lf 12550840499) (lf 139650862661696) (lf 12550840499) (lf 12550840499)) (lf 128107668906181) (lf 9445746397716005191840)) (node (node (lf 99516071190675) (lf 3408225) (lf 99516071190675) (lf 99516071190675)) (lf 66524279119913) (lf 6510223437) (lf 199019792810058)) (node (node (lf 120409073901723) (lf 12080685108) (lf 120409073901723) (lf 120409073901723)) (lf 7084401006900703232156) (lf 1117012018828214424) (lf 136904835801273)) (node (node (lf 8265006124671624741008) (lf 105563317338136) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9445602264933595545760) (lf 9298167940976811344028) (lf 9445881521099197104318))) (node (node (node (lf 1417361) (lf 3277119) (lf 1417361) (lf 1417361)) (node (lf 103915996995749) (lf 14630469718) (lf 103915996995749) (lf 103915996995749)) (lf 120410416439491) (lf 1612349146718330950)) (node (node (lf 47830836387863) (lf 3506535) (lf 47830836387863) (lf 47830836387863)) (lf 106115288703145) (lf 14295916691) (lf 69826438291535)) (node (node (lf 12684861595) (lf 11275395112) (lf 12684861595) (lf 12684861595)) (lf 106115691405471) (lf 138003542139035) (lf 16980598971)) (node (node (lf 1333122667527872520) (lf 11274993704) (lf 1333122667527872520) (lf 1333122667527872520)) (lf 5167980613) (lf 52232909938719) (lf 1157564758855778496))) (node (node (node (lf 1302663) (lf 3424585) (lf 1302663) (lf 1302663)) (node (lf 170428060852246) (lf 138553901154406) (lf 170428060852246) (lf 170428060852246)) (lf 14832771277) (lf 8781695141208057757862)) (node (node (lf 10330428900450345598996) (lf 3473779) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103916399648923) (lf 121510599237829) (lf 24831279186)) (node (node (lf 6375858207) (lf 11274616849) (lf 6375858207) (lf 6375858207)) (lf 9371810785588751548574) (lf 68725718605909) (lf 141304224522429)) (node (node (lf 6789194545579406164104) (lf 136351522422836) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687948871) (lf 1008928926708908190) (lf 3244301))) (node (node (node (lf 10134659219) (lf 3424599) (lf 10134659219) (lf 10134659219)) (lf 9076653868811560468630) (lf 14027448519) (lf 860201)) (node (node (lf 119309428007061) (lf 3441021) (lf 119309428007061) (lf 119309428007061)) (lf 106115557187765) (lf 1540278906820018198) (lf 17114783927)) (node (node (lf 35736342732825) (lf 14630469649) (lf 35736342732825) (lf 35736342732825)) (lf 106115691421873) (lf 139103322218715) (lf 141304358985951)) (node (node (lf 12819226791) (lf 14228602964) (lf 12819226791) (lf 12819226791)) (lf 57729796874309) (lf 123710025212065) (lf 3473689)))) (node (node (node (node (lf 40134926082057) (lf 3424565) (lf 40134926082057) (lf 40134926082057)) (node (lf 12550824083) (lf 123158724870216) (lf 12550824083) (lf 12550824083)) (lf 7969930299079227113608) (lf 15504007363)) (node (node (lf 117110136283283) (lf 3514795) (lf 117110136283283) (lf 117110136283283)) (lf 66524816023577) (lf 123709085573321) (lf 138554371571884)) (node (node (lf 981886983818403986) (lf 13422862408) (lf 981886983818403986) (lf 981886983818403986)) (lf 9298010295745849426076) (lf 51133398278219) (lf 1121531562716496056)) (node (node (lf 98967322140804) (lf 119856968712216) (lf 98967322140804) (lf 98967322140804)) (lf 13356277955) (lf 1826911) (lf 141304359002337))) (node (node (node (lf 1679493) (lf 3440961) (lf 1679493) (lf 1679493)) (node (lf 101716973625493) (lf 16912449622) (lf 101716973625493) (lf 101716973625493)) (lf 1679437) (lf 128108608643239)) (node (node (lf 87421443301523) (lf 3441003) (lf 87421443301523) (lf 87421443301523)) (lf 136901614280873) (lf 1744981) (lf 139654017630382)) (node (node (lf 14832378013) (lf 12886007872) (lf 14832378013) (lf 14832378013)) (lf 140200686117047) (lf 9224371956933029675210) (lf 2072701)) (node (node (lf 97318121824421) (lf 136350717116456) (lf 97318121824421) (lf 97318121824421)) (lf 112713432342723) (lf 69825364418591) (lf 3350935))) (node (node (node (lf 1695903) (lf 3195211) (lf 1695903) (lf 1695903)) (node (lf 101717107957927) (lf 139654889193596) (lf 101717107957927) (lf 101717107957927)) (lf 15906611405) (lf 1908841)) (node (node (lf 88520954929301) (lf 3375481) (lf 88520954929301) (lf 88520954929301)) (lf 9224227824150620029082) (lf 990910679573217476) (lf 2023603)) (node (node (lf 14966595743) (lf 12214255633) (lf 14966595743) (lf 14966595743)) (lf 1581121) (lf 53332555767885) (lf 1153060609606779068)) (node (node (lf 8560118009301034123400) (lf 105565330604086) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 113812943986883) (lf 1843297) (lf 3211535))) (node (node (node (lf 10403111059) (lf 3359067) (lf 10403111059) (lf 10403111059)) (lf 31339772813337) (lf 14966972619) (lf 8121032777)) (node (node (lf 7969714099905612644488) (lf 3359103) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399665325) (lf 136904298930389) (lf 25233924200)) (node (node (lf 87045020344130017658339344) (lf 15435874321) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 141300197744825) (lf 121510733455517) (lf 141304358953151)) (node (node (lf 1450033) (lf 15436562534) (lf 1450033) (lf 1450033)) (lf 12101532526851584983048) (lf 141302345490641) (lf 3195163))))))
set_option maxRecDepth 524288 in
private def p2476055 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d8e3798215055209c2407c7c5101d2d8636b881b120223425afc3c309bd2d763448b5b858a1c6a5acc8e116af23d44794b558f8223cc3a24b538f5e1c625a8cb1f10352d3e15d871a969b2a8440d4b4b8e760ce45484b498e6a150a5a3c8a50c622d163e088b0968716943b74b41842a0a8c1384b3f896615cc2a148258f92209259ec30f008d2cee4708b3991ea20741164b37842a0a941394b358f8e21ba599c7ab0e392cc62658b2f915223344364b2d845a2cae437889f10452ca642a8b2791ea21a2592c2bf0e3d2c8e56588209643237c58fc90111fd2c763178b1b95ee237a58cc8e3162f23944644b158aa21d12589c21d00152c463d58b0f855e1c6a586c2a304e52c2e3d0875a9613204442dc7c710b52c1e1eb84f108e618ba582c877160723944824b018fc22bfe46e884e95fb0a8c57d4ae795ce207257dc30d07392be610a86f3055209ca57bc901115d2bce22d804695e30ee43144aed8dde1e8c286871c95cb0c240234add8e6212bc36b4ad988a22bc2561c8ff120a1f2c3e1881b107620ac115836f01a20952424c85d11da21223c5c4850f152ab635d848500c52a6e37886ec951723c445dc90111751e2e0fd80628ef71c943948a510f162a6c545877b0f161cb4529872914a21cc4521872512fa25244938307060a011c55685430a8a1b742198add0f352ab63948a51060e25f44938305008e2a2c3bd878b0e5a294c3988a430e4a252416a81190f361b7429f843500152a2e3988a430e5a294c4a4897d15820d2c3bd872515162ab43c986ef15b12ab63948a5115160c0c4e982e70e5a294c3d0879d141e2ab45274abd852608a2557c6a514991dee3c5872d14a61ca4528873114861c944be89270ef61e043af8307060a011c3ad8453155e1bac16b8546955f1cb4529894912fa1cc4521877b15821aec526872914a21c943c587810f1e1d7c1838927060a011c3ad866108ba0c0c4e982fd141e0b9c51c81f90ba61e242cf86a305ca046429c8aaf149e2bcc4f4827b15ea26ec57287cb10e62af45768ac295cb206c451822b0c4602242738a2d098a2b9257ac27b0cc2080431881b5115e24044044af384ee09bc15a80c695db1b5434687190e36143c15984f5134202e44f44aaf8e5a294c3bd87250e5229443c58781155e1d7a56ccaaf149d1dee3c5872d14a61ca4528873114861c944be89490ef61e0c56e84810a8a0b543af477b8f161cc452187251292249c3bd8481157214fa3bdc78b0e5a294c3948a510e62290c392897d124e2b645458307008e2bbc57686dd0ef614fc578c4530eb52bbe37582d70a852bb63968a530e52294439287950f42283c3ce8a4f15160b943948a510606274c14982e70e5a294c3988a4312fa252408b80630d762934575caa714f12b663948a51060a2a2e3c5872914a21c9454d478b8e5a294c3948a510e62290c392897d1292249c2c08583008e0c143c586df15162b74575879515b21e6a575c52f05c12b761a6834b00c52b663988a430e5229443968a53124e16044be8583008e0c14392878305c21a8c3988a430e5229443968a530f3a293c53988df0f9622bc545894912fa045c03186bb149a2b46334863095171e2c10f8949124e002c37586e90dbe1cc4521872914a215f4516854b0e5a294c39286d50ba210dc2a482d90f361e542428ad107620ecc263478b8e5229443988a430b0225f44938583008e0c14392878b05b92a1626383d107660ec23c5cad90e5229443988a430b0225f44938583008e0c142be8a2d0e5a294c392894906720d341a4834b141e018c4f48ac105c614c408c8a850f161bbc37a8a4f149a0a1c53187050d4a237c47088e30f961f043e188af114a23245454a859292249c00583230e5229443988a430b0225f44938583008e1cb4529872515ba1e4435186b9150a2932574c8a515cf23d44704a858e4a1d740f5866115c609e413d8a8495cb1b5443388a30c460ee450f868d0e321c6c28782bf0992268404789d295c7094c3188ae1905a2b7e46688b495bb1e0c3ce8a4f0dda19cc14383ab0c3e1c042448a4d11c6122c35287c315b723243644ad98e5229443988a430b0225f44938583008e0c14392853505c52b5e04484c895ab02241164ad3828a0b7a568c8690f822384539879d149d2b3e08c8542959b188c565c7c511512b2605c8254958f0ee42634ac589ea132455fcabf10e52b0e1ea8a1e9583174c2e88062957f1f2c4334abd8daa2aee43984f0957312ec25c800a956f16040234ab5843e002a559c6ef0f3a1e52558c7df0f7b00cc3de87d4955f0b9c3948a5105fa0c0c50789d3155b0a4c555caa714e92aa63528630954f2384552c7c1103a08a2551c25311be2a864808826953f237c54ec7cb115e18c254dc72d14a61d7c3ce8a4f153329cc47087c1114a2a5254bc3d109e12a563398624952722bc3174a91842e0bdc16f4a778dd21b7c53b4a8f85d61d0a545c6230d92122c2448a8b151b0ee450f4a8b87a20f8c3178a4c95130f7c543c43707612a1612289d295071ef4540c7df009d29fe3a08a7d8f8623da53dc2b1020929e6334870094ef069c32c4a758ce61c02539c6730dfd29c605284e494df19a437f4a6d8cd22752535c29313bd29a63348a2e94cf29944ef82931389299614082871391298e339866114a9298608d8001008d) (ReplayFast.packedGroup 6 0x136405880ab043201e417189649a0f10e42a44d058e6e259266ec7330eb50fde1fb898505ce022466e895d053233de1138c8f103933761738241047a33dc31288a5114e1f043e188e111ee337418689691a070a7c3824cf780e601bc32f867b03c225621fbc3f712e9134e31086ec87ef02241fb8cf512f90fde06782e719ee134c1fb47c98f922112269c055007200d448887250e6225944bc8303016202a426c84d3001201e467fc4390a8d0fde1738cf7019e01cc0378035122233fc38a87110f561e746808969131a23fc0be85ab0f96225445185ed0c4a18ac1fb867712da256428181e1048202c267fccff11fe1f2c4518d030c4933fe2ef82e719ee00e401b8d050cbe189445187cb115e341c28984d90d3a1d6c3998cfe9a0f197c3438aa91301341603a806f00aa24cc01c8035122234144b68503016202ac11e80090e360f3437883ed084134166818625114622a43e587c5115e2084682871b0de21bbc4c0898d07aa2ed2682c2e7011209e411e822712b9340e32f8035122219d4330896d1302140c37880b1047a1c6a680c79d19ff26343538cf899ef02244c4872919ea25f467b89710a0625b466d8cfd91ee1f0c4538cfb8cea189267cc5ab0ed533de25685611736132267ac50909fe25b44b88cf3895a0ee4598862a99e31cec3c94ca78d4e329a677c0b912a929f653e88a699db0aa410a824499d712643644ce989321b4a673c2790e0533961918ca30731338e2a584e699c31cd42ee4cdf80e201bc0288933014a092407e8219042a033266ec98919b71ca43a14cd98a960ecc2734cd78776188a66ac82712021fc2669c5670e8133461818964999f085c4b24ccd85ce0912665c79d0eb533261a48964962f2c5c3fa4cc78e6e0b72662c6730c45330e27b83f501b133060bb808b01ad2f265e4879a997f05ec558cab1009d32f605c84f6997702e412b4cb98e6632de3c8875b0afa175a65acbcf07f532ce4808a92996305d41928370995f01cc0388293050231644b44b65811e2d92656c8b501721f1441682569957237c3e588af19531ac43184ca78ed616ac4ba4ca58d4618c2635c3d118d6188a651c2fd12c932865538704993f1f4c0194c9d8b3e186264dc9551933023c1164c978d4e263264ac6ff0e06197c1408297192725844ac8c35192319a44c04c8f8f8223843814c8d91ee1f0c40f822a99171c0c644c8e1190f1f044798740990b0ce41cc4c838cfe1bfa640c1df034e258263fc50f12ea255463ec4ad18f7023c2644c798d160a844ac4c778cf22bc263ac2eb04552a0e54187d498e70a643814c7186460b72637cb310c4531b627884cb07a231ae1d9842098d31c144708c678f8222943124c6591be1f2c47f8c638d4e1daa630c3d509e1317e37f8c5d91be316e3e588d191a21b5a62ccc4d12c1315e47d8b350991315647b87c311c61c0a629c74118a323cc3e08c4f91c21bfa626c33f0735312e19c896498930bac3a24c47953e1c12622c08f0455310e1dc8a7f8c4629fc4534c418cea30fe1dc8c3d8c462cbc2634c3b9646189261cc08f052a08b242ec8ed10b90c6e1d0844f07990c6618d8041063130de2598542986b0aac619c1a703bd2cf61888b3c98630aac1374c2f8f221e541a1878a8d3f117c023858d0d3d0f1e22d83c6985b286c2848a389857116c1e64c298cea19dc4d94c278cc228ea612c67d123d308e188875e98431d6c3ae830f156d307e14a801f01b92ade2c18ab6983b0cfc399879498370b0c0c7810498330c341234c1787c6194a60ac2930e05304e57486fe9823077c0fa8654981f1cbc5f44c0d84160782605c90518132e1437f4859919a2162603c8df0e0130162d085e898072c9c4704c018f8e23a25ffc3270ed92ff63e388aa97f70b0438e4bf985821c6a5fbc8a30d561f2c47f877495771f2c55d4bf58e822fce58f88f097e31f2c457863497df16ac5f44bed9646089a5f5c90111452fa6193876e97cf16ac5d68be5960a13c25f1c8e510ed2f8655f84f097bf24044394bdd83d209225edc20103792f6657b88a2865b013c19688378fc6230c41b4bd78cd22f561ea862e906711a4419488d91da2232449c21705ee09123f3c8930f7f013c3df87e697a712642f64bd197821daa5e7c8af1202214a5e6c871104a089a5c8cb9108052f2e43488f5112d2f262cf85ec978f0aa438f4bc582320b925e1c30d0ebd204e3e48812901b23944064bc1963e228a5dcc1f706b108c61188bb90e892efe5988af0977b16bc3b94bbb8dee0cfc5a04bb994fa207a5dbca7d10d52ed6355862e97670f5431a4b6d86662db25d8c1a70ca92ebe10d834916f92eb62d5876e975718a45d4cb8f10152e9e35c8790974b1dac5d1cb1f11292e865c987f2973f07dc0314b9d8f8622625cdc86f0e8a1f1c47d4b9987a218ba5cbc2a90e3920ce235876a85e720cc1794b9585761c725c9c8f510392e4642a8b8f91ea22925c6caa110111fe644f87f897172bdc44a4b89878a137a5c3c827120220ea5c2c7c311c51ff647687fc9707238c472883e97031a345924b7f8ede11cc3b64b7d8e760b7a5bdc21b05fa0b7a5bcc43107612dde10d86f70e7609c41c482de96eb1b643af4b7389e211c43b54b718d5e1daa5b7c30305bd2db610d827096d72b7c31a4b6995be18c25b3c4df0dc61d6a5b2c4ad0995)) (q (ReplayFast.packedGroup 6 0x352e4b886dd0dd6346c3718d530f76023c4ae8d5504f21b742cf83230f1e352c439887b0f961f1c46f882f1ab22b244b04d5984f22e5c152898512b2355e34087049aa725c436e86eb1a361b8c6a98d5585be25926a9c8670f9621cc2cf878f1a95353e66489609a971b9c36e8971095a01d40378039122213d427880b907a22584130865d13020f544b6841f07460f3268dc07300e201bc38e839d020a26144b48955053e3344647c7bb191e21a2668c089011e091c4ae42638a5200e401a85950be2166c02880550bba1e7c37586e30dba25c44ba84ad0b3e152c039807104c6346c4aa8d4319a21c741cd8d4f130a25a4439829f0f96237c53a4cd19a9621cc3e5886719a231f44ae4d4b84f21e4c17384ad00ea01bc02989331a96257427a84f101720f444b08b9704ee0a944c281ad0c8a10944b68c778e06239c5658c769a97023c3dd8b2b1a9535460288035010a04726a7c27112c2353605c84f49a9709e41154d49884a25b26a1c051126602040634d1b92e225d4256807500e201bc02889331222346c6a080ff020e02cc04080cd04f2002c15a83a90746261420f896d09ea19e4600c87b18021c1268dc97500e201bc02889331a3603fc0838081054e033268dc4ad00e201bc0448d4284c71b744b88975095a167c038806f1a36255413180891a82350e3dd823d10ce04143e580b31a85098e038806f00a224cc07f810704c602040664d41806a244403e80ae9a3700dc01a8d41130a1c7468d837512ba0c5c04783490f7625846a3c8671a8b02e43e58d4390e613d26a0c2e7064635044b4833f061a25844ae828d18db02e404784f518da08aa6a0c29f0e06237c47088e30f961f043e1887310d220fc27a87bb01a20dba68dc71d06ea014c0288303172e0d4a65cc4ff12fa25d4281896d0a0e255401c8037045e334c34e86250dde229445387c10f86225c47b8d411a3601540288cb89a37262439487410aca15440978d1a9a83189445387c311ee25d466983f70f3a1c543d2898912d21ca43a18a8f05ce257466782469a7f333c3764d3d84021b2a69dc07500e21e8c284861912da152c5634cd3931a1cb4669897d0a1213fc4b68971095a33866928af099a72634653c72d1a550d9e1b3898d0e5a329c695897c994f329c1b3871100ea01c402a8051007200dc28484ff12da25c425683b915e222a43e2886d098e1a742a5875b19c21862653c367131a1cb4388807500e2262431288a3114e1f2c3e188ff11ee329c4be86a70ed61d042cf854b0c310d9e1b389890e52189445387c311ee334c4b685030a1225c44be85610e81334e1b389890c4a22a43e2886d0e2201d40388cd312e212b41dc84c70a9615842ab897d12f234e62e4861899a71c444c48625114e1f0c47b88a50f82231c44b87290a0e13fc4aa897d19a61d042b285511a37346c4bc43678c4a22a43e2886d0e661c4401c80370d3a1d6c2a5836712fa142427f896d12e20ee469bc4ad098d0d9e3998711006e00e434e875b0a9622943e0889706ce25c4281857d12da25e4698c499196f16842f243678a9622a43e2886d0e2e0fdc01b8911095a131c1dc896d0d1a31fc4ae8ccf033a0922117c039006e32dc281850912e225f411783670e221a7431288a311521f2c3e288ff10da329c3dd854b0ac233744c44367845e32dc28789551a6234dc3ce83669a6f34c41178cb70a0625c4284897d007200dc31288a90f8a21b43dd854b0ac2262469ac7330fa71a743ad422f8cbe34c465b850912fa08bc2d089790e72167c377850f12aa19dc3308959130234cc4b080b90fa61c6c3ca8279057e0c8c4ae822d169a09523e9c79d0fa62622699c07300de34061598c3298db2f7c40d422f996e140c4b8865f18da34c4284897d007200dc34e8d010e4a1ca44c489650f3a1d743ad830305ce152c4ae87bb165608ba680c4ad11a21f2c43387bb0a9615844c48d0119b934c665b850912fa140c4b8898d0e5a16ac6368c629a5f12ec08d4c6d895a01d403788ff120a1f2c3e1886710ee31b2696c3d1084134ae2d58bd09a5315f429f4bd18d4e2f443124cb7996e25b2679cbc10c4932de679897109fe25f401c80370cea1a7424c8625114622943e587c111fe231c65386ef0a0e25541b38cb70e661e74398875b0afa25e265bc4ff12fa141c4aa805500a20d9c3648d010e661a8c65b4ca7931a1cb46534d278c4a349662d88a29a430acc13943f781120fdc4aa8d2112e2348c287897519e625b2691ca99130934862838505130a347e4b68d1d8cf2345a1fbc08907ee262454c89850fa60d9a67ac2bf0e351f4e67a897d0e5234742b087d29a3b25d43a088f70f8621ac3dd87d392e2140c33a896c8f7712b4264436799ea25f44c487290c4a229445387c10f861fcc44b88c711ee1d0c3a081310ac215942a8897112f2140c4b68d1b00ca126467486c90d521a9c019898d0fa61e943dd89690fba05f41b3804f01ae05542f64d1b80ca126436486a30d4a1aa43538033130226343e986f10e721eec3c887dd0b3e013c0b985ec9a3300cc217885d0fa53206039806f04f20a346404d179826189268ac67318d1344e34e875c9a1700e401a8d0a9a231cd4687c5770ebd33d667a897487ef34141fb4d0d82fa2f4a685c4d90b29342634e876087ef0fdc0678039006e00d4488869d0ec2) (q (ReplayFast.packedGroup 6 0xa1c3814a8591be238454287cb0f8221cc43484f50f7602cc044808700152aee02880551ae6175c295897112ea359403e859f0a9624cc4888d7b0dd22aec4c285151b22085410c800b019a2a14381821512c201cc038806f04f20a1c07e896904721e841ce4d91930a1ba42cf854b126624444ae8d9112c208740058a85182a1c0c4b482790f4232ba6c8c95d130a1ba42cf854b126624441408703150a2ad44b24a85895a237c47087cb0f8221cc4348a8509e12aee2a58abb0f3a1c6c1b3897498ff0f5424c84f110e61f2c44a85e495771ba44b8897500a624cc38b8c7f0a1e0ad4164896d03562aea3e3cce90f8e233a55dc4ad1b060ee44c084c70cb2219c1e88aba98ff25c44ba89550a2631fc667895c98ff12b463f88670f9621cc6a689611b1f086c4b24d8d817235346c5c2571afb21ec44f882e9af701f46b8805100aa35cc2eb852f1aca167c2a58d7d1af5362600486209b0f21d447a88d29afb1e8401c80370d3a328c3ae4d7b8dda25d44b88051126625a46bd89850f3a35f46ba83f7045e021c1b3871b01d62554065808f055225721b3c65f06cd35f66be897c9b0b21a43e088970bd135f64c0897112ea360c4b6850f1afa255438b868d02fa256414d82010bd2225c44e87c10f8e21a442187bb06e60b9c6684d83895a0f541dc8d8189e22afc2634d7d80ea01bc6be8d7f87560e942104d7d80ea01bc02a8933007224441f683cd084135ee4b4897112ea01cc03786fd0a2235ec648c7030dfe09e414e82870cbe25644b081df034e32426bdc4ad00ea01bc46f88e10f961f044398869114a13c426383d1076610846bcc65f0c4935de1a482e49aeb24cc488861f001535ce4b88975095a167c2a5807500de17c413188090d0a26144b48d670e06237c47087cb0f8221cc43484f1098e0f441d9841f1aa535c602a8051007200d4296859b0e6617726b3c07100de09e414f810512a91a166b3897112ea20244c282630b3e152c34289551ad635be37f87030cbe35b61508959190229bc4c04d6b895a01cc03888df11c21f2c3e0887310d235343dd8961011e25741518d6987360ccc4b24d659ace25c44ba8809130a098c256859f0a960154028897d0bb635944b4868512aa316438188df11c21f2c3e0887310d235343dd8961011e2eec4ae4c5980e601c413c828d18b11a16256807500e201bc08280ff058609e404489590f76219c43487cb0f8221cc47084f10e0a0f4432f86851a913596038806f1ac9359e4b8897510122614131859f0a9601c4037805500a200e401a85f512fa176c2ce87a112d235966a88955020a03fc13c8089191d354614f817d0e0617a45cecb9d11c5202602a8051007200d440485f50bb61e742ce480992e201bc1318071101204144aa871d12ea12b42cf854b00aa014436f86f30dde25844c685db0bba35342bb887313121f2c393886711e21eec6688d4b85ce1d12404c26312ea25c42cf854b00e201bc13c8d4b0bea20244ae8d6512aa03fc04489711aa225d25f0cbe10f753596404895d095a023c3dd886710de1f2c3e38873104635344b082b3187225626b1c01f17b5358632f83d100ea01bc1ea896d083e357e1d98628901309e42568b9705820afc15d896112aa25644b480b909ea21cc43c887b0f961f143e3880910ce22d44178d5f0e321bbc4c6832704b1357e6af896d003e197c5ed4d5f8cbe01d403786871302131c31a83b31abb0f4420f4d4b84c625c44ba84ad0b3e152c02a8051007200d44be85db0b3a1e746a5895d172e0b0415d896112aa25a46adc0b902fa13d46acc8730f9622542f44d4b92e209e4038806f1a96255407f80891aa32cb43dd4d4b895a023c3dd886710d21f2c3e08873112e13d405c8961055e35064b48ac582fa17a2131c97512e2167c2a5805500a224cc01c803501662b144be85db0b3a098c4c2879d0dde350438e895d1ab209e44aa80cb011e0abc3dd896910d205f43e087f301ad098e4ba80b3095a01d4038806f04c613d404488731aa21f2c4ae886711be023c2638c1512aa0ecc4b48107058609e46a54ac5816625c44ba84ad0b3e152c038806f0bea35044ae8ac5130a13d413188730112023c3e5895511be339c0834ac592e2152c2cf85f51a8225740598975095a35644aa808f15893566038806f006a24446ac80c1056a02bc0834d59816625c44ba84ad00e201bc028893312c2033403b810704f2355612b882f0f8e21ec27a4d4180e201bc02889331a8235444c28b9701960b040834d51816625d4256807500e201bc028893309ea21cc3e5886711be131c1d98d510196041c13c82bd1a9535461d98d43001203044aa8d511aa70ee44b64d5180ea01bc02a8933084e107c32f83ed18f21c126a5c70512b2197c342842712d9350e038806f00a224cc06380cd054e041a6a0c0b312ea02241314b978de62e5a131c4ad158901f64b88975095a167c2a5807500e201bc02a8051126600e401a89110a52166c2ee85950f3e17c46a8826300fa02cc04080cd1a86002c1d483a3083e25b46a082a7020e02245624d4192e212b4038806f1a82041c13c82b1056a25644c286850e0a13d468dcbdf11bd01f64b886dd0dd6346c13c807500e201bc49989111a96255407f808900fa35043dd800b17f60af443483a9074626144ac87c1083e23844b686850e09) (ReplayFast.packedGroup 6 0x1e6c37687b90dee015402982a904de192c360407d8a960144499859f00fa37bc5bb89851c2225a46ec89611c520aa410a8e211aee17d43c2897d16c638740638897013e1f0412388f31a8535de6ec89611c5208545bb8985055238446f7807d1bf601540288037006a2e5c27f84d90bae091c39c852f1aee0c72714cdd912c238446f78dfb006e00d419089651c4f086c1a48e198e760b726ecce1100fa2ddc4c28dfb1bde25d42cf854b00aa01446ec85f50f0a1ddc4be85d70a5e25a44c48e191c3a225444b87cb0f8221cc4798e2112aa353436a874512ca0b9c6eb4e2180e201bc16085071ba93876038806f0bca17a424c817d12da255428182c11ba938664b4898900ea01c4037895d05d609ec70e8dff11e223cc47b87cb0f821f0c4398897103e17942f4822b093205f4044896d12aa140c21280ff07a202cc27c4dd992ea38444b48def16ee2614377807d1bf626242cf854b00aa014470c87190e36141c27f8e1504f225544be85d70daa02e40be87390a5e17a444a88970f961f0441388f304aa1d141918dd89c33152c4ba8dfb13122ddc4c28def1c2225a470e895d1c320b9c4b2873b042e388471289790a5e0b8a712c72b0e81388670889691bde2ddc4c286ef12ea01f42cf854b11e223cc3e587c110e6225c710897d09fe15cc5fd897912aa388e2588d4c9c4317942f4849902fa25b44aa850317f53866377865f1c32256414182010e9623cc3e0883d118e0db419189651c3f33c435186ca9c3b197c175827b1c3225641008229103a1f0440581b49c371b5427a4e198cbe1a24346898112da0f543a58bf197e223c270bc7c3103e08a270ac50709fe25546ad897c9c2337bc6258e1099df09e41638cef04a938464ba8def16ee261464a89610f4a01cc038839b073209e416389550172350c707c8f11c1b1f2c41382569a870b9c6fd89890a9637fa64ac7a500e601c419f8c93855e0e6a5bbcdef00e601c402889331a8625a45bb8c951926258419f82a317760e6c063877700fe3832649c9751bf626246a18969192a255464988df0f9621cc47187c311ee167c2a58e131a99383619f8a9112c9324e039806f0e061bfc14682a10cbe324a6f6ce0d12b132565bb8d4312d201f42cf854b00e201bc05282b9020e17c42828dec96ef25745bb8d4312d237bc2a58dfb1312325447087c111e6259419c807d00e601c42b985f512f20e643958d4a96ef350c4b48def0a9637ec4c4895d192a23843e088f31c1e238c3e18899103a237c3e5887312ea167c02a805112fa175c5ce85e90a5e25b45bb89611c22384e36a87409c2325d403e859f00ea01c403784f509e2353405983d112aa14146e2cdc501fd2dde4c4895d12ca2ddc1568955175e0b9c3a286d509ea03441154b77867e26240398071006e00d41cd8b770725383e4ae8c9511c21f0447988df0f9621cc6a189691bf626244ba8def0b3e152c039807100aa014401b803504f20a0465789610bea1e142eb83930a5e2dde173831f0e8a2ddc36a80b309e932566a1896900e601bc64a4e0d986a26026a1ce0d11e61f044708d43182a25726a1ce0d11e61f044708def00fa167c2a58e0f0b9225f45ce8d510e0625b44aa85051a85383e70688f30f8223846fd807d007200d42cc85f11acf1c0c6a1c287053e359c4b08955018202946a14e0d9bf626242a587411bf6382e39489889c131ca46244e07975e2592702c7c111e6380e39487409c032f7c44a4dff8e521d125aac8e10e522d526fec21b05c937ee03e805500a215f42c385d69bf318d46fbcdf1116137d627a8df390ea37c63e088d30dad37be03e805500a2176c2b985dc9bdb25f45ce896c9bd71aac3b546378d561dac6b886369bd32bdc4784de7920a37963e1882b04ad378e3a28de191fa20941144ddf8d92377647f8ddb920223126cfc7411b3e23c26ecc2e705d625744b28dd7842e0b7a6eac0a5020d374e393807300e20e6c1ce832305ce1dbc6e8cbf30e89373e5f9876a9b9b17a46e5c7451b932d5c44b4dc78e3e0abc3da4dc589ba107a626c07300e21e846264dc38d4a18ba5cec67f173a36626dfc32304a536b613c879d0e660abc4b08dad1b7d370610d82dc9b5f02246d747c78f8e22726ddc3231b761b2a6dfc827115e094c3188dbd864636ee35187929b73027c1254db7842e0b726daca9f0dfd36ce0be89549b6304741724daf876613926d6c7cb1b57228c3124da99b121bb23e2c8b50f8a20b41294beb97d6209a6d3c3b3083d3696039807119ca1dca6d1c96512c2086c16f4da191be367e3e588ff1b3b1cb46314b019602013a5cecb9d0dfd350616082bb1a8225526cdc65f0c61366624c85e4968b1b5c3188b4511a5365e1938be91b2b094c6c9c9051b2323944154d7b8ee235ce3188d71920a339e47288b295fb316c4334abb8e5e2342542c07300e209e41438afb12d1202614f87028d0b01cc0388afc84c708545b7896480fb167c2a5805500a235c403e898d0bb617742f885770a5e098c4048685131226144b487271ace1c0c46f88e10f961f0447f88f317d21dbc624874512c20c8c4ae82e712ca085416f407d807200d403e859d0b92166a03ec07d12e225d4256859f0a9601540288933122235cc2eb852b0a5e2aec36d86df0dde1df437b878d130a2584542807300e2339c1cd89691acb)))) (q (q (ReplayFast.packedGroup 6 0x6f2131caeb12f2152c2588263130a13fc2848971188225b271cc8cd115233ea71bc67519a538ce35583d51ba72f943b54c4d81720a146a68327156b2ad443d4afb80e601c415d8afa91a72a84433426392f22bac302807d006a00e413185b5131a31342cd873311a62584664c6f7150b33243ca48d392f216d44c68a850e06238447a88d31ba538ae285896c9ba725e439884b10dad32be2778634950b09e46578a8512b935ae3f0804e9a1723d44698adc989b2bac2a584fd0b0e2624625c79912d92c7658e86fe8f3319fc3cbcc511c051a163cb86d90f31098e5758979096201942a58c4b131a1cbc131870311c2238c46f88f511ca240443488f31102241443985250ed61dbc27884f508e2054c02787df11de1ffc34289710b0e1d044c446858f76048c085426398962634575860512f2152c626858712e21a144aa850b12da09e439784b100e601c468588e511062414292876f02120c8c1cd896905260a1c4ae896112ca1cdc1314d0b90d621dc47184c709e20fcc37f4685853e0a3414c896912c21a144ae4c4d84f22bac30280350072152c4c4859b0a02374c4aa829f12d1312e4bc84b115d6181401a8039189631342cd850112aa0a7c62ccc5912d131363028279195e2574038806f0a96161c542897112c231344b4829f12aa142c4b6867f0dfe238446f88f5120221a443987bb09ea0224668c0b301f9312e57589790962181403e854b0e06238447a88691896161c4b887bb098e0ecc668850b1aa5334604489710e66237c480887309ea13c41e888e311ca20fc37e807500de255428b8d4d1ad60344047842112c225a44ae86f7042a1e54191836f06e20b9c1258cd1039e08044ac4c4b92f212c446f890110e6238447a888111e62bac01a80390a9626242cd872b0a021d14292895505ce04246a68e0712c12bae4bc807100de00d401c854b12fa16542cc8d0b15d6312c07e85050a0e09e44ba896d130a168433f870711c6239444c8d98989725f403e854b1c562614281896d12ea12c42d08c4b1c6538d638b839a9c672634718c5a11c5f12642f28e2d913a227c4848d9c98971ccc3ce86ef18961e5270ac3d51a9f13c443c88cd116a18ba625cc4b12ea38546a74e2b9c5a26344aa84d712fa01f403980710a9638c47178975096216847158c7311ca257444c85e902fa25a43d08c59061a1c1c1ce8681056e2562625cc4b12d138c64ba8c8191be240443988e311ca226425885a11a9a17a44b0817d0dee3202717c6fd0a3138b626b897d0b4a1bf44ba8519096238ac47289051c2138ae03a806f10ee238c27883d1084238a632f86fe9c2316946ce4aeb81662bac4c68e110b4a152c282897512da12c427a8e1d90e6240444a8d989c232bac4c6872f0b4a02cc02889330a9625544ba80cb096213d4439887b1202227c44a88df121238444c2807300e22eb42f4832302fa25a43d58c929c2301cc0388bad0bd231cc191817d12ba25a418682a30725359e5d185e895d72bac4b24c8196aa25a260ec2a119022562603c66f13012d563d08c1c95d71ccc059807d00e601c4028893316aa2bac3ca86df0dde1bdc37a898512c226044ba80cb019a12c42d0850501d601fc27a896d07362dbc439866f14ca2dde4808c0696ab02cc028893306460ce41a4896912c225d406584b10b42141c27a898510f60a1c55ac89f105e09523e5c89f11391dfe575834912c20ce44b4854b007200d44c4877f0b321e8c4c287c3850e2d523bfc98915d60d244b0833912d21dfc3d18985050e2dda3e0c54b1c051dfe4c48aeb0692258419c89690efe0c8c39d807d0a9624cc01c8035122225f42ce84b30f961bb455a821705b225742a482eb04f60e84394874511e623dc3e087c3107a238440f836f045605f4044895509ca141c38189848f972bac19c87830e7600d401c859d12fa26243dc84b300fa152c02a80390f9632e600481191a0d1f2e6ba89810d4a1ca403a806f0cc21d0447888f311ee1f2c3e087c3115e231c453862f19721b2431183d109320ecc6a1c41f12d92bae39d807d007200d45758d670f3a1bbc3d287a313121e6c4b485990b3a38443748d4305bd3846259854b0dda086c10b896112ba37ee13d82eb1bc21d2a6b3caeb0e76359c6f7c6df05b9359e575873b1ace0b726a1c5310232350c3764d67930a087c39d807d0f362bac02880351ace37bc08e82e09bdf085c4ae821b12c20a044998911156a1bac374805500a615f44b8870311c21f0445286c105c214d466283b307720ec41f0896c9bb312b44ba4d679312085c4ae821b12c20a045bbc54b16a92bae2a58037006a1d5c4c48aeb0436085c4b0895d06421e944c2828116ab1ca46454aeb8eae1cec03e8039006e00d45aa895d06421e943d389850b3a16642598def05ce1bdc37a896113020a045754b558eae2624173854b05ee25a45bb86050f4626146b386f70dea25844c0828716aa29e26b3c73b00fa00e401a879b1ace166c6ec8039006a166c55cc93312222ae26b3c989130a152c2b989790e561d1447987c111c2359a5bbc7570e7601f401c80350b3a16642598b770dde37be3cd8dd98dda2f146a1c05500a635d43604b7796ee25843ab82f712d226241738d43130935de05c89749a870a1c2a5872918aa1d125bbc03500721d5c2ce859909660bdc39d807d0dee) (ReplayFast.packedGroup 6 0x3a1c4c6872d0b561dac48288ff11ca24044358877112a13d43bf85e912da143c4aa8e8981a21eea743c79d0dde391a67cc72719f139d6393874095270d9c4c086a51525392e10086d2952726242a58e8106ce26044ba8e4b12da0f545498e751d0a18ba725c97506ce26045498e751d0a36b47258d430766188c4518901115e366a725c36713022a4c73a8e850c5e22c447a88f31c953a164c0865f0cd636b44b64d4380ea01bc1e883d51a853a0e33086229ceb262473a8a929d0338144584bf18cd62fc47014e7f8cd62eca549c98912ea0d9c4c0807d00ea01c401a80390a9625c42ce84ad1526186c284896d1cc30ee433284c710da22a646688a915e12a4e1b3898100ea01bc2a586050f4626343938a9312da1984730874107a223dc20f8e7d91ca0ecc453862295270d9c4c0898d0d5625d42a583d50cd62a4c48088f11c0539ee1dc8e798e822edc2634e7791ca21aa3bfc98d0b5636621b3c97504c6152c1b3865f0d0e25b43bf857d12e235262568c3e965f2cbc311477f8a9633f44c4436786ce1bc438c86f106ce35244ba82630a9639dc4b885730efe25f44c48729131a16ac6cf4e778de20d9c6a4898900721ca401a854b097e16743a087a30f5e23e4478898d12d2233448086a7119623fc3b6832712c234cc4ac8da3840219dc3654d4992ea098c03a806f0a9615dc2be897d12e21c64256879d131a1a9c39685ab0ed6241447f88e5120221dc44a84f11b320f446a443678072015403e826306ce1b9c3708d751972259269dc6751ca50d9e1b38da3131225d403e8035007239d44b8859d095a14244b68cfb165e34ea73ac54b0a0625b467eccfd1c0539ce47288a69b4700e41b38975006a39cc2ce85031b4539ce4ba85091b4738dc4b6436792ea098c2be897106ce12b42bb897d0de2014c02a8e730f3a263436185ab0d4e1cb46d186529ce7152c03e89750de2098c39a857d12e20d9c38d84ad006e00e4117869d0eba39cc4ae808f12aa143c164896d185230fa739c05300a20aa41818afb057e0d4c4ac87950cee334a738c3a708711fd647287f4906320c4423890b1c7939be3d2871c9cdb1cf44b24e6b85961c7a734cb8704a9399e70289029ccb312413d8e5e9cc7199c3144e618e4e2ed46f4874090af239442b4e5f91ee39766c882549cb7027c1234e55908e20c2726c323073138f63538e118e5a1db26e2c2fd05b933be041811a92672444499800a962724444998b12990308543764abb85860e4a427cd75176a26023ffc0b304ad1f8603f82de8c6f05f42f7426380fa01d40388035007225e413186370b2a166c30d8e3d1c861eb44c68abb130918de131897900fa01d4038806f0a9639542c3897d0c6e261433987e1131a25d425885a1173a1bfc640896d11be2554480887309e213d41e880b31b891f8633985a50fc226043558cee8fc318b44ba84b10b4a2e74397806519de1bfc35788e311be23944808899120a21cc2f4876f029a013c3f088dd109e0f6c27847df809e1f7c47787ff021533be3978cee9b672b7c43c4dad80ea01bc4998055084a109c1e083ec91a31cc44684da596421daa5bbc2210dd923465bb88d099df302c3b54b0386060d4a31bce550b0e25f4131807d0c6e2c0c4c6805300aa1bbc72387330f2a1c7438c8cef0d8134164c086ef0e32197c38e8d050d1a25646d288e511921b2c1008dad12d1369632f8e4c9a0b197c4b6869309320b1416486c912d22554465817d119a226c2f74cef8d46197c1918733006e00e4343896d0d3a12643ae82e706ea25a46d986c9192339144204b039caa341472a858712fa18dc131854b12f216943978c9112d22c0c38e82af12c2337c3b7890511ca20ac672ccef12e9337e039807119c92c0e39786f112ea260425886ab0dae369458188d4992325e42d2872f19220b9c66f8961064e2fa448288ff11ca2404459883b1b661c7439186f113021aac6cd4db384f20dbc1b6817d04022554164895899bf1bcc38e8279056a0acc4aa895902fa08041b98845908a211c45085e8992300dc01c8d12952f256434684248c6f18dc4ba489d8cc22ed46b8876e8c6f18dc72a858712fa25e43ce898d0b4a1cbc3d589690e9e1d5c131854b0962227466f8905120623fc47288f5120221dc440883b0a4a04246488d9912da2a5c03a807100de107c21284dd0d1a256410083710e26041c6d94cdf9c2225e244ec4b10b4a1cbc44e46379caa161c4be89790f3a26342d2872f0f5625a43a7875704c6152c4ba84b10c6e337c4b684990bca227644b889d11ea227c44089090a4a2eb40848c9099bf09e403a807100de107c21284dd0d1a041c4ac829b12a918de1e88cdf1302198431b4e599ae21daa66fc279006e2444378871f0d12256414d828f033a255466f895c9cab098c4bc807d00ea01c401a80390a96166430d8e591caa261272cc6731312152c4bc872b18a5395672a89749caf02cc07f89549cab262439587a3131a16d46cf4e538e82394647b8e4f91ca393645386248eff1dfc4b24e4b8f8226226d1c76b07a22f92648c323064e368a55dc96912ea01cc0378c9109622aea600cc0109e12aee46f8901157539263538ddf1b39391e39987909c8b23344654e438f52186a720c3d509320fea71fc6ff1806131a71ec79f0c3538ee45a863084c7098c4ba4aeb803e)) (q (ReplayFast.packedGroup 6 0x266c51480b91df920de41b804e914b1b6416e4873945e1ac451a482780661f54477881704052076044822a83873c8469588e3145232944f18f07133602e47678a31051a1c1447088f5103a237c48088271e0208240ff887311ce233446588a50db60d7c36586d30d462b042458a350df63cb427c8c6b07a2070c32b4f2d8ed20962560c6f5158228ba790cd2b11c628a465289e31e0e266c7678a31051a1c1447088f5103a237c48088271e0208240ff887311ce2334465835f0d1628bc37d8ac10d953c061ca82e705ee08a44e64ecf9e0e238c36c86df1a5628a44b886f10dde1a343918a2f146a14245168ecf03fe1aac7958a3305fa3c041cb4ecf9d9e0e6a783cd2b1c3e3c22635cc6b09f12b063b2894312de25c435186850b3e2b0451584b109ea02ec78182529dab0bf43ae4e1f8d1a143c39148e39a5632944f188e313363b540ff8f0714620a3438288e7119a232c70f8a350d4e1b2a783cd2b1de31a3438d4ed59452238c6958ca513c6266c1ca82f7139a09fc17380b91e413b3e77a82e491c734ac5148f3703fe08243908a311d9e3bc451686ff11ce238c46688e51196241470f8f2c9d9f34ac39080271452250c4b8892101663b3c51a8f070a16063c0838ed5072d3b3e39d8ece8e431a3428787209e6f34ac652839505ee0be40138943124206840f081d70d161a3451781b1146207e437f8cf1195628d279ac079026a02ba799c02701f93cc617382dc9e5f379c67c4f078d4e3c1a796cf1914693cae67c8f299bba1b2a793c0270a1e0412792c72b1e4715443a04f2184522d3412b47d78fae00ca78fc69b00493c7605c899a9e1b32944f187a51e1a28d44cd872704fe37843a14d2b9a563c2278dca2d1e3316ac6ce4d2b94521e943d587af146a28cc51687271a553c5e5828d4c9e2b0b9c6ce8f1397e61d0a788c2e71e1f23d447987429dab01dc76a4f0d8a1e1c7a785cacb0c493c2668b8a309e0f28c451685ab1c361bfa782c4a10c293c0e356832f809e20dc1974f019dea0b7a77fc2e719b53bf63808efb9c1a237a77cc6ab0e4e1b2c3a181ff05ce0e5245ac8cd116a32a23f0c21f0fc13bde7728ca8998f0bf46634eef87a23ba2652cca50df21bcc5188a691ddd3bd60ac813303253bce0c4811702d93bc6013818f0a160412777cca50df228bc3798a310dee36d451a4eed96361bfa6dac6ab1b693bae1d98ee98916107a772cc671161329665282ab043609bc0d38ed78cc228ba761c73d05c9329610d82ab16da09bc0d38a2f194a28c44b8894303463b5c51a8a291d8632a445888f511e63b9438d4ee785ce1d0a772c97112860aac5b6821b04de068c6528a311dae28d40e2839505ce0bf45198ee38e4e1d0a761c2ab1d862414770c6ab1d7d3b7e3648ddb9bb622ba76ec6ab1db739646544ed98cc23afa76bc73b0f4a3b3a76ac2f705f602ba652cca514513b3e3c98795090e05a40314ca58556086c13781a714d23b3c51a873b0556086c13781a7145e068c5b680b30dfe239c46f88cd120222d44398ca51da705841724ca5928625c40318ed3194a1e6a769c59f0ba213d4768c4b114553b3e155821b04de069c51786b10556086c13781a7145e29a46da4e1b91be240443988e311ca241470d876a9d9b1b2c765c7431d932d5c4634ec784f20a044e682f707253a2e4738e3b919a1a9471d469b809e3a2c3e646998d32011434d4da9810a36a2762cde90c613b0e37987ab0f5e1e945198a2d146a1c9c67c8bad0d560c8c5178ec1834e09ba75fc8e5116618c275eccf31b393aee02180410d390d5e259857d0ebe30dc1aac53f03da04dc56c804684eb0d5c02e835484db09d436f826c97631be45d84eb98cde0f5437f8d1b09f13ade47b88990ace1d1409485e89d6b0cac759c5bf0edd3ac62c8858f008d3abe2c5858d008d3ab62d485ed08ce13c2755c043008a0c5a754c16b06b13a9e24c86a50cd61b223f7c6630fde1c02752c249048a05040554ea3867a030c1384ea18e721cf45024e9f94961cec4fd4b03861a2c0a74ec4af18792e7e00c8b9e9d370d2c3c94e99801e004c2724e97895e2b1a74ac3510f292e865d0822a95bb0ee456e86231596235a72bc3b91cae188a749ce570c493a464a68062875b150c2a283ad08713a3e09b85469297252c494800a9d1b2ea40dc4e8b91da1f7272bcb230451361e1ea866517b135861d084389a83291c2818a1c97b318bc5ec86229a0b1b5c6c384f097fb003c00984e695271e6c3c883390f7121be1b389850ce60d9c68b89848fdf2dac47340bd809e02f43f188c30fdd21ae439890111be1bfa434c8ed0fba013a3bfc34904ed0d9e1b389810efe25d41318a930afa25c42bb897d00fa152c434895d10de26342d5886b1b3921be4c0879d0d4a3412434c66112e212b439a807100de014401a8911007221bc4c6879d0dde1e543528bfd1a8618bc45888b511ea23344348879099213dc044808f1cad2ff61e6831b00120e9425c85490dda0b6408d486f8cc212b403a806f0b561aac6c1896d1a9e0f446a184250766131c4378bfd1ac123fe3608e8690ef19841dc83fb1652131a3bfc54b00fa25d41b38a9304c615dc4be857d0efe25c2435c4ad00e201bc48288ff11ca24044358877112a132427a85e91a82022406880b301fa25523bfc4ad1302014c02a86c10d4a) (q (ReplayFast.packedGroup 6 0x235646c86d68fcb235436b47e391ae1b5a027c7e5009d1f6e3f1804e80671f6c01947d98fb200ca7bac45f008d2b0e13f8ac29e071aac7814da9810636a27b9c66b15e132e625d8cb8985f006c6174cc1852233025ebc6a517ad3dc639b875e9c3f0b2470f472185921c82793c2c91e4d3d9637c8f649d831be47604ea3855a3a8a5b7c21716dd3dbe333862496f71cdc5bd4aad80362ab20bfc06902fd060e0348182830301a40c0420380d6080a24dc06d09352bbe3728aee9edb1c9c5474f6b8e4e1db27b4c7290d2d364e3d58d929ecf0aec4494afb8f562bea1e3c013078d2d5637b8b549a671a246994c2b802630aa253c075094d0fb600d83ec87cf006c1f343e980360fa21f5c01b07d50f2e00983ca805b005401644a980ea12a2252c0750949128e03a84a28153003c05440ad801e02b2055c00f015502be00780ae841b01cc106421180e60842109c073042506460388190832f01c40cb4029802a00a20ccc071033100ae00a802a832701c40c9478b80361e2a063c017018d032e00b80ca8193005c06441ab803206aa066c017019902c600780b0841f01cc107419580e206520d7c019035d06c600c81b0835b00640d643cd80260f321e4c01307910f3e00983ce834300440d0419d802206720cfc011033d3bd60388ef49e6b003c79a4d61889e358274fcea11d3d0c6e009831a9ecb086c7604f6382fa0a441b74f41828a1674687c0450641229e01381048387070c7a0482b920a36723eac49d083d070e3ea86d903860ce451a882b145a1ebc45387270e5e28cc5158b5d85fa343a453c7d50de228bc0e18339146a1aac191876d120a239445387d50de228bc560c6610c4920ae0e18339146a0c8c3ea86f1145e1aac51488178b563d5c3b947d583860ccc4f18339146a0c8c3ea82790586266c353882b11ca24147b147d5958228c440b81c30666278c19c8a3512e20c8c49087d514661a9c5ae89cd050236547b1c3231c212d7617e87370eba1d7c4498ebb08be066c02347d59462070c19c8a3506460d7c3ea4ac19582205c5ae4f618d4e1db256dcddd0ed920ae4158255017228a2560ca2f158228c453481c3067228d435583231c9e3d82560c817058a2b047788a189583205c16281c312e2248456d8a2d158228cc39b82fd1b261c743af8eaf0c0e079c1ce4ac18cc2070c19c8a350d560c8c3938ac10ed93b861f886c895b7198419c8a350d5612647708ada9b271cdc76a48f396421c0a466c6a704a6232e6c98e108fab1c9c33981b312de1a9c3b68903120e23d446688f311961d043ea84490d91205e40b8f4183860ce451a83231e813d766a6899a9e8328c433986a711db302c70848178f5e28b40e18339146a0dfc3d58a330666278c39388ed0646205c50c867509321a9c6ef876c9e5b1a9c36448178e4e1a241918a29175a2414472882b0e3e0c8c287899b0172096a3eac7410e8604c401987d511de205c7a04ac19582241479686c891db28bc0e18339146a1aac7ae8a31064623b44728f61920a3842476c66311d93d7651781c3067228d419187ab14661aac393876d1eaf2414459c8e511663d127a4c27f15913d163308ca8994b017c36141c3994a286433a81c29e1b2e8c2f64efd82ca0b92460c8cd11813b5e3948ec79e921c0a652c1c31dae32947ac8f44994b3bf41c68f0d194a278c7638a309e1b3bf417e8a3305ee27341c482e71dae070c32f86f11e193bf677e8f569e8f16ac5144efd8f4a1eac3d78a33146a3d1c5168ca513c6070c32f8ed7058a3bf4378871f05ba085c7ae89cc9ebf009c0834f5d8a1e28a44cd8cf91eb702e413f8de696b71b645ad4f598de22d7276bced70385217642e842e903f239440f4f57946219cc0e14f558b6a28aa7a8c21f05bd3d2e47088bd91ea22f2763c2e705ee0e3c4e68ec715553d1e0e186a31e8e3d447a54f5382660e5a7a8c6a31e9a238a7a5cf4b14613d3e37a8cf09e9b1bbc6784f4b91c633c437a8a6895071c9c35a8a829e933c3c4704f4791c6070c3d28f458ce628c2783c6af1df22a0e5418f069e13122c2f641c383863c227a1c16f0bdd3cfe2b382ef0e893c1e3a1874105de15940194ef9865616c43b7408b81160bbc1154ac19dc22322476c8b3195122be35186c88fbb154451541c392de3be451a8a29124225c41628ac11e0e28cc39388af0de228bc3558ca513c6070c50c83d51e7e2394482876b0b7a3ad402787dd11da2054464835f03663d0610186ca9e7f22cc31748af858a2b04457871a9e7b126479e4f019196233444d4ef9958228a416281c314321cec37787930f2a121c351892112e23c1c51989431e7e28bc35d80630e52057c78048af924225c41628ac11e0e28cc51481c314321a2451783d51e7e28d45da88b1115e23d448088f3118a3be279fc3d50e761bbc3c987950d4618bc4578901118a1b242cf83d5093228b46a785c91da12b0651481c314321e943d587af146a28cc516849915823cf66ef8cf89e77233446586c89e7302e413f82571afa13e279bcb5710e93cb647288a71166188c1f88bb49e4312646954f078e6e0bf43ae875f072a0e5c0f3845f027e011a780c39b072e07fc1738ecc9d973b2c3644efd8e7a28ac2d285511d9f399c6ce4d2b8d9231ae72788c895831e94471c6a71469070e65289e3038609e416282c31462) (ReplayFast.packedGroup 6 0x131a856c297051e284a841c4991b32400c2f6856721053a265f18e771d12409a855cdc90e8142a614d817d06e1429e26f90a58742113c1e450a3a0da139a850c7bd02ea2a0284fc3d507f51f5e3e887d6a12342441fd509d895e131a84dc17b025e17a2403c4b30afa138a0c0c8070301426610186d2a12f12644d95095811212ac272509380da3ec2848cbdf10a5423e37886f313d542362588df0a11702cc8135089895a13c24a0c50f1281421e3788942a10b211c44a508382e62ac2840c477094941fe7cb8546a0eb41d429f4fc589760874376417f8bd217940a5817f092e3f1283ec4991b3204ac2f6507b892a1b221ffc01f07fd41e60b28086a0ef41b42a3507582ca151a839c17f100f1f6c40350718bda11242f4506f83521972836c13500f202a21eec01f07ba1002835c093045941a680a8a80891b12341e98400a0cf0ed4201506592ba001400388d68fbb15843ee50639fae40c42f48fbf90d2049c7df5061827e041a82fcbf30edd41760ab85a91501416e2b687d9111141663f58092a0af23ec3e585e8a0071594801505594fa1d0a829c48d0bd93f9e1578fe6a0a3141c4ce504f8dd21952826c8230ff2036240ec81d09c5412e0a685e8a09337dc7a24b738b7a2dca823c47109e140c62d7903086231cd42be875b0ebe12cc1888354a08b1bc432e504387762ac2820c6ab13a940fe04680dca07b152c173875e90bf217c540503b8b56409a7e6c6f31f9940e64108acb201940de04887d70fa2008c0dc5035895a2902819c8691502327c80a83bb099d40c641985e498431cd46104fe39232244c48f850f1fc540be3558a10a05b0ee42674c238e6a160c611502b8a1e3f62814cfb10d91409e25684f4a04b05d41b75023895a1f92810c0910455407e0af8398a03b001c0028018a037007c2015017892e1b22188c311167a2b6422e8547202e139a80cc033111615c21aac7350ebe1d6c1aa85429d1f11fc6b043578e6a15f43af875b03da12cc5fe83571d1e05040238ad90a8e405e03c8f969d1f07b4259857d17fa1cd427184e70a0611741e4804707423a3a80ac5630abe1ef2261c4c30c51404e42c87f6a0232c8c116500f811e2cb463d500d8cfa2bc2805c01f1ad6100457f83dc9c9312647244f2d89323cb2804c97f1561401e5c78b930c5236bc1164da59b4a1c02802c54f2007124c2f25001852e1c0a7ffc20106d93ff6100893c9ff712b47e54ff99796131a5d2c6ab174a36627fbc1450b293fd6582876a9fe71f244854b0f8de62c3a7f8c6b11fdf37c47f6c9030ed53fae24283e69fd308046744fe78de61c727f2c6e904e13f7e3798fde9fb31bc47ec4fe38de61c7415782b5132d3f8637985071fbf0ad438e4fdd816609c27edc5071fa11fae3f587d69fb31a1c38c4fd780da01a42f64fd5967a1d724bcc979000e00144434fd39caa094a7e8c2c70e393f3e0a5812102153f3615a871a9f9737c44814fc995b20ec422e845b0eb53f1e0bf8fc58fb2201a7e1c9d10b42273a7e0ca2d145616845144fbf900a05fa7decfbd053a0a4c4d54fbd93620a5c4e44fbb9f760a2c14b89c49f7726ac14089ac9f731cbc4fd4fb79f6e3ee452185b514713ee62d285ab146d3ede5298a410b42292a7dac479090610927d9c67713613ec624b849115613ebe46e890111ea35945ac8cda9f5b029c18582469f5702e427c4fa982ca04727d3ca530aa2292a7d2c15f03253e8e241847f07613e860b480ca9f3f11e42534f9d89060fb27cdca591f331a9434b4f9782ca046a7cac9f317d227727c9c499003e10022ecc011001e09222eac5d900be17527c8c05b00ae176a7c7c72714093e360b480c69aab1b546aa4f8b878a107a7c4c3c1083d3e1e0b480cc9f0b187c329402d80de00b27c1cf83135a0a144c74f8385360a0c4c94f81800208827bfc99f0172279a7bec4e50286137a7bdc219096e1bb27bcc72b13f53dde05281009d27221c2a888e4929f08644a74e258442005c00c826c9973010c08d4b7b8022003c1264b6f8036006432e44ed89da095a4a8c6611379253e04f894d8492091c4a4c1e90339251e1e484de928b38944fd49438a062506343871e927f0a3c114493d82fa0a6c1b9493b970e0db249cc9fd0aa227ea49bc6671d2524c639e8cb8925b19845da400b9246002a492c9211261240648e890091eb246447a48ef925a23ba472c92711c9237649588dc91b724bc46d48d9923e236246bc91711ad230e48988c2913f245444f489192362242443c925110d24d639b8b6e921b0ccc5bd40639222018a41cc90f107100560068014805b00340164029801a00a2015c00d0055008e03380228043019c010402580ce0092031c90d00c5001e0038062800b0014031400b928a002a498c9430015240649f800a91eb24ec00548ef929e002a472c949001523764a6800a91b7254400548d99282002a46bc9390015230e49a800a913f24dc0054891927a002a443c947001520e6498800a80b30164005405780ae002a00dc01b0015006600c800a802b0054005405b80b6002a00bc017001500ce41c8032809f224402747db91861f6a3ecc8c30fb11fae46e87ea8fa323743e8488191de221a42fc8ef10bd1fa647787e88fcb23943f2487f91ea2202423c90110fd1fee42387fa910b227c442487b913e21ea36bc8db0dad))))) (q (q (q (ReplayFast.packedGroup 6 0xc000871b0e3209e45fc80eb01f6235c1758e56a2bb15842568003000202e40be915f10e231ec8ae5063924e0004001916311de33fc48e89230dd62ff44908561095a418c47b87e50002000c8b188ef0dd62ff449089270ac233fc48e906311ee39dc491803b001e00343958891110e085c8ba917711ae31f448980fd0e2a03fa831c0030002224410b8e0911ad33fe48c86eb17fa2484000800322c623bc493856112460d7c67f87a5125e1c9c3a085ab0e4e158425688f711e223ec73b8be3163e1f2c3dd8d4d1d6a418a67fccff230b45e448b5183895a460673b8ac6a2f7316c4784cff924e1bac5fe89210002000c8b188ef23020b9c48c856112461b9436f822304420b5c169917b125e1e5467f859f058e45fc461517b8ac21c9c2d5874522fe23dc4898be3211645ea67fc9190dd62ff449089230dca1b7c007800d000600fc00087950f26167c7c3848722fe244c07e818519fe175a8c0c9190ac2248c37286df001e003400180012306235c1109181125e0ce43ca87930b3e3e1c243917f12260b1c07e8395030a07d4031518385762dea8c0c9230b5624642b08001044608848bf8913058e45ec066815b066e0e5a8bfc4ad22fb353455f8c7aa2f716ac3938561095a1b7c487800f001a0b1c38e80fd0a1e05bc48f85e91132225c44a8e7717c62d5c58f84c709e23cfc77c83b507a62ac28b1c6e522de458c3d591590ebd458e001800122f2458c46b5179842e246a8b1d163125e248c49386eb17fa24848b78919095a16ac48e8c4d12261b9401d800f001a000c000827b22e6221c8ba917701fa03fc38a875f05ce395a8bbc6e50dd63e1c06681610a8545d637286eb032a05648a88542a2e71cbc8b8cffb17dd45be10d891aa2db38544a5516988fe151a8b3c00f001a061406180fca2c71bac5fe86e50dbe00f401d879d0ebe458c10a821b062e2d54157833f161e3f9c3c9848722ce45a406180e700c645ae0fa839aa2d3003c006826d01fa07e40c28062a2cf0abc01e803b00023e347d2851304da0e6c34681f90419458e372879d0ebe0b9c49189270dd62ff449084ad0dbe00ec00180011232456448e91631236085c16988d70f2a09ec7c391511cae230c05c817d1a9a457c43e4e57801e0034001800101fe03f428782c9123e227c6128e56a2cb2c8c31351638dca1e743af91590dbe1bac00180010b3e16847438795110e0b4c0fd854322c3058c1a9515f850a000c00087fb01ae023c8aec91722b7085c448515980020c3417e8220a2af2444001800101720954417887b1a9a409c258892506ae221a8aac199032217f48a9c15d0f2945460af8194a29f0c4c3af87630dca07ac1224f758dbe1b6412382450eba1d7c05081eb1ee94536160914b814a091a8a4c4f7228f36cc31a5145979e10028a1c3a908ee0fb28a0c313062a011a579c75d0eb60c4c18a8af2a27f219c4388aa10ff609541b180d6a2770c14183913aa27b395436b513b9d62011c89cc45d0eb544de1ab857d0ebe1d6c182830708ba011a89ac4af0a9a31ea899c4ad011e2c9c265513185d608a2897c08909c544b6256808f179a132a895c39f07d944a625887e4a24f16a47d55125817226a2891c8b10c614486378911914b1447e36c86df05c9447683682e49e0719847b7893711460bac57b8aa10c62095c12981531e05446e3648b190e01446635291178cc244565a38624a227080434086d0a2231b9c887d0df0c45397e1938e5f1ed9013633b82011206241c5ab8e45009a1b4a886c6770d4e442e31191099b461ff65c788c68a4f0bb40bb8372809b1d0c176874110ca1124026846508d611a482d8c9f1b4612c43fe88c710fe042c29348658e861d04176844910c9431e2c3875b0ebe07b4863804708b2184c30e8387220f057c0c850c7827a0504863510585521bcc57c826f00ee0d1c063510388860ef2880c6e51da943fe1dc84af21fb349431150fb8ef627f287bc97d000a2392770c351018d0f6633086ab07b2218e772862e87b3198463583d889370aa413743d98e4e1aac87b876b08de3b843b681570cc242cc36488690f7e218c42883d90c462b2c47c87410892178424d43d988de111c1ec85ab093543de3308cf29dc31aac330872721ee1dac48289071ce639147708622a1ef0f544b990f721f3198463550f18f7a43c287bc6ab0cc21c9c364849507e2188c4518acb163e23e43b687410e8643c409887bca1eb376c36550f38572224a878c46f21df055c54050ed834e0acc0ee50eb85d60a4470b4ae59f5a2b92874c0270845439e0038016a1cb063c08350e3801e004c27450e189fe3f9a86fc3b309bd43761168b231cc5436e0368067080625aa2dcc5b90ed5436662d881b0459435e2578524a1ab023c6398ae795ce08aa6e9c6af07a6374a869c7af0c2543463d78fdaa19f1fec43e50cd8f5e3f9a865c1e5041943260c78616988b0a4462250c78f52161c27484e30c3a185c36e847908aa1c6420a84a2a18b10241cf83c8a18712cc2b984e2a027404c80d50c18cee18922e0c7e70b8142fe30b861d08f2128a85ecce717a942ee27f871ca17333145e08d9ca16701b403586d080fb01f485950b7801e004c490858709d101f6038807500fa187285ac8c70d9142ce03880750c35219624d803310c942c64818d9ca15f0b9c1cb45558aaa) (ReplayFast.packedGroup 6 0x9748d988910436246405c918d12521a24343889f123e007c826822ca31b0004001823311de45e446b88910436246407d82eb12021ebc173825d121e0f64781892f122a463419c82c50b9e17341ca820900c546ce0018001225a0ee446c868d0d0e227c49b894aa2df000400180fb046623bc37286df001e003401f850d22de0ad48d98719236a05bc07f8f87019a186c02f816709461e543438a61125d46d68b78001000645e446b823311de0b1c48e82eb0592227c12e820106e6385c41f51b38002000c8bc88d7046623bc8b782c7123a0bac164889f056a246407d825d0f4624bc1939176a2df03ec2868001001e00340838103030e45bc06651b18dd646be27f8e98a35b1a1c494518590f632f212ed18504f20004001823311de03ec36f800f001a09744898aed0a1a041c497871f031e247414789150d1229861ec894a84bb0004001827f230d08ce07d89230dbe1bac00180010f5209745fe8921095a08cc38d871d0cbe143428488c3123e298447a821511ae46ae04791a9877231ba7c0cbb312952986372875f230a093c8ac891d050a0b9c3758bfd1242000c000822318da08842cf8aef14c2221c6c6c5b5125d08ce37280fb0f5209743af82e70dd62ff449089230dbe000c00082790466235c7c089191b1a167c63689130a1a0b2438c889f0cbe24dc114892910423f64565918395e2247a636c4ad18d945de33b82011c9e20fc1b64d8d80021b9407d87a904ba1d7c1198f810442000c6c68aef110d3e06119803d0076086c15783169b1b09e400080030dca03ec3d4825d0ebe08cc46b82e7124608a440d8b1f12324564110891d14c224bc2da8c0e9a2716d4626425d81f61ea449180030002161c2bb8921110e363412e88d90a123f644a58f811a2545763978d969f03004c00680030be63e7420f4d13895a344c8b78f81125e1cbc8244f81923209e437286df0f2a29841918f8122ae0b04489425d81f6161c49089230f5200040018577110e363413c84ad0a961b9436f83b9098e219c5508bdf22ee1c6428685f1118645742da892f0f2a0c8c12e8ac9123145de32f854b124603ec2c38d491241363649180fb0b0e24842a587a90dbe1c74284891f0dbe363438d4d138b6a344c4974d8d895a0ee4263886d1596244632f862681f7248c36f86eb0076004c007800d0006000449380fb0a9645dc47789112306363438e84e50f561d5c490891d16f6235c8d08913233b041c081815b032936368c18923124e0004001917711de244407d854b1b1a24848ce89292352466c48f51a99222152c36f80030002250434388c30e361eac3ab891d16f6468446b519d924e000c0008921122231fc46c850f1186467448d4c7f895a31fa6c6cd8d125e248c4938001000645dc47780fb0a96140c48f89111c5d469e5d18d98a34b197c69351839246363449789270002000c8bb88ef122203ec37591830afa3a642818507110e247c461872f096237cc8aec0030002353463084f111ea24a41e8915ca347004c006803f2103108c8408426a34305f46c28c7ca307249c49084ad04f224442a580030002460c46191a1201e235a8d0c21505762464626891ca33f23d410a8916a33b000c00082170436235c8bf8918a33712b41dc84c723332c9c44b8d98a307248415a82c71232247439691709b1b248c4938001000645dc477891101f6152c37286df0076003c006803f0f3a344c48d82170436235c48c8f8723063634490859522fe17442e9891300c60b1c1a591510f2603fc35d850f1296360c48f4d8da30609e4491891b0436246407d8001000645dc477892712221bac2be8e990a0e221c46184b11b19465e72a8256a307248c48d821b123203ec000800322ee23bc6898f87042e235c3ce892712221b7c38e91831296465c2818507123e230c1ea8f38a32f086c48c80010006085c46b854b0dca00ec007800d007e24842ca917f0ba2174c297891300c603f41a5819505fa0b828c1c001000645dc477879d0dbe1c7438d865f124603ec689891b04363e1c48c89271222152c007800d0d0e247c24c91971242144c8c180fd113205bc2f35197800600042be8507110e230c2588d4d232b319c43a515d8dbe1ba412f87170cb1344e48d8a618dca1b7c3ce8795007a00fc1698d1292231b9436f86eb000600042cf85ab0b4224bc443879d1d0e1e548ae81fb12220d3416c919700c5244674386e50dbe1e743ca81fb0dd6244401e803b007e46541a8806314c2465e2408548a32b1b9436f879d0f2a463c743919383f60d4c8c8c05f0d81463e19c891aa2ef03ec2a5892712461b9436f86eb0076000c01f80010e7e167474c85030a0e247c46191770b3e16ac4978729093219d43a088f911f639143e586c90bde1a8c0be87910f4a24028c6c6e50dbe462e19c87a50f2945de49380fb0a9600ec01f873f0dd6167474c850322ed46268a38c60a30f45bc47a5177a2be247a8b1d0ab1b31457e6cc8e05112d457637286df0dd6000c01f859f0b5624bc3c887950d721aec8ae4e139b32226444b8be316ae384c278515d8872018c831c1630a9103ee8b780fa99ff1a3438f40fb8dd62ff449080010006458c47789271246246467f891d20c64574489915f11ae24848ae89130ac2395c32f80faa2bf00f401d821705820c745bd4e5785d639443a540fb8dbe)) (q (ReplayFast.packedGroup 6 0x48748ed88dd241e03ec009800f241a1e4c36e86f52432252c4918f870e0a238446f8b5717be484449391df1122477419786d5095a1d1449282e709ce14bc16f432f8002000c49186f512964864907870511be167c3b2832f244d48462cf80030002172444384b11a9a318448991d311b1476e3d28f4d123513463c489190e661e84268920f1256476c902c6ef0f25476e90e80011f0e2464268920f1256000c90988d704fe244c90287a1242224547ac8279001a00441a081b10702075a8abcaff07b5134648c8789243a248c0008f870f421ccc2cf800322ae23748ed84ab0dba1e4c19183410686018c2e884bd09a2230c05c922b956a3532268c00f001a48ac3af84d102060df407f522b801e00341bc837501f9455e49187a10e66167c01d803f0dde1e4c191833906820d0c03185d10b9a455c4898fdb240a16541bc875ea3b7000400189190f421ccc90e859f0f121d94009800f24560c8c3c986f52432252c491870511be476c197cbdf06be243c27a84f101760f5c197522b8f421ccc913918f0f2548a632d8928a44f4864551caa30e0148763c4921d123146168c2882ea44b0df430b5223858e2bb290ed21d231e1a12910c6dd0dc61e4290fcc611295487600080030f4e1e843d2892711de237490786730e02238446f8b57154236fc448873b0f361b7490dd1df1c05412e2d6904aa40702ec27a51cf89662ff23c4c789122e03ec00780110496371617b891a85e31f6441a82f08f13000c00089190f12473c906920311ba19cc6e252198006000437a86631295485e8e4875ea42b000c01f8438a41715847014dc5a406000c00088dd05021c144708dc51be1480e1a1800300021bbc3d287950b3e05a40af8923240a230c6a6887d1caa02e400180012406235c13f8256a40f19dc6935205801e003416380fca40703ec00780112415473e0018001239e000c00087890686480c48c86a3240a1e543d288dd0f4223bc3d384ab0daa017c007800d007e248c258888708721524903874102b2058447b8b850e0609e41468b7aa32301748c852058006000437786f511ba252c9078c4695a3239c56f8ad0a407000c00085d3240947fe56f88e714f13b5633691fe8f13246476a83410d76000c01f80610872483431087892406371607d800300021ca44778dc51121480e00180012402252a3c4c0fb09561bb400180010dde1e2490188dc95c748445714dc586723712909c0fb001e0044186824aa41f03ec13c8281241d484607d827904fa483e2ec8916a4170aec1245205910e12c44914ed580c6121c76a892b0f4a1bbc906918f0f293b56031800300021ae44a5803f007a1a7448c8481090e463c902920b1daa483639d891a9dab000c00092010e5223bc76a8890a417000c00087a111de1ca4900520985ee0b72902d2052405481e00180010a9614fc7495205800600048e7c739239d480e25586d501f600ec009800f0006000449184ad0962249444384e70afa15242a588ef0236322c16e828105ee245a8e7d1cf110d480633091ff8d4a2d128fec3232373167c3cd5187816646e207dc001000603ec8c351eb800600042a58577110e12bc26451e98f4230ba5dec6af1779475635785bd0ee5474e007800d031e142c07f412986e204a41b6519f8f3e391a095c447089234da093d15906de04ac09387baa2b304c409687ba81f703ec8e988e1171e47a43124b7b81fa244a07dc24f23aa000c00080fb11ba09e48cf82811202245c8ac8b7aa3c312b449151d58002000c47791d5124e03ec46e8891042e235c10d89190502474c4708b5723c2380a8eac003000223bc39480010006224410d8919042e235c07d88dd050247ac4908003000203ec46e88ef1122085c46b821b12320a048e988e123d247526e9c5bd1ba547ee48784ad0172353412a90f109ed47e60d2820903f947de37286df06721e9c8fac5c90f2947ce35d8062a3e31eb43af51ef893217ba8f6c1a3067609b28f5c003000203ec46e86eb0026003c27385730a96161c44388ef0e061cac64451e98006000407d867311b9479e3de8155150147965518702a3c723d410d8890a33f000c00080fb11ba0a4c143919ea39b1c9c48787691d6e47342f451e18dd6477e00180010a9615845fe8924a3bb000400188ef110e12c43958df0a3b712c42568887124a15f427351d9864e094a623c663188d475e398908ca3ab2d5c5c787410c4613046f851c58cf647128e9c003000203ec8e8c70311b9473e258800aa39b053455851cb8b6a221a8e4c2fd1235471e3938c48a38b0a5c63451c384a624628e0c67b18d146fe0b5816505c146f62e78062a2a745448a98194a37702cc0b780fca373409c49151b78f5e2e52421c85b108540e681c822ca36b00f4006801103ba07840f8820ea367080487a863096ab2d5449751b185921c728c6c80f22f308040da516f8cbe1ebc3d1891d125e4596393904d9ca22a3a12ed0110c4d08ce30c87110c2903ee000800322f2235c07d91b1124245bc461808f046623bc12e89230dbe41348b2912d04560ee440f88d911ee142438c87a30e861c9c4975165a09a0004001823311de45e446b80fb236224848b788c3011e097436f82eb231a240449487af1eb21c6444f85090cee247c11683b922c94136000800322f2235c07d91b1124245bc461808f1246) (q (ReplayFast.packedGroup 6 0x11ec03145c58006000489f88dd12320cbc48e827b18e6237c55082530002000c91e88ef227e2374197891d21aa35442e28925246a221c2d0800a8b8b0cbc48e8919121e0c940018001227e237486a8d5102fa31cc47487cb0bde11a43ed888f064e238459391db18f612bc2e250d58002000c91e88ef12320cbc48e88910e6e0c8c89f88dd18e6237c5ef827b01f6152c92f89211e62435292fc003000248d45fe88870956248c92ac5a11a9948f60018001227e237448c832f123a31cc4708b93245b09ec898520f85d6023c2b0822b1046207c59a88f709921b54624513f92320cbc48e80010006483c47782eb227e09ec70b88f709a23822829c5a920a5483e000800300160cbc48e913f124e246413d80fb0076000c00080b923b6249491a88870962168462684f5125e21f4377879d0e66395412a83230f2a22448f5cfa905c9476e48c80b9065e24740be827b121e023c25680d70fe61fc45938aa117be31f412a902709ee157c2b190f0a27f2464197891d04f6000c00089230172476c3d490e5011e44fc6368bcd0456330c2cf854b104623643fc850901ae05bc30b513f9246476c872808f123202e4197891d04f6473489f91eaa3b7246449180b9065e247413d8003000223bc17591db09fe1424490891f1987023c256912d0456206c4118bdf0ff2330a8edc32f123a000400188ef05d600f401d82230642246449180b904f603ec009800f23b6152c5e6892509ca430c36e86e3110e1cac7328323064e224449782df0f463ea43ca4bcd811e2f3463e51db865e24741758919124602e413d8013001e13a4490808f18da08ac2cf881b10462a843fc825501ae0c9c0b7892f0f46185a8e6c00300020b9c17588ef11221ea47b851cba38e24ba3bbc75d0e6e2242197c91900060004008832f125e246c8e5892b1ece235c8e688ef05fa1eac8ed877721ca3444928888711861cbc257808f21b1351e2578c7d0b6a351a8edc91b0002000c8e688ef05fa1cdc8e5892b0f561d7c2a580111ece235c197892f1232249c916920f1186476c491522d924e0004001922d001540e60479038a45b0bf439b87ab0ebe152c000800300223d9c46b91db1226141c28789212336247a8edc5ab0e6e03ec001800104fe02e492a8925246a221c39784b109ea21d443e8e5504aa21fc91651cd8002000c48d91cb12562464197892f01f61cfc393923d124a476c493925d0a0e248c46180b90b5647345fe84ab0dc612cc27a88871d2621d45f18b5710fe24143a282e7245d4736000800300223d9c46b873f23b6497428388c304fe249c49185ab0a06247c393854b1bca2264482900320622eb48e68cf89bcb02e46f2525d8076004c007803f09ca438c2598598a3b71c9c009800f0006000427f91db09ca430c46184ab110e248c2da925b9be6353292cc68714c1495e06c8cd504ad49562d5917ea49b095c5508894a47b000400180111236472c4958f6711ae0cbc4978919249a2b2c47c87270e82158491e892724a2244a926d1cb12560cbc497924d1226493c48f9253877219d431152518a1a476a927c50f23b6468c8d6c3d92359493648c80010006004448d91cb12563d9c46b923d811e09fc1168003000248f440d524b991a1d0a8e5c91b01f6003c00891cb122e0bdc12551d3835619728e5c919000600048e591d3113d1ad635a8868a4931a9c91ccc711c21484e195825502aa1dba8e9c2812381472e909923909a248e42a5832f125e484c48c8281000600048e9870311be2f7c92485011246230c5fe84ab0966472c6a6524992320cbc497921305021c0c47087271242491e49191fb895a37c28e9d1d3123e000c000924511860a0438188df1542490c4708b9301162c7c4738e450a96243c87189210ad21ef48fd86af1501490e19580b504a947ee33f8727121e1dac7b586c902ae123c24a8ab0a3a7152c001800109a247ec8e9923f8d1629828e9c28100260034001800108460f44005923f23a6490a922c2c30f11490e38192419a3613da8e9c0b30172474c489523f8026003c0018001095612b42708924a3f70a0400180010a1613f438188c31246248446f85690ad62a845ef91fa89a3000c000892709a23a4a91ecaa104ae48ee05c800aa473484c197892f12321c9c1408c8aa46f322438044c3898637c2909c0030002484c47752358026003c919c57d246312cc273522f8b4a1cbc3b7922d8a4a0c8c08482dea44f238490ecb931931486e64c8920906b1f6441a521392320a0453a89190502237c550891b05fa1cdc48c80fb18e2094a908c0010006249428090b6a3371d7c2a585ab2335483e007800d00020b1c0838103030a03328efcdf11052094a8edc2c70f11463e00180010a1a142449188c3123e0ee489650e58006000449284ff216d2dee2b48740969b2d341154789801e00348724777801e003413c827f0502244c495850d21c9134600180010ac2477c2598924865f463c000800309a223bc90e8789123203ec01d91db11ba483c19787a70eee19cc38088e116ae22445bd88871f523a4c39591dd9a960b7a5bdd21d0002000c26888ef12321e248ed88dd241e0cbc3bb87a7124e19cc380889123ba12ac46f8bdf0b3e03ec007800d0a72248c7c382df1a9a0e3c1c48b7aa3bb19cc38088e116ae486a197c0010006134447789190f12) (ReplayFast.packedGroup 6 0x484d809304560bac47787bd246a124c44385a10bd9426e174822b025e47ba82ec32f123a2464000800323ca248c0c0892711ba09ec38188df15422e0c47487cb17be17144898223121e003c00681b3059a426c82e8a8107a6414c8dd84f8a137088c19781b3059a000400188910e76479419184bf1232248c0c0892711ba247413d870311d21f2c4708b930b8a244c07d803d0076003c00687e924d602cc93380fd05d206540ac822b05be426c936c3210b4248d4443526b8002000c48c88dd065e2474934c27b1df61c0a933c91903020cbc48e827b0e0623845c980010006224439d85c5122603ec01d800f001a02cc07e8093032a056411582e705bd4796001800123ca2372571c16f032a05740ac8ae2a4cb0ba40bd87fea3cb2464197891d04f64792931c1810b8a244c197803b001e003400086ef1d324974371879d22a603fc0668f8702ce1e52930c0fb05c92b8e197891d123209ec07d800300022b8c1b7525f8e5e169491ecfcb17d148ee3958c48a4570b7c90ac79d064147ce1a582e4a3d71cc43f251cd8fae008289ec27b1bc1435635c91f29c8720f45ab8c48967709ec8ef4ae385ce0b7c4484aa583f60d6a0c0c0010006002c2e289131232000c00081810a1a4354164889f154a24bc37787a3227a1ccc8d28ae31232171448981810006000428690d50592227c552892f227a390c3d186ef0e3248ec49084ad0026003c0068f8701fe2cec3008f9d083e1a4a8d2c0fb0076000c00083230f2a22442e491ea9c871ccc3d186ef1c861e541918ae29c87000c00085c90e62221a571c50d0f461bbc38c865f0e6600fc72387950d4607ec57189290d723f6403184a3030e390a89ec003000223bc394832f123a0bac91d8921095a48aa552c003000248ec49084ad12320cbc48e827b064e2a9447782530e4e44f2833c2eb04f6385c4824aa5865e247448c83270006000491d8921095a09ec55288870e5e477a59dc6f1234a1c62552c181065e247448c832704f6094c2bb91cd154a20a225ec2eb06d9060648c85c512260cbc48e827b0006000446e84bd0a162cec38288df154206045c1c27b064a183e05d825483030cbc48e891904f648ec4908003000223742e28913097a142c0c0892f16761c144708b9311be2f7c4738859123e12b4111890f001e00345c187cf15020f4c27884f70b6611a4059888708021ce401081b3059a03f4307860704520b9c175875f11dd2e0e197891d123209ec91d89210006000446e85c5122612f42858181125e2cec38288e1172640845c1891ea0430ba48104b838e0a2384593890f0006000465082e705d623bc3de879f0e66419a59dc67f123d1ffe3818b8306dd06062e28913097a142c48f923b1242000c00088dd095a24642ef832f123a09ec48783270e06238446f88eb164e2a845ef87c904aa049c05d87ff1b622cec0c0836e96772464256832f123a09ec38188df17be36c4000800311c22e4c5508b27064e23ac3e4812704aa02ec59d88ef121e0b9c448873715021ef4833c3b51a6e152c3af4db18b7a0f4c2784b3b865e247491689188fff088c1978919123a09ec193923b1242000c00088dd0e06237c55082550166003c2e28913001a12f430780fd059a06cc05d88eb0f922c7c473885911c22c9c285891f0ce64754093890f150221a43e680210f7a04ac83344bda476000c00088dd12320cbc48e827b0ffe1b7437184bd1676088c19780fb007a00ec00180010b9236c4191879511221e7c19082dc9b631714489832f123a246413d8223007a00ec007800d000600046d8879f0e0623bc19088df11d60bac55087c906de2df40b780fe9b6324642e28913065e247413d800f001a000c000870311be23ac55087c904aa02cc07f816f06de0b9c1758d1111dd1ffe001800111ba24642e28913065e247413d800f001a1c0c46f88eb15421f2491e8db10ffe03fa6d8c0030002224439b85c51226061c0b78919065e247413d80fb0076000492f82e706de0c8c193892f1b621e7c2bb85c90a7e184c342847b2429497e2e28913030e2464197891d04f6094c197891d123203ec01d800106460c9c16f892f023a1e7c688523d865e247448c827b0e0623845c98003000244c44774b7d92320cbc48e827b01f6000c00080b3019a058412a8167064e22445be892ea47717144898003000212fc280921111de438c2b988870e5612c4197891d05d648ae48c913f84f62d865b08228a1ab003c0068001020631ce0838aa782b60332447c6890e3d171648c800100060cbc48e827b227e2374639800100060cbc48e891904f644fc46e85c5124e223c2a58aa711221cdc173875f0f3e2cee4978aa38ce60c9c55145c18ede2dfc2e0488f8002000c197891d123209ec89f88dd111e24840478b3b1011223e0018001227e237448c832f123a09ec4478887246a31ce47782eb154f2a9c639488f865e247448c888f064e24bc000800311220c8c2e28927227e2374067822321aa1f6c477872b1892476e5ac8d64a1ab1cec28d800101f600ec8f550b78e622352447c919065e247413d888f124602e4258922a911f000c000859f111e24bc2da800a911f17144938919000600040678223065e24743ed88ef0e5648ec73247db897e00f401d8587216e1e7c3998bfd0ebe1b74910831722aa1e5430c834b069a)))) (q (q (ReplayFast.packedGroup 6 0x237a934c003000237161ea800a86d72f7c13c809301f6003c001800100220dac494926924d63b0444f82971b8949ae914926984f2024c07d803d001a004448e829d122a069c7609267a456075a1b5c27901f6003c008836b24c724741498249122d0dae37e84bf04f203ec0078003000200441b588c30532371648b8dc504850dae3c4850b06d549862408438a45707cc1075229a432024a90fc729151d4866199891aa42b0d3c1a88062a3cb064430d51c392460f542569148a2db07dc0d64fff81ce031a788c6e10c620b7478888b09daf07e40d64cd184020bac7664c258f4a46d2575cb5710792b8e0d682769233024c1a4891a908b13443a0470f96da246a2e2ce8b0dfd0dae490891f001e003449185170a2212b41ea818f19a213da197c6a50d95024e48c800300020dac46e8ae30e06237c550825301f6024c173800100062464197891d11220c9c497873b18e1024e001800106d623740498917112245b44778ae31dad0dae2e28ae30126245c197891d123203ec007800300020044124824b057e0b04387871505ce227c461820106d60c8c1938fff112224bc493916d0e7605f4477879506e613442cf884486d7000c000800b065e247400180010126245c07d800f0022092415f889f04020b04461824b05ce17145718919017209544168d91101e20fc1b5817d124e142448f8c2515d546f605c9026993b05bc64e51a5920a02e472e516d81f6003c0088dff8606092a382c5cd00c51716049891701f6003c0018001002222442e2824b05ce0c0c47784d11bfe171404989170002000c197891d01f6003c008824b124e0b9c1248ae311ee23f45c287c90e0624ac15f82c1113e3ff446145c5865e247448c85c5064e24bc00080030e0a1e7c477800300023ffc46e8ae30e0623845ab8093122e03ec00780111dfe092a382c003000217147ff88dd12320cbc48e8891064e24bc39d8ae30126245c07d8013001e00448d286dd2432248c12584e50606248438288ef22a712b4470909b8e5237c27ffc00100062464197891d11220c9c497873b0dde1e8c8d245c595c617126dfc5cd23792b8e049891701f609e42ec45c58126245c197891d01f6003c00180010022470c6c88e55107e23ac381892b0492092c15f82e71ffe227a249c557091b1cac3a24181895e155c2644093924606044938093125e0cbc48e8919064e09ec1298d91120a1cb45f740939246060449385c51226088c197891d001e0034001800111221cec04986ef091a124c416882f1c8a21ec6df892115c612b41a5834d00c6033407f80fd0a1e0b2438a8717123e227c0d58c2521361e442cf848318c248a284dc6a320bb080477ec4990da136fe04985c51226141c9314ae39b7e0cbc11181810002000c4488093091a1714489800f001a3bf407f8ae301f93bf66df80010006224439d816124c12b8e377873b0e2a2b8c3ca4dbf892620bc43d832f0446060400080031122024c24686ef0e76248c2e28913001e003406680ff01fa141c28787151242247c7a68795095a43542cf921e89270cbc11181810002000c4488093091a003c2e28913001a124c07e80ff0a1e0b2444f8c25123e141c38a8919123a248c13d8dbf16fb248425686ef0e76000c0008f4d0f2a1a8c2cf8ae321aa45b2571c73b01f63bf2249c0930dde000400188910e76088c197803d007603347c3816716fa48543ca448d8dde1cec07d803d007606540ae81592456454a049c0010006224439d89191246060449385c512260cbc48e827b044603ec01e803b001e003446e870311be23a44758aa10f961f24049848d0646124c49290e30a962b8c07f816f032a05642f4926d05bd2b8e04980010006124c49290e311221cec197891d11ba246413d870311be2a8447587c9091a0c8c111803d00763e1c5be83210eae1e5436e8e9889270004001832f123a237448c827b0e06237c5508257124612b4000800311221cec197891d0302249c46e891904f61c0c46f8aa111d61f24049848d170623a43e58bdf0b8a244c487800f001a02cc07f849302de3ab483485e8891b24640c085c512260cbc48e827b0076003c006825501662b8c07f40939232248c0c089270006000446e832f123a09ec38188e90f96237c5ef85c51226088c0498921091a06cc166905d065e247448c827b12460604493870311c22e4c81088df15422e0c47487cb164e00040018891121e2a0480a87bd0256094c12b84930bc94176256800f001a16a475691bb204d123648a832f123a246413d80030002237438188df1542123412947e986960b72246c18101261444197891d123209ec49189270006000446e8703124212b446f88e90f962f7c448873b0646123424984f107a21fa44a580030002237438188e715be19a455447e9924e004c0068003007e000437a868b0842122c2f2854d110e1fa42e985d121aa018c0d2865a8fd31bd43cd86b90949124e191870311ce2b7c39d80fb000600042cf85a109de221c24989290dea1e6c86a8639822e0b92249c6390c6a1a8c90c879a891b0cbc48e92691231024e48c832f123a248c0c089270006000446e827b0e06237c5508b830b8a244c282891f23ca417438188e90f96239c42c88e11726243c04987cf1502008433c848c812712fc3f4849302f60d8c049822a89271fa425f890f0006) (ReplayFast.packedGroup 6 0x3ec44c889517c62c7c27a91cb01660c8c1384d8d800600041b588c31246024c37985d911ae090c38e871b09fe140c493891f02fa16ac24c85ed1132225c6c68b570daa12c45478887246a23ba5e9c00300021c141b588c31246024c37985d911ae247412187db124e05f43ff88ef0f3a48d438e871b110e140c25885a1123e363444c8bd29b1b197c0018001101a2f8c63089291c52358c44f47ff924e1cfc17584d124ba140c48f8cdb02fa23ec3e591ee8fb713fc3d1871c8e0b000c00088dd0bb2235c48e82430e0623845ab92690006000446e85d90486248c38188df17be2c7c3ff91c9012603ec009800f246a161c44384e709621b74382827101663e3427a87db1b191c160008003246a221c0498323239624bc1a887db069e1c128e5c72f0b6a1dba3ffc003000223748e488c30bb2235c48e8243012603ec009800f124e05f49398923239623bc91a88870b4235442a584e70dba1b8c13883230ffe0b9c448875f06921eda8e5c2430e0623845ab809301f60bac3ff832304e21bdc26891caa4e7249c00180010bb248ee91d800aa4db090c04980fb0e0e29bc33d89291d82245291dc0b30002000c46b891d04861c0c47088df16ae2f7c93651c98002000c2ec88d7123a024c007800d239224a437c923b0a02249c4918c1511c2237c5ab8bdf248e03f4059926da4ce221c935d23524d3487c47752678962168427a5247812603ec01d80e7032a0574138523b8002000c2ec88d7097e2474121803b001e0034083810321c6056c2a581950e0648442b988e111de221c5ab923aa393000400185d911ae12fc48e803b001e003453788e116ae4724083810321c6056c2a58195242215cc922c8ef2476221a8e4c2430a0a247c4918ee987aa1fba121c003000209e41218925239223742ec88d71dd20a4c48e4ee98006000412189252392237413c85d911ae0a6448992471296198c53788e715be18d4774850524d2247a774c0030002090c49291c911ba491c4a5866314de239c56f82790bb2235c14b8915001a0a64489863507a223a43e59245124e004c007810721c605bc491854b07aa17bc77488d8a48f09e40018001048624948e488dd0bb2235c14b8915012603ec9148ec0a48b140492251c984f2024c00180010bb2235c1b588c3052a0a4448a89011c52252c8cd90e12387466c33089230002000c04986f3124e3f8c281891f07aa470c4779235110e12c42d09147a28e13c28e1c3d5124e024c1ec84d1125e384c19f9182a337000c00087ab0f4a23bc1ec892e9fc7024c7f387ab24b90dae049803b001e00347f08507020e040c871815b0c1649743d581948487090c47b8be319ce2e141b5892b1fc6466c04986f304f2000c0009279248e24bc48a926d1c521a344a591c3123d466e91492669fc700040018279048623dc5c2836b1256176446b8ce711860a541488915120238a48cd926b1295090e13c80030002090c49585d911ae3f8c45891c9125e49cc461829524e949ce8e4892f1fc622c443a82431256024c93c921924cf000400182790bb2235c049803b001e003448e828f122a49cc93352798002000c13c85d911ae024c37980fb04e202cc491903b124e494448e828f24eb245471492719e8a252a8e4c001000609e4121892b0bb2235c04986f3239224741478291122a244c714894b24e249b48e1868d11b149c6049803b001e00341a8926704ce03f49388102a4cf00f4006801124cd470e332809301f609c405991c2a4c70f548a451c99fc621d413c82431256024c37980fb067e1e9413880b32336494449391c91245466e04986f304f203ec19f826f04e21e9400080030bb2235c4618295122a49b40e2839b02b6031a876c4850d093f8e000800304f2090c49585d911ae024c37980fb233624bc9318901067e1e941388fe311860a5448a90ed16b649d40b487949fc7024c13c80030002498c48087a5171e093c06792790cbe2bc47f150d5a1aa3b5a93cc0930de649de3d2871aa4eb024c379827901f6000c000926312020cfc13787a521da2d6c0d187950f26121c03152638002000c13c85d911ae024c379828f122a43b4931524f8ac234da8cdc001000609e4121892b0bb2235c049803b001e0034008919b249e24741478291122a244c87681dd24e7099c07e810302ba49c62868194a49f48a48cdc001000609e4121892b0bb2235c049824f24e2227c14782951202244c92889271246224492788ef0f560bf439b919b1fc5493e5c7924f201a247a938c093048624ac379827901f6000c0008ec121da252c8da83d911de49be3d5871aa4db09e404986f324c7309438d524784f203ec04986f304e202cc00080030bb2235c14782951202244c9288927124640ec49787a52393460c81351878cbe2bc28c1c0030002167c2d087950e72221a2ecc0fb0bb143b65c7865f0d1a460a714c093001a00445aac68921d9090e1b5824311c10dae13c8093001a0044537892906d624540d38e2903b90dae33d86fe848709e407d800f0022498c1b5892711be2f7c4738adf04f2024c07d800f0006000400891c90486235c14b8915248e486436a800300022d5484d88ee96ab000c00080fb01263b044a5926d230e248c2cf85ab16a949b604980fb04e21bdc935cf45125d4726001800124d64724477526b85ce15843a5436b86d6)) (q (ReplayFast.packedGroup 6 0x237453788e70dee24bc1b5cadf1e89018e382809301f6000c000836b0bb21c3c497833f04e209bc390891b11ba49b447088df16ae2f7c5308063241a1e4c3ca816921a9018e049833f0486004c0068003007e00043d3884500c6252c0d687ef00c20f446124063924e024c009800d007e06a4031879b0c9e1ae4612c4a50841018e05980030002018a530c70501261c3c497833f000600041b585d90e42246c46e926d11be2f7c4708b5701f609c4059826f14c21e9c348892703521914422879b00c705a403185d11246499c44348458e4a2112530c70501261c3c497833f000600041b585d90e42246c46e926d11c22d5c04980fb067e09bc01e8691035219141068793072a1c94773491b8006000404980fb067e09bc3d292770d0e06b40fc8f4d11211c8607d80930e0a1c3c497833f04e20dac000891b12561a34612872116b647ba48dc003000203ec38280930e1e24bc19f8ec112961984745926c8e1f17641b582430006000448d8a6111ba1c0c4738adf247e1c3a530c003000238a4530491b8bb21c9c1b58705012603ec01e800300020f64494891b125646b44a1892111220ccc5b6826f016606a41068fff0f5e249c2b08741124623dc5becbe32075246e0018001113e1e2612191c08bb3000c00085d911dd1c3e049800d0006000400881dd034e49c22ecc7050126486448d80fb198d0dae48f85d912422df432f800300020dac46e824322dd1766382809301f61764059922904e11766382870f0f12249c0499167000600041b588dd1246176446b824316fa197c38388e90f96237c5ef88e117262d5c48f80fb202224bc19f826f24ce371444347898a021e226e2c093067e000c00088dd123e40cc6e2891aa067024c2cf85d11d72018c0d48928a023033c25f8243121e000c0008bd3110e48d447787272022438c28089270b563cfc80187d90fda41aa808c001000648d44778fe38e4e152c3a0470f800600041b588dd1246090c5be865f0e0e237c5ef88e116ae1c1404980fb23361c3c05980c71f1a099c0b0891b121a23bc6e2892f17a61c9c44391cf0e7a152c8ee4dc58e761e6c322868e97a712c4819470f8e0a1c3c049436b96fa247c38282430126000c0008bd31b8a24941b58fe30e2240448cd870f012600f400080c704ce01740ad820d0735466e04980fb000209bc1399187867a031a808c003000238a48e1894a9b8b249c00080030cbe0ee46e2889f23c240344558b35098e152c2a68561110e23bc39a87ab242d37161dc89270002000c714894b0932188c1dc8001000622ac42d8dc507f52f4e00080030bb2235c48f809324a21ebc46190e11242023c80880930f5e43848c3892096fb247c5be8bd31255463e2b08d3a97a70004001870524de23bc049918f11222db4199803d17a624a407d826f035208347ff87a5125e1c9c3d784d11a753ffe00087230736056c7ff518f80060004714894b17a7466c38d4b7d923e090c33c8c688e0b1c148c7891e8e0b2474001800116fa23745e991b5113e090c339870711ce391456f927311be2f7c3828921012603ec923892f124612b493c83d109ee40dc059892904e20f8c90a5247923a000c0008b7d11ba2f4c8da889f048619cc38388e71c8a49e4923800aa4f308043398013001a108493ac48b0da5491e3828921095a000c0008b7d11ba24745e991b5113e090c339870711ce391456f927311be2f7c04980fb07a224b427b892901660f8c1389247123549ce0498013001a000c00086f70df224bc491894b0d5624b41ea911307a22364934c48b0841485690a8092a48f024c1a3834500c5463e001800116fa23743828921048631da8b7c70722cb4724470503784861fba819c5b509e93e060be80d69b7f0eec487808f206d2f4e121800300022df446e865f18d12df63828921123a090c049800300021bcc2ec88d716fa249c5e988ef0f521c7438d850d0a12197c461891f1246023c1dc84ad0996219c4368af7101e358c48a8e291f012f4e5be89270002000c2ec88d7123a2f4c4978dbf22de46d48b28677113d36fe121891d0e0a24845be892717a624bc00080030bb2235c175918f0002000c2ec88d70e46197c8b24bd381261bcc3d1891b012603ec1a4873b19e209bc3ca81f91b7d2df600080030bb2235c3828921123a177c5e9892f248e244c819850f1246247c1dc8b7d11de0bac2b08d371cee23dc3a54b7d81261bcc3ce871b0cbe246c3ce809306922df2923cbd3125e000400185d911ae024c37987051242247412180fb019e2464138920f11de1e74923525d8a261c72923c73323df3e343ca4bd38bbe024c37987051242003c006892317a6244c819850f248e247c07e8675016640ec43a91c9971e2bc2819c03b001e00348ce4bd3924616ac3828921000600042ec88d7123a090c047817d2342158c5e985ed2066035c867903aa06702dc8494d8d8d0e10825e9c7051242248c2d580010006176446b891d2342158c0be808f01261bcc12180fb121e226444a8e770fea2c7c06b80b3016e09c41918bbd20651c1648e870517a624bc6c691ef2392249a8f7c0930de6000400185d911ae12fc87284ff11de45bc38f51c98006000448e870517a624bc6c6836b1186248c04986f30bbe05f42d587b5246a221c8e485e90bda152c24c90e30a0623628e4c4b10126) (q (ReplayFast.packedGroup 6 0x23c390400d8f5e4382001c4c31671000600080030126018c00689130562227c15a878911b9003600689170002000c031809304860aa446e82a50e09003600080030662003449482430e1e20dc477800f101a2e148e880010006249471490e5113e19dc6b188d90a061a1c8d1401182c2031a007c8990002000c19889250e1e20dc4779235110e018c00782e711221cdc00890e51246249c2d0817d0bd2152c87187150ebd00460008003019e0cc4492883711de1cdc47b923506be088c049800d12521be403180fb007a00ec01f82d1034e004434e875d0f6e0d245d7827702c20472008c03d007e0044684400f920a23dc41f800100060cc449280cf0e1e20dc4779235110e0d7c111800d1252018c01e8013001e00fc34e890f11ba0b4448a89270022139c37189230eb61e7c49789198b6a367248ac093001a24a40d3883f0002000c198892506be088c37c80fb1ec60c8c91d8276921f000c0008e2921ca227c7fe8926906f0bac41b88f719b520de5c2800d1252090c001800114ea24ac714889f0fff19dc727470f8486000c000806301262404157870f11b91c861dc8b3120190cc60478243066208b42ecc82109a32b2c86043318486245491380030002024c03182b311ba090c381400d80c6090c04980030002003415982b1054a237446188d714de23845c983312435123625885a109e10cc6001800100160004001848d110e018c049800d0562230c390891d0662249c0be82b311ba29bc47487cb11be2f7c93385a1016e35442f685532125123600180010126018c00682b311ba29bc4708b57054a235c390926b12390cc600180010126018c00682b311ba29bc4708b57054a235c390891d04860044871892309fa1762008c0030002152c2b9858724890036390891d00c6024c00180010022003415482b511ae230c6df89250966221c198892709fe439487188ef0a961cac62483ffa1d623da198c001000600446df89250966221c44f80630126003415a88c30956248c3338721123a090c0be85a10662318446c84d1113220348bc43318002000c44f8875171e3dba006c0030002003419888c2801b003449380030002237453788e7101e23845ab8b8f00221c8448e806301260a9c53088d7124a4844259850111de3ffc4434331801a249c001800111ba248c31680cf206e0f441ea88d91b8a13f46128920801b004425580030002227c333892311ba29bc4738adf11be2f7c58388e90ff2203c4708b8f0e422474121800d0b4216b444384b312422984461817d206e13bc773400d802212ac0018001113e199c49188dd14de239c56f88df17be2c1c47487cb0e42004c007800d09e2318427a83d111b202cc19889250966221c1ff89130a0a438c20f80ff0a96122c7a143ff8006000446e891d121e354405b85530a9e2ac2198c0030002237453788df17be248c00884ab18c2236427883d10bbe23a43e588e7101e23845c78721123a004c00684bf14c2230c28a817d1e12107a008c0030002227c49180110662237453788e710b23ba44708b8f14c2230c1ff88d9097e123428a862d0026003481b83d112350cc64918011095a123449380030002227c390891d00c6090c04986f305520ad446b88c3011e05f459c87f310ea225c60f88d9066213442b085ab11de24bc48c879d230513460318013001a13c42f683d10916107c38b84208663248c00180010126018c15a88c300220aa446b808f048612344938721123a05f444f8b390fe6035c33388b1195e4682008c48d124e248c00180010e42247403180930026003c4928011056a230c2738e9902fa152c281891f07aa0cc44779235110e12c42d08d5909e10cc600180010126018c15a88c305521ffc46b40118002000c492848d124e248c390891d00c6090c04988dd14de238446f88e911d62e4c5ef87cb0f922ff4443923511de0044153913111ad0046001800111ba247403182430126093c07d890f001e004446182d102fa13442f7824b1aa211a417385ab0b5a0dbc41b833097fb000c00088dd124e2474009800f0962168463088d91d3214144618ce31aa11236390891d00c6000c0008bfd110e36fc49291af11ba29bc4708b57091a235c16892110a0223bc7ffd0e30e56152c624448d8006000407d8013001e004412584e705ce152c2c3848d11dd36fe0018001113e36fc774c66700c6090c04980030002202c40788e70e0e24ac15482b511ae48744614dbf8006000444f86670e422474121917894c3000c000889f0cce018c1218093056a0a9c46e88d714de29844704bfd8006000444f866700c6090c0498bfd1242309415a82a711ba235c53788e111ce2e3c59c880f1cc62bc46df4c258006000444f86670e42247403182430126309415488dd14de46344734ee781ae023448790430c513716009800d1235309600180011186248c44f872100c6090c46b82d1011e2ce442a83ff11b2142461243ff8cce0f541dc83fe984b090c390891d0006000444f88d71186023c59c88c700c60b44333862d040249d401d8013001a000c213841f0e260fb47ce805f23c92ff62b98bfc94c3398c5788dbf167113462ef84d092371a44211484586461e523f7c4af1be11c86001800100c6024c15788dd04861c3e1558705a382227a2eccee9123d018e00180010126018c37c894b0de6) (ReplayFast.packedGroup 6 0x1a7a488c0011679243e0008ab6808f0004023483780ea01c469c4771828a04e4170423984fa3c0a0a5c0010032006c36f86e9106e19644a589110472140c46e8663029600545308a6f11c22e3c6af842108b2243a11cc0010032006c36f86e9106e19644a589110ee21b9446c82390ebe31a446e850709fe1eac3ce800b1186239448088db07aa12640be85ab125a2e2c2f64c698002006400d86df0dd220dc32c894b11b219942e2423980021bac3b8814b161a139c46c801900361b7c37488370cb2252c4888141047202a4283800b11ba2c6e5eb8927963629ba41bc9110ee2052c37286eb124e140c2838711161a1d7c2738141106d2c3622e83c8924f237432f8d16922300043b8814b0dca1bac00d801509c6137c1d9845d07922444493875f121e109432f8b0d184b237460fcc1319892c360008057002e00543d587a90e260654082915b01512446000814b0dd61dc426f845d07920ecc27186e500360054051814111861d7c48784250cbe24444568acb0f92239c37f88dd0f561e743d4868d1202236c472889f04022c34854490f8002016c25287a90bfe243c46e4baf8962168401e4b398d4a3852583ccb51b85243e00086eb00161dc40a586e500b6243c2588b06921f243c3b8814b0dfe2ce44704b518e5e16d43b54b3980021b94375805b1be21cc4583c8870a7e114c21c4abd8a0a02a2530c77102961b943af892783da1bac34e8ebb078a137c2738505106f08e405447718afa221c398800b09621dc446e890f18bd1dc60a587530afa1b7c3b888d9110e002c25887310a061c643469207113d1dc62c388e50afa221c2a58675001612c42d0800109321b7c37480190036179444c889b17c639146308a610d91052e0058001106e237448787710b0e239437f88e90f96237c5ef805b0b1e12942be88870a96005c00d8015107216849338d990bd2179446c816f0296249c45788c302f23ec2457c50501fd20de00580010ee2164402b85871266163c45781951202239402d84a50afa221c2a586e5002e006c00a85a1106e23644938503084a1a3444f820101fe230c0be829b0bd222843e4837321520b9c586875d0f3a236a457c0010dca1eac7ea483780021dc42be88870b0e23942d084b10a961b7c3748019003612646cc889911362f8c7228c611296196432e865f115d1dc637286df0dd21d6c3b08baf12022af44438b390f3a1ea446d88e5106e2c3439785a50ee2002c482890909622f8c3e58b0711b22d442784b0780021bac499850309c6137c0a083c5160e011a5a8c0010dbe1ba400c8017003600541ea8499129617b432c816f02fa1c44389810511852ce646e86e50ec21d6c5d78901121e1bfc4708b8f0dd62ce427383b31989243e00086df0dd2006400d865f0cd2243a59cc239183e235c5c988e118292af600086e50eb61d845d789010dbe1ba402b8b390b3e2af426187a90bf6236c46e90c3106e2c3460f8b510ee52af600080570dca1d8459c875b175e240436f86eb0dd224cc5fe879d0f0223745b7894b0cd21bfc4708b93183e139c6128abd22820c54227907e984b000437286eb060a0b5c1838547089e011a55ec8dd129619a437f88e117260b9c4808abd11ad307e17380890472235c149822a97fb00047c84baf80020c341bd838905fa389259cc6e50dd6150c5778b31826e046a586c32723c52c1e182889094c3252c351865c8eef1ddc44849278286165426e84d9083d20de0008836921f19644a547778eee1e8446d87ab11ba0c34489890e922b2e14539490f842e1cdc924477780020c3402c890f122a0adc10681e70eed2456487830d122a249c372875d03ce24be22f869c924f00042a5801b00b200544998245048e078c0a1820d156e3ac402381cd110e24940558c2b08ae12bc7ba84210e36236446e867f077238fa48ac001121e0c3402c87630ebe453c3728733041a091446d81cd16b6245446e490f80020c3402b8019002e0164493890f0ebe1b9436c8b0d1241243e000892f061a015c00c80171266243c1ce8b07042a09cc1238f7514c12c1e000830d121e0e742a5892f124e015c00c8059002a23d4490875d08be1a740f581d7048a093444f86df0112298407880a5172a249446e800b0516323a530c1930b0e02aa487c001061a249c02b805905760a8c46e8921121d24be0008927061a015c02c892b073a0aec15188dd12422f0c487c90f0eb92486399892092570c341be813f02761d7c494c6e5048d249e1868395073209e415d82b705720a8c46e889f11ea1a044938133126a2242493c00111860c3402b805900b6064c493891511b61ccc5e185f70d0a1e5437a86c0924f3444443875d0e66236c00587010d4e16d405c8e1a924704ec1cc49218e6e0d7248fc13f0325247609c811c92370a04650491788d243ba48ac6730d32244c63480010e5a1a9c3b683230032005c13c826d11ea0c9c14088911202235c10b82fd0e6e48e2489c6731815243e8ad80010eb2117c499890f008e07ac339824504f231a2487c7510eb204e41718890906f1a8c3558b6f12951e26123824b057e0672387c5bf06521dca382c5ab0bc9130e3cf8cdc88df13dc23784f4866313d464e80d684870aac1998f6481f70cfc049c2ab04d9018e05c80d6807f14247ec403d87aa19948c4403b9806132a009c4ad001f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x453c4ba4bed81321462427c84f09bd2a5e029805100aa15842ab897d0b9225e24a1c5571c05132e2658d228c672b7c4838cf8899718cc03a807300de00e4265865f0cc219d433b898112da2564287850312ea25544b89229084208bc326808f03be0afc4ae484f87ee139a265c9750996257431983670dd21b8401b80390d3a0fdc3c482e719a6189456588f919b61f4e665898889971894319836700721f4c4278971099625b4287897512aa023c11744cb80720d9c31987d3109e25c44558b350dc200dc1dc84cb12aa14344ba897d1a6e15844c48cd30d3a332a265c03906ce18cc3e9884f12e20ee44558b35011e3764265484f8dce140c90d84e68fa70fdc319c3670dce1b6c03a807300de014c028803700aa00e4319897109be138c1d2808907921f4c6ba86871286027c212827920ca06843268d0903b6256433b8bed0c491f4e4c0866100721b9c1b3863312e2137c1d283c907661f4c36d8d890d4a213c4c687a50f3a25a44c487290c462b2c5c788f9118e2a3c6d1895d17022562427c6a50cc200e437383670c6625c426f83a507921f4c03a806f244e0f646ce8989120a241c3d58ce71c8a25a44278da307a22a5a91dc17d1acd18ce3e9863312da19d41dc8623159623e491d897d242a1a9c4c6879d2416262291dc7d30c6625b433a83b90c46228c58f836700ea01c430a87a30b3e36744c652398f521e8c4c4923587b22632319c039097e48a403a806f084e107c32f868d0c7a0f444ac898118ce22c43528632a4530e941e65227a2d225d290ec1190a8d18ce3368632a4333a9c2b0920d9c0a231a3e9c3670dc200dc01c920d0fa6262290ac49924294836906898d0d4e01f44be86db0e32197c1b386e700720f644c0861f1fb20f244b684df093225c490ac6c90ffa2bc2908c7cb1b314836908807d12fa1b6c38e82790e3248344ae82bb057e0b044b4895912aa08040be92190d0e26043529214a433256432f86e9006e25b400f8ce911921e243fa808901b94836908920d13121b6c38e82790e32197c90c521b874a0f2290cc9650c4a485e4568825190a44c44b44c8580e601c46425211a41a262436d871d0e321b84032805300a200dc01a805524221e4c351863b130248548328321192a0b144b0823912b148564c082bb057e25a44ac8da31bb6366a908c98900fa25f436d871d06ce1b9c01b803506460dd44b48321057e0b0411e895912aa138c100897121521584702883ca41b0d9c37091ef806e479601c87d29c2b19ac70a51e38c4647865c78874a3bb0e9458651d19be2473e4148ac8a3870e6c19c831ea36b0f546824d09806e21bc6ba86e105ce00e48da8d09131146d637486e105ce014c02880550e520bac4b4896505ba0b8c08c8323067225e44c68975235f12c47e591caa35b03fc27180810199468e25986eca31301c403780512335460e039806f034e0ac40ef4db197be2c7c6d886af22df1b543b5514fa2de453a8b3c0651561453e8c180b3195626048a791670e05453e038806f229d460e8c18971162625b48c48c82a337041c08280770199462625688df17be13d44379168a3072c4c4b69189162625b48b4919b09ea12ac33c91828cb71b6c32d519b962625b443d88e9190546363a29159156146262a582630ae625f42d58b9ca3071bfc43788e1171e443a8bcc6f90dd92c4e589916f8cbe1bfc8b3c8df163e21bc8b48d9c962732ac4379169130201d40378039084a109c1e8839f07660f348b3870311c2237c5c78b93163e2f7c27884f90daa02cc3b7832322de25547d589610df22c4c13b81a712b219ec314516f80e201bc029805100aa03fc04480a5045a41928b4c07500e2167c2d5861512f9459e038806f04f230744aa8105020e01dc499514f84f2041460e89549957453c65586ff229f18b403a806f00aa197c337913712d9450e25b9141896a24ca89dc0a509c544de212912b084d43be1ec8988a1d70ccc875813505b543ae1518246a1cf0acc38d50e5860636da3b3c7670b85438e6548a04a1c309cc8b68270878f050c1e38009015541fe1248245028241fa86ac217048a431e17f8301008d41fe0f68046a0d716ac3b584f108e20f6a821c21f11e940de3448b24a0670afc1608028a03b0bec0888146a023144c0148420994b07ec652835c9aaf08046ab8b190d95403622f8145008d3ffe10b914a9fab04cc08e47df8a7e150439e81590266046a091c87f0e5e148c86b876f08da054409187de9f6339cc3144f9187c219627bac3430f293d0e3d087330d760d043c94f098f4a3d62781c961000a001c47a4ee98df2194c773c3e100353ac653a8ae919893abe04f80a702393a962599169186d3a660488dbf17961eea714c0811f1938964aa8007000a230a70dc27b04a5371624b855f0e0936fe0bd85630bd1358e37586dd04de09cc0b380c69aa3109c8a184229a7305040544ce3939600f44e74cdd8f2a3e3413b4cb5806e00e434e4af380a6014402a84ab096613c42d08978800300045794caf800244da650c00122752b960008ae4993b00048a04c8f8002439a634c001218d0d560008354984300046104b8b80024072188c00106210166000805880af000402b40178002005a02dc00100b5006600080188037000400d4b6f80022dba59ec0011d612ade0008eae94c30004752469f8002) (ReplayFast.packedGroup 6 0x25b464188df16e60ed40328cc91a3f15ac55847c3996a26242378a970a1a2614285896d0ece263464188df17be2c7c4ba87270f8634263b7815309e933263b3898d152e25d466485bd0b7e1d9c4c6846f0a1a2614285896d12ea0ed465a89890e4e019464188e116ae4632664ccb5131211bc54b850b12da25d43b3898d0a1a26141da872700ca320c6e988e111be2d5c58f8bdf0e8a1dbc27a915902a62ac2589cc8710e92a5e54b89690ece263403e87af19910ed665a89890ece263439385690e8223dc73b8975152e25a43b3898d08de32d44c484ad076a25b42858b1300fa1ebc4c24ac7895a38fa54bccb513121d9c4c6872708de3424285897512da12b454b88e116ae32ac59383b5158d32ae1768c078ad61d12563ca9712ea12b43b3898d196a262439388df16e62b1c8b34a9788de3424285896d1956261454b8c070dfd0ed62b483b5098d34263b3898d19563326684898499571d9c4c6846f196a262425f84cb00ea01c4028805506ce143430a859f19560b0468f8cc906460c9c4b08965042a177439e86ed1a8714e41724d1f8de64622563c767131a0ca465a89890e4e33244c287c30ede24145f18b85158d3326038846f0a1a01bc65a8989097e1d9c4c6836700ea18542cf8cab0582041405987270ede24145f1902712e932ae393805300a201548328c59056a25848338be898b301c40378035020e041403b80ae98970ad438f4ac7952e26044ba8767131a11bc2568cab18c238aa54bc46f0e061bfc6b2829d0cbe25848c189588f871d9c4c685bf12e91d9e3b38cb5131211bc3d1898500e21f0c2a58075152e18542858d1e950b238441bcb8f19f51f9e0d6826c8f871d9c2378975095a1e8c4c287a712d232d44c4883707662a143e189810cd21f9a3e1c7c312c22b1c4ac91830d16354a563c6810f2d2a1623787670f46261465a89890a16312a41bc7670f4626143d3896908de12b469b8e3f164e197c334868111c226044ac8d65230625823f3c6ff11be2f7c4708b2700e201bc6a187bb09ee022405980fe8ecf11bc65a898900fa1434285898512da1e6465a898900ea01c42a58a970c31145e37b833f0f2911be28b898d0ece255423787e7130a202462c87028fcf145c4c6876700fa25d42568955196a262403a807100a6014402a83670a12186441b896d0b3e2a5c4bc872b0fce21d46a684f512c202cc542918111ed2a1664a8969189225744b2834916c51f9e2568b27158d11be3b3807500e21f9c2cf861906ce1d9c28b898d11c21f9c2cf807500e218641318739199225844ba84ad12aa237c5ef851b1542177c4c2828d08de37c23f3c8df17be238428b898d0ece25d4256895500ea01c46a689610dee1f9c30c82630e722a123f3c87f16ae145c4c68cb51312014c02880550b922a5c4bc872b21ae124c08482e71c0d145e65a89890e4e25d43b3807d095a255425f807500e21f9c4c285171ade237c58f8bdf16e635a42cf886f0c3135a691c83ef00ca1dac27886ab22ae35aa3f3ccb513121c9c4ba876700fa255403a807300e20d9c284861912da167c3f389691ad20aec1ce839b05ce0c8c6b6cf130edd35a6256807300e2014c028805520ca35a44b080b91a9a09fc43e8cc31caa0b9c7268ac89ad301cc03882af1ad11f9e4aa84ad0e4e25b42cf8e331302015402880530fce419414892908fcf1d943f38964957302cc5b147e780aa01442ee84cb0e7a085c55c8a9a8ecf25d44aa8cb51312014c02880550ece155c4bc87e71ada26143d187af131a25a4736896106b64a4c4ae8f0f05ce25946dbc73d1b6d4a5625c86ec9e1f3c3c1938285239d4a4e142808f05d62d3493e4e6d9ada26143d789690f462634028805300aa32d44c489551bda39b48329291811e48d61758c8d1ed939b66b689850f5e25a491a89811a6625641008cb513121e8c4c686f30fce014402980550ece155c4bc84bf055239b433b86a71d994a3e482927f901a06f291accb5131235b44c287a3246939b61738e6d24fd37b614d89591a660f644c04d6d92aa35b414f828d12d225849478ded0dfd4a3e46f8bdf0fce32d44c487670ad215ac4ba84ad12aa01943d3898d16e62ac491cc0b70b7e13d28b4c2ab1d8137b6039806f0cbe19a43408deca08f11cc8234b7397be2c7c5b94d6d92ea12b438188e10fce37c2644c4bb02321cf42a147e7996a382a237c06508dd1d9e65a89890e523222237c0b91a9a2b2423781570fce1d9a644c955191235b44c687a70f4625a440489849adb3224947896d1ada197c37f89850d0e360691c89809adb25d4256895500ea01bc6b6898506ce14248b48427084a0ecc1e88d809adb35b4381528f92ea12b465a8e7b13114a36341801f25170a6c5ed4c89996a32244c452898ce6314a943c9050ed54a163538f6a9267020c499446988d211cc3644cb5996a1ea46915283a4fa258293fc4cb006a085412386ed097602aa93ec327159136ee6dd836c996b32d493f927d098549fe93e927f0e6a1d6a940c65d0ca6072434a527fa4fa01d4038861900a201542ee527d8aee098a93dc6811a7949e65508ac8a4eb092403b8a60a4e70eac1f652718cc61712936c79f0ebd49ae13b81c904e149463528bd8a4930c8c7b14bd79dda2f5a923c72d0ed5491608c82e2a47f03dc0585227963e37aa6bac98d1a13)) (q (ReplayFast.packedGroup 6 0xf225c6c257171a06e266fc975194625b43b28e3699a7328c4b68765130219944ba8cd3194625b403e896915f625c466f897507aa01344be85ab0eca015402885db06ce014c01a8039128e36b41e484b50742138c6cd86d90a7e25e439784b11a0936b627484df0dba366e7ed8b950151251e00484b7128d339600480a899bf01f44b487ab21dd328e57d897100fa25a4651898107b21aac4c487ab19be2604281804d12fa25d46d685ab1b3635c43b94ca395f625c4281807d12d201344be807500de421c3438975055e0b141638427084a16ac4b0895912aa0ecc1e8867723c63eaa57dc07d009a25f40328afb13121c9c2b08e7511ee23c447d8e77163e1f2c4ba85ab175a1eec2f4903120963a247df4afb80fa25a43d5805500a6014457d906519be01cc0388ca304f20abc163896112aa326440d8aa119c9328e651839c9aa737443b64c9b8ac239d2579c425073e0f32476c71504e119ee33e801f053605f410084990bda49fc44c44079b9239d203ec6a700f90fde3de87cf004501f603e804d12fa132c476865f12ea326c4c2867b0cc619e48a78959130221bc4b691830df2069c4aa85150cb20a7c1fb83d1080e1c0c27388df17be2bca64dc07d11da326c699867712b1326e4768661130123b6026897d11da261437f88df163e37b44ba48ed809a25f4476896500fa086c191805300a201543798d5312e2381c482881f17c625d481d80b316c609c48328279056a326a703c975009a25f46f6c5ab248d3766148920e9aa701f410d86f31bb201344be84cb12ea16ac3b5890316ae450c37687371aa53766265805300a20154392872f0dda3606259897891db01344be88ed130225d42d58d759ae61dca6a9cd53131135be10a849a9a3b15342f448ed80fa34744ac8d3311da26126b4cb1f1c21354e026897d00a6014402a873d1e4a25e268ece11120e39146d14cc98dfe261265ac2830cce18c4607c8b91caa476203ec07d12b219dc6074c97920a2f8c8134c0f80fa256410086a7154731ac3654817864e1ece3538adb1b45178e0d081e08adb169460744039b22386a03ec961064e01344be807d0db21a9c20189850de225d440b898088070c9c026897d06be1d9437e828714ea19cc3db88df11d62c7c3e48f6b0ee62624437875f05ce446c2f1836e80fb258403e8985050e2a8a03ec07d12e22584026897d12ea16ac2568403189a2552237cbe3120a2fba201c07d12e225d425681b312c20c9c06782c92312143c4b686750772100c026897d0b56132c58f8bdf0ee6318427886a313020f443448652880701344be84990b56019444a88530bda100c1fd817500420f4c34d407d92c201344be807d12da12644ba846f12aa141c164918888df16ac193817d050a49e41dac8950bd9098e34481b103ad01f64b08327009a25f403a806f00a6014402a850317021a3483284250e3e09ec1e882c912aa25d42d58ac91afa3eaa026c07500e201942ef8cb513120ed44b8826300fa11bc4b684fd0c2a167c2b689850f461ebc4c689690e4e0f644c086f112ea1ecc4b08be9120601345ab8959151e2e044ae47b3876a25c403a846f12da13f403e856d130a1e8c65a8989131a0f644c0806f0d0e109c1d987af12d21ecc88689588adb0ed44b8846f12da13f42b68d7498f331e460e4c01971e188a2b6c07104c601d41da897108de25b427e86150b3e01f4037805300a201543d389750b9225a44bc856d0962325c1e88cc9084e197c6004cc980fa1e9c4b4856d152d325e03e87a712d215b403a83b512e211bc4b684fd00de107c54bc3b31d6111be2378964950b022411580a512b91ece54b807c8ecf147434b446f80fa11bc4c687a31a3a26122b6c3b512e201c40378279053e0a4c4aa895d0a023752237c46f00fa0ed44b88cb51312014c02880550f6626142b6876712aa3884832827b051e325c4b047679bda0a144b0456d80e2098c03a83b512e21ecc4c284ff0c2a167c65a89890e4e1d942b6846f0996014402a8a8512ea1774259873d0ed624146c887670dda1bc44c08e852179325e4ac8a979a663602542c07104c601d41da897109fe18542cf8cb513121c9c3b58cb5131201540298051076a25c44aa8e2120ca240c5ab8f6c8f6701f43b28cb508de0d7c37e87b28adb15b439d8c968adb01f42b689850f46325a2b6c56d12ea01c413180750c2a32d44c4872908de01f41da89710996014401a914f131a1e143be85c90cfe1bfc4708b57151e1d0c4ae82e7042e3dec542456d996a2624394846f076a25c4265850112aa0a7c38188e116ae15b44c686a5151e26044ae86f5042e3dec8a086ec8adb11bc1da89710a02255414f89750e06237c55084cb0d621d9c4c0856d12c21be48a186ec8adb0c9c2b64a85823a0b7a3e1c4b10b6a31823b3c21b250511be4ba807d12d21e9c4c68cb513121ebc4c28c8311be2c7c23792848adb02e4146825488df0ed403e89690f4e263423785b50b7e16f43d78985196a262464188e71c8a23845ab867f0e4e177c0328769150222043cc907b0e8604c42b6446f80fa25a43d78985190601f43d38da1131901f61da897100fa14044aa84ff130a35bc27e8a8512d9098e1da89710ae6098a1dacdd908de2a5c286850b130a25b464188e1164e1f0c3b3898d08de2a5c286898512ea32d44c487270a16) (q (ReplayFast.packedGroup 6 0x9ec72f4d3584364412636c27f18d934ce03490729a4719dc66b4cd38d62384248bc06d122d25063788940999f1cdc87247db8dde1f6a664c2ab23d932fe37791209967108c23b8426992b00d400280071295321601a8005000e240260bcc1718b1004603f801098f30d245004c59806a00140038b6e988326fc0d38a54973f00d45cf4c3b9466297c81d8a3e983b035c585c7fb10e12bee17e8f7095e706c40ef4aab8e4e3fea54ac327150b1ac43b94a7584f608a24c6c3d507f632cc429498982ea32fa4aec95d0d9126163d5875a93032e8c382497d964e34da4bac499223525c66b0853e92db0a4c1758aaa92d3126433589658d4a3b7c5d949618e2e03fa4aecc091191256637b821b069209ba4aac6a50d91251e3998b0a90df158462a8e74909f23dc70144cb8d063cb21b3c72717dd098e047827f045501f61938ac317d101c605282bd049101be15b824480ab1bd439d86ec80a70c9c70d405185d64192026c4ed1a9900e68cb88b8806f1bbc3d28fda806b00d447b806f006a23dc7398d2300fa263401b879d1312098c377803912aa0b241b3403580aa014c028803912aa348c0268e2120ca01f44c680370f4a25a43ce8989006a1bbc2658a8f1c121c9442786ec809b348c03e898d006e1e744c4804d12fa25c42b08071106b2b2c47c8e0280e3348c038807d131a1bbc01b879d1312098c01c895505820d9e6bc871e80e301f44c68d23006e1e744c4804d12fa25c42b082630f4a25a401c895500a6014402a906518b2382416488f700df1ffc4ac403780aa014c028806f20ca00dc4c4807d131a348c37783670072255413188351fc23f6c38c871d00e225a432f827905d630ec5424835806e2624691826300aa014c028806f20ca00e44aa804d12fa25c462c8561058e0b244b489591c12176633b8e5084c7348c01c8955009a25f4283850f12e225d44b6856100e712b4620406f806e262403e898d1a461bbc01c8955009a25f47108bf917f625c432f850f0ac225d46a4896c806f00dc03e898d0e66348c1b391e4806b333c37280351a460d9c03e898d0f3a47ba01acd2300fa26344c480350f4a01bc4b440359312348c01c895500fa26340378969058e00d2037c05500a601448328d8f12c200dc13d82eb034201bc4ac85d9045101be691803912aa01cc03780530592098c0f0469b86061d8217ac83505e9008634d802080e301c40378051235900d60398071006e00d48e1839c845f0af428280a51ebd0196192836e8073251c4378989009a25f401c898100ca2b2c4738a6f130a23e403e898d00a6014402a895d05ce25943a08551109e25e453a906505d608bc4b44a758e721bbc2658d3e92cb21bc705495d90de262403e898d007226040328acb11ce29bc4c286ef11f2132c029805100aa1d2c3a1884f0e4a25943768217043641944b0827f00aa014c028906512ba01f44c6806510de26244a3921692bb0194565886f131223e477f486f80fa2634399886f23de251e0328acb11ce00e403e898d128e1e745318cc8928f019456588f911ce22b44128039130201f44c6805300a201544c48a6f130a1e944b4894720ca0a44898494792ca1cec37784cb199e1bb4701884f809a25f4029805100aa15842a88d8112e1204619191b90bd11f4e19c8792845f32144b240758e661e845e1406580722b044c0403980ca25b401c898500ea1a2c4ac82a114ea23845c78a95130901d601c8985183a345201cc07d131a00e403a8d33128e258203ac06512da25d4343807500de00e4699884f12c2108405c83b304ae2fac315403980ca25b44088039011208bc4ae87d312670854154894c8fa701944b689751022014c4b080b903561f4a427c07d131a20444b88975095a34cc4b089470172362c57d422f902225c4047806512da00e44c282991a2900e603a806f00721a1c4ba822f15e6109a408c06512da01f44c68811130a213c63c8cd3034e47044ac484f9022261403e898d12c2251c6bb8efb00fa26344a38702902301f44c686f500ca25b434385030e321e744c4807500de109c1e083b310de01344be84cb00a6014402a8d610e5220444ac867714fe15444bc87390966151c49986ec902301f44c686f500ca25b434385030e321e944b4879d1312421c13c805300a2015469982bf12c241946bb8e0f151d0196437807d131a1bd4026897d09960fbc33a84991532261464a896900ca2564344881113121ca469a8971109e194c3518d2a909f01541f384b5073e213a69ac3b90ac229fa408ca99130a21bc03e898d006e00e43ce8d3480cb01344be817d0932019414d801f040219ec0dd8811101e1fe442d884101ba406c200893d215204b41db90f0992b2a644c2867500fa263464a8961128e36b44ac801f1b5a25646f6ce8d0c4936b603e8f091319337e19f8c3099a709e4150829f053225644b4895d067e08547604c7999a6261463c8cd31a2a2612669c4cb00fa263437a8c951a661a1c4b489590caa328e10086770d462a8a57dc3d109ee25d24a3c28505120a344b489591e1226123e9c971099601f44c6886f0dea00dc01c868712ea196425683d10d3a13dc43a8df10e4a1ca43e9407d9a46328c4b68afb12e20d9c03e8969009a25f401a803919a61bc466f89471b5a366c3d589890cea25d46e8c6a71e7936b627484e3096a) (ReplayFast.packedGroup 6 0x140055373842a0a949a653718f721e529b7c14301554db60ef81dd03c6083a9b5c215054a435a9b4c61f002d298653080ab008206729b3cb571e494d960f1820ca6c706a41a792c90dc219529b0c50125c6138a9afc1a926bb0d3c137535b8d721aec8c453598f721e429abc3490e761e6a9aaca0913ee278c517824313694d4e2568d048ee307c410647518ea21eac3b88399072a04fc16382e105ba3bd40ac821f0aee04723b8c45f0ea2079c3b88046a6a30b141ca8397041604fc023534f855a2db2920c4ad24821bfa9a6c1a70df209ca184c30b0612011a9a5c8f71ed94d2625c84bb12954d1e5fc8bfb0a1e1a4a9a2c2b5056600a2936c5870e6649b29a1c68d0a060acc38f5341a682265c1438992a6830a7c14689dea20f18748838612a67f1cc44fd4d638032358a99ec75d0eb6163c64e4ff98a9a0ee47fc8cb6a6771cdc3764c31834e1be419f80fb1862030c3748a77155a2ec299cc6f9069e06a496486e504dd24be18686df0db209143ae8bc303d624ba99bc6f10d0e49ba99accb121254cce10090a89fd719547f58658a66300a420f532f8b0e130a996c6bb0f254cae171816302394ca617d82f9008d4c9e3b09325860e4c8e1828046a64310ac558531f860a2cf298ec33304dd4c6e14191d8962b146c7bc8b14a01b293c2a68a46806b00d48065033806a40ca83fc03520fd435601a90d4a02300d480851e9806a47a2000c035000132be01a8cae994300d46504c9d806a3272647c035191d31a601a8c6886ab00d41aa4357806a0d5a610c03518410c4601a8310800b00d40024007806a001a59ec03516792ade01a8ab68d3f00d434f4c2f806a30ba488c0351221243e01a890e955b00d45564029806a00a2015c03500551e2e01a878a808f00d4023491d85c60b740b1891ca63312b498bcc5d0e05440639b87a10672440416e531587c6195a989ca492396297a988c03517160014003801b0cad198e3318622a61f00d42bf857b008d4c3625885a118c14c2e25a84b7002d4c26052813d027e452c37584e294f30a4c53c4ae5814a2b92983c1e903414c1630f88dca60700d464e875d260307ac12552ff806a001c46e4e91806a17442e98e90a5fb1e4c97dce0b04ed4be630b861b08ae128a97bcdc315c20952863c035218d2b9601a914b04922b940f4814506394bd60f681eb04994bce30f889ea5e300d43438421083a143c01452ef806a12e4023890f086a14fa976c035000e227a746c0350df209cc32c8e8d0ca918d676486c888e304e48c6436193d629bc4f642f38e761fa20a9c27d0cce18a445188ad15ee2a8440988250c6218d41298257036a08a4116847102a60d84096886905e54bae36f86e90cb23e14974c1f90355424684884f6a5cf138c27384fd07914b962238622a5c700d42c28589008d4b8610e8af9055201dc4a652df8af6151a96ec3270ee54b6e36a92d98b56313296bd2d714be1cac52552d78e4e1cbc52452d5806a0014003889082572a0409587bc911f1bc4447516f95be241c45b887b0d5616ac8b78c609cdf1bbc73752d38ce218d2968c3d51cfe36cc27c50798dd21b9c0b49078a59f1bc43448654a59b087c46b52cb8012031a964c6bb0f3546360b0918ca58f04ec0c84e718a86114473852c182d64b02962c5571ce94b0e396876ea583058c5a452bf82220b8a95ec72d17594aee14689c4a5731c9c95bcfcb19a54ad647092b38e6237c2307c60f15614ac624a83b707f54abe0c7861aa55b152408c805aa557009c28a52a982d61862953c2c91ebd4a962568e7aa547128c3095215858a26ac33b9214a5433a242f4529f91ee39cc315529d8906176a94dc1a90ca94a666f889030ee94a5e3948dcf9b9e380a948c561250b394470151c38ac2380c47b8e7323854a0e2b091c0a4ff1a9c4ed527d87b2275293cc557238148e63588cb4a42f3f2c6ce5215895a0abc16389c513223534907cdb30c61452605c9148a3df0e7c61551ed8772361a8f2c4ad1cc1478e2b084ad23bf1ca48e051c3958227528e0d17b0e8146e64d789ff12c608e44ee51ad8a9214fc09c811aa32f01042ce518d80fe046a8c4c035000a323a8c1ca2f1b1f27546c78a4ca3031cac53f51778d4a27528b3c6610c5d45663ee8a2d0aae290a8abd1c910a9453e23e83a707d9450e2288438a28344842a4853f027244f622b859ca24311d422684a4a20b0c6c2a4853f0272116c2ce50f182de3c9a877c7311bf143960be8d8518f5435e0d1826e9f03023c1488f80832f06540cb813b004e040a85ecd4d134d41ce25691dea09705a47055039895a19841ea83b9093242446304ff183f61b027dfc27b0172023c0be8ac919aa035a7b5c5090d1a1072198c4ad0172023c13f8ac9105220bc59387f910f613242a58330969b2d345644f2d806a001c00288ee9e27108c212845507993c3e8c78a209dff07cc0ef4efba27a3122746c1670f153a163d187909cf3282c4db8e6d85d60a3c49b4e5f804e0782726c5611c7f382471bc8f71c5739cc5604e21804e077a705c1f9171700d45c54e078fba1d026ecc10905c936b63ff89bc9b1f268c6ec8a108d7f0a5481c46bd850a49f232dc035026a011a32bc65b0cad165e35e80610d7d164e2c980430b2d05fe7eb817e9b1719d490a4d81851e45da6bbc7291cf135263968ff09a7f)))) (q (q (ReplayFast.packedGroup 6 0x5c5fe8019082e526c139453d8e6a14f2437c31b28d20ecc65c886ea8d3174429f943f897212ec02d486fa87a151c2a08007000a3cb425585c9124a43dc2b08c3c8a7b434ca48948f06360ecc39c943f02c614f4a498417083232e4244886f0d0e165a437c6e30a7a1b6439c816306b20d74372865f0b2e1914437827300fe1f7ca34486f84f2526ca15940f27e627dc43789fc9973001c0028cb9079950fe39c86d90dca434c18d83230766197c2a0816b06ba0d64a5b82af297a105c343868d21c250fc8c454bda1a60c6c2a0816b07660f2c003865f0e7215042e3940f13ee528c4fa918f13f952ee51a8a2714be463c52954b987aa4d4aa5bc7390b3e528c19183b30cbe52caa50c59f0b8e50ac3b7890512062e145ab86ff1462296c9058a4ea1a7524418d806100ba434ca3085470a7e524c20b94a1295652dc2ed87ad0ec60de430e54b7a1a60c6ca3085470a7e5284a55805d292609d4a5686870de636a4a5acb310ec152b61d994aca967500ca1554b18e5a2812a57ccc514b952b632f8c1f140152ae3c2875aa9531a1ca3a54a7895a481aa4dc37f2935515e03c9456a94b1a1ca2cd45914055286a51865f2941528e3948a02a9430ecca2090fca93f307c9f9ca3114b628f425693f2a8d301fc0639457020d518625c84bb00b1434e0fb81fb00ba523c19186e10db21ce439a865d28c2434ca34549b86fa1872869c3b30cbe51dca48831b0766197c2a09493082e51d4a3690d3283a503aa34c73904ea1b84a4781f703f61b6432e87350dca1b8ca48831b0766197ca4d8417293e167ca34549f8cbe1504a4e86130c2a1c4c3ef807f04e55276a2c940ea937197c1d9805d06360c8ca4985410b3e517ea2f8622a9330174a4bc0610bb552566059430a9270f2c1e780091971524620a8455079d5186370948f03ee07ec36c865d0e720c8c1d99460863b010c022831ca91f10241cf83caa91b519432f948b2806297aa45d4032913276c50b862314fa2a3aa43ca2514ae28fc4d3948313dd521652a8a2313da28f44d2948381724b42a40ca2514ae2c6c51f547f82d6058ca3ecd610a8151ee5138a53138626a4a3cc62509322e4600f8b90a8ef167ca3ad465280651b2a39ca5d28e3285c4f882871d6151be8868a10a8db296431188a315ee2aa2a35c9e3141228bc91c89b4a8c3197ca3054658e525192a34d4670646500c50254679f1e51963968a5ea8c7270c76a8a58a8c3307ca1ad43514b9517e39288a3163e1dbc750545d91462b2c58f88e70ede1c0452e545b82d6058c2a0c5410dc61512a2cca0507b227faa2bc135023551561ea916f1769514e4ea89cf13a6276c4e5916f2891514652f8edd14ad513e52a8a23147a25a4527544d9bb63a9aa25c9f513f239fc4ff544993aa273c73f89caa88f184c1c28614807700ec37f54458206041409d80aea6b31bdc19f9358a8870c241518244a88327e425689f6a87f50f439286e30e6a3f9c2a087af0b3e503c5979403281150f639c85d10a8950ee482876ea8730ae48a5543799a6295aa1aca552802334aa19cb1f0e5a50c6669941b0edd50be7de8706a85b1bfc52a542b983e2972a0ad415144950a6a119427a8023672a12c2bf0489508e5298a2714b2188c3fe8ea6a843261c52b89c113de054c4ec541f94be28fc2d58a50a83b0f64a0dca4d0b5628eaa0cc98b138629644ed823913e15046a088a40a82f29645088a4d147626f44d18f191fe64ccaa0aca5f147e294452b9413a2de39faa08ca27007a2962a07ca5f147e2944a06c62328172f0478c54099482294c9278a34a7e728c49f98a4ea80f28f42d58a4ea80b302c3b754038ede50065e08622a7ff228c5658b1f11ce1bfc71e8a5ca7fb1d843ad82fd0f6d4fee122824b057a02aa9fcca5f2172296a9fbccc514794fd63e488aca7e715846bb53f18e7a15149f7c2d50ec14fb64f089eb1d4e27a29f5c72927d32a3c3a08a090ac2283a9f1d3e313ad2e9e37a8ba6a7cf28549f2c2931d614f8e4e28a651d614f8610b906ca7bf1c9c36487431cea1254098905a8893112482d53dda18e4afa769c1671da54f6e0fb835aa7b3058403f80cca7af295c2ab8a44863f010c022831ea7ab1cdc9e9c21f05c92b3e25d8acea7a322f445853cf82e617a40aa80daa79b115422d861c921b243c18785830aee24341998117072a0e6415681929bff085c6ff404d90ea20a402653cb89663a949e4cd610a8d33de273808919ed4f1e69b84c7095e28da9e2c3bf084211341d853c38aae394a9e0c19b049947360bd817d23994efe2a88d3aa77b394479253bb8d2a195a9dcc31b08414ede30f88f4a76b023c4c953b386a2173c3cd502991c2239c5ab8e451e7e40a2884d10921814ec60b28dfca75f269c7c98a50a75b006413b53ab86920d3c9d4c35125a94e9e1749092a74b1cec17253a385d6378462453a1834609da9cfc34f06a2001a9cec4e51efa02a29cdc1a304d94e6627380e509bd4e562fd9394a72f1a2c1f08a76a72b17d426f53938d164e328cfc5cd233d4e4639986eca71f0d440628276a71b1ae498a538b86a2030c136538985d60dba9c3c2ab26994e1619982dea7073a348b45381800a001c46d503f82ee40fa9bfc47b083d4df619e8b9f042a0a8c19d918904e54dee10a82a51d814de60b88ab0a6ef04f40c85375800e) (ReplayFast.packedGroup 6 0x3316259853f0a864294a2b8cc4a9a7297452d83d914a953466b88cd2a9931cf4567863d0a7d52fe002847f243b1cf425d921ca967289c52c8b1b148136e610c8db8a9375104a4ac9ff1daa26ba871d0e313fd52363618c58a44b0dfc912547f8d5627faa23caa9149950d604f809d063207bc0235147944e290452c83d5095a451aa01ca2913c62864517948313354fc6a2089f91a9a26525fbca0b140e39fc508498593aa272c4e99219139914f6030835284eb0c8c1d9865f0a7a12cca3f82750e7a4f2c08c82d502221d8431e853f0b3e261419a8333067251949f894030b8e13fc3d7938109c6366c378862317ee3252a01c59f0766197c2ed8bfd090e120c1e083a5298a50a29f8d4650b3e4fc24c2c53d096609d439e93cb023218f429f859f05aa1d8416c811128fe0c8c1d9865f280650d41ad8aa527b607cc02c839f07820f0c1d2804703de26148228693033652324c2c59f0cbe1a540cd93e314ca2612a1ac4b30e7a14fc191865f069651a42e4878d000e3cb464288e50e52188c4568acb0f92239c47c8a8f20ca1bb431086ff1d2245343448e2526664bb2a01c59f0e7a0c8c1d9834506925194a1a85c728064e02a1ac4b3286a1bcc37683a517f950d6a32859f06464fc61d994b28c7b35841d0805a84eb14f4a3f84b304ea1cd43b093cb0eb6515c1bd8807082e429429f87850bf6525c1ac42758a7a51fc25983230c7a09d4a1a835d194a01840fb93f1288e531ca4a84ff0f5e138ca2b93cb0dc21b64822871d058a526c20a8692a92b197c1d9859f292a528ca015495a7fe52baa23d47f286a525c1ae5435a8fe0ecc19d94350b3e511c00685c7297d511ea1a859f29460c8c1d9865f292a105ca598507288e1a24a019422a88f528ca2354b7842a0922a4ad43528fe176c24184870b3e12cc1d994d10de60abc2718fe728ae0e149e586e10dca52dca6483c10d1a52545fe54c98cbe50a2a5bd4a30646197c3438689208a00b41338105288f500ca3d5435a8fe12cca1a800d288e105c2808695214a14fc2a086e529524e1c3475447a8fe532c6b08475288d50d6a51947f06460ecc32f94b7286a0abca6984172991534e37984b32996138c6b083a1214a016c346821d292b01dc8705435a86a5254a1554b7867651fc25986f929a61a1c852853f0a82532c37294b717161924322848908aa12a2a69c3b329a3197ca1589f9140227f42d590b8a99712cca658540a99f1bfc50054cd93e20a044ed54cba8ae138aa45c3d517b1517e151894c84eb18f429e947f09660c8c1d9865f06b209d40fd81f727e2167ca4b948b09fe138ca2b945f2795522e03094c7294612cc1d9865f27f2532c347948b082e0f04271809f00b1532e1d9865f0df21974370861f29164f2c02c945700fe430c9b984170d29531e20494bca9830acc38e547f80be51fa9f8c63d0a7a12cc191806100ba07ec0fb81f31ac214fc2a086e10dca1b64a2b84e3082e4fc4a6384ff2981531e2598d610a82515c29f84e3082e1b6437094a30766197ca6385070e221c5c77a839d026e046c00483e70cba5326a1194012861531e20b86d90dc2530634794bd0cb94fc620b8275296e4fc2a5ec39f07cd52de283871704e652a603f80c6a7e30ecc347865d073e006c03f827304f24fc2869c6b114ad18f629e84b30e724f2c0b190d30b3e17443c785c90f1a2e7c96a816328ae0c8c1d9865f069e0d0431e839f07820e9432e944b8c46228c57b944a8c7b0164041863d09c636a420b85070e2e1a244a693bb140626bc4f9947585d636029ddc9cb1356274c4e4867b132118f604183b328ea3dec2718da90c7a105c28c93bb07920c7492c5475a7c629949f8ceb11401496615e8246a1a714f439c93cb02c6515c259853f089e0e841e48cc5882e138a29ec31b0a7a1cf466293f124b21e1486987a90ec20b54a3a84b90a8d434e29e831b198a1cf486983b30cbe52a417e8760a9534fc492c87850b3e516c3db85c7297a50aaa47c19f03dd51d618d947509762ff2a3ac73d0a8e04645fe52598e7a1d6a662d0d30a7a0c6ca2d948f06460ecc32f94b7198a49642cf94c12952001c1d2848728ea531634486f123a552a62cf83b30cbe52a41e554c1a96e331439e821b0de6530425c83a50dd953061e586870c425304a61c4bb269223bc1ec88daa9831bcc10d873d0dd9496639e831b159e14fc25c83cb11de496446d4cc5a96e519418d83230766197ca60873d159e14fc25c88dd27fe3312a60c59f296552fe9c094bd800a42e497f54b78e7a0c6ca2d83b30cbe51a400380050796188c4518acb15ee239c37f92ff0d0e2aa464a50d38a7a1cf418d832303f607dc1a594610a8e14fc08c82d500b21d84869549d94ba2954535c72d1db9299653289ed04f6284a532ca6514d5434e1d2948f0766197ca4e90d30d0e51da869c59f21a552762cf865f21a6411432f945d28ca500aa2ec6231482296451388a315ee39fa869d465296532e62568c6e930b5194a2e862290df1c24376453d8636516c1d990d30a7a21bca4e835d06b252dc65c943f0a7e167c4c294a18cbe5282a55c2151831528619194b12965527618d945b28d232e4a55854090df0c6ca2d83230766197ca51886f06ba0d64a5b9493197250fc29f85c729421a1ca4e54b7a9220c6c2a385410dba1bac25c84bb0796)) (q (ReplayFast.packedGroup 6 0x550412355c18d1a0ecc32f89af13fe27cc3118b8f118e56fe3528da2a90727d4a4189feab7b08440f7548393f22654a4189dcab7309d4a5683b30cbe56e4addc9f7187a27e2adcd1f52add2ca64fa8a0313fa27fc4fb8b2913f156deab18a2eaae355c451f5563aac6295aadac24b048a0b0405555b38dd6151c83a8ceea3eb1bbc39c87a323e956c67c78744ab5f0c240f755ad940a271c8e389f29c83295c51f8a511c822892ad5d57d138d56a632f8a010a9653d2706ce0d10cd569e0619188958f28cc5638a3eab4b09bc0718276ab47140489d55a197164624136406f861201baacfc0890495567654789c69b4b1a9c6d253ad89764eb2acdc85b119d55be501956f13f956660b49598a80f501c52e54b3a9662972accc1610a8140d681a8a34ab2f172cacb8540a8ff51fc3b5559782b21862acac20703dd024e00b80190125564e4fe95918b5627e2ac7c9db0526285aac6c215054a0912ac5c13719dd5626705826cab0f27d44ff8b1b13f1561639c85430a8e17446b05583947635344d155819daa263a9d6c6eb0dba4eb2abfca2d1472274c5b289a0965312641ea924f16520feaabec2eb13e555ee4f089eb1636279284fc9e113d2279424c909e9ea704dc7a955798f020e62abbc9e118c227aa84fc9e1213e27aaabac0b91341346e68d90269247050449155739fae25eaab8ca390ac228a2ab7c56113ed55b61ca839905863bd2ab5cd612a921744342556994021bfcab3c8df17be4fc2573cae70e014fc69f889dca17350ac85c8a00aacb31b44d255638ac22932aa5d54b1465558614082991325557e7968c9507b24e02609cc130cc63252a54ca3f146627645b289a6915f22bc08182c30329323e64781a304de09dc15894a8aabb1aec0d2865caab701fc00b55598f36552429f555787660c6c29f85c9293d55560cd8244aaa701dc00b555184120e52aa7ca6527c5553625690fcaa970f6451753e7a7ce4f2ca9c84e2aa9312046b05547a9ba1d0aaa2c73927ce4f2c27185d328ad550e4f9832713b9550629f95390a8d54fe02b811aaa7b005c138553b8e6a4f2c403953982ca515aa9bc1a904ed323e0028c8f171609da871c62311462bdc8714aa7820e253c5538102906b297c41a8622835f06bc0fe55358a8218540ac94caaa67380c47b8ce721c554be85283c908b614faa93cb571c06280aa8bc57d185550de002811aa86315cc61553e78a7e331402f8d609d033a04a24478d8f96366450342758f1a1cf4a1884b929be0e941cf83a127ce09d42a583b30cbe50dc2b9857d0782545ca32952f000e53bc39e952d0de2531437684872a4d54bea32865f03f607dc82294eea8ef0aec12354378f1a1cf4a1884b929be0e941d093e704ea116c1d983cf0d1a1a1c32f84b92a2e51dc39e854b064654bca1b55318b8e1222a1bd46d28ca50daa97d52d1b260c141ad875d2a4a54a443754778e7a0c8c4878047022251dc2a4551789721cf4a8e86ef2a2d54b610d86f30dd9549e16c854885a70d2c19c86ef04220b4c376543184ea116c9f3878d0a960ecc32f83cd079212cc2b9857d261e1a343439527286154ae3948f98a86351941918c01120650c453f8a5eaa4f1cf41a583390dde0844a9384d32a53085c0cf55278e7a0b4c269552583e607baa90ce0329fd4ffe10d82e2a7cf1e3439e93e70972537c1cf83a104ea116c2a583230766197ca9285730afa0f04254868f2a4251949fc942b29424ffc37f93f711c216ac5ab8e7514a1549613a95238a960ecc32f94e2aa430d2c00385d10d721222a8fc623171e231c365551d8696174400355178a920b643765179843645e2a1bcc0114fe240ca1b54e98a9653a29f3c2752a2e4f9c2a5857d29d14fe6a3293f8aa3701641ad54e98766197ca3294e8a9bf05aca6f4de99bd239faa8cca3f13b227bc7a489a6a7cf09d4a8b85730f1a0ce42bf834d032a0d24987857d09ba1cf422d854b0766197c1e484192a324f9c0f482170336091c17182cf27b222baa8cd4d906720d2432f93e7a7c653a49f3872914b54f9e39493e6a9b3085ca6c5517985609d2a8ac6a519a10b4e16981eeaa27431c1715511848a093410c80aaaa1f1bdc640550d94a628d44ed8a1721ca26a2a85c579008d486650d8a39243228eaa84ca33095a28faa83c24b048a0a9c05554ed80be53b2a82c2a5296d540e17381eeaa0327e405c8994a9ff289451f8e7f14ad0df61be837f0c3553f6a58949aa8870854a2154fb91ce38ec51752af8f4e4abaa7cc9bf13ae334450954f7854e52daa7ac6ff11c22c9c4fc8d3713ed517e10a945ea9e70c2412353f994fe4fe23c6c2750f1a15f42a583b30cbe528c53f8a02a9e3197c68b8a00a9df29fca0a54c18f6a5302a76c06106b953ae60f8e90a9d3307ca5054e79b12536c2a454df80be058c6b08548a94329fc52d478d84ea116c1d9831b185648a41e780090972105ca6d94df0e6a15dc2a4816b0f1a52842ed806106b20d74a72c7ab1fcd52863c6859f29411e3639a84b900121e143c685d1273e53943ae54e3a9c618a2a72cc9d16ed538e4558acb166a239c37f8a311a6e28f2a70d4a314fd51bea3789bca9bf0ecc13a854b0cbe537c5198a3f187b12b461e54dfa946197c53f54dd9f6223daa6dc13902c6046aa6cd0c70495535e1438700a9ab058c02b84bb0a85) (q (ReplayFast.packedGroup 6 0x444b01869b00124c8c05783a520ea167c1cf8275076619042e885c9000e582c37a86bb1e86557432e91510d2a067c0f881a9082e10641df93e32a06011ab05c68f0d220efc0238305040a1d8c3c0918c8c831cf4b01864127f930963538d8a8c83580c13a83cb074a1cf41d08c250972151c08883bf0ec20bf416b82e707664c8c34d8009015e41d42e380070b3e1a3c34a81a50d361d6c37691790bf6180c32081fd03aa4f8ab04c327138930961e5873d074212e42a38111184a580a991c76107864c8ab01c3cb07420e9439e84b920ea0e7c32f96030ba2001caab83c10d1e1a54b03c6f52ab958165db924ea8e7509ca3956038cbe0ecc2cf942ba84e50aab00d5952a520b72affc2f92b2957f64f68327142557ee8de8996abd712b4630518dabd607ba145c287051626c2358c6b12bad2a5e377879487970f2c18f94c9152e0c7c39e8e8f243a46343ad879d0f522ff29efd16f17a9463618f918d05ce4f7aafbd4652bee57b635394010ed55146a329450a7bf3a3c90e83b30cbe5734477518d952e0f2c18f873d231a09d43b094c90e7a0ecc747921d0a8e04449ef91f50cbe235c47788e50e52188c53f8acb0ac223e44928a8f12021e9401b80a91dea138c38b8396a7bf3a3c90e83b30cbe146c41c88ef11b61a9cae986230d0e1a24af68acb171e236444f84bf11f2231c26593deabf308e444f55f7ab9a297aab2c4ad1a91553e37b8c8ea7c74f649f1954f01fe3ac451889ed2aca28f254bc31f079609d4a648e8f243a23748c688d72bea5324747921d152e2372afac017003209e4140826d11e930966128046abe7007c05c8b8c9e5336743538f289997120c243865c984b0c143b04b2f8dbe57921e5c4b3231a30941e5868d2bda0c7c39e827507662cbc39f875b0e26332aaf8d0c11359054e4c589c313b6054c4f85417a82e2962665c4bb0dd61b7446b801900b220e402d80572692227c13781531e052cbe2598c252bda530c612831f0e7a09d41d98ccb23ea12cc25d865f165d505eaeb9416abdf3b544e14bcf9c822f3ca7f55ed8d0e0f2aaf5c1c103f9309625d83b3184957a644f8ca31201579602c805b00ae5232af1c6a714bd575e508832713d5307605c8c1cab8f1ca45478a10a31b0c7c39e8275042e578c8c684b3063e085c39e82750766197cae395d72bca105c26d87110e2e42941e4952f0492487483a8045033a236402c805b00162ff43448c951e9a0f543518bd8abcb575c8c684b32b8e0ecc32f84e32276027caf286870d12227c46c88e528f2230aaf2d18d0966138c04f95d7063e1cf4ae382752bca54bc5fe84b30e7a085c37784d2abcb085caf255d7a31a571c13a83b309fe430c8fa809f2bd21bc434491b7113e575c46d55e9a31a571c27f90c3013e09d48fa831f0e7a1a6cae955e7842e0bdca1c50e3842e438aaf2c3c521c5463618f82170e7a09d48c695e388b6438aaefc24b01ee09128c6c31f04ea463490e873d0d360ecc32f83cb2b8e1a1caef8b2eab7f188c5658b8f11f2231c66d89c114ae56fc50a4b2f924a23bc472800b165e493aaefd21d0e7a1a6c8fa95d2abaf443448055cd8c4629f466d4c1391ba016402d80571825571e1d9831f04ea463490e8c258cbe3092ad9ca3b136e282c91c89e4aaf7045c2e58540a12312641ea9090a863339c5545429a8ca297c52c89c3142e1a941008ecca84755ec4f6518d842e1cf422790e3a18e0b7218fd4ad063e1cd4a8b875b0ec21c443d590e31d56571c1e650e3a95a0c7c39a95170eb61c443b08c9d089e438c2599541100d438e18f87352a2e52b43b08315193a113cad9875b0f561ea438995b907660f2c34690e32a822532871c68d140a12aca589217284627f218fd5b9295a09d41d9865f2b9a50c487186f10d0e1a2485283c90086011422d9429063e575c38885070e2e46341ca8397041a01740c9518da31a28144d78a03138e27cc4ee82eb064e36028c6d0a50086116caea84b304ea09c48c695df25bd575e25984e32a821c94af08a052bc60b1c04c95d71409578e83685410b3e509aaf0c4b309c65504aefcea12bbb26bcaedc9f32bb31a9c88454298d0e42941e4804308b6575402286890766197ca1484db0e2e2532a14c4b309c65504392809f227651eca1482bb2baf280ca1384b30b3e532c3ef805d041a0e4c1739546a853509ca1189bb221a283aa11c5ab136e4434505541da8465054a0e9428abab1b94ad955d380b2016c02b955eaa6b295c4e08a15247227baa18d4ad2b9a56e41d9865f286213fc8718687214a0f2422a95350b3e5746a138a04ab9f06a413750e3ab720ecc32f90e2ab9b56e4a5694a50795572e3188a3aa28f451c51a55c98c622752ae2c4b32a824f2c6b0805f28ad570e251805f08f2532aae0c59f290556e6a5682750e721bbcae095b90d0e42941e483cb0086116c25995b32a821bb4271863b2b85570639c94ad0f3a0d5c615875aab7309d4a5686ef0e72197cadc84b32b8a105c34695c11cde1e9401b827905760abc3ca859f237228fc4ec89ef2b92269a8dcd1b9138d572679c90070099571e25993e6ab8b12cc3778739214a0f24a97804325be36a47cb55c38e221e4aae0ca03295a56e4ae095c30a9627fc4e38e3f13e5570e20b84b32a89570625987392b8242941e486930086116c18e82bf2b66) (ReplayFast.packedGroup 6 0x30f439e831f078250729efc19b049130f60e485730afa152c1d9865f187a0c7c1e0946529dd30f600081c90ae615f425982750766197ca0e8c3d078251ea1f4c59707d212249c08c9521ee4dd435393df11b1304e259800104ea0ecc32f94a50e721a3c1e0831f187a04646095505983e4bfaa52c1c90afa12cc00082750d1e0f0418f873d187a51ee08c95d2a8574ca416e4c3d8a920b9410f863c8a531a1c1e74233a6520b82000c233039214b422d854b04ea0ecc32f942b0dde14a4487857d18421e74000875d0f260b9c18286a32b72366c1e784170d1a1c7413c8c3d136e28ec49b89ce987b30f47bbc9b522122822294d42b04ea08cc8fa81c90a5e14b422d854b0766197c294859d028a0f3c34686872b76188c56588f905be085c10d8e03284114a6a158275046647d40e4852f0a5a167c2a583b30cbe14a43438f772946188c4558acb0f9623e43a094a49eef0b84173862311562b2c3e588f90e965292294d42b03924c3c26e857f09ae08cc2e985d104ea47d4377852f0a5a14a42cf845b0a960ecc32f95452b7200241d283c1000e1bb434982052aba0afc0cd95051cde09347c3915105ce3ddca3d555d8dde088415981a30e3a1e040fe554585ca085c10d821f2a8a0f0434692cd11ea20e444f88ef0472252aaa2c2e5043e086c7c3859f0766197c34982e105ce4ca48a8947b05920402a3dd48729ba1d2aa15c233039214bc296845b04ea0ecca3d890f0b0615dc2be942b00120f3c20b84190d1a1a1caa28c212aaf57745024c218f563082aa2c73f0b3e0c1417289350436364c3ae80af1f0e1c4c081941702a651acab295b2a94b29446cc8a24a92f0e643898392a8570724297852d04ea50aaa3dc1c90b3e152c1d9865f106a5194af6542b863e0b9410f8bfca81f238446f8b8f163e3674a574d9b8ba2174c9968006846707246cd83b304ea08ccad493f9921e14bc29693e9860a0b826e8c2152a0d366e11981c90a960ecc32f8d9b158f4fcc3cb8ac69b37167c0e4854b0766197c2e493f8846708cc1d2839f0766197c1e0868f0d2a167ca15960729d526167288cda8467072413a831f08b60f34297852d0766197c2b982e5043e08ca1e5c79911b108ce02c94eb17f9072613a83cb001212e41d083a503924fa44c2853f29921ce46cd8233294a1ce439294bb299e197c6e842338fbe52441194d9b874212e429f87390db21b94a6480090fbe0e941cf83b30cbe0f041e1947b281e1a4c6cd805f00ba566436194c504e21c5c15795e09b37150432f811b2996141c38887171ea6366aa3dc4ff2b861852a36d49713b1512e283913aa7d31cd43b0875b0a8e41d443782d7166126161e581c90972002413a83b30cbe26149f491f50ba2174c003944b078255bcadd544bab0a3e5c02187390766197c1e795450e224cb4a2553e9930a167c1d9865f2ba14eee15d82449adf1bcc6b751838cbe3d365018dd1940a27e44fa8dd113f93c5624386c29b375774a3d4bcf8b8e172c00349859b360f2c1d084b90e7a151c08890750b3e0e940e482750766197c78a91511e9a1bbc2e8800728da460c3468689179e4eec4c282170dd94eee5e7872927d22f3a8c1c3a5073e00241d9865f2776105c20c83bf0d0e011cadf862305ce0b745c78e27042e54a446393d9015e50840f780ff230607fc19753bb8cbe1a4c01686bb265a4114388871310de06a48cd82172776525c39493e8a92f289451989c10d7e269a9f4d4dd27d151b637783a5073e0ecc32f83c1078654b43768047042e52d43448bcf0c46228c4568b8f15ee2094463944927da48b45fb4f4d9b360f2c1d084b90e7a41d40e494970972167c39e83a120ea001c24383a52a5a51b278acd9b07960e8425c873d0a8e044483a81c904ea0ecc32f8f150ba21e947a6800724124cb40fa94890d1a55b417395cd179d52260cf8693077e368278acd9b07960e8425c873d20ea072413a9489292e3c52a67ca25146630945284f158e7a167c1d9865f000e121c78a868d281f1a24a0e4f15a8ca0ecc32f946d04361bcc157826f035a503c34394bb1e2a0b72a36c3a5073e0ecc32f94c528da51941d9865f2bd952266cd83cb074212e439e8547022241d42cf83a503920e7c13a83b30cbe0f04a67952d000e121ca62941c9b370f2c25c83a10e7a41d42e3800704ea07248fa94650a8e04442cf83b30cbe366ca6794890d1a1a24af69146a91312e48fa83a50766197ca32873d0b3e54b4aab86f10dda085ca008d9d2912297aaabd46d28de540e1ec9534a99f0e941cf83b30cbe0f041e18047296a1a241028597231a0b9cafb54b58d261bc437682d72a5207bca56c1f503e241126cdcd9b0766197ca5690350c462b2ca3287e2a413085c90454ad8b3e197c1d994269b434ca4aca80469b371ebc00484ff0786138c9948def1b3507261e581c909725324a56464185a209c20e4c3cb074212e4004864103921cd42a390752969072632081c90e723682991ca31095a28f20e4c64107960e8425c82750cbe41d499185d10b92001c0e487b9265a1a3c1e09556a65b1bd499641c989720e8483a85d1000e00242a38f9702662cc432f81c92aae0f0434a41c983920824abc53e39a9a2682991c6411b4141be37c906e9b43167c32f8a051b42533a0e4c209072607240fe464187960e8425c873d0a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x48c2941c4ad250559ce1a192d4ac2f25fcb0b896aace328a451c920b147d59be0048438acdb21a42b28c9ea6af1bdc9ab566b942a29444f78a3f2cca269ab34c9ff13f227d4a208c60a59b28bc9668a289a0f50dc0038d06a39327d48e489f6accf0d3c3c9566582fa018ab31d56f1c0559862e48579031a1862b2fc2c307350a8602082a0acbb1b7c123565b857a040c0e8824cacb30d0c2e98684acaf0d34b2ac007000a24920bfc17f204d592eb25965395322972b28cafb0621593e2be84b30e6a1d7c3ad8303193a11742299541246159364828d910d79592e54c865f1dee2952b24c4e32c8a5872b23d06d09c5591683693caac87243c3a9820b072959060e189f6ac7f141426f563d9e32282ab1dc1e903ca075ab1cc6ab0c4a228c5c78af7118e18bc77786c8ac6f284414989d4ac6b0adc1868581121e066c1059621288606c40fb83950ea607baa88c2b7061a15f4487858303365442ac9d5931b3958ce219843507d92236252841e8f9f0c8c66745c3a5ea4c3a0a7cc9f0f7a22343e785c3004a053a445d613261d15be019888b0add358e25c84bb1ac558c609d813d048d58be2ba84a10c2558b61ec8a32ac570f6451f4b238a0a44ea314c629164629d280fc16b203d000e396827d000558a600084609a5f0ecc87e45458a7e34bc2a2562781121eeab12c5fd031e4cc2b11c4ad13c543de00390f6aba34ca419a8398800757445c78002ac430adc0cd81d6ac3f362410f86ecac3b12cc26f50db92de0ee486d4deb8e5a37aab0dca1b0b56287ab0cc06d00d217bab0bc06d00ce25cc1ea8400ac2b159473a4af19ce62bc2b09c2ff0336085c122561180b610e2b07c2c3031e0e72b06c9250ac223929eec21727ba011a35bc6b707ae18bab05c347068a460ab01c06900d60dc2976c00525d957f6233862eabf332743b0441b808e063420d55f78aea1182603c2ef180d3d3625984fd1e99409632f8d5e85eb1ef417a9025150157b680a817b0bdd57860998190abbb48c4282906caba322c465455c3917a2d5c70192ff1ed156fe04f9230aa47548c47055bd944233ac52655bb8d9626bc10089f2ab73017c2e583acab67230448355af8a0a29c2ad4c0c1002d29c62598a70ab47541c98790a2ab2b272c14089e0a94b273414089e2854312cc05394a4829f05540a74297852e0a844c8414f829e036aabcc4b30ae6568aab6d32927093cee24c8f3a952b1ac43938a5713de2a5450a46b18ede1ac43b5555d85f20b72aa2caa914a954ce3d8839caa4722f434b551f8d4e1a5aa89c21705c54e1610d9384aa1757f452e5507a61e30daa82d4f5144939963948e64a9eb28642b08a1e863f0c7ca3454ef8a5e0b92a74ca2507aa28faa70c2d9086e1522a5ac305121d489e3969226981f303c6545245843e4912745c6ff1d1629625facbf50ed9529698784e682a7085c0a954a1a5fe1a5aa48c4b90a8614fc0888435008d4bfe2a584290a7d465e259930f09ce2af426f441ba18a106a544ca8900b5106e30c841b0c2d460e00292fea2171bac17250438436410a862c5752a153d362b984de959f137c27380a50a31054e08c8153159d20d610f8bc48a5307a4987431f886e016a13ac437000d0726022919682a715242289512821b07a419040018cbe072422d8153021a1a1c294857d0ae6000439c873d1e9900060e4845b02a6043400085290afa1a24378854b04ea0ecc32f831f106a2a5c3cd87a50d4653844e0910b142920d60a9810d0392116c294831f0ae615f43439182863f054c08686f10392116c29484b30d0e486c37690a50002152498790c50d120ecc32f952d296a54a416b94c503de1a8c0ff951e821b07242a583b30cbe04342be94e2821b09d40a98001106a1ce437a879b2a9218ec32286b90f2a4b240e4845b0a96524418f80090972001c2a4810d02c2011ca50857307821bb43dc8695041603ec110819b2b5d528632f83b3294653d4a50549188b60ecc32f8931156630ac2598549022e5412a44cf2d07964bfa559c4b9000e045c2a44835839220d42be952290df289c77e8a52906b53a40e443a19ce622620a9c00104ea20d439a94a5156620d4a528c210742072422d83cf0d1a555c00083a10392116c1e783cd0972529441a857718421a3418d87350a92160c487873f0832105c914854b07660c1408b952d0eba06549ec871310de041410b941702a651acad984ad1a6e219c3968c5a906b072422d83a1079a12e40008275294a20d439c91f5220920d641a81c90a96197ca998a02906b0e840e4845b079e529434683cd0972524418d90c50002152c13a83b30cbe1cf488285490af2045c2cb8489000e20d49049488906b20d460086a7224651baa52c1c90742548aa3dca1305d6275aa0ecc9d2a0d4b365ea8a189d031cf4375853105c930f65168499143120ae2d5882a9827431c10b95b4874300040e48275096615fc6098c3d0e721bbc3cd8e812b7200241d085492322046a740cc130002072422d8c3d0e7209d4377879b0d462a5c3d285730afa4c3c259854b0766197c8718e8107821a349668119283a1884437541daa520b5c02c95bca59b0b94966821b043e410ca10894b107257e2740c3b3243654b47408a3f144a522c52b4e819d021ca460087411162231c47b8bf727da207c9164c3d839215cc2be83b30cbe) (ReplayFast.packedGroup 6 0x1a72acbcd110aee1cd4611891115b21164acb8544adc30e74a76815d173d4b364ed8a2713861afc4d4516fad825b84b73498d8d5645bc8ab89f5077212644c689f8a2af287c8ab8a38a2df28645148a2d22de4b32b74c3a700353f7e2878fdeadcf28144fc89af13fa502ea0590c0adcb2bf426356e3944e40d461f507f89365b04b6f907f2dc31a34a2dd45b13fd41fe83f89feadbf1cd43d485771a221d6c64e845308b2565cb415635857e1cd461087ab17865444b1a892f121e2fec07a92f4a8b71a94a2d96dd944e28d46c58a52a8b727e44fb89f513fa16ac81c5239a8b6151283fd6c1093641fc91c944d8e6a30843d582bb18460c345e1892f121e4d1c0f592f5289a091283fd6c109361a4c83f93318f524cc283fd07f0cbe27e450289af13fa27cc2d5968784023ca283fc21505521cd461087ab1786117c83f81eb121d48e650289af13ba48e44f9548b94a626ec4f49239141d4cd699a8e4a8937126c4ff544d80f602aa9d7ca2f14ae56dc9524ab986462ae2742c9d313965134a244e6d84fa0a544c9493b9276386a421c20114a2269c9d78843127925963d7850d031e0b1c97c805f2335126e501849b2d82259434691b92d82126c4b2868d28b21ce4b6989af138e39b44f94cc58d320002594c00109bd2b865708f4892cb5b045948e8513f21ce4662865f13ea27f424c89649d0b5b0459496d5144a297c51f83d5125a22c48b78b8f14a24094b6c4cc5896615ccb6c8cc5214a41d2594c49b2d0e2ca450196c10d1a46e2594d63b0e725b04377865f13f227dc4fa83b91652522c3518e84ad0f58ec39c96c10dde126cb69968723ea1e8c19187912dba1a3450189af13e651d44e356dd8d4627dc4fc91ed13e95a1e501865f2ade27cc72b89c6ad03289451f949722ad58eeb6a8a02ac7307dc0d854978d56297a9efc50d0202182c38e4ef7ad02269a677c45f0d411c2651a8a41179a26a2303d63914bd126e30384b32d821c2434682bf1dee1bbc39c93df0936137ca2b87110f29126e303849b0e123bdcb60868d057e1ce49ef94a319de0a8437784b30cbe15ec987819b292e464c3888a710056540cb5383eb2c761ba41d884292d0e22c4b59563b89661bb4aaa83af2c7615240d8805d0235540e02b805b00b2341a8c9c6ef2325525e737830909b209329efc4b327bd3bdeb6087090d1a3bda9efd0a52a5e000429f83c30d42137497a4cefab7e086404f93df261d1c2630384b32d821a4c28187090dde1a6400082a12db256bc26f84e5005215ec04f8cef10c5464e54b91930f2133be39c96a7094a107c93983a70dda1524a6d8cef21eb46443cd4ef591f23914b5c488d857639ba431c01b00b62232384c6072d821a4c281849b0966197c34c800105425b64ad784df09ca15ec987809f21ea0aec18488631dea1b7c384824503c60e541ce815d0325218e25986e10a66574c1d883d10d4a218a87ad50314093bd630396c109661a4c28186990002139404f84df0af656bc01496d90542197c38e87b50612574cb5384a5083e0f441d385491dea536ca4b81ff0d4a43d4317449b842a5b0437986070966126c39c86ed0d32000415086212db7085437987390dda5a9c1d7939f08e22d8a24dc21505521bcc34c80012db23bdc28193432b5e2e5c4a787b521c2031c10a86f300ba0cf40d6849a9def197c77b56d9896615ccb65c4ff09bd3bde77b8a2714821a94b6556d7adae286255ac3d5095a2ad2b6bca2d12d228a28a2d1450c5d37de6fb8bd4ad93032c04354f5ac3653d494b5661aaa62532a73c3b9144d181e3038a02a2af0ee4a454607a2ae1a6400086072da94cc62848b968c0f5b04377873923ea1e8c3c891911fe21e2cb64847b09024cc415f8aed0e3a539c29e83092cc2011c2a2820b0c0e0e72a73c2151ac61bb4a73853ea6631a4c9a385092661517651a8a270772517231ac6350e815b561ec8a04a2af5b545014e41944a0ee48ab8e40adab197c4fb929113f95b4e3d28516954f02941608507154d2ad665e80b905122ad2b68c50d1fbd2efe1dc824701122efa5f3c3d517cd5b3e2d58d82ad9b23dc77156cb9dca2f52b64c05f008615d42198544ad8f12cc2be8354acb34644b2c56c584fa275a238c53f08e21522b61c0b90512095ab60ca9914015afe45d88c4ad7b0d041a19182ad77408c51e56b993fe1a94add56b79412272464c8996ad6b26d44dd89ab13623e044c756b393fe27d45d989f8ad631ce43cf857724424644b5986dd097634443ca8b312d623fc2b59c5770f3e0d52b58c4810a815abe0998194ad5b1a9451d566593fa27cc4ee89f92cca2652b55cebb0ec114f602f853cad530f5c6e156a780be002421b811b0a915a960f496a3826e011a910c5770f3e48841aa55ddabba5872b50c9e3138a31ec4c9569f8896188ab4ed52506a55a6e48787572d33066cac65697854e031ab4ac4810d815a4e24284810762016a7bac7a71ee95a4621a8056a6b31bdc9ac879aad1f52843a0526bab42030c10a926aad1b05740b38104a9e70adca79568b86820d0c796568984160e4a662ccc52ce95a1e45e8f989abb009c6ae568584ea1882b41c04308be1512b40ca33147e31f44ec415382a6016ab3fc739069a59f641a8056acf708b44e356798866011ab3bc4510a91515e61b923102c6515ab3acc3728ae)) (q (ReplayFast.packedGroup 6 0x40f48bf57498522264a92ec2b324ba5d1e34690e6ae8b0024110574388b21292ba0d0930bd95c7e39f944113e655bc39f971eae7f0dd450051ef884a47bc213573d8122158c264541d81221322091c4af02454f9e25993e6915f009c4574877895a21da935d36b24d5355e10a941c853b0a746ab51af8e5e46ba634c7a918d12cbe10f8b2e989b15f462651cd80d247329d8c16b27611d463a88d92ae7719945ea54918e7a5242b9cc73d10695cde3368aa8a6c71aec9b1538f843a4e3a875c30121d532661488c9885eb580c17a564384fe3262788c6e91e21537661494dc85a71cec169486580da21929f3d3e709bd485615d9214915f14144574ff9895a3fe266ec6f719b91ece39687b29d0b18b4742493b84f624ea431c01510c549ae15e926aa9775194a5d53fd8e6e4ff297ec6f725f92a4e39d8a929aaf19dc6ab4db18b7a36c2634c4ff18d158963009624abbb15f4aee553b806a590a607c28f181d2cbe3748b2ea9df0cd416e4c4daa7658723acc4ad18991d463ac8750a60701149814e998ac63a62296c52d29dd5cd619a9208951350fc5444ab38e7a2aca871c04521c5366e39c8d9aab8b1374ae254d582d653529d6c4b927594d8e37c936296871cbc5a152b18cea4ac265bc54d196d440617e9100a4cb0a4c9324caf8e6a32ba7bac5cf1ee958861059620ab9f1be4ae753dd8e7a4f7218fc739063d4fa639b93e8a8d31ce4a3454bfa97e3222a8ec16b2a394e3e37b938ea7671bdc9d9535f8dee4d7a66fc6f719bd4b7e25992dea5df1cd497752c98dea4b22875c21521d524ae1c2892aa3d31ccc8f44ca18e6e3282b90c35f2e4148862e49220ac3b15f4b0e52458e7a4912532c22314c952ae15194aaae2f120c1f353438de64d0a34dc7370d35110e221842e878f13741e34f438dea3d0aac5c2d72b153f563b2946682b305647ea403583da00d272fc2c31cbd5bce04885630f755b86034806b06e55b7e2d681750bd1451e2d58deaa28b0d44683498d8cc22632437ca2f149a362c51045a98032005c1394021948229644c58a1714a6289c352866b07aa39fc24c9147228a339c2d485ad119221bc1008020a29f143c38f86dd0a7e44848a7526987a249a2b4dc53f0dda0ebc3104f17940a27f44fc9441132a27742d58f171e31560eac189ea9dbb114c34e4375ae2e3b743d483752e515a0e16087570de65a6c10a871f048e0394870559788fa1092a7ec6f3055208546b186ed048e3624055523ba4763c62a4dd6e5095a282aa2dd4fd146940465078d8b140d3b761ba94b12e2e126c91c90110de61c6c1598a0513fe27f44fc89af0b5619b476e52398e6a15dcb6f9596a02348e480847098e12276a808d71709360d5436e87190e361cd43ad875f03da12e475d869d15b2117422c854500be0fb4a2d8eab05820afc808545b858e0b148085239ae2e0dd424d92392962516cb41949aa8b7555c70f945aa9fb290452c8a53206a21dc513546ba8d628d291cc3752e2e126c91c94fd2d07243c61081e703d6160448882c52c865b840ec523986ea48e296ccd8b13e941fe83f8a4ca47327f44fc944113e628144ca92d913b90dd6b8b879d0e6a2a5c743837506a21e2c377849b0e364d147e687192d623fc4289847b08423a1c24087352472160cb794375ae2e126c377879d0e321c6c39a8a971d0e5ac48c98ff12322308416282c7185e0dd423d84812d0600a4289875f08425be4a6d95170972152278ecf1d14515cce335866d13655cc633689baae5f19b431852a18b564a8293bc6ef24ed5cb65db8c7c8adf112c2b7572b8cd637da5a6c08f04fe2d32953c50f254d5ca64ff89fd13f2510450285ab1a915c9e4148f48ae4b1434b914ab59422282450589df132e281c55a89b098971bcc2868c4aabc31864af08540ae470b243915721ae1a0a144c8571fa94645ec624571d8a7a1e6ab8dc4bb0972015ab8bd71714055c663d7850d058e1c8ab8bc9f72e16126c4ff83d92daa27e475086ef0f461e4435191ed13ea14244ff96d52e2b1e8c3778718ae271bcc154871aa29f0c6c8a7841cae23003c4fa570f947627544de89a3002628828a4c3d522912dae5b5882cae1b09ec13f8996ae17280cb84c9f713fa528c94189f89c83295c330850f1c815c1e71b87409bcb27e44f9817d0ac20a14b83874b05da379444c85ef0bd216b48494de59bca27e2b83c9f90172383ab82c5ad15015c0e5288a4d07b2294ab80c7e526955a96b7f824704920c74b5256ff80f204d405556cf85921c7a56bcad7048d47264f889e12d9e279283fca2d14a6274c4dd89e90cce000a24dd6c109361cd483f84b306ae15f438884e32b8a137a83fc49b20fe5ac48e4487787aa126443b56f59d5607b434e51c9ad825bd483f868d09363a1c351865f13fe18c48e488b0a3cb27544e689cf23ca272ab7ad07f09365b0474396f50d465bf64d7910913e55bee5059109136d5be66d496ecadef26ac6d189c8adeb1a4c83f849b0e6a5b043ce8a971d0e1bbc6108c2f18460d0c7f8848108f648e4487875903ce5bc438b82c70052107cb79cc2b09725a9ab78c71d073a143c0c956ef8e3a03f428956ed801212ec9308548a4731cd43ce8a970eb63aec91c516f8e6a16044878c9d03d61d7283fd6c109361cd483f916f0f5215dcacbcd110eb607b4acb96eb9d56) (q (ReplayFast.packedGroup 6 0x143c8f7914ea13f28e452085af0b6228ec33086ab202e25cc5584af1947637ac520482b947622cc52043f79dbe007488c8a4d213e26f4100867707ee2bc44648ce887ef26f452c85ab1d3225fc1fb882a9a4705d42f643f78cee08041478e73101a207c691822d037a023c1fb509f949a29642d58e99213e126433a8af1113223244828dc50bda05d48ab86af2011455e3b983650da1427e5268a591056288434685ab095a2f8c64c903b09e2268c05983d1004e0b242878f13001251126ddc2910cc21b242f08dba9e3f3e0486790269dbf00745148a2f145a363e51a8c1d8b56198453542f5893239fc3358ede803b363c3ce86ef0e7e00748bb89d5139e27344e989c90cc20bd463596f685eb27548bb91ed1396198434696e71c3e1c6c4e2899104f23afc41f88991192405c364849100ca158c17a8ba1864a424a032c17d2dbe424c0468c1d0f7500766c786fd1bca1cf428d8ba100ca284450586610d4a00744d88845968e430240dcd891f89007650886a523da281c25686610f3a1bbc34696e71c3e1c6c4ef899704f202e4047903d18de167c1d98e870f2a46443c583231fe2095423d882f08421fe400e80d880cb2e843ce86ef0eca01945268a390ef62abc33084ad23da455c40d92071375206e51c84ad0cc225ec0d9868d2dce387c38d89e9134209e405c8c5b1be243f46fc881b0fe221d41dd83d72042053c813406597421e74377884512e628ec330974d2d5a286cb7d91090d1a5b9c70f871b13ca267413c817d193220fc44c88c90d9212446dd854b0ac61d7c84982e700c936ee0be808f18ce17a43f98f8101ba055478f4c99903e3262422cba10f3a1bbc924883f1132232488c8845137a0a3c10091090cee392c6dd86a9092e0b9c174875f2012152cb6f48458f3a1bbc422855f0ac650c45108d8b0772494c33a86a30d52228c4558cf11542216c80483491706427aa18c79d2dce387c4f589a3275f3efc81e83230b3e2a5a422c79d108a28846c593af1b31211625686ef2dce387c4f589a3108a356a9d7c59f0d463a1a422cfbf0b3e2112924c79d1ce6207c56090c124a626f45108c991c3e268a5d0c79d0dde28a45178a2d1412198435294311eee20fc44c88c90d9230f4b738e1f13c6266cb868f1d2492152c3af82e71ec60c94849812f17423302924c17d2dbe17a4849859f05d249243ca51c38e7a1d6ca5a875c9b1f363c4e689d3238627626d6c6612521363e6c797031b5a28fc52b8a33142a261ca4b93ae9b1f363c88c8a56a7d71a9488a4e2b91ee1ca43f24d8faebe1bbc7158a3b149a2844adb82eb0e9623dc73b881f249e363c1dc8a2114ea143c4f582b50e3e197c7274e2b9c5623dc9f5576386960d3464256cf8a1e595e34696ceaa970d2cb2b53af94be507c74c88b31c9b12b43308d4f07ae22644828dc50e1e2ac26d6d7030f6a3934aa585610e4e0f6451d941b142246848e393af134623dc5108e1f1b593936b818a59146a393450b57619c6e1d2abafca2f0e52282471b8a8eae031c9cb805751946a294c81a8a5f0ac251948e057478e7a045c2a18f4105c55cbe5148a2d141228cc4f18a3506ce2fcc8e3566987b227bab16d62d14693f7e286919a9ed7271c4f983750b9228144fb89ff13f2167ca2c87350aee1ea47ef875b0ebe27743558c9d29620c9c8d991ed08ba116444e89af13ea0f447b54fdf8e6a1ea42bb875f193a2b641ba85cb0de60aa4b688d631fbd37966f28a00ac6b10840b7848b0bcd45ae0f081dd03e206c242fc6a51596230442f97469bcb5d446f289ff138e5134b1d944d05760dd42cf86ef0e7217442e987a525aa0d04b5c879302de45aaa26d635289937964ff83750b3e5d444fc89c7288227dc4fe8de52cd252645028ea90d562d8c059903b17c62414a58876aacd31bcc1ba859f0e7217442e992d5069e35bc5b181f901661e4c27a879d10ea280cab78e049bcb27e44f9944106ea167c4ee8de5140a1aac1938773120a2f8c6738d4d2cd22654ba7972f135d37964ee89f306ea167c6f2975d935e5d6e35291b29bcb27f437789f913ee40e44fa8ef117021e742878a031bca26525becb7d12095d66b9b89b09de30afc77857578dde1a34b7382b30e3e1e14ad0850f034609b4137821d018d5d566e48d98aea705f482b51b38cc246caba8c93d14015d1e34b8cd7085d4e6e158939aae7f0b143468722abd72c14af5493d93fe5cfc49e85c90b3e510450286ab29623fba65fccbf0e315ca60149136ae3f35f47a4493d927a27fab59ce1f144124f6b9f893d2d665ca2b73c6f32e8d5ace2e985d10b3e27dc4fc89fd25aa5acc1638e6f0a1e40e44fa56b993fa528c501956f20ae1d02b59c7a5132a5ae4b598c2303255ae6a518a032ade31f45db8740ad6730843d287390dde0d043c981f50732244401a845328c23f7e2a38da916613f36712903d1e052bf657e8c7a992331f44d4498d935235344f8493dae7e5c7c4fe89f3127a3244502898d2e9e5b9a648ca030b3e1e7464889dd1fbe3f34b34865f24bb36ccb594c9193f227dc81c89f51c3e26bc3528af4927b5c7c501972913fa27cc4fb94410b3e2654872854b0e6a27e4377879d207a1d7c4ee82e724ba26bc33682012d72324449e574f8a1e009c3468fb50bb605a40af8f26ae9b1a946c5574b800a001c46c503d98da) (ReplayFast.packedGroup 6 0x379439e80210dde1e9419c87952cb233c42cf85d10d46382c3608dc503ea308c72084ad1b1e29344e9897b14a227a48f68239143e26ec84d8e1f10ea4f8a720ca2f12de070c4e68a33136a08e44f14d8f8f4a1bbc19c87950b3e3afc3d286ef067233c43518d8f058e48548f189ef282e269a6c7c7a5067239bc1ca839b05f6064c8f18e4098470ce43d287518ea22bea010cc232e0658b401094652505308e00e86fd1bca1eac61082fd15f6308c48781e7121a363c5268a2d155e41fc8f682c52a76287c1ce83371c3e064a6c7ce891b1e28ba744c01d0dfa37943d58afb1842243c0f3890d0a9612b474489db28b63b6413c82c7201e26a276cc7ab15f6308448781e7121a0bf49228c23072a0e7419b8335019a247cb7893810a1e1b6c391944508322a22744c4ad0f562bec2a585ab20720b1c3a88323257a3a244828be32b053a2616382c50b564af476c890519ce3a2496e50398f562bec2a582fd072a0e74191816f1db316ac6b392bc9b673b644824021ac5a5c0c00e86fd1bca295c4ec8a5f283e261ca4b9039144a36ccb349417134e0b1c010914f1381008676c8021250d505e2568d4d10ea2e4cb21514f8d1a58b437e8de50e7a3904ba7871f229e1b748a04db394be1bcc1578b6d016630ec6d98f44a4931c6416385129b8b0abc4ac4c97992e37aa010c4ad04fa19b46aa86311a9e02ec45888b707ae2c9c3e5973d1b8a2ac200ec6fd1bca00740108a3b24920fa471b9670a493008451d8a412c56008452086fd1bca0074613862511461f3c73148b38e7a22ca032c9031bd500860328021145e2824bad89b4a3931a9442fcc6b1b45008603286fd1bca007401083e90a36217c75f8a4c90bf49248b7866123921a9470187290c6a23dc47c88fb00da1244673885f0f965b7cbac5249941e2abc8d989baa39315848b7c6a51da728548d989c080cb019488c8a2e974322c45544ab580220b92032c4ad003a0afc37e8de500420fa410b873d156a0194a12824703364f74a898043022e4f64b7f81951e4e091c0448ba10992219c73b8af711ee54825d0d5632a0a19845df4065895a1bf46f2801d00420fa437782e7174201943bd91c114a1019637e8de5003a008437783e905ce2e840328ebfa3c6295a032c6ef1da62e0428786a52ec2198450a89ef134e0a140be8ebf113201942f74ed38cc24a44baf4ba1895a558c35291ed2a0a2e042878ba10ef629445f3d17b0e852e8633085610ac628544f789a7050a05f475f883f11920dbc5d086c8956b1bf46f2834916c60fa410b873d05ca3b4caa780110ba250fc9ab91412a5a1a8c8a78ab51b1647b45264ab59442289433087291e210fa610b873d06061e743ae875f1d7645bc9244021803a1bf46f2873d00425c0c3da962d28ca0fa45f395350ac21d044788b1f156a3c3ea188a5897cf085c15486f321c225349a392750022090417143e9ac5a5c0c3da8f0f0de60fa455a8a591b5a297a55ac5ab15290fa625694651f95008637e8de5003a085c39e830307d2362431083ab0042544c08b81112b6a0674667804503d60c8c34d875d0a965d9ca35835b291601842528ab5129a02243dd8867163e2bdc95e8a592e6e270a55ad48b2ece12b416090330e2a1c4ca0b84252392516c55a86a7196a1cb45f389b2a8d7008437e8de5003a085c1f48d8906061cf4a8981112b6a333c1919767033a07ac34d854b0eba24cca7e80892d06197ca355767941228d43d989b4a8d71eec785886c9cc72c7c71e45398f6626ea010c3e90c421bf46f2801d0606085c39e82bf284a091c0cd890f2a265244b7f974f019e008466783232866228c31286610a6319d451043e98dfa379400e8303248a1bf46f2801d0606085c39e83e90a7251aca898117022256d40ce8ccf03d60c8c1ad869b0eba01642a58535291614c410b933b0e1a25340448e630f7616ac4338a5913862bdcb9b548ba9162932731c7bb17c2219c43683d1163e2b2c1d883b32586296473189c28a73085c39e82a90de654b487084b92cc10fa637e8de50606085c39e82bf284a091c0cd890f27ba544c34d845d08a6045cb7f845907d214fcbb38bfc87d31bf46f28117097251849a485390cc2453c1f44edf8ed61c9c76f4be1895a2f8276fca151dbe27babb5c2bf0d1a4db2bb4c19d03d24912787d62d2e060afc778871d0a2639042b0945b07b21c9c787562dac5a28baa9ad53514bd5d9e7d185daaecb295cbafc96914495b5eb6b8a2eacdb25a450355ed895a15846ad54b5848e5bfca895431942e5d6c4e152ddae6e263a924d2452b693bf63358efc8eff2e2c00391891e06410c3bf51efa1a6297a8abc2eb1ff9427e379821b04dd3e4e2d592dc9dbf297ca0f92dc9c9b36448ec4dbb87aa3e4a622c1171bf930761758c449167174c1a687949083159cb3643f785d60dcc41e884116ae391470485e10d9d007600e83f712b627544e789cd13a627244ed90410b5622cc44c8dbf1c990fde1fb8a0b1422283c00e8c1d142d20ae0bc85e887ef3b7c00e83f7147628e452086ab1b1620aa578c89915e216c42d78a812bda2ac2578c905119222648ab85ec90570fdc51d801d14821aac76f96fb1472290450d882b120a2bc42d7859f0366232444c8a3b0d5625cc84f817b0ac617bc245914f1b7626728a7c68d0dfa379439e80270592)))) (q (q (ReplayFast.packedGroup 6 0x46f44c855fb941657ec4ef55c7ab8e2752bc5d63308395e1e37996f0af0b06c49b65771adfe0b8ab87ce2526ea5d2c8328f0325da02e4047827f24ad35b63938d6cad372fcc7714003942226c44e4800313bd5a46ae188b0ad0b28245088a0b23da281ab40ca3f2aa328cc52b91ed1449004e71292ed26ea5d2cb2a801320c92b8eb9c80c715c5354e3938d52a89b4bb46428c9527023c0c6079064a693016495cd0c52921496e05c8996a217442c2a14f6b80ba018439e8e0b05ca0b740ed81110219323e51f8a3313b22d344d34aab946a29044f889db18da26a22fbc01d0dfa17dc49ec93d1ed6271ca2694588bef007495c85c70b962aac3d78c8f0bee15d42bb90c52abe427e10395d0991f007495c85c70b962aac5da87af0b3e2becaaf962d2cd20cd4b408c8f0e4e530c256909f24b6528284fc7af2e320b1c0c7850d23361a4c0ea839a9fbf0b14aa84f73858e063c7ef4bb58f5e433419982af0bfa0e6c84f81f12b412aae00e92b90b8e167c39e8bb50a5e15dcb169681191e2aac10d8e8905c92ed695c859f176a4d247b9962d28ca530c7fd900e9ee74ae42cf9349176a00742e383eb0e7a1ea43af875b05ce0c0c9928453243a3dcc71486db0dba3f24bc24f739ee624148074f73a80639cc673944924a6286c4f08c6d133138a628691b10d261c62647ca59148240d45138c6123c23dca555d62d152a2aaca614bb5803a4ae42e585c70b3e1bcc9a48bb52abe58b474494652d02318c714890526d639ccb2c8624976b4ae400e873d0f521d7c3ad96d1264a114c181859f26921a9c10d86f3003a172c2e3873d176a151c16a8c8f2cb23ddc535970ea69340d4a084e2998c624144818ce716ae4d225dac4b9097638a45da93aca8bb487ca2452b9803a470ca32962d28ba5a04a6184ad2572152c8e052b9803a470cb16968128ba519495c873d19125a4436e85430a7e045cbc396ff2d361bcc36f962d2d020b14b4282f72cb95a16015945d2c5a519439e96850cbe5dc499494ef04ea574abb8c0452ee15e1e3d7818f0a1a185ab48c01d238658b4b40945d28ca5a44b4dd6592d095a4600e92b9238658b4b40945d28ca1ebc162871b0cbe5a16a6184ad07b233845105623ac4627929e8d3d10d2d495e00f9256ac571c9c5fa54c3ac5628eaa50c3d913454ae600e91c30e7a4ae436e86f32c5a59a4b40946528ba1a9cabd8f612d22240c3a088bd29414d269a48bf6a57300748e1962d2d02530cb34946528ba5a443a0854b191255ecbc392b9042e1cf4b4d557b87b2575aa61c01d238655ec25c94c2aaf700748e1945d0d4e5194b1696812af61cf4a96978b06460d143b6890316ae1d042a596850a7d5e2e39e952d2c3e00748e1945d0b2e519410d962d2d0255ecae986a7003a0eac1d785490a7e152c3a088f711f2339c7228bf72f16596469e978d87b226f2bc5c2b3191e09c4a9880110c125b42bc4c3d914215e1e353876d120a240c6738b5717ee53fc9a4cf6d28914ae625c84ab269223bc95c88da976b0c8c46c894b0016236c1ea866b17695e1646c894b0016240446d88f529fb0f5433594fcaaf700748e19783022e1cf4b1696692d025194a2e96911cea152c644957aad2323dc4788ce7163e2ffc5fb545d94b21984a2e4bff8d4e2ffab40ca570cc25a02b34c9f12cd227aab40d68114ad55eeabd96912b715e0e08b873d2f030d1c6fe51c38e7a1ea42bb8d1123862bec183932508b22b6430c86132af614340c8577f86721e52732ca09146639944e6577d93aa276c1ec89d8a47f1cf410f8119010e0b8c0a0923eaef7044417057798e7a017c02e811700ae2acc22882328ea31eac3a8577786b25682bbac1a303bd5dce4ec8a1500a627ba35fca07132e26c435f89c8aee306848b5529fa53e380abb7d7211b1d5db6212842308aa1292bb0c9f3135e32d44ee575fa4a6287a8e6d1cd0bd95d3eba78af8aeb727d482e89aeae9f2e7c5b1573397164db2b78c2b319fd5a0e4fe89f313ea26bc33d8994acb35ccc4de86831441363e1938d8eab6f283c528921f13a5450e2a491430a8554ee64c8904aa0b285488489c0a9fb0c9c5da54d1a57a278a254c53f09121604254548b88460e94789546ba21226f286bc21b068a435a5dad4d11769516e6d189bca86309ec14189aaa7c7277c88489aca5bb1d842309324a57b27ac4f4974d13c14a1e13d8254a42b16048a7d325248941fe2f68ba31bd540e60a080b0a01f4b0c6f595d6981f19b46074ed994d6284275fc9df2d0e26b2744c345068e557a720c1f503bd243622e83ce803b1bf46f2873d003a00845148a3b121a1bbc3d283390f2a308c4598cf10ba255c451f86c1243207d470188f719ce5cdc4db82c51c3e0e6c6cac395027a064a486c021148228e451d8a29003a1bf46f2962b184e1eac610944d05fa2bec61289cf0b02243c50d81e7121a279400189b7058a4d4470f839d066e247a6c7cd950ed9008600e86fd1bca1cf40108f6705ee0aec6c787a5067249dcb9a8395039a4d926c7c021003a0aec37e8de5042e0bdc1238089289a363c64dd62d2e06296452b95b70f762edc64d4d8f803a0084a26962d2e060aec37e8de5042e0bdc12380891b1e15843dd886d15962b026c7c01d0042513437e8de5042e0bdc39e8a5f283e525c33082dd064635d2010c01d0dfa) (ReplayFast.packedGroup 6 0x32246f784b90a7e2d24732c3a7022e388632c8e0b0ca537be34486f106e934d637895e4982701743614b5d89725322571c48108fa194a49ec73d1d0245e40d546118caa121432c437587ce006432c4003800600742e4837523ea0d3439c86ef0f461e443c586a32316470c30885090e321c74346893b093e184c30d86990af200040c880f9083d24ee1a6834b2ec632548d992ec8c23007400185c906ea470c39c86ef0f461e4435191f5069a462c71486111276120423d95e12d02152c2ba8579218a5be4609819b2cb24a1249dc34d06965d2caa58c9523da4dd2308c3490e7217243c886a3069a0c8c20d848108f65784b4296810a9647941758e0911ee207c410861113c63c747324821ae425d22308ca75276a089a2fbc2c115d9106e1a6834b06464194aa597630efe3cb49ba88211c490df61a6834b06464194bb1877f1e5a24ec97642138d1a0b2471041af8566435a056c3d91441000e00e86fd127a007400187af0bee1424b9f873d015a085c7b382f705765cd49b2839d048e063cbb840ad803a000c3d781af0bee1424866973f015a0cdc19a955f0b8e127c309861b06fa152c0c787230cbe084cbbe41af8e7a2d72056c01d00061ebc2fb85092e7e1cf43a886990836171c2e5955f015a1b7c0d78611000253bc994857508c21874b1996248c231ebc284973f2e325ca20d7c73d09421804994909f257e011a056c01d0836172c00187af0bee1424b9f87510b8e557c34c90cd2efa1c6438e865f00020b1c10980290a9606bc10f9529015a574c3088da1031a40720d7c5c70e7a06bc7ce9273252906be0d7841e8837000c00e87af0bee142439e962f265237bc001801d0bee14243d7962f26525cfc3a897390d324334bbe873d0e321c7432f841b058e084c064854b1de6184c24f96012abd181ea5089a6842758b401482132832530ca50972d1ce9084e52b94210766181a0d7c4a12855000e00e8003035e084c57183231a6a5194a9a8f0f0d4e3d84bc489071c8a0f64a2d4d358e7a1ea42bb8bff86061d7a5b4c2ff05c52b8e10981af000636dc17383032cd254d4a32874311e22c7c78788d397fe5e222cbc66d1a79084e0d78003003a17dc28493310de60aa4bc1871f0cbe084c19183451d12171c24f859728ca54c441188d314b2285c8e489c291a70aa410b8f6112062d5c3a18e7505ce152c12394bf0c2a006469a80df15f1208e52f8a150f662702109c6f3003a17dc1549331042e09c46db90c705fe12840ce9275018254f41df84350d3257da0d7c003003a17dc284868d2f0e0afc39187a92cd258b40d78323042651944118a591482285c4d48661050a319c8e74823a89a530a0d7c003003a17dc284868d057e1c8c3d4962d2f0e0fbc2ef81af28ca208c52c8a41142e19843528c671162231c6e186c907a20f5c2458865083a39f447b48238d1a142415f87230f52519410b86990e7a55ec7b0890316ae1d0c73a82e70a9650946eb819b0232574c9ee83bf0c231284234c43508c106be284868d057e1c8c3d49669147e297c50a84ad064e5194a1440038bee007400183230c2206bc109882311a611a4a0c48238e7a1ea42bb875f0eb63c4499282d508a651842a341af8c22000c19185f7003a177c28d978f0ade208c0d7978905d649f249dc2eb040224ea469ca5714be5dcc4e09497105a19b45b44823946a290450b89f113b626a4410c2eb169915be51f8a5f130e28544f789d9134e323c7a482e910522c9c77b856f2951084e284802705925a341ad8061042518460018323003a17dc28497870c225e3c2348f0e8c2317dc00e85092f0e000c19196d118961ea432f946508d2296450b8a5f13b654544e144698d4e053c393876d1206241c5ab8e451dc65e2417596f6829f3b4c52b40038bee007457180032f1e59a40a7953528325284abd872729861a9c7b08905120e36447228f492ded053e571801d0bee000cbc796692c5a0fbc2ef851b0366053ca6184ad0e5a11a4abd942888d31cb450a8fcb17fd053e52c8a411316285c52f89db13521984b9082eb225a2f341318c6d077615ac41088231c8a1fe4234814e8c17234c35e41afa98659a4b168c8f294255ec5a6927c8007000c02e806115c617dc00e81af2c5a5e4c109c5090d1a009cb9282c9226e18448cd41af80062b8c39e801d0bee1ea42bb875f1c3e0c142cb8213035d000e57185f7003a4eb4bc7962d2cd2182c32f868d2a6a5064a50957b0e4e530c7b086a7120e000c72292932ded182e00e85f7275a5e3c57185970c16557cb9c95312ba5323e50a8327191d54c624f83df04ea54c2305c73d0a12017c2e581172e7203240b6911f0e32182c30885412b723584bc553ad95c617dc00e8f112c5a4eb4bc9d535283255eca618727289b12b4a14cfcb1ec14eb6346802705925e12788c7a92386387c2e385cb28992b8e39e801d0bee1424379978715c60174a1480292f1e519478786a71e22206c0634f1180c2007428497870e7a4eb4a9692732916197c788578f8e7a14243d485770ebe0c1c99284a1220d50a610d873d2da2312c3d4865f28c20b74a9682e728ca50a43538f11aa0a3c4450889d519a226f2571c5092f0e086c379978f2f062b8abc8c6212a595e3e284978704361bcc15a81ad04dd40e681c82e29557276c1758aaaa37b57ec7b689c5139e)) (q (ReplayFast.packedGroup 6 0x195c13381a7010e4bc4bb3808918525b8cbb38d69095a399635396fa9ad35d9c26486a71ad2219a621c2c712811afea3294bb299e1d0447894dd163e24f43b6876f07723d1c80e40738c86018403980030de2310c19986bf09022b8c23e94c48d7f01cc321943f00061bc435f873d0a9204647324f1b87ca0ec2621c0730c861cf4a1f806100be54b41ad46bfa87e1cf47c9933b29c2016a321c73d1e361afc3738c430c860464498d67712611afe03980030de21afc19b833529191afe00186f10d7e238e25c84bb2bc91afe78d800322e21a1ca5d869900e65194344873d0de23a040cf91c9022e046416a948d2bca0d14a9294910a96238c35f51c980061cf4740807322e2435c78d85490a8611447a0843927fe0e9c8088be4a2e33c6c03980030de244b44b0917122eb12e425d8ef6a2e3045c39e80031d025d1c2a483a7165d44b67108b9f0f16195278dc003225a1a1c78d864306ea1604498512d80063c6c30f86430b0230ac2528931002a006c21083749e3701cc78d8002a1af07ec36150cd8d4e4f8a84fc6a70e5a1a5cad98e109e371bc47c98ef30de23e4c78d873d267654b416c85492bca0e9c5f281fb202307dc8224f938976087c99d4f1b8e7a1bc477b84b926760b642a483a712c13c3e064819902d93bde00c801b0cb13b4e39e853f0a86045cb748e208b073d0417040738e7a01cc3a89739188639942c14ebf87c64bc2744cd8d2975399662180030de250fcaf29105150f0f945434c439886000a2c1c00300e61d4439e97390b0607242a586f12bca5de425c80071d02399434486872976533c73a88f111f6537458f87cb127a0ee45148a2d187a1c12732c6f112c20f84a5d94cf1cca380a740c2171535399647b8e730342399461486249ccb0b140d2820903b136de3d58f588b071cf400186f11912190c2c18d352bc9363e90389c09b1b533c1738ee311e2537458f893d07723c6c514493d94363c6450f46439912000c373861f0c860dd43448f108b07322400186f11de601cc644873d00061bc429f8543022e5234af284a90e7a52441d382f913020b74a9486992bfd12a63d58afa80e71cf400180730952187c41a805a895301cc39e84a90b065ce4a1f91051511160e6c6854b000601cc378806100be12a43438c170d461844571873d0b0624f40ca8e811bde1bb42a493d9043e085c7938a890766363c51a8a41142e27c44d48d372e4202e47064d8f8e5a363cbb7949b1411363e4f189df1da627a2254c07300063634b9c84a907ca006a254c4a92e72018402f873d00b612e413a9105076112a6001806100be1cf43788581079e3a04376821f165e5a4c1f2827509513636039873d1a6a322402d46bf98521afca6794f51eee40441dc832728021db269ac06100be12e413a853e8d7f27944f485ab1d7d003e51a8a2713b6270c00789a880e71cf400180732e721afc621c6e70c3e0dd48829141003600546c646bfae72000c3788d8f00e61afc2a597390e7a000c37894652976533c73a88f1163e34d41f384b922f21bb46ce82172c3619d46218db69a6b52eca67854b1cea23c458f873d00061bc44b086891a6a12e48bc86ed1b3a085cb0d94dd077236deb9789cc8d7f5ce400186f10d7e363e343896107c257924b0c6590ca607e436146bf8e7a1afc1f383a7097214fa35fc0732e721ed439e80030de214d425c949122f21bb42a18041042e45d408b93d91e6a001c4c0802d25d61afc4b096ee93031bc434481a50cb114d669a800280e7000c03985350c3e190c2c09517094a24c41ba801b25e1190e001861f0dce1cf4644853f29920dd400d912125e114d6039873d00061bc47328e8122f21bb459785350d0e0f8497545359cca000c378873d121e3a043768b2f0b0616044988073264a36dc0579179005a0f3c4c085350c92190c1d38ab30a9201749ec819503fa079c3ae871101fe1afa29ac90f1d0214d41d84be58d8653124c0ce6500061bc439e890f1d021bb459780732a5245e42c0932513024bac55983d11b1e19543518f7720222f947c94d8f8a9607c40f787530e3609e46c788e391c630a435396e29b1f3ddc6c78a0b142e26c4256872d240d363e5f2877b14a6363c4f44be59eee5bec74484ad17ca5b72732c0030de2322473286871ded399600186f1191201cc779802d19121cf400186f122f21bb41aa8b491cca085c388811127b21c4c05781030d7f1afc78788e2a03b1a9c5294f0f8d4e4b3235fcf770d7e3c3c7c9c77b1472529c4dd4f0fa59a1cb4b7d91711d1101ce001868900e63c3c373861f1e221604a8b84a51262006c00a84209e231cf4644853f2992006c00a912108413c3e03980030d121cf43788f0f1d021bb459783e1130219640d28ab29e1f000c34486f119123bde7328ef389725792769c9e513e227144c9953b1e312f962d58be49ccb1cf4376853f169239945974def85663d92039c00300e60dd4498858119110dd630f88db11ca249461288d880e7000c344873d0de237bc2a58581079e3a048bc86ed043e0dd40398981921e14d629a93e880e7000c34486f115660ec40d283d10caa1a8c0399011141101ce7448073145228b451a8c3d13023e4a039ced3147201cc50f4ed39b165b7450d961b0e5a4d4a744c9e313d2362c4f04be597ca3e4a73ec72d1ff537be344873d0de2) (q (ReplayFast.packedGroup 6 0x16c08c94bf05ca152c6158d6906b517fe00180af0c3e01cc2e385ff07ce190e3218b9f21ae195a321cccb0c864c42665cf150c875ce402c45ff80061bc403980af0bfe17d42e3861f0dd21cf428487190e3e1ea4665801b023248741718e8f0872109c81986429997109420e801506364872471cc6d13411c269e9805685af116c1e740af80e60b5c0b581170e7a0b943758003015e01cc16b816b0ea2172c39e87090d121a1c74491be8e1301cc16b873d000605ac08b82e5165e02bc3a8805f0b96167c378896107c20e9c83a854b2ea23b3ca674601893218d216bc0af00e6000c37882d70ea20ccc19a948d1e2a120ca62853485af000c37888e300061cf416b869900021a1c34480af00e61bc430087092bca0464a5d85db29323634665938503551c2654385da8c03000c16b86890e7a3a040cf8699015e01cc37885c7291a0cd4aff86012e725792300d0c5015e000c37880730b8e523419a87af0e7a3a0416b869900021a1c344802d0cbe167c7a083a70a8e044402384610c021c2410d958b1ee60e640ff8f29001f40d40074f41866a1cf46a1c3b10a7617f621a823285af01cc39e80030de214d489682d70dd6350a16bc0030de201cc29a912d291a5ce45558e21015e006c2ed83a70f5e0b5c1cc85fd0e310b5e00186f1015e1cf499485750a8e0b5c3764ef3942a0c9c4f7456f93ca588c27845358906121c32940af80061bc429a8f931de6000c37885351f2602bc039873d2a5a15bc02e80570d863d1c7a094c49e8f1cf429a8073015e15bc00186f11f26015c4b08f41874e41d42c09325237d259633a8a268adf000c03986f11f264cecaf285db0e7a1ea42bb8d11264a562c21a85468a6b15bc25d84b90a6915be03980030ade1a1c344865f0e7a3a042cf952d12ca276c4e289c913560c9c3d949659a1e51944b28a8f1412285c8b88d9c9a3f343c4b287428adf15bc057807300061bc44b0949900061cf405780730b3e1bc4a46811702d65d446ce890316ae347c59782e49a3f0f841d394cf1fc641d22b7c0030de202bc03985cb225a388439e8e81291a5ce400d839f07c20e9c555856f033e54b434c946500e6167c39e80030de2259468787410e86152c173854703de044402385ff08c115be00180730b961bc4057948d035e15ba555c1f503e219522ffc5f90bfe1c624b2c8f711e239cc58f8d9d146a208e9298a268adf01cc00186f10bbe1cf4740859f0a36208c38d972504f215ba411c5df0b3e000c378851b0bf61c7c13c82c90adf15bc4118aab142d208e6ce89051206207c5f18b572d6e46f47b689cc8beb17c42fa8718815f01cc39e80030de201846658483090e194c344943f1e8d01ce03991c3000602bca32861f0dd21b9c39e88230f5e3d644b2893100b2015c477883911b6249444f93750d861a9c33b84ad2622570c34388c712065d2c3b68d9d254a374c83d81571a3d259639e800300be016c08c883519125da4199857918563d9c7a0802d12ca02c4b644823800602bc03991c30c3e1b9c39e88231262016402b88ef11b6240436186a72622570c32f8689118e34f4976482380e6470c00180af0c3e1b9c39e805f00c2016c08c883519121524191835b090211f48e7865f0d1218fc9708822a39f1bc432b82610e36181438f51c99482276c4f88f491351208e41191c924fe473c50b94751385473e35391c9aa0a51948e48a1713b633444e151c999e61db28b8c90328022d5c1dc8f6d140d453e1dc8a1b18fa26627a0c49f1d7d02be001873d015e50fc03991c30de23d0434c8001150e2cbc3764f4180e6000c39e80af287e0184378861115c614fc2a485750232016c1f283b10ca611ec7a08f47aa5a06aa7a0c6f1079e354e2848425038e1c7a648cda313852f9651a8c9114812bbe862853e815f000c37888e300e6470c00180af0d321a2439e86f11d0224c40cf95e515de4ae402295ff05f2523408b956d17c92bbe03991c300061bc449895e5015e1a2439e8e81033e1a64343865f28ca2bbc384821b1a1e2f9408b948d1aa6152c86281ef03fe1d044788b1f11f2391447b8e731e821b2a6a9c73d292214fc0f783a729592f9637889312bca1a2439e8e81033e470c34c85490a860e9c8628be52a4a0b82577c0732386000c39e86870d12197ca3282e70e12086c16b8aef0a92152c2148d0f0e8a23dc47c88f11ce6230458f8f411ed1343e52f8d0f13dd1c26001873d153502be03991c30e7a000c378917512c23a04498801b1da60e9c1f085750af243145598549015e0174896914f0d321c243d795ff26524d440cf470980e6470c34c80030de219540fa86a3218a152c39e91751d0251942ef851b1e8e0b740f7821b033e4f648b8802b03be09e4384856f0e8223dc739881f2d6e0bac647c9cd24a6272a2b7ca5f13de2854193856e8e131c2464787451aa623dc40f82292c125ada647cc8f13dd45c616493de9e8f000c378805d0e7a3d1a8a7c05d1d021bc40f881a50d32067c0f78f47ab161bb27a0c6231e825d9c1dc86a7144d3d067a08a35206a39ec5134f418ed23672687ca15064e208a498c73d023224c464443ad9e820eb4321c0431a1d01ce39e80030c8601cc373861f00b60464644854908a23d1c2cec59d028a49127a3c6430e7a01cc37380030c3e016c08c8549191211448a74d698646) (ReplayFast.packedGroup 6 0x3f7e259958524613f4e165871d0a06520a742ce8513a90c465088a0f2cda282a03dc7a500f60c4471ac7390ba22e9a188c7390f4a01ec45c8f09062238d490a80370dde001471290f725da3f7c781937501720a247e9879306724b527e9c005000e3cb439486a31fa63bdc32f86870d325d2c0008499003e18d4364854b119248c43fa808901b13f4e351863b0e3219dc28190c12e962e3c24c90b491730d04996407b9172362403d43118f4a308c1884e358ae613fc2e491f5244a1f6a491c923015101ee39c86ef09661bb43d288b9010601ec2e88ea50f2215ecb76407b89661bbc3d2921511721ce43768083043e0d5c03d8009006e00148a183410b921e4c7e986a303ea38d438c8503247138d62598cc509ce139448f8e349173485437784b30e7222e42e8805b086e462c8d648b9806e3f7c45c4dbb8cda36ea7efd2150f4a1bbc39c96d3067e0abc3c98f8d2b1122e690a80370f4a1bbc39c88b9058a39bc3ed85031fa6389464a86c11e064dd4ba587910172167c9684fd3858a1e9437783411fbe08243ca839b027a3e9245cc7390dde12cc90a80370f4a22e41a0805923ea1e4c3518fd32473596491c89bb137a26cc4b489b6a47321145108a4d093243043fe86c89fa700dc1e08503111a4e7245cd2ed1c4a32543608f032e6e1e4c14488b906463f4a3f3c33f055e1f9a656c3d525a60a2465652158f4a1ce42e98343152d473e29a8ae30a9146f610c8a9aa2e30f9c7105039834e0acc7468ec09fc71ea438c4d538de218441f1849f1aa53f364fa86751d113e4e4e389f713e6277494989949ecf1ea491c4f4793e626bc5018cd1138d3d064fa8683135d3cd657183a71c4117fe3788689034e0acc9678ef722ea19643c583a71d8209b437285ff08e12986530894c9d1327dca208ce199c227d262cd5fb141117fe38d85fb0e3d167600d801900b21b0c32b43e98a9214fc09c96a6875b000c378873d00e60fa42e9834d1166462c8fa879d022e0d342e9805f0e7a0b9410b83ad05c10fa6039859d07d20d24b9c80730b3a0fa41a4821b049e1cf400186f10bfe31642e8877f26be1c4c99645ff8b3a0fa4127807300061bc42ff85d10efe1aec02c81a9176b187c32a459d80e61cf400186f10f4a0ce4611918b19e24cb48fa8d9b0b3e17449ad93750efe43dcb2a8005002a3cb425685611c0623dc47d8e7717c61f2c3dd8d4d1b3217a40448e2511b205bc28780fe87d301cc2ce85d1176a0fa26c6ca1513822894528867b134d0fa6039859d019a000c1f486870d1200b432f85d10b3e02bc39e8d8d0696518402c932d0c3e1e7438887131d025114a368e89145a28244da8a190cf6266a744c625159623e490595b69b1b43dcb2a8c852e964bb4665c49924a61ff472543e980e616742e883e9176b00141a597388b070b044a043e980e616742e880af0e7a000c1f485830f3a332c321c34b2659160e05780730b3a0fa406685d10e7a000c3788ccb0d760d2ca3080591f0a33c430f83a70caa3a040d2802d0b062ed432145838e7a160c2a34bb582223cd435f91511769332e87b96551b1a4c421f4c0730b3a17442cf80af0e7a000c3788e6b26ea001cb2a93111dee006c00a87812916332c28783e91f9a235a735c6bb00b20f847c24ccb8de24dd4003877f21ee59546428f2d2bda3bdc00d80151c4a143ca45459d815e16742ff8c5980061a1c057859d0e7a01cc5e28c590c3e18ec492805b11b23a1c00583b91e5a12b4b068d7698b302bc2ce80030e7a01cc5e286f1199643dc62c96551b1b5d2c3518d8a999701cc39e80030d7250fc02d8a871d0e44122cec0030e7a01cc5e284bb0232322400285490d7210cc743859c978b0d2c9644843942a27044218a24976b1c5407e46bf82223cd40ca80fe8c87144c73545ff815e01cc39e80030de20dec373861f11ca006c00c8015124a016c32b86a31b1623647888c2b0842106e22b84a486f73bdc1ba912d2592001a1bac6b907ca194a057c0730e7a000c37887a30b9247d43c88ba706961a8caa59763015e1a2434392ed2e96368c3fe9252815f01cc8fa873d000617243d18ba72ec60d2c8e18f2d000e001437887910d463bdc373871b0e321434ae1841b118e0afc6d192ec80e71cf40018073015e187c1ba811702d61c221bac003015e187c374873d0de20dd41bd8333055e2f142d4437b80060dec34386890bfe0dd4057861f0dd201cc39e949917fa0464a5f82e50a960c8c35f82fd24890dee2ff8375000602bc30f86e900e61cf42ed949917fa120c24381190cae0b940d58f5906f649122ffc375000602bc37486e700e6167c39e85c70f5e2ed47ac85ff0d0e00b47b980cb0c860464bb480871ece40e2321c61f276e002c49288d9118612b46a691e124a517fe05780730b8e0dd45da87af0006187c37386f12e32190c38d8719169e032c91f801a86eb000c05785ff0d0e332c1ba8073293252fc39e80af0dd2000c343837502320b94191854b0d12485435f4d1f9b224a1a665c003015e17fc344865f00e6167c2e38d1f199600141a297389a3f01cc00185ff0d0e1a2432f80af0dd2167c39e8ccb02320b8c039859f05ce3634a328d1e9b1b1cf43d48577264a35a656c921c9997187c97988db2d0e24022ffc0730bfe4a7400180af0c3e1ba437380730e7a190c0308479090e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x8747c6488b85d6336cb2c8e5085b308e437784b30e72085415486ed1b120b6400c83af168e068c1d282a11dc25b6c445853e9dc317442e98006968f06b40fc916d21c23e343cd42d9855208543778af91dc209ba11cc0f30f3a0b6411c807b0dde12cc39c8f890a06295c352961f1ef619848b39657273a0ecc5a386229f1303cc3ce87a304723372646c2eb1c1209ec6464daf873e54ba4aad6591c9626f249bc27b05d620f66f0921e84730b6403d86ef09661ce449b883d1422277c4b385032c3e25544e482391362595c9ce83c1120125563308503042e459c37697591bd222c241ec93705b203cc3d1807b0dde1ce428184b3107a170cb2b89552b8e17644de49559f1250c439486a5236626ac4aa82eb1b5d3e2635293e2907b12ccb0f8503107a4e741e0894b273a0ecc4aa4eff8112376e2a584e292ab3a0c4518af70cc22aa241ec5030966085c8b386ed1f0625544d18a4d13d626f410086771bd220f44638cb10a4e424c36945979bb6165a4aac0290a06198431083ab1f12122c87c89549bd32e3c5ab87c1222124de07987a300f60c44079879d0f4601ec37789371dfd29c60028007002904ee0ca813b027e138a49bc5c30a0e12cc74282eb126e28844f587290cea09ec88c49378b863a14538827b1bd20bac34c8507096624dc164871f0002137c272854b011239e66468e08926f39e449b896913654466ae68daf9b5e492a77fc0f30f4644644bf89a3149a28ec510817d0cea319c420c499112e414c2f685ef0b5a21026f4ca39143e37a4adb4a71a47227a216cc2d914e2126c37785070e3e0b24079879d0b8646e4501437d8cee29fa16cc0f30f3a280c03d89f301e61e8c4fe8a7109361bbc16c85030e3e09e439c837d22ce48fc191879b1dfe011425991912df246b4aa4939c9dff12cca83930f2c8d0df603d913085b301ec4f980f30f4627f40158a7100f61bbc39c837d1dfe1e6c8c884b300f629c401592450dde45bc13c87390dde12cc63a82d90a965564b3a52458e721bbc3cd82bf232245be39c879b0936390424085491b5246b2720d7331c16390277fc49b096645bc77f81630a86152c16c88f7103e271c175882104513bfe1918eff04f248fe4fc89dd132a271c05c817d04a945be24d82bf1dfe0174bc24eff8a7a0d4c5cf8efe94e303cc3ce87a300f61bbc8b78a0314e227ca912c4b3244929c62e1850713fa29c4b2b91b8a32702642724a718b86141c2cf84b329463a14175923f04f6487c92588fb01121f2c271919313e9170e28384b32276029416085c30a0e0b0453880010e3d48fe4f5923993c225a44f25225aa82138a8cbc8f716ae2f8c0268faaa327152c6cc437d86fa27fa8b7c6ef00f603cc3ce859f22de27cc50189ff138e1a9490f86611d8945be898948322cf140c5c051319ed627ca7bdd16f14ad3daebae89fe995b38042f64c7591ee207c89889c6970f27cc16c897191ee207c63a89c686fb27e44ee89af13ea32b44ca42d99c12271a079c07b0dde12cc39c80f300be01842e88a970f225b1c3c586a308f6120429f85490a964c3c2b9837d06920b6416a86ed12e22ddc5c38f478a0e46c25c3d06d1ed6140c1888b8719bb2944bb28a3e970f3a141758e0911ee23e440f8e4514ea4fb25bbc2bf2c2525c6b638699096608440f7819f0c424d1c01489710a063e224b8c971170e295a4b8c31122de59644b88b76970f33f4510497192e25a445ea4b77ad22572a4b8d1b313650df607985d12d8e01ec37787390f221a8ca51919309365c4c38c871b0a063d1a079c07b0dde1ce407986c10f221e4c2cf85d326ea4b544b8850723622fec0a7837c92e31bbc3bf8c95000e0014352807b1c4a02e496888d90a061c64346893a84ab09545c39388847b1ce41a9878f02c615248a18009075e2dda079c23d01e508fe8ee8000847b12cc39c85732db217244b840f380f61bbc259873901e61e443c9834b06ae528c11e85070e3a2fec7b58279138e0224ae28a0309be152cabe8230847b0d2c1a7835700f61bbc39c86992b82140c38c871d1ed61a349f382cb047a08fca92930e81e701ec37787390d4607ec3ca8cdd0a0e03cc0a7ccaf2c3903ce2838f6b0146026438e80f3011209e47f08bfb0e3246c42598f7b0dda1a4c34c814f0002137c2a5857b0a5e129420f83d104420b84173874b11ee207c673822b22ce27527bdd2730d321a4c0009197083e01142524f6b8e3212cc4038cc509c933760fd86ef09661ce47bd8fd319ba1bb47b585030e321c7434c8001273a08d42724f6b8e721bbc2598cdd0dda01ec02e86a303f6382c0fa8f7b1fa61e547c683eb1ed6086c5b1826d29463d1e15996591e8d3dae01587390dde12cc3768fd30f2a167c03d94872472570410b8e8500b21a647b58001273a0ec438b853b03ae4c1c1704f6b805612cc38d81db04f20684983804105c202a429784e7076618ac45188ad15ee20948988bf699bb1ce435181fb1ef63f4c377922523161ce402e86a303f6382c7bd8fd30d3201ec37787950dd23374912802b094e570429682dd05ca14ec7b58cf52c52431a7b5c1f503f63dac69c80012461489693984b300521a6491c85032eda000420f841b09bd3f4e259857d2c9e1d7c6578d3909cd3dee37787390f2a167c03d97391b123dec7e28fd32906462e281868d0e31) (ReplayFast.packedGroup 6 0x1e3637787391a0e1aec964879103ee1c4432b912d0633187c1f341f180f6031c6c4802b0ba2174c1bd859f02361f6c2598c2903e2587426f854b0543363470182a111f61e3450742a19c0627f447c88fb1c8a1f2c5a3820119d227d20f8c07b018e362401585d10ba60dec2cf811b0fb607c4150894f1f2e3a1402c83190f3a593a18cc0c70c3e1aec03d86ef09661ce44218711265a07dc82283d1074e0c62421c61f0966388479a83d10633151c2a58319141e282c50a8e13140d0c666c68e0313fa23ec3e585e90bca05d40bd909283e31bbc06385d10ba6167c11c807b09661ce40cf8843001200141f381f106ae4cb418c86992d3a25c20f8c0c70d7608e403d84b30f3a1c4418c86990cae07c40f78971a61e139c04489f31f0636344b8921f138d210e39c8e850442016430f86ec8237362408d8b1700f6031c01585d10ba60dec39c84b30fb6210c740894f0c3e016474248438ba6174439c8843043e04648f9800490871ce425980c7033e174c2cf807b0dde3a1435d834b265a01643ce87110c3e3cd47c28aab07a2210c83b84e690871a64614854b261e07bc17388430e9623dc47d8e730f9643045a34e858ba617442cf90f8962f1bbc259871d09be1e14296821f042e4e721bdc6ef0d121c6c3c09733034a4b3c169c6570c3e5c5a08dc2391b1200ac77a837b0e7212cc06387db00f630a408d8e81129e085c30f92f3276e253447288d90016230c48082010506022424c801f01721b4c58b80d882371ce425980c7047201ec08d8ed300821c4478780a905a6152c9184d898fb608e4063807b0966141c742888f1efa174c016915123350b4e3ce86990e722f14377819f1b120d343c182d32622187c02d4d898e723622769c0c70e722f1403d86ef1c6a22cc3c88c8519464bb21bdc0c70e722f143ed807b0dde12cc344936d1e1e00641bd861f06ea15fc7694f0f8966002410f81192cfe032c64484d9010d0dee39c80190c3e0dec1a681171e1d3bd674287db018e12cc39c888f2c3a137c2a58ef51d02253c30f88d919fa23ba77ac4b309ca022426f854b1852587403d8239018e4e7410f973900aa0c8c77a8a1514a227044d3933327ea430277ac3e91f0639e44e989cf12b626444e5817d1bd2210273cc2eb1cf13a163ed8239018e01ec37784b30e72141c447961d09be00b42a5825f2d1a36263cd86a305b254121f4ccfd140d0b664278e73241a43d212fc13b233508e611c80c709661ce416c90a51b12097c2e885d3297a0fa4021857b25be4894a1b87151de90fa61e4921b1dc21aec837425fa14a1bbc39c8daf2a5e187c1f4939f0dda1e5412f87130cb1362685287390966031c12786ef2a5a187c90d952f0af617442e9921d00b21dfa16cc2a905660ad439c80c700f65b6416c8d890e2a38d477a8e850b3e174c87c4e858e72031c77a8e350dde12cc08d8795008a01048a24d898966031c0cf86ef2c3a137c272939d0af641b410e80771b1217442e98005069e54da6c4c00900f612cc39c914300c2084434c943485b30aa415a824f018e1bbc39c834905b21c5471a88b31dea1dfa16cc4b32e724e7211cc7390966031c11c82d90fb601ec3778d89214a571474284d7279614fc83a946900224444a5e871b1c421e147f24e858e3e201c6624d898e72031c11c82d900561f6c03d86ef1b123a142e885d322221c6c3c287812b4206a482795cea223174c2e8859f0e721a243888ef521f3389464290f725da19ecba54ef5869e4cb2742c7390966031c03d86ef26723bd438d879d0d323dec1088ed7042a0a844a78e849daf0c64a47811a9b13031c37784b30e721c7c2728ed71b1217442e98f8d2e9e4e7287acc291f8b1b24860909713753dee0d3936c9deb031c37787390e2238d49d487949daf031c37784b30e721c7c7be84e51b124e7410a8e85adb616a26c4c21d1f8a01dc31f827285b31bbc1a4821b156a09c211cc7db018e01ec37784b30a0e3f842e1888f0e3e1e7434c800109be3df4272854b0af6026411c82d90b3e280c6148e0311f61f2c4f98e5719bb274c6cc89ca968f26ec6cc89b285b31ce499c82d90f360d448d6881b84ea584216cd3390e721ae4322938b1a0d08e606386ef09661ce41a4952d043614b431d879a81e744acbb640c78472031c28180f30f3a12cc39c881b056a0b641d983c12f225714271854b1406528c53f866113fd206e079879d0d3208e406393430a0601ec37784b30e3e000426f8b470f0a33746c48f7a85b31ce437782391036031c28184b305b24e726c4c5030e3e197c9a184b30d32000426f854b1dea380a66ec21b0a592d1e24d93571dae2562063c0f30f3a1e8c0638cdc91170a3c4c7411b8966568a063c07b01e61e8c18882390f3a1bbc2598699018e141c2e182b50e3e3a1432f86930002137c272854b0132382447b88f919ce391408d849b26ae1a8c31895bc823717442e987850a560facad081a300b209bc37483b0818f01ec07987a3062208e437784b30e720b64742888b05662d1c08d93570692086cb0f9191018e09c208dc6ef01e608e403d87a30f3a0c4416c8e8511160acc5a394a3151e2d5c08d84291b1225fc5268a3b1442268c7c4c17d1081362654788f911823e6208dc6ef09661ce429f85490afe36a4a6d90f502352d1e2e885d30f0a56840d1826d04de)) (q (ReplayFast.packedGroup 6 0x1442e48519096601ec2be8acf0afa1bd42e885d30b92014425987390a36139c04c80f5018e08443c78e411989031e39f859f0dea1e0498880590c3e19540d28c29018e2a6450940c7818e12fc1108239137e26b44ab89ab051633dc75882e90896406211cc2011c9e23246748a23238a272a063c0c70443293c4e991c51375031e06389bf173a26ca063ce4f11322324ab985e50bd2368c2358497131101ee37a85d10ba6172439c87b904221a8c35d8e911dc232140028a712e660a7444f40518442031c02890870d0e01ec377873905b208e435c8843271a09843cd423980a2031c25985030dde1a1c38c879d04421e8c843827900f61ce411c83b32b8a138c2a583e922ce528c501837d135d0fa65018e0318ea27ca16cc051018e140c37786870e321e7411087a300f61ce42e884b30d0e421c11c95c50a06138c2a583b3253e280a11cc2790a0612cc26f84e50a9615ec04484a5084e40cc5c38a0284431bbc0288503018e1a1c38c87a3210e12cc39c8221178a08d402f86b907c64e3460b93571f0a06ac3748f1100b6595c0e381190196108c26e8086846b12cc49882350782005400d976c846b12cc26f857b10c612941f0841c84431ce425980c70dde014428186870e3217442e987850f024c44735821f023214b49e584de823717442e9917080a3014411a811b0472031c37784b30e720dec16c8daf2a5e002430f86ed25d60afc11042d9823608d41bd8051214a08e4063807b0dde1ce42e885d3297a3884150921b279648940218715286e1aec1f44051846a429408d80c70dde12cc39c837b00a22f14a97861f06ea2aca028c11b046a0dec02880c7214a1bbc2e885d3297a0a8490e82d886f71c4c0008caf0d310b6637787191c421e0430f80190cad0a862bd857d24361a640008e2080a31ce425980c7046a046c03d86ef0a0e1c5427f871709ae38d44598caf2992084435186bb190a43dcba58f2d1d0a1ca424c86751d960afc028423585b2046c11c80c700f61bbc259873906f6587426f84e50a9608d42e182c9013230a411086ed0c3e24044778e5711ad08d6259837b09be15ec2728f7d05b2046c11c80c700f61bbc39c82a1108608d49ce906d0012450a11ac4b3046a027c376861f2a050a86259837b09be152cb0e82d92db2046c063807b0dde167c2e885d305421a2415f8719273a1e04004800507ce069432b42a198520a821bdc2d92db2046c11c80c700f61bbc39c87150e2e38d41ab83e90d461aec1bd854b25aa174ca2b8a9687d338d439c87910f26174c1a981f705a644b21bdcd0714050b6639c84b3018e5b6408d8279047201ec377837b178a1e34b0e84df09ca152c04488390b860b2404c8c291da606ac38982d9142a294451289c113b212647259007118d0b661f482d91cf21a8c5da88d6907312ccb6c837b0f1a137c27280890a9601ecb0e811b04f208e4063873910720afc9ce821f2e72015419188c313de28fc4d389d91e923354b3548c39186282c4ef8a07132e272433a8de92e4d230e67e88c2968f05ec1b748c39cf2272a41cc2cb1d02027c30f88c31072240447288d9001623bc701817d16ae21023c6c0c70e722f14259811b00f61bbc28387151c6a22ccb6387911262001c9ba8c8521ee5d2c7128f2d0d4620e40be95c310810dee25980c72db2046c13c823900f61bbc1bd961d09be13942a580890f1a170c1648099168e3314a8e8b6911dd331639c8d9b2bd21e4a651cca3113d2da62e8951d2ec639e446b4b47985214bc2a5807b0b3e046c13c84b30e721e1417082e7168e56dc3a58a2513b236648038896968f23dc47d881f0f9608ac66e478d8966137c297930f09ca031c03d86ef0f1a1a2415f8719273a1e14551c21f0a591e3639c82cb046a2da21bdc5d30ba21ce425980c72db201ec37785070e2a1c5c10886bb0f1e2ab471086e91d0a14b417282bf2145084674d931083e3085c5b4411b8236031c3ed807b09661ce485282110a0e135c83a81f10a7e1744015837b0b3e5a0a0f8c4b30236429439c80c70422135c83a850700561f6c03d94c928d20deca5e81f084231bbc38e871f0f3a33120f8c0c7214a01ec37784d7243a3a1435d834b00b2366c3888f848237046c06387db047201ec37784b30e72362401581f110860844344888f0e361e343ce805d26da2d1c351864b0dda280c683854b09ce150c836823b03c207fc5518e138cea27d2683ce0311f239144fe89f5093219d43644b478e721e6c0b191430a9225c61d38f84842307c408d807b0dde12cc108871f2c3a137c7be854b0af627cc5018e0311f239140638c290e721bbc03d823910861f6c25989fd1cae271c4a78b4712e2017437787390f36058c8a185490c3e0e9ca624b478e72341c8d695030d764b2430f83a72021084661481f11b12046c3ed823900f61bbc25987390422139ca2b80890f2a1e6c3ce86a314062d1c5078a070932570c85a4b479f06570c3f996648423046c06381f10f1a017461487390dde01ec11c8d890fb612cc2a5857d09b2528c4f982110e222a5c3c881630d4615242148b17138234f4b5f8696962f380c47c88c11ed108465018c291c0627f447c8e450422253437481ab0caa25c635186c91a7a425a108c69904223b5a3c6c7390dde01ec0638239108612ccb3a857f0af61e32421c6b92e39) (q (ReplayFast.packedGroup 6 0x1204aa48e0b04de553c13b82d101c614042704bb594ce2e74337870111c2239c5ab8adf28ba2fda5cec729142227544c4c2eb1d8d25b606380f511ae01eca4040f581ea01ec028944e81eb014407a857d0a9601ec53186ff11c2239c5ab8adf2a4124c6533870311ce2b7ca7f896d2891236601680fc840f12cca6440f580f6561c03d80f50e7212cc063853f0a86322408b827511b103d60638739096614fc0308d6100ba03d4b3a40f78e52548a07ac0c701ea1ce4259853f00c235840288acf00f6150c49883412462137c83680f701e2081ca4888d881eb014407a87b90e7212cc063853f00c2358402e807b159e59d41a587950dee2ed207ac0610e7212cc063853f1ac201742a1807b00a248ccb0e9675011204d403c834b199e02a407b80f506960174030868f13121e6c9ab86df1e622e72574c0a50499198e5378ae90cc52fb61408c5497af01ecac348d991ca002c46c896912952ed6533870311ce2b7ca7f944917ee0bac67b48638eb61d7cb2796f487d736a459896ab1f2d031e06385c900f60144ac3944e818f014403d8a630b92167c063854b0afa513c43186ff11ce2b7c39494fe818f014403d8bed14c6172439c83eb0efa1bdc5eb8a6309662b3c91884df0112146407880f7176a513ca1186ff11ce2b7ca7f94490502031c67b90af06212ed657d875f05ce2e76531944f0dfe299c47088e717262b7c115944887d701ec1f58b9d074a18825cec07b07d61ba40288bed14c617242598acf2462137c0448519273203dc138944f28461bfc47088e717262b7ca248281045926263518e4113110fae028807b14c617245eb83ea970f32843af43eb80a201ec5f68bb50ba21b0453185c907d612cc39c8acf170e513c37f88e111ce2d5c56f94ff28921ca45478b9d06212fb62e985d106963a4464a937516365d2a5ebc3b317ad2ed639c8793176a0ecc028807b14c617245ebcc1f289d2ed6028807b14c6174c2e88bb51d2232549ba8bd72e952ed60288b870b921ee4259807b0ba20fac39c8b9d973a587c02c4b9d8966350a5c3c07b0ba20fac2e4805109661ce49c892332c3a587c28c814b01460ec429d843527d2011a5b4c9d9238a270255dc11522852a8e9a087029523187c02b498998522624a1789bf2212284a4c4c8e111ce2e3c72290f492eb270469e8a1491af1e7cb6348c38dea1aec0d2865506330c6432b407b80a201ecb60486390c6288c527916314b5218e37f88e116ae1d045288b9d14491e06229876087d30edc55842d98c3e2a1c00342a186962a8c02c428b8c3e0ec432481fc844322cc1a68117054101ee3c0807b09661ce41108001214a34a434c422180f601443c08739178a197c25982210ae62cfc29f8c89022e09d4431828b15324c12145c27508521bd418f8b6f0d460fa2110c07b00a21a5439c8781178a1bd425982d91186152c2be8a930d461ae414589312286045c11048c380a21ce43c08bc500f6197c37a84b30a7e150c6448429022e218c54986a30d720fa2431c6f50296015431d96110f36114c9f742d98e721e045e286f500a212cc004861f150e2acc003843511660d3408b854305ca541c2be82170f724ca410582d8840f0be410383928f03174403d80510d2a1e04a638001047e2c34b038ee08f0301443c0884395323a423c0c0510b9212cc39c834b265a112c3c0805902323f7c5f684de8f0301442e484b30e720d2c996844b159e01ec34a81a50d7606cc7cf859f0cbe187cb0383d1074e151c08887811e8648cc96e9179011207f40ff82050d3a10fc3c68a670dfe23845c988e71c8a08b441cc9d319d2272a3c6ca23149e284c24c8ce91192233c42b87cb239a10023c0c6990f7211849948209231a011a225c57b0afa14bc150c2330f7101ee259807b05421ce45e2952f214a08e455942a180f60ecc37a80510ba2174c74794bd1c42187c150921d00b2237433994ea86eb322418f42398dea187c1ba407b80f619e422582388cf31ce45e286018dea093c9ab834904361ae431c877e88971ce45e28051096615cc59f853f1912045c2148275063e5d2c9889183087219e435183e90f3e2b621f4d1831e5a3da47a586fe84731ce403d8bc500a212cc11c857d2d8e58745a492330a7e32243d08519022e03dc07a8275063e4c446429733194508e6028873900f62f1437a84b315261ae4498821106720fa45678a910a96045c11c43e980f60144108833909661bd454986b912621a8c39c8bc507d2150c08b974b21ee001c8c190650cf257d44ba43e9867212cc03d80510dea2a4c35c89310e722f142a5857b0472045c11942d985a614649ce42d3830a2aea145ca23149e296c39486750c0108e6003948884430f2c79642118966014437a8a930d721a8c39c8bc50f7222cc78191831e5a32146b295c311c1031e1758ae680f7174c2e886f5018e01ec127877f0d7606a41698654818f031c19c80510b9212cc56785d30ba21bd439c923109be146407b80f1013208447488ee12e964c4487b90650cf2126435195f52235084602c861f1e6a1bb455585472b160e4a063c3390e7215ec297823280f7172402880c72c3a48cc28c80f700f5031e02885c90ba6174437a84b30e721ee40638211042e2b3c3c7852c818f1bd42e885d30b921ce43dc82110d763b8464280051e5a41941758fae80f7) (ReplayFast.packedGroup 6 0x299453389d682670d3c9d0407baac24aec4c8405180f612cc39c80510ae6172427e8b3f11ae14fc34c84d71ac2000402f849f08fa184c30a84250f4e04cc0c880ed2185135e0288f4d00f5102e10c824680df3e6452b405180de0144b60427588fa39c211ad19102c61e6a110c1ff03dd084616188a6840f010c21a953e82e712ccb1f80f680df05cc028806f04220ecc11a8a5b040e14b4394854b14c629fa108c05100de1ce4259821102e6088452d852d14c6295435295c317410886028821709661ce42be8b49060614fcadf8797022e09d446e406f82e60144037840b0d32000410384d7044225b2205c06f02e608d6259857d299101be10887390cf24c3c037811903e101be39c8211042e19e498782ff0fd208d42bd854b00a2102c0b9863914c601ecad78cc51512016c36d83ab0dfe2a4c47088e908f61fe4348819b2c2601bca6c958d04f2022426c8de92cd519e6205805102e6084431c8a63042e12cc39c853f0a8656fc08b86ff11c222f433c804505fe206c3cbc7390fd119e625987390a7e10a4adf949111de54ac4a5440b82e6084439c84b3042e15f45a483030a7e045c16e834b04ea102a31cc21700f6014425987390dea2f1402a861f08162a4cb3f86b90c763cb4788854b195d102e259857d0d3614fcadf84532c2108460b9807b07de014425984bf0e72146c1088a4f0816296c2968a6314aa1a94ae188c70d92124431c854b0a7e150c644842902223da445f8e731abe1e6231cc7291c0629fc47c88c108863da2296c05114b612cc39c86f5178a2a4c35186b92306045c2a185490a9610a458b440b80f612cc2be8b492992577211ac739069a18e2108c40b0afa1a640b9805104220ecc26b80010442298c60f422180f6014437a8a930d7208d2108c40b0afa15ec0b980510e72084437b83490f2a1ee49948e2684230144110821114c6102c2be854b0f2e276452b86a52ac2311a108c40b0a9632bc0b98051081615f437a8a930d7219e439c8bc50af63cb41a6811704660842110c40b02e601ec259850509ca0884545873900a201ec0b9840b0afa1414296805114c6102c2a587968a5b298c5b480270a5a4d64360848526fd14b652b86a513b214b44f7848b0502446a545c173081608842be80510e720d2c54586f726b2086c0fc95a4951701ec205854b0af615f4282805114c6018425292850a5b27644f78a570a5a0a048ff452d96d2295c6ae8dc2844301ec282857d0af6014439c86f515261ae425282210a591dfe394869715161d0a296cbc5155a29c420f440b89661ce40b985430222322403d94c90f310a860be828500c505e67988cda82e701ec0288a991d220a840b983b302f2152c987857d14b61a643948a7f00020df453189bf0d7606940cd82050816195a0bcc52d02e70a840288a99149e167c03d95af134a1dfc2a5857d14b6380c47d87cb0bca17a40bc817321251dfe1508a9900a212cc39c95bf0efe28040288a550d4a298c74887390696085c5cc869918ce231c364848b05ca0b7429d8461218d2e660288e910696333a3bfc6f5260a1bb410b8a008543014454c82a107661dfc2a5857d253e296a205c40b03b51dfe150852d9d1e01ec1e080511532280490e88dc8543014454c877f0a9615f452d8e0311ee339c1508a00889708140fe42a18a56014474884b30696112c29682a10d461aec37483b114c62e6452a477f80a22a64500805115323a4466e877f0d461aec531911514a91dfe0288e9106965ce43bf8a6300a233de9f58a548eff0144748834b00f61ce47a788dd0efe1ee266ec0511d220d2c03d84b30e72587491995dd0a0a151c9f48edd0ec25ce469c48498922110e8818849088518be3178a56998b3cb4657c729251114be4918b9c889714bc02887390696112c88f8792994757e464e930097af1a2c7354bb591ce2b7c55489fe973b0f841d84abd9d561d82348c691005210824b6ca631a2d255602a89238c3e01623ccc4b309be2af4918477f89660f041f0861f1a8513864fa973b13f10da61eb912681ef12cc2a1906d246103d63bf86f71e05031e153827080f71ce425980c701ea15cc29f842911ae01ec02880f706d10f2e28090c881ef03d406380f700f6561c3d38739096615cc29f8b3f067204648fb86852ad6120436084df09ce07d428082dd05ee248a07bc7390966031c07a85730a7e10a446b807b00a203dc1b4ca2314aa296c51e82f38e521a949e88e7e81ef2f5c39c84b3018e03d42b9853f0852235c03d84e12af225b41798a210d4a03dc53742f380f6031c07a88d709c255e44b682170e7212cc2b9853f0852177c02884bf0a360f2c17f836926ae0bccb4a4369a8464d0455188e111ce23a45ab88bd1c8a2b7c3fc8bf72a5625fc51d89a30cfe1e6466d80b90262416c24a86d312aa0da40cd959f01ad0f2e03d80c701ea235c270957912da1ce459f8011042e044408b8119096615cc29f85df097e146c95c8047087e10cc1e586f726ae0d2497d43cb954623844738b5710b22b7c5fb894b0cde585c66d82ed20b60f2a4b6ca57144a2854a7f89a70cde2b7c4738d0289c312cc02880c701ea15cc39c8b3f0a7e045c2708a6712da01ec5ce8bb5140e272c62aca7916b2487a5dac4b300a2031c07a85730e722cfc29f811709c225b403d8bb489c31bdc10d93570692)))) (q (q (ReplayFast.packedGroup 6 0x5d2a5daca3112de28b451496551412278c50c94a5139a1bfc2318eb124ca237c1db8aa117062ac2428cbb510a212e437a873902361e6c2e8967d0539311e33b8673137d2ed637a873902361e6c35c885109721a8c02885d12cfa2e62428cbb50dea1ce408d879b0f2a1744623829d8d721a8c8c18c85155a03d453882871d620a74339911b07664bb42458850976b1bd439c811b0f361ae43518bb4988f045c2a1875705c12ed608d85d100a21ce45cc81170a86152c5da8bd78ce619d45114bb5a9c625745d9cd1717430ee4511495d946230f44ae4a8d951a28b25ccd65521ee362cba545d180a2174400186bb02360eb4743970a874327dc4fe8a0307422d665ac920a953f2a7c51d4b3f8636448442192ab08392cc65c78b17a4a627d254fca6f16b259c2545c28114d92a268f18a5a92ab27fc501915314dd252e2e2852f8a5e295a46bca2d11ae28ca498c5ad2405235e3948a2f12de29a453786a511c2239c5ab88bd1c8a380c7cc86c90aca159c2328d1891870854137969704ed17462e88a990a7521be83d8ab0908744849dc45d182361ce45e296c0823701442e885d30236210c1d692d49087046c42148518d1610821d0ca6f13fd046e028873902360e8400187a511710e8608d805107422a6452a8de510a2296c5188dad149d21463d0834105fa4fe47b843a180a2046c7a183a1147a55c46578a3e8743046c7a183a1294621444378a4f14b615843a088f71ce6230c86089be91871aec1a091f8914f1bd4735486f90a20e8453984ad02363d0ca518c5c90a31df41d0c11b1e861bd41a0859f10a22a645278a5b0e5215843a088f711f639cc3e58d99144635e41d0485180a220e654c8a308f7f1bdcb334799ad7623da297d5631c050a2e84d8a508237174408d8051000614bc14583ad0ba6167c3cc85830f7d206e33b89b68f7f197c37789fd13e6265433b817d135e5ae43ce8cf48f330a2c4fb89c7107219dc4d7428b851630a2297c11b00a2000c2e885d3075a1efc29787990b3e206c2c1919527e121363fe8ce88a5f206c4f989c7107214bc4d7483993f21bbc2cf975713ba505cb67899490370a2c4fa89f313fa332c4d747bf80a2046c1d689f68f330aa410a935e85171a24461411b8236298c08d8a9919ed046e08d828b2d8107565188a3d095a284c527898307de494c0ea88a31156157c2b18bdf0f9613c43c6c49907a642842f6477d80a227da145c6bb0dea0d2c10b8cf128c21ee449a811912a9046e145811b0a77298c67b411b8516046c29d86bf8cd227fa29dc11b05160d965da86fe823701442cf811b07de0a2c1a5836514d229b4334868112fe28ec5268a112c6e26f460a84ad11c2237c4748b9315422f7c3e5902701661df4756817d13464e6c4f5825306c629d21b2c28b0dfe239c56f853b0dfe239c56f828b06ca2aa451d43658516046c37f88e715be511c1b28aa914210d9635f86ff11ce2b7c55486ff0b3e23a43e5957306960fbc37f829311be2f7c81380b3095a23a43e58aa111ce39143be84910d523ab488986d102fa0d944de89a304a64e6c4f5477da1120f6c42688510f7e4054b6f46bf80a253ec37f453ba2ee5722145d6c102360a2c4eb8a130a7619dc297453b86961bd44df973917ad14be860828f040222b440981b485170d2c37a811b0516197c1d0428b86961bd435d8cf10f72046c60f873906960a2a225c3d10cad0e86b9c8e6a85170ecc145834b28c25ce44aa428ba8c2087c02c852f0a761afa0fed0c11375046e028828b0236561c6f2411b80a217442cf811b0a96075468b865f118630a20eaca23149e28c40e9cd990742494a08dc28b00a2046ca518fcc82370a2c08d81d30f0a1ce409ec75f2dea1d6a08dc5d111861bd42e994610d760a2c028859f0e72046c01685110dda187c1f3865703520b3409e919b0f1904f60ca813d2d55046e2e886f50ba6518435d87390dd21df408d81a92e89074e2e886f50ba6518435d828b00a21ce434a81a50efa074c0d286ed1246187c3b08eab0872151c087844b062d074e34a81a50d76167c75d915103fa1a5432f851103a607549af919b2ad11df6374865d07ce0e9c00485472baa2cc4b55428b80a20a2c35186bb289e298c37f8a9f10dd0a2e39c834b00a20a2c37a877d0dee206c9fc879890375b5ca278311284652046b2915324311e663af82e7289e298ca6886ff11ce2b7c48d944885170d2c67887b927f20a2c4b6944e8d7f10d499282e085170d2cb9c85d10ba6518414588c3005a0144288859f0e72016449186551e6a06a42a380cd0d7e1e3654c8a23149e284c4df867b13490a2e1a5873905161ee47a78793289e0c4437b893085170a2c37a868e85170d2c7cf873905160004993846108d214ec9ea80588adf28a450c8bb3145d0f3ebaf8a2c85170d2c67887390eaa0a2c08c8f5085170d2c678875528c2014402c878d0ade1a3c02293e903ce0f3c29d828a8f1b0d2c39c977a8adf197c02885110696174c2cf8739008e1a543478edd087e11740d9892322f20ec4066828b07a207fc0e981d50f1a511437f88e111ce237c5938e4517be15bc41c86d3187a1e6424c8a1b282e26623ccca1f077255fa348c39901de0e5233cc1a7271909d613a85488c831ce408b834d223e1e6a31cc50521d104ce1a781330c8114b601a930089af) (ReplayFast.packedGroup 6 0x174c34082f901ea2802340c6f7069e1e5207ac5d3018e17242ef873910ca03d439f805105f21a041a087950dba1ca44ff8669189e031c2e4873916ae22f470192ff1f310be602880f50e72031c2e485d306961e5436f82dd05ce0be45188a3d0e5212b45f342f98ba6031c2e4834b0e721e5436f82dd106a1e5c17c93488f2f174c07a80c70b920d2c39c87950dbe0b7437b88650f2e19a41738c5119b51e5e4f58a110e520a1c3cb40f581ea214450148658dea1aec3c84851818e172491086bb2d6103d62e980c70b921ce41a587950f32296c06385c90e722f1407a47998dba031c2e4857706a9174e2e98a010ba6031c3cf8a5b0e521e9c5098051146221943cc885090cb1ca410b96bb13ae23dc90f468193f2255434047978f2e3b1a428ccdb0f2f0b9c3cb45d38ba625b2340ca3313c628bc5048a690e520a1c3808b1b0d4a2384473911b16ae2b7cb5488648ba70144063879f0b921ce45e28a0113ee27e425694a30d2917460c2965e85171bdc39c85d31d29046e3448cf4818f031c028811b075a5c2a11ece4512e9081e0029143235a0014103843882372144b8d811b0e72031c3ce8a9710a2058c1a892150d0201440018e870d462e9c37783ad0ba2537c11e854922420a2c77892f085170a2c4fb48518d020144063800302363a1c35187390f3a2e9c37783ad0ba200145c58a7117321a1c42186590dce46b2340c051018e0eb41e886ef023647a439c879d152e000c7438aad06a2058c13a84ab174e12e41f3902b13ee0c8c35186808efb4744505468193fa27e44f989dd132a02e47df84f7138e21e47788e450c9f368c4d7464190f613da297cc670fe50e8608b9142853b280cab7928885174b644fe415381123cca063c153018e296c3948a3d00a228c49418a4e818f0a7414580c702361ce419f86f70f36054c35180510a36235c53186ff11c2239c5ab8adf0c6214ba145c0c70516054c02883a08517031c0a9805105162a7a1b0ca6318a50a2e0288153053a031c28d88d701ea1ce419c828b24122d6438186ff15160d82145c4ad149a29bc14588e081eb49c452b40c782a6174414e868102361ce49ac86b901ea528c32080c70efa17444fe80f5849e193c07a468182a6031c320868113fa528c3bec56125111a563398c5e8d031904063811b053a1bd40a985d115261ae434082f7042e0d9434a46818d0228e44f289cf17da482a340d1e30ef627a44e982812631193e19f8739188919060a9829d14061ce408d86f50ba20ce454988350d723cb408b97792215031e39c811b053a1bd402881530ba228b4519877d067e4d6435186b92caa19044e682a3042a4dec063826f136a358c01486450c9e1a04882914108422572320c24f00a21ce44fb862d06be190480093548efb01445198739023628b42e8877d13ee046c37a85d100a22a4c17b82170d720d94b2a477d939a529438189f70c831ca44b786f50672070c3cd89b50d461ae43409655029240a214ec051053a28c40a9853b949e2a2451e429d853a27e4320829d0a7601440a984ad294645ecb314695995e158487b464182a60a74501453b8efa0a7614e86f702a6046c39c834926e10d9639c8117069a0b7a18fc1112cf10a760288153053a0c7c3348a69142227ac8ed852e863f01440a986ff11c22d5c14e851b1296235a14ec153053a27cc4fe805113ee280c4ee91db24150a7639c81530f72046c37a87910d462e9c02885d111660a745cc415380a2054c08d831f14c614ec1b28de48a771e8439c83390f2a1b7caae890f15f50c7e18f81530a750c7e0a986bf063e054c08d935706921a8c6678641139e282c51d8ad114f119060a9831f0692333c93885d102364d5c360846309021a8c0288a2f149a2844b1b89d50c82298c38188e1164e5bcc4738e450255190638188e90f965b7c2a59468863f054c0288a991bca27b450985d10236190434a827914ca0a1414189d7134a26fc10b830324b2025c122819b121e0c7a34ac11b0ba2054c54c80511bca190452a89ed0d2a22c45318aa88d2b01446f2869514aa298c4288e3b105921464eb87cf04a51a565318a550d4a483c51e805114622c9c527846314aa12b4b9e86a51552339c46486948c831b0432091828d7f1afc1b24695895a24c4095d0b302561b220a9c5d102361ce437a81530f421e545d383392ce5031e10a80c3018d18060d3939282a7054cb6045ad850e2772167c6e722e9054e08d85d10e7218040a941d582fa26620a9c851069a17440a9829d10a20d340a981d50ba20c8c37a8c471532293c8c18a130b5a085c1818695260a5da46ff8245012e0b3a34ac3e323a516b64df820113da0a0c4eb8e4f1b0220fc46482e92669075637a85d10236014439c868b2622305c11c83e30dce2cfc956415390a20d342e8805102a61a8c35c8b9882a7075434a85d110a20d34988811b04721ce4a1f815283ab1a5402885d110a20c8c1a68a672622118c5eb8a991306293c51e8a2317420754a7185ad20d1299e518867317691a56028851110a20d3439c869514ce085c18182e3042e044408c819527f6073c0e8824723365bfa533c6f514ce1b9c25c84bb16dd299e02885d102362144191834d0cbe2ed439c8a670a86152c5d994e294cf0d3408c8c772306299c62e4c7780b6014439c8d3505ae0b6262ec34d18ee)) (q (ReplayFast.packedGroup 6 0x1442eb8684861706c437b8a9929a50a7601382c30dbe53cc0c781852cba0e3c568830b115e306470f82f70dea069432888db17163f5424e842107660a749f94ad1804e039c56881a50ca22e2c24e842495a309ac0d880612eda2ab61f68aa98012033254fc2c32cba0bdc36f8c19004e4a9c11780fd1ebe09ac28586fb00a214eea51853b140645641b0453b8a7628c2544c2c31526597417b86df1832009c104838d0716001470f822f01fa3d7c24e8a630182142c21086fb076601445639159140525d61618027002e0064799838b03bd236e013868b153e25d446d86db0dba1b7c1f093c529e525d6161868b153e236c30f83e10ca619640fc81a7151230644ba8a5e95130b0c01386eb042e4f14184824d033606fc023818b01fa0e4c0b3835c92eb0b0c013868b153e236c1f0861f0b062a24a7986ed077e12d425c8421146a292c52084a10aae3edc4ba4a9f8b060b0c345802704322a4c60c824729e6297c17382f71f1e2a7c0d29381093a0f8c21284210a1614141d98a53146a50242b08b9a953f297c52e868b03be07fc10486731d9a4e04351931495130b0c01386e10dca1b64a798c192d9e29743398aa90d162a2446d8a93153e06946084a9fa702127454f4aa985861b9460c824705ce1c9452c8a5f20aa2b0254fc3e3084a108428585050766527a549c0bf151706147994a898dc61b8453cc3e1278929c637286e11d82069c7464a69a06a28d41438c6e94cf238446f88e9164e2f7c3e58d37091a17941d9926892eb294c52e86730dfe237c4748bdf0f96499c8dd85e892db1d6c22c861c92bb11ec243861a820f029c16085072612041a4aac5df14823edc63f494b8d4a296246bc4af149522ce18687ab0eb9218e3d4875d0eb621462c58c9c8f3301cc502402194b200849388a5c8043285c0be85df13e202e452c82850042140cb0e88070766022433080d718021fca327c9f1142e26a414280b90f32281439a89a902fa0c0c039857d2c9e1d8432787fd057e1c544e188072666022441f87f501ad1ff610b824721aa029c0f580468c9f01cc39a83030afa1d8425989a908a6117429f84df09ce167c281864f28211e661918ccf14091ce62ef8a4b1f6e15446ad464f8112193c06b90cf24cd193e5258e9f00e612cc04f8e810c3e236a307c9db239226a46c8883f1ec518267ca8bf32b59174e175835f04462c54ad685c980a227ea20ec29105d6155c5e643998d7a36449a54375896249521b2c7352b8901be221806e829b053412940f581ea167c0288a9914ba296c3968d9d120a0d941a9837486cb014452e872d0b3e3674482836506eb5aec518436580a229742cf8d9d12062414739851b06ca19d4259805114ba1cb435388bd0d2e10a439a857d20ea12fc28d85db08c6110c3154365897e293c39686a71b3a240c45e8697120e39144828e730d92124424c84430c4d0d4e3d685772ca103d607a859f00a2298c1a98a5d2a1629543528d7486a703d4531859f00a21bfc46f8b1f201e3a2a07ac0f50b3e014454c8a3114ba28f4145ce7d1b390a1ea738a34840f2e8451840f58b3e014407a94b1050e014462682070bf61eda143ca5f050e296a103c57d0e6a218a07ac0f50b3e01441458206850f27bc50a8673050e3692145c5730e7a12cc145964f170e1d7cb0e9233264a140456c90768517172c2b9873d0966167c028939507663a3c90e828b17ae51ca145c3c1078a2cbc992951b05b903d62cf805101ea081e52f8a5b13de28546ce86731642535a07ac0510f6e1cf4259857d170e1d7c9928ad920ea4874a4c82d917f9031e54c8ebd14b90146103873901ea031c2e487a300a2000c71a8865075a0a2c1a942078e7203d437780c70b921e8c3c88051000638d443283ad242a30bc1038e0b000a1b9c37586591e12488c3438013057629821a9c0c701ea47d402883ad0e7217243d1800310ca0d4c8b083652e36014407a83ad0e721bbc06385c90f461e4400186a313ee0dd44f995c30a92231c214864f0efe33d417589c686eb197c34486872b761ff458b4365818e03d42e48051075a3d9c501431f850a269213ac1e703da0e6207aca9900a228c407a827506ca296c71a831f14790d9671a80c70b92174cb5842759532014451880f5018e1e7c52d8a3d04ea0c7e52a86a5095a1ca43f288bf11ee50fc3cc42759532031c07a85c90e721bd435c879b18f20d9407a8239018e1e9c37a87390b921ae43cd853d15321e7c52d8051146250fc46e831f06ea0464022854b0c0a182413a91cf1c0648a447b841d1ce621421b2ca99147a0d9454c80c70f4e284c4f689bf0dea1ce42e480f50d721e6c191879f14b61ca402884631462260c30746819c8a122c725460f850612b46f891c1105215ac2b4860e86cb197c54c80c700a228c451e84ad0f3e296c394868b174243f207aca9901ea460c1b2868114010d9654c8a0100a22a645188a3d095a2a64063879f14b603d48c18e2b06c921469298a22840f031c2e48739000e081a41acf7525a90a2e14592d4863f031c2e48739063d1e6639480c70b921ce4b4747978dee0d243ca4365822e031c2e4873919b6380c173854b06ca1bac2a1431fa18a14fc18f85428d030d3408b911f1165174e06385c90e721e643ca857724421204a1e82d51a210be646f8aa11c3503d639c80c70b92) (q (ReplayFast.packedGroup 6 0xddc7db8d1b0dfd103e028964a8813005c34693d90cbe02fc04080b30586009c02f805d02ce06140b48f5f011202840738045089a0f44204840f07da0e9c23b8493156e4abc29dd62d29a649041bb4493892614ec55989350b2514ee2a5865f0936164c133830d09920e5c4338b270f422c7c4708fb71b3a1bfc52e4493945228c451781c3145a29bc24d88df14562f7c933447782ce039c0b493d90c2a566423086990cbe0c3403a893507263edca5881ff1072099c6f88d05118e5ab4365444d82ce039c044868d0cbe02ccaa983bf083e122c250845708b21134acc8361061a108e3b086e10dc60ec21b0c14706c21bfc47088df164e2f7c1c0840b9452499c515438184ce2a7c26443619462291c51e92671c0232da133c4af095a28da0a3ca4f14a243ec8ac9288802f02041618017030a3d7c0508089045e02fc061802700be44dc0b081670166554c0a3916b084608ec0cd824107a20e9c02384a108ae1164acc83610db20b7c3b094a304ce49dc7db962d06ee55bc5f04361802e020416181851ebe554c01380bf0142051c21183a700be44dc061916b0336011c22b9599094249cc11d8d51045e05a40598b810dda1c9445791e904cf299c8ac83611629005e05f808101660b0c01382671ebe09ac53c818f03162e0420591891f6a0f7c2428477002e109c10c80c1183245ac0d8819b03be011c1c88381078a1a14568440b810229e405f82c3004e08240ef81a312e9099e05f80810586009c04b80a101be554c0a3842307be462406682092ee9051eaa983bf0612011c1058266817f020416180270d161d2c05f918907c629e421280a5012e11eca458bb1019902fe34582c3004e020405f8167030a015c7af83e101421094211845501cf0c24b4480468103009c287850b01ca14140a3868b0816236c040805f0a760b9c18682f706123f542494081804e0b0c0a3868b0e96102c072826b01ce142c287918907c6020418487e1049a06fc32c86e929e51f86184868b186a033410c8c192a6502060a3868b004e020418d474b834a08240ef4493816602fc02b936907c24f1425c84928a7703940a3868b04d60b0c01380e7049a2a248c480bf02ce015c9b4839307c206fc32c431b87c60c2e24e8420810303940a3840b11b61a2c13582c3004e039c282850b0a1e0efc22d801704322a4c060808100fe3064123831b0d160b9c17b8fd50a76077c0d2830a8a7702cc1048493231215042a386e10a69102e28280e50a16143c05982c300a2102c12682e7061a0bdc29d440b8a1e1414285840b05ce0c3417b8051016614eea5184938e96456411b88f717c64a245238a3d24ce293a205c1470d1630c4072826b0586009c0738a89092606fc1c9834308160332249d38d231202fc02b93691f21051e07380e50586051c249824d2cba14ec19c873b1bae0e4c3f093d902c206fc461453b828e0b0c287850b01ca141407384930a752c565238a55147a293c56091e124cd299e52b8a5b146628fc5288a4914de15342d08a668a77014458a87a10a752c56028839706720d0c19f80cd0432306429d474b9532296a249c14700a21414285850f01660b9c1868a630e961bfca168a31148e296c5608a7d09251d2e47088df16ae2f7c11b8a3f14a2499c5244237a2b21d2a0a3c2c301ca1414285850f0166051c12682e7061a0bdc531962d2e06534c37f88e111be2d5c5ef8c3b0ac256c20a3c2c30166143c28580e50a0a2c5458e8ad106123064a558219019a059c16981cd046e051a58ac6e916292c76282850b0a1e02cc5688b1d002e03941618027061a3064a5586eb019a059c16981cd046e4f1258ec50501ca142c28780b30586086458acc1915a3298c1bb962d2e06534c37f88e111be2e3c5ef903b1582296254fd1590a9a29220a3d3d90336143c07280e70a0a009c1848047028e152c5318a9f08420ecca714a9f8a16129402f8a9f019a2ab610c94f2953f0854a7942679512077c1c9826703612a26030805d0412077c5cf839294f30b0c0138f5f084a108c0c584550ca30c249e08046846f09ac1618027046e077c32889751d4603040d1918907be005a4bac1b100c201745564651843208540d8805d019908de1e880b3058608dc1c892a7045e3d7c328850b0dd61b9410c8215042e3e1c00d83a708e222be7db8a9914ba28c452a8c97147908de059826b0586009c67a8651043208548b580cd046e059c0c283968ca30b0c60c8a6329a60ddc920962d28720e2c1174377a9862902135c2c3004e1b6c36e86df2cba3064a7982e705ee09ac0ef81ff04120ddc1c6838b1c3e03f432888af231225d437d80c1002e0f7c9e24975804e0b0cb2e826b03be0e2c07e82090dbe1b6c60c94f305ce0bdc0ff8377071a387c32888af23121b6436e950f019a00245448f9d21d922be53186dd0db6030c05f81690df6005c0288685278a1a8c1e888af14ae2c7452d48af94c63de4766465185865974013826b03be0e2c7af850b01fa08bc1c68e1f04121b7ca798c190db61b743289189017e29e400b465187c6127421083b3053b527c33993f284d70b0c36f82492cba0bdca798c190db61b7401381bf053a4a9c07e8f5f04d6142c54f86f5034a19449e2897515260c2e1ae87b107350a7616186df2cba30640c7818506f20e3c70f829d061601840d181f90df6) (ReplayFast.packedGroup 6 0xc8c249440d8f420d0c1cb41f7842a08ec8b54093802e0b0c0138c191e6608640c282690eed00ee0d8830d02b20074282850b0a1e005c161802703be397c0cd8047012652ac60c8f332cba24a401d86e90dd6086410b818503ee0164a4c93c507a21134211409382b2397c0cd80470586009c0ef81b1061a007404b80f100322a24049826886170c342858413081a448422b84590ec21b8437189290762084e04b8776836306c404482c3002e0074287850b0a0a009c799816f0866298c1098a5b1466294453386ff00a223a460f941f0f9613142f442138362022400e850f14c6142c1098219002e14141858051097658b4a699703010e1bfc2b0811911c20d867c78c8686170b0c0d88089003a143c531850b002e1414799816f06161bfc4708b5706c1084e00b82c303620224799816f003a1414287850b042610ce32f840f028e0c2c37f88e111d22d5c3e58361072328cc51f8a490a9a30121b0d1591c050c2e0a38a31148e296c51e900d0b42415c792426b91de23744438e930fc1084e00b82c303620224799818502b21944013801d0a1e084c0ef820914c609a468b88dc84d30efc13480068427005c16181b101123ccc0c281590ca2009c00c83bf04262e7c134c3df0615084e00e850f0a16005c16181b101123ccc0c2826b042606fc134892903ee1ec41ca41f7803a142c00b8bbb007601840fc81f708121e6a134c1b10112084c0df826b002e0b0c7998185003a143c28582f706f20e3c5a0803b00c207e420486850d7e534a109c01705863ccc126838b1cbd06c600e85050a1e142c0d88a632c5a534c1bb9703095a1bfc64d88e111ce2c9c56f84c90ac23d1452f41b1803a1414285850f00a2298c0a381b114b628cc37f8c03070106c60a38a6303621bfc4708b27070259020d8c1471462291c1c08bb71e49024e0df80930361056600b82c30142062c7994093867a0b4a01dc2c3004e2bca00ec0170586009c0818c1b04220224052816f042600ec049826902b20074207976c84d3024c01d80170422061401382c302060294345874b000e3c4a0acd76d0d1a0d82049c017004e0b0c081809704d2084401d821302de029404480931836006c1f083a9074e0e440ac868d0919056600b8211004e0b0c08180971836024c052821304d200ec0c2801b07c20ea41d3839102b2001c664820902de022489b916b03be122c120823b173e0b6c1b092771f6e0ddcb818c9b20fe28121c8c01d081e1f7c89e91368077126c1348213004e0b0c00b8103012e029404482110126306c1c88051003a103c277820b008e127421984270766116c3ef94d314c658b4255803a89df126c00b802718360b0c08180a5003a103c04b809303be397c00c819b287e0f7ca4593c5008d126e04980270d160f8c212849d008e11de0cd820b1cbd0e46030801704220b0c01384770d1a5e1c70f839115e511de1098017042205bc01382c3020602940448c1b06c3051c531849b06c211da246c65f08ee051c24d83618dfe238446f8361164e2f7c1c08a29145613bc246449b9462291c51e900d070216846c242698426005c108816f004e0b0c08180a50112306c2cf82691f6a120c23c865f0d161a34207841f0766051c1b086ff1462291c52d900d23010d8647088e9164e1f2c1c085e922b228ca134c017042206140138c1b0811084e00b8211030a009c1618103012e02940498c1b061a1ddc109849b06c2011c0cd820b1cbe355c34582690811126e1ef84098bae01442ed4213804e0b0c00b8103012e029404987770422061460d840907c20f7c0038cc904261136028801d25de592c0cd916a8427005c01382c30206025c3bb8211030a0f7c003820907c20f4460d844d06460d045cf83351f6e084c249d4b11532297444e8a54889b005c10880270586040c04b8159014a1ddc0c283df000e08241f083d1061a24d434887a10f56108e53194b11072099c34a8df914a9102601382c3002e040c04b80a501261ddc1868c1b06c2011c0cd962121e6082ca218e5f0d16126c0f7802703620184ba18da70112397c32f868d1072538c133803b20190d861df841f093a4484ba18457084509a603084790362107cb1083bf008d02fe22f859481270b0c050808183163d7a00bc0bf002e1a34207865f01020b0c01384090186030410a849310d6022405080df04d2024c29d844d07660d84b1694d304ce00ea29dc49f0942462419d80e6889b009c1618081002e10240608215092621ac05080df04d2024c346865f017e02cc20f83d10a760d8695786f7067e17349354269861a3744aa9819b039a011c1c983bf04d24df41ef87d4812721ac06f80a10112102410a8493018202fc00b868d081e197c04080b30586009c22683610dee0cfc245809324d6039c1df83df083d21ae2048215092602fc00b868d081e197c04080b30586009c7af94ab02de063c23b47e18e564a22249c081014a4c2c27294f308b62c8a204c081081208bc052930b030a139459180cd08b62ab2204c0bf002e1a34207865f010202cc16180270812466c066816f031e037c10c8c1908ef051c23b8a29146228ac435926688ef051c23b8a47147a40342d08d5924cd11de37f88e116ae11dc51f8a370e56381a23bc6ff11d21f2c46f8bdf11c22c9c920926707a229248ac924f1dd617ba226d62d29a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1444bc85a10dde3174ba585df000e001400d801523122e2c31688ff2eda143c2818c771c4a2494642854d0f4a2d3c832917f11ea03ec3f348ff98f21bbc2ef8409000e001447f871118ee317c6424c7798f201444bc8007000a3174ba58503124a15342878e2526ea168425891891716356c63b48ff800e001462e974b0cbe1a943168c7900a2177c2048c8711fe23ba643c007000a25e400d80151d261cac31a8eeb14fd31de8728c7698f33174ba58005000e4e046438c950d5600140038c5d2e96321c64a866118f1321e343859c98f34dd49c085ab0e5a3b6a63bc8f515f2419262ed37518ba32543358c7728aa4e0263bcc5d192a4dd40288baf12f13176002800709324dd400d8015171619d462e889f0d12167432b80510d463c244bc86c92e66232415982c917c63c0c1ba8e2498bf2d644484c5d988a31749c04c45a6ea01444bc84b1188931769ba86a71e3219d4629c4991bbd3146157833f04d911be05c92db08de40ea45ac5a11ab51f0e3e188b510f1313e00380050de616a410d9776989b09ec91a4c458e62481a61dc4b1240d30d6a3a8f2c986316d48ae4c2fa4da161c0f684c2983f161c2714c11ae321ebc83682bb0e4530163da871c94f329e452847d5a6661f5441f4a798bbe29e451f42e18dee5bc216dc2e10dca0b6a601c5851e09300651a856114bd220e441909d14912ff6191933297db1ccc03a88b3179b3aec05f41238e5e048c3b54b91877219f424c8b9124a52eee97486588c37184c30d8bb7827e06425dac6f3178d2ece5258a5314823edc656930c8d6710b4359869697431ebc284973e97370adcb094b9992ee01444c54b818f5a2bec55b819b11252dbe3958b6e96f316ac2d08b6f93e201444f34b598e765dfa092c17b024a0dca5a0c9eb13e21aac2d2872f0ed5105e20b8dba8c671aac3358632967f117448846338c662f5259bc45b0b312cbe86897190de21a4a58ece4f2d992c5627f90c296170eb44ee4af38e760b8a568c0410b312b161d68fb69567297c2d28a4894f329e44d34739949612c439c4a79942a29e44f74aad9522248c02d9310954b3e9c52f4a9f947228fc2a88a369537253403b8a609527085415494991d522d8cb3080091f1911fe538934d0a86151c23f803a951759341b34a7994be507c96d8a78951359345f74a79ac9a2fa2533c4b30c7a2ff402b94c92995240610b873d1536187c4804975947212b45164921920a2f8c9f849158b562eb4582908891cb40d4028885291bb0b8c16e81631549236e19182dd115d230e0d5865690a7214c1338a28915f550c5024259aa02096244ecf7f146d220e1dc8a248e4328ac4dc8721143921ae4f383271419214e1338ed09073267451c8ac5141520ae0d586108fc32c2c06e47df849e06aa3eacd9126351ec61d689fc8f034b5c52f94970ed51bee0d18cde8d7f55f492546918b8e127c30945d78e6e161c5c345d591ee220c4e487270aa212c429281091a96093c7ca82170ede0c8c16d453b97d20c9c68f890489df1cf461b44c593d216944f344118e6e4c9420882de893b550c3b6449baaaa011a249c9fd1b3227d2246ce732182270a23bc507096e464a226ca4b25ae44a2219c7991495108e73992531469105e4298bdf2619104e27f8fe28823087c0a541b98a0e449452040d3914622b45508813104a095c0dc80d3045910362a9882a86174034518429da2b22924528854d146509a639b826884d71cdc3d482698eba1d6c1828ab6846f3d2466a82a083ef452c89d8035267906c637886890e350566044894c828f45340528757193a047e1e284e881e3223c0d3934d0d1203a49b640e789624702049cae3087100ee0b48408803b52c45028915287500660ef81dd0416068200bca31201a099c264400b804e00ec0ac80e7008e1a2c161874b0016025c549800506360ecc00e850b0a1e024c282829c8017024c0ac80e7008e00ec16180270d161d2c00e850b0a1e006418d801707c2002a00cc68b077e016c005401781260564073804700760b0c013868b0e960074285850f002e0c6c005826901e22a2a005c8e500ae002c00c88ef11ba09ac98881df0ce6014435181ff1e564e02078c01d01e202240ac80e7008e009c01d868b0842122c282850b1086024c161874b0a1e187c1348b9d06ba1b7425c8f850cb21a8c08f8241037e0e4c1ce83430f61047e00e850f0a0a024c285814700760b0c3458e5f048a07fc17386cf1192231c73b8b57070208dc519409382b2039c023803b0586009c345874b003a0c2c04980970eee0f841df842081cf00ec34584768077056400e85050a16143c00b82c3004e06c4186803b082e104408f8651008e03c40cd962101ce5634b1c411f861a0b0c08f8c19125208643bb835d08a21e0208fc40f0cbe0c3416180f1023e08241c983411f6e104a08fc0970eee03c4207830d0586047c0fb840f081a3edc32f8413953252720fbc0970eee03c418682c3000e0474218835d2bbe07340fb839286bb1ba437583b083ef248418682c3039a0e743d0951306b9047e6e881cd03820e4c59b833d0db61b745bc8006807706c41868159003a142c28780170586009c01d820b0412011c049809701e21ddc18583bf1afe09a421083d1075207dcaef81bf081a047c19e826c823f1bec37687350e6e17547db811f02da) (ReplayFast.packedGroup 6 0x1eac3d4882d042e0c0c39b8ccf05c60c8c0b1870d048e1ff4757845308ba12cc29f961d0b3e52642ed87110e16140c1ad8f15090616a47c288cb14a629645208969144d232e35392c32866241444a8ce71196268c5268d0d1441232e33086308e1b085c1718163055240cc38987150e1a23741ad93db00c25d0c44f86e7096a12cc32a91371d5e2c34274489f89be138c22e865a9123221c34d88510f3a1eac3d4882d042e0c0c39b804500822ddc3fe8ccf05c6205c01482a90e261c543868117096658741ad933b2436018449180f2910f21443ce821706061cdc446891c90a30c0c39b875f110e2144028888d8afa01ca443c3030e6e1d743af845f042e221c023951300f24c0a443c04102861e22428c3030e6e1d7c10b891c905b085c18182c11ffe091c1d680a1012e205e10b83030e6e21421bdc4991ff107de3ce87ab0f520c0c39b8a0f142e07dc1608fff075a2824506854d0b4a12bc397837b1b32281c2c1902f1fdd07de3d5879d142e1ea450783030e6e265c0fb8817141a20b444382a913be1eac3ce8a170e5e1ea450785a50d4e1dac4828be306ea282a443c21706061cdc123894f014e21469958cce905b085c1818737057e091c04f80a72a2604740b18cce902f1cdc18187ab0f52283c3ce8a1703ee085c2be84b30d36205c15f82470ffa027c22e890109be140c18848178e6e0c0c3d587a9141e1e7450b81f709663ecc50585ab102e1c54281894f12020c4240bc4b30f561e7450b8807013e240476c459d90fe1f9a25ecfb52ed907de10b83ad141228342a685a5095e1cbc0fb8a07097a1794245859d10ce211c3f3c5250eef0424171459d898e13241d98089048e40cc3898715084d12f6257854d06f7085c1b6c897112a21fc58f922e83ef1534057cd9917963a5a01ccb7b0f79006e3cf84c310a21d7200ac72d1df1004e8188d330bd1001e0028a992305001600280072312006c87b8013190a00e49c080af20ca5d3c781832706da23bc3d480150de2046c3d992ec802b001c002801b21ee0db447787a9231202bc832974f1e0600e49c08013190a00545c58c95192e1aac65a889f057e5dac38e974b0dba1b7c36c8c7703ee321a1b6c73f06da4bb401c93810e4e004c6429189015e4194ba788171e050db605790650072004c0038005002a0afcb9986892ba502be9ba80392702004c642801b21ee001c0028015231202bc3d48f2d06da0dec7818c4d0732022471282c90a1a040a1b6c0392702006c87b80af0f523cb43938013190a0014003918917164bb4100828f11220db419390671ec10db639388f520861bcc13b86a706461db47f984bc815f4dd401c93810026321400d90f7000a001c8c48b8b0eee4bb405788f50de6313c35382b51c4a0db4448904304ee0c8c8e5876d0ee6221c393859f238623ba1b6c8f5056a1bcc1478201120a242c73b87c91122410c13b8323097a0db447782e70e6e1d7c634854b18fa2492057c013190a1ddc976828f26ea00e49c080af186225e2057c005000e006c87b877700263214976803927021a9c2ce8e250a1a0c9c057814f186902be05788908eef088c01c938126ea0014003801523120dec78187770de2325464b86ab0b3a389470f82c92e96511463c955f029e221a3bbc37b1e06088c01c9381003643dc0028007002a4624353859d1c4a0b247a3850d2889167601c938100263214193937511963d221bdc03900260acc6274039803643dc0038005007213fc284892518ba5d2a1b5c66b07aa43ba01cc01b21ee1e8c3778013000e0014622889f0072419415f871c80731bbc0038005002a462411180391c4a0b247a394448073321401c873b25a903ee1ea92f680734dd4028897909621bbc38e87190566197c34686891e065d2c64a80b907aa13dc43c887d15be39545ea8dbd250d004e00d90f70b3a004c3778b5300721a2462f40398dde22345a9865f20ca00140038015231200e45d092ed0fce3c0c7b9827d1936389201cc007000a3254377888d16a64dd402889790962419400a918917165d2c34983d518360b1407d8e250fb63c0c65e892510ea0ee489940138b3a006c87b87af26ea4e0400997190e46389413c82af1e0602e438c86f1192a095c1b5882c80274dd49c0859d003643dc3d78005000e1ddc8db86a718a209e416282af058e4bb47818e25017200e40098891198a2b2419187511e5a1c9c664888706f65b62664cbd30b6a3fd2662c829195f2e3c86040398cbe3f6464a80390c611dde32f801b21ee1ebc0028007002a1b6437986f11e063dcc7128c872e962e84976955f05121ddc8328c9b81a64302643cc9527024dd4002800718ee31e44438fd32ba531e62588c7898ef32549ba8005000e249400184ad190d31463d7871c8b3b006c87b8007000a13fc28685090b3a1c5c6289381192e1a24009915b14c131462ce801b21ee13fc284805112f2197cba58007000a2b74492459d800e001400d90f709fe2494284850d0f5e46245c5859d18a231da2cec007000a4e042ce8c97a6ea001c002801b21ee13fc49284ad0a125d2c64a8003190f25e463cc72f0b6a38ca63bc007000a00545c586ef169e5c3c162801898bb01444bc88ff8e6219d487f401b800e001400d80150bbe3174ba58c7911fe3254343976d18ee32147848c5f988a4bb247fd37518f2)) (q (ReplayFast.packedGroup 6 0x1d45e18afb0dc2317462fcc5f18ee0e5410481bf0c23195430886c298ef0574a76912c98bf0e741cb81bf194a1952055c017061a0adc05589291786117c75d86508157005c02d936f061a0adc5e180ab125131761a994f098a3237ca078b1f1b3a0a1a00bc01726e64deca558077230d005e3d0835300b61eb418682b718a2005c7db8247042e2804ab38a72802f022400b4c518ea60d4c186873f00b60adc628824d048a5bfc37580f5169131460f58abf957e303625d8b818972015a55fc74d0ea61cfc07a8edd0a7d005e54c8a4f134a27b451e8017148e2afc1ba443b93ce15344f443c78dd20864af243538de21a2424d405b856e016c0a5845d08a6116422f83530d320c348a580570c3e12d45ce83b109be00ac1f283c70e96001c21d8acf0de2126e3d58b4e88771eb40c492a9072d0f1e15b830d22961a2428c8b812d810d4e04f84b709cd016637c937d26f5015e02b805882970adc7d683090935016e34c805b0dbe08643748ef70dd60adc937814b1d760d4c34e865103d602941e343538dd61ba4229845f173a0d4a1e3c69d041607840ec802b034a0f845ce865315c61b0c028843a82970adc22e8ebb0d3a19440f580a51819016e10b86e5056e197c345868900b60ecc22e86991d761944ae280a5078e01d45e187ad1f6e42e202dc6890d16052c22f83530d31016602d8059000d0d4e37286eb17861eb4567414b8d121a2c10c8215042e1bac15b83090d323aec34e814b0ca2082c052802b2c421924322835d18a2317421d83532a222b3a62ec05f29da0e4c1ca87ad0325314636f86eb0dd201443d0843b1f46391a606c45d0782011c0158c0c989f063c285821097cb23945208be5157e2632575ca310aae291a49cc5b51491229e49c8e028df71e945874133947e28dc54f899d139e26dc3958c4915d6455a062c6f70cbe18045d8813300a230a47748c17043a1bec1a880c504e22d8c15782b51f66317434287931e9e00fc2cf87330e32140c3f9893f189e3144429829d13ee229c87289ce98bb3ecc02887a30f3a1fcc49f8c4f1036229e2a888a698a319dc4c74c4f8cee26ea49fc6771371229e2d08f2511ee23e447d881f1c8a1f2c2f285e90d8a05f4b7b898f05d624fa3f9c67713811806099865f0dd2187c55686fb114e1fcc37b8f09034e1804159888f1ef609cc074802a8fe7229c099865f0c3e2ab437d86e90dc21bdc0288c29271a0f8c3f98261210e250438f871b005214243c2879d108612242458677137626dc4e089b513723c946e48cb68fe71bdc028865f0f361e4c2e6879d0f4a311428787150a0609c414e80b32cc201fc17295270fe619dcb5a4c458e3e4d147da48a78266197c30f8aad0df61ba437086f7000e4ecc9c78351018a069c326879304e230a438a93452ed91bee5eb8c47034e18049c7800682671bdc32f806100ba4d8c1a781a92536102437086e912461e4c13b87a3018219cc37b85cd0b9e001c32f8a630d764a6c62381330dd21bea099ca13147a014452384b10b9a173c003834f0dee167c32f8bd7188e298c45381a526d61aec10e86550cae04cc4eb86e107a202cc3c9879f0e62296c54788f717c613ca61ac7a71171306eaa093e10a8d2ede959890297172edc309477d941612c43be4b77814a2c162808c1e95af12bc8e04ab9a39625e65828bd2845b4c3c591412d845a08a40969058929f285c0288a0c8cf30d3c1a88679000d24d65058a09095a265c2d5872f0a9a24d444c88951cee2f8c58f8c7b17a631643b78ab9139124d63978a0b0b5624d44848c62926b265c50585ab141215342f484ad166a21ec63d8bd3139203440c08a1503ee27ca492c5870ebd247636f871c920312642a8863491eb12c46fb48ef8b0e307c26f80890766437246ec9f116a22792407c683101e2f6a443c2bb0f5e1c8a428c66113d520b64a989571306387c4b545a98a7a1e4c24387948a730aec59941f78e6e0c0c10b88510f521eac3ce85a9001207dc3168539105a12dc04f82470f120aa481987130e2a011427281f10792044c079806106b520b6416821706061cdcbb8888691972f2c26448878ffa21443d4821706061cdc3c480450082165465141f78ffa16a4428879d0f561ea44168217060607dc5058a410a720c8c443809f048e0afc448c7b3136d221e5208a370e5e28e47db8a290a9a20e444a8b1f0edd2006154824688cf2c1462c41f790a21ea43ce87fd1f6e16a4416821706061cdc0fb85390646119c5298a4b135212c40be8801146a15346ad85e913e222641548e7715ad200625b809f048e0aa438a89f109c6152c6ad47fd8b5221443ce8073111a322490e8e8f2b7d14e62d4821706061cdc49a807921c61e22233cfb708ce085c25b809f048e1e2415f871503e2138c084854b0a721cb478c890310fe1ecc4dc84b10a49119e42984671486268452691cb120a20345f184f51a9a02cc4f493731376080433b829b0369119e429821708ce267c515846f13ce0aa4a5a44678e5e472c48289031212242c5f1887f0f961f2427884f50166042c4cd8f1d145e4ccc4f193731369042e6df854d196e5b7c29284670216200457f8d3107b516a641682170606221c34d85a90ffa091c055cebb01551ff62d488870d36085c18182bf0e1a3aecada470d83d606722d4c85103ee2244443869b0f3a) (q (ReplayFast.packedGroup 6 0x4394505486f93aa268c8bf8a3a8ea70f9406b8385075a164c0fb87370a9618b4378868903621c6416485130ea621bc7a78a970d7210240b285930e6e1c24172861f07c21bac7e48595264a243675d875c90df0d341a5800727262e9c24184790472071c6158420902f40f46ad89c88f03274c51c917d13411d4e1d688532a1a1d343a989d31472351c4d047538e5e24d45f48905120624245f1887f0f9620e408584f08e9b27445068a4321ca267a32eca4b095e54321fac34d0696001a1f2c0d7070a0eb450483e507ea1946378868903621c6416485128c8f28645158a2d1452214c6988e0118c10fd61d680d7070a28241fa8a2e8c6f2a5c6788511890e464420443e5945a152c70f96e713360f944f143f58a9614441fa89e28a231a9451696e7143230f433586c9099f3c042f243f594561cc41fa899b1c3e2864514885323690fd6516854b07cb28a44298d5a82ab02d41748ab081af0eb47e0859f070a0eb42c981f70e6e152c56286ef1c8e1e5c3ca86a303f60c8c1a6800708c61ae442980d721f6274c4f48a4d14721b5c3f18e5515be3d2473f89a11c3e287a06bc8531f86035c0aa83e5133e16844ce43e590a6387c26383b9143a168450d415590a6219c4368871166a2bdc5508e4510b220942c482c91c3e1c6c5fb865f2c2e405c95e827b250e40848f340d7819e0f94346871b04f2023c63d84cf10e22c9c0be87fb0f92225c0aa80d687cb0f944388b27166a1fec3e4889707ea162428890fb11a9162685b899e8a23133c7c0817d02ab05547b193a70bdd133e506873115f90fd64c889d3139212dc4e543e5ad420f944ad89d51322274c4e889c9139619ac24c85a72e4218dc44c889b0fea339c7228dc310de40fc04683f5099d0f961f28c7b2e7a267c4cc89a312a6169c33592b3118e21ba25bc4990c6d0f9654684c6870b0eb42c981f70a96070c16282fd1b261eac22f93511eb216541918333067204fc1ce81ff070a0f9452589d11486279c7db86ab150a241c7228efd143a387c51b917f133d0f961d6854b0b2607dc0e187ab1eb2364c22f82fd26a20c8c19c8385095e0f9452990fb0d563edc94c43e5875a164c3d58d9308be0bf49a883391f6e070c1f280cf075a152c2c981f70f56364c22f82fd26a20c8c19c8333096e24143238be513b512de06784af1cee2f8c89a96a11a9a273a1f2c1c3095e0eb42a5859303ee1eac7ac8d9308be0bf49a8832306720e141f289a90b4a35221f2c1c3075a152c2c981f70f563d646c9845f05fa4d441918339070a387c7db83e5120a12dc2c4887915be39fc28846478e5e1a9c3ba4589a61a14465428a26896f2a1452043e5895e47aa1c2ca4d148a275452c85a50e5e1dbc48289091cee1f2c89a8d992d66268a1a9c5a5252d0d0e16f955d0272011a04ec09d00ad0c2e26f84e3078a41b499482de85a7086c1998cc714ae1cb41af824f12fe1cf416e82e71dc623c458f94c318c63d842de85bf065908ee2b984ee84270bacbc44209a8ca318a0ebc78114ad0746b188192839b0d0c1a0800683970de49bb409f813e015a0e2c0a70b12138a0e0c4b7096a015a076cc2b0be6107a072c5351c41031e4d4899f19922672055c74114bd026e2d28a2c80ef05a48cd4059866e0b7200ec6530382197200bc2b7002e026c0058353061a016c03b87a10f5a1d4c3a6801d049a091cb2e94ab1d762434375821901ca07442888c732cb5007603b874d0ea61eb43d082b7002e026c0058353061a016c050809700ae016400e80ab0dba0b3c7db8bd7018d02ae48680570e7e039436f824503d63b741d883d10156205c07a853e81570224aa08fb718a202ac5eb86fe81cb015c376821701be0e9c50095d517ae1bfc7db8c5081bf194cb498960803b0d4c00b80770f421eb404b865f00ae007425c8fb7018d007602d80170016243404b805700ee1d3415b809b061a007412286ed03d6191c76e83b0803b005c00580770f5a016c32f890d0f420d4c04b8057003a017c03082d91f6e314437f8a5d040e509a00ec23b00b60c341a98017056e026c03b87a10f5a1d4c3a6801d01be03940038209072603b40eb40e5861a005c02d8353056e026c03b87a10f5a1d4c3a68097003a085c005865f00ae01640c29689157e3edc1098a0081bf06940e282d3000d007604b805700b2028400582b706460e1406f8893048a3294a7686df0a22007432e81cb2d1a2e7a00ec3a7140257547db801c81bf002c15b81d101be144408240df856e03940b3919a80b308540d393730df2090c02c86ed016652c41f2943f0cba1a8c54c8a5d147a33245234077856e005c04d830d00b60c2c03b8215034e4dcc9bd94ab2b1a037c74681cd07390c2e186805100ea117c75d80470b2a082cb074077802e0c3415b8ebb00ee1b9410b8bc308be1944023820b073a0e54076818529da2e7cb10407780b60d4c03b865f056e005c04d800b061a30641228089012e07ac0e680570d3a3b74b07845d08be2f0c371873507620f447db80ab0427314437f40ab861628f45f08a3081371ba430f8213183101de00b82b7013607ac34e892f08be01dc3708bc281370c3415b824d048a02843728bc308be011c10581e101da0e7203bc30d056e07ac62f869d08be2bea00bc30d056e005c05582191832091404d807703d6011c9c3892f08be) (ReplayFast.packedGroup 6 0x235e46b8a3491b323642894cd5947616d45224ccba2ea1bb23e9c73b0dde1e943e94cab87664432452d2f9008604fc95147718e562d5c43f87450a4a0b9c08482da872710d402b434388be00d41a140c184360e4c3b8804105b60b7436c873d1d464d3c060811c8ee3086c3b888a504dd145e37b85171eea32aa662c18f0a1618725ddcbbb0ca51f1e3e384b6996b0c34486c7ad0ec502fe3af80bf0eb90c5618a890c995717340034ca5939e3f0c2d58c9b80a2276a5becb7d1e31325e3d49724992b086c4e34c87858e49ba63fc5a118fd02860509060901f0a6c00f880e83ab07545034c8585764cda63bc75b1fee1d72639c21900ad317e7268904976717345d94c5d8d064172265cf191bba132a628c7330f3a144654b85110f2530f62438408986312dc0be851d0bd9306663c8a2897cb1ebc5a7420d872e0e740f9820c9767173c0034ba9843e015a5cfd47d09bd190632088d4954b297c5298a4b154a2c1e7928ac59b9234c204ac09501b929de3d496d092ff1bc434582b30e361c7c4aac5090f6924d633086ad2bfa1b2201cc8f7195600e242cc28523491e06b4d876c8cbb3dfc5068d3f13cd19462588a3e8c8f2b042c9cba90369106e051814509c506d610086770369104628382c1014a040a1c2c2c716650d6602f806106b10dae08589da84bf2b2c92940f394a600845138a5901e628d4001823792aa074e2a68a4a81e729040108a2714b20f543358a5309320b244c5850703a61c7c11b961d01e6292c7db8bb309564c340ba817b1a9e21e4356885915024ac43de423794b20f541d983fb10aa2e3c81241d38a0e29045138a5907aa19ac52984990dba03cc1d98b0681e7294c520961d09be292c7db854b1c3a4c32010c68d06da074c51a93430a0632fc3d58237210e1c7c36e8021004e097c02f841b01e6137a010c1d3146a140c3468237210e042c4ed8cbf0f56285c9a189f114820db452989a900420daa11bc10b13b6074c51a934313e21a342818cbf0f56285c520836d14a60b244d48a0506d6587440383c5078202248368237064610421b5ca5302fa29045258fb709620dd46ad887d17c6154c72a889917065d020e9c68d0216276c1b68a53097e074c15982c9058a27c44d48a17011e290411b80b9115e2b1478f41d3897e1e6425f88e50d1a042c4ed836d14a6292c7db854d03a6285c93787ab0de6387c5f241d3897e0d7c0e9800314962904346836d070a065c059836b09e9065e28780270d1a51147938009032e017c1f6976c870b292c529854d097e19721b6c7a90a1232fa0e9c4bf036225043d48a53021654342a68432821707dc50240f194ee4d32056c0ad1449035e1d68593015e1d5c3ce838503ee1cdc2a58fb710a603c4a86836d01ae28245168a2b1452266c6ad817d03a6278a06bcfb70e9a035c51c89a118fa219c58f901d16a1035e06b86511415035e39780d7120a240c4848e7717c621fc3e58c7d09e2265c6a4810a81af2d448e5832301ae093c19383e481af035c4ef8def205d035e87280d705663d9435589a286db214c4e6899113a627444e489cf08de05f44e281d38bd2086c1b640f1875a214c2c980af0f3a3edc1c281f70a960b2407889d313a227244e789db03a615b45a891cb138a41041adc3231ec9074e482890917c61f2c27a8d990bd202cc87889ca81e30b241d68593015e1e747db854b01e2191c4a081d3145a28a451a8a19234e3c620e9c3ad0b2602bc3ce8fb7070a152c49a878103a628dc4bf91a71435074e0e9835b140d21be73992528f03279c4f289f113c230ac6cc464781e20eb42c980af0eae1e741c287370a96191c49a87812d9e1b7c437478190a63edc5cf8c3106b61e0452289eb22e629621adca1d13c245cc513416385c60b740b1835a90df0b2434680270a1e106c02f806106b6466cb5782de8837106c89b4647941228ac4f18a2910de28d2078c3ad10a6164c057879d1f6e0e142a586f3043606bcb6780f11832191c5174c199f6e3064618cfb7146e28e45208a1b0e62469c6314c19983243ec5298a1f1c66293260ccc19148a28847188a5898572e8c48c4c1998fe35245134b9f9416283c5038c7f142103c616480f0957f1aac5a8497f941615b452049359486283c4f48a3914a621be13d8c308ea7273c328d0e513390f9650589c913be45fc4cb436ba56621d206bc9e7138a264c25790e4815f0dac1f280d70a9602bc4f48a392dce0acc50f81b11b062932057c36b07ca035c1c283ad0b2607dc2a587530ca202ba3a9ce1f2dce264c4ef89c523422792057c3e5075a02bc522863794760dec51040af875a0dac1f280d7070a164c0fb854b015e25ac50e8a0713c2272c50d86f304360acc31b8899112e225473b8be3163e1eec93380b3024609c41a48a268c6f3a6465b84912dbe125c55840af98fe02bc51b436b87ca035c1c283ad0b2607dc2a587530c6e387c429836b10de27544e58c7f139d21be70f836b059221bc50e8a07143645cc5138e990dde1c6c32f8c671052225c5c19093196d21be1dc9199278d1e066a4895486d7290c5268a3906d6287a31bc753049e0f9406b8385075a164c0fb87370a96214c3c0886f102e26444ce8997133e45cc63f8be513321a341d6899f133a1bbc38d82790c6e0c8c39890728c6f0eb42c986ef0e6e18da40bc817139e)))) (q (q (ReplayFast.packedGroup 6 0x3ce06f80030de21cd4028845301261a2434e81ed0ebe1eac072c0df00a201ccaab409381ca25c4556809281cb1204361926100ba248c79a40e1944e25a452c40df8afa12cc06f873501c248ccaa0821f0ec2114cb0e850706ca41b407980e486cb038406f83570afa1cd410f8761096648ccaa084530d3a07ac21487ab00a233b41acc8af213e281210fc0e12c3a141c2be84b301be1cd4919954106ae1eac3aa821f2b7e0e4cafc421f8afa12cc39a954120da039475580f39d4a59ba070c0df06ae0d94403870b0a0615f439a93cb0966429483a853f07d615f439a84b301be0d944038503214a14fc1ab87a920ea10243d5805106b2167c9e5850700221c2c38a8711076614d4374827100a203ec5028f95120a39cc709862681bf15f439a87fd0ef61ea407980df2c3a48cc28380e481bf15f425480df0e6a1dec3d48a0f00a2285c50585ab01e60ecca138675074e281a06fc7350ef61ea43fe857d09660144070850701be48cc07b906d1d4a176c96080f31a720b6a079c57d0e6a087a072c0a91a725aaa06fc7350ef6038438585030e22037c3d4857d0966014407d83b32796046408b90a50a7e167ca4c84091e2a120c2988f8500ad038606f87350ef61ea42be84a90ffa12cc07d84df100e0ecc9e58111022e41b40ca80e501c203cc20c8f27214a14fc2cf853198c6241473994271d0614c220cd0cd28de0c9c7418bc11ec103ce39a86f3056a54b438f8105083208fa070c0df0d4e442440387fd0afa1cd425984df279641b407080e30ef61ea406f8117095204440ca83b30d4e466c379952d0e3e197c11f868d13765034b7d40e58e6a15f425984df2796044408b84a90ef61ea40ca88070ffa41b408c80df0d4e014407d86f12992299c2cf861f07820e7ca9680e50cbe1c4c344802d020a02cc0799109135503ceb43853b1359037e39a877b0f521ff42be84b300a2294c06f84df100e4f2c08c906d01e6270c4268a27074f0f0402b40f38f520b2444780f281bf014439a877b0f5215f425985070e22140c3858a41144e0e9c06f8a58874f014439a877b0f5225a452940fb8daa1c9407d805128ca52c40fb83ad111a12cc6b485070a060e9c39694110b3e14fc644863d01ed35a607d805128ca52c444684a91aca07dc392877b0f520eb425984df100e0ecc9e5808920da35a4164888f0e5a03ca6b4cb5d0e5a270c147825d8cee09726b2c72d142d2d7639689da874f03ec02894b1075a12cca32888d03ee1c94b2480fb00a252c41d684b328ca1c94378877b0f52223438880df843e015c30f86ed01be0e7c31e8b5d20ea039206fc0570c3e12cc028923301be0e9c60d421f8966014408c821f19123a942ed92c105c91dee028888d075a053c3af8507264a35a47e940fb8e4a1b5437e872d267e361457a81f70f3a308c07d88650b3e35949968bb30ef61cc44e88a0d146e2d343448def1b1232fc4f3899f17fa05f45158d4d093235026c4c2c903613596398933f0e4a361457a879d01f621941a58bb30ef60d242cf8c2303ee27445068a3713ce2d3413d81b1059222746aa4865952e2e9c432834d000d35362f68e011a992ff63ce93ae969b26e486088ad0f92308c506879d0dde2d344cf91090d462ff43c94b4d937228348158a1d109b1a0c100884d21812bd63948d6481f71c946c286ef267e1e746cd8c2303ee1cc452289d113ce28343528b4d01f631a47a38af481f72d3499f81f70e6227443928d850dde1e746cd89e71846283413d8a450d4a2bd44f38a450f3a1bbc7a380fa969b4cfc6c28c230e62283439286ef0f3a366c4f381f713a229146d28a2b1b12369c3bd80d70ebe5d341738a1d1c3e28dc628899f06462d326d3c6ef0f3a366c4f381f713a209ac6d38ebb133e36a454b859f1f5228dc63682e705b536a64cf81f713a21e743778323069a0d2c003919f08f60cc451b4da58e621c9499f8d850f3a366c52289e70d4a36926d3d6cf1c513696392933f1b0a087c6d381f70e6229144e88a0d1b4a2bd657a89b89b4f1e7457d8d9306720d0a6d2d33f03ee1cc44e88a450e4a36143ce8d9b04f636945158f4718d203ee8c5889d146e314450e83230cd603ea6d2d33f03ee1cc44e88a451b0a1e743968a3723da28743468e1f06da267c3bd8c5106463efa6cdc21b06921e5c3c9848723224bf471382e5060e01fc08e4d898e6226e43528729149207dc57a89d09b0b1cb43988a4a9b073b544d54d819daa26c26bfc5d9151d33de4fb8cf7132935e6bc48a149717257423d8b8a83230644452c15d25f1181e30389a8911722944cb888b132122964528295052226c2452c9c9053626aa0c8d2f9114a06426bac99f21fe26626b2c731149131de50a89a714a212dc51249018e5624025e6c13d179a31da0e9c1d31469358eac089a29abf26d476a8a2e9abb2f2c25b4d579c8a1f8a6a8d7212e1a27223ebc7d70049352e4fd89f7132a44d44e34d438d06240c42a8499177a402a69ac42d264134a64ce8a390cf626da634c4ff18d21c721fdc3d307f5347e3fa80da8b17162c4884c778eba3aac63b4b2d811e2cb204dc09b1455346e52284af145d34664dc84af1369341e4f284b113cd340e52084b1149533f699f8df0987f19f461f4cf7ae2226ba043c08700ad2a4683c8a9099bf1e4c0b58e4699bb27fc4fa8e6113ed) (ReplayFast.packedGroup 6 0x4f220c4c689031201cc34486f10e32223c162807f01e6037c02881c90f6907661c986e90dc201fc028888f058a0acc06f8a7901e612cc07d8115059e167c0b58a9105ca571426f854b0c1228120e4c6f1162a5b642b9906d214a4f2c2a086e1179e14d42e5917081bf141c164888e80e7000c06f82c9128201ca0c4c061034a0c64967407381be0b2400180730a1a223a039c0fb00a201fc03994bb299e55bca2091c0821f0acc5aa8c3303c6068206fc0df00060144039807f031207244bf8799021e280a0e4c0df00a201cc4e389f7132a27d41dc867513f2023c65c4189800606243d78f5883130b5c16281890976037c001868900a201cc03f8f17034e08749c381d9002206840e4847e85af0b14001805100e60b5c3d7838306aa1ba47608f1686ab0624001805100e63c5c344821d20710b5e7ac8002859f12ec004805f15750626028807300fe280c028807300ae000c1c982d7259e06941678bcf06aa1bc43448f85140a12e41cf82d90126037c1ac810f0f5e06241f5839b16b6418a1f5c7af04162d6c577436b951e0bac4108de086b3014403982c5021d0b5e028800300ae0b3c1aa807301be0e4c03f86890de203ec35182d71302069455583e1005628140ef8279058a22bc24e89051206207c6c88b572d6e5674a8c42d780061bc4344809309720e4c0288073179e1b0c02f8a871aa60b5ca49854086ab000c1c9868900a201cc2ff8bb100be304a167c05100ae000c1c986890de201cc16783e10a2610e478b42cf8cb2069c78b410f9f2627e206fc0030d121bc402880f301be0e4c08782cf0a6a25847738512859f037c1ac805100061a2408782bf00e60d5402b84b9059e15221acc0030d121bc4049805686ab037c00186890de2015c049800301be015c25c810f072603cc03f83550a6e44145ce851286ab037c08780030d120afc0288073097214fc167ca711e2d043e15f800301e61bc43448cf500a201cc03f85fb0c0a1ebc16780570126150429f86e52d49024e02884350125037e15f800301e61bc43448cf500a201cc03f80090976086406f85fb0a1218143d796a50a82150c3708ae307ce258206fc05100e62814028807300fe27f4501956f0d4e564494b40838a1200aa03fc0df00fe243c041853b0626043c0cd82bf284a093410c936e821f037c03f853b181a14c4041857700060144039873506aa1a1c08786f10552085453086ed0c7e4b821aac0830052037c03f853b181a14c42bb80030de20144039873507d61bb41c9835512662f1c54992e12dfe144c32688430a910d5603f858101be000c378853b181a1cd402880730aee14c41f586ed2452020c11188af13ee043c1b5835507a24bc4252847b00c2230a1aac35913e5043e0288355021d0fae02886e9078e08545dd83e107d514ee06f853b00a21e6229dc07f0aee020c02880df00e614ec4fb899513fa271c64c89051e3227e229dc0df0a6201fc041854b01f628244cb89c9141612b457e453181be000c028807301f61eac7ac8481a88211f690389ae88cf0e741ca815d123d0d5602888af06a9106620c8a1a810701fc2bb80830a96037c028807301f627dc1b286a713ea362c1dc89752dc910666128a3886cb2394072407f81be000c378805100e61cd403f83650f52143438e8bfb058e04f21f5c3eb162e27da1f5cc29115e228c5c78b1f118e38f450b8a5313863fa4513436580a2037c039807f010628144fb89fd184a27d2072c96501c90d564fe89f3135e27d43538e3d1bba3172072c28721f9020e06f800300a201cc07d8c4312820ad445789f713f25134502407f81be000c378805100e61cd4072800907d60d543d48083078e01fc1b28419004227cc4fb899513fa277423789f88833037c001808306ca03cc1aa87a90a250d9639a80df000603941f583550f52020c378805100120f1c03f84bb237a01cc1b287110e2a2534aa096ff1692167c20c8029115e210c50283d113ee36741ac846686cb00a402880df00e622bc00184190d0e522c1e889f713e60d645298a4111ca193a1acc0fb13fa2454448410f890228d2079c6f1206d01fe25d800900a201cc15480f3153601fc344847e81e701445b18af929aa2ee2041c3550f520fac07284bb01be000c02880730e6a0d642a390750a7e020c03f810f06ca03cc289955708730acc44740f38de2014434380f308123aa44768c4486cb167c06f805100e603ec50289211f290d661f5805101be01cc072800900061cd4214836524c210e423e95570d12195c0d3835886cb114c55e43558e6a1d6c3af81ed01ca12ec1aa83eb01be000c378805100e604f476e869d023641d422e845906ca037c02880e500e612ec1aa859f140a27dc6ce89051ce62c5a240ca531352289c5c889c287d7039425d80df00060144039873518421eac3af835512222b6422e845920ea0faa20cc9f7132a27f44d78b9113e90fae7ac83651eb230a407d8e8886cb3afc01f85da81cb037c00186f100a201cc39a80e507260d946108ebb2baa2e0437643a7a40e270a1b2c0e50e6a0d9475d8761026e2e042a3436580a2037c0398003072603941b295568727187c02b436581be000c344805100e6575437887351995087e0218ebb2bf103ce028805d29321512072c0df00061bc402880e50726024a072c0f301be000c3448c2101c9)) (q (ReplayFast.packedGroup 6 0x104630b861d0b9a128a0adc02d154d033620882c10a0e37540ad84770199109605294f687d712c459c43538aa20d4a1f3c27d0cce401a1e3c2f711265cd49b2839c87430bac77d439b85064e8a1c9c72f24790b5e13d82d68707143c343872286ab141c38e42d7a6960bac70b42d398be15b2124cc39165631f210cc54d077219f474e420f80e61a4a0f2c4b3261e137c27193cb078a196a0dfc0a5233904562818c04821b0afc25985c30a0e029489d86df24b214a41244073812601cc03f8699021a197c346800100a201fcb6c9703022a0ddc070c0e10d4e3cf4056410d80fe01cc049805101f6043413c82c9057e0b14bbe81bf162a5b642b9808920da0ecc1bb93cb04321cf435f41bf80fe024c028810d056659a415f977d0592181c1628073097e03ecb8187b514f20ddc16b80b90a0607946bc8cbe821b01fc039809300a20434b818377041e1c7c38d85030f6a038416b81bf015a241467386a72e760b4c4ff420f80e6024c086807f022a01441bb9703097e146c07d86d90de60b5c1f7850306aa152c3a088f711f223c47398ce71c8a230458f81bf14b2083c7cd411580a201fc08a43558966137c27193cb06330f0403cc07900ad0b5e028807f06ee5c0c25980fb282a03842d581bf015a367c48289090a962f8c3e582d70a0e137c1d986751f610b5eb3486071f563f5c120c3d3210507961758d3f04810436086807309fe2c54b6c85730e461c7c36f86d90de657149e5807905ae55540f293dc85af01ccb6c857327964f6403f809300a21ebc1bb83b3162a13fc25980fb2efa41b410c81310a7e167c3018f270426296451386a51b0d084eabd82131ad904c68528d6108ea009cacb410d80a201fc049807302625b641bb83b301f6043410cca5f21a6295c330942717b213ac87e410d80fe1a6403981312db2000458a80890ae613fc173809300a203ec10c86d92b8a4f2c03c810d218e07961e18056821b01cc09884ff00fe1a64b6c8001162a15cc07d805101260b9c04482190db24f2c60886f32cd20504bbe906d021a0c843a182c903ca23dc92581e119ce09ec0138bf684332c9438f977d04f2492a098c2e700a2024c03f8073097e146c07d9703043204c2120c74311f2230472288f71ce6014428d8a591f361a943308ea71d062124765421986ee1d0c47b88f911e239cc6738e4511822c7c0df8a591f3639fc107ce83126a110a0dfc5ab041104c603f809300a201cc08ac4bf0a3603ec037ca570cc2297cb81941506ee0fbc78c8905120639cc67388bd0c4e1adc037409380e601fc02880fb0de21a2406f81150a0613fc015813119ea0afc34c87b50e9606fc0f0819b261e024c17382f7048248c41d982051406551c3a188f1163e19d449e420594be25944c240938126086472d409383b6066c98784b300a2015c0498205246224a41cf853f1e2a0072102d30f0966029c26d8047150e129c23441bf89660144105838d261e076c30881bf048a36e412686e5078e024c60d41db8dd2396c1c941a198660e0c9bd413180e6037c08a850300561a2405482c50032069c03981150a06037c054835f0366014409889a913b625944f881b904fe18945f582568263014403f84ff0a06076c0d081310cea266450d89e11eb624f2098c4ff0a0604c4679893c826303ec353862515962e3c47c88c70e861d04365907b216604c441341dba83e28940d2c6751d79068693f89cb139e0c644e940a980e6037c08a8503005613fc34486f100fe03ec0d2810f00a229e4015820503b64c1c0d08045008202a437086e9041e058c46d89c705ae0dac5038a0f14161a9c18cc6751e7902a60288a791fd61964004839f015248c42a5874111ee39cc18c89650c490c663a088f1163e23dc7398cfb1279083e028949900c229e437086e90c3e486c46d83e701ee0b5c32b854b0d462fd2102c205041e01840fa8319155508160288a790392011410281e50c221b84374921b02c6236c4e382d71c7a1afc481808916ae1f04918410f8d12043a0d2c11500e6037c0d384ff0a0601fc02880fb039206941cd8a79074227241aa89da8743014403f84ff14f203ec28181c9034a0e6c1d08a1712ce265c5078a0b0b5602e48cb8257150636444828eb48743014407d83a110522d5c54743a184ae47640dc439b93de27c44af899313d227144f089df059e05f454782eb11f635b43e58329200617a435a8567193d07266a88993138a0a444ef41a580fe014427f80fb039227bc4e289df059e069454741c980a201fc27f80fb0736297c0e481b91c1d0e6ebb78a15132e283c50580b91e5d0d664e4832713b50d564c889cf1516274a16bca1713b6297c52982eb0c1d0b3e4f48b7913c90766b6c85732c89045634486f10e32223c162807f00a204543da41c9942e2a3c4ed41a591e22c7c76f89a91482465c4f841898e7a0e8208ac11500e6223c15982c504f203cc06f84b300a203ec58a96d90ae6022483695490a8e150439e859f140a3e54482881f2cf50456039888f058a01fc34486f10e3212cc0288189034a076400381c90ca60f8402b8115059e15cc2e58b9e859f014438c807f0f6907661f18657038e109424f87b483931b8407980df000e07240ec41a580e61a243788719111e0b1407980df00fe014403081a5259e1b843da81c989662c54b6c857320da) (q (ReplayFast.packedGroup 6 0x28144ee82d713e50d562a8856c85c3380498640d393fe1a7c27080d305c24d0c4fa82b30fb627f402889fb175e27e2170c62913e6034c270805113f61bbc34f8355132a199c3d1879d13fa280c1708f250aa2271c47d91670f9625c625b89f48ccf1a7c27086ef01a6462c4fa862913ba0d544ff866100a227ec4fc950109620f5492e84f68c53034c270805113f61bbc34f87a5006e0b148c587db13fa27e42d0948281a71384377869f13fe26bc33380d313fa13fc31489951ed627cc00691b712e126163d186ef0e6631a2314c69f09c2034c4fe87a309fe234c4ff89af0cce00dc2fb8fe113e6271c4ee8629039a280a314d5ab073644fc314854b0956437a2b6c5a11ab24c32069d13113fe26bc33384e10dde1a7c3d28037132a26144fa8503172a271c2b690c101a627724c2c9ff0d3e138401b8995135e01444fd841713f125c64ee89c701a63dba49ec01f171913864ff96d5140613842fa493593f223be96d8a8889c3281439789ff2daa280c355869f126a27f447784e1127a1bcc4ee89f92a02332249ec9ff0d3e23bc3d484ff0e3224f438e44e193fe29dc2709760927b27fc49e82c90d1a0acc4fc85b5290523be3d484ff12e2271c4c090d1166631a413c82c50dc623bc4d749818f52161c27f86dd0db2137c3af8b3f0eb525c63d491b7057624ba49ac9ff140a169439786ab1b661daa48acf57157d1a7e4ff89f700061a7c00189fb13ee2454501855729465c1c4ff428d8a1e0a3248ac9150dde000c4ff879d0e66073449a893d1de22f3249ec6a52df924d64fe86ef17da0e146a5886d159643044d782c50d1a49da1c2c50f0709245600189fb13ee27fc4fa8915140624d42a681cd13f924d64fb84af1cc124564fb84af0aae337241ac6ef0f4638a234fc9fb095e28147dc9049140917d603f89fa86f7141c38f435589c227f42fa89fb059220d434f86ef0f3a5b3c1aa89f513f20dec4fb483589c227f42fa89fb140615444278835140a1bbc2fa89fb09c227f44ff8be32d9e27d498689f8906b27fc3b2963a8d3f27fc50285f513f613844fe8f570a2d13864ff88d30d3e281435596d5140629dc3d4849d1c3e241467384e08d3f0b2457645f593fe014403f963a8a2f3ee42d2947e85c327fc3308a0329464132054c9f511ee2e146418a0101520b844fd40a986be02a2170c8f7170a320c50088fb0f9639dc2a88e9713ee037c146c99502fa24542f441cd839607347a189ff13f201444fd84b10cc2234c69341cd8e66072c3cf85171766277417089ff039a1a942fa8a0113f227fc352805113f612c414689950d3e142c28089f523da27da34fc18f0f3e4abc30b849f0a96161c66e428d93f612c44ff8661051a1c0467e88e08beb1ccc3cf92230dde3a1c54b899518d211ec19189f713f247b419889f5138e14245ca41cd8e661e7c1708bb3039a1b0434242e197661bd45d3883483975b04377805113f61e7c46982e11d0e27e425881cb0a96161c2fa89f70d3e00fc34694948d3f27d458b83b9127a22aa0e5c2e110923a1c5d9834f0b3e1ccc377879f19be04f43af8c9d0bee072c63493f112da27dc43a850916610b86377879f0e661a8c4b88ebb05c204f43af8c9d0bee1164634910713ee14248aa89f513f218648f68bb30f1e4cb44ff42e192e21bbc3cf87330a961a7c2c3803503d627dc17089c719da16a44ba803f126925d64fa8b17077222ac4fc893d966a34da170c5870dde1e7c39988d3127a161c4fb854b0f3e0b824b8c79f0e661d6c431854b0b0e271c4fb897113ba0b86b68899513f231f44368acb21822c5c4d7850905c125c6399879f0eb6161c37788d3049e24f62d48935007e3f3249ac05113f627dc25786ef11a627fc7f88ed50cc22a5c4d78e890d1a17d2494c1a70df2044c13b49238b922812490ce371e49247e2a68e02922b16844fc490f956223b61948eb291b73e3c3a048d3a67e0144a5848c397661e5220ec41d138d22d62588fcb12312246500873d148e1cec52e8a3d1232241425887250fc922367cc851d0e8121263ce87332409208631f880783821bb23f0c7e109911ff624c8a508f031c9c3c045d58b561752275c85309d50dae111836a8e7301445a64711839231d2385c72711a51c260288d9a870312fc1c040d38512034a361c7651dbd1afe39f966284131d9410444b995161ce211ac1650469103e107840e80af015c38442d9981a5322116c4b30459087625c82d882274e5c08e40578226015a04cc09900ad025e04b80568233046402b4085810a015a08ec21d00ad0026004811c81930024064467d804e29ea336ca4914a2168451f41d79566075a32dc5a1093234c42f685510bb519664fd89950c9f154431ec4b1116918460c690be8c1f3bcc52f435986b22712304ca3b0cda26da302ca1514165814792460393a229244f38dfb141917fe7648ce88bb7294450a817d134d15b63d28fe68a8b33ac69e8a068a77287c50e899913c2281c2a888b48a6f560cabb84f518c202e44cc453185761e9410645299f06265c4d8828913bd13ae51f8a371452315c79244bb8b6a27941938a0a894f27044da92c5137112969eb8a2e83e70e740f9839689473004529447fa056310c3da413f88be0e5c1ca813f03ce011a23bc30d002e1d7223ac6db0dd243820f9c1f326c911a62da95eb2395) (ReplayFast.packedGroup 6 0x87418e84db172e421c0798f41135e06544ca83b313ea0d84a3c89fc871f319c42a436181a6421c4fa8075001a1f6c3d489f314064a341b0880a863b034c1549087032a00ac10a86f1048e52dc0f489490d12046c9bd8c33034248aa0cac2a9210e085406f85071fc20294212914d005a040c0f481071baa030c023838f032a1ea418e421d843a141c05281c109c9087606982a9210e27d410a824f00ea1bc44b1899508a213fc4fe89f909b20704273808906ae027c39286e109c2069c4d7821d16c602cc96581490a6628147508e9f272216845018d99112e2d5c4a24533803e16ac6cc8899112a1fd458f8db101b22eb414d832c843b034c0d389af035201d4191821d06a20cf450289f3175a2e8c25b421d81a608744fd85a10cf627cc265833f14091386154821509c1136606982a9210e27d427f89fd093227e410a807509b2091ca5b82e703d24c3c59e89fb1406528c2d08dcb0bc911460e084e5013e034c1548b9707922ed40e084e506ae1d3c50180750e4a1d0447b880d0dc23df44ca908713ea03cc4d7801f1e8224f432483b10a6611442cc800d251627ca49ec2a9042a1bc4270c26f15f2059c9654357842a1bc437682598c3e027a03ac54b04b227dc03a84ff06ae0f260e084de86af299c069825913ee01d427f8357127a2e5c3d48bb50d0e27d432f8215087226bc00689f307660f2418e914d09c1299e03a825913ee13fc1ab893d172e034c3d18a05087226bc00689f30a9612d465584de927b034c12c89f700ea13fc1ab8439135e299c4e3893d01a609644fb807509fe0d5c21c800d130a555a533c25913ee01d41ab800d1406271c4f988d31afd25e640789f4927b09644fb807506ae00344f980d311a6037c53b89af1afe280a1abc07504b227dc4ee83570f521e8c3d78a03140a22bc4f9893d138e31340448b1513f627e483391ca927b034c12c89f700ea13fc07989af06ae1e8c50287af13e61fde45787b28a9f25e448c435793ba034c12c89f700ea13fc2a586f1007e1c6438e89f50cbe1a2413c89af06ae056c8db899513e6007ca80854f09d2022405380d9220e1a043fb454f8766153c25a83c900861154883454f803e071427191070112122c80980d886af27e412c89f700ea13fc06989c70de21c6434489af13ba234c2a78a0306ae30ec4fd454f81a609644fb807509fe1bc438c8689135e1c7413c865f007e27d44698d7f13e62cbca80893d13290b5e1d9862a84bb141c672407593fa01d450282d704ba15942a7848085af159c2a9848080eb27f412c89f70a96034c02889fb0aa2280c3ce89f9096216842d889f505ae141c4ca8a6713e601d478489c714f726bc7a08295003e37b2533c49901a605f42f68d4d113627747228935135e0acc0d849358d06392a16bc9fd00a227ec2a88a0301a61e7437887190d1226bc02889fb13f212c4469920684bb09644fb80d305ae27cc12e8a030f5624d42d8c5031fb109762d882d713e627f412c89f70aa227ec2598935135e09644fb854b01a6140c84384e309be09e415d8089076609744e3493593fa16c44d789f5099627e22d8c2d713e609644fb80d3058a1a247ac80df210e00ac2d881a1034e00622d8c0d30d120b1484380df0de249bc50189f504832774a8089f913fa16ac4ca89630d4e33e4482890917c61f2c12084f885af27f412c89f705ae27d42d88995110e26bc9a1893513b9221e1af95da8b63034c12c89f7210e09e41af876501be0ad44d789dd115e08042d8888709221abc5de89071c8a19dc368488792c62ac22d8ccb11c9a20fa16bc9fd04b227dc06983ef05ae16c406f8f410d4e5d6a2d8c9fd093226540be89f90b5617b41dac895163e3c6216bc25913ee0ed44fe849912c6233c3e582d715610ed61f789fd0d5e0ed47a0975b118a36c44fc43b593fa16bc24c80d301be26544fc817d1b620ed212cc4bf04b2177c2a685f52add0b5e2d88d2284b3034c37889fd11a60b5c53386870b0614247f18bb52e2a03cc4438a0313ba14a44578a0513f2540447689051b220962476c9dd13e6258c47691d51502397401c4a6793fa299c3d780d305ae1bc408d8f41097e51044698ce094cf034c4fe82d70de2299c08d87a91406155c03989fa94cf27d47a089f9097e51044f989fd11a6258c1dc8a670f521e8c5018a050ad615a46e98acd121f241c4874a67935e0b5c1dc80d30de227f423e84e1932a2eac94644818bea280a23ec50d17f50b5e46984bf01a60b5c344848085af27f44fc82d708fa143427089f30f5e2c3c4e38995011e277405c89c704fe27d40698f5924ae26ba270c47d0a1a265416b89f5095a271c06986f106be0a442708a030f521c6c53382b313ba02e466182e71a22072c4fd8d131409299e4e3829106be27d44d78f41003e080403f81cb13f62814947891889c326544e3855713f601445338a0488fb0b5c25689c7097e034c3788fe31406155c4fd8051140a11f453d8c4b09c129ee06986f11fc627cc5018a7b138d11f6b8c87af0e460b1467b42d791a612fca2082d713e62e8423e42d781a61bc42848fe31406155c4fd8051140a271c16b8c4b14f72654533c91f269529862de8b70923f271c40f8c1c85af155c4fd8051140a271c16b89dc8a2f16946b385168d3f56ac6f146678a9a366444b8b57123d18a62a68c7e89c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d5c2ad855d05e21d0a235c6872e2a199cb6c89d10962276c393927f08d5199e4ed86f10d0e0e6c4e483b3221a26ac9a1807306b246bc4e846498d122ec231acd3d0beb37745a845d391ee241478345c98aa2039a2ddc8fb0f960b3c2f44533940e41344e544e19be2225a05bc4b10b6e02dc27a44d9857a06fa263c2a72295124e00096d88903026408143cba5c60f2a235cdf112062d42228c119010d111e04787e0880b0eb400c43e98b7e342219ec05114bd0cee19d833d000d0ed617b90eb05460ccc5b682db02c3556c0b08008851b1b74b6541298db63f92069c5f309be1014a5e40a98b760ca43b7401981a604a434380a913ba01d437883e91406528c3a088fb0f9611444fd801913fa111c1da86fb0e3e0a344f9401980320fa4501807529461d0447b881f01a602a44ee8129043a265434389f70a1200fc3d78bb513e630744e3445180320fa4501807529461d0447b80d301522774094821d132a1a1c4fb8051088e142401f87af176a247c4f94447940a00641f48a0300ea528c3a088fb0f9623dc06980a913ba04a410e899513ee27f495089f887d3034c094841d07d217d220ec7a9007d0fa606981290d0e01d437889fd076a1c7c38d926f0f3a27cc4fc8a0518560a321dac01913ee034c05489dd025208744ca851b04f20aa44e38b2d1a95087615a894083971a1c3788dc71fb104a600c89f700ea25d2054c0a9025200644fb80d30d0e27d41dc865f00ea1b542578a7f090104a600c89f701a602a434389f5077201d40e584c68153034c3788129015208745a740a9803227dc054899513f2540403a89c704fe383463e421d815254044fc8129003227dc3d287af140a2df44fe41cb90da2b2c58b41298252280c4f980a9132a00644fb807501a61bc44fc821d13fa072c02887a313f6380c20e88f9023600fc4bc89ae839700644fb80a9132a27e4a80824f0252528c50189f3050a2814457885911d904a64f980a9132a01d44fc9501043a27f446981cb140a01fc3538cc913f502a603a80d30de202a44e38bf90582160c4fc871f13ea14344fe8129076a1e7450285ab1c5d0ed64fe801913ee280c3da805113f61684333412981a61bc400c89f700ea49bc50194a3254902a606986f10152280c64380d30de202a4501819513fa00644fb807513f20ed428789f509323fe41dc89fb1a6e0144593812914090ed600c89f701a61bc40548a03032a27e44f989fd0e321e7450291730be906562868fe28153088c03a873f294602a4b8c80190e7e5c22094c8970e0902a64f995ab1df5006600c89f3032a265409489c701a60fa434483b5140602a427f9715087228144ee839913f102a600c8129076a280c1f489c7032a27cc03a80d313fa174c05493430e2102a60548a02876b034c1f48689003227cc0ca899500ea1bc44fc841313fa08744ee82b307d227e406981b1111e1ea43ce844713fa0ed450243e9935e0fa445690c0888f00644f98195132a01d427f850312e227f21f4c129138e06544ca801913e60a4441283e9140656ac11443e9902606544ca801913e6034c94689f50b621e742284019832a265409489c701a600643d585b11eb229ec4fa439b89fe2d4a120ce0106e9006650181950252034c1cd82c50d12223c784908709fe28144fa802b0032069c120439b935e19dc50194a300ea394a0cac12900ea034c37880df0a0e065415a8fe1210e27d41cd8037001a2ccc50289fd14065644baa88da8737271c4d789f307361e74aab439b9406528c6bf419581a6037c4d78129138e01d44ee827d032a310c22380d3032a310c4f985b10f521e744fe839b140906564fa80d301be26bc09489c713ba09f403a86f112c6065401b8fdb21a228143d589fd1e82280ca5184990c6a236c6f186af11ee23c41778e731b222c7c313921307d1111e50194a30d3d06560ca89fd13e627d406980df109a26ba1cdc9dd01a6037c4d78129138e09f403f89fb1f7216946cb419593e6277406980df135e04a44e381951406072c3fb8a04832b234c03a839a8253034c0ca812901be09362c1815a8253111c1268129057627cc15f89af130a11464438a04888f04a415d82bf04f2065450189af13e60804469899513ba01d44b186770e8223e447e8e450f9256ec725852708d60c745588075088e0df21b0c46b15024b943de431d864a05c41b8424d82520aec4f9819513ba26544fe807513f20876477863d124504a64ca819513ba01d4069812913fa08740d889af13f2540412689f3063a18f42e4424d81a6421c4fa81b1135e007c0ca89dd051227e44fe836100a227ec1ba887510fa2d5c3fd8f2501b60364501816f01120c340f9824c86c327d44fe849900ea114210ec0d3210e27d409489fd093226540ca89dd00ea08744d789f906c2114650283b50e090d8603a80d300a23c244fd863d13e5087609489fd132a06544ee821d00a21e743d28a0313e619644fc421d832a277414480d3210e0c743d5821c863b28144ee89fd13e622bc3ea421d940a27d400f868313fa126403a80d30c5a258c50194a311b618d447b88fb16ae1fd43e593cf09261c143b48d428253034c84389f5132a065403a86f112c613fc3ed91b701e61c7450288af13e614a44d787a90402280cb1588db0d5e23e447e8e450f9224d41b88129092a4de20cac0d30552) (ReplayFast.packedGroup 6 0x34ec02886a900fe297c4c58625037315942b388ab0f961ef4b82908281b3190c02886a514b21a1c5138073138601fc34c80010cbe27c420284b32462137c04481b90a0e26a400f82890a5e0362321c54b00a21a9452c8687144e01fc52f80fb1a75186e53e8e7486af0d5c49946138e5a547a2fbc68b186507ce18681f3048916e637a87a71172230a054c0a910d21ad42dc45f3985203822e6c5a10b56253a2c4c73d075a1bc48d144a580a2285c03f8d7888f71c9c3584301813e138a0fdc215100107e64e4899103f2275c0fd89c5135650c41808aa3139e237c5ef88e71c8a02e47118bd3138e167c4ed86f50e762b24191879b0d4649ea180c1f913ae39544758aa283f707e44eb8991139227444e781fb1caa23ac40441fb938a264402889db0d7a27220fcc2cb135607e44e789c5139226440fd89cb0602014407689d113a612c42d0841582fa104624c8d4c860327244ed83590f6507ee3788687210e1c7c38d89cd0a12273c4e988ef194a276caf6879d13b107e64d589c513aa2724a18864683230f646bf89bc831b297c50b8d7f1385049e1938e3c81db1b6c0c687a30dde049c38e82bf2e2a03b4349418d866203b432181270f46063435d86b90e222ecc0c88006839f23943f2419180be22920c6c7a3031a2a5c3d186ef024e1c74b8a80ed0c8620d434982c50322017c5c5418d8f461bbc093871d2e2a03b4321859f0b9e2ecc3c781f9106a1a4c162818d039e1e8c37781270e3a5c540768693056620d407d865f03f6500c00c90fd0772162450d41fb824e5c5407d865f21fa07be1d983c8839f0144255885309c6137c96393cd082106360768643176620d42e787a30dde049c38e97150d260acc0e782c501f607d43c7859f04f2197c351854b031a1a64a4381fb25c607bc173874911ee39cc40f8ce70c4651241d987e5212a08aa0fdd4032d0a47945478a7f11ee39dc8a7418d80a2163455b8019060a4fa416e80f980122ea2076c0190f461bbc093871d031a190c07c8bb30d761e1c3c785cd0b9e014420a81fb0bee40cc10b82dd05ca431c18093770012128430e83ed01d907ee3b2841511ca190c07c8bb30d7607ec33380fb08d7360c4ea441583f6063432180f90f0e1e3c09384a5082a11ac4ec44158f46049cb8a85f7042e0b7417f830125c6105488341fb8f461bbc093871d04f25c5432f864301f22ecc35d86a300a211ec2558853200e22c40fd95ca88f711ec269c0fb240d11ee09397150cbe199c07d8051136e26e41dfc4b11a4d0e1e17382dd003106360c682fb984600620c6c64301f22ecc35d81270f461bbc38e97150cbe488cb9f91b701f607d43c3878f0b9e1a8c02887650d32006401482fb0dd62ea4a94838700860634ae84387801233946d082db09420efc17383870c3a107c272854b07a223943f18c5b15be23c43a4862e85f70b7417282fb001209ae04284d283f712c43188a4481f31e8c377856f003211ec32181fb0be609ac09397150cbe199c3d18fd90dde1c743b28349069a129407d8ff105961e2c472849f12ba03e4697841e8be7049cb8a865f0cce1e8c7ec86ef0e3a11ec32186a300320d2449d834d01f6127c4ae84850c26186c07c854b08fa107c1d98a7f284111ee3d186ef08f510562f984150791190e37787a300320d2e39d8cf10f220d2c5d945f18e66467c66f87bf000d15be5ac8018894b161c39987a3124a261437781270e3a175c077d32509d203bc4b6447b8f2a0cc639d801884d707dc3d181270dde46dc5cb87330b5217dc5d98e47032210743604127824e00620bcc27f23a1049e321812702f20d341a580070f461cec3778bb30f221a8c23d80fb06920ce4191876509fe2394284850d00a21294aa881f704d63aec8aa86190a9647941988a2f2e562862198c56f13320cc44f0456f877219d48f68c6f011e268a252c50909fe286c51b8a29147619ac56e41278eca13fc4728127213622c2093c5090c8605e41a587a30e761bbc5d987910d4613fc1f981270be2286a1f9ca2f143219ac2b741278a12190c0bc8339069a0d2c00387a30e761bbc5d9879117ee014427f850d0eca239419183490d461a7c2318771094a39fc7018d77148a268c4f588f711f223f42db82851cee2f8c72287c9197a049c1f9812a8ee3142407d876509fe2394028927914391a7e07d94030d3e286c50e85370aae2c4a34fc69f280612942f8853717c6213a2f8c5f114751a7ea0188b1116e2d5c43d8537128628da252c73f094a155c3358bd5146d17c633595ca82f31d9427f88e50a1214343d186ef0d3e006439d864319e22a5c8c8859f176617342f881f90faa14dc43a8b570b1207dc10b8179290d16263b288e50e762a5c2cf853710f22b7c43a8b2710f6500c0288771289253fc2c48f7116ca0b9c1dc8c6d13c11dc63b288e50a6e21d4593887b280601443b88ce30b1231f42ab889d25a228723eac73b04362ad497e47718e7e01444ea8a2f1346129463e88671cee2f7c47b8537243e3714508474f9cda264414489c48e231e8c9968bb3152d1b6e32180188d3f13fc5148509143603ec3b288e51a4a494a321c7a30e7621943218bb28ccf1424346971488d7273c39f846b2efa2754028971513a21a348bb84b11356271c028872913a219843d186ef12b646cc4e4833916b218c42cf88b10ee2)) (q (ReplayFast.packedGroup 6 0x1a9c07d8a2700a21ce20dccc2902121bc4353800f0d46007c0dc8667203a276c24c82bb067a194c1e8838f08011c4652096c313e10cf6374861f013e25320dcc1090de2003c19e8b110df606e480e433d844630a435380fb067a06e403f82191a060e9a10cc1090d461c44743859f04310cf680e8a3900a21d220dcc6a701f606e49df86a30c8e297a0dccb9903720cf452441b98d4603ec00c87d314821aa486081b91a751d1e02a80188db70b9400c46c18de21c6234fc40116122f6a102c79d0e31042635286a712961a8c08482051d0e167c377800f0f3a1c640768aaf00a203ec52286c10a0e143c3be8d1b0d3e15342708d988d831a9c4a581090dde003c102879d0d463a1c38d873319be03b455786c10db607dc15485a908111b6e4d186a71296014452286a30212081442483230f3a1ccc0768aaf0dde45dc00c870913d61dc451d46c193460144522827910920c8c3778b1113d61b6c51d41098d4e252c35186a50c8e1e1c353894b01da2abc02886c101f629143c789a302fa28ec2d084b10c7a17a44f5889716ae21fc90f87470a4a27fc8bb82e702121cec1a48dd68f1f1a9c4a580ed00a21b04377800f01f61e8c3c782c906f6346c8e047a38d4e252c0288a4501da1b0455786ef001e03ec8bb82c106f61c7c51d8e070a1e168447d92110d3d1e3e4de878701f635fa360caaf0aa21a94522437385221a8c175817d27120dcc19186c70f36167c2f546b5857649da2ebc283059514f66ec852486ff09642c440398536080441f8039063a2a02185c0d12711067e2d8908706fe140c37884b30e7a067c0f295ff03561954374830a801f1a9c007453186661d42077c01900eb13fc3d4871d0b0e1cdc2eb892501de31a2007c00f00fe1a8c07d807501da1ccc3ce86ef1d0e212466f83230d8214c420486a5148a28ec4f584b10f1e14f40fb91770f4620a47a489a30faa1ad434687be8fab03ec7a387bfa40e26f23d1c5310d4a003c51d807f148a12c407d8df08f1f003c17d80748f17391449a47878d4a28423bec6a5145d14c6343800f00fe197c07d85310e711dc6b8f83748e7328741df8a1a8a6314c432f800f00ea1a8c377879d0e66337c743859f0d821a2434380ed0812086403f80fb0e921dc439c85a91a4e3f6c47247718cbe003c03a86a31d0e167c3448687043203ec1df4749877e290a298c00f00ea1a8c42486ef0f3a1ccc66f8e870b3e1b04344868701da102410c807f0a621c440fe8a43134227a445184b11a891c463518849064601fc07d8711135626e44c789ad02f312c40bc47118d461ccc424832301f61d3c00c87d30e7221344cb877d13bd1b6e1ba8d7d1591119e59e803508cd14c603086ef0f3a1ccc07681f7062a2c0c2d48fa50ebe1d7429882bb08cd0866076807f143626dc51b8a39043228a436d8d2905f6282a233c1e708cd1b6e0768a39136e00dc4268a0a8d831a8c03a800f037706ec42446b5801e03b403f869f155e1a9424c8a4514763fe45174643909a285a141c1f70031036603f88d701f6349a03ac00f00fe0a0a007c07500a21a9c00780d887e31ffc4e040758d4601d432383f08a5f4efc0768a43133e463c01b8a2a87e31a9c141c65f01f603366818d26812b13fc8db407580ea03b4af180950d4e285a04ac52f00ea03b432f86430d1200b407d86a90d4e003c4e1818d149627c4100927f140a085c0668e030ab60252066c0ed13e2289c47b88f91ce62f8c72292530c46392c51a83b307e203345208d03197a26a204ac28301da289c4c58e0319b615742ab82e70fb21ef451a914d0fda2a044d48171003e025418e40758a5e1a24321865f01f601d41be8a511376283c1eecd7f13a50df61be89c1137226cc2a88f2511f61f2c69889b686fb0df42ff83dd109a14ca2ffca0d0aa228521bec37d142a34ec503437d84020df41eec84d14490df629981078bfe380a03ac52f0c861a24016865f01f61aa435381bf14a2294c4dd8a1f141e01d44d08107053a2a341be40758d1226ec1008a4312f6088c32f829b003e4a148ac85570aba156c03a873b042e1f643de87ed150205c41ee8095812a20fa1eec1710d1226ec14d86f1063a0dc44f48323104235ba04ac7f5012906fe01680fb037e27044dc89b3136215448c78f25136a23ec08387cb096e263a0dfc02d01f606fc5248a25142a086424c893514662324083880d251a269a0dfc223005a06fc8ac85510ace15942b0810712ee283450e899f093224d414d817d003e23243fa87eb012906fe016862d037e2834503896704323c9424c8a0911ee23ec08388570f96265c6988d9907ba169c58041bf840206fc35a87c7277a287235ac99f13323c9424c8ec9126906fe01681071ca2381a083c2c10a0e041c0df469f8d4a2882333c6a30c8f1f4c00c46438d0e14be10286a70cbe1a9452c805101da29149de8aae840b1a9452b41bb86920062007c00f0d4a29643438a2714be03eca5d852f1f4e34ea007c6a514b21a1c3448a5f0cbe03ec00782b52da21ebc0c6927f042a06ec26382e7040906ee5138a3511ca494c5df8acb05ce23e43a141598aae10ca007c1bb001e29a410a82a902b106ee4d48a271386007c0068a1704020a6c633880b037514be32180510d4a29643438a2700fe297c34c80010cbe03ec259849309be407452085071352) (q (ReplayFast.packedGroup 6 0x1ed42d886c12e26143ca8640c5815e02dc08486f1001e1a8c10e802903760d241a78351000e0f8c9c680c504c2421c38d86bf10861e1447c8681091106ee1988109016e1a8c007821d00521bc43c9879b03761ba412080110db5090637486f104ee04a43268715097906ee37886a32536305c9d88018815f02dc08486a7001e1a8c08380af03761bec1328a15043a176c1209087268609e40dc89c08483294410e89a70cda28cc14e83912342226445089d91cee1f243dd808903f60b9c7fe89c1047319e49bd41bb8d4e041c0578a5f0d4e003c08486f11622285c05b8021138608744d4829b0373164c860410780a201fc52f40af816e042437886a7001e02bc68188e50962140c1028a48815f1a8c0078109016e1bc408381b91d0e1ccc10288490f3a140c0b5871b08120184241938d047211e40d58f09038e16a421080af22720f320dcc0b70d4e03ec01083a682ab42244be8874820f19b408480b701f627bc3788d8f1be25b3c43a90bc816f0364351800f021206e4083815500a206ec05b8a37143628e44f28a3f153e282c1be89cf048226741db84b686fb282c54f8a3f01f60e82120ca9f147e286c37880fb05820dec73d8a28816f06ec06c86a3001e04240dc810702aa014407d80b7048229445128a490ffa363c7fc80df14650906351810901b206e40288107001e05540dd8241016e1bc407d837d07f2274c160837b053a28b45468d7687f345ec90f437d8372014407d837d0b9228721bec6a3021203640dc8051020e003c0aa81bb048202dc1be8551160d0ede9b3889686fb03ec1be829d1cf628aa120ca0d141e281c50a85ff160d02de0dd80d90d46003c08481b9020e055402883b70a7602dc5068a0f13be265c120865a816f06ec06c81b900a2041c351800f021205541db853b0de21a9c05b83f9053a380a1dbca51144a27bc33689a70bb6104205bc1bb01b21a8c00781090372041c0aa80510de21a9c29d83f9016e290c4f3899f0a5e19644dc8e9f03820eda05bc6a3001e1a9c08486f101b206e408381550376014429d83f91e4a041c0dc805103760364351800f0212055435386f10a760fe44d086a9016e20dc43a40b792f602dc4348cdb1c060bb42ad8c9e87f3014447b88fb17c61f2c1fc865b13d227f44d0873b050a02e420ac4f523fa39721fccb571732290c7c4899e83770364351800f021206e4083815500a21bc435384ab11ca341c0dd84b11486283450e8a4909320df44cf889d050a14bc0be865913723a7c1db88f711f639743e5832317910ede90f8cdb13a20b9c15f81db1d010df65218a1d0932037c0ad89b913a224d4764921e8377286c51c8a3f153e282c24c8e0311f223ec72287cb126a12dc4db80df1339055602886f101f61bf47438733040a21243ce859f064605ac38d840904f2018423184830a6a16a432b86e903ee06ac6c4851302f205546838253105e1f2c0dd84b104a3286c4ce8d0d141506ee6a0899f1a1a28320aac1790a2606ec4b98a1b133a27944e78a0b093219d40be85ed113222847398d910f92188c1288f63076e05520ddc37d03763504506841513cd0df64cb8993167626420ddc37d0376228443e837513be34344f0437d9392272c20a89c483771f2472a8f4913be27840be8f6309320b9c2f6875f112e152c2ce4179947227a452189d302f22682083c1b90212003c35182650d46003c08480d9037606fc35388e50372014414e810714a2283c50f8a2d1376380c6bb82010d0623dc47c880d1c8a24d41fc81b6820f0a740838a0b140e28542e6915e837f1bc421c8649034e0e3c28986e901d23482083c1bf053a041c4da89b713722704562920a820f12641008683020e28fc524837d1a6106fe50c89b3144a176490541bb8372014406c81090de2003c35180fb080200ac1c782650376287c503896b1332286c4d98a1d144a05f4100829b0b4212c42a885e9112e228443f87c90a4a148c854852702a234d20ddc0d90d46003c08481b904ca1bc4200802b071e03ec0dd8a51141e26ec6bf89d30552085419e81c10e8d06ee06c86a3001e04240dc82650de21004015838f00a212640df81bb131e26744cf865b06fb1e2c44d41bf81b226c434186a90372014408480fb037e0df2132c6f11d0e21243ce834f02d61c6c00382610906195a0ddc4990d46003c08486f1080200ac1c7805101f605f429789b7137216842f6889716ae099437086e70c020d5c0dd837c84cb01444dc86f10caa070479189c1109209949c8452f89320424378800f0d46007c14d852f0dce199c46789348ccf0a6c00f868302fa12643fc885b0f96037480d84b701123362297c6830ca60f4434f4401856a0dea0dcc6a7144e06e44e1901d01b2190a0dcc1b90d4e289c80e849901b2285c084800f0d46037c01589a902fa0e3c4f880731482340c7db8d4c871f1bc45aa8649034e0acc61986e904de078c91541b98d4e289c80e8a41093228d40dc807f1ff2292a0dcc6a7297503661c786a7001e04240dc840118520364a5d44018de21e949249276871f06e408486f10d4e003c162926f24ee52ea0dcc1090de21a9c00781b91e120b145138a4124de01cc55241b9801e042437881b904330b1c1bd41b9871e1a9c00780fb037226a44d080510d6a1bec10c852f134d06e61c786a70372199c4e1438f9852) (ReplayFast.packedGroup 6 0x1fc52581b3148212c408340af94a628d400786f1015e197c34486871386289c24c80b70f563f6c4d4801f091a232436681ff01ca276c14a8dec81cb1eac15d830d072a0e740ae892b032502de52980af0d0e289c3448643138502be03f800f015e340c50b8a53016e008406f8a27005629047db89a9093205f46a689f1056603161c78c3303ea3dea05bc9c32212285a057c6f100fe1eac58782191eb226a44e18a411a063edc4c6887d1caa1c42055c0ab015e02dc0728021018a12fc46b8a59020f03ecaf740e5818a29645298237144d031625f8a5303a6235c00786f114a6362c51380211386042c4ed90c1221222ac50b8b35070a31ec4d440b794a6482c52f40af8156294c9058106815712fc055810714be235c05784bf01f6039407d86870d1a518a057c36d14821ea425f88d71496003c07d8a27050e2594534925323da228c4558a5911762f7c59a86f10d2e4f1c0ca851d13522634047971313b502ae25f80b6801f03ec353803901da023439f800f146a02bc0ac80aa815f00e407686a7001e28d407d8109011a02bc0628a170266276c47b8e730bb2270c07985091045003e353803901da03ec351800f0212023405780c5142e04cc4ed86f109fe1c7c16089a9164a270c520824f031a23dc0cf84b10376194c1e891850e2106ee373861f013e376c701419f8032085c0768a4b2db22c542c483a5013d063607686f109fe1c7c16089a9164a270c6c88710826703b4520873f243e0bac13d88f7249602240e78b1508990316353803901da0424378800f01f60e6c472836517420e9a057c03901da042437886a7001e27c405782af0f5e1c6a057c03901da1a9c4f8808d0212003c35180fb142e02bc4ed8c4b176a26a427f8509146a289c015838f1386203c47c80b782b2380a057c0ed142e27c439f921f11ee23e4057897f031902be0768a170de2289c05b84ff080210e405740b781da108c51340af9386203c4d4408d8d4e00e4076800f02121bc452f841d0826041c68180fb01c900e608486f10d4e003c35180b70072290451c8051146e023451f8e870e6608143ce82652056167c66f850313ca267420488e5145201849c6854d03563c2467a8816811b00e43538a4100a228dc51c80b70212003c35180fb0e7e15443238a0b011a279410e80d1026626744db82a9210e381c27588fd01121f240fd82e71ff9023601c86a7148202dc08486f1001e1a8c04680190e7609843ef8655271a187c003834d00ad023601c86a7016e042437896cf141628e45208051146e154439f89730de203ec4ce817d015e459c5148e0711ee23ec2758e730f9602342f788390d8a169c1b040af9472014451b85510de2273c90f88fb11fa1f2c3e4833106e500e60cf86a7015e00e406280fb0b9201cc525419f818a00e405780b70212003c0288f0901a2067c16481bb13be279c2a8824083771a8c08480b7015e00e40cf82bf059209e402880c50d4e03ec18e80510de21a8c07d834f0376152c3ee85510a0627441fc82eb095644bc92541bb8c7a3a7c0e5419f801e042405b803901a2014406280af0de21a9c35180fb210e23948ac81bb033e5b3c38d877904820d442d0899f03970a141db41bb8d46014405780c50d4e0e820cfc051210e456447280d10de21a8c07d96cf04820d442cf85a11d3e1e6a062c039015e02dc084800f203a0314068c6790566044c76040c58de201443518f09141e5b3c4d08a43096227a414280b9018a274c8b391591c0623dc1be873b13f9031652184b101f60fe201cc6a30072031480e8647141d031600786a7021202dc0578039018a03ec0cf873f0d46072c06884a30bb202aa08ec2af0de2179424592f11d7e0f441f0833b09e604747ee40d191ca1cfc02886fb037617fc703821d0b9a282447b88fb132e181473b8be30f960ecc3dd8cb70bd2122c068839125e1072e39f85030396014486081bb159623e4792419f815e00e439f80b702121bc4353800f0d460f340288a17080a421c10c82bb0d322814246819f11ee1f021e6c0af00721a9c35183a181f60c762e481bb9496191c50640c581f603144e14039815e1a9c07d8039138626ec062c0510b9226e201cc0af016e042407d80390b060f740dd80510072042405b80af01f635fc2c185c913a100e606281bb00a20d7c05780b70d4e14a401480390a060c741d086a907990c7605780b70072140c014835f018a14a40dd8051040203ec4bd89e91486268435484b10742156c2ae87e5107e0c7455843cd840215442b385651732279c44e8c9f10d20c947348cb0874302bc05b81090de2003c07d80190e760e8412080510d460d3c1dbc0b902fa380c47b88fb1cba1f2c40843a180a21a8c4f48a431342380c25880b911ee36445f18ac906461e6c2cf84bd07230f4427d437d97c6105201cc35f018a14a40dd8051015e042437886a7001e1a8c07d88e522b2006439d8261007227a44d08e03017223dc5f181ab089613da01cc05122b22394351824106a2167c23985a10f362e644cf889d14560c8c72e803886a3356c1a7c5c9133d098639d806100ba10245e24241859e264cba98e02837702bc1af873f016e042435380fb203a1ed42d885c9086503161af80af0e7e02dc08486a7018a01443da85b10f310316057835f0e7e02dc08486a7001e03146818fb71f4e)))) (q (q (ReplayFast.packedGroup 6 0x314001897710a625bc4b9806d00ce03744bd854d119632da06ec95306ca260c062800312ee25bc4b98049009600bc0189009036e03b43d48a77131620b44af832708d1019e1b28983018a000c4bb89730092012c01780312012019c034829107fa03744bd87f101da2c7c55f898a818b126c3b28973018a25ec1e684f71c5903161b28983036e255c062895b0de21a24592806b00da14244b586750866566c36940c5836e255c1b289830d120e3c4af82b30872069c0d880c50a1a1ebc284802b1a0207d49b640c586ca260c0db8957071e257c4b9849b018a261c393897b01e20c8c6f78962871f25cc24d8765036e255c1b289830d121bc40338069071e259c20180df0736254c1e680b904fe347c44c440386ca260c4b7848d12e612b41c78967018a261c24d8727036e255c1b289830d1201b42ab8d4712a65c644bd84e1196d0e3e24d8973018a261c1b28983036e255c034832704f64e2412a883b01722c7c4a989632396037c241425584f60952062c365130603141b8c47312b503c6034806d09ee3c345d640c586ca260c1b881b712ae1a24378841324de03144b7896712f6126c034806d01e20a444a996cf12d625cc27b85ed113619d427940c592ce25ec24d81b712ae0d944c1868901be421c4a98973005623bc062895e83eb07d41c740f1836e255c1b2898306e21a24378926f12ce104c4bd849b00d201b44b984f7095a17b444c88a117c61f2481d84f12c0602cc1e8832701e2257a1b8c49b036e255c1b2898300d601a413c82bf058a0acc4ad896712be0c9c2018370893706dc4ab836513061a24378806900da262c5cc80ed12f6126c4c3879d1b121c6c4a982b312be25cc27b84b11a99126e2c9896713160d944c180ed12f62e64395855109360d944c181b712ae09e415f895b1c86129a24dcb9906ca260c4c580ed12f6154439584bd0b3a126c4b7459d8b26259c4c58365130603b44bd8b99036e255c34480df210e254c01589730c7a0e3c4af44bd86ca260c076897b00d601b435186cf097a233a2c9c98b06ca260c0db8f0912ad14d616292768807100c41f452f8ce6446a1e5c0270586063c627919b02d2059c1e5820b0ba10d0e17e86d90dbe2bec1a1875c8a4f25ec2d0957289f71b6436f87ad05fa09a41a1875e89ef16842d58b9880e3070403844f39c8a1a9c85943658ce601ac036836480e30294038819b26c113ae10d931c897b1f2cb0c444780fe25da1fec06700d225bc257854d088d053e024804b005e00c480483d500d6019c03680ed13161aac859814f119225dc42b80032db20ecc1fe44bb8d56053a253c2eb2dc1128e1e084de836f06dc657880a836f19dc0358067036d126e2b090ab2c3112364b18483875a25da239c1f712c5113618693ba879b25ec4c583cd2ae5112e7a98160886725ac27f90da885f0f042724423856e224a20ac04725c62e22209c7a90e35043616480a5229644ec086841189ca106c59b43f99be60dd21f1c50126450f7637a87a70b720d0435c96bc81a717e406943418f261e441a08bb2879b16ac4b943c78782339427243b797520b8a1d3d4cd07290e860109652872b008452e437d981a1cf416c8e8f0a8d0dce24885a30bc90db683a84090a7d0d9637f8b190da50d8637c95cf2b4e09c21a8c73d0ae6045c2e58c36868f008435383470b06047434381d3051a0084202822d120a2f8c1a8815d9416057462c422d8ed608b43b643519206241c5ab8e451b46129a1a3c11d051a00840018d792c5a0d1c353876b1206241c5ab8e4503a227043f98d3c869f186c66b43478042000c143c37719aa16d40c6c3d91491047608e85090f5e46dc36c818d003107461ec93d71ce9047614386870006074408e4331ae061694559831d87b229120e8c2bb061a1eac497838501ca074437281f3862a02fa0e8c30d03e609140e8805d26c90a3696b83ad28cd0a1e146811d880a00841438c431f6e0a74767829d10a627045198a49147e29444d3867712322df4a138905121202e41d98be30f9604744f7428781f6000c143428d8576126c3d5892e850f3edc1bb829d1b3e292448a8a5684cb0a7476742418f5e00fa11bc91917e64b12116c4bb10d507ee7aa8a2883a75c4c4aa8bb4839f02948a584e5078a431a0e5c2c1000608b40528bdd229504260848f8e837702240fd419f8132138a0c6c509172a1b7c15d973505ee0f1ca3b951300b2063cb7f8eaf000e15cc348415d8b6a28320acca49141a33444dc414f8bea1b42099c14f0005042e16e8347068a001a084c3ad25ad03be193921f17e63842066c6092b9502ae7fd8a1a8043008447880fb0156270c0398d0318b502ae2ec8021801e0084378911714b1008606680ab146a008427f800f236e03bc8b380f3144e25946338a59148222c45ea40ef942e003c4e18c910cee31aa066c0ef0d32297c0558a35004213fc07d89db243e285c3d78cbf0cbe124c06640ef815628d4010810b01de041e2c387a90db226041468b87027902de2c387a90db20a34492886308ba3272010c0ab0042297c5298a351316003c7928e031496152c2b38565096601cc4e18677015e289c28184df0766188c4518b8f1176231c7b486c900661244430842e815f19dc7904021815e296403f800f004202dc4e140218042289c5208d031f6e385205bc0af14b2) (ReplayFast.packedGroup 6 0x152c55b830f0eba07ac0f3844d23ca23543f18b3515be0fcc106849b229e023c266420d8f5e0b1c0c7960f0419126e6ba867513310d1e0ae80ad05c312a400c40ad85c202b4377806f25ae02dc4298ed4815b057405b80ad068e26d2056c2e100de1bbc010818d02ba1bbc01086f1015a2e8425340ad8dde1bc41bb86ef00421bc405686ef004216d4170806f25ae52e2170c6ef00de02dc3788a57145e008466a82e114890d1e0e1801883a32e841a3415d83a2126c05b806f071a1bbc01086f302ba283451b84bb0f521aac27989d1181e26e470f899f0d7a364448280fb00cd13ce14184bb8dde0084037818d03a105760e8849b016e01bc1c686ef00421bcc378872f09760c9c6bc832710a61ea46c08df11c3e21d40ae44bb8dde00840e8806f016e12ea0e8c49b016e1bbc01086f30de228bc50895d709e6268c0e887a91c3e57644de41d18dde00843788a3b00de291451791cb12062d5c0e88a5689e701bc37886ef0042335451d8759071912f64da899b14522864338914889771cbc42992b6893701bc05b838d0dde008424d86ab097628dc5148a0b14361cbc193876d10de241225dc6ef0042126c05b838d09762824a7e8a1889771bbc010806f016e214c1c684bb140e28742da8393143912ee24d86ef0042127635591ec893701bc05b86ef00421bcc3788a3b148a2884aeb91cb120a39cc9298a2e839f28fc62689ce820f44a452440b789fe01bc1c686ef00421bcc37886dd093602dc1bb82871af22a54193890316ae073cbbe849d04f6152c2718089246a041a0e7c49b0dde02dc37880210de601bc1438a95120a36441c68d7906ee1b740e7944b0975073e24d86ef016e1bc401086f300de0a1c54a89051b2235e41bb838d039e12ee35e8606839f161427f86f30dbe1b7403882c102b6073c572449d864e5df48e38107a35e292205bc0b7020d126e24d82c513021bbc01086f1093a129e4de83d91381127624d898105761bbc378977d09fe09e41c68377058e181c05c806f25ae127461d8a44893b0e3436e825707ce20a224dc6f10dde00840378981050e13fc3d787230cbe4b5c5e8406ba5ae295c03591ef29d23964317402f805e3f1a224c02f0891123601785c0815300bc0544483805e174a239c02f121d11a60178d34865b00bc196412d805e04b2091c02f0245111e017878c886700bc42040bd805e02f2217c02f104d106e0178af085e300bc1784403805e2a021cec02f1ad50e060178868809f00bc0274335805e1f62019c02f00650c6601787bc861300bc64f4213805e2a0a037c6f100061bbc37986d90dbe1b740378381162a5b6427f93cb2b8a084c44f81ed05ba03ecb6c83b3004201cc08c82d907822f3c2cf9659066a500435842138de2000c36c806f2db20e049e584ff162a124c60886f1000601bcb6c83b302661bbc01086f300e6343c1ec946e8397283c2e68a0a80df01fc07d86f1000612fc28d86ef00de1bbc01086f100fe000c1ce970306ee16ac01c85030db2079402286f30dbe1b740e5977d28b2084c94b93290a96137c271831905c5072e37780210de201fc00183770b56140c36c81e5008a0e3436f86dd0396181c4778d7905760c2494b965d0a960ff626f83c1013d0f366b8973a873b01fc37786f106ee5c0c03985f328290e36379838d13de279484786ef071f008403f89e71a0e16d46a4438d8dde00841ec908e870315cc001437182ca30f20f9c051061a1ccc3d081f286cb0bdc10b83391c310d5637e8c470e01004e75b8012862f1c9c5b742e18aae3b3a117cc730dd61414117420d873a079c106422f814a10ba0fac67f19d506ee181926c836f14043cf8c2f0b0e49b45bb84df0836328418b41978f421ccc23b4163912e17920a7c6892e4504ce00184ff0f5204ca078c0a5045e01c401382bd030e31cc10a8aa902050376514854d1471031665289d280db017402f810b02c501ae49c8a3e80d30e3498381e080cf08b41d6849c80970084bbe91670159012601787d680632ac4017c02f0062012402580c52012019c4c380f101ba019c4c389730092012c0178031018a40241b28983036e255c034806d0a361cac258806b12f613dc6a685510bd6257c44c88970ada39dc5ab896b268625bc3a2913507020b9c0dd895a80d70d944c180ed00d6262a06ec95300ce261c4b98049009600bc01880c520120d944c181b712ae01a406e806b13161bbc07696cf12f60d544b540f187b22e6206ecb9900d7019c4c38049009600bc01880c507b24022033c3651306111c03389730092012c0178031018a40241b28983036e255c035898b0dde03b43ce897b231625ac170852680d70124025802f00620314804866112e60124025802f00620314804806b00da12ea033c365130625cc024804b005e00c40629009036e25bc001897700ce259c3d580dd105a18a4335814f12f503761b2898300ce259c3d580c5000625dc429896f12e60124025802f006240240db895700d201b4078897b09ee18a46a680dd12d503c64b98049009600bc01880c520120d944c181b712ae03b45d0898b18f225aa033c3651306019c1b840ddadce257a033c35f06ca260c062800312ee25bc024804b005e00c48048973036e255c036822300ce023c4a980dd059225ec27b8cb70c5222644b58be32116065a033c3651306)) (q (ReplayFast.packedGroup 6 0x23dc17dce751c12008429a8a0c84eb414c01842338dfa0bec5234193995a318209fc35d175103e639987a101f2064c1ee86f50ebe1d7422f869d03ce407c61e813f0f25064e37a8ba72d7a1e5207cc7a10e661d7c3ae80f9027f0ce450040f988be03e42c68053039903e63d0813f08be295435286611d761a740f3827501f2064c1618845137d03e68c8901f0d09014e399805100a608cc16e823501f11376488890c899f293452285510b420d42266c2b30d1229c225dcaff073912e6009851089134eac3c187850911129e3e2973689373c0467541478026459c2819347045e051a072c0130f563f6c072446b814a2cf43ab838c889b126461843c988ba0f22208c04515a103960728bc303ce2cf21d7c215098d0e3615e93c086fb1a9c31a435783820d5a1b3c7ab05950d6610087c686a312642678cea868701844154337939226444d589cb13a2169433d42cd821e4d0c015423d861a47c20b5c16b1361040e05282bd0a0a009c591930b0205073e30f8b9c833319dc4a841898d0614ec50d416d9346291432789ea82d71a0c5034107943e1a0c4dd4101847a239a07ac9470eba163c48840eb8382139a071c50509d1032608c837c80df1cf408b806f042e0b940b581f12a0d01be08b873d00de1cfc2be807f09de4ec407a406f859a06241a8811709661cf402880eb00de167c0af81692762032419b890316ae038c1be84de81c751942a5874114f2038c1e084dd01fe0404164802c81931cf4037805101d64ec42cf802128ca0b341a884b30a0e29e406490750a96367a064c18900be12cc2958d6109ce041c0208ce480df1cf408b80eb00a2008403782cd06a2062402f84b309de15242a5857f1ac20ebca9688070192038c0e78507033205b419180392c55073e02894650e8223c458f8021096613940448337059e072c0e78bef191a274a19bc0511b3a0082071c021283e276453c860f142a27bc961827b0a0e2414272881f15a90326064850701c61ed448e431da83e5142075c1170e7a5e040288351059a03ac26b9465022e052418e859f283e13bc2a58c8a863b03aca32831d13b2183c50a8a5f0ede2c8460a431d81d6135ca3288f3063a276c4c48a16863b135ca3286c325860d643818ec711c20bac5ab8213141d03ae52e80ad14b6542ca3d8d6c81c703ac07184e4859b0cdc0c4811709661cf416685fd20e90b3639e8337022e15ec11941c7820203fc0e382cc83132ea408b805f096606240b58ec2821b336c52d410789661cf4987907509ce46fc21a932502824ca419040b788d609c2056ca4f147a501c2d08051148d01967dd89bf2d8a27b2029c7a106720d0a009c053002602b452881070821004e2088065015a01bc37780210026290c50784b1016e0434b8089d2816f1bbc03780ad1f6e014c96b806500420e340098a0f17d2240c43f8b570822290c25886d90dbe0a744fe8745016e1492009c06f00ca014c18e8a0d082202b437792d71f6e0e340098020863b1044377838d00420c9c1b3890316ae11348d7810d063a141c377805300de4b5c1c680210dba27446248eff1899043618e850700a602b403786f30dbe1b7489d914d014a04340a284e502b60f142cc444d871a1bbc010841106ce240c5ab89051cee0c74056805300de4b5c14e874518920b9c22689d114560b04b13965c889b02b4377805300de4b5c4818b57053a1d14173801910a621fc7db86d90dbe1f9a1ccc33510050c7637980ad0dde01940298a79082201bc7db838d00421bc4253844d09360c744e98399141d0c7625c831d1421129e37980ad0dde01940298a79082201bc1c68021133e265c4d083670aa2399a24dc223082202b4377806500de0e3401080b9089a126c25c926717c624142ea449b8172283c1938ab887fb0ff4271444d948612e45064411815a1bbc029806500de4b5c7db838d00422a7c5058be912121f2c41c8053147e1bbc03792d700ca282c0568a9f1f6e00841c68be912062d5c62489cf0dbe1b74067844d20a245340528411289511360298a3f0dde01bc96b8065141602b454f8fb700420e345f4890316ae21fc51b86d90dbe214c3a28525003202de173877680cb01bc02980ad016e2a7c51f8e050dde008403780b7015a1bc451d8fb700c902de0568053016e2944083c6ef00de4b5c37881d7020e2412133c5070026268205bc267016d110e6a48020868f12c46fa431d8962352205bc6ef004202b43788a4d016e0d7c037805325ae3edc1c680138aa212c48d78df10fca0cac43a889712060dd400942678dde008403780ad016e12c47db8d48816f014c0378a490dde0084378831c80a703ec14186f3016e1bbc03780ad1f6e008437886b1120a0e343f286b1120a36440ae82670962014c506426780a6282a08ec2e9168d02de377806f015a3edc01086f1023a02dc0078775120a240c7398ce7117a099c51d8c270c61099e00782670962290c52294130cc2188c34b86b7088505764e784b113a102de08e80ad007202da08ec7ab06460d0c00c40b78dde01bc0568fb725320082056c06f071a1bbc01086f1016e214c0ae80fb001e0d1c5d0811d0fc6357c2268adf1ac65c6432f80ad253218c466a40ad815a057419184fb003111ae1918d7a889b1b5c23588252c850d1e378815d0db202b407d87af00de02dc42986df068e) (q (ReplayFast.packedGroup 6 0x77a01dcfb5007610240af810482b33a94204403f82b200fc4dc818d141a0234884418d816a05641198a48817f1d7475d80be81cb1ccc07688b301ca07ca0acc18d007e26e4007815910be28320acc0b502b2274400c81e78f4a03b40098b4b16b20dc43e94159801e03ec05a80ed0e7e06345218765007e26e40098223218205640578acb0f4a287447c88a719b6381c3a08e9f06720b9c1c385031fb6152c16d86eb2c8d063601f893e816b02d400c414f80260abc5b6833308964e1205ac18d029e290c01f801303ce274410b80b5141a0aec17b8095048e074442980890e41079e0c68a49004200fc4dc893f0d4e43044518acb171e22ec47c88c70c26380c66d86c9088a0bbc232885d061106360a78a43007e26e400987a903ee01d413489d1145643044568825016a283425482fd0ea22adc19981e713ce0834b21899e829f008401f893f194e28da084c6af080502d601f89b900c7003c884403f816a28ac031803f1486063450e81090042053c1598113269a28dc0598b7c829f04240108013031a2874b67899f007e290c0a78a0d016a28ac4f3846f146d04260848013031a2874b67899f007e290c0318689029e283405a8a2b0f3a1ccc0688cf50505063601f8a43016a28ac0078d8a807f018c344814f141a042405a8a2b002603b43d48413192e00fc0108cf50566267c50e8a3713a2279c1dc860b16c9018e08480b51456004c522827500c603b47f185090042098c50e406384ea29140a78a0d021202d451580131486063450e96cf133e018c3ce873319ea5b9c141ca3713a22ff44f340638212008452180b51456004c50e96cf133e053c506806305c20a0c4e842e18d56157c2b186611932241420d8309092217845428329070106360c68a4484eb29143468a1d016a28ac0c68a4301da0084131c49d146d063605a974d1455053e08480630a960b82084c0b51456018c009829d029e2914344810917422f94b8c8a1d13a2267c33a88532355042652480b500c60a74076814f148a04240108a2b0ad615a4506818d13a203cc2848a3710a6287433a8dd3115211ca0c6ca0d016a018c14e80ed029e29140108a4905d60634286843910d6003c3c0418d949202d4031829d01da042454788f7103e28ac60e899e829f02d4031829d01da063205ac013016a267c7a380df148a053c52180ed0f5206360c68020829f02d44cf80df148a0b240a7835c84ab1f441ce40b584c629140098255231628740a780b484c7004c12a918b143a02d4067806302363d6416689d1141a279c51b889d02fa003c33a8ceb1192233c73987f51b221f2cb4f8cc1170609d212ac25513a20afc1ae80b5146e0f7433a82630f4a28340be8c670865098e17a802084ab033c1118255148a0b3451b80b504c6283416287a50f560d740108a490cea0bd60078f3c84c7279c06788ef00421e7452480fb06d5095605a8a3700c6004c330826300421e743d28a49141a15942b3817d04aa0acc1ae843305ea006474f8b570d460d24547879b0daa167c59c425582fa198451b80cf13ce227412a832505f6232401890930d5a1b2217dcbe306d200c2131c0b5282628741ae9343058a279c4778a0c816b033c52180ed09fe008413187a90f5e292496b8a0d07b22914079843913a2279c43582eb0cba34fc56180b50919098e076802109fe004c8c5871d0e32287416282b30cbe1a2450689e7148a28dc35e83d516d5018e00980631456098c4e882fb23163d1c50e899f06f61a245228407148603b427f80210e3a28dc35582c505665cec4f3886b15c1101e009806314560bec8c58a1d06f61a24522814f946e177c0a7437b80c628ac00982fb231628747a3899f0e321c6c27f8279058a0acc5218a0d13ce227492684b68617004c164837a85f7018c51582fb14921ea43ce87ab148628dc0108fb7141a48ec4cf82c901be0d74a098a4485f7098c4e880631456004c2038a4501be1a244cf82fb11fa1f2422f8a4301da0e6c27f8021141a10e414889e710d631341858d3e88bf018c515826313a2101c522868905f623ec3e585df08be283416287a506ba3edc6cc445f80c628ac13189d1080e291434482fb11f61f2c06f899f0e7e0d7c25b8a1d2686180a203c26313a20f6401087a51c7e28321aec0130dfa28746a08cfe84c7098c15f80631456101c07684ff0f520084447835c880f28dc1ee801300c628ac8b38a1d14861264131845f141a1e9401084070e09117e0318a2b08be291406f899f1486004c8b38a1d02fa3814219445f8026018c5159167143a290c13183d5282600843ce8bf11491098e00980631456459c50e82bf03621c7451b8a4509fe053e521800f05e9018e51b8063149212b41314063829e290c031899f00265b3c50e83b908be1e749e38fb72331117e031899f00265b3c50e814f148636245228877146d053e031899f002614340a787a92361053e031899f01da00842868a4907b229140a784390f5e21ac007962a86bb0634522406380c627441ae83dd850629221aec4bf10a6098e07d91c080c7023c0318a1d205a097e12f886c80c7004c346835d1492018c162926e80c70d745248223019e12fc50683dd10ce21c455087fb104a28dc429806313ce5b9c3ce87a91f6e1d32031c291011e018c7a4836304c50d76346835d07bb31f451b435d9cee) (ReplayFast.packedGroup 6 0x43c29c8123001e197c0108d7b002614247f1841d026603b407d865f016a00846d581d79176316c2908612824726f44ea90c1240e22b42558d1b104a2b5460f410f8f52004c284871d1fc61a342eb406b895e1f92026c04d080a01aa068c87517c62c9c4828123099101ae51f806b01a202d452f808d16a101ae0688905009a542414687e4809b075c03589a7002628fc026810f13821fcc0ff8241001a025451289ef0e9e57ca0ffc1ff021f013427f8a3f03ae01ac4d380d100261a240798439073627644f7860f1e9236444828073262501360688a5f147e075c03589a7097e2944a0f82f313821a2418e8f59058a083c512802b0cea043c4f780b9003206844ec827f1e723554026825707a62e3c4178d9110f61f2c482837520fa366477c969f0ae2220420141a1842e0bdc0ed858901f60bea087c2c50d120684087431d80d6034400987b521ce29e2179c0d1283e075c03581b305e61ed42d88d8c85e70344a0f8a3f14be1a9c03589a705e627bc05c8289063a24146c88be309f213b427a431d94a2034478c8a5e85e729440688a5f03ae0abc8438a251e3219dc6298a5083af034452f8a5703ae02d448a8a3e841f004c2818cfe83af075c0688a570cc20c720ebc0d123de004cb6c80730d3200041cd950480d703440eb80df00260c2c32f96cf14be083c03541d783fe075c15a80130802034452f82f3147e006410d8b6d09d602cc31f88210b121c9417dc0b50d4e3322179c1d7001a004c200865f01a20c720ebc9c10a0e034452f801313de0bcc52b82fb21a229447a288b115be241c0eb84b30b860f9c4ec42fb85e60344a9a42f3838227bc12689d9138209f417d865f0a0e401c12680d113de004c17982fb21a21a1c51287fd06be27644e0827d0cbe141c067882910aa225c5288a3f283e41f46cc85ed0a96053426f8d3307660fea17dc01304320bce68780d181f6034452b8051007e003c32881498cc22d12068c14901a20bcc3d280132d9e07fa068c0ed00a200fc51f84b1134e294407d80d107f227ba068c14905e61e9417d80d103fd0bce17d814901da294402885b1053a28cc3368a3f067a269c19489ef2e2627648d082f2867b052470f8383058e07fa194c2fb01da2944028803f0c7a45fc50a86b513b10bee32f81490d0e295c34689c11dca5cda0ffc00f2a0905260a48a250cea03b4028803f0cda0fac51f414980a22bd41948a57144a0bec33a80ed14a2269c3fe8051007e052450a800f0d92231c46788bd0f96113434b414981da1ff40078f091382052434b83f1117d052626888790f4a03b45288051007e154c33a851f0c4a2e3c46386cd03fe11a451f8149126227bc19f82af1b2a324a194ca251c72295c0768a51144a0bec4d387fd00a200fc43c889b18ee1e9478486470d721aecb45866d147e179c1ba816f13de0abc64990cb072d0bee51280ed00a20bec50a8037053a0ca451942fb944a0bec52b866b01da014401f800f0cda28fca7484b11a9d0bee0768a51144a0bec06f884d13810bee51280ed14a228cc028829d007e0bec6988a3e8653097c44142fb913239dc44142f38df6285215ec73b069a0b92131c0e90026167c1318fb70f4a15ba131c05100420f64a0d87651f6e167c04982bd00321cf41d684b32182228c56588bb11f2184c97f8e7481d30bcc07482bd007e1cac0e5800f1b46231c5ab88bd0ece1d020dfc72b117e23dc4464135826e0582074c0e905560bcc01f872b039604d425885b70b662b045f38acb05da23e43a083810ab60c2209ac2f3007e28e40748921055503a6179803f0e5603a428e8e0311e2148462d40e981d20bcc7db800f037e066c00c877f0e76085c173878915e60b7409a8079069a00220dfc0e9057e003c00c877f042e3332074c59f04c60bcc7db80e9059e072c49b80c481d31a241599363034e10e40688f7b0056141c07481bf0f0609b2179c05104c61cfc3da42e18e761e5a131c26300310aae52682ab14750af64dd82ab136d098e13181cb057a014401083ad00261c64281961b0e3609e425986a705c20aac828817d05e60b3cb8982b3139e26dc10083f685e7004c38c82ab20a21a9c393832701de1db4652890919ea199c4db42e1857a014401086a7075a004c38c85030e361c9c259873d0b3e0b8416783270eda570c48142e1ae260acc4e989bb020e334215ec0130b3e3edc01f800f04ea0b8451c8a4d09620bcc38c850305790bce01f872b22b24702170c03f055628ec0098c2723664a4448089b71452462c50d42ab8b5616840108051007d098e13182ab1f6e00842d586a700e65bea155c26303960064028803f0b42004c2cf82750e7628ec3c886a30556286c34691b3136d0aae32f890084c7072c00c873f04c65c0c51c8263149a197c009859f00a21cec01f87910d460aac34682bd943e0ae61ea82f30a3a2fc2155ca4d1376165ca234263a1f6167c34489bb1afe274c13182839f6e09d639d886484c7085c3438689075a1624259823f04b20cf438b84e48467151467589b281470ae4574408181460202106c2ab0226069c9c141418b0e05040f683c9008d07ce37384e281030b0c04041e389be0f0404c40a1804e0af405084d883bf009c158818d000e068c0af8047078a109c22b84de83bb030c33e418d804e0ac465983c12b5212020afc1dd03c6))))) (q (q (q (ReplayFast.packedGroup 6 0x177c0a38037058a083c16789e513c2387429b41ff82b627bc18b85df028e27ac0ff82c5041e27841678d07174a081602889f083ff056c4f785df04c600dc4c989df02fa27ac68385e900a2225491389f082b7056c03f8d0682b7177c167815b0373051c4f282c5041e07fa0adc0371326051c4f285df059e004c4ef817d0bd2226444a8be3163e14dc8c5879d201e27c20a3c0371326278c001806b13ce02d425789e90876051c4ef815b138a0b3c872415b93c6000c4f3806b016a10ec0a389df02b627a401b899302fa27bc0098cf503ee1e7428b8a0482b701ac05a89e9006e264c34689e11aba0bea0a3c9e300d602d4001843b13de279c25789eb00260b14937868d1cc2278209cc9e9059e27946838192806f004c0dc8507058e08143898147138a04e44ef8b33006e056c447966882b7056c0a389c50272277c0dc8c4313c226b400990d1015f27a400780ae82b70b1c10287130372004c0a389c50272277c01b8507166659a20a3c1b90026170c4f38371049a056c4f5814713de59a4076892113d10dc60dc80a5058e081432f8507038244ec272854b08d60ecc4f7831714fd04e61af82c7040a1c4c0dc850700c6083c44789e113d604e44f4836b13de1e744f8941313c908160dc85070026081438f42c78372004c7ed8f4713be018e03189ac8373004c0dc82c70e3a143c1b889e086f7308c4ee437193c601ac4f780b513d212644f28ff900fe00fa163c9e300d627bc05a89e90f3a27c416389eb0006214435589e71ae62d02163c9e300d627bc3ce89f1037202d44f4894113c2126458589e7087613142f28bcb05f50b0603f89ee83730b244d682c713be09e40dc4205840a27bc18b82c9135a0b1c4ef82c106f5081616389df059226b40098507040a57644f8436b93c21cfc33a83712cd201441b589e686e3278433a85df13be01ac4f18013062e1cfc1b8803f00a212cc3da8383132605f41c389ad0236271454789e516ae10ca1c3c4990cce233c725438380d6278c18b80df02b626b41bdcd7f13890dc633a836b801e24021b4c9df132603b44f4817d00a2279c2a885bb1e490cf66858a3085b726e402889c28323004416d4139832202d2027c04f1031026e88e84e30272139203ec0210e4e0d7439f820905d601ac00994c101361b9c37186eb100e01f204dc35d0e7e004c60294c104f2098c035835d04120bac010872700fa026c4828903103e2d5c8e3854b1039026e23d802080fb000c4cd89e3013601f209cc45b0b3204e4569420986ba283cbc48a1700a20cf401f41bf8e7e2b7c6738907037e08221aec19101da5e24010428780e603b401082870411064607680210e4e0644039803f01da00847b688f1163e1cfc3538b5106ed025e30f80971299061e0c380c302090d662868fd080d701ac00c428d939e26dc6bf8a0a80d701ac25f83ad007e155c257873f01da0a348e0431d801e3b143a0417f8bca20e42458d2d211105ee75b817e826705ec018406b863a014401f81330ac2380c395806a867b24845084329963e211c3b7876b0a4614940a8846d06590c7600c813300421cfc25f828d0ac20eb401f85a505e502ae48487cb1b3202aa035c06b11ed0bee74b89e085e7003c6e74195938a31244ef4133897e04cc8ac803f095e43ec8e04133897e1ec2091c7d30f4a004c15782e109d62db4243904a821f267450d89b70d060d6205ac01902660d7c026810f024603b401087a9002607dc39b877b00ea03ec00780b5032a0bec0e4832705e60c9c3b68327120a364448187ef1336427c5619243085a10ac174803085e7323c5e08e10832b03b402687370f521dec05a801300ea07dc099835f021e00842ef821b032a0ca419e831d191e0bcc45189ab15ee0acc0d89448867b03b439b87a90ef602d4007801300ea0d7c0108f77056606c460c8a2e8653003c07d8013221226cc15981b10e3a288461685b5199202cc05b431d809a043c0ca812301da1cdc3d4877b016a12bc01083b92356188c4518b1f123226720cac0130cbe30a415984128267013408781230f5203b4009801903ee1cdc3bd8075016a06540a78a07132e272433a81331411053e39b877b05fa053a0cac0ed0e6e1ea43bd80b5002601d40fb8123032a0bee4e2899313c2278c33a8132832b1cdc3d4877b002601d442980ed0e6e1ea43bd80b501f6004c03a81f7032a0bec47f89ca85f7004c03a80fb032a03b401087370f521dec05a81230bbe0bec5038999240e2bec4d9854b058a351c616871c85f719d407d90fe832b065450441ff93c200f44f541958f52481c6f889b511623d641f94133895e46aa091c07f01da00843d480130a1a1c7416381950cbe46c405a80fb003201d400787391eee5bec1dc85b5284d043e02687a9002610742848fe30e3a1a34087847d058e29dc076802103fe004c7f1865f024640bc4228a1082471ea4009871d04f204cc07d800f2366048a0ffc0ed026603ec0108013136226b44de83270d561db4bb0890500ea34643f2410f809a004c2848fe30d1a03b420e813301f6008408789bd003201d468c9048821f01340ff810e85e71a9c88489c883ff03b401086a70a12539420e81ff221228420ffc0ed00421a9c00985091fc6197c422410f821e07fc1918751003107fe20e8509026603b407d80131fc61a343d4871d04f2) (ReplayFast.packedGroup 6 0x3c0d281fb03a6282a0fdc00f0e5e16d45a882f3120a152c739910e83a7003c42f89b6834b1cfc010865f18523ecc0e981af103502ae010808309fe0f6405593430872288466a81a4815700841ec80ab007e07ec51d978d03320df20fdc083001a0d5c01f872f051a1a9c0d7cb511206241c5ab8e451eda5bda055c083001a13fc010803f2f1210e47d9808309fe00340108a0b0b6a07048bc8de92161020e055804d075a086c04180ed06920a740768263075a214c0358a2d0e7600fc3958f2311e2211c29e4083875a00fc04180ab009a00840358a29136a24643ff890482ff07ec13240ab8e7e02d401c853101063ddc39f80b5007203ec2988083075a02ac18080211f6e1dac7fd96fa81571cfc05a83ad043602ac3ce83491e9e03740b28c3c815702ac01040dd8f3a0b82041c3ad010605fc18080dc82ff0acc1d6803f0436069c6f7934d12b20c8c0598021157202ac5144083809a01ac0e18013035e0acc0bf80ed2c5a10e43448f7b1896020a0bfc04d00d6070c1d6803f0e560acc14e874111ee2f8c0bf87b5036258b20bfc04d00d6004c159821b069209c40598a2d075a102a06ec03f00421cfc05a8fb710a61cbc5db8c62815701ac026808d0a62086c0fb80b5007e12bc25f872f015608743438fb702fe0acc9a680b31992031c51c8a0b139e0374872417f80d6023405a802905d25bec2a68b51120a242473b8be30f9634dc1d9817e85d3283c88489ba815701ac04680b5097e00fc3978fb708322d444828e73079e153405542c180d602d452684af0a9a43944d180130c6e4424b6789bc84bb004c25a8807074a137c12e84e6829f01fc180814f0f56086c39b80130eae1644174414f860201fc10d87370026053c1608b3d0b220c14174c8070c420b8c0368008858301fc39f80b506023edc07d86fd072a318c1638fe1001e086c0fb87370eb62e1c75d82f505820ba2180c73700261e7438442fb8e7e02d4679851b1f6e1bf41ca872f18c50b0616682c101d50bd628185b1058213a2174c9071c8a24147398fc4858f004c32f871b0e320acc2818c288583004c6728621100d0af600c8a00813b2cf404e422ba0e217a4184812f05d208aa099c1750265092e1818e26805f424c01785ec84930ccc10d8cc680a70bf43d0833915f6163c2c88052833b0bdc10b824b048e0adc0ce416582ca0af204ec1c109460272120c1c107f90506936932f09fa050460f420d8436042c09ac13505c90816156821b06c1060e37b85f0829b05340c141ff8dea1e9c61a8f7506821ae4003403f807e2a6452341df83822d7c03e40a180161414050810283bb141404081dd004e077c0c686e7096a5db410683ec83bb06140ee41b98cde1bfa0cac3250805064e5d987b882e71cdc3cf86f706961c243ca86bb1765056e88e84e6828f4ec461e413994b2014452240e580d60132057c59f1f6e1cf49878172813b070426f84e3078a0274023407d83820c0201bc0511a0e01444f3873100061a544f6401fa65a2eca001c00313de04e44f880ed13d201444f3801f124227aa001c13913e201f4001803700261e7405785030e3a056c09c80e4815f04e44f880ed13d201444f3801f13d601f44d68037132602bc4f04139803e04e405a89e90eca051c4f38b41120a39cc03e95f0828f0b0409cc01f07b227aa057c41713c9000e4f1806b016a27bc00f800313ce12bc1678139015e277a09cc01f13d6278c03589ef0006279c4f2891501cb0dec4f840af93d200dc4c9843b21ca0652031d08706ce16c200fc01f13c601ac05a89ef00c600dc00980af138a32142898538815f279400f89e300d602d401b899313de01fc21d807d049226b200fc06300fa26b400f82410b6227a44f287a5281627c200fc4bf00c60d7c03e89ad006e278407289c50e9e02bc09c89e9003e0ecc0e08146803f01f44d6868313d203b44f88b1d05de00dc4c9801f0c4e228c45588ad15962c7c42d881311f2406c0de8e7508921b1c46e414793ca03b44f884ff062e5b6426f89e71a0e152c2da81471ce904e64f080af02722792057c07d135a278405a80ae81cb018c03e89ad002602544f489e5032627bc07284cb13e1064e03189e5002602544f4813980fa26b4341800f0996240409c415b83260b2a031c9df00fa018a0a3c32911e101f60dc89ef03fe2784009807d23161e744f8814700fe279c3978d07059e485a03ec1b913de06544f1807d037227bc6db89df13ca051c16789e9006e264c0ad91a083ff19d40a382cf006e264c4f4849900fa06e44f78db713be05f42f6889b1c8a003c67541b993ca051c4f4807d037227841b586751e120bd44f841b980d6278c39f8147006e004c107918b058a0da43da4195938a064e0fb89dc82b72c2c21d414780fa1a2400980b500d6278c27f839b01e6277c4e280b5006e264c18b83ff151d01f603e89e9016a03b439f966880fb051c4f585df02b601f4162820f059e27944f0819313de01fc68381b8832715443198139840a00fa03ec147006e004c09c918b22ce140c4e2819313de0da403e419393ca27ac3ce838e827300dc4c989e50bbe0b3c4ef817d13d6278424c8193027217b436a8051112a27c458f86b082b700dc4c982c713be05f40ff815b13de0c5c2ef814700260b3c4f285e91132225c5f18b570a6e459c0ca42c783fe)) (q (ReplayFast.packedGroup 6 0x33d415f80df01f6001400187650ed61ed448193671472268405c81a0801b03ec0268263001e1dac4818b57007e003454f8e02801b03ec002800d0005015e016805700261a2416280051e12008407d8db7009a0e6c131800f0ed6240c5ab888f06be000c0498741007e003454f40838bca17a424c81d480af024c01686890026015c38c84ff0161019e0418d9c80af001403380ed004200b400780fb012608b44828d9101be072402b800280cf019c05880510f6902c601680df00ce03ec0028003009a00fc05588fb0f9623dc07481c91b22095c0589575147102c601f8551225220e2033c02d01be00140e480fb000601fc00780670f3a02c401040dd800a000c0e4879d0042003c03f80fb0163020c116406780fe003c016801300ea1cdc06f85b100ce02340588a1b04a219d424d40b1805a037c002800300fe00fc07d84b1016202fe05c83468163003c07d89990cea3cec3f1408d8b3e0a0a033c03f01f600140018a39134202e40bc83470646167c54b8fb6805b0014001808d00d6013405a81f70e6e019c611879d04ea167c01680d7036236243af827905ce02c44e988e3147102c6035804d03ee0eb401f80fb000a000c2a683e5007e153425787531ab62d844c8402d80ce0234035804d0f3a09d42cf80b50e6e098461181f7075a00fc25780fb000a004c0d580bf060e4544058902b185200b439c80ef0a9a0374044811b01fe03f438b811102460f445dd8657152230f2091c54d0772055208dc54d0b3e12bc0598347022330fc4db40ef8e9228e206ec4af0a9a097c26440b1a2a2004c1658fa101621c6c38e868711b1019e046806b009a1cdc05a83ad00ce1eac17e80be80cf019c04683ad007e12bc07d80dd240e26c206ec08d000a000c010800f075a00fc25780fb064e1db4482925f011a01ac05a8e7303fa019e0028021011a01ac026800f075a00fc25780fb1b6e3f2c033408d875a00fc002800301ba2824046804d016a07dc51689cd04f603bc169802081df003c06e8f77000a000c046804d145202d43ce83ad1f8200fc07d8d890221023606e8a09075a00fc07d80050006004c39f811b011a03b4516829d001e3c8c48088f91432391469e89b510a628a40748d5b2d9e266a046c73f075a00840bf8005000603745048021075a00fc04680050006037450483270236003c70880ef120e273472280f31a7a26d208dc0050006046c4e680dd126e282208dc677136a037450483ad007e03ec002800301e6023451686751e46286447b858317c6214c51480e91eb904560eb88a282233c741a340d9875a214c06c40dd875a214c0e180d989a626d2046c0ed00420c9c05a806b0119026e3d7801306b102362868a291e3a2ae2043ca090a9a283a041c9051b22015e8ec825724b6282a006ccc90e5613fc05c8266800b003439e821b00ae0b94006807f009a086c39e8083000a0ad41548057223a2c54131805101f60084088811904ba152c1794057800a0aa4006807f009a0ad407d821b0e7a020c028802100de0c8c1a2800700ae04448368b1504c6023412e811880af01fc02680fb00a20084752854b0ae6098c0434005801a01fc10d873d0106004c02880050a061c7c0f280450d32124c08a833328550016041800d04361cf400984b30dda001400984ff2db208fc38f4005801a01fc026826301f6086c39e8083002612cc3768051004201bc02b861f023237f41918345000a3a94046c54b010f417c3a0405780ae003410d873d0106004c25986ed00de11d431092cb081e100202bc073001900e609b8e26801b00341a4873b0106086c01c80571092037459e848702ca0c143f4800480af00e40068349024603b410d84111c4e051402b8b6302c24e9202bc145064100e6006873b0692020c10d8013100e00e40e093a52ab600441d293988073003439d80830026086c40381c100720d240768b6304e20ad488e809b09ce1c541d287970f26015c61e4039869203b439d8849028e0372006c03f0106086c00980210e5e003402681f70e6e14c440380390c3e023408d96fb01b2048466480b3010e41b4171800d009a07dc04180390236036439b814f0026086c403861f007e0234010872f0a625bec0908cc90166021c044888b16a2241440f80b505d20b9c182809d044e0cda0a7c00d009a020c01c803f0a0607dc041811b18520bea043c7370106004c10d8807038207cc27380870a062e1c8ee87150ec20b5413841218382141c0cf411b81be0b3206cc00d009a14c404696fb016a0ba42a58021007e1694258872f16a2242444285230a4a1f2c66485e90bca04847e78441073100e6006804d0e6e020c009821b100e07dc310814f04ba0c1cb55400d8072003439f803f00420cc4b81855100421cbc1794039801a00fc01080830072090c157908701b2031c0fe88a3163e2d4451c40c798523c9447b8e73120243044d940ab9e4a1d0c4e982eb141d00e639f800d004202ac01f872f01061ed47f085b1058e0b34299803912020ba2055c00d0e7e008404180130552421c1da87b51fc20b1c08d80e9007202ac0598b63064633cc3b940ab807e1cbc0638cc91472282c4db867b1435003604184ff0e7e00fc00980ab001a0664159871f0cbe33cc1434199815600fc041800d0dc613fc39f8021033207ec1bb400d8dc6003427f8021099a) (q (ReplayFast.packedGroup 6 0x4025802d00ce00f4026820900de0084039800c807b019c281850700c6012c016807f007e00f416287ab0952119c6c9403d9416072c5088a07096200f2033c063000a000c02580fb00ce013403f803f00d6282c0e58075059202fc4cb407580fe00fc025806b141612c40168a1100c6072c009871d0f3a110a035c013058a2cca033c0630002012c01680130e7e08241628e6f0e3e083cb8183770cbe0382031c001005a004c05a835d00d61ebc03181c3058a42ea031c0630002088c03384ff00ea1cf40ec90c280eb004c01680b500020d74033839b0cbe03ec01f8075077e28ea03ac03f002600b405a800106ba019c1cd865f01da00840df8ca880cf02d403580d880c7000405a806b005a0d7407680fb00264344b8c83ad10a621cc517865f1689000600080b50096018c39f80ed004200b46bc4063800202d403580ed004200b4009809b00c6273c4ea89cd09fe0e6c32f8a6b0b3e16d401f90c320da08ea031c0b500d61cfc076802d000a000c0098095075a070c4298a2f03a212f2000c04b005a004c0008a111392283c0fb804d00d628241889167094a5d64033803e8003003c01680050006004c0378021000201fc0fb803f139e274ca298b51070a24144c88be306e9000603780750002018c039803e8003013407d826300de0084631890316ae015c15d80130106000438f405780d603ec1d6805714550006002802d009a098c03780fb0cbe003c0108c63120a339cae58083120e39145f180032bce00a404680630d32181c364803f00023bbc7d5408d805a1a4a041c04d00d601bc016962d2e060ddc28185f280eb00b4bbe406f805a1cec3d283390971012e037807500d6013400781f7016a012c1d6803f005a0aac16089d480df012c0374075809600b4517806f875a214c07d800f0291019e9b388b08097019c1af802d0026003c037808301da02d403a835d050e0ddc1e6804a810701bc007806706be19840418a39011a02ac50d8ceb01262312055c1f70026140c8c5965701b9024e0338661001e2a72046c08300ce01bc039866101f6013454f831c810701bc039803f0962003c03380fb029101be007806701f646cc4db8083009a0f6403782da8107019c8d989b701f601fc01f806f89620522033c02d001e51ac0168a3b010604e425886fd072a01bc0338a210cea0232033c6fd01060e54028802d00de293451d80050026140c8c596570f3a019a046c051005a2934155800f147600140098a21099e33ac02688c90f3a2f8c7a38536810700b40378a4d0556003c51d800501f6000c009832718c623bc3d98907134626f472296cf0616288432f8cea80df00b41af80050006004c07684ff016a01d41ae80210e165df41938b1f0f6626f46d5865f1649019e0b6804c80c7003c026802d01f60084058970280af3c8c516402d8106019c02b802d01f60014001800f00de01fc39b803f00c61e7461185b1011a0ba4b7d8c290e7202ac25888c906a2207c5f1854b06ea13c43af875b170e0f441738307060a3b7409f825d0242265c53a81f880c701bc03f803f001e020c0338057005a03ec0028003002600847db876b120a241c7398e450156018c34382192df612c41c98092815730a439c8ceb01dd01be041806700ae00b407d804d04c601bc28186870156014439e84b303ca008423f804500820bcc0149081078e152c06440ab805a01bc2d88083009a098c00780fb007e02ac3d2802105e61dac54f9129120902ae01f8083009a019c007805701f65bec05584b122f501be026800f0106015c07d8c2900de014401f80cb0e7101be02b8c29010601341318699001e03ec01082f30ed6152c4838e4501be01bc01f80c701dd01be0338057005a0014009873d096601bc07480f309ce03dc836815881e71cf406490a50002187c1a1836c81d312cc00985071652086206fc2e9185208ca065c90101dd020e041800f01da008402b80fb0196197c01f8cf30ed62d444db81152181032e041803f000a03b4010802d001e02d4033805701f6004c1cd822d2df624140d78e73012743044d84083805a004c03a80ed0ae65b6416c80c90d32171c30f839f00022582033c02d042e020c27f8067007e0dfc8614067800a000c04180ed0042015c016824d002602542948067010603b40108013005a025402b85b51cc9020e0fb804d000a015c016824d042e03ec001809303ce0bdc15d802103b6003c2c4803f016226840418fb70ed5020e0268083120902c62d293671fd9024e0fb800500ae00b4126821701f6000c0498021001e1ed42d880df016200fc259806f0b12096430f80cb08a1037e50789bb020e0c9c56d8d3c8163146c01681f70126013400287b50b62015c1268551001e0014001826301be15449b3810f10ea231c25880b1031208ca06fc16b06a2281a049c09303ee003c028803f009a001402b802d049a000c9b38875118e02c46d18a0b06ea265a058c98f06ea26da049c00f00a200fc02b80fb141e26ec51c8da30962355a041cbe304c6388c51c4057805a03ec002800300261bf406f805703ee085c07982bf22ce013427f80930382003c131803f01620e540f3805503b603a41738083147226843a18285232d020e01f93670aa2225c04140e9940e283c33a8900816300b402b8093007e07dc02680f309fe098c00786890026) (ReplayFast.packedGroup 6 0x20c2d284af1a91075e14a805683ab1cdc15e41d3835254e401f41d18c3e02620e5c505171107261e18098838f086c18184c6838712c403141bf86060af200fc79f003d001630f8215054e56a49a68004803f1bd400f8794830f2a6402e40ff81fe017408886fe81ff238400691d7139d03f607f8a0701fa284458d8a0a81ff272414c89971f7a03d407e805104f206fc07f850b004e061c00381c30766284433492508387127c20f848507be3e740e18a1726ae27ca0e1ca110cd23bb449641bf81ea01444e48299132e142c13c8fbd004e061c1e881bf083e127c07f8006837f0ecc07e8663142103462da80d081830ccc06041b9808a328a036c06d0141003e3d0800e82e70d240b941b18a3617720d7c51b0b3506b628d85948013146c00441ab8a3610f201fc547007d06a629f803e834b150c01f4119823200fa0d1c437007d06862bd803e833f15fc01f4117822e00fa0ccc57d007d064e21a803e831b160401f41898b9600fa0c1c5c7007d05fe2bc803e82f315dc01f41758aea00fa0b6c573007d05ae606803e82cb12cc01f41618e6a00fa0afc73d007d057639f80211e7d034625880d082b319dc75e40038e52000a0aac505079501a61c4806881531cb405440c1855a03020a7c5050319034e23c80d28293010c3084147953201ba0a2c73725b904fea38839481e313f420a406d8a1603c202cc05900d904e63978cc8826f0cec10240818a0a020209ac68b0471042e10d810a82471cc4359412189fa300a08dc737170d04563cf8182822319cc02e410fab2a01aa086d4a500c1041eac7839482031bdc9ae40ff81fa58dc33480ff124e370a07fc0f51f7a282c07e96370346093c13c8a6f11be03fc58f83d71bd6334c2df832c81fb272414c89971f7a03d413c80f9140e09e407a8fbd01fa563c50581a71aca1a9c64188e111be22f458f89191c221dac01f83230b3e3b047b2826d0dd61b9423884290c2503f60d380fc80a33ef407a827900a20a4c14c8a0f132e49c450881a701f2281c64188df163e58f407fca1701fb25644f940f9804e03e207dc541007d01467de80f504f2272414f899101f6272c01380512b1e03e4b1b8a6d1b6903e634580f880a303ec4e58fbd01ea09e402889d502261a2c33c8ec080a301440ae803f256a29ba07dc9cf01fa274c07a8279018a03fc4ea80fb11be320a07dcfbd01ea09e458f8bdf020213d405980fa82033ef407a82790daa0574028958f138e0d6c3b740ff83723ae446f80b3163e2f7c1368c6106461b540ae8bad193503f607a8fbd034e29b42e2963681f732549a640f9834e044c2fb815f24563b02000c001067903de00081c681eb000426b406580020192056c001015903ce00080f881df000408640ed80020f8a074c00111210396000954481c3000410340df80022f5a06ec001188d0366000960a81af0004b5d40cd8002542a065c00128f503260008ace818f000453240bf8002538a05ec00129a502d600094ae81630004a4240ab800252ca04dc00127ed025e00093fc812b0004620409380024a02046c0012159021e00082d0810b00044df40838002293a03fc001142501d600087b680e700044f6406f8002296a035c0011445019e000851880c7000451e4061800228c202ec00113ad015e00089a4809b000452a404b80021a3a020c00114c500f625685610e8a373447b88f102fa05d45f18b1f16e613d45f480bc807300049a089ed063e284a016c00100322802014c00119ce2e14380954480330d2410d873b0dee014400c805d005209dc0d482dd05ca09ac09b8008805300b400cc21b00a20d2400c873b009500661a4821b0e761bdc02882770032069c172823504d600e4004401980021bdc10d834904e209e413b873b00a200fc01486ed05ca06b430f864b00f24d5c5d98c470032517c01e835516d223845c7936703f900f6000802114b6293c7288f2280531bdc10d834904ee06b400084ab0dee086c1a4827104f209dc39d805100420b940e0808507460ea401e82dd05ce04dc004804702ca4d5c17086a30c8a0e2462383210f720a9c0148041009a1c0c7638100809b000452d8207009901062508420807b00041a486f7043609c413c82770e76014401f8021008a0104004816526ae1a8c3228c4721c600f42dc934f053a14540148ac72102081c645946c807b0084a828001188e3ddc01e8557246d01360008aeb1aee28c2025c13505b900f600094f8805b0d2439d805100c20832010caf500a2519200cc00119e2064c3cd40138e060e52007c73301e900060008018801b014401f40058dd2025a001c905090633e2000c063007a01341318013001a00b407d800f00de0084631890519ce03340008a4d2e62511a000c03d009a012c2a58551007e00f402680fb005a018c009806f0042098c631890316ae000402b89051b22003400280030d325e34074827d1976181a025c063007a0134009806f0042098c767403d80260034031802d01f601fc6118751001e00fc0108fb706461dd44828ce7019a12c494c4013801a018c00280030002012c0168013141628441048a0f1362013413e9759094e2b7c191890718a23c64010400d80c600140008223009600b4009800d075a214c01f803d0396282404392b307ca22c4b678bf6807b018c00680d7038612a4072400d80c6)))) (q (q (ReplayFast.packedGroup 6 0x139c2fd844f0351006e399801a821f1d6c98f875c81a3020c03f804d00ae01ac3528ceb118e233c45e87cb089a3e62029c0530579011602280d10b1e043c0068165072a072c03580df022f02b4724410f8e62163c087806b039612ac031820903f60e52087c04501a202b4086c6751c9203b6104839481a3163c28087ad031e093422c820a81470f040e74081a14a139a03bc571066a2222032c1610eb61d7c0f681a9034a2b64b51404f80b6021414480570e1a028a01dc55715ad00be86b9208801f003c13c80f500ca00ec0278a99005e0e54040807701060034037810d0aae008402e80cf06be018c05680d1030208943a28dcd16ae05bc43a815281a3219c5938e7717be225c0bd4077801a009c0c7850b0f4e3d7c03b919b028606bc2e784a1255d020654c802f072a013c01d806501ea02043d3815481032a640178395001e099a017ca99001e01bc010804f07de017401d806501ea09e43b286a7017a018c017806100d2020c67c810f120501a628280810d16009c0c780ed189d00be54c803b00ca013c0078765017a018c345806f0042009c07a827903ca08dc941818d2382020c2cf854b031e142c0b48617057a466c0348116801f03d401780d11222003c54c80e90ec1003e54c80f500ca00ec017804f012e020c0c2800f074e06642d28063096206320c2c0d101ea019401d802f009e2a6413c818b030a0e9a0c5c911012e00343d081ad031609841cb4185821a03d4032803b005e013c04b8a9903ed0486056828a81a300ec54c804f01a20194031818501ea00bc04b80ad02421e841d3818d9b3a1cb47e54185895612b40e5806081a303d409087a1074e019401d802f009e025c2a5858f031a115c22d81d91532020c2d2810d00760194013868b0842018c1e880d12111048654c80f500ca00ec017804f012e009c13c81210a96163c22b845b021a07d4345874b08420c6c03180ad07a2001c5f0818501123ccc0b38207072d07d609080f500ca00ec017804f012e076654c804d0b1e04340c6802f01ea0af488081d9074d048654c80f5005e081c3b140978f5a04842c58cc509422442027ca99005e00ec03280f5009e025c04182070241025e0fa8a990bbe013c0178097009e2a64108806100d607d41d381990b4a037c724421183ea0e9c54c8c2500d5082e28093cd16cd07d6027802f01ea44040f5404f809e003454c802100d607d4026866b0d4a23d403141f5809e003454c81eb0e7603d40ff816283d72a6415e404f874e1a9c06f80f5074e2a6412e805d00ca06cc1af8d2b00de0084035848f092a013c177831919e607863b589170ed9013e3a18ecd11e22c7c3b682030656013a0b4c0270a165a348cd41218f5a583c3b1820b156d03b68cd816902ce0484023815500d25a2203dc1a51d1e00fa017c02f0077097403d821d00b900be01781e1074e097401d80630e5a037c035814901da0cac75a80bb120a364412d4149891e1abc6ef8a6081db03d41af8065036600ec34c80df070220540768625171e231c84c40ed81ea00bc0f083a70e5a00ec06f806b00ca1264041818f0f5a09940a4850101da038487e41e183c21a620b1c06f00d6020c05684990aa24d9c0b141e1805e082407a40e59162039201dc03b001a1cc4017869904f203d403281e10106018c05684b10fca316c6f8889910ce21d40f5816f03ea347408641f58f421ccc013850501e62444187803506f20e2c22c8f8b0396178c36e83a90d163e743ca41eb801a12c4013815300c214140798211122202cc22c83911f15054e258854d204e132405981528077019407a803b03c3142c098c18f04ea1a6201dc3a7005e019407a82790d3200ec3968ebb1a4e070c255802703ca018428281990396137c02383b3041607ac31181e111461a2c57b8f45009900ee032802f074e1a6413c865f01d200ec39680ad242e0e9a01dc063004e12ac25684b100c2066428284df007604c40d4410fa5062e3c5ab961502ba0316019884b077a18aa017c0cf04ba03d41af806504f20a0407f811113b6043c0fa802113b25df413d89d3018a29cc944940511d2159c2b2832b0f9600ba13dc027031e142c627919b2d1a05a413d80352d1233ba13dc68b0c2e185403484a12d121a820fac10f04ba0a0403280f503ea274c0c7850b04eb1eb4132869d08b209320fac25d050203fc4ed85df122603146ce410f84ba0a0407f810f04ea07d44e942758d32043c12e82810222019407a818f0f5a099413a8149956e1eb4126814908b2011a13ac50114e64594086426d9232018a135d1fb00c5099e041806f001a154401080e781ce018a132c20b03da583a131cd3100c507d693f8c83163207d2130c3390579097e0c181a8820b1ccc0ff4077820a01dc30b425d953201ca126c7ad156e187211fc4b10e5e2d441f4906b208e12ea11dc0ad14d508e637b9390846b01bc0568ece82ff057c16e417582ea05fc02341898f86018a03cc00900f1045e0af811703120b7c37581a4846703344668394845b05e434d4227a45a01ca10ec27f00ad08661ea8640841f18f4031420d8002448a104c0f3040f0bf415e42058a4642142f441fd8646333c15e41fb9f963c620fbc72d0eca07da0fcc063015a559204bc097057907de0568063072a3fec6ce41f382c2074a0f3c42903510796256806283b3) (q (ReplayFast.packedGroup 6 0x161c26f83b3000a00fc03e89051ce62e1403d80b50e0501ee0888622807f001403d40378b0e13f426f83c1183e026426f83c1078a41b408f40098382001401b802b057a1cdc031839500d6161c0048501160a137c04983b3009a1aac6c3400980c60e54004872f1169002639b8587007e1d8475d800880b3237c58f807c806f070401b85010b0e001458284df0766429402c81f30136241403e81071d61026e06f8c0880b3161c01b850109be0ecc582802b000a1cdc02c809301be02ac3538c0b013a2d449f28a0a812707448bc40598b0e00dc28084df00561cdc5828127030601640e49324810335945ae829315cd016639b810a806f037c00286ff11c2161c01b807b03de026a01bc005006e02040b280588103037c37f88df163e024c03e810680b3161c0028161027a17ec0408100806f037c00286ff11d61f2446f8b1f11c200ac2c387370436070402c82690ec2183401f809d01360ecc2738037016b0a4c07e409b971e02d404d80b78e5e423201bc7370ec24c9421f830705ce001483684db19ca05140d5846305ca0c8c01b409d939e24644ed40599d7600ac10d87370b0e001400482e7007e1d54992811b087e1164273906d2f024b1c30c81b108c60b9419180d1006e0a7c07e403781a2045405b8a168013002422e84e720da4ffa004c21b05c6042c02c906d25ce0024033402b805630bc01b84fd013900de0158005001e00dc03980eb00c601ac02b80b9001a1cc42588733043247440268323003d03ae0e081b6806f00ac93682e7000a061c06f891b006d00ae0e0802b01d614042c381e3160900ae002800f005608cc039412782ca429c0d4402b81d61404002800f0b0e037c38088df163e04d40158161024d04d60f7813e824f03ac28085870056059426f90a5035204962cf8d9c823f1cdc99283b680f7161c0b0816509be307c836807a80cb059403240eb81d603341ca800500ba01cc02b806310623d2208ac72f01a2472c5bf80b7141501260248919141502060d4906d0101040e03d84e6820305940d2807b272900fe0b281610b0e4c940a18ad91942428c01f40eb800a003c68a40e381be345a06ac0dd026a010205bc0b706dd03464ce91cb135102de0b88154814f2d443b585a5147100ae48c802b1415029639b80388127037c38388df163e281403ec91913f1019e0d1825e8093037c38388df163e2464015400595320012015c12713c9008e5a191cb14710016011807f000a00ac2a5858703322cf4041873106265a641d7808500ae05f41008063015a12c42f48205112e228443f87c90a4a4ccc0a8812508d100ae03f8023005606fc024404b89fa0902024c2bd24da0e5439b821f009202143e787b280931cdc9368215054a091c04f951300b200240c0404383be011a015c1bf004600ac71382bc805701d40ea875e8047010c1ca802303760732011c043072a01cc03f8005010600ac2a58b3d0382012406780a502d2021406e820100960fbc28284e50766189c4568b8f10261f2446381bd1962392c011849104a9012e042820101ba00340358ce9119e1f2c13140498056152c0418043072a0034039807f041e015a015c043072a1ccc10f804b014a0124117802b0372011a024c063010601ac06f8969009a3c8435181bf0dea029439987610382139c024845d161a0e7c023809325e9012e02183950e66087c041800d00e601fc02b817d00c602b41ba84b11a9a21f424c87fb057a01ac1508217011206e402383c501d501268ee825909cd010e039807f064e38f44828d91000a094a01cc0750ebd00ae1e280e2800b2a6401c8005038e0af2002c07f0072085413c8057053602140c28005193a011c0538246800b09e401c821502de010c13c803900fe015c14d80850382061459e800501664dcc10a81bf013e00ac07880ad00921d843b1873300e90126026845308b2010402487330dee08e43af827107561222024c6a5072a01d43968b75016d00ae01c807f00ae0a6c0428185167a00140599373009a09e40358665057a1cdc3af802b072a01d40c4818080570034936804a800b01fc01c80050056021414d8057084a02941d7850503d2327459e811e805709e401c807f000a01241ca8185167a08540e0802b014e03c40238063013e05ec0c9816103a601d45ff4049842a061459e81c100560224006810300ae06cc1f780630282020c056926702fa21f45f187fb11321034838804901a900ae12384e7078a3272002c039042a01ac0bb800d01be062c0428185167a070411c802b014a01c400284e700c6020c02683b309624242015c02b02ed012e39880d0805700e40c5808501be00340358063096200ac9318094805709e401c86f7005608540e08239030a2cf4139826f0202059c9b692cb009618ec03e811500cd062e03f803903660a6c02b842512920eba0bbc17700c50616189969882ef0e540bb817b83fa2ae20bbc07f04f205dc0528057053602140bd82bd0303029c0b2819902c20c0cb09822d0ebe027c023845307864e540d4417b814a05940cc816100ce032485281d3007e584c44f869a82ef00e410a827902df06fc123416986260e3201cc03904f205a40b78279007205a415e416f8b5a27ca0b4c3031ffd013e127800f061a013c3b0415582ee00c20a1c165028641b401f81a5089e4e520a1c16509c6) (ReplayFast.packedGroup 6 0x8c2010c0091be1006e0008a028027086c199817e80130084000c00100261eb454c80511532018400480dd0002004c0118395020a006a011ca990e5a079400492070109007e679802280272a6400f80130579007e54c8009072a020c06e8cf300f5004e00082fd01e5002654c800100922a6400480410002004c1ca805300372a64006804d0d4a0832009ca9900120134020801304762a6400087ad00a1004e54c8009009a01840fc8a9900c6002402686a500c247b4035801b00e6018c02b80b9003e153c009401f80ba003c032400995320004004801784860af2004ca99000203b454c8017003e002434580730106018c0008f19120a39cc6c88be3009e009c022850505ae4202027c08300c6000402b80b906ea05840cc804f04ad00263458a99015a020c031800100c212b403a8395001a065c0c3854d0e62002457e8df111aa5b941e8805710ea225c59a83b30586009cb1a815280eb0484030401f9532005c0568083000204340354017953200040248017003e006e285801a803f005c54c8001020a0e5403180df0e5a01d4280801e80eb0184070954c802f2a6400b800f000204141ca805d0f5a0144032c72d00c6015c030808f095a436200bc0010f5a0adc186801708ee32d4372806480a3161c57d82bc8093092415e40358d160772011ce3d0646482200dc01b0001007e2c380010f5a063c098820b09b9006e0988096802700040b08179047900166ce86130b3e079a000c0230002004c002800d00c2006c44b80830a9a0dcc03f8063015a32dc01a85e88037342c0064013804600343988001000a008c3b288e50036014498b40018046007c03e8023001a007c398801b030e01cc007800500c212bc03f8013009a000462d87e31052219c46080750092048c18c819504a5007e009801b0046061c0068765000a239405a804111a1004e01181cd0e661e7c009801e80372a6400d8079057901f60b982bc8037008c0068a990e62018c00d8083000a01842a684af00e601fc0568df111aa0d1c44b8885017636fc234852280372a6401187330f3e0c5400d82bc80f3092c011401b80361e7c399800d0606085c3af8ab70a5a333ca89834d00f101ee78c806280ef03347084075895e1564a0e4065848a066c55b405f80fe0a44063808d00ae00dc0424059abb20212011c023000a01640208a99072a018403184ad0e5a37c40724059953201fc1ca80610d4e018c39695d92046241404284ad072a01fc71e870f019a1cb431683ef1c7a2984191839d12522bfc05983db0c81012625783bb0aa900fe05a8d148047001407180df00d60e54031806101c21cb492986a7029212b4a1380bf11562e3c8d485bf025e2cd4463812a80271bd41fa86b9069500160f581c1000900266828062800b00140098a9900fe018c00480390c5a0122004c0091532004c0318023007e0126020800d09624acc072403f80fe00140c387330c5a1bd401f821b22f20d2430f82e52ab609dc0948929012a021c06e8505200e202c0da403f801a1cc403184b1015a01cc1a38d05240e02cc05c83d1010a015c34580270a0a18e4bb683c100be4e4c04c813b01ed00d624b81328047004c0068009004601fc0358731006900e60c38279001e0a3c04a8958806b02b4041800d00c612c4270800d0962401483e84471a09008e009800d0e62001400480510026037c38088e1001a008c8468a0a80470024009800500a2037c38088e1006a008c47487cb1726061c00684bf0072286c1289005007d00e638088e1211a003201ac0050012014400980df0e02239c72281870e66003401a85a1143600e4b568cea807300342d08a1b0932167c06f86f500b20b3c01c832300921e6a02cd35700931a8c297403985f21c0201ac0050026002402880df0e022384011c0770019004e0098a0500260af4002800900a21c0c46f8b1f00260024ac94013838200140118107002623a43e587f911c200d452091d714820e540048a53142e00144ed84bf0e7e066402c8039135205f403289f1043601d41919265009101960be80b919820122011c02300c600d43968065120a44a448587c912121f2c00480ad00c6020c002805d00fe12fc39f81990072015c14888ef02fa01cc10d80750646047402440658e5a00240568c628047019439780050012014401a83ef0e06238446f8b1f0046029c03d87690e0623a43e588df17be2c7c4708b9300fa02dc50580a904560d8c114407d939e451c11f407b8e5e01de8468a3880cb002401a805900c900e639b81cb007101d60cc8737000a01d499283c50396056a03ac199014901963968009000a0144632870280734c9401c405983321cdc0028039060a4c941e280ae806b070401a40498bd241c403b403f819e04b201ac009000a0e8401a8049033200fc0154049806a002403a83a10012001409e802b02c200fe02880590e0500d600480750742001439b810f00560144381803f11be066401a8b1f0092008c10d8c708057037c015403f801201d408d84e701121cdc3af82e701be0e8400280510e06020446f8b1f007e1a9c053403f800a0024028870311be2c7c03a83a1024a0192015c06b022e020a004c0050b0e00ac004926d02e630bcb7584c2801307040044037856203e2004c009000a00dc15e8005001200dc2c384fd09be0f0460f8a050132))) (q (ReplayFast.packedGroup 6 0x57c1ca801900030374000400f800e2a64009807f001e004401f80b3072a1a9c09c806280232a6402c8394801f001c54c807b002601fc0f583950d4e005c0308063001e021406e82010f6601140378f2902ae0bb4018400f80f6001c54c81eb02be0e543538017002601fc01e8061007e00ec0078323030658ac71e909f0a96241421480fb1ce60044929803700d5004e03d8a9903d60e54009801b00c24b144788b1f04d9006e00386f9006a2db4199802700920642007c0071532036401d4007953201ec03c800d000a2a6403d81eb005601e40068007003601fc02686a523660214031804700e20704007806b057202c2007ca99003601fc02686a52366021402384fd00f2003403184b100ba003c0788021153207ac014804d005a01044638221065d011e03d8a9900f2003403184b1000e01cc00d807f01060224056808f0aa2356c02b401b8036020200fc07b1e4a3cdc1ba40139532004c15e401980b6006200bc6f902be007c00b861f0342067c08c804f008d006e00d81ea807b2a641ca8083007a0b9c02fca9900f600ac030856118e258aa029c9050a3e0192028c02b00a61614048401982ca057c01580270046014c028805f0342024403e84db032611841d880a30352034c00c401782ca057c00b808b0c3e046408140038ab6000a028c0510119007e015815f02ca1bb2000c01f000100be017800081270354000409183be0002047c0a1000102360ce800081170964000406d80da0002038c0710001021e211800080fb027c000405f83b6000202ec1c50001016e02d800080a7052c000405197360002005c00b0001013e0f88000809759740004049abce0002021d4d9000100fe9b9800080774dec0004039aa26000201ac2a3000100ae10b800080530bfc000402785ee0002012c19b0001008e15b80008027000417b801280370d9400040198002115c22a80c8802f000437c8c808007157400182f0802b012c000400f8002066c97180428007088c000c001002e18b400a804f00ba01fc0018279001e0234042801900723d941ca8323243e398c4784003802a013c000800280330af400ac015030d005e020808101fe005c00c804f000201fc07a921f005223da00cc001002e03d468a40178056020400c801b010200644ff808101fe31540408001003227ca00ac03f00032a6400a8001001e009c0118001001e005437c802504f22a640c78017057a030409b8b6d265256a41e184310382187c78d4017953200540008017001d00ae0248078804b005454c80830002003c027802b001a3c9447b8e73011200d40898024806b4304042402b953200040078015004e2a641ca802b153202b41ca80230002003c00a803502b20212013c07d00a10056000800f000f020454c804880032a64000800700a60052012c33f22d10056000800d1532013c041855100c612c48ef400795320004006804100d1001601d806080032a641ca804f00021a9c01340019532013c00a80dd004600041ca808100ba037c00b80730bbe197c00380570cea03a433b835f02ca05b403180b91bce021c02f8381000a1f3440288bf004a1fd440f8d910116053406d40318b7a00c2040ca9900f1002618c842f00121b4203ec29703ae017201ec03d00c1009e013890316a2018a00acd15009e017400a807d00fd00561af8d15072a0054011806318ce231c48186a71232367404386cb02ca05b42df8381102a080c86082bd1146057c45d800480d3018c2588f0b00d1005668a8001001a020c027855123be070c00640019a2a00040278003819601fc41e805c800334541ca808300ba013c01184bf00c6005403c80dd0cea0af412180730002000c2b285671ce6031200acd15015a0e5404182bd1ca233cc027961500ba05741848f2502be020417392c3002a0c8c6e08072802b005410992470b5e0e02004c00903c100ee004803a8003000411a40898002058a00cc0010031021e0048a6081030004077407d8012413203dc001028d01e600080bc80eb0024952406f80123b32034c0090fc5019600487e480bf002475a404f800201ba016c0010d31009e0048b57117a1d0434b851f1be1001e01182c3189e009c034874b0186053c003402380022a6401180bd0012018400684af24020132011c00100122a64011808300c201bc2b0802d01ce0032016c001153201bc01180610106158400082350729008e011800f0df209e454c805d005a037406f81a700be13ac15e402d8002008c0078a99005a013c0008009153201bc02e80cb00be0384aa3404f95320e54007804f00c1014e0ff873b0579008e0008009153201bc030805d004600342ab874111ee207c02980dd01be03a40ff807f183a015c01b822680a700040048a9900de018401193c30019008e0048a99004603741ca806100ba0194481805301ae23da029c001001201bc603921f00a601fc15e824300c601cc75a8a6108050196004826a8047000454c839500de008c0658b1c80472a640308c671052231c481802280a30af4121808480470004004839500de017402780732426008c0288e5100a700245bd831880a30024201810910661b22027c00100de013c7288001001201bc3a182bd05ce004a027ce51258900f60008009072a020c03780ad007a018a024c001005901162b4834e80470024177856b0122) (q (ReplayFast.packedGroup 3 0x34000ca9900f600040028a9900f6000400783950d4e000c06680772c56014c84f400386be002406f8e5100f6000c0004009953201ec15e83950d4e00041a9808309fa014406e8e5100f600041af80039c06000c66d4001953201ec00783950d4e000403f80cd00ee58ac84f8905120611147398b5719b60bb4019884b004233cc315867509820ef2000ca99057a057c1ca8001153201ec03182bd004e0e540af86a70022017c041806106be06cc005806b01be494c03a804511462e3c2b58b1f118e0022005c0070046009c0af800b02d6021c012803902ea0464b7f861f00ce0f84025802f003900460038a99057a) (ReplayFast.packedGroup 2 0x54c80030002037c034400180f62a64001800500062a6400380010012024c03980dd00c601b402b801f010607ac015800b25c6161401280430116135402a400b8002000c54c80090126018c03980dd00da015c00f80150105002654c80690007))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476055 : (runProg 6 (evenMask 217) (s2476055,get4 s2476055 0) p2476055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h44 h50 h53 h56 h58 h59 h64 h107 h114 h120 h122
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u117 := (R u53 Z2700 53)
  have u54 := (R u56 (R u53 (R u50 Z2754 50) 53) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476055 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3445,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u56 Z1181 56),(R Z4087 u29 29),(R u56 Z1181 56),(R u56 Z1181 56)⟩,(R Z1824 u44 44),Z2470⟩,⟨⟨(R u65 Z409 65),Z3735,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1379,(R u71 Z2000 71),(R u56 Z2665 56)⟩,⟨⟨Z576,Z3881,Z576,Z576⟩,Z1513,Z2262,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z761,Z4004,Z761,Z761⟩,Z1621,Z2363,Z3245⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3568,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1263 u81 81),Z4107,(R Z1263 u81 81),(R Z1263 u81 81)⟩,Z1848,(R (R (R Z2537 u81 81) u114 114) u117 117)⟩,⟨⟨Z459,Z3764,Z459,Z459⟩,Z1395,Z2048,(R (R Z2805 u114 114) u120 120)⟩,⟨⟨(R u6 Z635 6),Z3918,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1533,Z2287,Z3103⟩,⟨⟨(R (R Z896 u81 81) u114 114),Z4024,(R (R Z896 u81 81) u114 114),(R (R Z896 u81 81) u114 114)⟩,(R u65 Z1673 65),Z2383,Z3294⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3617,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1312,(R Z4131 u107 107),Z1312,Z1312⟩,(R u6 Z1909 6),Z2625⟩,⟨⟨Z503,Z3806,Z503,Z503⟩,Z1417,Z2122,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u70 Z676 70),Z3956,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1569,Z2324,(R (R (R Z3179 u54 54) u58 58) u64 64)⟩,⟨⟨Z981,Z4046,Z981,Z981⟩,Z1721,Z2404,Z3331⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3670,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1353,Z1952,(R u56 (R u50 Z2648 50) 56)⟩,⟨⟨Z555,Z3859,Z555,Z555⟩,(R Z1478 u85 85),Z2165,(R u121 Z2939 121)⟩,⟨⟨(R u71 Z723 71),Z3986,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1589,Z2341,(R Z3209 u122 122)⟩,⟨⟨Z1003,Z4065,Z1003,Z1003⟩,Z1775,Z2437,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3508,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1194,Z4091,Z1194,Z1194⟩,Z1828,Z2475⟩,⟨⟨Z421,Z3746,Z421,Z421⟩,Z1383,Z2005,Z2682⟩,⟨⟨Z580,Z3885,Z580,Z580⟩,Z1518,Z2266,Z3083⟩,⟨⟨Z775,Z4012,Z775,Z775⟩,Z1626,Z2368,Z3254⟩⟩,⟨⟨⟨Z188,Z3574,Z188,Z188⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),(R Z4113 u107 107),(R (R (R Z1291 u18 18) u25 25) u58 58),(R (R (R Z1291 u18 18) u25 25) u58 58)⟩,Z1852,(R (R u50 (R (R Z2565 u18 18) u49 49) 50) u58 58)⟩,⟨⟨Z468,Z3780,Z468,Z468⟩,Z1405,(R Z2063 u120 120),(R u56 (R u53 Z2809 53) 56)⟩,⟨⟨(R u6 Z647 6),Z3928,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1544,Z2303,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z942,Z4031,Z942,Z942⟩,(R u65 Z1681 65),Z2387,Z3302⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3632,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1319 u122 122),Z4138,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1920 6),Z2630⟩,⟨⟨(R Z524 u107 107),Z3828,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1421,(R (R Z2140 u44 44) u58 58),(R (R u56 (R Z2880 u54 54) 56) u64 64)⟩,⟨⟨Z686,Z3964,Z686,Z686⟩,Z1573,Z2328,(R (R Z3183 u54 54) u58 58)⟩,⟨⟨Z986,Z4050,Z986,Z986⟩,(R Z1742 u114 114),Z2411,Z3339⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3708,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1367,(R u7 Z1967 7),(R u56 Z2652 56)⟩,⟨⟨Z562,Z3863,Z562,Z562⟩,Z1493,(R Z2169 u122 122),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z730 71),Z3990,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1601,Z2346,Z3231⟩,⟨⟨(R u70 Z1100 70),Z4069,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1796 u107 107),(R (R Z2458 u44 44) u64 64),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3514,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1214 u120 120),Z4096,(R Z1214 u120 120),(R Z1214 u120 120)⟩,Z1833,Z2481⟩,⟨⟨Z440,Z3756,Z440,Z440⟩,Z1387,(R u56 Z2019 56),(R (R Z2695 u114 114) u120 120)⟩,⟨⟨Z616,Z3902,Z616,Z616⟩,Z1523,(R Z2270 u107 107),Z3095⟩,⟨⟨Z786,Z4016,Z786,Z786⟩,Z1633,Z2374,Z3258⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3579,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z1295 u18 18) u58 58),Z4120,(R (R Z1295 u18 18) u58 58),(R (R Z1295 u18 18) u58 58)⟩,Z1879,(R (R (R Z2616 u19 19) u49 49) u59 59)⟩,⟨⟨Z473,Z3786,Z473,Z473⟩,Z1409,(R u57 Z2076 57),(R u53 Z2817 53)⟩,⟨⟨(R u6 Z653 6),Z3941,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1560 u23 23) u29 29),Z2309,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z950 u81 81),Z4035,(R Z950 u81 81),(R Z950 u81 81)⟩,Z1687,Z2392,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3651,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R (R Z1343 u19 19) u25 25),Z4145,(R (R Z1343 u19 19) u25 25),(R (R Z1343 u19 19) u25 25)⟩,(R u70 Z1940 70),Z2640⟩,⟨⟨Z528,Z3833,Z528,Z528⟩,Z1427,Z2144,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u7 Z700 7),Z3978,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1579,Z2332,Z3192⟩,⟨⟨Z993,Z4054,Z993,Z993⟩,Z1746,Z2422,Z3353⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3715,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1371,(R u7 Z1977 7),Z2657⟩,⟨⟨Z566,Z3873,Z566,Z566⟩,(R (R Z1502 u22 22) u29 29),(R (R Z2191 u44 44) u59 59),(R u121 Z3027 121)⟩,⟨⟨Z745,Z3994,Z745,Z745⟩,(R Z1612 u64 64),Z2354,(R Z3235 u64 64)⟩,⟨⟨(R u71 Z1142 71),Z4076,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1800,Z2462,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3550,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1252 121),Z4102,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1841,Z2485⟩,⟨⟨Z451,Z3760,Z451,Z451⟩,Z1391,(R u56 Z2028 56),(R (R (R Z2800 u114 114) u117 117) u120 120)⟩,⟨⟨Z625,Z3910,Z625,Z625⟩,Z1529,(R Z2274 u107 107),(R Z3099 u122 122)⟩,⟨⟨Z791,Z4020,Z791,Z791⟩,Z1637,Z2379,Z3262⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3613,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1301,(R Z4124 u107 107),Z1301,Z1301⟩,(R (R Z1901 u69 69) u117 117),(R (R (R Z2620 u19 19) u49 49) u59 59)⟩,⟨⟨Z484,Z3792,Z484,Z484⟩,Z1413,(R u121 Z2107 121),Z2849⟩,⟨⟨(R u70 Z668 70),Z3948,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1564,Z2315,(R u121 Z3143 121)⟩,⟨⟨(R (R Z975 u18 18) u19 19),Z4039,(R (R Z975 u18 18) u19 19),(R (R Z975 u18 18) u19 19)⟩,(R u50 Z1707 50),Z2396,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3656,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1347 u19 19) u59 59),Z4157,(R (R Z1347 u19 19) u59 59),(R (R Z1347 u19 19) u59 59)⟩,(R u70 Z1947 70),Z2644⟩,⟨⟨(R Z551 u44 44),Z3840,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1466,Z2156,(R u121 Z2935 121)⟩,⟨⟨(R u71 Z714 71),Z3982,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1584,Z2336,Z3204⟩,⟨⟨Z999,Z4061,Z999,Z999⟩,(R (R Z1768 u3 3) u33 33),(R Z2431 u107 107),Z3376⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3721,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1375,(R u71 Z1993 71),(R u50 Z2661 50)⟩,⟨⟨Z570,Z3877,Z570,Z570⟩,Z1509,(R (R Z2195 u44 44) u59 59),(R u121 Z3040 121)⟩,⟨⟨Z752,Z3998,Z752,Z752⟩,Z1616,Z2359,Z3241⟩,⟨⟨(R u71 Z1155 71),(R (R Z4080 u29 29) u107 107),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1812,Z2466,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3446,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1184 u22 22) u23 23),(R Z4088 u29 29),(R (R Z1184 u22 22) u23 23),(R (R Z1184 u22 22) u23 23)⟩,(R Z1825 u44 44),Z2471⟩,⟨⟨(R u65 Z411 65),Z3737,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1380,(R u71 Z2002 71),(R u56 Z2666 56)⟩,⟨⟨Z577,Z3882,Z577,Z577⟩,Z1514,Z2263,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z763,Z4009,Z763,Z763⟩,Z1622,Z2365,Z3246⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3569,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1269,Z4110,Z1269,Z1269⟩,Z1849,(R (R (R u50 (R Z2562 u49 49) 50) u54 54) u58 58)⟩,⟨⟨Z460,Z3775,Z460,Z460⟩,Z1402,(R Z2060 u120 120),Z2806⟩,⟨⟨(R u6 Z638 6),(R Z3920 u107 107),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1534,Z2297,(R Z3104 u122 122)⟩,⟨⟨Z929,Z4026,Z929,Z929⟩,(R u65 Z1675 65),Z2384,Z3296⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3618,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1316,Z4132,Z1316,Z1316⟩,(R u6 Z1912 6),Z2626⟩,⟨⟨Z506,Z3823,Z506,Z506⟩,Z1418,Z2126,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u70 Z677 70),Z3958,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1570,Z2325,(R (R (R Z3180 u54 54) u58 58) u64 64)⟩,⟨⟨Z983,Z4047,Z983,Z983⟩,Z1724,Z2406,Z3333⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3689,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1354,Z1958,(R u50 Z2649 50)⟩,⟨⟨Z556,Z3860,Z556,Z556⟩,(R Z1479 u85 85),(R Z2166 u122 122),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z726 71),(R Z3987 u29 29),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1590,Z2342,(R Z3210 u122 122)⟩,⟨⟨(R u70 Z1095 70),Z4066,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1778,Z2444,Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3509,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1200,(R Z4092 u107 107),Z1200,Z1200⟩,Z1829,Z2477⟩,⟨⟨Z433,Z3749,Z433,Z433⟩,Z1384,Z2011,Z2683⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z3886,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1519,Z2267,Z3084⟩,⟨⟨Z777,Z4013,Z777,Z777⟩,Z1627,Z2369,Z3255⟩⟩,⟨⟨⟨Z189,Z3575,Z189,Z189⟩,⟨(R (R Z1292 u25 25) u58 58),Z4114,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u53 Z1860 53),(R (R (R u50 (R (R Z2566 u18 18) u49 49) 50) u54 54) u58 58)⟩,⟨⟨Z469,Z3782,Z469,Z469⟩,Z1406,Z2064,(R u56 Z2811 56)⟩,⟨⟨(R u6 Z648 6),Z3934,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1553,Z2304,(R u57 Z3111 57)⟩,⟨⟨(R Z945 u81 81),Z4032,(R Z945 u81 81),(R Z945 u81 81)⟩,(R u65 Z1682 65),Z2388,Z3303⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3641,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1320 u122 122),Z4139,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1923 6),Z2633⟩,⟨⟨(R Z525 u107 107),Z3829,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1422,(R (R Z2141 u44 44) u58 58),(R (R u56 (R Z2881 u54 54) 56) u64 64)⟩,⟨⟨(R u7 Z691 7),Z3968,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1575,Z2329,(R (R (R Z3184 u54 54) u58 58) u64 64)⟩,⟨⟨Z987,Z4051,Z987,Z987⟩,(R Z1743 u114 114),Z2412,Z3341⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3710,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1368,(R u7 Z1968 7),(R u56 Z2653 56)⟩,⟨⟨Z563,Z3864,Z563,Z563⟩,Z1494,Z2181,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z732 71),Z3991,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1608,Z2348,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u70 Z1102 70),Z4071,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1797 u107 107),(R Z2459 u64 64),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3515,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1215 u120 120),Z4099,(R Z1215 u120 120),(R Z1215 u120 120)⟩,Z1836,Z2482⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z3757,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1388,Z2022,(R (R Z2696 u114 114) u120 120)⟩,⟨⟨Z618,Z3904,Z618,Z618⟩,Z1525,(R Z2271 u107 107),Z3096⟩,⟨⟨Z787,Z4017,Z787,Z787⟩,Z1634,Z2376,Z3259⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3598,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,⟨Z1296,Z4121,Z1296,Z1296⟩,Z1880,(R (R Z2617 u19 19) u49 49)⟩,⟨⟨Z474,Z3787,Z474,Z474⟩,Z1410,(R u121 Z2096 121),(R u53 Z2818 53)⟩,⟨⟨(R u70 Z661 70),Z3942,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1561,Z2310,(R u121 Z3132 121)⟩,⟨⟨Z951,Z4036,Z951,Z951⟩,Z1693,Z2393,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3652,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R (R Z1344 u19 19) u25 25) u59 59),Z4146,(R (R (R Z1344 u19 19) u25 25) u59 59),(R (R (R Z1344 u19 19) u25 25) u59 59)⟩,(R u70 Z1941 70),Z2641⟩,⟨⟨Z529,Z3835,Z529,Z529⟩,Z1455,Z2147,(R (R u56 (R Z2885 u54 54) 56) u64 64)⟩,⟨⟨(R u7 Z703 7),Z3979,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1581,Z2333,Z3198⟩,⟨⟨Z995,Z4055,Z995,Z995⟩,Z1751,Z2424,Z3372⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3716,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1372,(R u7 Z1978 7),(R u56 (R u50 Z2658 50) 56)⟩,⟨⟨Z567,Z3874,Z567,Z567⟩,(R (R Z1505 u22 22) u29 29),(R Z2192 u44 44),(R u121 Z3029 121)⟩,⟨⟨Z746,(R Z3995 u107 107),Z746,Z746⟩,(R Z1613 u64 64),Z2356,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z1144 71),(R Z4077 u29 29),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1802,Z2463,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3563,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1255 121),(R Z4103 u107 107),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1842,Z2486⟩,⟨⟨Z453,Z3761,Z453,Z453⟩,Z1392,Z2033,(R (R (R Z2801 u114 114) u117 117) u120 120)⟩,⟨⟨(R Z627 u69 69),(R Z3912 u29 29),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1530,Z2276,(R Z3100 u122 122)⟩,⟨⟨Z882,Z4021,Z882,Z882⟩,Z1638,Z2380,Z3263⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3614,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1303,(R Z4126 u107 107),Z1303,Z1303⟩,(R (R Z1902 u69 69) u117 117),Z2621⟩,⟨⟨Z493,Z3801,Z493,Z493⟩,Z1414,(R u121 Z2109 121),Z2850⟩,⟨⟨(R u70 Z670 70),Z3950,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1565,Z2317,(R u121 Z3144 121)⟩,⟨⟨(R Z976 u19 19),Z4040,(R Z976 u19 19),(R Z976 u19 19)⟩,(R u50 Z1710 50),Z2398,Z3318⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3658,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R (R (R Z1348 u19 19) u25 25) u59 59),Z4165,(R (R (R Z1348 u19 19) u25 25) u59 59),(R (R (R Z1348 u19 19) u25 25) u59 59)⟩,(R u70 Z1949 70),Z2645⟩,⟨⟨(R Z552 u44 44),Z3841,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1475 u85 85),Z2158,(R u121 Z2936 121)⟩,⟨⟨(R u71 Z717 71),Z3983,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1585,Z2337,(R Z3205 u122 122)⟩,⟨⟨Z1000,Z4062,Z1000,Z1000⟩,(R (R Z1769 u3 3) u33 33),(R Z2433 u107 107),Z3380⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3722,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1376,(R u71 Z1994 71),(R u50 Z2662 50)⟩,⟨⟨Z572,Z3878,Z572,Z572⟩,Z1510,(R Z2196 u59 59),(R Z3050 u107 107)⟩,⟨⟨Z755,Z3999,Z755,Z755⟩,Z1617,Z2360,Z3242⟩,⟨⟨(R u71 Z1156 71),(R Z4081 u29 29),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1820 u44 44),Z2467,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3469,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1190,(R Z4089 u29 29),Z1190,Z1190⟩,Z1826,Z2473⟩,⟨⟨(R u65 Z412 65),Z3739,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1381,(R u71 Z2003 71),Z2667⟩,⟨⟨Z578,Z3883,Z578,Z578⟩,Z1516,Z2264,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z771,Z4010,Z771,Z771⟩,Z1623,Z2366,Z3247⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3570,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1281,Z4111,Z1281,Z1281⟩,Z1850,(R (R (R u50 (R (R Z2563 u18 18) u49 49) 50) u54 54) u58 58)⟩,⟨⟨Z463,Z3776,Z463,Z463⟩,Z1403,(R Z2061 u120 120),(R u56 (R u53 Z2807 53) 56)⟩,⟨⟨(R u6 Z641 6),Z3922,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1540,Z2299,Z3105⟩,⟨⟨Z931,Z4029,Z931,Z931⟩,(R u65 Z1676 65),Z2385,Z3297⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3619,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1317 u122 122),Z4134,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1914 6),Z2627⟩,⟨⟨Z512,Z3826,Z512,Z512⟩,Z1419,Z2135,(R u56 Z2865 56)⟩,⟨⟨(R u70 Z679 70),(R Z3960 u107 107),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1571,Z2326,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z984,Z4048,Z984,Z984⟩,Z1730,Z2408,Z3335⟩⟩,⟨⟨⟨Z315,Z3696,Z315,Z315⟩,Z1359,(R u7 Z1962 7),(R u50 Z2650 50)⟩,⟨⟨Z557,Z3861,Z557,Z557⟩,(R Z1480 u85 85),(R Z2167 u122 122),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z727 71),(R Z3988 u29 29),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1595,Z2343,Z3211⟩,⟨⟨(R u70 Z1097 70),(R Z4067 u107 107),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,(R (R Z2456 u44 44) u64 64),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3510,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1212 u120 120),Z4093,(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1830,Z2478⟩,⟨⟨Z434,Z3750,Z434,Z434⟩,Z1385,Z2016,Z2693⟩,⟨⟨Z610,Z3898,Z610,Z610⟩,Z1520,Z2268,Z3085⟩,⟨⟨Z781,Z4014,Z781,Z781⟩,Z1628,Z2371,Z3256⟩⟩,⟨⟨⟨Z190,Z3577,Z190,Z190⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),Z4115,(R (R (R Z1293 u18 18) u25 25) u58 58),(R (R (R Z1293 u18 18) u25 25) u58 58)⟩,(R u53 Z1866 53),Z2594⟩,⟨⟨Z471,Z3783,Z471,Z471⟩,Z1407,(R u57 Z2067 57),(R u56 Z2812 56)⟩,⟨⟨(R u6 Z650 6),Z3936,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1555 u23 23) u29 29),Z2305,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z947 u81 81),Z4033,(R Z947 u81 81),(R Z947 u81 81)⟩,(R u65 Z1684 65),Z2389,Z3306⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3644,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1321 u122 122),Z4141,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1935 70),Z2636⟩,⟨⟨(R Z526 u107 107),Z3830,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1423,(R Z2142 u58 58),(R u56 (R Z2882 u54 54) 56)⟩,⟨⟨(R u7 Z694 7),Z3974,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1576,Z2330,Z3186⟩,⟨⟨Z990,Z4052,Z990,Z990⟩,(R Z1744 u114 114),Z2416,Z3351⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3712,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1369,(R u7 Z1974 7),(R u56 Z2654 56)⟩,⟨⟨Z564,Z3866,Z564,Z564⟩,Z1497,Z2185,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z735,Z3992,Z735,Z735⟩,(R Z1609 u64 64),Z2351,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u70 Z1103 70),Z4074,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1798 u107 107),(R (R Z2460 u44 44) u64 64),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3545,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1246 121),Z4100,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1837,Z2483⟩,⟨⟨(R (R Z446 u2 2) u9 9),Z3758,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,Z1389,(R u56 Z2023 56),(R (R Z2699 u114 114) u120 120)⟩,⟨⟨Z619,Z3906,Z619,Z619⟩,Z1526,(R Z2272 u107 107),Z3097⟩,⟨⟨Z789,(R Z4018 u29 29),Z789,Z789⟩,Z1635,Z2377,Z3260⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3602,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1298,Z4122,Z1298,Z1298⟩,Z1883,(R (R (R Z2618 u19 19) u49 49) u59 59)⟩,⟨⟨Z480,Z3789,Z480,Z480⟩,Z1411,(R u121 Z2098 121),(R u53 Z2820 53)⟩,⟨⟨(R u70 Z664 70),Z3944,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1562,Z2311,(R u121 Z3137 121)⟩,⟨⟨(R (R Z973 u18 18) u19 19),Z4037,(R (R Z973 u18 18) u19 19),(R (R Z973 u18 18) u19 19)⟩,Z1704,Z2394,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3653,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1345 u25 25) u59 59),Z4155,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u70 Z1944 70),Z2642⟩,⟨⟨(R Z549 u44 44),Z3837,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1457,Z2150,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z704 7),Z3980,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1582,Z2334,Z3199⟩,⟨⟨Z996,Z4057,Z996,Z996⟩,Z1754,(R Z2429 u107 107),Z3373⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3718,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1373,(R u71 Z1988 71),(R u56 (R u50 Z2659 50) 56)⟩,⟨⟨Z568,Z3875,Z568,Z568⟩,(R (R Z1506 u22 22) u29 29),(R (R Z2193 u44 44) u59 59),(R u121 Z3036 121)⟩,⟨⟨Z749,(R Z3996 u107 107),Z749,Z749⟩,Z1614,Z2357,(R Z3237 u59 59)⟩,⟨⟨(R u71 Z1146 71),(R Z4078 u29 29),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1803,Z2464,Z3434⟩⟩⟩,⟨⟨⟨⟨Z141,Z3564,Z141,Z141⟩,⟨(R u121 Z1258 121),Z4104,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1846,Z2487⟩,⟨⟨Z454,Z3762,Z454,Z454⟩,Z1393,Z2038,(R (R (R Z2802 u114 114) u117 117) u120 120)⟩,⟨⟨(R Z628 u69 69),Z3914,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1531,Z2278,(R Z3101 u122 122)⟩,⟨⟨(R (R Z894 u81 81) u114 114),(R Z4022 u107 107),(R (R Z894 u81 81) u114 114),(R (R Z894 u81 81) u114 114)⟩,Z1639,Z2381,Z3291⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3615,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1307,(R Z4129 u107 107),Z1307,Z1307⟩,(R (R Z1904 u69 69) u117 117),Z2623⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z3803,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,Z1415,(R Z2112 u107 107),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R u70 Z673 70),(R Z3952 u29 29),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1566,Z2318,(R u121 Z3150 121)⟩,⟨⟨(R Z977 u18 18),Z4042,(R Z977 u18 18),(R Z977 u18 18)⟩,(R (R Z1715 u2 2) u33 33),Z2399,Z3320⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3661,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1349,Z4166,Z1349,Z1349⟩,(R u70 Z1950 70),Z2646⟩,⟨⟨(R Z553 u44 44),Z3854,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1476 u85 85),Z2161,(R u121 Z2937 121)⟩,⟨⟨(R u71 Z720 71),Z3984,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1586,Z2339,(R Z3206 u122 122)⟩,⟨⟨Z1001,(R Z4063 u29 29),Z1001,Z1001⟩,(R (R Z1772 u3 3) u33 33),(R Z2434 u107 107),Z3382⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3724,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1377,(R u71 Z1997 71),(R u50 Z2663 50)⟩,⟨⟨Z574,Z3879,Z574,Z574⟩,Z1511,Z2260,Z3052⟩,⟨⟨Z758,Z4000,Z758,Z758⟩,Z1619,Z2361,Z3243⟩,⟨⟨(R Z1158 u85 85),(R Z4082 u29 29),(R Z1158 u85 85),(R Z1158 u85 85)⟩,Z1822,Z2468,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3472,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1191,Z4090,Z1191,Z1191⟩,Z1827,Z2474⟩,⟨⟨Z417,Z3743,Z417,Z417⟩,Z1382,(R u71 Z2004 71),Z2681⟩,⟨⟨Z579,Z3884,Z579,Z579⟩,Z1517,Z2265,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z772,Z4011,Z772,Z772⟩,Z1625,Z2367,Z3251⟩⟩,⟨⟨⟨Z187,Z3572,Z187,Z187⟩,⟨(R (R Z1290 u18 18) u25 25),Z4112,(R (R Z1290 u18 18) u25 25),(R (R Z1290 u18 18) u25 25)⟩,Z1851,(R (R u50 (R (R Z2564 u18 18) u49 49) 50) u54 54)⟩,⟨⟨Z466,Z3778,Z466,Z466⟩,Z1404,(R Z2062 u120 120),(R u56 (R u53 Z2808 53) 56)⟩,⟨⟨(R u6 Z644 6),Z3924,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1541,Z2302,(R u57 Z3106 57)⟩,⟨⟨Z933,Z4030,Z933,Z933⟩,(R u65 Z1679 65),Z2386,Z3300⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3620,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1318 u122 122),Z4137,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1918 6),Z2628⟩,⟨⟨(R Z522 u107 107),Z3827,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1420,(R (R Z2138 u44 44) u58 58),(R u56 Z2869 56)⟩,⟨⟨Z682,Z3962,Z682,Z682⟩,Z1572,Z2327,(R (R Z3182 u54 54) u64 64)⟩,⟨⟨Z985,(R Z4049 u29 29),Z985,Z985⟩,Z1741,Z2410,Z3337⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3707,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1365,(R u7 Z1965 7),(R u50 Z2651 50)⟩,⟨⟨Z560,Z3862,Z560,Z560⟩,Z1481,(R Z2168 u122 122),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z729 71),Z3989,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1598,Z2345,Z3227⟩,⟨⟨(R u70 Z1099 70),Z4068,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1794 u107 107),(R Z2457 u44 44),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3512,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1213 u120 120),Z4094,(R Z1213 u120 120),(R Z1213 u120 120)⟩,Z1831,Z2480⟩,⟨⟨Z437,Z3754,Z437,Z437⟩,Z1386,(R u56 Z2017 56),(R (R Z2694 u114 114) u120 120)⟩,⟨⟨Z613,Z3901,Z613,Z613⟩,Z1522,Z2269,Z3088⟩,⟨⟨Z784,Z4015,Z784,Z784⟩,Z1629,Z2372,Z3257⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3578,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R (R Z1294 u18 18) u25 25) u58 58),Z4117,(R (R (R Z1294 u18 18) u25 25) u58 58),(R (R (R Z1294 u18 18) u25 25) u58 58)⟩,(R (R Z1874 u5 5) u33 33),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z472,Z3784,Z472,Z472⟩,Z1408,(R u57 Z2070 57),(R u56 Z2814 56)⟩,⟨⟨(R u6 Z651 6),Z3938,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1558 u23 23) u29 29),Z2306,(R u57 Z3117 57)⟩,⟨⟨(R Z948 u81 81),(R Z4034 u29 29),(R Z948 u81 81),(R Z948 u81 81)⟩,(R u65 Z1685 65),Z2390,Z3309⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3645,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,⟨Z1322,Z4144,Z1322,Z1322⟩,(R u70 Z1938 70),Z2639⟩,⟨⟨Z527,Z3831,Z527,Z527⟩,Z1426,(R (R Z2143 u44 44) u58 58),(R (R u56 (R Z2883 u54 54) 56) u64 64)⟩,⟨⟨(R u7 Z695 7),Z3976,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1578,Z2331,Z3187⟩,⟨⟨Z992,(R Z4053 u107 107),Z992,Z992⟩,(R Z1745 u114 114),Z2418,Z3352⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3713,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1370,(R u7 Z1976 7),Z2655⟩,⟨⟨Z565,Z3868,Z565,Z565⟩,Z1500,Z2188,(R u121 Z3026 121)⟩,⟨⟨Z739,Z3993,Z739,Z739⟩,(R Z1610 u64 64),Z2353,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z1105 u85 85),Z4075,(R Z1105 u85 85),(R Z1105 u85 85)⟩,Z1799,(R (R Z2461 u44 44) u64 64),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3546,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1249 121),Z4101,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1839,Z2484⟩,⟨⟨Z450,Z3759,Z450,Z450⟩,Z1390,(R u56 Z2025 56),(R (R u53 (R Z2721 u49 49) 53) u54 54)⟩,⟨⟨Z622,Z3908,Z622,Z622⟩,Z1528,(R Z2273 u107 107),Z3098⟩,⟨⟨Z790,Z4019,Z790,Z790⟩,Z1636,Z2378,Z3261⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3610,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1300,(R Z4123 u107 107),Z1300,Z1300⟩,Z1889,(R (R Z2619 u19 19) u59 59)⟩,⟨⟨Z481,Z3791,Z481,Z481⟩,Z1412,(R u121 Z2100 121),Z2823⟩,⟨⟨(R u70 Z667 70),Z3946,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1563,Z2312,(R u121 Z3138 121)⟩,⟨⟨(R (R Z974 u18 18) u19 19),(R Z4038 u107 107),(R (R Z974 u18 18) u19 19),(R (R Z974 u18 18) u19 19)⟩,(R u50 Z1705 50),Z2395,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3654,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R (R Z1346 u19 19) u25 25) u59 59),Z4156,(R (R (R Z1346 u19 19) u25 25) u59 59),(R (R (R Z1346 u19 19) u25 25) u59 59)⟩,(R u70 Z1946 70),Z2643⟩,⟨⟨(R Z550 u44 44),Z3839,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1460,Z2154,(R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u59 59)⟩,⟨⟨(R u7 Z706 7),Z3981,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1583,Z2335,Z3200⟩,⟨⟨Z998,Z4060,Z998,Z998⟩,Z1763,(R Z2430 u107 107),Z3375⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3719,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1374,(R u71 Z1991 71),(R u56 (R u50 Z2660 50) 56)⟩,⟨⟨Z569,Z3876,Z569,Z569⟩,Z1508,(R (R Z2194 u44 44) u59 59),(R u121 Z3038 121)⟩,⟨⟨Z751,Z3997,Z751,Z751⟩,Z1615,Z2358,Z3240⟩,⟨⟨(R u71 Z1153 71),(R Z4079 u29 29),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1811,Z2465,Z3436⟩⟩⟩,⟨⟨⟨⟨Z161,Z3566,Z161,Z161⟩,⟨(R u121 Z1261 121),Z4105,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1847,(R u121 Z2528 121)⟩,⟨⟨Z457,Z3763,Z457,Z457⟩,Z1394,Z2042,(R (R Z2804 u114 114) u117 117)⟩,⟨⟨(R Z631 u69 69),Z3916,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1532,Z2281,(R Z3102 u122 122)⟩,⟨⟨(R (R Z895 u81 81) u114 114),Z4023,(R (R Z895 u81 81) u114 114),(R (R Z895 u81 81) u114 114)⟩,(R u65 Z1670 65),Z2382,Z3293⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3616,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1309,(R Z4130 u107 107),Z1309,Z1309⟩,Z1905,Z2624⟩,⟨⟨Z501,Z3805,Z501,Z501⟩,Z1416,Z2117,(R (R Z2854 u117 117) u120 120)⟩,⟨⟨(R u70 Z674 70),Z3954,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1567,Z2323,Z3158⟩,⟨⟨Z978,Z4045,Z978,Z978⟩,Z1720,Z2401,Z3328⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3663,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1350,Z4167,Z1350,Z1350⟩,(R u70 Z1951 70),Z2647⟩,⟨⟨Z554,Z3858,Z554,Z554⟩,Z1477,(R Z2164 u122 122),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z721 71),Z3985,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1587,Z2340,(R Z3207 u122 122)⟩,⟨⟨Z1002,Z4064,Z1002,Z1002⟩,Z1773,Z2435,Z3384⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3733,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1378,(R u71 Z1999 71),(R u56 Z2664 56)⟩,⟨⟨Z575,Z3880,Z575,Z575⟩,Z1512,Z2261,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z760,Z4003,Z760,Z760⟩,Z1620,Z2362,Z3244⟩,⟨⟨Z1163,(R Z4084 u29 29),Z1163,Z1163⟩,(R Z1823 u44 44),Z2469,Z3443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476055 ok2476055)
