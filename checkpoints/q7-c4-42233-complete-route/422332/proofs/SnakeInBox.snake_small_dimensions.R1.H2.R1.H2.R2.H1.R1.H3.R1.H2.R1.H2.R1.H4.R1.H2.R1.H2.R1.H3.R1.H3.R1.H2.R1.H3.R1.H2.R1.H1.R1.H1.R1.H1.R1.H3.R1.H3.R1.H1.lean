import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2476860 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 15704580202) (lf 548871) (lf 548871)) (lf 129204361715875) (lf 14966972619) (lf 13651140118577370775602)) (node (node (lf 663569) (lf 12080185396) (lf 663569) (lf 663569)) (lf 3557187603) (lf 8389369885) (lf 3187075)) (node (lf 6107160603) (lf 11585104751533025017882) (lf 1062975421309026468) (lf 3408183)) (node (lf 11476983971) (lf 15235375299) (lf 130307900350637) (lf 3219847))) (node (node (node (lf 1122437) (lf 12215001142) (lf 1122437) (lf 1122437)) (lf 15906218155) (lf 1744981) (lf 8389615707)) (node (node (lf 10403111059) (lf 136351656640566) (lf 10403111059) (lf 10403111059)) (lf 101716973740197) (lf 6376087583) (lf 3293453)) (node (lf 12684861595) (lf 68723839311925) (lf 16175145129) (lf 3424579)) (node (lf 125905692565667) (lf 1026937276495052932) (lf 1957999) (lf 1089553))) (node (node (node (lf 368657) (lf 16644186232) (lf 368657) (lf 368657)) (lf 4228243495) (lf 991317) (lf 141304224653501)) (node (node (lf 117108525670547) (lf 16107044936) (lf 117108525670547) (lf 117108525670547)) (lf 11437512784544503480342) (lf 1585318752055590944) (lf 3195163)) (node (lf 4228112407) (lf 35738356211759) (lf 109412288176133265261609002) (lf 3473761)) (node (lf 100616656707747) (lf 12175328513094859710530) (lf 17114718443) (lf 14630821978))) (node (node (node (lf 385055) (lf 138548666662936) (lf 385055) (lf 385055)) (lf 35737416622121) (lf 121510733373595) (lf 141304358887615)) (node (node (lf 10671546515) (lf 139652607492186) (lf 10671546515) (lf 10671546515)) (lf 101717107875993) (lf 15772442787) (lf 3522857)) (node (lf 4362346521) (lf 139650796011678) (lf 68726792478797) (lf 3408241)) (node (lf 1333091880732491784) (lf 14832738507) (lf 141303419347177) (lf 11274616839)))) (node (node (node (node (lf 9518817198302440767492) (lf 16644104312) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703019) (lf 16040845519) (lf 8121147447)) (node (node (lf 1712273) (lf 128654940913716) (lf 1712273) (lf 1712273)) (lf 12282405043) (lf 139103053766869) (lf 3260675)) (node (lf 120407194837147) (lf 1548349) (lf 15637995687) (lf 3391803)) (node (lf 8338730055520019054755) (lf 55530236715075) (lf 132507057823949) (lf 3441021))) (node (node (node (lf 73735) (lf 1187912) (lf 73735) (lf 73735)) (lf 12684992677) (lf 121510330671253) (lf 1040507)) (node (node (lf 1220629) (lf 14227767360) (lf 1220629) (lf 1220629)) (lf 99517816152213) (lf 14967070927) (lf 3244303)) (node (lf 14832378013) (lf 68723570810909) (lf 136904835899561) (lf 3342667)) (node (lf 125906229469349) (lf 43435608825923) (lf 69826572574799) (lf 11275378728))) (node (node (node (lf 1286289) (lf 17046839422) (lf 1286289) (lf 1286289)) (lf 11879702695) (lf 598041) (lf 140754468700348)) (node (node (lf 117110136316053) (lf 119860995244116) (lf 117110136316053) (lf 117110136316053)) (lf 101717107859607) (lf 6778806307) (lf 3178789)) (node (lf 14966595743) (lf 69823350956063) (lf 1071986469458690250) (lf 3342691)) (node (lf 11745419427) (lf 129207314800843) (lf 17114718415) (lf 15704563818))) (node (node (node (lf 1433745) (lf 11274813480) (lf 1433745) (lf 1433745)) (lf 62126769446957) (lf 120960977551514) (lf 140754603065534)) (node (node (lf 1253401) (lf 138553766936676) (lf 1253401) (lf 1253401)) (lf 136901614280873) (lf 1603340847750594628) (lf 3260715)) (node (lf 1335331) (lf 1441187619047702560) (lf 62129722662957) (lf 3539313)) (node (lf 6789194545579406164104) (lf 14832738501) (lf 9445818464107209818288) (lf 12214919222)))) (node (node (node (node (lf 1335443) (lf 17046757502) (lf 1335443) (lf 1335443)) (lf 3288703013) (lf 7583965257) (lf 141303956185273)) (node (node (lf 3422724115) (lf 139650057355316) (lf 3422724115) (lf 3422724115)) (lf 12282388627) (lf 139103053717709) (lf 3449251)) (node (lf 2214830107) (lf 8389140541) (lf 130857454813350) (lf 3350935)) (node (lf 29140078370853) (lf 55531042054213) (lf 139104127590605) (lf 3359103))) (node (node (node (lf 1237127) (lf 14630920282) (lf 1237127) (lf 1237127)) (lf 1433647) (lf 120960574849172) (lf 2072701)) (node (node (lf 29139004497941) (lf 16107044928) (lf 29139004497941) (lf 29139004497941)) (lf 828761849185206420) (lf 17114587343) (lf 3195157)) (node (lf 8117414157133615939732) (lf 138551150149804) (lf 61030211084363) (lf 3162451)) (node (lf 8412526037914533249156) (lf 1695943) (lf 16175194347) (lf 12214902838))) (node (node (node (lf 1417373) (lf 10201071640) (lf 1417373) (lf 1417373)) (lf 12819226795) (lf 51133398278171) (lf 69826975227967)) (node (node (lf 7822230220957683957892) (lf 136353669906516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 855785096552530086) (lf 1876195) (lf 3211559)) (node (lf 12819095703) (lf 8523341871) (lf 1071985919098699946) (lf 3457381)) (node (lf 1384489) (lf 1053962173398221003) (lf 62129856946225) (lf 16644087928))) (node (node (node (lf 1695879) (lf 125355600674856) (lf 1695879) (lf 1695879)) (lf 132503030849705) (lf 6241869901) (lf 141304359002353)) (node (node (lf 6789122479188201341064) (lf 138554169589866) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1116994424628740264) (lf 128108474425541) (lf 3211569)) (node (lf 2886000675) (lf 5570601027) (lf 68726792429613) (lf 3252619)) (node (lf 8560118009301034107016) (lf 6376005711) (lf 974947) (lf 1105992)))) (node (node (node (node (lf 1089541) (lf 11275477032) (lf 1089541) (lf 1089541)) (lf 90673421238059478307651620) (lf 5704933395) (lf 16712007864)) (node (node (lf 5570256915) (lf 119858981978166) (lf 5570256915) (lf 5570256915)) (lf 1387141674136125460) (lf 1135028616360984732) (lf 3178765)) (node (lf 4093911069) (lf 8389107757) (lf 16175145189) (lf 3473729)) (node (lf 88255274378863047984037892) (lf 125908377182403) (lf 8855504637150434525356) (lf 3473791))) (node (node (node (lf 6198790635083801870468) (lf 15704662122) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449485359) (lf 1622166) (lf 1711436586065559612)) (node (node (lf 86321931657363) (lf 14227767368) (lf 86321931657363) (lf 86321931657363)) (lf 11437260579116744491030) (lf 6376103969) (lf 3162391)) (node (lf 6375612447) (lf 4362592311) (lf 59930564976683) (lf 3359067)) (node (lf 30239321546787) (lf 43435877294147) (lf 17114734831) (lf 1089608))) (node (node (node (lf 253969) (lf 125354526933016) (lf 253969) (lf 253969)) (lf 16040583343) (lf 104576584825608357357961242) (lf 14093884496544902398014)) (node (node (lf 100615985504407) (lf 128657491050586) (lf 100615985504407) (lf 100615985504407)) (lf 855784546461073558) (lf 1925347) (lf 3375401)) (node (lf 1318945) (lf 140200551833775) (lf 62129722712141) (lf 3457387)) (node (lf 1333091880732508196) (lf 7315628109) (lf 13577312605488510795824) (lf 17046741118))) (node (node (node (lf 927837191354318982) (lf 138549740404776) (lf 927837191354318982) (lf 927837191354318982)) (lf 1080961228892078224) (lf 68725718605853) (lf 141304291885296)) (node (node (lf 828750302635278472) (lf 139654083887216) (lf 828750302635278472) (lf 828750302635278472)) (lf 4228358171) (lf 130307497435301) (lf 3424565)) (node (lf 11208532131) (lf 13624713411) (lf 132507057873101) (lf 3449251)) (node (lf 7181000739) (lf 14027448519) (lf 1007667) (lf 14630838362))))) (node (node (node (node (node (lf 286739) (lf 16107044871) (lf 286739) (lf 286739)) (lf 95669055742114) (lf 16040714443) (lf 1859763)) (node (node (lf 1187977) (lf 116560312827956) (lf 1187977) (lf 1187977)) (lf 450611) (lf 68725718556749) (lf 3195139)) (node (lf 6107127827) (lf 11585104751533024952346) (lf 1062977070777794724) (lf 3424567)) (node (lf 12013854883) (lf 1017924579749298371) (lf 139104127639757) (lf 3375485))) (node (node (node (lf 1220741) (lf 524305) (lf 1220741) (lf 1220741)) (lf 11879686309) (lf 5704933397) (lf 1024123)) (node (node (lf 12013723795) (lf 138550679928886) (lf 12013723795) (lf 12013723795)) (lf 101716973740181) (lf 8523604047) (lf 3326221)) (node (lf 14832345243) (lf 68723839311917) (lf 16712016041) (lf 3178821)) (node (lf 125906229436579) (lf 8412670172895966150788) (lf 69826572574827) (lf 1187973))) (node (node (node (lf 630801) (lf 16912449553) (lf 630801) (lf 630801)) (lf 7449468967) (lf 696345) (lf 141304224522429)) (node (node (lf 117110136283283) (lf 16643981384) (lf 117110136283283) (lf 117110136283283)) (lf 93696104730988573316399126) (lf 1859683) (lf 3244315)) (node (lf 6375596055) (lf 35738356211743) (lf 109412288176132714901618730) (lf 3490145)) (node (lf 11342766243) (lf 120410416455883) (lf 16040943823) (lf 15301640197))) (node (node (node (lf 647215) (lf 139648178307096) (lf 647215) (lf 647215)) (lf 62125695688745) (lf 122060556427466) (lf 141304358756543)) (node (node (lf 12282159251) (lf 128658162139236) (lf 12282159251) (lf 12282159251)) (lf 136901614297257) (lf 1876069) (lf 3162411)) (node (lf 87045020344130017658339344) (lf 139650795946142) (lf 68726792478765) (lf 3441009)) (node (lf 97318121824421) (lf 15906480331) (lf 9445818464107210014928) (lf 12080021511)))) (node (node (node (node (lf 1204359) (lf 16912449543) (lf 1204359) (lf 1204359)) (lf 3020251173) (lf 5436465229) (lf 8523800631)) (node (node (lf 1204243) (lf 131953475846196) (lf 1204243) (lf 1204243)) (lf 12148170915) (lf 121510733455517) (lf 3293443)) (node (lf 120407194820755) (lf 4362575925) (lf 15235342503) (lf 3440955)) (node (lf 1351717) (lf 55530505150531) (lf 132507057823917) (lf 3473789))) (node (node (node (lf 188423) (lf 14227767313) (lf 188423) (lf 188423)) (lf 15906218149) (lf 14765695172) (lf 8255266907)) (node (node (lf 29138736029715) (lf 14630469696) (lf 29138736029715) (lf 29138736029715)) (lf 103915996881045) (lf 17114587355) (lf 3260687)) (node (lf 12684861589) (lf 139100905971885) (lf 136905372803241) (lf 3391821)) (node (lf 125906229502117) (lf 13893165251) (lf 69826572574767) (lf 12080021509))) (node (node (node (lf 1417361) (lf 92369177608216) (lf 1417361) (lf 1417361)) (lf 12819243183) (lf 991257) (lf 139104060407996)) (node (node (lf 117110136348821) (lf 125358553464916) (lf 117110136348821) (lf 117110136348821)) (lf 105015642841239) (lf 7181459523) (lf 3227941)) (node (lf 10671579287) (lf 4228309039) (lf 1071986469458690218) (lf 3375461)) (node (lf 12282290339) (lf 129207314768067) (lf 17114718383) (lf 16107044869))) (node (node (node (lf 1695889) (lf 11274879016) (lf 1695889) (lf 1695889)) (lf 62126769446953) (lf 122060489179290) (lf 140754602934462)) (node (node (lf 1677893641) (lf 139653278580836) (lf 1677893641) (lf 1677893641)) (lf 136901614280857) (lf 1603340847750594596) (lf 3309867)) (node (lf 2617548835) (lf 1441187619047604256) (lf 68727060930637) (lf 3359091)) (node (lf 8560081976655523119240) (lf 15906480325) (lf 9445818464106941382832) (lf 524295)))) (node (node (node (node (lf 1597587) (lf 10200743953) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 114912791199888) (lf 17181909224)) (node (node (lf 5570207763) (lf 12214337590) (lf 5570207763) (lf 5570207763)) (lf 819754100241744018) (lf 139103053717661) (lf 3482023)) (node (lf 1946378261) (lf 4094074925) (lf 127558517047462) (lf 3375425)) (node (lf 55528357437477) (lf 97926090784102505085681668) (lf 139104127590573) (lf 3383707))) (node (node (node (lf 1368199) (lf 15301640209) (lf 1368199) (lf 1368199)) (lf 3288719403) (lf 14966907031) (lf 68726792364093)) (node (node (lf 46732801155093) (lf 16643981376) (lf 46732801155093) (lf 46732801155093)) (lf 846776247694688404) (lf 17114587295) (lf 3227925)) (node (lf 1302559) (lf 138551150149788) (lf 61030211084331) (lf 3227987)) (node (lf 8412526040113556504708) (lf 4899512329) (lf 140203907735787) (lf 524293))) (node (node (node (lf 1679517) (lf 10201137176) (lf 1679517) (lf 1679517)) (lf 16040452267) (lf 51133398212635) (lf 69826438225983)) (node (node (lf 1237015) (lf 138552693194836) (lf 1237015) (lf 1237015)) (lf 855785096552530070) (lf 15772459235) (lf 3227943)) (node (lf 14966579351) (lf 8523341855) (lf 1941613) (lf 3539301)) (node (lf 26940786663461) (lf 5436448843) (lf 1657386792662171728) (lf 16912449541))) (node (node (node (lf 1433759) (lf 128654135607336) (lf 1433759) (lf 1433759)) (lf 132503030833321) (lf 8389369947) (lf 141304358969585)) (node (node (lf 720660063086346376) (lf 139653681234026) (lf 720660063086346376) (lf 720660063086346376)) (lf 1116994424628740248) (lf 130307497681093) (lf 3260721)) (node (lf 3422871587) (lf 6644392003) (lf 110016382146554406048989228) (lf 3375481)) (node (lf 1400875) (lf 7449731147) (lf 974931) (lf 14227767303)))) (node (node (node (node (lf 172037) (lf 12080021521) (lf 172037) (lf 172037)) (lf 11879686315) (lf 6107586627) (lf 140754200363192)) (node (node (lf 10134659219) (lf 125356540198966) (lf 10134659219) (lf 10134659219)) (lf 1387137825643986964) (lf 1826911) (lf 3195149)) (node (lf 6241394717) (lf 8389107741) (lf 16712016101) (lf 3506497)) (node (lf 95119098552483) (lf 125908377247941) (lf 9298240007368015970476) (lf 3506559))) (node (node (node (lf 684626317392527492) (lf 16107044881) (lf 684626317392527492) (lf 684626317392527492)) (lf 3154468903) (lf 14899789974) (lf 14020088513050138345532)) (node (node (lf 99516071190675) (lf 14630469704) (lf 99516071190675) (lf 99516071190675)) (lf 11437512784544503578662) (lf 778321) (lf 3211543)) (node (lf 2080595991) (lf 4362592303) (lf 61030076801067) (lf 3391835)) (node (lf 30239724216359) (lf 58829979623499) (lf 16175194319) (lf 14227767301))) (node (node (node (lf 385041) (lf 128653061865496) (lf 385041) (lf 385041)) (lf 8781505959783715651750) (lf 104576584825608357357895706) (lf 14093884496544365527102)) (node (node (lf 10671562903) (lf 131956025983066) (lf 10671562903) (lf 10671562903)) (lf 101717107974313) (lf 1859779) (lf 3408169)) (node (lf 4362346527) (lf 140200551833759) (lf 68726792478821) (lf 3309933)) (node (lf 10920688686960707141640) (lf 100344827939109294114947140) (lf 1657386792661942320) (lf 1105937))) (node (node (node (lf 139273) (lf 139649252048936) (lf 139273) (lf 139273)) (lf 1466419) (lf 6241820749) (lf 141304291852528)) (node (node (lf 828750302635262088) (lf 138555109113976) (lf 828750302635262088) (lf 828750302635262088)) (lf 4093992987) (lf 1062977070778040516) (lf 3473717)) (node (lf 11476967587) (lf 15235326147) (lf 132507057873069) (lf 3473785)) (node (lf 10994736874783114616866) (lf 14966989007) (lf 811091) (lf 15301640199))))) (node (node (node (node (node (lf 548883) (lf 16107233392) (lf 548883) (lf 548883)) (lf 128654538801323) (lf 14966972615) (lf 1851570)) (node (node (lf 1319057) (lf 119858847760436) (lf 1319057) (lf 1319057)) (lf 3691405347) (lf 68725718556701) (lf 3219847)) (node (lf 10404368998033204142098) (lf 11585104750432842235930) (lf 15638225095) (lf 3473719)) (node (lf 12013887651) (lf 1613893) (lf 139104127639725) (lf 3391869))) (node (node (node (lf 1351813) (lf 1187904) (lf 1351813) (lf 1351813)) (lf 12685025453) (lf 5704818709) (lf 8523833451)) (node (node (lf 12013756563) (lf 139650191573046) (lf 12013756563) (lf 12013756563)) (lf 103915996995749) (lf 8523603999) (lf 3162383)) (node (lf 10805813397) (lf 68723839311901) (lf 136905372803301) (lf 3342661)) (node (lf 99517413531813) (lf 1026937276964839556) (lf 62129856929871) (lf 10200743941))) (node (node (node (lf 368669) (lf 16912621692) (lf 368669) (lf 368669)) (lf 7449600047) (lf 5704851481) (lf 140754468831452)) (node (node (lf 99516339658901) (lf 16912449608) (lf 99516339658901) (lf 99516339658901)) (lf 105015777091763) (lf 7181475939) (lf 3277083)) (node (lf 10805829783) (lf 69823350956087) (lf 131407546245323) (lf 3514795)) (node (lf 11745435815) (lf 129207314784459) (lf 16040943791) (lf 15301910628))) (node (node (node (lf 9961593105864873607174) (lf 98967321215016) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446959) (lf 122060556427418) (lf 140203773386943)) (node (node (lf 12282224791) (lf 131956697071716) (lf 12282224791) (lf 12282224791)) (lf 136901614297241) (lf 59930162520101) (lf 3195179)) (node (lf 88521290514576) (lf 1144019320927797406) (lf 68727060930661) (lf 3457393)) (node (lf 101716168335525) (lf 14027432133) (lf 9445818464107210014896) (lf 12080701492)))) (node (node (node (node (lf 1335431) (lf 16912539772) (lf 1335431) (lf 1335431)) (lf 4094009387) (lf 7583965263) (lf 2039929)) (node (node (lf 1543675923) (lf 136351522422836) (lf 1543675923) (lf 1543675923)) (lf 12148170899) (lf 139103053766861) (lf 3326211)) (node (lf 86871888846994) (lf 4362575917) (lf 16040648871) (lf 3506491)) (node (lf 29139809902627) (lf 55531042021443) (lf 139104396091597) (lf 3506557))) (node (node (node (lf 319495) (lf 14228267092) (lf 319495) (lf 319495)) (lf 15906349229) (lf 14765695124) (lf 1007723)) (node (node (lf 29139004465171) (lf 15301640256) (lf 29139004465171) (lf 29139004465171)) (lf 846777897163571364) (lf 14967070879) (lf 3293455)) (node (lf 14832345237) (lf 139100905971869) (lf 1117024664621449384) (lf 3457357)) (node (lf 6641602578041397330052) (lf 13893165251) (lf 69826438324303) (lf 12080685108))) (node (node (node (lf 1679505) (lf 98966247473176) (lf 1679505) (lf 1679505)) (lf 16040468655) (lf 1794139) (lf 1153060608667254972)) (node (node (lf 6641530511650192507012) (lf 128657088397396) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 100617327796375) (lf 7181459491) (lf 3309861)) (node (lf 12819095707) (lf 4228309023) (lf 1071986469458493610) (lf 3391845)) (node (lf 12282355879) (lf 981897982156300482) (lf 9372026984762365821102) (lf 16107217008))) (node (node (node (lf 1302663) (lf 116559507521576) (lf 1302663) (lf 1302663)) (lf 91882494582086001678942224) (lf 1810525) (lf 140203706269886)) (node (node (lf 101715094462613) (lf 131957099724906) (lf 101715094462613) (lf 101715094462613)) (lf 136901614182553) (lf 1603336999258325028) (lf 3522861)) (node (lf 2885984291) (lf 1441187618913386528) (lf 68727060930605) (lf 3391859)) (node (lf 8560118005452542083208) (lf 15906611405) (lf 9445818463007429755056) (lf 1105984)))) (node (node (node (node (lf 1597603) (lf 10201735192) (lf 1597603) (lf 1597603)) (lf 4094009381) (lf 6107603027) (lf 140754200363192)) (node (node (lf 1812127763) (lf 12214403126) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 995415378645057692) (lf 3547567)) (node (lf 4093878299) (lf 4094074909) (lf 130857454583974) (lf 3408193)) (node (lf 55528894308389) (lf 117111747289283) (lf 9298240007368016167116) (lf 3408255))) (node (node (node (lf 1630343) (lf 15302008932) (lf 1630343) (lf 1630343)) (lf 3288719399) (lf 1818822) (lf 1711436586065690716)) (node (node (lf 46732801187861) (lf 16912449600) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163456660) (lf 1144036915530023070) (lf 3277077)) (node (lf 2214846491) (lf 138551150084252) (lf 59930565173323) (lf 3277139)) (node (lf 8412526040113757855876) (lf 12101424440460528091144) (lf 132507192090831) (lf 1089600))) (node (node (node (lf 1679533) (lf 116558433779736) (lf 1679533) (lf 1679533)) (lf 12819226791) (lf 50033349713947) (lf 14093884496544902529118)) (node (node (lf 10256524826167014998022) (lf 139652204838996) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 828762948696850582) (lf 15369789635) (lf 3309863)) (node (lf 14966841503) (lf 69823216672815) (lf 62129722712165) (lf 3359083)) (node (lf 22542605918217) (lf 7315497035) (lf 1657386792662171696) (lf 16912523388))) (node (node (node (lf 1695903) (lf 131952670539816) (lf 1695903) (lf 1695903)) (lf 797232803100295312) (lf 6241869853) (lf 141304224751857)) (node (node (lf 828750302635278484) (lf 136355548954736) (lf 828750302635278484) (lf 828750302635278484)) (lf 1116994424628641944) (lf 130307766132933) (lf 3375413)) (node (lf 6644097059) (lf 97322144410151951708749891) (lf 132507057873125) (lf 3408249)) (node (lf 7181017131) (lf 7449862223) (lf 974899) (lf 14228185172)))) (node (node (node (node (lf 303109) (lf 12080783412) (lf 303109) (lf 303109)) (lf 11611234469) (lf 6107586579) (lf 8523849851)) (node (node (lf 10403094675) (lf 128655075131446) (lf 10403094675) (lf 10403094675)) (lf 11363464594523139899412) (lf 6376087631) (lf 3244301)) (node (lf 6241361941) (lf 35738221977645) (lf 15638241449) (lf 3522881)) (node (lf 99517145063587) (lf 954875284410613892) (lf 9298226494919463764140) (lf 3539327))) (node (node (node (lf 756683911430455428) (lf 16107315312) (lf 756683911430455428) (lf 756683911430455428)) (lf 4228243499) (lf 14899789974) (lf 1711436585126035516)) (node (node (lf 117108257235091) (lf 15301640264) (lf 117108257235091) (lf 117108257235091)) (lf 11437512784544503578646) (lf 761889) (lf 3227927)) (node (lf 4228112411) (lf 4362592287) (lf 61030076604459) (lf 3490139)) (node (lf 10846892702916925472774) (lf 58829979639883) (lf 16175194287) (lf 14228168788))) (node (node (node (lf 647185) (lf 131951596797976) (lf 647185) (lf 647185)) (lf 1450033) (lf 104576584825607806998102042) (lf 14093884494345342271550)) (node (node (lf 12282175639) (lf 136354072559706) (lf 12282175639) (lf 12282175639)) (lf 101717107974297) (lf 1859747) (lf 3424553)) (node (lf 35736342732825) (lf 105015575691422) (lf 59930565189709) (lf 3285391)) (node (lf 1333088032240467976) (lf 14027432139) (lf 1657386792527724592) (lf 1187975))) (node (node (node (lf 270353) (lf 100067638165556) (lf 270353) (lf 270353)) (lf 3691421747) (lf 8389369941) (lf 141304157634800)) (node (node (lf 1269787) (lf 139654620758136) (lf 1269787) (lf 1269787)) (lf 3422904347) (lf 1062977070778040484) (lf 3522869)) (node (lf 12013838499) (lf 13624729795) (lf 139104127639781) (lf 3539321)) (node (lf 129204361732267) (lf 16040730831) (lf 811059) (lf 15301927012))))) (node (node (node (node (node (lf 548899) (lf 16643981319) (lf 548899) (lf 548899)) (lf 1417261) (lf 16040714439) (lf 8523817079)) (node (node (lf 1450129) (lf 125356405981236) (lf 1450129) (lf 1450129)) (lf 417827) (lf 121510733455565) (lf 3227907)) (node (lf 87421711769747) (lf 11585104751532353863706) (lf 16040927431) (lf 3359035)) (node (lf 15235113123) (lf 42336097181763) (lf 139104396091621) (lf 3416479))) (node (node (node (lf 1613957) (lf 589841) (lf 1613957) (lf 1613957)) (lf 15906250925) (lf 12544200348022960848916) (lf 8523833435)) (node (node (lf 801725406134829203) (lf 589888) (lf 801725406134829203) (lf 801725406134829203)) (lf 103915996995733) (lf 69825364451359) (lf 3211535)) (node (lf 12684894365) (lf 68723570810925) (lf 132506789388457) (lf 3424585)) (node (lf 125905692598437) (lf 1630279) (lf 62129856929839) (lf 11274616837))) (node (node (node (lf 9887797121271134814212) (lf 17046683665) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879702699) (lf 991305) (lf 140754468831420)) (node (node (lf 117108525703317) (lf 17046683720) (lf 117108525703317) (lf 117108525703317)) (lf 101717107957911) (lf 6778806339) (lf 3211553)) (node (lf 12819112095) (lf 69823350956079) (lf 131407411962059) (lf 3539297)) (node (lf 12282306727) (lf 120410416439491) (lf 140203773485263) (lf 15704342533))) (node (node (node (lf 1302673) (lf 100066832859176) (lf 1302673) (lf 1302673)) (lf 35737416605737) (lf 999920078253801626) (lf 140754603065566)) (node (node (lf 6715326495144419672198) (lf 136354743648356) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101716973658265) (lf 55531981545509) (lf 3244331)) (node (lf 88521156264080) (lf 1441187619047702576) (lf 62129722662989) (lf 3482023)) (node (lf 128104447402121) (lf 15906513101) (lf 8892402629997261095088) (lf 12214255623)))) (node (node (node (node (lf 1597575) (lf 17046683655) (lf 1597575) (lf 1597575)) (lf 7315234859) (lf 7583965261) (lf 25233924214)) (node (node (lf 1812111379) (lf 138550545711156) (lf 1812111379) (lf 1812111379)) (lf 12282388643) (lf 139103053766813) (lf 3416479)) (node (lf 1286173) (lf 4362575901) (lf 130857454813382) (lf 3522875)) (node (lf 55528894275619) (lf 55530505183301) (lf 139104396091565) (lf 3539325))) (node (node (node (lf 1122439) (lf 14630469649) (lf 1122439) (lf 1122439)) (lf 8707709976289488486564) (lf 14295793812) (lf 1007707)) (node (node (lf 46732801122323) (lf 15704342592) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163571348) (lf 140202699612367) (lf 3178773)) (node (lf 14832607389) (lf 103915929829532) (lf 1925227) (lf 3490125)) (node (lf 8412490009117514285188) (lf 1630403) (lf 69826438324271) (lf 12214255621))) (node (node (node (lf 1417349) (lf 100065759117336) (lf 1417349) (lf 1417349)) (lf 11745452199) (lf 52233044189211) (lf 2089087)) (node (node (lf 7822122132367603810436) (lf 131955623329876) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 105015642742935) (lf 13060772240729089523746) (lf 3162407)) (node (lf 14966579355) (lf 8523341879) (lf 1062978719843958954) (lf 3424613)) (node (lf 6715398561535624495238) (lf 1053955576194228418) (lf 1974385) (lf 16643981317))) (node (node (node (lf 1433735) (lf 119858042454056) (lf 1433735) (lf 1433735)) (lf 91882494649641645491191824) (lf 6241869909) (lf 141304359002361)) (node (node (lf 101715631349909) (lf 136355146301546) (lf 101715631349909) (lf 101715631349909)) (lf 833265998702641304) (lf 1603340847750348836) (lf 3178801)) (node (lf 6644080675) (lf 1597507) (lf 68726792429645) (lf 3424627)) (node (lf 8560118009301034123400) (lf 5436465227) (lf 1007735) (lf 589831)))) (node (node (node (node (lf 873787397950718084) (lf 11274616849) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234853) (lf 5704933443) (lf 17181909176)) (node (node (lf 5570224147) (lf 116560447045686) (lf 5570224147) (lf 5570224147)) (lf 1387141674136125476) (lf 1135028616763637916) (lf 3383707)) (node (lf 6241361947) (lf 8389107765) (lf 130857051930790) (lf 3440961)) (node (lf 55528894341157) (lf 125907840311491) (lf 9298240007368016167084) (lf 3441023))) (node (node (node (lf 40134926082057) (lf 15704342545) (lf 40134926082057) (lf 40134926082057)) (lf 4228259887) (lf 1818774) (lf 1711436586065690684)) (node (node (lf 83418980732527781374738436) (lf 17046683712) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1499191) (lf 778333) (lf 3293461)) (node (lf 4228128799) (lf 1564735) (lf 59930565173291) (lf 3424597)) (node (lf 1368103) (lf 1663051) (lf 132507192090799) (lf 589829))) (node (node (node (lf 918828892453732484) (lf 119856968712216) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452263) (lf 104576584825608357357961290) (lf 14093884496544902529086)) (node (node (lf 10268893331) (lf 125358956118106) (lf 10268893331) (lf 10268893331)) (lf 855785096552431766) (lf 15369789603) (lf 3326247)) (node (lf 8191210140627843104918) (lf 69823216672799) (lf 68727060930667) (lf 3391851)) (node (lf 10920688686960707141640) (lf 6241755205) (lf 13577312605488510795824) (lf 17046683653))) (node (node (node (lf 1695919) (lf 136350717116456) (lf 1695919) (lf 1695919)) (lf 1080961229026328720) (lf 68725718605909) (lf 141304291885304)) (node (node (lf 828746454143238280) (lf 138554572243056) (lf 828746454143238280) (lf 828746454143238280)) (lf 4228358187) (lf 128108474179749) (lf 3391797)) (node (lf 6644129827) (lf 13356277955) (lf 139104396091627) (lf 3424633)) (node (lf 7181033515) (lf 14027448523) (lf 1007715) (lf 14630469639)))) (node (node (node (node (lf 565253) (lf 12214255633) (lf 565253) (lf 565253)) (lf 12684992683) (lf 12470404363979179180050) (lf 8389615723)) (node (node (lf 12013707411) (lf 131953610063926) (lf 12013707411) (lf 12013707411)) (lf 1387141674136010772) (lf 8523604059) (lf 3260685)) (node (lf 10537361557) (lf 35738221977629) (lf 16712081641) (lf 3547567)) (node (lf 125905424130211) (lf 1026932878448541828) (lf 9298240007367613317292) (lf 1105925))) (node (node (node (lf 237585) (lf 16643981329) (lf 237585) (lf 237585)) (lf 7449468971) (lf 696393) (lf 141304224653533)) (node (node (lf 99516339626131) (lf 15704342600) (lf 99516339626131) (lf 99516339626131)) (lf 11437512780695877238806) (lf 6241787937) (lf 3162395)) (node (lf 6375596059) (lf 8523358271) (lf 109412288176133265261609034) (lf 3318163)) (node (lf 10846928735012479320070) (lf 58829979607107) (lf 140203907735759) (lf 14630469637))) (node (node (node (lf 253959) (lf 136349643374616) (lf 253959) (lf 253959)) (lf 26941189365801) (lf 122610379350219) (lf 141304358887647)) (node (node (lf 100615985488019) (lf 138553095848026) (lf 100615985488019) (lf 100615985488019)) (lf 136901614297269) (lf 15772442819) (lf 3457321)) (node (lf 4362346525) (lf 139650796011694) (lf 59930565189677) (lf 3375473)) (node (lf 1333091880732508168) (lf 13758980293) (lf 141303419363565) (lf 10200743943))) (node (node (node (lf 401425) (lf 12080119860) (lf 401425) (lf 401425)) (lf 434227) (lf 8389369933) (lf 3162371)) (node (node (lf 6107144219) (lf 139654889193596) (lf 6107144219) (lf 6107144219)) (lf 11585104751533025017898) (lf 1044961022799544484) (lf 3359031)) (node (lf 15235063971) (lf 15235342531) (lf 130307900350669) (lf 3187075)) (node (lf 129204227498147) (lf 13893198023) (lf 679987) (lf 15704342535))))))
set_option maxRecDepth 524288 in
private def p2476860 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x540bd83cd0a9d2a3e2c38089010e19d4546c5250bd92a2e2c38089010e14642f6867514c92a2626881a90a3a13fa543c33f0cad2a162aa8a3a8d531aa40324a838a3213ea51ac58714691d0e3a287429503187c53fc5570c6929f627d8507070529ee042808305d629a253cc6230c7128163118a049313188c4c44a77907216cc2f4474d80ce1f74076809b01cd1a5e3c786fd052d061e51681870e9a126c236869694eb174c539c7910f261d7a34bc8451042212430e8825138e1e4434b8783131129a606480fa94cf272c31c4a57875e10e2516ca6510521a3c4acc085010624ce06e82e501f11d3652e806b00ce122425a46f792b218120c3ca6700920134255849708da061c5324693926618120c3c66f0c26061c516469184fa0a5a0c3c66f0c2620f424d851b030e2092347c44910290ece0548a68830f20a420888350cde185c13581870ec21d8c3b2868f0d221a4c37b874d0dba1d0426083b302c2295a1d9c26b106a20a44108a6f102a273c40e819504fa0a5c0f08309076629c6323855309dd061e33785dd0bb6154c2aa85a1030d29be2248828830f061c41c4a6d89a21812535c2f101920bd2534c385085d299e02684ab0092125c2dc8a6114cb2104531c4471051298604480870cea147c2f54a5f8cea267a522c625148929764168a5b887e20a252cc0b30535295e172881494ab0d144e382bb0f2e294e3bc8702928b065414b896512892946303860e93ab275434b87911495293e26c8548949b037407c4a4b867e1962524c04d00921262499c7dd0f46136c499438184d6077a0c3c0690096199c3228381040606140c38604870301ac026854d0a96117c1c083cc948f09ac2ea4a458b461952521c48908c526f626285550b4626f42754a418612192a51fc2e90c2928f60e58516947713142754a39879e11aa51bc33f12e528d63388646946705841b4471d8ce2191234ac6950e3928c6208882883e3148c0f8490d921a1d3a517c2df05120ab2516c523103128ae20885d2945309ac513c4110bb928961c784e894470ce415e4a218c3e156c23e8634943f154c3254a1d8c3e156c31b4a1b85160a3400b4a198cde191250bc2bb0e061a443cb8656942b13142aa84e88d071e043414925924a019210ac21504220db2509c27d057928460ad834306d5283e0588298941b0c2c1b44a0b84fe0c2c14b4a038aaa280a504c3390575281e24d84648d331a640234a05862e18e2501c39109d11a0618b86368cff1a0433f4a01864218e24ffc0b30531243e274890f0e9d27f60fa81f908b2115c07f8103077e0eec49049fb92ca13aa4fcc33f0cb50cce1bc83df07450cc61998051066127de32486470926163a4fac61d0c721e0c34b8791123127ce05180e693e3071c0f749ef87ce0f9427d49ed8b7a072428849eb925e0f324edc3b113b527a61f4839c93cf0ebc4f2850f087a16f42dd80e500f1279600a83af0a1e144c2de81ce93c70fa41d149e18b7a17aa4efc4d109fd249e247892693bb189c4e349d193a21bda4edc5bb0a1d276632a89d78f221a5c4eac7730c1d274e114805693a31a3c3ba860e939f0bac30b49cd85d618524e5c9630f05272627d863f0855271e30583450cb12716269860493870d3c32c49c189a214424dfc317060126f64d8865493770a2c4dcc4dd0c0926de16f8618936b162402b46e18d2a1b824d9c7790db926c64b1874a935f26ac31c49ad8a46259a2c7c58d0b1d26ae48686f89353071c28849a7896226962e4866692d3071c4b449a384aa01e24d0c68f0e2a0da24cfc51f0c25267616f861693371c544ccc7870ded263e4c786f4932f1e1c3a6458f8b1e015a36cc5850db11bfe37f87930e251dde34887768d7f1dfc35f49958eee1de438b49938cb20fd432b499180ca041435386c18f021b024c7c6970f2219624c6c39b00ad262e14482df05a5262618886388dbf1a4c36f49878c021bd43c9876a930b12a41e4846a9307164c02b49818b7219a24bfc3af087925f63c3878492f7134428d850e926324c43c849798a3618624bbc2bb12eb161437a4973893e19624b8c283057525764ae86de92df12b421e496d8b4214424b5c29b0dfb1a5437e496985120b6c16a496785d218624b2c7510df5258e3c9879092c312ac21e495f88e618e24aec7670ef5256e1488959851e005a369c7710da5255e17f87078d2e1c1a4aac27f12a7007400d829a92a3146c309494f8afa191a4a6c28905be0b524a5c6c50dd31d74374494984fe0c5c14b494787d2015a4a2c39109d924be1f0892e928713fc27e83eb0b16015a4a0c4ff09fa0fac1ce4937880e24da49fc5cb080e01e249ec4c50aaa150249dc5b10aa124e630386568eab1e4c3aa493784b201e249ac6730ccd24ce26e801692631e4c36c492f87c61912496c5bf0ce2199a495c74d0f0e1dd2489c91300111d463498750925313643024927891a015a492c6a70d0b011c342869a8cff19fc004492389be0f2c2a749218012011c33f877f0d3116163c986fe8b0716142c18056923f0f2448ec4af08c5246e30189069233182c1a78656922f159448ac3210c6d244e03286830f021a9a488c6a700c9243e31a890d8d221e22485c37b06f21522484c0dd0871241e0e38512920b068c14682a9002e0e642174903819210ba480c023013a047c086806700ad) (q (ReplayFast.packedGroup 6 0x1e0435846ed8efe1bb2371c77f0dc51b3e3bf86ce8d731dfc35c46018ef218021bac77906e91cbe3c3876c8d571e1c355472d8f0e1cea384c7870e111c863c987208e3f1e4c39c42198e3e0862387c71f0e1d1a8e3a286a28e571d1439e43db8ece0f6a300c76f0c011c863b58600899f1d24267441f8e6a107a376c731083d1ab6399841e87b71cb41ed46ab8e560f6a351c72f07b50dd6390837484331bb410c40658d5a019234fc6ab00c9011e35180468d3b1a74023468d8d3e011a004c68d00111a2e34580088d131a2400446878d0e00224fec62d13f926f631289bc8e0715943814a558c16295253ec4db14f9279e00789e693cb003c4f249f989a62be24f6c62913f127a61478ad493c713744f6493f806a24fa06ac02b01a909be03f826e9277136449d426d80fe09b20b1c07d02c502de00d80b6923318a448c4199803a06620dec02d037906fe01681be8727007c1c949378c3a2452209c61d12710f9e04483e6804f009c4f443a1804e278a01ec027074100be017803c819b0224209402380460332067c023019d034601180d084eb021c13a4279810e09e201cc02f0071059e0428166807700bc01d439d806a24da073c03101cd073e01981ce84ef009c1ce41b5810e09da012c0250369059604281648747009c1d1439f804e0e7a1d2c027074906ce01281b2835f00940d741b1804a06c20d6c02503592ade1ef8ab68667009c1994b098a521862583c797154d2c161e4846296070f242a74b018762145a57fca730cad0ff62f283fd0bd92bf61e484d90b86152257dc3770a251d663b387588eaf12dc32a46f9852e1a9e3bc86f88d371e1c3ab42458c3a0ca42d680650d4e1e0434d82450ac615840234af98afe15241ef84fa8af315e42bd80568d4b1a94032432989020ca431c42458c6e18d4194832708fe011a121c24504860aea57bc4a50cb12bd6058832905312bce08e82988d43011c39f86a095e3187c577c5570c6d1d9623988c88e831d943b3874095db187431b46838d060022575c237046a0aea574c0a905312b9e2aa88cc95cb1884239863495c712ac33643ab875610d2570c5d50c6e2b7e4be8760936b154c2ee45978b1626d22cac59500aa165a56ec1c705a12b6e141834f06012b6648c865715af0cfc4494ad583960b622ccc05300a21662569c4890c922b462328463045a0484497805686c305440aa843686bf0d84039835e94eb29d448c4acf8926124402b4acd80a601541974acb82aa0d8a564c6730c252b1e15882ad0256033a562c311115d25064a0802709fd0f9e1f3841294130a0c504476d8eda1802561c19f09f92b06339899e934700cc4d149f793ee2afe0118027085d2af60a8843c9577004c00a829e9573048423446a58efe1a9255bc379079d2ad6011812b0b1d2ace011802708612ac613f829694c719bc3334a498c3e156c31a4a398c3a18d23a7c26b0bb91cde3bc87368e0718d448684ea8d271de43a7454781d6151c2448a5c8a8f28b442280eb030e01a4033804900d60134236843701a6151c40e869301460434149846b002a0f3c38188490b822ac2381ca050f121de4381882104fa182c4f9c34f05791bfe1a28aaa8d2703ac5168187086e1bfc06b86928dff10dc03387dd00d6013437f80e68f0b1e1c3c28a048dff10dc30284d91471151e0758a4914c621040c38437145a01a403387dd00d6013453d881501ce27cc05086ff1092181451c846b0a8e2ac61ae866c8dff20841a7843701a62114410860b104a0584188828306d21bfc15e4aaf82c209ac1b54aab84fa2aac50049a193421e12393c7790e4d2ab604480870aa617a42f685b10a3220e42ad883495571e2452982bc955306141014a398026028451c4aa78c4a195a552c06700922a8e052810c92b71e8c3ee895a9543134454fc2890c09286e3d187dd14361812482c283144503ae024804d092a03ac53246f78ce216e4333429f85261812075ca9f120a061c37b80eb1092199c2dc86670c2e19ac41e85a1066e20d4025804d0b8220a441c8599082215543238309104a0a7c2e9879195161c62075ca9f0dee2414075899f107903ae07588248dbb034c21b40eb9062127c313883515420c240758821068a271c3c887930e26185c14fc36906ce0584135881505da2062075c99d0c2e207417282e3102a20640b0826b032a0db438b87790dba1be40f080eb053d2a86418849f0c4e191c2a9833f0c26148c414881904d6289c3af87650f261d9c3c88719138e0dac410816112b3256440a46f7953e241441a818700921e8c026863f0cde19d4424883d104a10dc37b8435075e0e7c217809b01da1d3416f80cc8def1e8c3ee8437067e10d430c8aa10c1620841d7850501c61bda550c831093e189c035804d0cb21e643b38765075e141c282852310520f342a48819107209ac2aa8a26953f01240268496953b070c288490580920134482849695371e1c3c289889533146c2884a97888e2102482c90514c92a562d18a751489241628d890495271e642ed8a8b8ece1d92482ca8b009601243d187dd009a1864309863f092a134428884fd0c0a07940c1890503592a4626884fa951701a4025804900d6013454584d114c621045498a950a3613ec27e8a91092a0e641e682030a9d2a56034806b0b9a19bc4a84a938c7e2542548c06b009a) (ReplayFast.packedGroup 6 0x239c24f8b4d0c2e1e5c3ce88ad0d4e294c34a833f061628cc1b38ab10f262bae0e98970901b203413f849b093e237430b843701a622ac19f877f06161bd44cc85850e2a0af4519889905ca215a406cb3f131e203445a4a95918a26f62248860901b2cfc4c788b3167e263c0ca827f0c26185c453880d0f2a196458b8449168520364cc83b30536130c054842d085e12441cf801506ee2ccc21a8153101a12d428b80770592073a1b8c37104fe2e345b88421167e21c4437849f10d20cfc18586590f2e1e543ce86a714a61ddc384869506020bfc51980ff020626f43078876937b212c185827f0c2e0b941b38ab10532219c1088aeb031e02dc0fd86e90d690dc65c68b7106e221c4437849f164e21dc4cf886b10ea15542088a9486e32e345b88b3f06e2237c474849f032a1f4c421880b137a23dc5a4899f11f52d260ca84c50c1e1dd43b989971332258c2758b4915610dc613f8371172a127c46b88dd098a06541d98761133e22ec46d8555172f10442d185d2972b0dc459f8b95032a26f459f898f1166267c4584b9591ce2d343cc8a8b117a267c47284110b46176c376c26b11591936224885886e309fc2108b3f0c9a127c46b87bf105e13140ca860f0eea265c4cc872f09d613b414b829b012615742af8371062a1bb434c464d967e09fc210860f0eea1dcc4cb899912c6196432a835306a216b432688d70fee20bc45d84c5032a1a7c39084ed0536024c1c4841e8c9b183c3ba89990e5a265c3268b93888e22f2326c27f098a065427582970aa614c418482f90c9a11b422d4b8d96e2224443d88eb171a23f430b88b70efe0c2c4cc8715172209ac4cf88f897231dbc3b8886305ca22925c7c44910c50ece4cb899909da0ecc14d4b8d91d621ec307877513321dfc45b4b8981ba10da5b8cb7112a22e2424f88dd1717111c45d4b8992a22e125c3c4cb08361cba5b8c95116e22e165c088fc97070c2c14c4b81888e231a5b8c95116e22dfe47d8b7d888e23125b8cb7116f722345b9c44711012dc659f8b7316de0cfc32c87970f3a1a9c3bb869509a2183c1858b710b0e2de6558818b09f92dde22388a696eb13fc27d822b035927be4f780cc96e72cfc5b7833f061619643cb879d0eee1a5428c860f16e321dc5ad88f496df229c22388b296db03741694b6b8626064414b4b6984d61dba5b3c57d16ce2b3c3224b678b26134c3238229043e14042a5854f0732100c4f54b6589a615f42a486450c8e24bc5b04b63867e22aa5b0c12f09292d7e34a879c96bb149427e4b5b84d60d9a5acc7970f2a1e7435387090d2a2d5e14c830114660da4088808f026a2d5608280b70d661b0a5a9c7950ca92d461cc8382969f0fe40664b4d8cb22d2e19f88ac9693196432a85ad0aba157c18a8b4786a60d444924b45816e1a2435a4b438c2e0b944284b4185ca185a418c10312411c46418800f001600343884b3f8c5218bc4704b3d8d7a1aa259dc9c30e5e1e524c7c33f131e1dfa59cc6c112211dfe185877e966f18a456b4b3583fa1532599c42f06ee10e2598c47311b92cbe25884b3001d0dfe58d837f08712cb619c831106cd2cae207840d12492ca644e855b11352c9e223886a806f00dc0f04b2588e62382591c25304ae0622590c1c90a2d2c7e03b8401163b15441108202963700d40188438963311cc46c4b17867e0d3c4494ad78cb2270c56b4b0f961e2c56479855b11d52c4e4e1889f148a2272588c14f02192c3e4798af911d52c362ad84e8961723cc47588b70622287257cc4c509d11fb63f688ed0ab6239256ac84f13cf112444a49c38c16270a4f2c86310231124463480d881212d40a9850708712026270880585161812400c4df0c091ff63fe84470896214a3fec85f0892230a3fcc4db0a1d1fd615782b5051606ba010c08300411fc601080fa8fdb155c2b288e28fd300540c283cd0aa11f96217812d08551e1e1468604830f061c24387868fbb038c169439586f20e543d647db8c46281431a8565110d1f5618b86230aca1e7c4d586368fa30a4c018803305ad1f06029810c8f6300d401985168f5b1524110859e8edb05ec3b647a3909a0b9443e47a189a6152c27e81850ed91e7e0ca89488f27226c17288588f0f117c245822100ad1e0615882af045206ba3bfc27f0ef3065414b477186720d9a110c549044215423b7c16106d91db610e81ac8e8313043a085dc8ed7136c4f3476789b6279200bc7cd002d1d763de876c8e931ed43b547458f621d9a39fc7d50eb91cf63e887488e771f643a247398f921cfa39ac7b90e791cce3d6873a8e631f1439c47118f821cd203cc7a30e6500be3d08730803300643884021804200ba01cc021007100ee010803a801f003c03c400d801a01e2005c00b00f1005e40280168edb1fd400b476b8fda005a3b3c7e9002d1d7640680168e93202400b47459022005a39fc801002d1cf63f880168e771f9400b47398ffa005a39ac7f9002d1cce3ee80168e631f6c00b406f80de005a036c06d002d00d601a8016806700cc00b47118f3e005a038c071002d00c60188016808f1c4402340098e22002236bc7110dad019639f80648d171cfc34546b78e7e1ada34fc75d0d3d1a363ae868c8d131d7434446f38eba1bca356c7710d591a1e3b886868d971dc436546bd8ee21af2359c7710d651b963c086e48d63))) (q (q (ReplayFast.packedGroup 6 0xc0405781350d0e1a7423d840f09812ebe3ce8695071a1e54384879714a609fc3238baf0612224c180813b05792ebe3cb86a70c8e0c2414c80b316852eb622680630caa1e5c3ca87090f3a1a5413386a7175a0c24558819516992eb622680630caa1e5c3ca87090f3a1a5413386931757192432385471751109621284ee84c717542e9826316552ea62a9848f0f6a249c2c18593115e22b426284cb832a13aa133c6a7169e09fc4a98a53067e0c2c4c78a3306ce2ac414c830105fe09ac130826703a60634057810512e21b0c36286e903f60c4c34387e70fbe1fec40182e50a4a1852189c41709961802031c8190f520c4c24d8ad1124e123c246827f00c61684329886906162d644258ba7816628cc5bfc99b05312d6621b843501b6035c086846b07fe0df41e78b1b0de7160c1dcc4e103fe152a031c8190f520c4c24d8ad1124e081c25287e10f4e205c2268869067e018c32b431390d20cfc32c879d0d2a1e5438487970d4e0c2c19f87e10f4e205c2268ab1071a0c4c031438d8616056c1b44313862609fc1058b9505fd018e3cb86a7169e1e7434a87950e1209fc19f830b16720d9c18082ff15620a64031808f02da041436186c50d961a1c379868d03320e34136847b0772159c20786aa969f09fc18a80b505312ce63ce86950f2a1c243cb86a704fe0cfc185830105fe0a641b3808f020a08cc59c42f980120be4314884916b223fa17cc009169e0be45bf4ba5801e002c0194ba38532044c18046e58d821b940fd8305011e04125aac4d10aea2d525d0c4d30b0214025cec4d116ab146427e4793875e145a17cc2f90fb2212443d88d511fa1224324864515a20c241168b9d11d615f43c9832e85f30be4468886d0fe620ac5aa84a50946183c3ba877d13321c2434a88a9022309fc19f830b02212e7e2be8ab6973b06544e88ab0973706542774b99971a1e5a5cac33f10d12e363538b6b853202a42164b4f80122d3c43c88ff16d6126c309843701a62e3428d88e8971b185c45a827f067e1dfc18586f51332161438a82bd1466228c172886096d72dac5b8c95111d12d5e3ce86950f2a1c243cb86a704fe0cfc1858b5696d721e44c788b496cb11244624b4f969e21245acc6dd11a92d3e13f844d05f220b43de886d10561fcc5aa849b094a128c568848d124e2d64465859311520cfc1858b65169e195c38b87150d4e1c2414c830105fe023c0898991847e26425b2c30b04fe1e5c3ca879d0d4e1c2434a811185320c041b38a3306d2023c0888261016e1acc3544b59905a1ef45aa849b15a2249c247848d16b21c5c3b18797169e154c2c1858f119a233c2d18a4711512d3e3238309044a22a419f83670cae09ac2d088cf0bd22d3c21a4ad18c922b443224b59832a1ef441686930d4e2ac418486470c92154c2478583147623325aac27f089a22a419f830b16b21962569c08f16a92ae62c1864685f3122432482f90c891b7624486490c8a08b45598ad30dba15f42c880570f270484095846908621ca62008ab68dbb12243248645045a2acc56986dd0256015c4978469013a2c4236ec22d09122acc21883eb073e015c1bc8ab885f308b4216812b065d002617c800911061b1e21f8880878316c4287400985f2002446a83c1088223f21e0c8d510f60f0429ac95111d50f4e22188628783110c43186130c2e0b9445288b706721dfc18589990e2a0d9c0b1c26b0a3e23e2004c2f9167e1b740048163093e1104464421984fe2daa0b1c4410c1e1dcc4b1821880132cfc0b188d311be23ec24f80090cb2097e19f88b48013127c23784150fa6202c13f87970f2a1e6c3ce86010e5a1d0c34a844308ae116407f8103020200244748613169a149419f830b06ce09ac47b4163967e058c12f849f11922374593849f093609fc22188570c2e10dc17280d3113222ac58b82bd12ea1dfa12fcb3f0cb20cfc4598b3f0cb20cfc10c844316862cda10cc659067e22a20b1c79b0e861e54396879704fe1e4c46887cf100e20fc46e841508de127c300844308b2115c26180ff020604041db800911ce058c4778b650afa191c322854f025e087c129849504060fa40bd850082c70dcc3ca872d0f3a27f426683bb077a14d4341867f0d322444189819104be0862004c373131e1314264868300121b1c394816309820f4c1f783c08f271e4c24f8b270f2e1a9c3bf88aa964f254446b4793964e1e4c5a6c6131693146c45647938f3a1a543cb8a530d4e09fc19f830b14660d9c55881d30576184c30b851b0f252c9e4c78a71901a22a24eac43f10a5203621f88a68dbb21b436e844110ed1b76437886d08de1054434849f0fc21e9c13f833f061619643cb87950f3a294c30087090e5a1a5418082ff08ae28cc081810102ee0dcc42586830d76185c06a82e5057a219a2fdc49b0db90be659f8b8d05f221944478885093e21fc19f86590f321e7454586950bf6275444645fb8c2e17ec0b087a3133e2204445826b0ee20c243238553144d17ee40e836b06d209ac18489f711150dc620e868685f32e345b88b3f06e2203417c88d7093e275445642f98c1e1dd44cc877f05f2127c45542f9832a09fc307877513320a5c3b989630cb20be453888df13320a6c054872d085a0ecc23685fb08b129c60ca8999052e0c244cc829b0152265c217838514e1203659f880d11ae) (ReplayFast.packedGroup 6 0x1e0c353870712c60a6418082ff0cae02ac4c8470b8946129413f8317140a18dc23f89570d0a1a84488875b0e16195c3cb87950d4e1c2420f83008e1709fc18b85af047e16ac17f85730e161a9c3cf495784fe255a490c2b7089a14d424d86590f9b2d5c45446d784fe0c5c3ba877312fa26643848963140a0ca4180865908fe129420f4005867e21a421180090c460012027c49b17110016002833f009e1b4622488a6809f0cfc02746c7878a03321eec3dd019914d644b8b8910a9133e054842d0fe5001600287890eee0cfc137ca511165091606e80f6800b09fc18b8a0508da076400286a70eee0a640548a51085a23420ecc83f037f111c4134177956208640bac18d1241001619f87b30fd60012003c399085500163cb870b140a11fc18b863706520d441a9844d04fe001c25b8655048a0014182820f0d0a1a8448886eb0eb616a40fd857302ee261c3cf40058caa0cfc1a8834f06a609fc18b841f0df61bd436f872104de06442b8821302ea04140018005099e1b5c3e641758d861b4c0ec8175037d09be34286a10d1a1b4437889110eb61b142d4810504de15cc00181950f99107e13f821905321a3404786c50209001e3cb870b140a11fc18b863706520d441a9827f096e19541228535060a083c350868d0dd607ec0018007083d14d61a8834f06a6026408286c30d8a1b4c356868d000e064410c8213037e1bec36f81d888470024211887b08fa28143c486a708821e7c29a88fc8847002431186c70845011613f87890f061a9c300870706020bfc0bb853b03f601140c88105015e0a724abc219041e255c37a442384fe0c5c23e8a050f061c1c4b1830105fe195c32c84a5087e21ac3c4844d062e08fc353827f1562086414c8b43031a108c36286010dd22ef629d81fa816b02d414e4b4384fe2d3c14c80af02091b1e004895908fa28143c486a7067e09fc18b82990166013e5a18b1680130024027881d111e1b1c36e8882977713144444bb99112168c44543fd87fa03324e0c1b70a3627025dbc6490c8e164c493494f867e21fa17cc4c9098e1a0a027c2f9009e23fc4a78bb58886218220bc41708321a0a5d9c4d309f92ebe268897b175b0ebc4a04b718302080a4a7c62910f209fc22088fb116a0cfc2fb877f16e117de37a899912c6196424d843702c6037445141638e021e5415e85fb0cb1013e17c8009009e18a431688f310f617dc45b830b04fe1f644248421118e2514475894f0afa134c5668645124e087c114892304ee1402027c04f02c52e9e1858ba682c721ec22088fd116e0c2c4a8861311d6185c3bf89990e2a058c5c84ba996822cf645b833911492ce614782910e752b4655281cb087a12a45d24aa583960ec45d2404f809e256622087c483c301ec03f81e08f9b06fc0ec47c5887e230a246c425012a0c02212c2bd04862cf406a42678d861b1434386e9062607ea031c9591041017e2328aa50c09013e031842500be09fc56882670936194c3e28b390e161c5c027864906120c0407e8464809f1684246848f16b20c2c1b3826b133e1f3402789268f8b2b442d086470c8a0c24566848f15620cbc4cc8225043e1c543e285a1009e22c42d188af09b2152a027ca3306ce09ac02747c58a3e1792133cad100c6017c3e28b390f2e196419f8b59091e2ea413388ac975319241848ab10df61d440318b390f2e196419f855309de0e444534b598f6a163c2c18bb096731a4c3538ab106120c2c5d486488f8b191c1848ab10dea258c56b8659067e2ce202fc05f032a2ecc24d8ad1094a1f145ac4ad18092012c2a3832f0c911f163e28bad0b26249c5684bad8f8a2b44247858f175d2d660ca818b0c8e1914566848f065e2d645d688ac96b3191c1128645091e151c1848653093606542d08b5913321c545198367176a09ac5db804e96b3191c1128645091e151c1848191031a06542d0827f089a2d3c14c80af01662ed45db804f04d6168c2d583670e2a1c2418082ff129704144a581fa809f013c5ac885c976f14942f24bb5809e2d6442c4bb395ae196419f8b490c2a0b943e4c44310a1099e2be8587115e2914458405f84ce0d4c252805e8f8b1f142be85870f92168c3e64baf8b061af647285a311c5099e22682670936128c35e42678f3a1a543ca87090f2e065413388ad175e15f42c38bb1915e168c4584baf832a22b40c58bad96922eae26884fc884b018c2128bad0f2e1a4c3538ab106120c2c5d54425884a2eb632b833f15b22ce62218b42884b018c21284a3094a126c35ec7970d4e2d3c3ca87090d2606440c6801d04fe113435e8351067e1ed441288230fd61aa44888ad11752191c1848299015e1b9418986868d7b1e5c3538b4f0d26065422686bd16721ed44128ba915a12ce63ce869506160da41b3807d04d62ce43fd858710051af63cb86a7169e1e543848a53032a09fc22686470c8a0c242a3848f05320c0419780af0166041402786c30d821af406a82bd175a2d0c4494bad8f3a1a540c5836906ce01f4135826112221fec40184d108f7146c4a1442580c609fc32a87970f3a1a4c3538695175a0d4c1c6847b15620a6c18486470aa610945a6447b86a6195402fc18d032a1e7434a838d00be01643cb86a704322d3c13f89530f361d0c3ca87090d2620944568baf175215f42c38649115e22c418483130532)) (q (ReplayFast.packedGroup 6 0x2a44c8889305760a6c14c81d30612287c2ea499185ca2f4c30c46f384fe03a4244842d0856264405489f305360a642348195061210044568b9f0c95194e244844d084218a413f85a10ca61bcc3cb8ba90d4e2094428842d0152031c14c8b5914811bce2448ab30cb2126c2318465085a10ac1ef837913e6031c05e8901021a012c03a806d0de62ada329c6d109121134210862917522bcc32c80fd140d098e00084810ca61e6454587970d4e0cfc45a833f06a609fc33a8489162e22c4131885105ca10b4215861901522f4e14c829b0612065432584f51159098e24487eb1046086413f895301d21e845e982630aa6192c1848b6a97a712242d18bd28ca70cfc19b862917b22f5424d86530c5221445c48ad897ab2f5455f8ad7104a0026172800897b30cfc31480e917aa126c45a848917af10b44f9846497ab2f5424488b497ab22d456b8675116229145e9c8af09b21814148828f0e920f2c23489f308592c9e59384628903000424086310ced2f062ba84fa890312045e089d717a31f144684bcb852218125e0c4810f2e1a9c13f8bcb0936127c5e088fb132223725e5c48117822f2c47d4bcf8dc607ea5e5c8770f2e1a9c3148bcb11660c2c4c78ab111ce062c5e6c51909a2161c27e4bcb8cf60002528c47514a12f2647784c511cd2f1e19f8bc5861628ca5e1c40509692f064eb8480975318a45ab4ba7851e13843024a5181fe1162240c48114a218a432c833f11652d364f98468964f053c2344a51890218a432c833f16ed283e4098b89103d27ce08f809d00451206240862904fe126c24f89f311f62374244846501fa283c52888b315e709fc1858a330602295e384871494a3127c46e849b0a7626444cc8162941f126c24f88dd091211941a7853b114203a421b842d01c6047c01149f38902111c4628447093e183c24d827f0eea266445d899189122acc215842d08ca118c054811f013a04341bc83df053201d40338309079e160c32547db84fe1f6a4b7cb890fcd256613f829906020bfc057813f1321253e2be864a8fb70c5457947d187b21a123e6c71306d11e8613f8315141d12de13f8ba689032564468847f888e22e2004c0dd05a60b5c4f48291039a1f4456883af12dd00160f9854a80030024311800111220014442847316f611fc25b879488ff221424f894e800b00040048623112211343d080050f2e1e543ce8a5312fa1c2425b87db10fa120423f87cc841f0c6431b820f05fd1f361a7828310361eac30987cd10fe1a6418882bd0d7e04ec56d47db8d2a2d044f9884c8f9b0c6431b85710ada221c292888a896f25f4309899f0a361f6c44540058002002431188910f42001425b894e800b001442687cd0f1e1a544f9494f929e19624f9c92110fd255e14189f292430cfc3b247cd931221fa002cb4110fa0d3c4e18919093600144be870a8f4300045bd40058c7218d418c831b00091d961888a328e172e2443e828302c51b1e40e800b001e00343994005894612942a9881b0fc61eac2d0800512221a142b7856b0ac2221c44588890a4a134c3d08604800b16842d785ab1112222c26c851f0a92178c4ed86c680030024000800510f62c9450287890eee1a9c3cf88eb0c1e254447e46d781ba0b4c147829114ae1f42137c47d0ec9001600080090c4600144378b950845001600080090c46001419484230f7e1fdc41786d714a2237413786f50dfa258c3c7870b0cb109be211879f164d001619f80050dfa1e3c502847311550016002833f16c611cc50287890eee09ba211c473093e28144e58658800b1e7c19f8b4c8003108c00088470fae113413f8009062e188c0028329170223f43e686f50dfa1614383878f06020bfc5028637041e11fc34686c502760af44528b4113c904ee09d809502091f3646a8b8111fa188c194827f062e0a6437487890f06294c38383011022023c43180b716821abc45286bf057a04ec08246e9862e09fc14c80a90d872814359c46d0859001600080048d5b0afc4524005970223f45d489e48003108c22680090c46001400087a7102e09fc18b83290d5a19643cb87950d4e25f43848ab10532281418082ff041605b4047847f0d3a1a8434686cb0dd61b140cc8105143a01840fd46ad86521f8440b827f062e129425189210f121e0c353870712c60a6418082ff0cae023c4c840018c460002300c00d0e7914ee450804f10bd00063e6844d04fe0c5c1948957177e1e243c186a70e0e258c4a98ab104320a643cf830105fe195c32c818d011e08fc25281050d861b1435986e9016e07ec29d86010d5a00044c3895110652efe13f8317140a11b44908b990cb10ca613f83170651255e226827f062e255c3c487830d4e1c1c4b189531562086414c830105fe195c32c818d011e08fc25281050d861b1435986e9016e07ec29d86010d5a00044c38ba3889620fa4abc44d04fe0c5c502863708fe255c0ec89210cb21e5c3ca8b570d4e1c244a9829906021a3404786b5016e112c4594921896e28123e6c27f062e1f3444b841f06530ca43c487830d4e1c1c5d1441f90561eec226827f062e248432c87970f2a1a9c529897d0e120af45028301027611fc20f49218fe620ac3dd844d04fe1c2c4be81628f9b1fcc41587bb089a09fc3e686591242261c57ac32913562bd24c3c4a3094a09fc18b870b0f12) (ReplayFast.packedGroup 6 0x21ec2178385086a10dc46383a701a60ed44f281d517121ab223dc51b09f905de0bb841991aa103621f88c682ef21ec45b867511f209ac185817707ab266438a87710ede0db45c888a510c605640108a4c82ef21ec45b867511f209ac1858847101e1f5c13f8299156202a40c68261167e2384216846d06e61c54389871b0e121cb43a1817702be03fc0568a5109820c0420d840d06760cf4489417786162ac40c6827f05321084423880f0fae10640bb437390921dbc1b68b9110c605643f8417786162ac40c6827f053209ac38f872108b2115c081837302ee1a2420783d50d6a1d0420fc161016d1066210880f0fae107420d86890d6a231c22480b6882f1a543a3432988822352131c08d01a908fe004823f11f90986244842c847f00245c0404f818e10b2022c525175500260228261008a002418b862904fe08fc211886f10d2098c32c849b086e034c194884b009e219c15e8aab0b0a12e43e6432981d21d945eb871508da1e12131c86908422ea211fc045172902d6224886a808b002418b862904fe098c4ac8423047e0ca423e8a050f121e0c3c78a530e0e258c34a83010cb2264c32b813f093602d4022807f10461dc45074329847e18a421188a911922d5c1948659083e126c29a423f862e09fc3da8629084622a423d8b570cb102d6015802d0fbe0b0c4b7404584fe1e0c38382ff047e0c043c486a70f36019434f89110dd61b140228419082e04140c680b48f7726ac502447b88f618a413f8af508461eec3f9898692b30cfc53847b588fa02cc252ca05090326ac14c447b888620aa131c009062e18c4240862904fe0004210867904c6126c24f84a508f61ed41948bbf0f121e0c353870705322b4c18047b58c522efc314827f15ea127c18b87890f1e1a9c34a879b0eca208c3f5898688f70cfc58b87b5104a22ac5c48435086e2f5c071846d091628140118789085e1a9c1bb879f12921d24456818b09ae11ea131c62904c6256419f8b1710a2263e172894a84c718a413189598cb21e544be8bbe9297147c30c47a98d4e0a623cdc01b003a0a72372c4490fdd1b8e03f85da8daf11cc502465381022caa133c0a90d65044622488c080130024088826190da10fc4354111801221e4088849b093e21bc244843708ca10b40a580a113e6031c0864111884200242408869067e1f843d487a70c5219643cb87950f3a1a9c34a8bc710960444437826110ce0b945c486d701ba10e41b08bc284c309fc314830b067e1c24180810301fe0bfc52a8ab1053208ec0b8820b0dc504463148421089a2d5a004c4810002044400481138226234a10cc2e50c31044e21f88c4801318a413f867500120984538833f061609ac1b387170e2a1c4c353870912c60a6455882190602196432b89930226063409f849f0b56168c3fb882f0dca2442130c62904fe233c46d88030f9620ec4588991093e1054237833f06161e544c7872f0e121cb447284c305fe27f422b81f311da0edc2be854e8013113432980090f2e1e543ce87090d2a09842fb8a7084c31a9c314827f119e200c3e588b1067e0c2c1c6836705322ac418082ff04320984047818d04ce2d0a004c44d0c5209fc3cd8009094a29c419f830b04d6195c1b385ab0b461c5c38a86a70e12086414c8ab106020bfc0478113031a252a004c6290cb22b5c19b833f0f6a209400488508f371134314827f119e200c41d88b110ba0cfc18586590cae264c24d8b89113e058c4cc8709169e2562329c6530f3a1a543cd47b38822176a329c6290ca6195c2d087b30d4e091418584b70efe2ac4465818b0fa7146c5d747b38e2e1e6e5e382448de7152431f84628ca70cfc122c44311510446314827f08420444122880b0fa6237c24f88b5067e0c2c32c87970f2a1e7435387090d2a2ac414c821905fe0c045e38367031a03fc08182610dc509162108481000219d43298a1f0f2e1e543ce86a70d2a28dc12285f7867e0c561858b5a848b108433a87950f2e1a9c3ce8695146e1e6c3a187991516294c13f88ab0f66208c428849f048a2c5c44982bd057608640db8021114e104418a819503a62d242fb85da862b034c13f829b156202a4046831501e602dc0ac86b5098211c434645f78b42168c28884d9115d091624f86a705ca18642fb8021114e10442e982450aa602a4520829d06121bcc236864a948306545a445f785ca18644128b49032a00844538411048a02a4063829d16b20c24325846d0bed28de384862904fe236c40187cb11620cfc185836906ce0a64558830105fe08640af8261011e0634371c0b70d5e1b8c33f8b8703f5287e3298001090219d4314827f1322287c19f830b04d619641b3849b093e1c5c42b843714a62e2406982bd1131287e24086530c5222ac3da8851093e196456b833705ca1b5a4c8c62911b628dc458465380021204329879d0d2a2f1c36846538cea098c314827f0cb2195c4c9849f094a1fdc41788ab11b60c2c5e38af30b561c5c34f86a70d8a1e8414c80ab0209098e19f86d08223108422682630ca604445d488b48de710442fbc4c102b22932088c84310161084314827f0cb2264c24d84a5086e034c5b288611712228c15e81630bee16143848713022222d2329c263089a1204210862904fe000433a84890ca6195c3cb879917521a9c5298a8b11621bcc428842d0856)))) (q (q (ReplayFast.packedGroup 6 0x19c0248c1300d2012c10149dd893e27724ebc84113ae306a60fc52b12cd307621f882c982330445324c1b9042182c5434c1189c6306c60e881505da26b46084c1d89c6306c221882c9837151c026842b085a0e7c1bb84390e9a0e3240ec0a90532032440e4c1994f6205260bc321182b09f414c439587320e52609c011021930460428083009203ec07c809b01a1251e1328946981f05b4182405f94b6017a606c62318170c4431b43f187e20fd42e94c098796118a483c51d120d301e2a985d10c960c241b340eb891203aa602c55b09d51a7e303869e921f15944874a5b94b6134441a4a5b8a8e296c416842b06f60134271839e980710441c885d3064a13a253bc089010e154c2ad8a7698030dec1cf4bff86f62fb25fec0c908592fee0e181ea97e314745f849fb832a27ec3bf4bf98a560b8c30a490b8aaa14fa11fc90b047d295e19c82830ee2295c17f4bf785620ab4095822d00ad2fd631a86390ad60c6c34c4bf387da04bc02b437188360dc22fec6930d4e17f42764a258a421d160e285108adf15bc512423990420034005800f0e8904de32b8993026e08e448847f3851a136414587b105121fcc1f1837906fa143c28b81cf15122fc6290859e89df007c00e84ee942b13942fe492b8c1e24ac50a4a7194e211925f7c27d0575251e13489248f731ee44a34a1f8f72287a3f8c7b90fe107563dc81d494831ee45204ab98f722ae24e9c7b913a525663dc8958976f1ee45db4aa58f722a925d2c7b917492b463dc8ad096cf1ee45b3406f8f7201ba0c3c7b9030d01b63dc806c80631ee401840718f7201c2019c7b9006500d63dc803486ff1ee41bf4acf8f722b3a2cbc7b90b2d15e63dc8578958f1ee4563458f8f72163a493c7b9124d250e3dc894280af1ee402b45838f72160a5f6c3eb073d2fae1ef83cc97d3048408647b18f721ec25f3c21d04052f9626c85c10a2d2c6e3dc8b1a97c705c40de463d864218f23ddc7bb12912f864cc8a0a97bf17043344bdd8c4624525edc4ad086d2f6607282d892df148c4b74bd5838e0b5209cc4630812152209bc137027219625e9c50d08792f0e167843c977f09ac1908ae0975f0d9c5d5c637175325f438a42418c4618da11ac241046905ce0b9816b052d08d611a8366973f11dc31086388f6709ac3d94211863a0a5c1088366972b11f45024a4d81e6293421b4b918a4214425c3c6a70efd2dee365819896b31c544be8a0096af1b4c0de4b4386420d1413e87970f3a1a9c5298695052e0aec595c1d303230c841b34175832205d258ec15901e5283619c8a0c9617168c5534af5832a1c0a579c4810c6d2bae0e78516876b16b435243578c160d5c15e81430cb10c9e19383b4871b148c30c433d867a0e32569c62906a62bda08cc36b02320d9a55fc30d06cd24e6314865884870d54121893895670d1415d4a878c522a1a555c61d14012a4e26384c90cfd1ef617686168f731ee455f843f0f792a161358770828b03ec07b814502c92a0e390878294e310042344a4d8292059251dc197147529062c0857f00ad28de06482ae943f0cac1968056928f191c322832b065a251a4e9c6470c8a13f409789d2941f06a427e49f3864206544c849d1948e0c964cb876082bb0c940ae836c93231a4c35384eb0bfb17f414b43c189b20f022b8c3270ae218da4c6c2df05a1261e25885c90cd9260e0a580e692df071c17181ec850302ac140829892b310b4217812f13191fce3018b1c8fe3003400780308fb316c428847cd87362a0a3dac18b17391e6e20a84588f0b274414c474782da082c0fd416f82de0662393c7150bed1c6e2b285dc8e1f15942e9470b8f061c7c22b46f38e1e1e3a371c26506cd1ad6116832e8d670ddc1cf46ad832a2a1234fca150d1326c4522456d805200b43fd81dd832a07721a8c0810dc509e631483510b56195a0eac591130505de0f08195106500060bb88910c5209e40ea800110fe0cfc344849b093e221434f89890f1e25f434a89210ad91a7e236847d110610b421b8bd701da252a344c87f067e0c4431486590f2a1e744be8695131212f41b4456d8e162132000c00104f218c433c44b9889221321eac319076b15b431b427982ee224431488650002223c0ea867510fe222c19f826b076a126c24f88851102104413c8a930cad09e633a888b112216842d1888909b21bcc30283c9079611244268b8906be10dc05180db0e661b1c0c2818304b6152c1138278876b21fc19f86290cb21e7434a879915162194135881b0fc61eac1b3836b061e0c340ad88810822289c2ed85530b4216ac2d185a91112244426c854b0d0a1db42b3847b110d0e9e0b0836a86e70de411fc3df073d07565bd8177800200240bb887b062e188c0ea88eb0faa1e7c47c86fd0f1e281431b8b0b0aa6279423e88d508da1f64359842b017a16c426c86051216152c0c287b083ab2e0447e83170c4621243ec81d50dfa1e3c502863708da11f42a988d5118e10b4224842b10c602f4063839907361cec02b84d7034211ea0eac41910f62e0447e8949062e09fc14c80a9118e18c445b86790a4a11243598863140a18643c4878f05ca294c34a88a506e60ce457541778012000447f823f10f622dc33a88f904d60c2c1ea817710f622dc33a88f904d60c2c13f8299156202a425d83730e2e294c39384190936) (q (ReplayFast.packedGroup 6 0x2106221884e80c700dc031483d806e12cc597800d001608e4019803105b120e61378634904b07444124009852a002241ac60b168520b62af8a3a8fbb0a443ee482983a20002412c64f0001083e311820e8847188c21140098c9e0022410c62916250e561bd83948fd3180c3f448198c522b6240ac4c512151f363148a4a8f63182c55945898b121f321eac62307a91d363178a508e93102458f46818c461a02388c4c514051b1e2de8a248c67137459045478c52270a279c62915b505ee26a8b5081d7093c5b8408989e62ffa043c17b17cd01e6050898280d700dc006800b001e1d22034c0370016003c00687b080cf00dc4d14063801a2e9201bc0371051017e0d6850080970d3c4b840498022068c5634037806e012c420844900c500de025884100922fec40a86731092296c02f88350a4a13f40c58037108a2094034806700d6182c04387970d4e01e436383210d2101e603c804b108201245fd88150ce62124305808701d61e5203cc825009621040248bfb102a19cc424860b010e1e7434a8345006e211403c863308fa0da441681611831021e025884100922fec40a86731092021c044805f106a14942f385a1150e2092075c037108a2a6c412404b80922fec02f88350112021c02585190bcd012e02585b9009101362398988809700dc422860d00f2012433b8aac806f01245fd80371092151c38e4037904a017c41a8049151e21045fd803714b601a4033806b0c0e183c3b989630a8e18a45258a870936127c2d0871108c6119455b8c130a95012602f8835006e30741cc804d14b6012c024874d01d6286c325474d80be20d43a68679088e2544420474d809a1d3441c8a5b00d2012c2e0854b155224a23a6c83d009a20644228a970a8e2862026ca9714f6012c026859b006e017c41a806900d62a3433785cd1682012c0268a7b0b362a343378849107a017c41a8037073229ec41c862509ea154c4128a5b0c0a256c410874d138e1e645458b969437286c1974b4184ee0ddc4bd4a8d80be20d401b84f50c2520662ab8078902b017c41a8089010e2a3201bca970a8e012c0268a5b00be20d45a084fb17f629ec2cd84ff00d201ac01b88151816173428881e50c312056025804d14b6017c41a84fb17f629ec2cd84ff00d201ac5ba81790a2228e42e6403794b6017c41a8b4109f62fec41e855309fe062c5448819104a09ac5138763136600dc40a4a7b80be20d42a9857d14f5308e14480dd05ba0b525fdc05f106a154c2c38a7a9683017c41a84470a36210253dc079108929762928ac880f301e452e4a778c460c5c5794a6f86222a1240ac81514cb0bac30c469781660c5c14e41f18a52207203cc05f106a01e41cc85470855020e190869680f307c4041807914b6151c21689d7813e1812041c05f106a14740438083033e2fea4b6c42d013610da40ec2ed0c311d362a3849b085a18643a684368d1f060c0e741f183e229922fcc1b712d907c6414881903e21a3a153c60b000107c62a3805f106a01a4033806b14f61b1c0f8883d0a4a2b244248825126e0c843c486a70c320b94410842d04fa20720f8c06b00d2019c53d86c71052151c208882506421d3c3b187610d4e25f448a85f9103a10b2042c2ed0719017e02f8a5b0c09017e532854700be21245a08085054e07c42a9864b108a159453b8673107907c64eb8b41010a0aa40f888191042017c4248a6514de20544e7866f0ce6211441e8825062230345d48a84810b29bc40a8a6516820bac042808301f530860ca8b9b12ca2ac25a0cb4114ca151c02f8849181719bc324804b00920cba5a0ca6500be21244228c0b0ce620f441285651681302e4228a77104a2d06035806900ce2d0436341f194ca29bc40a8087010607c25a0c32104f629945378815010e020c60687890d4e1dfc14b8819031607c617681f093af2994537881509c6021c041806900ce012c03582e505120a3c41286c70366302c16681e91032275c35387891682299402f88490cde19cc422883d1823188c48b4c0b94de2054042808301f12f860ca8be0980f05ec0d74aff83820b4253bc05f1092159453b883c846f0da41b6823704d9298613e82be87230e4423e890e947319bc3094a31899205ac2754a2d86ee145a4ebc06900ce01ac144877f0d8d017e02f8824931b11f451c405f945a017a25fc2891319017e410860b00be12fc4eb45698ad21a6225fc4bf14be20f402f8c11103209ac5308719151628c42ed4a6198222064135805f097e151c410860b068a0d9c184864b0aa618a457f405f897e20843058c111032017c3cb87770c1e21043ce86950f322a2c2d08547068a298441e826b180e289c414405f9042151c314806700d201ac4ee805f0e2112fe3278089010e211461084bf0aca156c41e8c25107112fe61088450c3a304440c88210c160d1425f8839140e20f461186570f2a25f46054c238c9e022404385a11845281e2d18afe897f019c034806b1042211460d87111842187460888190c160d1452d8c27107a151c57f85a10a96304c25f8a07138d12fe13587950f321e744be8a8b0d2a28e43a784bf06d52bfe57f8a46984f30843278089010e30962d88c238bce17a428f867698432114410854700ce01a4035855318361c4430e83110c6e1e0c4b1805f938e126c02f4c1b88e627744e58a389827) (ReplayFast.packedGroup 6 0x32560aa814d08c932466488c94990b00446428c74992f155c3404c9580e60054008839f00a6043463a4c7d8fda31f44744c9386fe182c4504c9189c2323a63ec8f10aaa23da63dcc7b18f9323e12c82510a9531f663e88fe991b1d2c3a889630ef6196430788fc9913005413b805307be3224645c155029a119a644c011021a11a2643c11f021929c6147860481f303e403a801114e23216086811f085926fe13f89be98430c5c61042058a2e060c30240f9802a08141e1827681a303dc07c812501a13206458888b096e2172102cc8100ee01d448e8365051e13dc26b8077002a2bf40e58277031201541024c8388fa232a640c0750666004400a83a300a60434254846698ff23bc4738a4b11f531f630e862511e131ee30e861f11e531e647b88ff11f623c434f88e898ef232c46a88cd119e1a7c46842c38c160b0a1a6c48b08590d2e1a5834d122131d65388ab708d12ede2448bb70c8a15f40ea8121025629c42348ab7086131ce2e0866c98e31814145828d0069316e26881c318b531be268850f0a2e14740e74c6d89a214740cf8940834b069415a4c3f886a10dc1d880db12b52a5e54b836a984b035c21e4b2f89a21474288483181fe20c2580c3b10869274612a81ce80c712cc03146098ce230e21bfc37f0c12111c44a44cb8be2132a320c0c70263190409847f185220a3c58d46338d5a15544e8460797520c521bfc6070c1205ae0b584b309620dfc331865f0a1a20f430180688a1b12cc258850d039a18cc301828f18c2145a319c1cd05b230fc21986328a1b0a4400581cd16190dfe0b584b109660dfc071829100160d64612437f82d612c4259850d0cd20d6458087f106fe01a2286c16b0966172c5978b01163505ae286816b18d914360088c550a1a0d641ad8c448a1b3154148866d0a1a2c320b5c16b0cda08ec4f48c61087905ae1ac835b0cc22c046228c6f00e2136c0b582cf0a2d31be3f88c4298db19ac333835b04760e7421d4c6b862e1a04634c6f30601319e147806c98cb10bc3f2802282d705ac0074b918b722e42631c0b315e531861d7803498bf1554601423b81ca08ea61fcbd905b22c3411d8c3f0f2600c25ecc35b17b13176170802101e5181e3038b80920f13444834c5b8a3a144a62cc2cd0871315e12585e898ab038c21e4c538b8a170c4ad4c518b7616f44ad4c4f8bd6178c1138274989b1b2c34e4c4b896603945e94c498796080a623c28905b62b72570c26b15c131161d783b1001600d2580c1cb09ba00342e48b009887145403485050879018e258806298830734552843c83df0c443b2871512fa257a0f6c1ef03da088c0da4c3f89ba136c0184ac7958e033c02881ae8fa31dd4367c97d15c90b460e6835905a108ee2e485cb12b505ae1d6816a841719f4333416b965e10f209bc16b0476082c09b43b5830605f40f542358b5e0ed2109c42d085604ac1f5805683a70c8411a8367052e08440e98137837a1b3c0cc411b8642187438b87890f2e06441b489371402084c09b811b0fa130f61b3899b052d30ee1718618987327dc2c686470c8a124450f4c3786b22b6261ac57f0a3625ec2888b2103021542619c6490c8a16362c68a1e82e30ce40b8420184020032618c5cb0cd130be1dd892494d70ab453582b283730a140dc87b097e71e5438484f292bf188c4af4037806e2fca5fbc03717ed1ee601b87b8943f00dc50f47f1806e1fc20eac03703a9290601b8a40957300dc55c49d3806e274a4acc03712b12ede01b8bb68dbb00dc36e4aa5806e2a92568c03715a12d9e01b8b66801b00dc006400b806e002a007c037001d2cbe01b8b2e959f00dc5674597806e165a2bcc0370af12ad601b8ab48ed700dc3b549f7806e27da2c7c0370b1d249e01b8926927f00dc49f4943806e250a01cc037007100ee01b803a873b00dc1ce4057806e015a2c1c0370b05145601b80630016003c00680350a2930b601b848b090e015a615c0c9185304a42164c05898a3012613c5f50ef1180601b800f0c013096334884505b1307647c8345116105c630481710c1d3066116822b0569304e5d48c0c981700dc2c1854a909300dc16a8513109214425ffcadf0ba52fee235896108c62f9e09180a087ef0fdc3b24bcf8136039a5d2c257039d25361488011129a0b7c04d878096e3121c2344b5196a223fc31088e096a3187431388de8407153c2a4825304052d0e2a48b430a991ac635886ba968713845a0c25104052c8e31788da96430ffc1be83cc963f148c2884b0d81c60b6256dc19f16452b662e5866c8143052c0504ab38aae2222556c51d00012aa628c851092e3126c49c46cf8d9e1b22191c32304d20d9a0b8c77d0d2a1dcc2c287750e1225f431183110506262460683d512e20c0417f83d9022e155c34c823502e22f3a070c0e100d92a6e075893a87ef2ea44c443dd87ee0f72161c34f05060b0a10dc21b04e92a5e0ad8652951f17c42f7890e951b16e449a4a83950e272c6064a7b839a144252dcc0d14a3272c3e64a4b898a2c3251dc28310f928961f083ce94372a0c31a4a1982a20d72501c46b08c6048c086449980a21262050c0a10219270e01b866b1092199a4d1c87f10fa21344c1c3390ec9256e01b800b0fe1171e25885c70ccd1cfe01b800d001e002c39f490b8aa615243f6484982a20e72422c25700c5))) (q (q (ReplayFast.packedGroup 6 0x1fc43024019821a146400c8cd5021a01bc39e851d14e11cce39988fc94e332dc0008bfd0ff91cf665b8b8519b6126c41087970f321ddc545860f11de230c5cb88fa88cf0f7c65b8c990e7a0ca4000860f0ee6258c56b849b08ce331c1458cac8e7b32dc477887711f623f447a88b31142168c5438b5f14dd1cce42387d711f21cf447f406f8e66006466a810d09e203e403780e314e200c2037c06f15a232bc64a82d886530ca447e4b058012222a559c00911111cfe559888a80df27a40e6806f05220b62399c0190e65052e0a5843c8e6701d455b8b268033043428c8cd5021a13dc278873f0e662bf4582851d15fa0062535c7db1409006665b8001003229aa09cc3c902711cce66a810d09e214745508732960b0f7c5938cb88e7f1cfc08684f106622bf4302801985160a3458280188e7b22dc0b888a4803301bc00c47338c0a0a3c148873306fe1cf2399cb39051e0a4400487328e7f043455083308c030bfc11cc13d020907ee42a886d16d222a2035c305060208f40fd402f8c46333a00cc601001a1cfc0358239002e0064017817099ab335407c84ab18e5335607c8cd481e30bc40784cb987be32e41d1800c99b70f7c2314cd991620ce444f4b7196e2225a376c6ed10e1334e14188a098cf026c0184b71867222a234fc89b113a228434f889e87471524129854e8743246444d410d821a334a199c29118cd043657e84d906660dcc1cf8cc10a922dc402985c5029e0432199c4d915fa0e841d1833300aa153c59382010405335e486868099ab12ac3368c7f08c5334e6508cd3007926c665b89b099a7326c63a8cc5085931fe2018ab6936331fc4d84cd186fe2762667c3170609042e27082010a9501b6084810b00da015a666c463198a11a2036c3b900d9331e04e82b2947709fc51d4cc5829e02724d8c8e711de23ec450855b0a8e26c457c4c7f98fe183c6638775132e3312663c34f114533161a78cc4961f23ac47988ff161e24345244cc5913622745948af899830dcc1cf83e908c532f619f88ae821b002c0864b03997e18e45248ac4955b22d44478bc510c11d2621a874908710b1647388ef098a0b123a4c4a912b5199663d8cc086cb12ac21a423f82a2256a07cc0f9197a13c411f8c8f0cca146c1b24665802a074c3a48155001d0d96332823f197a13c464780f9004e10a45818365160a2ab2581cc8f153e147457e8cc5001632d43004665847e32f427880f90cca2c0a379c62319861bcc502466588be19942a44c71940a2232582c60510120a340364b03847e32f42788c8f01f218140e98027185a10dc0a880a3160600c20e9c0130796074a11fccbd18e20ddc58284f1047d31c665e8519199a03e46638489185a2c140aa84f709e212a40338caf04b209441258517045e31c41984ccd89562c12665c28b19930a3458d4b0581f22c14009837903a52d0e502888b15022222096c12d025e0aca582ccbd160a0d7c278843705961812582c0f9198e32f42788b4319922c1407c8489197a146c33e835d04b2199a664c51919792d0e1ac8b42998f009c07c4b43968632543024cc5974e3312581c1ff001a13845814cc582a205340368291014d1bce37982fe99870c5c188887e997f26244564cbd997a055407c83e90d6612a4033843912b609643598cbe998331f463c86350f121e0c3498963161e19642f8837f05893146359843918a232fe600851698af096462b4cbd81f20fa43598434997719e44ce4ca187d20e7a64ac28f052201c25a1cb05156e002c0e9c1d308d52c1603a814d156e11aa162c8e711f6243c47a423f82aa328412a82590a2d074e091814d021903e611f8cbb073203e464a82c509e2323c582874900161cd428d800b03a52c166478363160a00c45a14cbb858a08fc2788c8f01f232ec0aa8749001e32e265dc2c5047e13c407c8c09197110ee018843a960b2c140054cb987be32e413b423f99760b1464a8c9b197a004c0058409047d32f607c82c5192a0dcc234810d00a601446008202968700d44b0423f847e2d0c1cf4cbb858a13646474b4380aa2d0a65cc05504052cd612c8b351685074e223873c82e705cc0e94c9791de23ec47a8c9711192ab665b8aac972f23d42ab8b96996f0dfc64988fc995f17340344bb9977222421efc3df06f209da635c8ef11ea223413f855718d5322e1bb8434945b23fc47d887906fe20923e0c88d04fe0c02162c7c10a3632bc07c87c119160d8c12a825906be13c416287fd01ba0b541488a2c858b0d7c27882c50c0932d61bf8000995f12ac6574c8b80ea2adc6454cb384fe0c2c1804a2d945a01ba658c07706b932be3e084f101f232b6302846508c6029455b837900e132ae2f8860b09d2226a654c289056132962548c4512b610e23e0c7c1192a3292653ca771115329663a809d0859328e17382ae993b0f940664c9b86e6118a646c52315d531fe63d8c8d161e19643cb87770c1e31fa3e0cc9b029a1f0264dcc9b066632742334ca18952003a64fc8eb11aa23cc46388ff11f213141c84c9d82aa12a4007803c990f18a431688f2813b02746434c9b80e60ccc3e084689933188c31688f0992309fc6354c898fda18da587cb0f11fd1f0601e83a500261f0219ac05300aa0cd2642c8eb112223e445b8b0f121a245a07cc0f919123254006825104b2324426b854b1909) (ReplayFast.packedGroup 6 0x2ece2be8bb2998f229c4408bc710a50f7e269857d09f60f7c27e44f189a615f427884fc997f22bc62f88a6896f218c44884b7116d32f6221885c87fb0ff42f6492193122ea44904cb9886e134c2ba860509fa028c0be80f887a70f4c46a4cb587d213ea30dc2ed0c3532c611185ec8dc31b843b443df87be0e8e1d180870a9d3276420866c9937214419c884e94470a0c511461585be1852648c78f0d2a260a5b8c8a916e21d92645c28311261d944274a238236294c51147a98f52046a644c8870aaa2222640cc81119d32165af8bc68b1b16343244c7991a623fc43088b5111e097c25b4c7787da167a402c4d710090e861d088ea98d7048c551404985160122634cc670f012ffe5ff86348e63002c3984c5182f200ca624c78915d9307600980e697cf118c5f3846a8eab1d543af4c198506188c1888c0d067231a2603c593034214025f4c1ab0a012e5e454887f14b221425adc403079d210603a8cb08243048402b46659082225a1ebc3d70cc92c5e458830b1115087610e892288ff0f2c604847f0b6d2c461e482208f5b0f243d64b0f997e2bfe31a86390aca0c444584ae199362a3a550c62319212a7e1f684628877188c21d409d88ca10c40a6809c951f119404e843088bf0f241d2845f123d0e962bc83a4800b0c44311897d0e12303417f855300091cc6006800f0e6129fe61088f094970d643344a2199322c0c6418c210ab6303451088a8948b12ac3334a2d81ae00c24d8cccd0861247660c8c2c824f049409382ae921b21444c48860905b19242f0864a848f091c2f4482189da2594348472184fe1c823dcc28f15fd15c6416890d0ae101c603883ce845f13841d2822f001916de00a84df189108be2db810a8337066c0ff822e8e93137c1e582208e67112c409469f80fa01fc1b54689943e192a220c441105519961ec84e88b6b087460344f189e206ac493894e89e308a42be84d30346287c1e282028933227c4338b5b112512163ac879889071214241869888ff11ac0918a4088cf0c44570445f824611aa21dc31704fe0bfa1e3cccf11f90dee1bd891c874b0f242da854886f70f1c0384365878e003a194c0550931033e220847e8033033c645801885ef22cc190888c859b2c5c59e40f1804203c2163c411117106be22388be81f300d421d40cf835e03e406783e9053f146c1d241af819e122407c84ad095606bc22f849b07d211b41c2829f0d660e7c60087490872004c30283a30a4619e463d8617058e039c1758b0f145a2914663860b113e2a3c451429f8a3603e20d7c51f01f312ac06780f9053e06bc1f483a50a3a0b341948000859b19ec3dc42c584a6093c28b40f9835e03e4067849b08da0e1414f84ab18f60b3463b844105890b3663d8329170a14740008aa110421e5c3ca877712fa183c47d88ef14fe23d214fc0cf07d206bc28c83a4835f03e400c8377019e126c2368385073212240d7836508722e1433287fd069e037434f41af819e122400c839901f20dec1bb80150026126c1f4838506ca12b40d78a9f13622e120d7c29f087218141668c50821b27cc3c440f980320dec067845f07462ed2067c01900260de42338c8b09561ccc24d801906f20dec09c80f906ee00540098bb51622146c1c283a500a604342918c99193e292c02a805318fa06bc19a80cf09e228b400081cd0be2145c2d0865b197a1a243a587510eaa1e2c2a082f71911292e63e8a4b11ed2c461bc8013162113c663e8b9709e12ed625484ad001d1d262568748962311a4666834d16212e6e5da88d2969711f444b4a4b91e223144698cd711d128b663e87970f2a1a4c4be89d911d228b447249d993b22be44444a2d91c6221c57788ac93b32be45cd88728e67147c07cc01901f2322a344cb4b1496097a07cc01906f2004c07c846788d22c9c5f4864a86530dfc5e840f9895600641bc846906f604e407e8b2701f20ca42338385093631e464c837b06ee14b439984a9001e071428b85a10d120dfc65b88b3188e31aa344c38513b21a22399cc99183a1cca233c01906f22c9c1bd846900262c4402883770a4219dc65c80770b7a3274642432980260de42348c99164e2fa407e837b09ee0e6428c851d0652119c5508cb5145a22cc635c33f18d5336e2aa8cd7898a168c6014cd5910606544364c858bd2092428b468991de239c47a85550d1130766238c848d1323bc47388f50d122be2522c659195a291460e4ccf91420d144594cc7915a271c44d4cb9801e09d4657c3fb081217a2656c8af138e227209ccb2702720e8c0074cab82be08da654c89d068a22ba64ac1c90019307660e889e95df0c845774c71915a156c4574c2188fa23325cbcb970c1632ac4518cd710f92e5e4108ab30f2e1a4c57c8009110d13c647588ff11f221ec27888909673333463a8ab7007b01d404e40198032146c1b9839f007a0fa4568cccd085913c62b28c2082ff0a2416f8ca90c0a05fc3c040cf85660ab417580ce821b11a45938aa2803300640868489004d043600c810d09e2146428e8b3915a223d447e887711f611b4459833f16d231c4303888c95a32ce4086801909e20dfc28e846d15a22da66658604967303e41b2850715c52946528898895a3183c3ba897d145a2b163118a71998618e239ec6390c6a2b142ab898911610066086851919aa006433d864480df)) (q (ReplayFast.packedGroup 6 0x1ad61ff837d1449174e2ab8a768a0f2b34325406d9812118c23283c5021215e4036430583562e8211cc2390609117e2ff830086f727bc2f341d38256052a0d0c4d7034213f20a5c1d500ae192c11484fc8217166435a409d8956042c63981d30296027428c8cb8813b042c0a584d908be12ac63981d30b82330404e848b0af2323c41e8151086d027604e8c728297042c255814b1a6e31cc26c891f08ca02740a68d2f1a29052e08584ab18e6074c6608d38821712ac08584d1029616e428c8ae313b634cc68a414b821612ac1bd814b0912141c6878be7086d141e1bd84ab0a0d0f3e3aa85d282971344302846308ca31fc5ad80a5151e31840a5437b821612ac69a8ae309a21814255846308ca34b404e814d014a20f4697837a821712ac08585b915c60f3c0398d330a422baa1e7c4ab021616e41e7848700e2291426d820a80e312ac03b83b1193a31540384a4595c6019c24584ab0a2e0ebc5128aa30c090f3e08585b915c612ac23183730139042e08584ab0b9210d41d7820b879e10da085ca4509562c042558d33021620f410584891a5929162558ae1148a141e2838434948b1224085867d14892b86255846308ca0dcc692850702962b82692c4ab1a4934e6639809d1a6f170469ac6670216122433e4d0f89a2344455b84fb19da343a699c0751a2d2d6e00a817d16b60f8c2804d2f89ea0062696c46300ee01cc55b8a8e95d701d40a6835b144a11ac00a84db06fa2baa105c5cb0415349604e866c9a431e445424ca7914e2254542886a93e7289c44049c389b634821bdcd1109ba0dea4b2c8ef11ce156c47d4481838a2cba165c77f12ca1ab2085c4ab086e10d41d883af138619bc33983cf09b217044948c7304f6332c0518b1b066e0d8416580671a2a042c09280e7163e146c3088ae10aa6008407d846d0152120469688f68903329c2408b4910d21f5443f448193e6120469788650822001469243cf97ce0f3c5128053014134c60af83689a5f225424088809a2f19b40a68a2508d60df43fc4c8d80e619b40a68a2508d6005426d837d191932762e48c9c890309f4190848086cb0a3c4dc407194060d9468b80709a5b22d443c88e9111e09ac614c195061609fc61e463d86423432240c4810c7904960b28125185127ce44a887d1136219c208856513e61d8c3a74d2b8026005414988009a5302f4217491d97fa0324175891d05d6240c00c86188a9b28ec3c4878f0d4e1a5469489a281130dcc2a6837301121542694c321052d145628f85148e8b17143a247ad8b861eb256ec94116ea06b402a82769093071c171884915b90a7e14f8018958f2b1c3c04d278b8a154228ac5b90a2934963b0874e824f049c0b24c5f898a317a691cadf0e9d07ee0fd88ce9a4317241d6850e9427294c5094a6793c6003232ac61d14ce195268fc4050812143a14fc3eb053d093612682490a2134764758711118d094e12782530a21344e68988ce9a3723042d188be9a331af44754d1788060ffc51e4d15908a019c1ce8510954f09642e644858b4618942aa84c50a7e12145534033806600d428940f989b6137407c4d138b46233265fc8ad115e131465f4c03912e225444e889b098a300a422c513108a143a688c40307fe143a203c511080e144a687cd0f09f60f8c02b4d0f89fe08ac27d4d0d84fa33c214ec0b30539342e02980510b3d24963e387ff106e2492684c7c30ff620cc492459b87da166a683c88f114609f44478a5910c133ce06e82e519e62db2682c52b103917b62f685e3049a09d2681c0d7087134062ad888892b703944ad4aed8c722bb453f855b190533fe4be816299fb33f445c844310a533f621f844910a912de59e84b711a928962358a2508c933ee45f844910b52ede25484ad001a2eda67cc555148d32fe4588cbf115933de644888a924f226c44e8555113d140e0d38502891f123c49381d519eb069c27e4cf380ce0b52678c4810c7133be5d4876e99db014c028859a99d701440d5894299d3140400c84fc99cf09942ea4ce5865231da671c6230c5223fa59dc62905062cea2c6c58d0e392f062698bc099c323ac2be88f28c3714ac30d4cdf93fe216266ec5eb07cf0f9c2f2475d8016003c3ae47358016003c00687348ebb00343ae4b458d220a640c78b4499af134c2ba8c8e999f0c2c13f89ff0efe212a652c013002a0a4a057c6990cfe02bc14c4a238c16288a5fac3d517e9281e2aa8a068de70a543794bb7895a3292286c3590a1925ce1bf897282730f2c09c4213806e084a586c29116192d9e5db8b66993f170452284d917be269c33384b300ce145c03482510aa2323c1f18b2082c7182c0b14a23868a288a5fac62317e930d626e8c34940f189450344678c46119a379c27f0de531b663d8c9e8e7b188c39e4aef8c462c0a53ac62914e9187e30f8aee8f0b0dfc3c2450d8b961432102c4dd0409310e1bf8008907b256c6214825896220f22b8c295104912be30f857088bf12bc22f4b3988522ce262ec01518d925ce313897281eb317407a4bfb89562fea53bc27f14ed24ae1bf892a8273137c09c402f84fe00ba0e9c1d3181126fe31189be842708b41094a3d89ba28f256dc4d715b5255e3058956954b0734552460f86fe183a603c4d7180d2fae244842a8b1313442c4437986f22faa01bc22d006d333603e807f06d9) (ReplayFast.packedGroup 6 0x248446a40058a3e0b342fd8a6519c629c423e8b4b142622a446a82830e2a0c444be8aed09b216c40024a718a3e29945cd4a3f8886234a509c47d16e22152507c8930622228a4f0cb291145267e58a88fe92db235c46f855b11b1185644c8345115517ee4cf85fb03462e7428f84d112860a2c09685df0fa6032c21645fb92da17ec1d7897a8bf718544b685df0bf518564b6851f0c2a28fc3b349c7849a27824bac07704e925b628f84d10f0e00ca31dc3110c750fde45b8863167a0fda161c60b10321e5c52982c28ed7224c45288a31242213a2fdc4d10a3e13ec2de85bb141e0ddc0078513039e1dac072815513150dee126837a8a0709f41858be684bf271c1a28a130f2d094630e825f093610dc0698503158a11b42168bd7015209442fd8569893e2262128cbd912ea0942281c78915f61e3a12fc61d04be02a4216846d14e216dc3c7860b0d2a2d3a011c023002710b421783e9073e004c1bb8b3301ce054c21a40238a06126c21a843701363194011837700a60e7a281c09f015228ec12f88b710c6224459e88ff06422dfc3b2425f947618a412f87170bf61a9c43e8b831125097e3148b4f0c162b5c3cb86a704a2097c55642519476268c18b8298813f15a454f866f0a46186440e896705c6094428184910912027c26c84db09ba300421780a918ce10dc24d8a3b13ca321c4b68a8d0f2e1a9c589884d17062142589c449198d027e3028b131a3e12d40a98439075e0e7c217809f18c92c4e21a8437075e028c1cf8c6492db18a456a85fb8e26258c38b8a530c162b5c285c5fb12ad140e1288523103a2a7c337861905c600ec4b38569085610b41b98b2b0a0617341bb83b1073e014c02a802312da027c25a8073036a07ac285860495f7294c34a8bd8951b2c4c656860b113e224c2d189ec8b9b10e421a81531519140e0f28503073e300457d450380a60154011801103650946291881d153e19bc30c82e30076259c2b4850309a20e6c1cc85cd085a094421b8439080a2cbc0d3819f00ae2fee0608b1a965f0e642688bb309fa1ca40ea85931656030453684b516360ed403981b48b9b2b3c31f8cf484a3319c5e7819f04a2070c0398bb30b9a2cba281c523153e10ac567863f0a052f9e5bf8a0c97b3255c5a7c87d109e2f1c4494b4d88da10aa595c26109122d3254fc5230c252a365e780e7085a004c50cc491073d15a629586750c25159e2b385689407165c4e1c1a100ad26960ca8565132124d613788df08de234a3d4c3210f510e8668c83a08f5b180c1c140bb81762c6a1f6c3ed092903ee06582eb185603ea3bbc38d096f0bb417182e9096d1ad64fb85df0c9516de56b89cb1589167e190826b16b20d9a2cdc321068a2aac08d878f0d4e294c34a829716561ec228aca53023512ae215837315a10f3e340888486531a0443e41838306180c20385110b8a1514593800c847729dc446421d843a16da0a6c797015f1ddc30740a18eea183a04ec51d141d01c60d3894280d30c2c5a780ae802f12ac0508a0300e231cc00b809d00d208ea00bca03095601c46398a8d002e02840a6823b943210da0a6c4d900d20f2457e8a9f0f5901c62558a03151a005c038851b09a2343c302846308d60534635420b91a6225c467886d062229bc5d4863a813b0274268851b1386101c64e8941179631420a6c09d1406005c038851b1a1e1344255846308d60ca42cd8109196a015a038ca03095601c40a685150476005c04e8a03095601c428a85b918fa16842cf846d08ca2c9c07e83b704160f3a2cfc09d140612ac03885150b72005c63e85a11932167c10580fd0d6a10d241ec523147d082e1058cbe902b0ce415c420b98fa31fc63e820b183224d4478459f91a6233c1638bfe8a2b19b41ad8075191a345a038c0a10956205428a866100e220f228aca03013a028425589a50cce14542d0859e902b280c04e80a1095619ac33686730b4217242cf4017940612ac3378a630cd617040a68016879f233446788cb058e18b41e78814802f2f6404e8a030956298c2e085a10cde269437b80a100162f9c00b4bd9940612ac53185c10cde19ac0a6893e8b17312c5ec43c38b16179a038c075076201c41e18bfa97eb134428c850e92c3070c5c8475d8eba24420b5c2b702d505360a8814d0d6a258211dc23b189625844f48b0d18c1120e0828c0e87ab0f542418bf4957f06040e74a979152220c5e2885480d331cc2e084d906b601a249ac8c518be23a2493c119152d1d7608c8abe8e73071c597473586722272398cc55115d167e005801684a313740e184068417249c60140178eba003c00687350e621ce462f8016814312ac04e8a0315b2172c128893514c6082c26c8a8f191e154428d8ce507c6167c21b846500a2028263fc8f71832227a501ca03013a2f42554c4d11551280e04e80ce841701cc03b84ab15b2172c12a8a03041531564538711115930264a181a700ad2afe34f8947157e1a12186c30d0d09280e00984db0a2e0df45014be78a3613444224ba189b2148c3a24b5b88fa29c2580c5550e2209ac192c325144d2bae35688ac95c7226c43e82cb10cd2b8616f828905a10b1e16388ce821719240858644951f01cc03b8c7309b23452522c12501e51ad635a846a82ef206c0bb88168d67019c3598516944b239442c86ed0ede22b248fc09f1635))))) (q (q (q (ReplayFast.packedGroup 6 0x30c452f808518aa0b1c1d0cb6d119d0b1e1d08731058d0e86166874b132e258c3b083a10aaa3124627860b1615312645b887b1452231a398c2cd1a3a1cc46278c490b46182c3888c4a98ab2ce44668c51887e22fa163cac5058d313e44d8897113e336c44a4c4b929e21c2624c8a7117a22fc44a886b0c16281a53ac2e307190b1e46788d5058e225c6898a748ccb182c3324c3389b6137458d4c31967233f2617c3af0ff10aae095822905560cba59cc48917d62ce4216425f8c16097a316c62d002e321a192c26b0aaa0c943564b1d81522c72615c43f1175309621f88949827065418582cd1879166e13e860b0b35303e13e83451879269648b8321134a1e22601c18b12812fde221888288470d3c2114be7978a2c2618a884a95f7188457d49c585de185a1f6c10b07da2c221efc51b054315f45ec8bb317ce0f7c30c89c5054205f448f826112012f9e269857d09f60e641ef4bd9813e14a440e8cfc851b0a241468c6113692d6e45a862316b622a25ebc3bd185d2c263238acd16112f3e4188cb2977722ec20a88b8974b235c20a88ca8b9b10d421c85cd02a62f3c2174b9b90ae110c4644b838efe266c5e340a7814e2c6a5b0cb4f11492d765dd88868ef319a40aa866681bf09fc448403181be00c2316c62d0c5e23622f2c89d115e277446c425790fa226c3bc88668493095c12485e493e709ac4f94b2790e6156c4384a138b4629d24daca130a1d1d7654589b4874f0cfc56d8b5f074d1c1619c870514a62a2c38b8a27142215643ae43a38cde327a1bcc3a31a220de2584c64516c2191a13ac2750bcd02fe05f8b1a93af134c2ba8b5c930721b44a7c7b314e62a1a39dc72b0e19144e1d7851283a714ac61d419f97520db208fc4e30a5e184c08f8ce10aea19e208fc19f09a60a5427d839b023e23fc480848904c2074c4a7411f862e188c26984fd0316067c13f82970f761a9c2368789085a18dc08f805113ae1cea08fc4d309fa13ec14a811f0359067e269898309f613f41cd83990316069c0cf805716360304216846d09261eec47f498389c614bc2a98ce111fe1a043c7869511fe07c4584886305c622944c188b69203134c27d84fd07461db4117c3790806152a08fc46d0c6212342a980190c622404270822f023e11a4302817d09fa0dca480c5530032267c63a839b03422402117c5530032004439d88eb0aca23e41178b27078a015c2d883b887171a0c1c5868487c7152c2a883e30799270e1d88d1f08691cee2158007073629044e1873a96e301d403b83629237246c5ea4b6d887e2302335c9a70cd630c45a5c4b300152d0e42684491101296613e8a588e1713444ef84fd07d62fda2e2c4730e162b9212dc00b039208042e2825a8b3310e42cc8434967b218c2d1885a908b347c4224afd89b20f8c5908afc966723ac24f88d68f8713bc3e14abd98c2145c033815515792cbe2d188f495fb1514287498592be23822dec1c70a421f622ddc5bd0b76002a1e7cc7d168611cc1e743a5930a0f2425484630246170c26c8afd04420e942c18c768fb313643ec4b2d85ba2db23e8c7d10c1d2ca60578788964b05e40e74a1b882a286a58ac0eb0aa12c4e39c8033038e241c1ce815105aa0ebc1994b0d802e2c342a58549168201545904b0d802e15fc2c08b2116821542583c291051e31824d8cc2d13612986015802d14c21f9a57dc41108e62ffa4e9c64509f60fa44e94aed86b6002a32ec29506160a5c32e8ccf19a9197666f88ca8cb719742f7865a95cf159457241e794ca049c61181e700412b6e24f87cc958f22f42aa88be958b2b9c46541b595161eca007c227036900362c1864a8017002c006800f16352ab61a2827d0f512a7e2c3871c94e310bc1f4842c938f235423e88fe81af036c06b8a67006103e62878c2501f10f9e4e3824d0b7a0f9a2ccc43302a62112004c60b00110fb62cc83ec8137072c04d400592960b7c002493385d603ec0648144824f0bac144893316da051c0934a5198262cb251fc4d112f6284e5d285128067241c1d781c70a3a13442038739161a00cc14789e915b6256a4fac2e3161100de1cc8431006e1402486c82f002e211a408c621114a005c44c47c9885a10bc1cd84968ed7057c08a836c8ecf03ec48e890317fa0fa424b4675932231222c6c97b075e134428d87d302f2079456e43e5989e3374066805504e900d601a83e5158220421f2c03512960bac28f8ac910c500d64a582df0c3a0bac2c683e50bf6147c31a8aef0aa60f0426c85b1006a0df42a4458d8c9e0b3430e878f12fa1a54645858d02c6213a2c6c64f059a18743b2816311250c3e0fb82fe861b0c3c18643e58a3e26dc1f2448d964a23fa04dc78101362b1a1f2c51f12ce147c564846d091a252c17583e515290fde4b189dc87cb11b41fb84730a3e12342fd8767085a10ac0618385163613744f18bed06e60e7c4ed805507ca299c13a85e70b4216c4593889911ae25b458c8af90d26238430a860b160d123633a8c3287ef001423680170ce6163449a400594be0012122c24510a1050e49a8920800b147c2fd8a650ece001401a81430f1224345778a3e8287050c5cd40358a3e0f0426c88090f0e00d20a1c3f71426294c3e48623059a0c444c4876b124227d43c1860b0506255c3ef881312c61c1c528814313261232509c8a910aa) (q (ReplayFast.packedGroup 6 0x267a42ac2df129520563f685f3174a005c00281910001158e170856281af0ebc1d880d68ac7037448d8b0717a9156e2b1855b1a112016466855b1195200645f855b11791fd66808886883f216c2ad885884932aa41248b248127024c20f424386fe090a0b2c321173d03ee2c68a9881ef136409440d985be0214064802101ee03ec53480d902c90d9614483650c0a136c06147e982f206b23eec4d50185094652f8d05183e09423e2c7c901a20e842448beb04c22b442c182ab00322ecc1b9410d821a245236acccb056513ae2d583470cad06f636a81bc85f30be427584e9031e0e2a343c26b1422046449386a50ace1d3a1a5c7c500ad0c3e14186870d061aa41a5830e8f8b0684051478782a6314a05ec0bd014d1a5e33786688ccb104447b406984fe01a22dbc6230b6d0b0e15b82c28c7718c451044238c162ab21d5c60b142d0d6e3058b3a85a7332c63442d18c16108a145c6230c75062613f8814820f0a2c0c44005983e0012073c2891659038e2e08a4e8187030c58d40bd820e2c6a05cc0e31635029605c8b1a814702f458d408b814a2c6a03ac0a31635018e0458b1a80230044073404985120124168806280930a24024807505a6039461b800a80eb0d6c03340498cca012403a80e307562c6a03ac075188119961448b2d01ba308c1ad835900c631022c0c85d161221422bfca73145515165d489a288ff020c42e446b90ce28a444a440795be289a1d2c8b502c221821a6ca2b148e229a199c0c701e5082e10588a8858b0ce40f7420b91a6188c105429391ee21744588cd903de236a0c4c1a3031107ee3c388011635060e24f8856816702cc2c084d301820f2c23f83af176a0b1469340c189a618144028cc8816707ec26980b30b021f740948c2d1482146c3028183052603041a641fb802e134c05985810fba04a465b80010b0202cc616857f0afa2fc40fd818314d907ee2c080b30fba30b4520815796360304216412997962e9c58d40b3802e15f46718553019e0e9405988fb111a234442f831704fe318a059c3a5002e15f463c8553002e0e9405981290d0226344414129874a04a44ea885482532fdc3c786950aea04a41d28317088607ea059c8d510c602cc44841298aa615f400b83a509a6160428d840719c629045d0800b0212317430284ad04f611fc235846512822c6c199854508da04a40c580a3163e055c0db83370cca23fc46988a31a0e182c4bb46658c6a1e2435386970cca23544318a591121199631a878914a6199415d469790fa213c34b889687a719e44a840b3816629da1d2c0cf17a20e942c084d30a360f4c2038d150016094c1268d2704b60f2c56e44078792170c58a8406874b033c3e283a511a11f161d287c48fbb0f2c1cc89b0823f047c44847cb98b631ba3e4c0c7069919ae0108932872b0dcc1ca8bed0a91145628a8bee839b09f40e644ed8c92124c55c432d865a1fd21d0c0d109120984063800c839b06542764083839a005c46d80830a36148c472887500420e8447b8621116211cc57f87890d4e2db43bf88cf1266222a1d0c0830a4621d428d88e503ce073400b88db11820a3c44f883b10061f2c33789cf193e18143358a3b1646222c4768ca5066e2c5c4588195098a1dfc410894513f61bd41c2838f0712233c2af87071a522c6c65981691061020e0e68a39103a2994445828f113e09f447b81cd002e236c31088b108e60c8437e818b1a1a02a4041887500420654472829109fa13fc4a083eb138610b43e4812919da03cc49485c10fd228b2041c28f113e2994445827d039a005c46d84d909a20214309862d11ca21d4458866f032a23dc2398082839b07344d6802112660e8237ec9af052d073647c81cd010a2c12276c11b06421be21d9c2a101a1099e500826715590e760e68b04852300541d78a3e8107020c50041cd86fe23d447c860b113e0734147c2e5171224241d8829102aa0a3c3018cf285231f7459c428f92120ec45c4815519e60e741478291157907360e68cbd119d073647c81cd0c16227c5c489aa839b23e4305889f118207341d8890912dd073647c89f10766182c44f894d167210e407288f90c16227c4f883b306fe23d4291851b129a2ce448488e510ea17d42f8800b039a12fc445819518ca0e1427687530dfa2c5c14b4b3998c210cc4f4494d98660554005825906ca2af21d9c37f11ea146c472852310ea182c44f85f50be2038c14884390a12253416a888b05ca06541d988b110ba1c545e349f191f2182c44f837f11ea186417289ab918225be224885c8e4b11cc2f7c5ef064228044d58c26874b07c41e98023074a2e84005454d813e0d7a023c7230e4a1a9433f8047094210743a6435f8cf2184a171c35f02ad008e0c8838d05c626b4042801700450f4e06d8bda8323021400b89ad03660b3406883d304ba31e4510878f0d2a268c0c8824487a700ec1e98017135a06cc51d852301a207ac0c58c7914421e242a686a7172d0f4e00b89ad03660b3451d80d1036e0f4c63c8a210f121e3c5298695169e182c15d41b38a460b8c1b2803b12de27c411181b28e97180c146c28b05191cc600b8776858f1e443d941e79866141468140d1858e2ce461882e5010a037448481e70c320084068850517950b1e6188b39010a0b1c28d84d114da2994652894102fa2b72163c0171672) (ReplayFast.packedGroup 6 0x2c6439a859e85cb29bc5d4828a8597280430f8b1882bb0574088429b990a2b6a0aec64f021605741af42318db20e020f3c4db09ba030a0aec15d0c9e08c459e415d81a2079c327810b093e2ec42d485ab0b4616843168619010a0b941758873113a2ee4165827d0d7a270452a410b82160a6c085815d0c1622741478cfa82bb042c291815d004233ec4998ab28597065413588370f8e1ffc2f2889d19521e643ce8c0f15161a5418e86868537346c2d1844908fd08c62248d1a83cf236c2d188d882bb042c68981e702ba22fc222885a82bb042c68985a302b9079e08580830b4631420aec0831979042e265815d06ca19bc291851b0216230445f886b117a229c1658881139e05a40f3410b82ba0d9433784cb021605a428d89cf03cf173467e4169875e14145b4410b82ba16841b2869714c6063412a82310cde12c429180210a36132c24d877901a218b451d810b08da1dbc41c8acf0922185c10382ef03ce145c35983af086610bc2ca80a902d20e3c14d87ab111221944428c8910361f8c43f85a504d610443a787410ec2057c0ad872d17ae1aa41b8845685370574337810b10722b3c10385a10d2e0cdc068862d0dda0c2c5bf831506ce21bc2e8829a8ddb22b445588af0aaa0a6a1c7c89d15c6224a14dc6ed05361bec37a875115161b7c38387c313b205dc1c4838f0ee21f845e788688ee31ab451488ae8ddb22b4376830b144e1e443b8429b85320a6c185819510d120e633780d107d91dbe04189c48b2b049405180f2899716841b2815d0cde298c525818c88d7236445d886f11ae22ac58088c887230c2c61e436591e623e428d8d19118e148c21f88d5118e21ec1b28891064a22da1b2c8c7004224cc5c7415d8a3605741b2839102ba005c28d8d1911e2148c45f8595003231f4235846d08563082235c8ed002e11ac2248b3c88d718b421f88cd0c6a1e24349801711e621cc48e888909962aca1c8c5a30221057628d8c7d0a46057447688f111c622fc43988d9107222ba0aec51b18fa148c316811102ba101c43c886f10d621c4434886508e62b942628391121e1e2c436838515161124425828f085e11ac054863c880f101c469876f0fea11cc46b83251109234e45584731169101e20388ad116a21fc2628af4880f09ac203876f91d22314192888e880f1fd42038a8082bb146c29185a7004218b40ae887910d621c4262839110da24cc224884a82bb31f4010862d02ba231421f88d312662a520aec02102ba09bc2398933097722ec0c9c44910ad0576010815d114e10fc4548933089221420aec26b0976246c22487ef11761edc45e8ae70f121e2c3c7869315161a54602874f155e1dbc0ae818b03260c243298a2f068611aa48dc85910ae214c41ccae70ed7104469144bb84d6008449988390f121e2c3c1878f0d262a2c38f86950f86289c45d88bd177630140c9826b144e1fbc3a784bb051e11642358a110ed6194a381c4a109810d9638180d10b2a006421583648e07005c47c88c71a3223cc262802310f6034447f862d08da0d943818195177224745c74365802e0344636417f86ca05fa148c51b05211eb628d8a9080db148c26c8ba10b62276c5db806d00150a7e26c860519960a341e583af053e1eb22e9c5b10a950446088847e856b22bc45885d310fd0ac601b81ab12b210bc1578399199500de1588037056923963058893051e21d6368885090bb2dd427f84fb02f2177c54c48559332252201bc603006e332a32fcacf0656197a3eec4d70fb9197e2498acf03aa06ac32f82b30c06332c412c3990a01197e56781ab092607542148501180e1f722c8c867112a1ecc449405f80aa164402f458d92a225e426884370966063432f8a9914da16340e4891f148907ae28d85890666280c05141a7834e07aa40ac8ff116e23ac47c89a510f520165d48a6e8f4711e434e423f84b208fa3d0c5651819181e303861e873b193c1ce441f8f46252c3d0841e90030e145a647a19296224c3d1884f0fce1ebc40f889d1136173c316806903a20ba443e832102c212bc48a87890f1e1a4c3538695050208dc37887a105f11e8e4c7889b113a1314074806912960bb4175889310ce27ec3d147f5917a21ac453810d11011fb65168a4c8c370d2457b444387d23002168c2dd146d06464d08638831b12c45a540698c6206444b2862d031a27843f68069133e31c4168896d08e627743ca897d140200d43fa42d18fda18c40c889650a3e063416886190046107e01a82ee85a318c40c889650fda01a44cf818d13c2182c28f80850c320bac00040698fda18c40c889650a3e005c339896d00d21fd44e6841f0c6206344f082c518e10ade15b850d10490b3e51e80b9059e136c28b418d8c6206344b28191888e20020c6c7ed10aa1fd4034cc710c620644593831704fe1fb4316844312da11cc4af86fd0f121e0c00e8217032a0634353871f11c61fec41985610c360b44402881500d20efc22b8ac916650b4630d87ed15920b4230dc51f0fd9110e0c882950fda18c400b899f0002182c4f084430a3e0b42221c80508860a3c20f42d18c62267c0c882950002182c4f0831704fe1864172841f178e248438b846d171906463f686310a56186c4cf82d112da064461d82508c3718c400b896d05a320041688449083d0b463f68631051e186c4f0867305a2))) (q (q (ReplayFast.packedGroup 6 0x188c18b816f053a18c42e7863908da1a042a98295027220a442a82950c6225f40b7829d0b9e1a042a985650c460c5c31c846d02720c9c5788709005d04e61bf8cb711ba325c07bc13901ed00be1b28117005e08f40b68b7b0dcd0d9600e897d0d02159431183170c720f641938af102ce1c2413f868d0d420ccc36286cd0dd61cbc0cc823d013205b430042e392fa188c18b863908f21a041ec81670e1209fc1718364870f1d1c21d423d8c460c5c13f8301005e08f43a3436586661cba194c8070f9e244a18ec4d30b66152a14ec01712fa188c18b8639053a05bc5c58b3085c711441b8816d005d0a764be86d682df0ca414e897d0d0201a418e870902de188c18b863908da022417185650dae235a199c217189a01d2044c6730b6619a419b843b03e602242154329863a083c4be8317130905be0b7831d841e005c0768731041e01c44cc831704fe2daa171c6d711b5083e107899912fa1ba2094c4d302510a7618b897d0d02154c4cc851b09a22de2107c04512fa18c414a8b5a82df25f4318893514090116384897d126e0cfc2a9843b03e605bc02284e300d2061e26c85d2808b05bc2e7897d15561c2419f89bf022e24dc1ec855304fe083c0b3899912a62524350818b0eb615cc297804500d105be4be8aab0e120cfc4df8117126e0f6421d827f041e059c4cc8623062e0a6400d808f0d421a6436686eb0d7e05bc14e8917156205b40c38198853b233c4ff847e830f2aac08b833f052a07441ce861f062a1d1c38980610b56258c082844f13d905be4cc897d062e09fc555846d16d5059e4cc831704fe2ba40b340af815e1c5a0b3c167105625f4361416792fa2e5203ac4e502dd01c600b807100ea03b409ac5230a9901d600b841880e3005c0768731002e03b4295813500e230b424580230b6202142bd83b909b2088458881870e92059c3a2860508c2002c03a82e2826b005c076852300e2005c0768023002e03b426c81c70a2601ba038c01700e204d44fa80ec81bf2ca431a4071802e22945c28017116e03b42688529091e23fc14e8891064209f4236831d065201c467186fd01be062c4a085df13be0ddc3fc4071985a122c0384329802e03b42948612863b005c07684d10a52123c1e9429d802e03b42688529091e20f42fd8678826b005c5c240df802e2354674818b1122037c18b81350f121a9c14e808510c50c3e144892885932d44246863911fd0ade437857111090ad6051842e84c3005427080f2843b08a409580568033134c674821d002e18140be891f04c210bc33c80190c2508be58789cb15ad07ae2698bb30afa1db427d815d845e153a05ec0e10179047e5f086da81df032415840ed93ca0a3c01089e5081a235407788ff10f622dc52f88f904d603b44998891114a09f4609811e81df22dc01089e5081a23544998891114a09f443d8321000217c407788eb032a17bc400882081df0b3431889790a36254426882910cf2270c2cc80d702ba11b421680ef03d505763188ce30642057458e819082bb338c18b8cf0826b2814448411f91d6146c08f40f38a96153c20183cc81db03b447988f911fe155c079878b151602d44638a2b11f103b620680ec81e7279447988f9081a03b447f855711aa02d4042887b118e28ac3b1869301e623ac52486ad08da2ff444840f38c5a02d447c840d01da23fc4798557010a21ec4bc82eb116e2efc44840ed91aa23e407688c70a3623ac291802110f623cc45b8325112224cc4f240ed81a223cc05a854d01da08644f240ed91f2184c0768a6513c903b630c887b116e2244177863311d6008426882911392270c0798a2d01da10b431f81a1159d03ce1cd8437096a052407983330852052a085c4ff02f22dd205ac10b016a186206dc50f076210dc33681511a2902d605a80db19f902d60ae8135002e036c08585a1185e184c05a860309a213740f280a918ce030c21b8663056e0ad416483a5111e140c45142c998fa29dc2a283ce856b0ad445a41e5885a110c21741c5994210ba05ac10b026a036c2d08c2f0a1e144405a8437096606343028aa5038a332c17740b5821616846178511036e036c088831d0b4a169c06982c903ca319c0e1830f0da202d44f382b986720a0c15c8a530e2e2aba187c81310a21e943ef8853109e212c64d828304d61c1415c41e5826a042c2d08c2f0a22057400b80db063a0444216842f08da0fa424b839f19da13f40f2830f10c22144427884b0aae0b92187c6d116ca155c188828b0f1e1a542248ca682bb042c51c813582ba279406dc31d02161684617811102ba0a3c17682eb01b6034451c8891116e231c43d832511d613444bd8511076204d4039868f0c0904d625a800b086e072451640db85d60bb40ae862d01b622441e9881481b71684176802105d60c740858c2f022218b400b8135116a21a42ab80db080d04d62d082ed00420bac18e810b185e044409a88c5111e21e419288e901b713444bd85110762163406d8c95145904d618e81110aae005c17582ed051e16943168cc306520d943d388170fc221bc435886710ca11cc208861f0de62a840c88a510f161e0c29e81f9026a040c07f89470e0e0c3c1c383da86cb155c135860706ce1e444f943298672219c194876b11290c76088815d021618b447988af002e33ec14782ed05d621cc4448a3911e2) (ReplayFast.packedGroup 6 0x20fc03d883b016a042c0f0407b826a20fc01c818b14ba17ec40d813914ba211c012862d09a201fc03d81d7036e2a642d085fb1036297c42188230642333438b87150e261a9c4be8963052e2aac2fa87568273211c52f8843041e1b6a09ac1350071042e370835080730764085884314be20ec01280391036010402e804300b600fc02c8925022e1d8c34986ad14da20ca085c0250c5a00e440d804100ba010c02d803f00b22494050882301bf0c845d58ccc8143017402d8059008600fc2a9855b09a211ea01cc025014220fc01c82b30612208c66680df0e32210c5458035022e20ea01cc0a1107e0744085803901be04e441340df814220fc0128a5f1076208c08b87690d2a1a7c06f813c826720ec52f80351085045e2e780b506a1042e01280a1107e010402e804300b600fc02c892500fe020417580c91296209c415883b016a176c3b186930e2220cc28d870a81bf0c246668822814302841598309022e208a04cc06901bd009604c84d9004a20fc0858833026620ec2ba8b9d026b062c0bb413380fe02040bb860f03161dec3ae84fc8217009441f8135108601fc040860f0ef62a2c085871b1075042e03f8025107e01ec04c8132804b04d44218025006a20ec411819b06223332012c135108601fc02e805b00b2010c01f80810082042c41d80251a1215942ee81351086206c0b38760804b042c41d8025103604d4421809909b201fc04084fd0aa600743b085dc821700940858b551065042e40d81351086042c0db815d02ce1b6a0aec19500fe01ec0ed410b81321f62012c81b09b2074402e805b00b2010c01f804103161db40858d09036200940bc822b02ba174c41d415d826a210c04c84d900fe02042b2817702ba20fa094c575030d042e0e8876d10360264094810b178220ea085c81b03a21db4094818b026a210c04c84d900fe02040bb883f0f5a042c2a9815d8a2216842ec816f0ec104a627c81d102ba005c03a89230252002440f415d89b205720bbc60f12ba078209ac1351066136404c817703a2026409a8833054220fc1bf881b03d611342b8890c82ef15f427d8bb309e20de209ac1d3107e208c09a883b00fe01f40bb819b06d6333419f830903be24320cdc09909b201fc03d87170e3226cc545819a83bf01fc03e808103be154c2ee87630ed226cc34a81e106d6062c09ec3390279077e03e80810c96191c236866f00d6127c19f84c1082e1a7a0bbc82309c6074440d811f02ed074e09a883b0132136403f807b0c1e1dec54586df03370d442fc81de826b297c41f809900fe01ec099c60f0ef61b7c0ef81b70fb102660e88133107e209c0108135013104f6517881e827310fc224882b0ece204a09ac43f089220ac499881281330744020804300b2016c02e803f0132342440d81770db626643bf88228267183c3bd86df0132074403f807b02ee077c0db8105820a24a208bc60f132a3332082cccb01db13641d78517086a1e1c21c40a1888203243994099904e146c223883e80eb01ac5c24071803a0282035c0ed00d604d43bb80ec80d701ac076852b096e1862035c0ed010a03b44d688b710c60584448806b00e210b4054807480d703b443181d3114a09f452f88ff116e0c840b0806b11e631ec2e781d10fae203c42388e1091a045c08282c903221bf4058878d0f1e0d041a1869506da0854217826d17ae0e1437786f10d4a1a1420585610d4501ae07688b714be23fc0358b51091a04cc431809902c222440e98321059a0642099c08501d9045e054810594be12345a880ed116e23fc04c889103a618f44524099983e03b2035c0ed116e01c421680a915a20f141e5806b10c6058403a89ad112101d607681d30a062292035ca5f123a1f2405183310af2015c139819a80c30df42ef837714f900760b78295053a01ac47e837f000202640e8829d02de01ac47e837f10aa00740b3870912fa188c18b827f12be1a0431c821707b21a3419986c50e5e01d4030800302da08e204cc99912fa29aa035c099188601aa04cc97d0c460c5c31c899903a21f6c035837f12fa1a0431183170c720f6442a8217003a059c384827f0d1a0ccc362872f00ea0d4c19f87eb02720184001848280eb25f431183170c722154384843b137e05b4228806080d725f40b786810c460c5c31c83d910aa085c00e802f02ce1c2413f88b3067e10ec4df816d022e1a843ad806b00ea1cbc228857100c101d603a816f005e23d44be829d0d02154c42a8631196e16ec11e88770e7216f44b2407590aa25f40b786810c460c5c31c83d90e1222cc19f821702ce00744df81170d1a1b144cc813300ea217c1408105089a2cc203ac02f10aa25f40b786810c460c5c31c83d90e1222cc19f821702ce00744df81170d1a1b1447a88070aa62cc422680750276288c11e88a10ac621da035c21709ca14dc2b9406190aa25f434082170c460c5c31c83d902ce007435086eb0d3a1b2c34686c50e1209fc0cc8a1d00d602640828061027a0e1a11ec18b032a2e74473413990aa25f434082170c460c5c31c83d9003a059c17187a280eb01d4290887680eb065428c88e6805f266418b8ab1005e11344be8623062e05bc31c807506fe2cc203ac02f0e1225f418b829d15e2188c19386390d020f640b38479003a1a84375823d08a21b3413f82950e5e20a403a402f92fa)) (q (ReplayFast.packedGroup 6 0xce42cf40f3864224d425e819f064218e4165891508da134c2a9842b085a001c302839b01e6061448f41db851e12ea0c1c4491175050e3df864f03062d4446f821f10de050c0ed88db16c617ec44282e3051e2262171c60b106a076432b82d1836e168455441db8306193c4a885cf0cf1076630581da8287087c0c188df0c9e2d444a886790a4a050c26885fb110a09b40ec82c9873201ba0a1c18310ae050c46f421f8a5220745cd85291876060c46f864f16a207644d6888483b3226430586150f7e09f467f81d883072d8c52f860d00b62f6443788bb03060f7c05a41838f66253c3af87690c16258c34a889913da2abc1478182825f1914323812f159a0cbc10f8d2b01e5077e0fb81f503bd0b1e285854685870bac077427580ee16fc13a42c1917a22b41638a8485730a2416841a585ce0692158c0c308590ab604f82ef0c310aae31f804f0b050a7619f8bc70b010a0624d849f148623720bdc3af02f500de06482e7035200da113c5ed07fa25d406641a7844e069a13dc0510786088c4a1426d89a22172133c5b91551090e06482dd056108f61ac8aec8473032c3ee8be900ad08d632f8bfc84630aac280422b93b616ec53d800a842f14340c6417182b605c210ac0b5165e23ba107c45d08b604f423a80da841b0c7c69841e1822e025a023c0df012d009601283288047008c012804683bf00940118bd683bb009401182f8839b009401181cc83b7008c012851483b3008c012826683af009418641d3804a159a0dfc02500460e2a0bac025004605d20d8c023004a108a0cdc023004a1ea20bcc02507a905de0118b4482e3008c012894682df008c012883082370094011811a82cf008c54941658046009411a415d804a05c209ec02306e104ee0128023168d04e60118652826b008c01284248267008c345411f80461a0a08bc0230cfd045601180251221042e01180250d51037e01280230d49036e012869c814300943424097804a1a62040c023004a27f203fc5a10cb501ee3e28b6080db00940118881118a1edc43588a70b362252032c55108020f8a022cccb055900b601280230e120dfc14189190a8e0d3c4ab824306ae0fd42128065012e0254375872f09e60c1c1068bbc80570bfc1838115027500a630e88108047008c40384470fdd008e06f80230f7a1fac01189cf0fc601ec3fd87e1023e15b2011c02d005200ac0118a5f0cde200c40787eb008a1fdc06884d90c0a09ec06f828f010a1f9c3f0860b07021b6415f40458fde008c3f5866f101e297c401802d005211243ef828f010a1f9c3f089dd12620e02011c07b101600ac03f88030ce600d440787eb0fc6187404087f7008a1f8453a80230fce01b4305846d0dfd0116339880f0fd601ec3fd80350fc600b401481dd008a1b6a040c61d00f61fec0168029005611cc24f8aab04be1e243f389b314ea07743f0407f8b9e01fc3f080810fee1fbc405852300f61fec2b285cf15f602d402c835e8103005c33c407f8fd601ec3fd880b0aca173c01680290cf2005c3fb8ae50f1226cc1c0407b80f60a3c06f407b92a201ec405807f0fee1f9c015866f101e1fac3138081093e097c3f1407b80fe1fdc3f380a10fc601ec407860b14c21c044be899901b61faa06fc6e50fbd036e3108a0102ca305c23684ce8183155c57d407b80f61f9c03f87f70c4202843f1802d00561fac500878914a60622050c979005a00ac2fd82eb05d2200c3ef87eb05721f82040c97905d21f842fd88030fd600b4014802b0c160d1411882c080ff1f9c016802b002e203c040807f0585020628d83b310161f9c00b880f0c161f8c530816f0e0101fe28d85a1185e17ec06080b480fb19a43338c8f031901ee00b84730fed0176311862f11bd016e46d8a5f11b901665d0852309b217040c680da8073063461f40259046016402d88430c3a009440b81bf107e148c03e8a7512ce207c40d827d068a00e4190871703221a9c236847d16d620aa02dc025102e06fc41f838d004a205c0df883f05da027c67e4059804a205c0df883f0a46211c02c8a3910850166411890d0c4211cc02c81bf107e009440b82e910362d6401c4059837e20fc012838d102d010e32f843107360e6450f86d480830b6c589403f8c4a196201cc3211999009602e805b00b2010c01f8041004a249401c827b00f6206c4118081107e18b403f8a5f10860c8406f8ccd01421c5c0c586f880ff020441f80251076208c03d881b022e01fc3b44081904601ec40d860f0efa01fe34a830b199901ee01c80250512207c03d8081107e0bac4a5883b016a208c03f807d06720d443c8836a810300e4144881f00fe01f4099882280f7208c01280390512207c409807b0102210c085883f00fe01f4099c339015e0daa085c07f01a219bc4178823108e182c1d3408180820174021805b007e0164012892500fe02040998035107602d42ab85d90216208a03dc07b02672e8c409407b826600e4301804100ba010c02d803f00b20094492807f0102173c05a882300f6175c085c0390512207c19c88130ed21a54557407b8aa615542ab88331086146c4e94039807204d441f4039804a0104021805900b6017401f807b1a1200e40c5804100ba010c02d803f00b2249403f808103c21b6c4d989970ec630144218a5f107602d42aa85d680f700e40c58025026a) (ReplayFast.packedGroup 6 0xaea02dc8bb00b6111c46e410f899a047a03ecccb03f501ee2d986710b8e01f4334402995aa01ec43e8029112501ee0ba866b025e01ec308838c805304bc03d8611071a04bc03d861112f2219c03d889b021e228c014851f113d01ee0ba807b0c31043e433812f14be226c14a889f04d619bc087402980522692097c89502ea273c43e87bd10ce224c30981871146297c36e889f0a36226c192889d09b213b4109812e830f00a44e7887d0f7a219c44986130a3e020c28d89a5113505d66128896821f0654449887d059a28ec1c8407b8c2601ec451810f002e19e40c3846d02ea0bac43e87c90b2e1ed43dd410f85da219c175887d112601ec4518029021e227c4d2889b11320c8423986390f162a2c4498867113e09ac44a8591144e02d42a9890080f701ec0ed861314be1834175887d11260bb44338a39114a226c0f582ab0442184c321830914be227c176886705d621f40ca8a39114a224c21583850bfa1c5c2fb42219472229430682eb10fa224c176886714be226c0f5864b0112124426c8605194a0e7c15a41eb913e227410a863283b7226451c88a50c4e15a4087889f05da0bac30681eb042a16443af89631519001e003842d0856028c063839b09ae052a0c3c613002e1f24216842b00f619e40ba80070b2e0e6c1a54175830e226a03dc01705da0bac52f80d107420c2451d807b0032266c12b410f94be228c6828867113200a430c8ac905d6229443e856908e6076c3c1871f0f76043c0ca889a821f062c52f88a311260c8401487af13ae22742688b9d1286154c0878a5b0be617d4579845908ae023c1df83bb02e9061e52f88a31592229430c889305d621f41908d0510ce065433a855309c6107c3ec81cd030d087e4c08acf044a03cc61c8acd043e08f4657892c843f03cc420821f0016055437b421f819a315a03ec0170aee16cc3bc807d0016137c4f58b34843714645ce85b9049105e606f817883ff023415e41f18a96086c2f441c984fa0d140b1401b803e006c21340c187de0fcc5ff406590960b144344005800a0722017c8a7018222ba002c005005e2b04041402f8b9e00bc0f88005002e016c310841508fa019428d8523013620342e084d918e6087c24d87830e3e309422b843f076e21ac48582e480cb0014017801703fe170426c8c73185e0634129806483ff20742e780b5000a005c02d8621084207fc532861904de03ee26880fa83ff00142e58039000900be110881d0442001401786730106198c33081f1002e016c310847d04c202d415b851109a220345818adf03fd0ade002802f0ce610840f886610cc6088413080b50106005c02d862104aa2c943e98a6504df01a457d87f484c31364547851113a21a3c4dc4221800a00bc339808303e2005c02d851b0a46203410f878f0d2a0c4421f8ca6843f188423e8b0e83ff064c2b288bd0f6621c204dc5230a3602d45818adf0a36026a017c00515821ef40028083193e273c4a88069016a00ba04dc06903250126570818d009208f42e481fe80930b7c1448a75131612fc024809a83ff08f40fac3b1059e10f2002c00503e31084036c28f19f90016002863107a60014035847d084218c4292843f19fa07c4532806c800b11f4002897d087e0b34035863119c622541418162800b18c42108ce30c72330c0028b0e83b721f4500889282770c6c09d41c9884233f20a9c3bf077607d40f0411382a6044a0ddc5ab03760eaa0a9c1c91529004621a843902a600420e4c085051e228c33581c880c3134442489a9120e01843f841c983920a9c47f41cd849e2afa008c011183a0b4a0e4cac1118a26f445a88f7118a19940898085039221e401088e91266223c19288f109b217041ca81cd0e9e154c071842b002e0f843f28496839b2e1c3b141c983b6146c26881cd0042270c2cc83af152a163401c8a2d0392172c54c41db918a044c16189bc839b2314294881d137900be017886508ce21fa017c02f0ec2064a0dec015075a31ba099c4d30a361704639897b13f22c842a482210aa230d45a040b3826606f200cc0b30031064e1a68a2b10d5060e0378cb6828732dc1d7890881e7124c2c7408989222b3c24481ff04c1016e07981830112236c0c9846b0286237c0c988d90112236c07988d7030621bc455805b016a18cc442855504d617543b486950cde267444c8339155e19ac42b419380b6050c1d188de828718c402e8143030621bc07988d71156022446d89a5110a19ac0c1886f01e6235c04488db04d6159442b831119de18da044c18310de03cc46b8a5f11be064c44288ab011218b44b6810c8113060c4378193110a03cc46b8a5f11be016c0ca879f0f761bd4236826f0e0e02220c9ca5f006a237a06cc56504d62eba02dc06b030621bc07988d70c1a036402d88df03b6221445581cd1706064a0edc60d01b2016c46f803511b5073645580f311ae060c43787bf1132185430581cc81b3076c44c806b16c6060c43788ab04d603cc46b80d91852221206ccc2b1192036425d41db830601ac43788ab0c160d1461588c903b62abc42b866b056d076e38b8713033f294c4b182c683270a3c42b4183810a12ea0a1cc2b119103ce45588bb01e622140a182c30325050e21f88c881e725440a1806b0cde01744a8814300d619cc46d818310ae07c4437826b03b6226433788df01e6)))) (q (q (ReplayFast.packedGroup 6 0x3600b805b00120184008800d00c90126008801300322d0c0048a3b005201840248339061632045f387170d4e1974348851b09a20a44601404980120912009c009010a33f2006c66f07d90026030800d1162002404f8523010a044c2a6801700b6016405a8cfb0aae0882004c00d00c222c4008887f003221a4004801700b6004c08987d5005e22b45a484d90266170425982131089004e00480190022003443f886900c222c451d866f1472254464f8b49049206540888753015225aa004c01900520044006887f001201aa006c013001a138c00c801112a2146c26889c30b320ebc024805b0112044c04f82ad1392001c0108429159e124c31f81a10fd90226317801900520c2c19c80111476018400e8473058a064438087150c7a1bf4379847f02b62a14191816d026e06640c486c90d72098a024c061002e0ecc33c4013801a0184008888b1102254428d801310ca022433c80490089022600c802900c20a8433780b500d6182c4a740498022146c009886500322d0c01084d1138616641d7825312a201844458029022619e423980390b1a0b94039824d145a096c39f40138022220404284b8801b006401480610022004c006809f0a460214089854d04f22132006c011110e2204030888b003200a419c8b4310ca09ac06c811301da2a14508811906120e8402d804909b218146958111018e160c0068089123d0126317801100c2222c3d580b5111233dc5ae80490f6503b600c802900c2183438b87190e26294c54589630f660b1c07640d9803200a419c80110c46330c06c40138022006451d830b01ee04140098871024e0a640548110824f006401480610c1a1bec37a86a71516258c2c28789058e1e840f581130cde327c05a88730aaa064a088c01900220794538842f15760e7a009c01900520ce40088a3b0c1a027c0898623003a058c0f5801700b611cc31e80a9010a004a082c0190052018408240f7803200a403080f7020b020c23f801302c202a428140f7803200a4185833900c2183418a87170e2a1c4c3538a53003a258c3bf8113058e0b04076c1eb074602d2036c01900520ce431780610022001423988cf1106167c436401980da05ac07b806b00c2004453a828f0032044c33c8cc312a2095c00e8715144a0a743ea8868803301841478a750022006406880b5168601ac02d849f10ea01ac030829d16be27b2068c4d9125201bc1d78c5901d90066030801101a22cac5f5801906e503de0308110818b05bc04d406195820044030800100d6297c08980050022182c01480c5110622a400e833f051e1c5454b40c580d6182c01480610a3e297c0898011043203dc062887f109a0cfc0f7892100b611b425540c580220184035860b0052297c089851f043203dc472801d0e2a2f1c062884a81ef147c30984d1059209b2062c5f110b21c944fd85ef00b6154c034846d01ed018603580610c1629d4014406180d6297c08980050c46004403088831152007438a8795178e1f3424d81c90a69018628f8011018a06cc0308bf8818b01ac52f82510225019605a811318fa001457d88b880931d5401a4045802e016a00dc15f02e100460088a5f0036168405a84d9020a148c032851b05d6273c137828f0cde012401482cd00d6016c59f860b093e2cdc3ca8709008a302c02880c506590116014828303e607342da82ff0f260c2402240658022006c52f80b507be019467e41058b42297c05a84d9185e2da200dc0110036146c532826119f9026e107847108b5006e0088a5f00360442032c09f137605fc00985cd075e030a024c29f01a1006e008804900ca273c042828f0cde00a4035860b12321e5c3ca87990e6e1cb4545819301360a7c02d810508de006a082c8a9130622e200dc49f0c52105421f879b06b6006c3a688bd0206059c0e9409b958a10fc563406599fa0126008809f04de012408284d9061e18142e685090519012600880650cde01ac04f826f01a2016c24f80490ebe258c4f6887480cb09bc30b899d0026079c15186048093064c67d85550c9a2b1a01ac54103be14fa008c2850a46146c0108011024e00d40bf8048806b00d465d8011850a146c29180350226188c008806b00ca026c587846d02d20a7c31d41698a3612aa04dc0290f12067c3c14065805201ac305862300b611cc24f822e80230a1429180210a3600d40898005002e016c23980111266020c465856504150046089801700b611cc1428523006a188c00880650c2222c464f809a80230a14291851b02d20042142c9b712ce299401a811306be005c02d8065005e13641468928805f22c405a802e80cb044c239802905260194402898884f3005c162805a84df021433542618a36134432f86050086332c154839913bd00d601a811284b30a9c03542578c46219443f8887067e0362129c9c306c234520bbc27d02ed09264348aeb115d089624f86cf16a508864538afb1161084e28d84d9153227e40e68b210aa1035635880d4836702140d941ff82b60d241b441fb8fba010a0f5c06b11f907861df83bb03c1072e2d38ce6808710c4021839b09f21a22048c09103fd00b60e5878112fe02ea001c37f13260a0c01680030269076e26e896083b31354412402b97c600aa0b9c32103b209f40b9418784b20554204800a82f309e40bc417596ae042a097ca31050a) (q (ReplayFast.packedGroup 6 0x16e45fa803107f227ba018c27b0bce078c3f44027828a003403084d1004207ac0228553049e02140138031029614040d587f102fa017c0d680510452192c117817b03ea261c112414b829613dc0d087f1035707d412841a183b201620a5c03109a2011427e8a6d0fe205f41cc8397035a0144117814a8063134428e80a50e72071c48384fb0b920ddc49f823d0fe200c416c4027849e02140a2800d00c213440d08abb0aa6147405284d109f6013c0138acf0c0a192c48f8958804f09dc01385068343051404f802103d6031c03d80fb011201ac022862b01da09ac19c830b062a295c38c853303690516006806109a200840f580450aa60a5412b8163049e05140428ccb034206ac28082a50c960ebc1c183e1044906ae1cc805882c702742688519173a099c2dc81a3039e094c1bd4145801a29b4030402180420162052c4d71585020626a839909f501be0b18064809f134428e8cf48043058c032804f010a003403080c7046a01ac26880ed01ee154c18581ab08da2b3c24882090926081c24f80810ab2022428c81af09f600841cc8429028a01bc05241ab846a193c2a986450c9603645668bcd043a10b20b1c44900f5013e0068553049e058c236804f01d20442027c06100ca193c31880870b1214645ce83fd0446013c02b4163818e093c006806102c6154c0d5806b026e18943da86fc8357193c3188087013a2e742c485190356089a0b1c05902220034030817104fe090c035400d84b60032073cc4712d214840e38b7101ca08fc53381910171036e0f781e5001500b614482dd01ce08cc61180dd159600b2006c4e302c601b4006803d8412036c0bf803d085505fe10c8cc500b500f63948ab7007a084a06dc20908590316104805b02fe03f45f9803e813701ac60a809e801b01b412a81eb093e03b406386250abe157407b833f001a1e5456d865b0be617d42d685af0a6614c413682ff060e075c130400d84aa07ac076833f093e138c0b180c70c4a157c26285530e121cb4006853904ea026c22c825905fe0c24140409b88da114c32583090605003612a81eb01da0cfc24f80f7018e15742af800d0cb61e5c34d872d0e121894262809a801b1cb4384849f0c4a16b42d785330a6209bc23a80a1022a040400685ff060d026e2a180c503f211d404d82fd05f6036c03d428183d6127c063862501da0cfc384827506b6027c396845904b20bfc185806b04f30ae408842758bfe115418340c58a86115c0fc841b018909be31285ad0b5e14c422d810101fe011a136c70d0e561d3400680a104c3040408a413d8e5a1c243a680ff08bd036e2ae855f01b6028426282ff060214e40fb81f9020205bc09e811507120ea41ba408184fe0cfc31280810f2a2b6c32d85f30a6614c417f873b08ad020613f87090e5a0bfc659808103f2106c0b7425589c609540b185530ce2096c03689f7043e1c7212dc43f00f50966143800884af09240fa80e70221094e2e48bf507f2094a0fac23d0b92085c0fa4255818e02242aa806084a7027428c8ceb04e9094610b89870cda2b642c5800a849f031c2ab8088849b01a460642499102111c03542339846095407340238466008a0d0c5c90341067e240819e848b113424b423b889a12d2117c44d0929089622683d0844311341e6405b88d2016a10cc46300b5084e232805a841f121c02d420b8916016a084c10900b50826244805a83df12b402d41e78792016a0f2c4a900b507861e5805a83bf0f1402d41dd864229e200ac4db002a0ebc4da40238412008a0e9c1270b6d00d6315803483770d540dd41c989de07720e2c6210b8901de03b83e6837f1884112413b863204ea0dec4d3161906ce0998ad6835f149c60440438cbe010a0d0c0770379067e39c87ca803f007c0df419582662cda0c9c1331031064626d87928097182c025418989b2349a0c1c2e10305041e26b8106813b134404e4187835e031a0c1c0dd038e2f5416b86030fe20ebc3c981870879050e0658048803328b400c4005800a050a0c0c005030505fe002828082e300146694025800a00920b4c0051791059e002823a82c700144b240f1800a03c20adc005078d04de00282f6826700146494127800a32da08cc0050f81044e002853a822300143fe4105800a0bd207dc00510ed03de00287ce81db001445940d9800a19ea063c00511dd02d600282f2814b0014178409f800a2282044c00511e9021e0028676810b001447d4083800a19f203dc005118501b600288d080d700144464065800a217a030c00511cd0176002852c80b300145e8402981860714158401780b2038c2d984d90a96005c01480eb049e060402a8b21078214840e7818d178619b2014c00500b2038c26c807b005e00a400b8be517220df402e88fb11ce2cc443b89890f121a9c3bf8b691119017600b805b16fa183c3ba897d16d2330c4af4059802e15ec64f85e115fa2a6c3ec404997da10c2017c00516dd00a62d9802f0cda335c014808716a900be2d98029031a093c55440298aea0c72008c01100b9006605280a68027001433e8bde8023005c671400d8c4e1172004c0050f9e23bc08180ff03c1001600480610022004c0248083001a005c02d80050a3625e451c80fb02261704036802e801b0064014801104b100160098009002e016c0068c9f0cde044c002806d1151) (ReplayFast.packedGroup 6 0x1e6658a6c800b00140048015000e134c2be85c10a9605ac53681851a56044448f842d007207f45674007802a001c03580ed0616002400680050042022403d8411001e05ac04f8111025a007a007c015000e01ac076830b001a00140048021011201ec208816b14da027c652800f003f03ec690874e801f00240028a6d02d6008400a81050a3a00fc0c6800f0072172401d80b500160ed40f680e117a5002600381eb002a00140048b6701b2007c24f84d30afa07ac03580ed0b622f3428c854903160f7401a401f800a00245b3802301b1002600381eb002a03b4002803d093e134419f806b00f6002400f8589179a14640c589db019a00d619f830b04fe0a5c61e86f504ba258c03f85e6803f003404482150afe196a004c49f067e0c2c13f85930b0e2b3c10a8b990cb5001e5bb8007000a00540048249003e05ac223830b022204b40578ca6803f0014004800702d600d4338801f0435001e0028593159e10ac27a8007022100fe2c98acf03aa041428e819f031a051462286670cda2fec0458147026100d622388c080132ddc00a837f000a134400485870b1214640408001009e02940d78acf02ad008e2c38bcd0b1208243258229025500261bf800509c6108403a80d916ce18b419f800904fe0c2c2b880230f2e1e543ce86a70e121a5450582990422112c65982ff041a05b40cc808f0d9a1adc05b4009802a2dca002c005007e0184076801500121c0438a80350be205a426484c702d6092418580170112012407b809f1a562a1450480b300a6018a01ac005006a19c44fb821f0e3a2ad42164035807e0014044816b0069012619d86e2806b00fc00a8005049203b40048715067a0c2c13f80450c5e027c19c8a0d14660d9c106815900ca00d464f85c109b234ac02486f50e0e046417f80fd03e6152c605863f0c81012613f82990152019a01ac26504d2027c19c830b0c5e018407b800d018e012437d86f50ea21d6438380350232169408181c902290126185827f053202a4216842f00ce12446008aba801300140b58015000a092401f806104fe03b41858999052e063c0cb829901521dfc07d8709008a18bc07b809f0672046417f81f3003e022400484c302d2131c50a84e70b8205bc2a88471081e0edc355401f8ce21bdc2dc8521134e06341388cdc80131c2400a8005049200fc076830b008a18bc13f809f06720bfc0f9811900c2002464f85c109b234ac2a5863f0091002607f810302021a6c07b800d018e00240fb81530272169408a801f014211c4355406f82be024a01fc00502d600fc00a80051a5613643028053123e019e2178a190859014e49484d90b8201140c282051816154402983ff044100fe00a800502d6019c01f8b9280cf0054002816b0ce226042dc89f7134e1de41ae8acd00ce06441cf80cd085603cc62b403f94760924022809b083a106c223806f030e229c4958385085e02a401f406f884222c4037860e813728ec316837f0c1e1dd439784c5030d01be3ba899912aa1df434a889f19b22c5c1068a3302ed001603a809b018a0054035827f01da0c2c210806f0222242406e8b89080a08ec0a4815501ea02a414c86f512c62b6c00289e9014501be24f80ed067e01ac1858627024e06cc04f806f05361e5c3ca879d04be294c09e8695011a068419e80d4818b00bc00a809b018a0dfc223888118860a6c0c18852818b127c313814d0365026e104842d08560dcc0bf406f81da026c04f83f70de9010e2d08192807f0c2c3c24015802a287c24880288047048403a40158052197c2488acf0046182408880c90572068c02e8903002a0e7a011c0290412008c08882b90c1e0b343b9896312e62e02011c02300522b3c195827880532ff408840238052008c0218577022213642d8854906e6240a011c02303d61824014c043007e2b3c03780c9034601744dd8015005100fe5fe806e804700fc10a804300c202240638625013e03b41a2813316161e5434d893d0f3a1a54396879714a61a4c50380fb090a0edc006864f02d203dc21080d9018a19241048acf0046019406481a480470efc1de83bb02c211241b58af9025e008c1c940c5868a03dc184836903fe057c01a80c4807f00fc104809f01da27743cb86930086003406380610222240c03cc38515f100fe01f80ed00862ff404f8345028627741098079086d00fe04f80ed068a04cc063849b007e010c0a1c79d0d2a2ff4032816106d20c24325882d0d6a163c61781428087197c02181fb01960754344864b073608c20a8c289033a07043dc82d503d20544125836283470cac0d241a1812202da0c4c4a1022904ae02b8acf085a04ac32541538c5614bc00680f70a7e054c2a0412192e60824327837f01b225c43228649045a0864109892f0241053e065809d0a3a2a241cd839900ae030c0e181a680b7016c10c814f154505f623b8a1a8297078426f8548828b137454e40df80be077c101805b0432053c06f405f89b2170c02f40f987f60fe407c412d809e147456780068247104450940df801608040c440ad81ee037c01280ad012d04162e5848080bf079c2a440518a3232c45ce403189a21464115401992060e64665890317fa0fa4122812d0246068c00c4027855e0acc0d48104804319c454f821f14690036006806109a200840f58553028a009c28c8b9d04ce))) (q (q (ReplayFast.packedGroup 6 0x240c0004027988e000200fc2890001002e0008521185e051466580bb00160324651400b8a42007c2f585e304e6002c04d401f81f2033200ec0e70001002600082db038e25a40c181910076054405c400380ce033c0008003008a002400281108037006c000855304ae058a001c003019d001e0008041013a2a2401b80dd07d60e6401d80571996053c11680268007000c307877512fa2b9400e40038002001c0048553013a183c3be86950ee616144b18775003a044407480ef05ba0b340188049032606542538002800f00743e88001001214642a98081000d0076594801d005e1cf42368029000100760008009003e0074520401f80020024023801f0732001a017c0010012146401c858900ae0076065801c80430084000401f80020c1411c803d08610076105842c8023146401c812901d6007a004c00900660112004c009005e0264034860f0eea25f412083190636265c3e1877312c60dfc0708c8301b213141eb801115a6007404b4033801200ca017cb2900020024577846d00510026004860f0eea25f4026802e801700042bd85790b62136429086c713b6051461780c5001602fc05e40098096183c3ba897d01aa0024086846d000213644dd860500fa078402d400980961364004803500010026307877312c60022018c031116d002602f80510002011426c89bb00ea01f4004819280a3000426c8c4712d2323c4ad404b800216c426c80d1101201f40c88c2f03c214840e6893a8093038c24c404789b2015410780de807300042688cea806701a43e8401d82760594209401b852a000600d8071006607ac076806b010a007438a80010112011c04f8339062a03ec08280390221011e038803302d607aa019c64f000201c404480ed00d603dc04280330266027c0ad801b04fa06c408d84e30d4e294c04587150e2625f44b18bdd03ba02bc08080a5016615ac08e8046806701c400d803301f60004038808901da01ac042801d0e4d00ce03880ed00d602140c1803300ca0cdc00e87150ec900c647c87d702ba229200cc44900c90006088801b003200042dc8bf50a320dfc26880850bea09240228473026e040c0c5803100922eb200cc11101d2006c0008267036e012c042813701da005c00680c7049209fc07b804517ba02d43c48a530062027c0248bef057e01b40a0808d04c60064054810f0d75012e08880010062033c024c01b000216e45fa851901ae30bc01c8073020a278c09280a301e100c610b8b888003006c00085f306fe021403581eb006211cc24f80ed03ba1e0c38f80a1076e0164268817b030100c60008127003600c407281ef086d000600081eb00d601240764001819e2e04033801b0b120004043851909a2276c03b80cd00960f942d081bf0aa601442f6404b88e6127c28c84d11986074c32a85a11351000600080cf0036162426881af041614644ed86c701b6002c08482128093021400e8795009100f61058056804702cc025401b804601c4042809100d60184076813700a617c4042804508e607743c48693001a13a4063878f0d2a1e343a1878b151617d4081818f032e1c9407d84a50be603dc03d856f0712018c044803d03961044513801b0e0602b2031c5cf0b72076c2908c2f00c6045c3778cab012d014e00b8082807b11cc1f880c10389008e038806101220114042809301122b9c3c687430f162a2c3c486930f061594239806b01ee013c21080ed026e26440c78083018e09fc0298af9039602d420e841b022e047c3578723004601bc260840f0079020e0418c9e812701c40428091008a11cc030804f002e05a457787890d26005c00684e9070a02140498166812301c40358061010a03dc0f580ed026e02440448565182203d43c4878b0f1e03ec3538a8b0d2a07fc05585f5024e02d414b8183032e019451980b10ca20d1c09c870e815701c4030809101da01ac044808503d630443c18963009102462e7808700e2021409b80ed00d6018408587150f2a02442fa812701e607442de8183001a031c0328bdd016a12bc0b080ab0f1202c411b869303921bc2079c0ed00c2021407d807f01e5042e00e8084812301c407681eb00d60126085808501ee09fc00e8a87067e1f34380871507ea2f140cd8113012204d2008c01100910066008817c800b001400c4013800a004a001c0110005030600880c0822b00440dd410d800a342a04cc0110131042e008861a8207004437e4101802213aa07fc005072903d600889a481e7004408640e3800a283a070c005138d03760028cec81b3001453f40d580222c3a064c0050669031600287f2816f004452b40b580222bca059c01106ad02be00883268153004418940a58022264a050c01108ad021e0028086810b00140424083800a020a04dc0050b3901c60388248812702a4217408f8b0a258c1a7850b1271022e1a2817280ff154c03484d90b62152c2a483dd048e07c2038c07100cd012e008834f0096264c097817480cf00145be4053802205a43904011800a0042027c0cf00b1012625185ad19a100fe091807a807b10441c9402b822a042c36086d3005500d6302805d0e9500ae314804b12ae0a0c1a7802a800b001402c8005019d008e24e81888043134c2e080e3013a152c0e68be506fa001a00fc5b1155100564b1858503260b4415d400f96e22a9a004c5a10295) (ReplayFast.packedGroup 4 0xc441358a6f022a02dc38b87150e2607cc529897d0e12258c0dc89050f6213cc05280b301a606dc07e809502f200cc012806d06de00c401a80a680270014006805d001a00dc494400d800a00342e080150a3a067c0a281bd002500560018059000a00342e084d901fe00460148110801b00ec0018011000203b404f81eb001a306c001803b0016004407683110002049c04f81eb001a07441208a831832296c3c487830b5616a409f8a530e0e00aa008c00303d60344093803b0016000c0b8809f00c200340e880ed0f422a0c3c487830b561a4c529896300450036005803b0006154c2b2802f00c1002e00280030111001600180590076000c076800b001a011400d8473002e027c002804100c90036001803b003a056c093809f03d603b40058011001a05c400a878318190046008800a803b002c00bc4d1003e1812005c1110076000c0058017001a031c022806115ca1e2434980790051002e01d800300160074093809f03d603b4043807f181a023c3c1401d805a002e001803b01da0c44005879512fa09344af804a8017000c0f58087003a010c005404180763244145403d800603da01dc003010900060208000805b00b40004005800a000201cc243000100de3a58000806b030c0004033820e0002018cccb000100be04e80008053)) (q (ReplayFast.packedGroup 3 0xe400c4001807611cc0004009801a002c001803b00020054004806d00c211dc0078aee8013000c00a801300121e24349806115f20e1400840098006002c01d800115ce0182000c04500060054005801303d6000401f809e8003003400580130076000c00281eb042a002400080fb08ce03b2007c7890d261c4403d4009807600540058003000a003403081eb042a03b43d0878b151633e407d8027001e002200ac00d030d004e006803b000a000c127400d8016000c01d800d01f603b41358013002a05ac528809e8027004c00a855302d6008200ac00b007600f40018013001a03ec0f580d1013e049c0b8834f01da) (ReplayFast.packedGroup 1 0x27800d00260014001800b00760004004800701f6003c04f82e501d9003e001800900f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476860 : (runProg 6 (evenMask 217) (s2476860,get4 s2476860 0) p2476860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h29 h44 h48 h52 h58 h64 h96 h100 h105 h107 h112 h115 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476860 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3970,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1043,(R u71 Z1999 71),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4051 u100 100),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1226 57),(R u48 Z2345 48),Z3318⟩,⟨(R u29 Z596 29),(R u29 Z1451 29),(R Z2592 u122 122),Z3574⟩,⟨(R u65 Z830 65),(R u65 Z1685 65),Z2786,Z3868⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3986,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1093 70),Z2117,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z405 65),Z4074,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1297,(R u48 Z2386 48),Z3378⟩,⟨(R u70 Z667 70),Z1494,(R u115 Z2680 115),Z3625⟩,⟨Z878,(R Z1743 u100 100),Z2806,Z3901⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4010,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1127 7),(R u48 (R u44 Z2235 44) 48),Z3199⟩,⟨⟨Z454,(R Z4109 u100 100),Z454,Z454⟩,(R Z1347 u28 28),(R (R u48 Z2459 48) u64 64),Z3443⟩,⟨(R u7 Z703 7),Z1539,Z2722,Z3761⟩,⟨Z926,(R Z1875 u5 5),(R u115 Z2843 115),Z3922⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4030,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1168,Z2311,Z3246⟩,⟨⟨(R u107 Z513 107),Z4139,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1409,(R u121 Z2532 121),Z3515⟩,⟨(R u48 Z758 48),(R (R Z1583 u93 93) u96 96),Z2761,Z3827⟩,⟨(R (R Z977 u28 28) u52 52),(R u70 Z1940 70),Z2896,Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3974,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1060 6),(R u71 Z2004 71),(R u57 Z3003 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4058,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1246 121),Z2361,Z3323⟩,⟨Z610,Z1481,(R u115 Z2630 115),Z3591⟩,⟨Z840,Z1696,Z2791,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3992 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1100 70),Z2161,(R u57 (R u29 Z3118 29) 57)⟩,⟨⟨Z421,(R Z4091 u96 96),Z421,Z421⟩,Z1303,(R u107 Z2419 107),Z3385⟩,⟨(R u70 Z674 70),Z1500,Z2688,Z3670⟩,⟨Z886,Z1747,Z2814,Z3906⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4014,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1142 71),(R u48 (R u44 Z2241 44) 48),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z463,Z4114,Z463,Z463⟩,Z1356,(R u57 Z2497 57),Z3488⟩,⟨(R u71 Z721 71),Z1544,(R Z2747 u125 125),Z3774⟩,⟨(R u115 Z937 115),Z1892,(R u115 Z2849 115),Z3930⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4035 u96 96),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1178,(R (R Z2327 u105 105) u125 125),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z527,Z4151,Z527,Z527⟩,Z1416,(R (R Z2562 u52 52) u58 58),Z3522⟩,⟨Z792,(R (R Z1610 u28 28) u64 64),Z2766,Z3832⟩,⟨Z998,(R u70 Z1949 70),Z2909,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3978,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1069 6),(R u48 Z2028 48),Z3096⟩,⟨⟨(R u1 Z376 1),Z4062,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u121 Z1258 121),Z2372,Z3333⟩,⟨(R u6 Z635 6),(R u29 Z1485 29),(R (R u115 Z2642 115) u123 123),Z3613⟩,⟨Z856,Z1707,Z2796,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3998,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1110,(R (R Z2168 u105 105) u122 122),Z3158⟩,⟨⟨Z433,(R Z4098 u96 96),Z433,Z433⟩,(R Z1319 u122 122),(R u107 Z2425 107),Z3413⟩,⟨Z682,(R (R Z1529 u93 93) u96 96),Z2703,Z3697⟩,⟨Z895,(R u115 (R u107 Z1789 107) 115),(R u115 Z2833 115),Z3910⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4019 u96 96),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1150 71),Z2283,Z3229⟩,⟨⟨Z472,Z4120,Z472,Z472⟩,(R Z1370 u123 123),(R u121 (R u115 Z2516 115) 121),Z3500⟩,⟨(R u71 Z729 71),(R u29 Z1549 29),(R Z2752 u125 125),Z3780⟩,⟨Z951,(R Z1902 u69 69),Z2863,Z3934⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4041,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1196,(R u48 Z2331 48),Z3292⟩,⟨⟨Z574,Z4160,Z574,Z574⟩,(R Z1423 u96 96),Z2570,Z3546⟩,⟨(R u1 Z804 1),(R u1 Z1649 1),Z2771,Z3854⟩,⟨Z1003,(R u7 Z1967 7),(R u57 Z2920 57),(R Z3956 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3982,Z35,Z35⟩,Z1079,(R u57 Z2074 57),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u1 Z386 1),Z4068,(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R Z1292 u28 28) u58 58),(R Z2381 u112 112),Z3372⟩,⟨(R u6 Z647 6),(R u29 Z1490 29),(R u115 Z2674 115),Z3617⟩,⟨Z868,Z1727,Z2802,Z3884⟩⟩,⟨⟨⟨Z188,Z4006,Z188,Z188⟩,(R u7 Z1120 7),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z448,(R Z4102 u100 100),Z448,Z448⟩,(R Z1343 u28 28),(R u48 Z2439 48),Z3422⟩,⟨(R u7 Z695 7),(R u29 Z1535 29),Z2710,Z3733⟩,⟨Z900,Z1853,(R u115 Z2837 115),(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4025,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1156 71),Z2299,(R Z3234 u64 64)⟩,⟨⟨Z506,Z4135,Z506,Z506⟩,(R Z1374 u123 123),(R u121 (R u115 Z2525 115) 121),Z3508⟩,⟨Z739,Z1578,Z2756,Z3806⟩,⟨(R (R Z973 u28 28) u52 52),(R u6 Z1925 6),(R Z2883 u64 64),Z3938⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4046,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1215 u96 96),Z2339,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R Z578 u108 108),Z4164,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u29 Z1431 29),Z2586,Z3566⟩,⟨(R u65 Z821 65),(R u65 Z1673 65),Z2782,Z3861⟩,⟨(R u29 Z1022 29),(R u71 Z1991 71),(R u57 Z2925 57),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3971,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1051 u69 69) u93 93),(R u71 Z2000 71),(R u121 Z2943 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4052,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 (R u29 Z1229 29) 57),Z2346,Z3319⟩,⟨(R u29 Z599 29),(R u29 Z1452 29),(R Z2593 u122 122),Z3575⟩,⟨(R u65 Z832 65),(R Z1687 u105 105),Z2787,Z3873⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3989 u96 96),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1095 70),(R u44 Z2121 44),(R u57 (R u29 Z3112 29) 57)⟩,⟨⟨(R u65 Z408 65),Z4075,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1298,(R u48 Z2390 48),Z3380⟩,⟨(R u70 Z668 70),Z1496,(R u115 Z2682 115),Z3632⟩,⟨Z880,Z1744,Z2808,Z3902⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4011,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1129 7),(R u48 (R u44 Z2236 44) 48),Z3200⟩,⟨⟨Z457,(R Z4110 u100 100),Z457,Z457⟩,Z1348,Z2488,Z3445⟩,⟨(R u7 Z704 7),Z1540,Z2726,Z3762⟩,⟨(R u115 Z928 115),Z1880,(R u115 Z2844 115),Z3925⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4031,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1170,(R (R Z2323 u105 105) u125 125),Z3247⟩,⟨⟨(R u107 Z516 107),Z4148,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1410,Z2541,Z3517⟩,⟨Z760,(R (R Z1584 u93 93) u96 96),Z2762,Z3828⟩,⟨Z978,(R u70 Z1941 70),Z2906,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3975,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1063 6),(R u48 Z2013 48),(R u57 Z3012 57)⟩,⟨⟨Z368,Z4059,Z368,Z368⟩,(R u121 Z1251 121),Z2362,Z3325⟩,⟨Z619,(R u29 Z1482 29),(R u115 Z2636 115),Z3593⟩,⟨Z845,Z1699,Z2792,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3993,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1102 70),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u57 Z3122 57)⟩,⟨⟨Z424,(R Z4093 u96 96),Z424,Z424⟩,Z1312,(R u107 Z2420 107),Z3386⟩,⟨(R u70 Z676 70),Z1525,Z2691,Z3672⟩,⟨Z889,(R u107 Z1783 107),Z2815,Z3907⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4015,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1144 71),(R u48 (R u44 Z2242 44) 48),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z466,Z4116,Z466,Z466⟩,Z1360,(R u57 Z2505 57),Z3491⟩,⟨(R u71 Z723 71),(R u29 Z1545 29),(R Z2748 u125 125),Z3775⟩,⟨(R u115 Z939 115),Z1895,(R u115 Z2850 115),Z3931⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4036 u100 100),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1181,(R (R Z2328 u105 105) u125 125),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u44 Z542 44),Z4152,(R u44 Z542 44),(R u44 Z542 44)⟩,Z1417,(R (R Z2563 u52 52) u58 58),Z3524⟩,⟨(R u1 Z795 1),(R (R Z1612 u28 28) u64 64),Z2767,Z3833⟩,⟨Z1000,(R u70 Z1950 70),Z2910,(R Z3953 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3979,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1073 6),(R (R Z2059 u100 100) u112 112),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u1 Z377 1),(R Z4064 u96 96),(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1263 u93 93),Z2374,Z3335⟩,⟨(R u6 Z638 6),(R u29 Z1486 29),(R (R u115 Z2644 115) u123 123),Z3614⟩,⟨Z858,Z1715,Z2797,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4001,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1113 7),(R u107 Z2214 107),Z3178⟩,⟨⟨Z437,(R Z4099 u96 96),Z437,Z437⟩,(R Z1320 u122 122),(R u107 Z2427 107),Z3415⟩,⟨Z686,(R (R Z1530 u93 93) u96 96),Z2704,Z3701⟩,⟨Z896,(R u44 Z1814 44),Z2834,(R Z3913 u96 96)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4020 u100 100),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1152 71),Z2285,Z3231⟩,⟨⟨Z474,Z4121,Z474,Z474⟩,(R Z1371 u123 123),(R u121 Z2519 121),Z3501⟩,⟨(R u71 Z730 71),(R u29 Z1550 29),Z2753,Z3783⟩,⟨Z952,(R u6 Z1909 6),(R (R Z2880 u52 52) u64 64),Z3935⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4043,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1202,(R u48 Z2332 48),Z3295⟩,⟨⟨(R Z575 u108 108),Z4161,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1424 u96 96),Z2573,Z3548⟩,⟨(R u1 Z806 1),(R u1 Z1659 1),Z2776,Z3858⟩,⟨Z1004,(R u7 Z1974 7),(R u57 Z2921 57),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3983,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1086 70),(R u57 Z2081 57),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u65 Z396 65),Z4070,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1293 u28 28) u58 58),Z2382,Z3373⟩,⟨(R u6 Z648 6),(R u29 Z1491 29),(R u115 Z2675 115),Z3618⟩,⟨Z872,Z1736,Z2803,Z3885⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4007,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u7 Z1122 7),(R (R (R u107 Z2221 107) u108 108) u123 123),(R Z3182 u64 64)⟩,⟨⟨Z450,(R Z4104 u100 100),Z450,Z450⟩,(R Z1344 u28 28),(R u48 (R u44 Z2440 44) 48),Z3424⟩,⟨(R u7 Z697 7),(R u29 Z1536 29),Z2713,Z3735⟩,⟨Z903,Z1860,(R u115 Z2838 115),Z3917⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4027,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1158,Z2300,(R Z3235 u64 64)⟩,⟨⟨(R u107 Z507 107),Z4136,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1403,(R u121 (R u115 Z2528 115) 121),Z3509⟩,⟨(R u48 Z749 48),Z1579,Z2758,Z3816⟩,⟨(R Z974 u52 52),Z1926,(R (R Z2884 u52 52) u64 64),Z3941⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4047,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1216,(R u48 Z2340 48),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R Z579 u108 108),Z4165,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u29 Z1436 29),(R Z2588 u122 122),Z3568⟩,⟨(R u65 Z824 65),(R u65 Z1676 65),Z2783,Z3862⟩,⟨(R Z1027 u5 5),(R u71 Z1993 71),(R u57 Z2926 57),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3972,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1054 u69 69) u93 93),(R u71 Z2002 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4054,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1231 57),Z2348,Z3320⟩,⟨(R Z602 u5 5),(R u29 Z1453 29),(R u115 Z2623 115),Z3577⟩,⟨(R u65 Z835 65),Z1693,Z2788,Z3874⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3990 u96 96),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1097 70),(R u44 Z2132 44),(R u57 Z3116 57)⟩,⟨⟨(R u65 Z411 65),Z4076,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1300,(R u48 Z2392 48),Z3382⟩,⟨(R u70 Z670 70),Z1497,Z2684,Z3641⟩,⟨Z882,(R Z1745 u100 100),Z2809,Z3903⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4012,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1130 7),(R u44 Z2238 44),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z459,(R Z4111 u100 100),Z459,Z459⟩,Z1349,(R u57 Z2493 57),Z3446⟩,⟨(R u71 Z717 71),Z1541,Z2729,Z3763⟩,⟨(R u115 Z931 115),Z1886,(R u115 Z2845 115),Z3926⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4032,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1172,(R (R Z2325 u105 105) u125 125),Z3257⟩,⟨⟨(R u107 Z519 107),Z4149,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1411,Z2548,Z3519⟩,⟨(R (R Z789 u96 96) u112 112),(R Z1586 u93 93),Z2764,Z3829⟩,⟨Z979,(R u70 Z1944 70),Z2907,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3976,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1065 6),(R u48 Z2019 48),Z3052⟩,⟨⟨(R u1 Z370 1),Z4060,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1252 121),Z2363,Z3327⟩,⟨(R (R Z627 u69 69) u93 93),(R u29 Z1483 29),(R u115 Z2639 115),Z3595⟩,⟨Z847,Z1701,Z2793,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3994,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1103 70),(R (R (R Z2166 u105 105) u108 108) u122 122),(R u57 (R u29 Z3123 29) 57)⟩,⟨⟨Z427,(R Z4095 u96 96),Z427,Z427⟩,(R Z1317 u122 122),(R u107 Z2421 107),Z3388⟩,⟨(R u70 Z677 70),Z1526,(R Z2699 u100 100),Z3675⟩,⟨Z892,(R u115 Z1784 115),Z2820,Z3908⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4016,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1146 71),Z2276,(R Z3210 u122 122)⟩,⟨⟨Z468,Z4118,Z468,Z468⟩,Z1362,(R u57 Z2506 57),Z3495⟩,⟨(R u71 Z726 71),(R u29 Z1546 29),(R Z2750 u125 125),Z3776⟩,⟨(R u115 Z942 115),(R Z1900 u69 69),Z2856,Z3932⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4037,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1186,Z2329,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z556,Z4158,Z556,Z556⟩,Z1421,(R (R Z2565 u52 52) u58 58),Z3534⟩,⟨(R u1 Z798 1),(R (R Z1613 u28 28) u64 64),Z2768,Z3835⟩,⟨Z1001,(R u70 Z1951 70),Z2911,(R Z3954 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3980,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1074 6),(R u57 Z2070 57),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z379 1),(R Z4065 u100 100),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1269,(R Z2377 u112 112),Z3339⟩,⟨(R u6 Z641 6),(R u29 Z1487 29),(R (R u115 Z2645 115) u123 123),Z3615⟩,⟨Z860,Z1724,Z2800,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4002,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1116 7),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z440,(R Z4100 u96 96),Z440,Z440⟩,(R Z1321 u122 122),(R Z2432 u112 112),Z3417⟩,⟨(R u7 Z688 7),(R (R Z1531 u93 93) u96 96),Z2706,Z3703⟩,⟨Z897,(R Z1822 u52 52),Z2835,(R Z3914 u96 96)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4021,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1153 71),Z2294,(R Z3232 u64 64)⟩,⟨⟨(R Z496 u43 43),Z4122,(R Z496 u43 43),(R Z496 u43 43)⟩,(R Z1372 u123 123),(R u121 Z2522 121),Z3505⟩,⟨(R u71 Z732 71),Z1552,Z2754,Z3801⟩,⟨Z954,(R u6 Z1915 6),(R (R Z2881 u52 52) u64 64),Z3936⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4044,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1210 u96 96),(R u48 Z2333 48),Z3301⟩,⟨⟨(R Z576 u108 108),Z4162,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1426 u96 96),Z2579,Z3563⟩,⟨(R u1 Z808 1),Z1661,Z2780,Z3859⟩,⟨(R u29 Z1013 29),(R u7 Z1978 7),(R u57 Z2922 57),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3984,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1089 70),(R u57 Z2083 57),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z399 65),Z4072,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1294 u58 58),(R u48 Z2384 48),Z3375⟩,⟨(R u6 Z651 6),Z1492,(R u115 Z2677 115),Z3619⟩,⟨Z873,(R Z1741 u100 100),Z2804,Z3886⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4008,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u7 Z1124 7),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z451,(R Z4106 u100 100),Z451,Z451⟩,(R Z1345 u28 28),(R u48 (R u44 Z2448 44) 48),Z3425⟩,⟨(R u7 Z700 7),(R u29 Z1537 29),Z2716,Z3739⟩,⟨(R Z921 u51 51),Z1866,(R u115 Z2839 115),Z3918⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4028,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1163,Z2302,(R Z3236 u64 64)⟩,⟨⟨(R u107 Z510 107),Z4137,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1404,(R u121 (R u115 Z2529 115) 121),Z3510⟩,⟨Z751,(R (R Z1581 u93 93) u96 96),Z2759,Z3823⟩,⟨(R (R Z975 u28 28) u52 52),(R u70 Z1935 70),(R (R Z2885 u52 52) u64 64),Z3942⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4048,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1220 57),(R u48 Z2341 48),(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z580,Z4166,Z580,Z580⟩,(R u29 Z1445 29),(R Z2589 u122 122),Z3570⟩,⟨(R u65 Z826 65),(R u65 Z1679 65),Z2784,Z3864⟩,⟨Z1034,(R u71 Z1994 71),(R u57 Z2927 57),Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3973,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1057,(R u71 Z2003 71),(R u57 Z3000 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4056,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 (R u29 Z1234 29) 57),Z2360,Z3321⟩,⟨Z607,(R u29 Z1454 29),(R u115 Z2626 115),Z3589⟩,⟨(R u65 Z837 65),Z1694,Z2790,Z3875⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3991 u100 100),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1099 70),(R Z2142 u58 58),(R u57 Z3117 57)⟩,⟨⟨(R Z417 u105 105),(R (R Z4090 u96 96) u100 100),(R Z417 u105 105),(R Z417 u105 105)⟩,Z1301,Z2398,Z3384⟩,⟨(R u70 Z673 70),Z1499,Z2686,Z3654⟩,⟨Z884,Z1746,Z2810,Z3905⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4013,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1139 71),(R u48 (R u44 Z2240 44) 48),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z460,(R Z4112 u100 100),Z460,Z460⟩,Z1351,(R u57 Z2496 57),Z3470⟩,⟨(R u71 Z720 71),Z1543,Z2738,Z3764⟩,⟨(R u115 Z933 115),Z1889,Z2846,Z3929⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4033,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1174,(R Z2326 u125 125),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z521,Z4150,Z521,Z521⟩,Z1415,Z2551,Z3521⟩,⟨(R (R Z791 u96 96) u112 112),(R (R Z1609 u28 28) u64 64),Z2765,Z3830⟩,⟨Z987,(R u70 Z1947 70),Z2908,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3977,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1067 6),(R u48 Z2025 48),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z373 1),Z4061,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1257 121),Z2365,Z3331⟩,⟨Z633,(R u29 Z1484 29),(R (R u115 Z2641 115) u123 123),Z3596⟩,⟨Z854,Z1705,Z2794,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3997,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1105,(R (R (R Z2167 u105 105) u108 108) u122 122),(R u57 (R u29 Z3124 29) 57)⟩,⟨⟨Z431,(R Z4097 u96 96),Z431,Z431⟩,(R Z1318 u122 122),Z2422,Z3412⟩,⟨(R u70 Z679 70),(R (R Z1528 u93 93) u96 96),Z2700,Z3677⟩,⟨Z894,(R u115 (R u107 Z1786 107) 115),Z2821,Z3909⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4017,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1148 71),Z2280,Z3211⟩,⟨⟨Z469,Z4119,Z469,Z469⟩,Z1365,(R Z2511 u51 51),Z3498⟩,⟨(R u71 Z727 71),(R u29 Z1547 29),(R Z2751 u125 125),Z3778⟩,⟨Z945,(R Z1901 u69 69),Z2859,Z3933⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4039,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1187,(R u48 Z2330 48),Z3291⟩,⟨⟨Z565,Z4159,Z565,Z565⟩,(R Z1422 u96 96),(R (R Z2567 u52 52) u58 58),Z3545⟩,⟨(R u1 Z802 1),Z1640,Z2770,Z3837⟩,⟨Z1002,(R u7 Z1962 7),(R u57 Z2919 57),(R Z3955 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3981,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1076 6),(R u57 Z2072 57),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u1 Z383 1),Z4066,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1291 u28 28) u58 58),(R Z2379 u112 112),Z3341⟩,⟨(R u6 Z642 6),(R u29 Z1488 29),(R (R u115 Z2646 115) u123 123),Z3616⟩,⟨Z863,Z1725,Z2801,Z3883⟩⟩,⟨⟨⟨Z161,Z4005,Z161,Z161⟩,(R u7 Z1118 7),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z443,(R Z4101 u96 96),Z443,Z443⟩,Z1322,(R u48 (R u44 Z2436 44) 48),Z3418⟩,⟨(R u7 Z694 7),Z1534,Z2707,Z3710⟩,⟨Z898,Z1852,Z2836,(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4023,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1155 71),Z2297,(R Z3233 u64 64)⟩,⟨⟨(R u107 Z504 107),Z4133,(R u107 Z504 107),(R u107 Z504 107)⟩,(R Z1373 u123 123),(R u121 Z2523 121),Z3506⟩,⟨Z735,Z1553,Z2755,Z3803⟩,⟨(R Z972 u28 28),(R u6 Z1923 6),(R Z2882 u52 52),Z3937⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4045,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1213 u96 96),Z2335,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R Z577 u108 108),Z4163,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u29 Z1430 29),Z2583,Z3564⟩,⟨(R u1 Z811 1),(R u65 Z1670 65),Z2781,Z3860⟩,⟨(R u29 Z1019 29),(R u71 Z1988 71),(R u57 Z2923 57),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3985,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1091 70),(R Z2086 u43 43),(R u57 Z3110 57)⟩,⟨⟨(R u65 Z402 65),Z4073,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1295 u28 28) u58 58),(R u48 Z2385 48),Z3376⟩,⟨(R u70 Z664 70),Z1493,(R u115 Z2678 115),Z3620⟩,⟨Z875,(R Z1742 u100 100),Z2805,Z3896⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4009,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1126 7),(R u48 (R u44 Z2234 44) 48),Z3198⟩,⟨⟨Z453,(R Z4108 u100 100),Z453,Z453⟩,(R Z1346 u28 28),(R u48 Z2450 48),Z3441⟩,⟨(R u7 Z701 7),(R u29 Z1538 29),Z2721,Z3756⟩,⟨(R Z924 u51 51),Z1869,Z2840,Z3921⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4029,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1164,Z2304,Z3245⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,Z1405,(R u121 Z2531 121),Z3512⟩,⟨(R u48 Z755 48),(R (R Z1582 u93 93) u96 96),Z2760,Z3826⟩,⟨(R (R Z976 u28 28) u52 52),(R u70 Z1938 70),Z2887,Z3943⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4050 u96 96),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 (R u29 Z1223 29) 57),(R u48 Z2343 48),Z3317⟩,⟨⟨(R u29 Z590 29),Z4167,(R u29 Z590 29),(R u29 Z590 29)⟩,(R u29 Z1450 29),(R Z2591 u122 122),Z3572⟩,⟨(R u65 Z828 65),(R u65 Z1682 65),Z2785,Z3866⟩,⟨Z1037,(R u71 Z1997 71),(R u57 Z2928 57),Z3969⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476860 ok2476860)
